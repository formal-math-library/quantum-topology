/-
Lemmas only: the smoothed sign of the faces of a sector.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSides
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Function

/-!
# The sign share of a sector

Each exposed face of a sector counts with its sign, weighted by the weight of its octant times
the share of the other side on its axis.  So only faces weighted on both sides count, whence the
sum is smooth, the same from any near vertex, and zero where the sector is full.

## Main definitions

* `FloerLinks.Lattice.faceUnit`, `signShare`, `faceShare`

## Main results

* `FloerLinks.Lattice.signShare_eq_zero_of_eq_one`
* `FloerLinks.Lattice.signShare_eq_of_octantCube_eq`, `faceShare_eq_of_octantCube_eq`
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

variable (sheets : Set Square) (neg : Square → Bool) (v : Vertex)

open Classical in
/-- Minus one on a negative face, one on the others. -/
def faceUnit (a : Octant) (r : Plane) : ℝ :=
  if IsNegFace sheets neg v a r then -1 else 1

open Classical in
/-- The exposed faces of a sector. -/
def sectorFaces (o : Octant) : Finset (Octant × Plane) :=
  (sector sheets v o ×ˢ planes).filter fun f => IsExposed sheets v f.1 f.2

/-- The weight of a face: that of its octant times the share of the other side on its axis. -/
def faceWeight (a : Octant) (r : Plane) (p : ℝ × ℝ × ℝ) : ℝ :=
  octantWeight v a p * sideWeight (!a.side r) (pointCoord r p - normalCoord r v)

/-- The signs of the exposed faces of a sector, weighted. -/
def signShare (o : Octant) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ f ∈ sectorFaces sheets v o, faceUnit sheets neg v f.1 f.2 * faceWeight v f.1 f.2 p

/-- The weights of the exposed faces of a sector, whatever their signs. -/
def faceShare (o : Octant) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ f ∈ sectorFaces sheets v o, faceWeight v f.1 f.2 p

variable {sheets neg v} {o o' a : Octant} {r : Plane} {p : ℝ × ℝ × ℝ}

/-- The exposed faces of a sector are those of its octants. -/
theorem mem_sectorFaces :
    (a, r) ∈ sectorFaces sheets v o ↔ SameSector sheets v o a ∧ IsExposed sheets v a r := by
  simp [sectorFaces, mem_sector]

/-- Octants of one sector have one sign share. -/
theorem signShare_congr (h : SameSector sheets v o o') :
    signShare sheets neg v o' p = signShare sheets neg v o p := by
  rw [signShare, signShare, sectorFaces, sectorFaces, sector_eq_of_sameSector h]

/-- Side weights are smooth. -/
theorem contDiff_sideWeight (up : Bool) : ContDiff ℝ ∞ (sideWeight up) := by
  cases up
  exacts [contDiff_const.sub contDiff_step, contDiff_step]

/-- Sign shares are smooth. -/
theorem contDiff_signShare : ContDiff ℝ ∞ (signShare sheets neg v o) :=
  ContDiff.sum fun _ _ => contDiff_const.mul ((contDiff_octantWeight v _).mul
    ((contDiff_sideWeight _).comp ((contDiff_pointCoord _).sub contDiff_const)))

/-- Face shares are smooth. -/
theorem contDiff_faceShare : ContDiff ℝ ∞ (faceShare sheets v o) :=
  ContDiff.sum fun _ _ => (contDiff_octantWeight v _).mul
    ((contDiff_sideWeight _).comp ((contDiff_pointCoord _).sub contDiff_const))

/-- A face counts exactly when it is weighted on both sides. -/
theorem faceWeight_ne_zero_iff :
    faceWeight v a r p ≠ 0 ↔ 0 < octantWeight v a p ∧ 0 < octantWeight v (a.flip r) p := by
  have h : ∀ b, 0 < octantWeight v b p ↔
      ∀ s, sideWeight (b.side s) (pointCoord s p - normalCoord s v) ≠ 0 := fun b => by
    rw [(octantWeight_nonneg v b p).lt_iff_ne']
    exact prod_ne_zero_iff.trans ⟨fun h s => h s (mem_planes s), fun h s _ => h s⟩
  rw [faceWeight, mul_ne_zero_iff, ← (octantWeight_nonneg v a p).lt_iff_ne']
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, (h _).2 fun s => ?_⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩⟩
  · rcases eq_or_ne s r with rfl | hs
    · rwa [Octant.side_flip_self]
    · rw [Octant.side_flip_of_ne _ hs]
      exact (h a).1 h₁ s
  · have := (h _).1 h₂ r
    rwa [Octant.side_flip_self] at this

/-- Where the sector is full no face counts. -/
theorem signShare_eq_zero_of_eq_one (hac : IsAcuteAt sheets v)
    (h : sectorFun sheets v o p = 1) : signShare sheets neg v o p = 0 := by
  refine sum_eq_zero fun ⟨a, r⟩ hf => mul_eq_zero_of_right _ (by_contra fun hne => ?_)
  obtain ⟨ha, he⟩ := mem_sectorFaces.1 hf
  have hout : ¬SameSector sheets v o (a.flip r) := fun hs =>
    (hac.sameSector_flip_iff (o := a) (p := r)).1 (ha.symm.trans hs) he
  have := sectorFun_add_octantWeight_le (p := p) hout
  linarith [(faceWeight_ne_zero_iff.1 hne).2]

/-- **A weighted face at any near vertex.**  A face weighted on both sides is one of the same
sector at every near vertex, with the same sign and weight. -/
theorem exists_sectorFace_eq {v' : Vertex} (hac : IsAcuteAt sheets v) (hp : IsNear v p)
    (hp' : IsNear v' p) (e : octantCube v o = octantCube v' o')
    (hf : (a, r) ∈ sectorFaces sheets v o) (hne : faceWeight v a r p ≠ 0) :
    ∃ u : Octant, octantCube v' u = octantCube v a ∧ (u, r) ∈ sectorFaces sheets v' o' ∧
      faceUnit sheets neg v' u r = faceUnit sheets neg v a r ∧
      faceWeight v' u r p = faceWeight v a r p := by
  obtain ⟨ha, he⟩ := mem_sectorFaces.1 hf
  obtain ⟨hw, hw'⟩ := faceWeight_ne_zero_iff.1 hne
  obtain ⟨u, hu⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hp'
    (c := octantCube v a) (by rw [cubeWeight_octantCube hp]; exact hw.ne')
  obtain ⟨u', hu'⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hp'
    (c := octantCube v (a.flip r)) (by rw [cubeWeight_octantCube hp]; exact hw'.ne')
  have h₁ := congrArg (normalCoord r) hu
  have h₂ := congrArg (normalCoord r) hu'
  simp only [normalCoord_octantCube, Octant.side_flip_self] at h₁ h₂
  obtain ⟨hside, hn⟩ : u.side r = a.side r ∧ normalCoord r v' = normalCoord r v := by
    cases ha : a.side r <;> cases hb : u.side r <;> cases hc : u'.side r <;>
      simp [ha, hb, hc] at h₁ h₂ ⊢ <;> omega
  obtain ⟨-, hface⟩ := sameSector_of_octantCube_eq.flip_eq (v := v) (v' := v')
    (show a.side r ≠ (a.flip r).side r by simp) hu hu'
  refine ⟨u, hu.symm, mem_sectorFaces.2 ⟨sameSector_of_octantCube_eq hac ha e hu, ?_⟩, ?_, ?_⟩
  · rwa [IsExposed, ← hface]
  · rw [faceUnit, faceUnit, IsNegFace, IsNegFace, IsExposed, IsExposed, ← hface, hside]
  · rw [faceWeight, faceWeight, hside, hn, ← cubeWeight_octantCube hp, ←
      cubeWeight_octantCube hp', hu]

/-- The faces of a sector, counted by any function of their sign and weighted, give the same sum
from every near vertex. -/
theorem sum_sectorFaces_eq_of_octantCube_eq {v' : Vertex} (hac : IsAcuteAt sheets v)
    (hac' : IsAcuteAt sheets v') (hp : IsNear v p) (hp' : IsNear v' p)
    (e : octantCube v o = octantCube v' o') (φ : ℝ → ℝ) :
    ∑ f ∈ sectorFaces sheets v o, φ (faceUnit sheets neg v f.1 f.2) * faceWeight v f.1 f.2 p =
      ∑ f ∈ sectorFaces sheets v' o',
        φ (faceUnit sheets neg v' f.1 f.2) * faceWeight v' f.1 f.2 p := by
  have key : ∀ {v v' : Vertex} {o o' a : Octant} {r : Plane}, IsAcuteAt sheets v → IsNear v p →
      IsNear v' p → octantCube v o = octantCube v' o' → (a, r) ∈ sectorFaces sheets v o →
      faceWeight v a r p ≠ 0 → ∃ u : Octant, octantCube v' u = octantCube v a ∧
        (u, r) ∈ sectorFaces sheets v' o' ∧
        faceUnit sheets neg v' u r = faceUnit sheets neg v a r ∧
        faceWeight v' u r p = faceWeight v a r p := fun hac hp hp' e hf hne =>
    exists_sectorFace_eq hac hp hp' e hf hne
  refine sum_bij_ne_zero
    (fun f hf hne => ((key hac hp hp' e hf (right_ne_zero_of_mul hne)).choose, f.2))
    (fun f hf hne => (key hac hp hp' e hf (right_ne_zero_of_mul hne)).choose_spec.2.1)
    (fun f hf hne g hg hne' h => ?_) (fun g hg hne => ?_) fun f hf hne => ?_
  · obtain ⟨h₁, -⟩ := (key hac hp hp' e hf (right_ne_zero_of_mul hne)).choose_spec
    obtain ⟨h₂, -⟩ := (key hac hp hp' e hg (right_ne_zero_of_mul hne')).choose_spec
    have hq : f.2 = g.2 := (congrArg Prod.snd h :)
    refine Prod.ext (octantCube_injective v ?_) hq
    have h₃ := congrArg Prod.fst h
    simp only at h₃
    rw [← h₁, h₃, h₂]
  · obtain ⟨u, hu, hm, hs, hw⟩ := key hac' hp' hp e.symm hg (right_ne_zero_of_mul hne)
    have hne' : φ (faceUnit sheets neg v u g.2) * faceWeight v u g.2 p ≠ 0 := by rwa [hs, hw]
    refine ⟨(u, g.2), hm, hne', Prod.ext (octantCube_injective v' ?_) rfl⟩
    exact ((key hac hp hp' e hm (right_ne_zero_of_mul hne')).choose_spec.1).trans hu
  · obtain ⟨-, -, hs, hw⟩ := (key hac hp hp' e hf (right_ne_zero_of_mul hne)).choose_spec
    rw [hs, hw]

/-- **Any near vertex gives the same sign share.** -/
theorem signShare_eq_of_octantCube_eq {v' : Vertex} (hac : IsAcuteAt sheets v)
    (hac' : IsAcuteAt sheets v') (hp : IsNear v p) (hp' : IsNear v' p)
    (e : octantCube v o = octantCube v' o') :
    signShare sheets neg v o p = signShare sheets neg v' o' p :=
  sum_sectorFaces_eq_of_octantCube_eq hac hac' hp hp' e id

/-- **Any near vertex gives the same face share.** -/
theorem faceShare_eq_of_octantCube_eq {v' : Vertex} (hac : IsAcuteAt sheets v)
    (hac' : IsAcuteAt sheets v') (hp : IsNear v p) (hp' : IsNear v' p)
    (e : octantCube v o = octantCube v' o') :
    faceShare sheets v o p = faceShare sheets v' o' p := by
  simpa [faceShare] using sum_sectorFaces_eq_of_octantCube_eq (neg := fun _ => false) hac hac' hp
    hp' e fun _ => 1

end FloerLinks.Lattice

end
