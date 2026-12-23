/-
When a diffeomorphism of the column level is invisible.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Cleared
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Doubled
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Joined
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Ovals
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Push
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Push.Squeeze
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.RightBall
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Steps
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Transfer
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Transversal

/-!
# The criterion

Tubes on the left take the dual ovals, are slid off the left walls and pushed to the right, where
a diffeomorphism that is the identity there does nothing.  If the images of the pushed ovals
cross the left walls in stages, both the tubes and their images read what is left when the pairs
on the left are erased, so the diffeomorphism is invisible.

## Main results

* `HandleCalculus.Calculus.CrossesInStages.congr`
* `HandleCalculus.Calculus.isInvisibleMap_of_crosses`: the criterion.
-/

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord)
open HandleCalculus.Cerf (IsTubes)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The sphere in the coordinates of which the walls are charted. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {Y : ClosedOrientedManifold 3} {k d : ℕ}

/-- A diffeomorphism after two numbered families is that after each. -/
theorem comp_fin_append {Y' : ClosedOrientedManifold 3} (f : Y.carrier → Y'.carrier)
    (T : Fin d → ℝ × ℂ → Y.carrier) (b : Fin k → ℝ × ℂ → Y.carrier) :
    (fun i => f ∘ Fin.append T b i) = Fin.append (fun i => f ∘ T i) fun i => f ∘ b i := by
  funext i
  induction i using Fin.addCases with
  | left a => simp only [Fin.append_left]
  | right a => simp only [Fin.append_right]

/-- A curve of period `2π` crossing once meets the sphere in one point. -/
theorem CrossesOnceAt.subsingleton {f : Y.carrier → ℝ} {X : Set Y.carrier} {γ : ℝ → Y.carrier}
    (h : CrossesOnceAt f X γ) (hγ : Periodic γ (2 * Real.pi)) :
    (range γ ∩ X).Subsingleton := by
  obtain ⟨s, -, honly, -⟩ := h
  rintro _ ⟨⟨t, rfl⟩, ht⟩ _ ⟨⟨t', rfl⟩, ht'⟩
  obtain ⟨z, rfl⟩ := honly t ht
  obtain ⟨z', rfl⟩ := honly t' ht'
  rw [hγ.int_mul z s, hγ.int_mul z' s]

/-- An injection that is the identity near the spheres keeps the crossings. -/
theorem CrossesInStages.congr {f : Y.carrier → ℝ} {X : Fin k → Set Y.carrier}
    {π : Equiv.Perm (Fin k)} {P : Set (Fin k)} {b : Fin k → ℝ × ℂ → Y.carrier}
    (hb : CrossesInStages f X π P b) (hbc : ∀ l, Continuous (b l)) {U : Set Y.carrier}
    (hU : IsOpen U) (hXU : ∀ l, X l ⊆ U) {g : Y.carrier → Y.carrier} (hg : Injective g)
    (hgU : EqOn g id U) : CrossesInStages f X π P fun l => g ∘ b l := by
  have key : ∀ {y l}, g y ∈ X l → y ∈ X l := fun {y l} hy => by
    have e : g y = y := hg (hgU (hXU l hy))
    rwa [e] at hy
  refine ⟨fun l => ?_, fun l l' hne hP t ht => hb.2 l l' hne hP t (key ht)⟩
  obtain ⟨s, hs, honly, hd⟩ := hb.1 l
  refine ⟨s, ?_, fun t ht => honly t (key ht), ?_⟩
  · show g (b l (s, 0)) ∈ X (π l)
    rw [hgU (hXU _ hs)]
    exact hs
  · refine (EventuallyEq.deriv_eq ?_).trans_ne hd
    filter_upwards [((hbc l).comp (f := fun t : ℝ => (t, (0 : ℂ)))
      (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hXU _ hs))] with t ht
    exact congrArg f (hgU ht)

/-- An isotopy inside a set keeps it at all times. -/
theorem exists_isotopy_mapsTo {U : Set Y.carrier} {h : Y.carrier → Y.carrier}
    (hh : Canon.IsIsotopicToIdIn (𝓡 3) U h) :
    ∃ Φ : ℝ → Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × Y.carrier => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ ⇑(Φ 1) = h ∧ ∀ t, MapsTo (Φ t) U U := by
  obtain ⟨Φ, hΦ, -, h0, h1, K, -, hKU, hK⟩ := hh
  refine ⟨Φ, hΦ, h0, h1, fun t x hx => ?_⟩
  by_contra hn
  have e : Φ t x = x := (Φ t).injective (hK t _ fun hm => hn (hKU hm))
  exact hn (e.symm ▸ hx)

variable {F : Canon.SpatialFramedLink} {ψ : SphereThree → Y.carrier}

/-- Maps which agree near the cores with readable tubes are readable and have their framed
cores. -/
theorem _root_.HandleCalculus.IsReadable.congr_germ {T T' : Fin d → ℝ × ℂ → Y.carrier}
    (hr : IsReadable F ψ T)
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T' i))
    (hp : ∀ i t w, T' i (t + 2 * Real.pi, w) = T' i (t, w))
    (h : ∀ i s, T' i =ᶠ[𝓝 (s, (0 : ℂ))] T i) :
    IsReadable F ψ T' ∧ ∀ i t, coreBand T' i t = coreBand T i t := by
  have e : ∀ i s, T' i (s, 0) = T i (s, 0) := fun i s => (h i s).eq_of_nhds
  refine ⟨⟨⟨hs, hp, fun i s => ?_, fun i l s t he => hr.cores.injective i l s t (by
    rwa [e, e] at he)⟩, fun i s => e i s ▸ hr.mem i s⟩, fun i t => ?_⟩
  · rw [(h i s).mfderiv_eq]
    exact hr.cores.mfderiv_bijective i s
  · exact Bundle.TotalSpace.ext (e i _)
      (heq_of_eq (DFunLike.congr_fun (h i _).mfderiv_eq ((0 : ℝ), (1 : ℂ))))

/-- The identity and the conjugation are smooth. -/
theorem contMDiff_conj_or_id {c : ℂ → ℂ} (hc : c = id ∨ c = starRingEnd ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c := by
  rcases hc with rfl | rfl
  exacts [contMDiff_id, Complex.conjCLE.contDiff.contMDiff]

/-- The identity and the conjugation fix zero. -/
theorem apply_zero_of_conj {c : ℂ → ℂ} (hc : c = id ∨ c = starRingEnd ℂ) : c 0 = 0 := by
  rcases hc with rfl | rfl
  exacts [rfl, map_zero _]

/-- A normal coordinate reflected in the framing direction keeps tubes and their framed cores. -/
theorem isTubes_comp_conj {T : Fin d → ℝ × ℂ → Y.carrier} (hT : IsTubes T) {c : Fin d → ℂ → ℂ}
    (hc : ∀ i, c i = id ∨ c i = starRingEnd ℂ) :
    IsTubes (fun i p => T i (p.1, c i p.2)) ∧
      ∀ i t, coreBand (fun i p => T i (p.1, c i p.2)) i t = coreBand T i t := by
  have hlin : ∀ i, ∃ L : ℂ ≃L[ℝ] ℂ, c i = ⇑L ∧ L 1 = 1 := fun i => by
    rcases hc i with h | h
    · exact ⟨.refl ℝ ℂ, h, rfl⟩
    · exact ⟨Complex.conjCLE, h.trans (funext fun z => rfl), by simp⟩
  choose L hL hL1 using hlin
  let P : Fin d → (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := fun i =>
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (L i)
  have e : (fun i p => T i (p.1, c i p.2)) = fun i => T i ∘ P i :=
    funext fun i => funext fun p => by simp [P, hL]
  have hP : ∀ i p, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (P i) p :=
    fun i p => (contMDiff_fst.prodMk ((L i).contDiff.contMDiff.comp contMDiff_snd)) p
  have hd : ∀ i p v, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ P i) p v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (P i p) (P i v) := fun i p v => by
    rw [mfderiv_comp_apply p ((hT.contMDiff i).mdifferentiableAt (by simp))
      ((hP i p).mdifferentiableAt (by simp))]
    have hPd : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (P i) p = (P i : ℝ × ℂ →L[ℝ] ℝ × ℂ) := by
      rw [mfderiv_eq_fderiv, (P i).fderiv]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hPd
    exact congrArg _ (DFunLike.congr_fun hPd v)
  rw [e]
  refine ⟨⟨fun i p => (hT.contMDiff i (P i p)).comp p (hP i p), fun i t w => ?_, fun i p => ?_,
    fun i l s t w w' he => ?_⟩, fun i t => ?_⟩
  · exact hT.periodic i t (L i w)
  · rw [show ⇑(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ P i) p) =
      ⇑(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (P i p)) ∘ P i from funext (hd i p)]
    exact (hT.mfderiv_bijective i (P i p)).comp (P i).bijective
  · obtain ⟨rfl, hw, hn⟩ := hT.injective i l s t (L i w) (L l w') he
    exact ⟨rfl, (L i).injective hw, hn⟩
  · have e0 : P i (2 * Real.pi * t, 0) = (2 * Real.pi * t, 0) := by simp [P]
    refine Bundle.TotalSpace.ext (congrArg (T i) e0) (heq_of_eq ?_)
    refine (hd i _ _).trans ?_
    rw [e0]
    exact congrArg _ (Prod.ext rfl (hL1 i))

variable {A : E4 ≃ₗᵢ[ℝ] E4} {α β m : ℝ → ℝ} {j : Y.carrier → E4}
  {σ : Fin k → ℝ × ℂ → Y.carrier} {Y₂ : ClosedOrientedManifold 3} {j₂ : Y₂.carrier → E4}
  {ψ₂ : SphereThree → Y₂.carrier} {σ₂ : Fin (k + k) → ℝ × ℂ → Y₂.carrier}

/-- What the criterion asks of a diffeomorphism `φ` fixed on the right, for the ovals `b`, of period
`2π`, moved by `g`: however `φ` is changed by a map `r` keeping the walls, the images of the moved
ovals cross the left walls in stages and meet them in finitely many points. -/
def CarriesCrossings (k : ℕ) (j : Y.carrier → E4) (j₂ : Y₂.carrier → E4)
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) (g : Y₂.carrier → Y₂.carrier)
    (b : Fin k → ℝ × ℂ → Y₂.carrier) : Prop :=
  ∀ (r : Y.carrier → Y.carrier) (φ₂ : Y₂.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y₂.carrier),
    (∀ l, r '' leftWall k j l = leftWall k j l) →
    (∀ y y₂, (secondCoord (j y)).re < 0 → j₂ y₂ = j y → j₂ (φ₂ y₂) = j (r (φ y))) →
      (∃ π P, CrossesInStages (planeHeight j₂) (leftWall k j₂) π P fun l => φ₂ ∘ g ∘ b l) ∧
      ∀ l l', ((range fun t => φ₂ (g (b l (t, 0)))) ∩ leftWall k j₂ l').Finite

variable (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
  (h₂ : IsColumnLevel k (pairCentre k) Y₂ j₂ A ψ₂ σ₂ α β m)

omit h h₂ in
/-- The coordinates in the plane are continuous. -/
theorem continuous_secondCoord_comp {M : ClosedOrientedManifold 3} {i : M.carrier → E4}
    (hi : Continuous i) : Continuous fun y => secondCoord (i y) :=
  Kirby.DottedCircle.contDiff_secondCoord.continuous.comp hi

omit h h₂ in
/-- Regions left of a line are open. -/
theorem isOpen_leftRegion {M : ClosedOrientedManifold 3} {i : M.carrier → E4} (hi : Continuous i)
    (η : ℝ) : IsOpen (leftRegion i η) :=
  isOpen_lt (Complex.continuous_re.comp (continuous_secondCoord_comp hi)) continuous_const

include h₂ in
/-- The cores of the ovals lie in the image of the exterior. -/
theorem oval_mem_exteriorImage {b : Fin k → ℝ × ℂ → Y₂.carrier} (hb : IsOvalSystem k A ψ₂ b)
    (l : Fin k) (t : ℝ) : b l (t, 0) ∈ exteriorImage (roundFramedLink h₂.circles) ψ₂ := by
  obtain ⟨⟨q, hq, e⟩, hne⟩ := (crosses_ovals h₂ hb).2.2 l t
  obtain ⟨x, hx⟩ : q ∈ range Canon.toSphereThree := by
    rw [Canon.range_toSphereThree]
    exact fun hn => hne (e ▸ congrArg ψ₂ hn)
  exact ⟨x, fun hm => hq (hx ▸ mem_image_of_mem _ hm), by
    show ψ₂ (Canon.toSphereThree x) = _
    rw [hx, e]⟩

omit h h₂ in
/-- The left walls are closed. -/
theorem isClosed_leftWalls {M : ClosedOrientedManifold 3} {i : M.carrier → E4}
    (hi : Continuous i) : IsClosed (⋃ l, leftWall k i l) :=
  isClosed_iUnion_of_finite fun _ =>
    (isClosed_eq (Complex.continuous_im.comp (continuous_secondCoord_comp hi))
      continuous_const).inter
      (isClosed_le (Complex.continuous_re.comp (continuous_secondCoord_comp hi)) continuous_const)

include h₂ in
/-- The left walls with closed curves form a closed set. -/
theorem isClosed_walls_union_cores {g : Y₂.carrier → Y₂.carrier}
    {T : Fin d → ℝ × ℂ → Y₂.carrier} (hc : ∀ i, Continuous (g ∘ T i))
    (hp : ∀ i t w, g (T i (t + 2 * Real.pi, w)) = g (T i (t, w))) :
    IsClosed ((⋃ l, leftWall k j₂ l) ∪ ⋃ i, range fun s : ℝ => g (T i (s, 0))) := by
  refine IsClosed.union (isClosed_leftWalls h₂.isLevelCopy.1.continuous)
    (isClosed_iUnion_of_finite fun i => ?_)
  exact ((show Periodic (fun s : ℝ => g (T i (s, 0))) (2 * Real.pi) from
      fun s => hp i s 0).compact_of_continuous Real.two_pi_pos.ne'
      ((hc i).comp (continuous_id.prodMk continuous_const))).isClosed

include h h₂

/-- Images of tubes read as the images of the tubes beside the ovals after the slides. -/
theorem areMoveRelated_carried {T T₁ : Fin d → ℝ × ℂ → Y.carrier}
    (hjoin : AreTubeJoined T T₁)
    {b : Fin k → ℝ × ℂ → Y₂.carrier} {c : Fin d → ℂ → ℂ}
    {H : ℝ → Fin d → ℝ × ℂ → Y₂.carrier} {T' : Fin d → ℝ × ℂ → Y₂.carrier}
    (hc : ∀ i, c i = id ∨ c i = starRingEnd ℂ)
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, IsTubes (H u)) (hHleft : ∀ u i p, H u i p ∈ leftRegion j₂ (1 / 32))
    (hH0 : ∀ i p, j₂ (H 0 i p) = j (T₁ i (p.1, c i p.2)))
    (hb : IsOvalSystem k A ψ₂ b) (hX₀ : IsTubes (Fin.append (H 1) b))
    (hX' : IsTubes (Fin.append T' b))
    (hsteps : AreStepRelated (tubeNode k (pairCentre k) j₂ (Fin.append (H 1) b))
      (tubeNode k (pairCentre k) j₂ (Fin.append T' b)))
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) {r : Y.carrier → Y.carrier}
    (hrI : Canon.IsIsotopicToIdIn (𝓡 3) univ r)
    {φ' : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier} (hφr : ∀ y, φ' y = r (φ y))
    (hfix : ∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → φ' y = y)
    {φ₂ : Y₂.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y₂.carrier}
    (hfix₂ : ∀ y₂, -(1 / 32) ≤ (secondCoord (j₂ y₂)).re → φ₂ y₂ = y₂)
    (hext : ∀ y y₂, (secondCoord (j y)).re < 0 → j₂ y₂ = j y → j₂ (φ₂ y₂) = j (φ' y))
    (hr : IsReadable (roundFramedLink h.circles) ψ fun i => φ ∘ T i) {f : Y₂.carrier → Y₂.carrier}
    (hf : Canon.IsIsotopicToIdIn (𝓡 3) univ f)
    (hrf : IsReadable (roundFramedLink h₂.circles) ψ₂ fun i => φ₂ ∘ f ∘ Fin.append T' b i) :
    AreMoveRelated (readPair h.gluing hr) (pairDots (isApart_readLink h.gluing hr))
      (readPair h₂.gluing hrf) (pairDots (isApart_readLink h₂.gluing hrf)) := by
  have hτ := hasTubeFramings_roundTube h.circles
  have hτ₂ := hasTubeFramings_roundTube h₂.circles
  have hcj := h₂.isLevelCopy.1.continuous
  have hφ₂left : MapsTo φ₂ (leftRegion j₂ (1 / 32)) (leftRegion j₂ (1 / 32)) := fun y hy => by
    by_contra hn
    have e : φ₂ y = y := φ₂.injective (hfix₂ _ (not_lt.1 hn))
    exact hn (e.symm ▸ hy)
  -- a small isotopy makes the images of the ovals and of the moved tubes readable
  obtain ⟨ha, hha, hra⟩ := exists_isotopic_isReadable h₂.gluing (ι := Unit)
    (isOpen_leftRegion hcj (1 / 32)) (fun _ => φ₂) (T := fun _ => Fin.append (H 1) b)
    (fun _ => hX₀) fun _ i _ s hbad => by
      by_contra hn
      rw [hfix₂ _ (not_lt.1 hn)] at hbad
      induction i using Fin.addCases with
      | left a => exact hn (by rw [Fin.append_left]; exact hHleft 1 a (s, 0))
      | right a => exact hbad (by rw [Fin.append_right]; exact oval_mem_exteriorImage h₂ hb a s)
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦleft⟩ := exists_isotopy_mapsTo hha
  obtain ⟨G, hG, hGt, hGj⟩ := exists_lifted_family h₂ h
    (H := fun u i => Φ u ∘ H u i)
    (fun i => hΦ.comp (contMDiff_fst.prodMk (hH i))) (fun u => isTubes_comp_diffeomorph (hHt u) _)
    fun u i p => by
      have hl : (secondCoord (j₂ (Φ u (H u i p)))).re < -(1 / 32) := hΦleft u (hHleft u i p)
      exact exists_eq_of_left' h h₂ (hl.trans (by norm_num))
  have hG0 : G 0 = fun i p => T₁ i (p.1, c i p.2) := funext fun i => funext fun p =>
    h.isLevelCopy.2.1.injective (by rw [hGj, comp_apply, hΦ0, hH0])
  have hGleft : ∀ i p, G 1 i p ∈ leftRegion j (1 / 32) := fun i p => by
    show (secondCoord (j (G 1 i p))).re < _
    rw [hGj]
    exact hΦleft 1 (hHleft 1 i p)
  have hφ'left : MapsTo φ' (leftRegion j (1 / 32)) (leftRegion j (1 / 32)) := fun y hy => by
    by_contra hn
    have e : φ' y = y := φ'.injective (hfix _ (not_lt.1 hn))
    exact hn (e.symm ▸ hy)
  -- the chain in the level over one column
  have hcc : ∀ {X : Fin d → ℝ × ℂ → Y.carrier}, IsTubes X →
      IsTubes fun i p => X i (p.1, c i p.2) := fun {X} hX => by
    exact (isTubes_comp_conj hX hc).1
  obtain ⟨K, hK, hKt, hK0, hK1⟩ := hjoin
  have hTc : AreTubeJoined (fun i p => T i (p.1, c i p.2)) fun i p => T₁ i (p.1, c i p.2) :=
    ⟨fun u i p => K u i (p.1, c i p.2),
      fun i => (hK i).comp (contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
        ((contMDiff_conj_or_id (hc i)).comp (contMDiff_snd.comp contMDiff_snd)))),
      fun u => hcc (hKt u), by simp only [hK0], by simp only [hK1]⟩
  have hbandc : ∀ i t, coreBand (fun i => φ ∘ T i) i t =
      coreBand (fun i => φ ∘ fun p => T i (p.1, c i p.2)) i t := fun i t =>
    ((isTubes_comp_conj (isTubes_comp_diffeomorph (hK0 ▸ hKt 0 : IsTubes T) φ) hc).2 i t).symm
  have hrc : IsReadable (roundFramedLink h.circles) ψ fun i => φ ∘ fun p => T i (p.1, c i p.2) :=
    ⟨(isTubes_comp_diffeomorph (hcc (hK0 ▸ hKt 0)) φ).isCores, fun i s => by
      show φ (T i (s, c i 0)) ∈ _
      rw [apply_zero_of_conj (hc i)]
      exact hr.mem i s⟩
  have hrG : IsReadable (roundFramedLink h.circles) ψ fun i => φ' ∘ G 1 i := by
    refine ⟨(isTubes_comp_diffeomorph (hGt 1) φ').isCores, fun i s => ?_⟩
    have hl : (secondCoord (j (G 1 i (s, 0)))).re < 0 :=
      lt_trans (hGleft i (s, 0)) (by norm_num)
    have hl' : (secondCoord (j (φ' (G 1 i (s, 0))))).re < 0 :=
      lt_trans (hφ'left (hGleft i (s, 0))) (by norm_num)
    have e := hext _ (Φ 1 (H 1 i (s, 0))) hl (hGj 1 i (s, 0)).symm
    refine (mem_exteriorImage_iff_of_left h h₂ e hl').1 ?_
    have := (hra ()).mem (Fin.castAdd k i) s
    simp only [Fin.append_left, comp_apply, Diffeomorph.coe_trans] at this
    rwa [hΦ1]
  have e₁ : AreMoveRelated (readPair h.gluing hr) (pairDots (isApart_readLink h.gluing hr))
      (readPair h.gluing hrG) (pairDots (isApart_readLink h.gluing hrG)) := by
    refine (areReadRelated_of_coreBand_eq h.gluing hbandc hr hrc).trans ?_
    have j₁ := (hTc.comp_diffeomorph φ).comp_isotopic (U := univ) Canon.IsIsotopicToIdIn.id hrI
    have j₂' : AreTubeJoined (fun i => φ' ∘ fun p => T₁ i (p.1, c i p.2)) fun i => φ' ∘ G 1 i :=
      (show AreTubeJoined (fun i p => T₁ i (p.1, c i p.2)) (G 1) from
        ⟨G, hG, hGt, hG0, rfl⟩).comp_diffeomorph φ'
    have em : (fun i => r ∘ φ ∘ fun p : ℝ × ℂ => T₁ i (p.1, c i p.2)) =
        fun i => φ' ∘ fun p : ℝ × ℂ => T₁ i (p.1, c i p.2) :=
      funext fun i => funext fun p => (hφr _).symm
    rw [em] at j₁
    simp only [id_comp] at j₁
    exact j₁.areReadRelated_trans h.gluing hτ j₂' hrc hrG
  -- the right pairs are erased
  obtain ⟨hovL, hovR, -⟩ := crosses_ovals h₂ hb
  have hbc : ∀ l, Continuous (b l) := fun l => by
    simpa only [Fin.append_right] using (hX₀.contMDiff (Fin.natAdd d l)).continuous
  have hsplit : ∀ (f : Y₂.carrier → Y₂.carrier) (X : Fin d → ℝ × ℂ → Y₂.carrier),
      (fun i => f ∘ Fin.append X b i) = Fin.append (fun i => f ∘ X i) fun l => f ∘ b l :=
    fun f X => comp_fin_append f X b
  set f₀ : Y₂.carrier → Y₂.carrier := φ₂ ∘ ha
  have hf₀r : CrossesInStages (planeHeight j₂) (rightWall k j₂) (Equiv.refl _) univ
      fun l => f₀ ∘ b l :=
    hovR.congr hbc (isOpen_lt (continuous_const (y := -(1 / 32 : ℝ)))
      (Complex.continuous_re.comp (continuous_secondCoord_comp hcj))) (fun l y hy => by
        show -(1 / 32 : ℝ) < (secondCoord (j₂ y)).re
        linarith [hy.2]) (φ₂.injective.comp hha.bijective.1)
      fun y (hy : -(1 / 32 : ℝ) < (secondCoord (j₂ y)).re) => by
      show φ₂ (ha y) = y
      rw [hha.apply_of_notMem (fun hm => hy.not_gt hm), hfix₂ _ hy.le]
  have hX₀' : IsReadable (roundFramedLink h₂.circles) ψ₂
      (Fin.append (fun i => f₀ ∘ H 1 i) fun l => f₀ ∘ b l) := by
    rw [← hsplit]
    exact hra ()
  have e₂ := areMoveRelated_doubled h h₂ (T := fun i => φ' ∘ G 1 i)
    (T₂ := fun i => f₀ ∘ H 1 i) (fun i p => hφ'left (hGleft i p)) (fun i p => by
      show j₂ (φ₂ (ha (H 1 i p))) = j (φ' (G 1 i p))
      refine hext _ _ (lt_trans (hGleft i p) (by norm_num)) ?_
      rw [hGj, ← hΦ1]
      rfl) hf₀r hrG hX₀'
  -- the slides, read after one isotopy
  obtain ⟨hu, hhu, hru⟩ := exists_isotopic_isReadable h₂.gluing (ι := Bool) isOpen_univ
    (fun _ => φ₂) (m := fun _ => d + k)
    (T := fun x => bif x then Fin.append (H 1) b else Fin.append T' b)
    (fun x => by cases x <;> [exact hX'; exact hX₀]) fun _ _ _ _ _ => mem_univ _
  have hru₀ : IsReadable (roundFramedLink h₂.circles) ψ₂
      fun i => (hu.trans φ₂) ∘ Fin.append (H 1) b i := hru true
  have hru₁ : IsReadable (roundFramedLink h₂.circles) ψ₂
      fun i => (hu.trans φ₂) ∘ Fin.append T' b i := hru false
  have e₃ := ((AreTubeJoined.refl hX₀).comp_isotopic hha hhu).comp_diffeomorph φ₂
    |>.areReadRelated h₂.gluing hτ₂ (hra ()) hru₀
  have e₄ := areMoveRelated_of_areStepRelated h₂ (hu.trans φ₂) hX₀ hX' hsteps hru₀ hru₁
  have e₂' := areReadRelated_of_coreBand_eq h₂.gluing (fun i t =>
    congrArg (fun X => coreBand X i t) (hsplit f₀ (H 1)).symm) hX₀' (hra ())
  exact e₁.trans (e₂.trans (e₂'.trans (e₃.trans
    (e₄.trans (((AreTubeJoined.refl hX').comp_isotopic hhu hf).comp_diffeomorph φ₂
      |>.areReadRelated h₂.gluing hτ₂ hru₁ hrf)))))

/-- **One evaluation.**  Tubes in the left region, cleared and pushed, and their images under a
diffeomorphism fixed on the right. -/
theorem areMoveRelated_evaluated {T T₁ : Fin d → ℝ × ℂ → Y.carrier}
    (hjoin : AreTubeJoined T T₁)
    {b : Fin k → ℝ × ℂ → Y₂.carrier} {c : Fin d → ℂ → ℂ}
    {H : ℝ → Fin d → ℝ × ℂ → Y₂.carrier} {T' : Fin d → ℝ × ℂ → Y₂.carrier}
    (hc : ∀ i, c i = id ∨ c i = starRingEnd ℂ)
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, IsTubes (H u)) (hHleft : ∀ u i p, H u i p ∈ leftRegion j₂ (1 / 32))
    (hH0 : ∀ i p, j₂ (H 0 i p) = j (T₁ i (p.1, c i p.2)))
    (hb : IsOvalSystem k A ψ₂ b) (hX₀ : IsTubes (Fin.append (H 1) b))
    (hX' : IsTubes (Fin.append T' b))
    (hsteps : AreStepRelated (tubeNode k (pairCentre k) j₂ (Fin.append (H 1) b))
      (tubeNode k (pairCentre k) j₂ (Fin.append T' b)))
    {g : Y₂.carrier → Y₂.carrier} (hg : Canon.IsIsotopicToIdIn (𝓡 3) univ g)
    (hgT : ∀ i s, -(1 / 32) < planeAbscissa j₂ (g (T' i (s, 0))) ∧
      g (T' i (s, 0)) ∈ exteriorImage (roundFramedLink h₂.circles) ψ₂)
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) {r : Y.carrier → Y.carrier}
    (hrI : Canon.IsIsotopicToIdIn (𝓡 3) univ r)
    {φ' : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier} (hφr : ∀ y, φ' y = r (φ y))
    (hfix : ∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → φ' y = y)
    {φ₂ : Y₂.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y₂.carrier}
    (hfix₂ : ∀ y₂, -(1 / 32) ≤ (secondCoord (j₂ y₂)).re → φ₂ y₂ = y₂)
    (hext : ∀ y y₂, (secondCoord (j y)).re < 0 → j₂ y₂ = j y → j₂ (φ₂ y₂) = j (φ' y))
    {π : Equiv.Perm (Fin k)} {P : Set (Fin k)}
    (hcross : CrossesInStages (planeHeight j₂) (leftWall k j₂) π P fun l => φ₂ ∘ g ∘ b l)
    (hwall : ∀ l l' t, φ₂ (g (b l (t, 0))) ∈ leftWall k j₂ l' →
      φ₂ (g (b l (t, 0))) ∈ exteriorImage (roundFramedLink h₂.circles) ψ₂)
    (hr : IsReadable (roundFramedLink h.circles) ψ fun i => φ ∘ T i) :
    ∃ (b' : Fin k → ℝ × ℂ → Y₂.carrier) (π' : Equiv.Perm (Fin k)) (P' : Set (Fin k)),
      CrossesInStages (planeHeight j₂) (leftWall k j₂) π' P' b' ∧
      ∃ hr' : IsReadable (roundFramedLink h₂.circles) ψ₂
          (Fin.append (fun i => g ∘ T' i) b'),
        AreMoveRelated (readPair h.gluing hr) (pairDots (isApart_readLink h.gluing hr))
          (readPair h₂.gluing hr') (pairDots (isApart_readLink h₂.gluing hr')) := by
  have hcj := h₂.isLevelCopy.1.continuous
  have hbc : ∀ l, Continuous (b l) := fun l => by
    simpa only [Fin.append_right] using (hX₀.contMDiff (Fin.natAdd d l)).continuous
  -- the cores are pushed to the right, and the images of the ovals are moved off the cores
  set W : Set Y₂.carrier :=
    (⋃ l, leftWall k j₂ l) ∪ ⋃ i, range fun s : ℝ => g (T' i (s, 0))
  have hgX' := isTubes_comp_diffeomorph hX' (hg.exists_diffeomorph.choose)
  have hW : IsClosed W := isClosed_walls_union_cores h₂ (by
    intro i
    exact hg.contMDiff.continuous.comp (by
      simpa only [Fin.append_left] using (hX'.contMDiff (Fin.castAdd k i)).continuous))
    fun i t w => congrArg g (by
      simpa only [Fin.append_left] using hX'.periodic (Fin.castAdd k i) t w)
  rw [hg.exists_diffeomorph.choose_spec] at hgX'
  obtain ⟨hd, hhd, hrd⟩ := exists_isotopic_isReadable h₂.gluing (ι := Unit)
    (hW.preimage φ₂.continuous).isOpen_compl (fun _ => φ₂)
    (T := fun _ i => g ∘ Fin.append T' b i) (fun _ => hgX') fun _ i _ s hbad hm => by
      induction i using Fin.addCases with
      | left a =>
        simp only [comp_apply, Fin.append_left] at hbad
        rw [hfix₂ _ (hgT a s).1.le] at hbad
        exact hbad (hgT a s).2
      | right a =>
        simp only [comp_apply, Fin.append_right, mem_preimage] at hbad hm
        rcases hm with hm | hm
        · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
          exact hbad (hwall a l s hl)
        · obtain ⟨i', s', e⟩ := mem_iUnion.1 hm
          have e' : g (T' i' (s', 0)) = g (b a (s, 0)) :=
            φ₂.injective ((hfix₂ _ (hgT i' s').1.le).trans e)
          have := hgX'.injective (Fin.castAdd k i') (Fin.natAdd d a) s' s 0 0
            (by simpa only [comp_apply, Fin.append_left, Fin.append_right] using e')
          have := congrArg Fin.val this.1
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
  set f₁ : Y₂.carrier → Y₂.carrier := φ₂ ∘ hd
  have hfW : ∀ y ∈ φ₂ ⁻¹' W, hd =ᶠ[𝓝 y] id := fun y hy => hhd.eventually_eq_self fun hm => hm hy
  have hgerm : ∀ i s, Fin.append (fun i => g ∘ T' i) (fun l => f₁ ∘ g ∘ b l) i
      =ᶠ[𝓝 (s, (0 : ℂ))] (hd.trans φ₂) ∘ g ∘ Fin.append T' b i := by
    intro i s
    induction i using Fin.addCases with
    | left a =>
      simp only [Fin.append_left]
      have hc' : ContinuousAt (g ∘ T' a) (s, 0) := (hg.contMDiff.continuous.comp
        (by simpa only [Fin.append_left] using
          (hX'.contMDiff (Fin.castAdd k a)).continuous)).continuousAt
      have hy : g (T' a (s, 0)) ∈ φ₂ ⁻¹' W := by
        show φ₂ _ ∈ W
        rw [hfix₂ _ (hgT a s).1.le]
        exact Or.inr (mem_iUnion.2 ⟨a, s, rfl⟩)
      filter_upwards [hc'.eventually (hfW _ hy), hc'.preimage_mem_nhds
        ((isOpen_lt (continuous_const (y := -(1 / 32 : ℝ)))
          (Complex.continuous_re.comp (continuous_secondCoord_comp hcj))).mem_nhds (hgT a s).1)]
        with p hp hp'
      show g (T' a p) = φ₂ (hd (g (T' a p)))
      rw [show hd (g (T' a p)) = g (T' a p) from hp]
      exact (hfix₂ _ hp'.le).symm
    | right a => simp only [Fin.append_right]; rfl
  obtain ⟨hrF, hbandF⟩ := (hrd ()).congr_germ
    (T' := Fin.append (fun i => g ∘ T' i) fun l => f₁ ∘ g ∘ b l) (fun i => by
    induction i using Fin.addCases with
    | left a =>
      simp only [Fin.append_left]
      exact hg.contMDiff.comp (by
        simpa only [Fin.append_left] using hX'.contMDiff (Fin.castAdd k a))
    | right a =>
      simp only [Fin.append_right]
      exact φ₂.contMDiff.comp (hhd.contMDiff.comp (hg.contMDiff.comp (by
        simpa only [Fin.append_right] using hX'.contMDiff (Fin.natAdd d a)))))
    (fun i t w => by
    induction i using Fin.addCases with
    | left a =>
      simp only [Fin.append_left, comp_apply]
      exact congrArg g (by simpa only [Fin.append_left] using hX'.periodic (Fin.castAdd k a) t w)
    | right a =>
      simp only [Fin.append_right, comp_apply]
      exact congrArg (fun y => f₁ (g y)) (by
        simpa only [Fin.append_right] using hX'.periodic (Fin.natAdd d a) t w)) hgerm
  refine ⟨fun l => f₁ ∘ g ∘ b l, π, P, ?_, hrF, ?_⟩
  · have : (fun l => f₁ ∘ g ∘ b l) = fun l => (φ₂ ∘ hd ∘ φ₂.symm) ∘ (φ₂ ∘ g ∘ b l) := by
      funext l p; simp [f₁]
    rw [this]
    have hO : IsOpen {z | hd =ᶠ[𝓝 (φ₂.symm z)] id} :=
      isOpen_setOfPred_eventually_nhds.preimage φ₂.symm.continuous
    refine hcross.congr (fun l => φ₂.continuous.comp (hg.contMDiff.continuous.comp (hbc l)))
      hO (fun l y hy => hfW _ (by
        show φ₂ (φ₂.symm y) ∈ W
        rw [φ₂.apply_symm_apply]
        exact Or.inl (mem_iUnion.2 ⟨l, hy⟩))) ?_ fun y hy => ?_
    · exact φ₂.injective.comp (hhd.bijective.1.comp φ₂.symm.injective)
    · show φ₂ (hd (φ₂.symm y)) = y
      rw [hy.eq_of_nhds, id, φ₂.apply_symm_apply]
  · exact (areMoveRelated_carried h h₂ hjoin hc hH hHt hHleft hH0 hb hX₀ hX' hsteps φ
      hrI hφr hfix hfix₂ hext hr ((hhd.mono (subset_univ _)).comp hg) (hrd ())).trans
      (areReadRelated_of_coreBand_eq h₂.gluing (fun i t => (hbandF i t).symm) (hrd ()) hrF)

/-- **The criterion.**  A diffeomorphism fixed on the right is invisible if it carries the
crossings of all pushed ovals. -/
theorem isInvisibleMap_of_crosses {W : Fin k → S2 × ℝ → Y.carrier} (hW : IsSphereFamily W)
    (hcore : ∀ l, core (W l) = leftWall k j l) (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hfix : ∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → φ y = y)
    (hcarry : ∀ (b : Fin k → ℝ × ℂ → Y₂.carrier) (g : Y₂.carrier → Y₂.carrier),
      IsOvalSystem k A ψ₂ b → Canon.IsIsotopicToIdIn (𝓡 3) (⋃ l, leftWall k j₂ l)ᶜ g →
      (∀ i i' : Fin k, (i' : ℕ) = i + 1 → ∀ l, ((l = i ∨ l = i') →
          CrossesOnceAt (planeAbscissa j₂) (linkWall k j₂ i i') fun t => g (b l (t, 0))) ∧
        (l ≠ i → l ≠ i' → ∀ t, g (b l (t, 0)) ∉ linkWall k j₂ i i')) →
      (∀ l, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (b l) ∧
        ∀ t w, b l (t + 2 * Real.pi, w) = b l (t, w)) →
        CarriesCrossings k j j₂ φ g b) :
    IsInvisibleMap h.gluing φ := by
  intro d T hT hr hr'
  obtain ⟨K, hK, hKt, hK0, hK1⟩ := exists_squeezed h hT
  have hjoin : AreTubeJoined T (K 1) := ⟨K, hK, hKt, hK0, rfl⟩
  obtain ⟨L, -, hLt, hLj⟩ := exists_lifted_family h h₂ (H := fun _ => K 1)
    (fun i => ((hKt 1).contMDiff i).comp contMDiff_snd) (fun _ => hKt 1) fun _ i p =>
      exists_eq_of_left h h₂ (lt_trans (hK1 i p) (by norm_num))
  obtain ⟨b, c, H, T', hc, hH, hHt, hHleft, hH0, hb, hX₀, hX', hsteps, hclean⟩ :=
    h₂.exists_cleared (hLt 0) fun i p => by
      show (secondCoord (j₂ (L 0 i p))).re < _
      rw [hLj]
      exact hK1 i p
  have hH0' : ∀ i p, j₂ (H 0 i p) = j (K 1 i (p.1, c i p.2)) := fun i p => by rw [hH0, hLj]
  have hbc : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (b l) ∧
      ∀ t w, b l (t + 2 * Real.pi, w) = b l (t, w) := fun l =>
    ⟨by simpa only [Fin.append_right] using hX'.contMDiff (Fin.natAdd d l),
      fun t w => by simpa only [Fin.append_right] using hX'.periodic (Fin.natAdd d l) t w⟩
  obtain ⟨g, hg, hgT, hglink⟩ := exists_push h₂ hb
    (by
      have : IsTubes fun i => Fin.append T' b (Fin.castAdd k i) :=
        ⟨fun i => hX'.contMDiff _, fun i => hX'.periodic _, fun i => hX'.mfderiv_bijective _,
          fun i l s t w w' e => ⟨Fin.castAdd_injective _ _ (hX'.injective _ _ s t w w' e).1,
            (hX'.injective _ _ s t w w' e).2⟩⟩
      simpa only [Fin.append_left] using this : IsTubes T') fun i s l => (hclean i s l).1
  -- the tubes themselves
  have hfixg : ∀ y ∈ ⋃ l, leftWall k j₂ l, g =ᶠ[𝓝 y] id := fun y hy =>
    hg.eventually_eq_self fun hn => hn hy
  obtain ⟨b₁, π₁, P₁, hb₁, hr₁, e₁⟩ := areMoveRelated_evaluated h h₂ (T := T) hjoin hc hH hHt
    hHleft hH0' hb hX₀ hX' hsteps (hg.mono (subset_univ _)) hgT
    (Diffeomorph.refl (𝓡 3) Y.carrier ∞) Canon.IsIsotopicToIdIn.id
    (φ' := Diffeomorph.refl (𝓡 3) Y.carrier ∞) (fun _ => rfl) (fun _ _ => rfl)
    (φ₂ := Diffeomorph.refl (𝓡 3) Y₂.carrier ∞) (fun _ _ => rfl) (fun _ _ _ e => e)
    ((crosses_ovals h₂ hb).1.congr (fun l => (hbc l).1.continuous) (U := {y | ⇑g =ᶠ[𝓝 y] id})
      isOpen_setOfPred_eventually_nhds (fun l y hy => hfixg y (mem_iUnion.2 ⟨l, hy⟩))
      (g := g) g.injective fun y hy => hy.eq_of_nhds)
    (fun l l' t ht => by
      have e : g (b l (t, 0)) = b l (t, 0) :=
        g.injective (hg.apply_of_notMem fun hn => hn (mem_iUnion.2 ⟨l', ht⟩))
      show g (b l (t, 0)) ∈ _
      rw [e]
      exact oval_mem_exteriorImage h₂ hb l t) hr
  -- the images
  obtain ⟨φ₀, hφ₀fix, hφ₀⟩ := exists_leftExtension h h₂ φ hfix
  have hfinite := (hcarry b g hb hg hglink hbc id φ₀ (fun l => image_id _) hφ₀).2
  set S : Set Y₂.carrier := ⋃ l, ⋃ l', (range fun t => φ₀ (g (b l (t, 0)))) ∩ leftWall k j₂ l'
  have : Nonempty Y.carrier := ⟨ψ SphereThree.northPole⟩
  set Q : Set Y.carrier := (fun z => invFun j (j₂ z)) '' S ∩ ⋃ l, leftWall k j l
  have hQ : Q.Finite :=
    ((finite_iUnion fun l => finite_iUnion fun l' => hfinite l l').image _).inter_of_left _
  obtain ⟨r, hrI, hrW, hrQ⟩ := exists_rotate_walls h hW hcore hQ inter_subset_right
  obtain ⟨R, rfl⟩ := hrI.exists_diffeomorph
  have hfix' : ∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → (φ.trans R) y = y := fun y hy => by
    show R (φ y) = y
    rw [hfix y hy]
    exact hrI.apply_of_notMem (not_lt.2 hy)
  obtain ⟨φ₂, hfix₂, hext⟩ := exists_leftExtension h h₂ (φ.trans R) hfix'
  obtain ⟨π, P, hcross⟩ := (hcarry b g hb hg hglink hbc R φ₂ hrW hext).1
  obtain ⟨b₂, π₂, P₂, hb₂, hr₂, e₂⟩ := areMoveRelated_evaluated h h₂ (T := T) hjoin hc hH hHt
    hHleft hH0' hb hX₀ hX' hsteps (hg.mono (subset_univ _)) hgT φ (hrI.mono (subset_univ _))
    (φ' := φ.trans R) (fun _ => rfl) hfix' hfix₂ hext hcross (fun l l' t ht => by
      have hlt : (secondCoord (j₂ (g (b l (t, 0))))).re < 0 := by
        by_contra hn
        rw [hfix₂ _ (by linarith [not_lt.1 hn])] at ht
        linarith [ht.2, not_lt.1 hn]
      obtain ⟨y, ey⟩ := exists_eq_of_left' h h₂ hlt
      have hy : (secondCoord (j y)).re < 0 := by rw [ey]; exact hlt
      have e := hext y _ hy ey.symm
      have hRy : (secondCoord (j (R (φ y)))).re < 0 := by
        show (secondCoord (j ((φ.trans R) y))).re < 0
        rw [← e]
        linarith [ht.2]
      refine (mem_exteriorImage_iff_of_left h h₂ e hRy).2 ?_
      refine hrQ _ ?_
      have hw : R (φ y) ∈ leftWall k j l' := by
        show _ ∧ _
        rw [show j (R (φ y)) = j₂ (φ₂ (g (b l (t, 0)))) from e.symm]
        exact ht
      obtain ⟨z, hz, ez⟩ := (hrW l').symm.subset hw
      rw [R.injective ez] at hz
      refine ⟨⟨φ₀ (g (b l (t, 0))), mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨l', ⟨t, rfl⟩, ?_⟩⟩, ?_⟩,
        mem_iUnion.2 ⟨l', hz⟩⟩
      · show _ ∧ _
        rw [hφ₀ y _ hy ey.symm]
        exact hz
      · show invFun j (j₂ (φ₀ (g (b l (t, 0))))) = φ y
        rw [hφ₀ y _ hy ey.symm, leftInverse_invFun h.isLevelCopy.2.1.injective]) hr'
  exact e₁.trans ((areReadRelated_of_crosses_left h₂ (fun i s => (hgT i s).1) hb₁ hb₂ hr₁ hr₂).trans
    e₂.symm)

end HandleCalculus.Calculus

end
