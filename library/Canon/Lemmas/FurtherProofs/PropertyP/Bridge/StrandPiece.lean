/-
The covering of the region off the strands in the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftPath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.ProductTube

/-!
# The covering of the region in the ring

The region off the strands in the ring has a covering which is part of the covering of the ring off
the zeros of `smoothHole`.  Its end is a half cylinder over a covering of the boundary.

## Main definitions

* `FurtherProofs.PropertyP.IsStrandMap.piece`: the covering of the region.

## Main results

* `FurtherProofs.PropertyP.IsStrandMap.isProductTube`: the end of the covering.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Function
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

namespace IsStrandMap

variable {F G : ℝ × ℂ → ℝ × ℂ} (h : IsStrandMap F G) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) (m : ℕ)

/-- The covering of the region in the ring. -/
abbrev piece : Piece (Fin 2 → ℤˣ) pairTwist :=
  (h.isLabelling_region hc hc' isOpen_Ioi Subset.rfl m).piece RingHole.finrank_ring
    isLocalFrameOn_ringFrame

/-- The projection of the covering. -/
def base : h.piece hc hc' m → ℂ × ℂ :=
  (h.isLabelling_region hc hc' isOpen_Ioi Subset.rfl m).base RingHole.finrank_ring
    isLocalFrameOn_ringFrame

/-- The place in the region. -/
def place (x : h.piece hc hc' m) : ℝ × ℂ := G (ballPoint (h.base hc hc' m x))

/-- The height on the covering. -/
def height (x : h.piece hc hc' m) : ℝ := strandHeight c (h.place hc hc' m x)

variable {hc hc' m}

theorem exists_base_eq (x : h.piece hc hc' m) :
    ∃ z : Circle, h.base hc hc' m x = strandPoint F (z, h.place hc hc' m x) := by
  obtain ⟨p, -, hp⟩ := IsLabelling.base_mem x
  refine ⟨p.1, ?_⟩
  have h1 : h.base hc hc' m x = strandPoint F p := hp.symm
  rw [place, h1, h.symm_ballPoint_strandPoint]

theorem exists_base_eq_strandPoint {p : Circle × (ℝ × ℂ)} (hp : 0 < strandHeight c p.2) :
    ∃ x, h.base hc hc' m x = strandPoint F p := by
  have h1 : strandPoint F p ∈ (h.region c (isOpen_Ioi (a := (0 : ℝ))) : Set (ℂ × ℂ)) := ⟨p, hp, rfl⟩
  rwa [← IsLabelling.range_base (hA := h.isLabelling_region hc hc' isOpen_Ioi Subset.rfl m)
    (hE := RingHole.finrank_ring) (he := isLocalFrameOn_ringFrame)] at h1

theorem height_pos (x : h.piece hc hc' m) : 0 < h.height hc hc' m x := by
  obtain ⟨p, hp0, hp⟩ := IsLabelling.base_mem x
  have h1 : h.base hc hc' m x = strandPoint F p := hp.symm
  rw [height, place, h1, h.symm_ballPoint_strandPoint]
  exact hp0

theorem contMDiff_base : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (h.base hc hc' m) :=
  IsLabelling.contMDiff_base

theorem contMDiff_place : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ × ℂ) ∞ (h.place hc hc' m) := fun x => by
  obtain ⟨z, hz⟩ := h.exists_base_eq x
  have h1 : (h.base hc hc' m x).1 ≠ 0 := hz ▸ pointOver_ne_zero _
  have h2 : ballPoint (h.base hc hc' m x) ∈ {q : ℝ × ℂ | q.1 ^ 2 + ‖q.2‖ ^ 2 < 4} := by
    rw [hz]
    exact h.ringHeight_strandPoint_lt _
  exact (ContDiffAt.comp (h.base hc hc' m x) (h.contDiffOn_symm.contDiffAt ((isOpen_lt (by fun_prop)
    continuous_const).mem_nhds h2)) (contDiffOn_ballPoint.contDiffAt ((isOpen_ne_fun
      continuous_fst continuous_const).mem_nhds h1))).comp_contMDiffAt (h.contMDiff_base x)

theorem continuous_height : Continuous (h.height hc hc' m) :=
  (contDiff_strandHeight c).continuous.comp h.contMDiff_place.continuous

/-- The part of the covering where the height is not small is compact. -/
theorem isCompact_le_height {a : ℝ} (ha : 0 < a) :
    IsCompact {x : h.piece hc hc' m | a ≤ h.height hc hc' m x} := by
  have h1 : IsCompact {p : ℝ × ℂ | a ≤ strandHeight c p} :=
    (isCompact_le_strandHeight hc hc').of_isClosed_subset (isClosed_le continuous_const
      (contDiff_strandHeight c).continuous) fun p hp => show -1 ≤ strandHeight c p by
        linarith [show a ≤ strandHeight c p from hp]
  have h2 := ((isCompact_univ (X := Circle)).prod h1).image
    h.isLocalDiffeomorph_strandPoint.contMDiff.continuous
  refine (IsLabelling.isCompact_preimage_base (hA := h.isLabelling_region hc hc' isOpen_Ioi
    Subset.rfl m) (hE := RingHole.finrank_ring) (he := isLocalFrameOn_ringFrame) h2
      (image_mono fun p hp => ha.trans_le hp.2)).of_isClosed_subset
        (isClosed_le continuous_const h.continuous_height) fun x hx => ?_
  obtain ⟨z, hz⟩ := h.exists_base_eq x
  exact ⟨(z, h.place hc hc' m x), ⟨mem_univ _, hx⟩, hz.symm⟩

/-- The covering of the region is connected if its end is. -/
theorem preconnectedSpace {M : Type*} [TopologicalSpace M] [ConnectedSpace M] {r : ℝ} (hr : 0 < r)
    {Φ : M → h.piece hc hc' m} (hΦ : Continuous Φ)
    (hΦ' : ∀ x, h.height hc hc' m x < r → x ∈ range Φ) : PreconnectedSpace (h.piece hc hc' m) := by
  have key (x : h.piece hc hc' m) : ∃ y, h.height hc hc' m y < r ∧ Joined x y := by
    rcases lt_or_ge (h.height hc hc' m x) r with h3 | h3
    · exact ⟨x, h3, .refl x⟩
    obtain ⟨z, hz⟩ := h.exists_base_eq x
    set v := h.place hc hc' m x
    have h4 : r ≤ strandProfile c v.2 - v.1 ^ 2 := h3
    set R := √(strandProfile c v.2 - r / 2)
    have hR : R ^ 2 = strandProfile c v.2 - r / 2 := Real.sq_sqrt (by linarith [sq_nonneg v.1])
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have h5 : v.1 ∈ Icc (-R) R := abs_le.1 (abs_le_of_sq_le_sq (by linarith) hR0)
    have h6 : JoinedIn (Icc (-R) R) v.1 R :=
      ((convex_Icc (-R) R).isPathConnected ⟨_, h5⟩).joinedIn _ h5 _ ⟨by linarith, le_rfl⟩
    have h7 := h6.map_continuousOn (f := fun t => strandPoint F (z, (t, v.2)))
      (h.isLocalDiffeomorph_strandPoint.contMDiff.continuous.comp (by fun_prop)).continuousOn
    obtain ⟨y, hy, hxy⟩ := IsLabelling.exists_joinedIn (x := x)
      (hA := h.isLabelling_region hc hc' isOpen_Ioi Subset.rfl m) (hE := RingHole.finrank_ring)
      (he := isLocalFrameOn_ringFrame) (S := (fun t => strandPoint F (z, (t, v.2))) '' Icc (-R) R)
      (by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨_, ?_, rfl⟩
        show 0 < strandProfile c v.2 - t ^ 2
        have h8 : t ^ 2 ≤ R ^ 2 := sq_le_sq.2 ((abs_le.2 ht).trans (le_abs_self R))
        linarith) (hz ▸ h7)
    have h8 : h.place hc hc' m y = (R, v.2) := by
      rw [place, show h.base hc hc' m y = strandPoint F (z, (R, v.2)) from hy,
        h.symm_ballPoint_strandPoint]
    refine ⟨y, ?_, hxy.joined⟩
    rw [height, h8, strandHeight, hR]
    linarith
  refine ⟨isPreconnected_of_forall (Φ (Classical.arbitrary M)) fun x _ => ?_⟩
  obtain ⟨y, hy, hxy⟩ := key x
  exact ⟨pathComponent x ∪ range Φ, subset_univ _, .inr ⟨_, rfl⟩, .inl (mem_pathComponent_self x),
    isPathConnected_pathComponent.isConnected.isPreconnected.union y hxy (hΦ' y hy)
      (isPreconnected_range hΦ)⟩

section End

variable {N : Type*} {r : ℝ} {Φ : ℝ × N → h.piece hc hc' m} (hr : 0 < r)
  (h1 : ∀ p, h.height hc hc' m (Φ p) = strandLevel r p.1)
  (h2 : ∀ x, h.height hc hc' m x < r → x ∈ range Φ)
include hr h1 h2

private theorem mem_image_iff (a : ℝ) (x : h.piece hc hc' m) :
    x ∈ Φ '' {p | a ≤ p.1} ↔ h.height hc hc' m x ≤ strandLevel r a := by
  refine ⟨fun ⟨p, hp, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← hx, h1]
    exact (strandLevel_le_iff hr).2 hp
  · obtain ⟨p, rfl⟩ := h2 x (hx.trans_lt (strandLevel_mem hr a).2)
    rw [h1] at hx
    exact ⟨p, (strandLevel_le_iff hr).1 hx, rfl⟩

/-- The covering without the end is compact. -/
theorem isCompact_compl_image (a : ℝ) : IsCompact (Φ '' {p | a < p.1})ᶜ := by
  convert h.isCompact_le_height (strandLevel_mem hr a).1 using 1
  ext x
  refine not_iff_comm.1 ⟨fun hx => ?_, fun ⟨p, hp, hx⟩ => ?_⟩
  · have h3 : h.height hc hc' m x < strandLevel r a := not_le.1 hx
    obtain ⟨p, rfl⟩ := h2 x (h3.trans (strandLevel_mem hr a).2)
    rw [h1, ← not_le, strandLevel_le_iff hr, not_le] at h3
    exact ⟨p, h3, rfl⟩
  · rw [← hx]
    show ¬strandLevel r a ≤ h.height hc hc' m (Φ p)
    rwa [h1, strandLevel_le_iff hr, not_le]

theorem isProductTube {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [MulAction (Fin 2 → ℤˣ) N] (hΦ : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Φ) :
    IsProductTube (𝓡 4) J (Fin 2 → ℤˣ) Φ where
  toIsCylinderMap := hΦ.mono (subset_univ _)
  isClosed_image a _ := by
    rw [show Φ '' {p | a ≤ p.1} = {x | h.height hc hc' m x ≤ strandLevel r a} from
      ext (h.mem_image_iff hr h1 h2 a)]
    exact isClosed_le h.continuous_height continuous_const

end End

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {T : S × ℝ → ℝ × ℂ} {ρ r : ℝ} (hT : IsStrandTube c ρ T) (hr : 0 < r) (hrρ : r ≤ ρ)
  {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  [IsManifold (𝓡 3) ∞ V] (δ : V ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ (Circle × S)) {b : RootData (Fin 2) V}
  (hb : ∀ i y, b.toFun i y = (hT.rootData hc hc' m).toFun i (δ y))
include hr hrρ

omit [IsManifold (𝓡 3) ∞ V] in
include h hT in
theorem isLocalDiffeomorph_strandEnd_prod : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞
    fun q : ℝ × V => strandEnd F T r (q.1, δ q.2) := fun q =>
  (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.1)
    (δ.isLocalDiffeomorph q.2)).comp _ _ (isLocalDiffeomorph_strandEnd h hT hr hrρ (q.1, δ q.2))

include hb

/-- The end of the covering has the coordinates of a cylinder. -/
theorem exists_isCylinderMap : ∃ Φ : ℝ × b.Cover → h.piece hc hc' m,
    IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) univ Φ ∧
    (∀ p, h.base hc hc' m (Φ p) = strandEnd F T r (p.1, δ (b.proj p.2))) ∧
    (∀ x, h.height hc hc' m x < r → x ∈ range Φ) ∧
    ∀ {f : Fin 3 → (v : V) → TangentSpace (𝓡 3) v} {p : ℝ × b.Cover} {B : Matrix (Fin 4) (Fin 4) ℝ},
      0 < B.det → (∀ i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ)
        (fun q : ℝ × V => strandEnd F T r (q.1, δ q.2)) (p.1, b.proj p.2)
          (cylinderFrame f i (p.1, b.proj p.2)) =
            ∑ j, B i j • ringFrame j (strandEnd F T r (p.1, δ (b.proj p.2)))) →
        0 < (Matrix.of fun i j => (h.piece hc hc' m).isLocalFrameOn.coeff j (Φ p)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ p (cylinderFrame (b.liftFrame f) i p))).det := by
  obtain ⟨k, hk, hk'⟩ := exists_root_strandEnd hT hc hc' h hr hrρ m
  let g : ℝ × V → ℂ × ℂ := fun q => strandEnd F T r (q.1, δ q.2)
  have hδ : Continuous fun q : ℝ × V => (q.1, δ q.2) :=
    continuous_fst.prodMk (δ.continuous.comp continuous_snd)
  have hg := h.isLocalDiffeomorph_strandEnd_prod hT hr hrρ δ
  have hgi : Injective g := fun q q' hq => by
    have h1 := Prod.ext_iff.1 (injective_strandEnd h hT hr hrρ hq)
    exact Prod.ext h1.1 (δ.injective h1.2)
  have hgU : range g = h.region c (isOpen_Ioo (a := 0) (b := r)) := by
    rw [← range_strandEnd h hT hr hrρ]
    exact (Surjective.prodMap surjective_id δ.surjective).range_comp (strandEnd F T r)
  have hkb i q : smoothRing.label m i (g q) = k i (q.1, δ q.2) ^ 2 * b.toFun i q.2 :=
    (hk' i (q.1, δ q.2)).trans (by rw [hb])
  obtain ⟨Φ, hΦ, hΦs, hΦb, hΦf⟩ := IsLabelling.exists_isCylinderMap (b := b)
    (hA := h.isLabelling_region hc hc' (isOpen_Ioo (a := 0) (b := r)) Ioo_subset_Ioi_self m)
    (hE := RingHole.finrank_ring) (he := isLocalFrameOn_ringFrame) hg hgi hgU
    (r := fun i q => k i (q.1, δ q.2)) (fun i => (hk i).comp hδ) hkb
  obtain ⟨μ, hμ, hμp, -⟩ := IsLabelling.exists_inclusion
    (h.isLabelling_region hc hc' isOpen_Ioi Subset.rfl m)
    (h.isLabelling_region hc hc' (isOpen_Ioo (a := 0) (b := r)) Ioo_subset_Ioi_self m)
    (image_mono fun p hp => hp.1) RingHole.finrank_ring isLocalFrameOn_ringFrame fun _ => 1
  refine ⟨μ ∘ Φ, hμp.isCylinderMap_comp hΦ isOpen_univ, fun p => (hμ (Φ p)).trans (hΦb p),
    fun x hx => ?_, fun {f p B} hB h1 => hμp.det_coeff_pos
      ((hΦ.contMDiffAt isOpen_univ trivial).mdifferentiableAt (by simp)) hB (hΦf h1)⟩
  obtain ⟨z, hz⟩ := h.exists_base_eq x
  have h1 : h.base hc hc' m x ∈ (h.region c (isOpen_Ioo (a := 0) (b := r)) : Set (ℂ × ℂ)) :=
    ⟨(z, h.place hc hc' m x), ⟨h.height_pos x, hx⟩, hz.symm⟩
  rw [← IsLabelling.range_base (hA := h.isLabelling_region hc hc' (isOpen_Ioo (a := 0) (b := r))
    Ioo_subset_Ioi_self m) (hE := RingHole.finrank_ring) (he := isLocalFrameOn_ringFrame)] at h1
  obtain ⟨y, hy⟩ := h1
  obtain ⟨a, ha⟩ := IsLabelling.base_eq_iff.1 ((hμ y).trans hy)
  obtain ⟨p, hp⟩ := hΦs (a • y)
  exact ⟨p, by rw [comp_apply, hp, hμp.map_smul, ha]⟩

end IsStrandMap

end FurtherProofs.PropertyP
