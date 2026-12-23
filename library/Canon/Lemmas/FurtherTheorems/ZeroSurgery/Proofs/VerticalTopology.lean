/-
The topology of a vertical sheet.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.DoubledCurve
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalMap
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalSheet

/-!
# The topology of a vertical sheet

A vertical sheet is the product of a curve in `R₊` and an interval.  Over a connected curve it is
an annulus or a disc, and twice its Euler characteristic is the number of its points on the sutures.

## Main results

* `FurtherTheorems.ZeroSurgery.vertical_topology`
-/

noncomputable section

open Set Filter Function Topology Sutured Sutured.SuturedManifold Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : M ≃ₜ γ.rPlus × HeightInterval}
  {ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M}
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {O : Set M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [T2Space X] {o₀ : Manifold.Orientation (𝓡 3) X} {P : Piece X} {e : M → X}
  {g : X → ℂ}

/-- The curve in `R₊` on which the vertical sheet of a function stands. -/
def curve (γ : SuturedManifold o) (e : M → X) (g : X → ℂ) : Set γ.rPlus :=
  {p | g (e (flatten γ (γ.rPlusToBoundary p))) = 1}

private theorem flatten_apply (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    flatten γ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, flattenPos t) :=
  γ.collarLift_apply _ i z t

omit [T2Space X] in
/-- The flattening carries `R₊` to the upper part of the edge. -/
private theorem flatten_mem_rPlus (hc : γ.IsSideCopy o₀ P.height P.sign e) (p : γ.rPlus) :
    e (flatten γ (γ.rPlusToBoundary p)) ∈ P.rPlus := by
  have hs : 0 ≤ P.sign (e (flatten γ (γ.rPlusToBoundary p))) := by
    by_cases h : ∃ i, γ.rPlusToBoundary p ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, h⟩ := h
      have h4 : (p : M) = γ.collar i (z, t) := congrArg Subtype.val h.symm
      have ht : 1 ≤ t := (γ.mem_rPlus_iff i (z, t)).1 (h4 ▸ p.2)
      have h0 : flattenPos 1 = 0 := flattenPos_of_le (by norm_num)
      rw [← h, flatten_apply]
      exact (sign_collar_nonneg_iff hc i z _).2 (h0.symm.le.trans (monotone_flattenPos ht))
    · push Not at h
      have h1 : flatten γ (γ.rPlusToBoundary p) = γ.rPlusToBoundary p :=
        γ.collarLift_of_notMem _ h
      obtain ⟨δ, ⟨hδ, -⟩, -, hP, -⟩ := hc.exists_width
      rw [h1]
      exact hδ.le.trans (hP _ p.2)
  exact ⟨hc.image_boundary.subset
    (mem_image_of_mem e (flatten γ (γ.rPlusToBoundary p)).2), hs⟩

omit [T2Space X] in
/-- The flattening of `R₊` has connected fibres. -/
private theorem isConnected_fibre (hc : γ.IsSideCopy o₀ P.height P.sign e) {x : X}
    (hx : x ∈ P.rPlus) : IsConnected {p : γ.rPlus | e (flatten γ (γ.rPlusToBoundary p)) = x} := by
  obtain ⟨q, hq, rfl⟩ := hc.image_boundary.superset hx.1
  lift q to (𝓡∂ 3).boundary M using hq
  have hinj : ∀ p : γ.rPlus, e (flatten γ (γ.rPlusToBoundary p)) = e q ↔
      flatten γ (γ.rPlusToBoundary p) = q := fun p =>
    hc.isEmbedding.injective.eq_iff.trans Subtype.val_injective.eq_iff
  simp only [hinj]
  -- a point and its image lie in the same collar line
  have hline : ∀ p : γ.rPlus, flatten γ (γ.rPlusToBoundary p) = q →
      (∃ i z t, γ.rPlusToBoundary p = γ.collarToBoundary i (z, t) ∧
        q = γ.collarToBoundary i (z, flattenPos t)) ∨
      γ.rPlusToBoundary p = q ∧ ∀ i, q ∉ range (γ.collarToBoundary i) := fun p hp => by
    by_cases h : ∃ i, γ.rPlusToBoundary p ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, h⟩ := h
      exact .inl ⟨i, z, t, h.symm, by rw [← hp, ← h, flatten_apply]⟩
    · push Not at h
      have h1 := (γ.collarLift_of_notMem _ h).symm.trans hp
      exact .inr ⟨h1, h1 ▸ h⟩
  by_cases h : ∃ i, q ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t₀⟩, rfl⟩ := h
    have ht₀ : 0 ≤ t₀ := (sign_collar_nonneg_iff hc i z t₀).1 hx.2
    let c' : ℝ → γ.rPlus := fun t =>
      ⟨γ.collar i (z, max t 1), (γ.mem_rPlus_iff i _).2 (le_max_right _ _)⟩
    have hc' : Continuous c' := ((γ.collar i).contMDiff.continuous.comp
      (continuous_const.prodMk (continuous_id.max continuous_const))).subtype_mk _
    have hset : {p : γ.rPlus | flatten γ (γ.rPlusToBoundary p) = γ.collarToBoundary i (z, t₀)} =
        c' '' (Ici 1 ∩ flattenPos ⁻¹' {t₀}) := by
      ext p
      constructor
      · intro hp
        obtain ⟨j, w, t, h1, h2⟩ | ⟨-, h1⟩ := hline p hp
        · obtain ⟨rfl, h3⟩ := γ.eq_of_collarToBoundary_eq h2
          obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h3
          have h4 : (p : M) = γ.collar i (w, t) := congrArg Subtype.val h1
          have ht : 1 ≤ t := (γ.mem_rPlus_iff i (w, t)).1 (h4 ▸ p.2)
          refine ⟨t, ⟨ht, h6.symm⟩, Subtype.ext ?_⟩
          rw [h4, ← show z = w from h5]
          show γ.collar i (z, max t 1) = γ.collar i (z, t)
          rw [max_eq_left ht]
        · exact absurd (mem_range_self _) (h1 i)
      · rintro ⟨t, ⟨ht1, ht⟩, rfl⟩
        change flatten γ (γ.collarToBoundary i (z, max t 1)) = _
        rw [max_eq_left ht1, flatten_apply, ht]
    rw [hset]
    refine IsConnected.image ⟨?_, ?_⟩ _ hc'.continuousOn
    · obtain ⟨t, ht, htt⟩ := intermediate_value_Icc (a := 1) (b := t₀ + 6) (by linarith)
        contDiff_flattenPos.continuous.continuousOn
        (show t₀ ∈ Icc (flattenPos 1) (flattenPos (t₀ + 6)) by
          rw [flattenPos_of_le (by norm_num), flattenPos_of_ge (by
            rw [abs_of_nonneg (by linarith)]
            linarith)]
          exact ⟨ht₀, by linarith⟩)
      exact ⟨t, ht.1, htt⟩
    · exact (ordConnected_Ici.inter
        (ordConnected_singleton.preimage_mono monotone_flattenPos)).isPreconnected
  · push Not at h
    obtain ⟨δ, ⟨hδ, -⟩, hA, hP, hm⟩ := hc.exists_width
    have hq : (q : M) ∈ γ.rPlus := by
      rcases γ.boundary_eq.subset q.2 with ((h1 | h1) | h1) | h1
      · exact h1
      · linarith [hm q h1, show 0 ≤ P.sign (e q) from hx.2]
      · exact absurd h1 (hc.tori_eq ▸ notMem_empty _)
      · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h1
        exact absurd ⟨p, Subtype.ext hp⟩ (h i)
    rw [show {p : γ.rPlus | flatten γ (γ.rPlusToBoundary p) = q} = {⟨q, hq⟩} from
      Subset.antisymm (fun p hp => ?_) fun p hp => ?_]
    · exact isConnected_singleton
    · obtain ⟨i, z, t, -, h1⟩ | ⟨h1, -⟩ := hline p hp
      · exact absurd ⟨_, h1.symm⟩ (h i)
      · exact Subtype.ext (congrArg (fun y : (𝓡∂ 3).boundary M => (y : M)) h1)
    · obtain rfl : p = ⟨q, hq⟩ := hp
      exact γ.collarLift_of_notMem _ h

/-- **The curve is connected** if the level of the function in `R₊` is. -/
theorem isConnected_curve (hc : γ.IsSideCopy o₀ P.height P.sign e) (hg : Continuous g)
    (hgc : IsConnected (P.rPlus ∩ g ⁻¹' {1})) : IsConnected (curve γ e g) := by
  have : CompactSpace γ.rPlus := isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact
  let F : γ.rPlus → P.rPlus := fun p => ⟨_, flatten_mem_rPlus hc p⟩
  have hF : Continuous F := (hc.contMDiff.continuous.comp (continuous_subtype_val.comp
    ((contMDiff_flatten (γ := γ)).continuous.comp γ.continuous_rPlusToBoundary))).subtype_mk _
  have hfib : ∀ x : P.rPlus, IsConnected (F ⁻¹' {x}) := fun x => by
    convert isConnected_fibre hc x.2 using 1
    ext p
    exact Subtype.ext_iff
  have hs : Surjective F := fun x => (hfib x).nonempty
  have hv : Subtype.val '' {x : P.rPlus | g x = 1} = P.rPlus ∩ g ⁻¹' {1} :=
    Subtype.image_preimage_coe P.rPlus (g ⁻¹' {1})
  exact (hF.isClosedMap.isQuotientMap hF hs).isCoinducing.isConnected_preimage_of_isClosed hfib
    (t := {x | g x = 1}) (isClosed_eq (hg.comp continuous_subtype_val) continuous_const)
    ⟨image_nonempty.1 (hv ▸ hgc.1), IsInducing.subtypeVal.isPreconnected_image.1 (hv ▸ hgc.2)⟩

omit [IsManifold (𝓡 3) ∞ X] [T2Space X] in
/-- The annuli are the intervals over their upper edges. -/
private theorem proj_collar (hE : γ.IsSmoothProduct E ψ c O) (i : Fin γ.numAnnuli) (z : Circle)
    {t : ℝ} (ht : |t| ≤ 1) : ((E (γ.collar i (z, t))).1 : M) = γ.collar i (z, 1) := by
  have h := hE.proj_boundary (γ.collarToBoundary i (z, t))
  rw [γ.cornerProj_band 0 i z (ht.trans_lt (by norm_num)), cornerPos_zero, max_eq_right ht] at h
  exact congrArg (fun y : (𝓡∂ 3).boundary M => (y : M)) h

/-- A point over the edge of `R₊` lies on an annulus. -/
private theorem exists_collar_of_annuli (hE : γ.IsSmoothProduct E ψ c O) {q : M}
    (hq : ((E q).1 : M) ∈ γ.annuli) :
    ∃ i z t, t ∈ Icc (-1 : ℝ) 1 ∧ q = γ.collar i (z, t) ∧ Profile.rise t = (E q).2 := by
  obtain ⟨i, ⟨z, t⟩, ht, hp⟩ := mem_iUnion.1 hq
  obtain rfl : t = 1 := le_antisymm ht.2 ((γ.mem_rPlus_iff i (z, t)).1 (hp ▸ (E q).1.2))
  have hr := rise_riseInv (E q).2.2
  have hm := riseInv_mem (E q).2
  refine ⟨i, z, riseInv (E q).2, hm, E.injective (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)), hr⟩
  · exact hp.symm.trans (proj_collar hE i z (abs_le.2 hm)).symm
  · exact hr.symm.trans (hE.height_collar i z _).symm

private theorem rise_nonneg_iff {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ Profile.rise t ↔ 0 ≤ t := by
  have h := strictMonoOn_rise.le_iff_le (a := 0) (by norm_num) ht
  rwa [Profile.rise_zero] at h

private theorem rise_nonpos_iff {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    Profile.rise t ≤ 0 ↔ t ≤ 0 := by
  have h := strictMonoOn_rise.le_iff_le (b := 0) ht (by norm_num)
  rwa [Profile.rise_zero] at h

omit [T2Space X] in
/-- The upper part of the edge is the top with the upper halves of the annuli. -/
theorem mem_rPlus_iff (hc : γ.IsSideCopy o₀ P.height P.sign e) (hE : γ.IsSmoothProduct E ψ c O)
    (q : M) : e q ∈ P.rPlus ↔
      ((E q).2 : ℝ) = 1 ∨ ((E q).1 : M) ∈ γ.annuli ∧ 0 ≤ ((E q).2 : ℝ) := by
  obtain ⟨δ, ⟨hδ, -⟩, hA, hP, hm⟩ := hc.exists_width
  constructor
  · rintro ⟨hx, hs⟩
    obtain ⟨q', hq, hqq⟩ := hc.image_boundary.superset hx
    rw [hc.isEmbedding.injective hqq] at hq
    rcases γ.boundary_eq.subset hq with ((h | h) | h) | h
    · exact .inl (hE.height_rPlus q h)
    · linarith [hm q h]
    · exact absurd h (hc.tori_eq ▸ notMem_empty q)
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
      have ht' := Ioo_subset_Icc_self ht
      rw [proj_collar hE i z (abs_le.2 ht'), hE.height_collar, rise_nonneg_iff ht']
      refine .inr ⟨mem_iUnion.2 ⟨i, (z, 1), ⟨by norm_num, le_rfl⟩, rfl⟩, ?_⟩
      rwa [hA i z t ht', mul_nonneg_iff_of_pos_left hδ] at hs
  · rintro (h | ⟨h, h0⟩)
    · have hq : q = (E q).1 := E.injective (Prod.ext (Subtype.ext
        (congrArg (fun y : (𝓡∂ 3).boundary M => (y : M))
          (hE.proj_rPlus (y := γ.rPlusToBoundary (E q).1) (E q).1.2)).symm)
        (Subtype.ext (h.trans (hE.height_rPlus _ (E q).1.2).symm)))
      have hq' : q ∈ γ.rPlus := hq ▸ (E q).1.2
      exact ⟨hc.image_boundary.subset (mem_image_of_mem e (γ.rPlus_subset_boundary hq')),
        hδ.le.trans (hP q hq')⟩
    · obtain ⟨i, z, t, ht, rfl, hr⟩ := exists_collar_of_annuli hE h
      rw [← hr, rise_nonneg_iff ht] at h0
      exact ⟨hc.image_boundary.subset (mem_image_of_mem e (γ.collar_subset i (mem_range_self _))),
        (hA i z t ht).symm ▸ mul_nonneg hδ.le h0⟩

omit [T2Space X] in
/-- The lower part of the edge is the bottom with the lower halves of the annuli. -/
theorem mem_rMinus_iff (hc : γ.IsSideCopy o₀ P.height P.sign e) (hE : γ.IsSmoothProduct E ψ c O)
    (q : M) : e q ∈ P.rMinus ↔
      ((E q).2 : ℝ) = -1 ∨ ((E q).1 : M) ∈ γ.annuli ∧ ((E q).2 : ℝ) ≤ 0 := by
  obtain ⟨δ, ⟨hδ, -⟩, hA, hP, hm⟩ := hc.exists_width
  constructor
  · rintro ⟨hx, hs⟩
    obtain ⟨q', hq, hqq⟩ := hc.image_boundary.superset hx
    rw [hc.isEmbedding.injective hqq] at hq
    rcases γ.boundary_eq.subset hq with ((h | h) | h) | h
    · linarith [hP q h]
    · exact .inl (hE.height_rMinus q h)
    · exact absurd h (hc.tori_eq ▸ notMem_empty q)
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
      have ht' := Ioo_subset_Icc_self ht
      rw [proj_collar hE i z (abs_le.2 ht'), hE.height_collar, rise_nonpos_iff ht']
      refine .inr ⟨mem_iUnion.2 ⟨i, (z, 1), ⟨by norm_num, le_rfl⟩, rfl⟩, ?_⟩
      rw [hA i z t ht'] at hs
      exact nonpos_of_mul_nonpos_right hs hδ
  · rintro (h | ⟨h, h0⟩)
    · have hψ : (ψ (γ.rPlusToBoundary (E q).1) : M) ∈ γ.rMinus := (hE.bottom_mem _).2 (E q).1.2
      have hp := hE.proj_rMinus hψ
      rw [ψ.symm_apply_apply] at hp
      have hq : q = ψ (γ.rPlusToBoundary (E q).1) := E.injective (Prod.ext (Subtype.ext
        (congrArg (fun y : (𝓡∂ 3).boundary M => (y : M)) hp).symm)
        (Subtype.ext (h.trans (hE.height_rMinus _ hψ).symm)))
      have hq' : q ∈ γ.rMinus := hq ▸ hψ
      exact ⟨hc.image_boundary.subset (mem_image_of_mem e (γ.rMinus_subset_boundary hq')),
        (hm q hq').trans (by linarith)⟩
    · obtain ⟨i, z, t, ht, rfl, hr⟩ := exists_collar_of_annuli hE h
      rw [← hr, rise_nonpos_iff ht] at h0
      exact ⟨hc.image_boundary.subset (mem_image_of_mem e (γ.collar_subset i (mem_range_self _))),
        (hA i z t ht).symm ▸ mul_nonpos_of_nonneg_of_nonpos hδ.le h0⟩

/-- **The topology of a vertical sheet.**  Over a connected level the sheet is connected, it meets
the two parts of the edge in connected curves, and its Euler characteristic is half the number of
its points on the sutures. -/
theorem vertical_topology (hc : γ.IsSideCopy o₀ P.height P.sign e) (hE : γ.IsSmoothProduct E ψ c O)
    (hg : Continuous g) (hgc : IsConnected (P.rPlus ∩ g ⁻¹' {1})) {α : X → ℂ} (hα : P.IsSheet α)
    (hαe : ∀ q, α (e q) = g (e (vertical γ E q))) :
    IsConnected (P.sheet α) ∧ IsConnected (P.rim α ∩ P.rPlus) ∧ IsConnected (P.rim α ∩ P.rMinus) ∧
      ∃ a, Canon.HasEulerChar (P.sheet α) a ∧ 2 * a = (P.rim α ∩ P.sutures).ncard := by
  let D := curve γ e g
  have hD : ConnectedSpace D := isConnected_iff_connectedSpace.1 (isConnected_curve hc hg hgc)
  let B : Set D := {d | ((d : γ.rPlus) : M) ∈ γ.annuli}
  let J : γ.rPlus × HeightInterval → X := fun q => e (E.symm q)
  have hJ : IsEmbedding J := hc.isEmbedding.comp E.symm.isEmbedding
  have hmem : ∀ q : M, α (e q) = 1 ↔ (E q).1 ∈ D := fun q => by
    rw [hαe]
    exact Iff.rfl
  have hJα : ∀ q, α (J q) = 1 ↔ q.1 ∈ D := fun q => by
    rw [hmem, E.apply_symm_apply]
  have hJp : ∀ q, J q ∈ P.rPlus ↔ (q.2 : ℝ) = 1 ∨ (q.1 : M) ∈ γ.annuli ∧ 0 ≤ (q.2 : ℝ) :=
    fun q => by rw [mem_rPlus_iff hc hE, E.apply_symm_apply]
  have hJm : ∀ q, J q ∈ P.rMinus ↔ (q.2 : ℝ) = -1 ∨ (q.1 : M) ∈ γ.annuli ∧ (q.2 : ℝ) ≤ 0 :=
    fun q => by rw [mem_rMinus_iff hc hE, E.apply_symm_apply]
  have hJs : ∀ x ∈ P.side, ∃ q, J q = x := fun x hx => by
    obtain ⟨q, rfl⟩ := hc.range_eq.superset hx
    exact ⟨E q, congrArg e (E.symm_apply_apply q)⟩
  -- the sheet
  have hi : IsEmbedding fun q : D × HeightInterval => J (q.1, q.2) :=
    hJ.comp (IsEmbedding.subtypeVal.prodMap .id)
  have hsheet : range (fun q : D × HeightInterval => J (q.1, q.2)) = P.sheet α := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨hc.range_eq.subset (mem_range_self _), (hJα _).2 q.1.2⟩
    · rintro ⟨hx, hx1⟩
      obtain ⟨q, rfl⟩ := hJs x hx
      exact ⟨(⟨q.1, (hJα q).1 hx1⟩, q.2), rfl⟩
  -- the rim
  let F : D × ℝ → X := fun q => J (q.1, projIcc (-1) 1 (by norm_num) q.2)
  have hF : Continuous F := hJ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))
  have hFJ : ∀ (d : D) (τ : HeightInterval), F (d, τ) = J (d, τ) := fun d τ => by
    show J (d, projIcc (-1) 1 _ τ) = _
    rw [projIcc_val]
  have hFv : ∀ q : D × ℝ, |q.2| ≤ 1 → ∃ τ : HeightInterval, q = (q.1, (τ : ℝ)) := fun q hq =>
    ⟨⟨q.2, abs_le.1 hq⟩, rfl⟩
  have hplus : P.rim α ∩ P.rPlus = F '' {q | q ∈ double B ∧ 0 ≤ 1 * q.2} := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hx⟩
      obtain ⟨q, rfl⟩ := hJs x hx0.ge
      refine ⟨(⟨q.1, (hJα q).1 hx1⟩, q.2), ?_, hFJ _ q.2⟩
      rcases (hJp q).1 hx with h | ⟨h, h0⟩
      · exact ⟨⟨abs_le.2 q.2.2, .inl (by simp [h])⟩, by simp [h]⟩
      · exact ⟨⟨abs_le.2 q.2.2, .inr h⟩, by simpa using h0⟩
    · rintro ⟨⟨d, t⟩, ⟨⟨ht, hd⟩, h0⟩, rfl⟩
      obtain ⟨τ, hτ⟩ := hFv (d, t) ht
      obtain rfl : t = τ := congrArg Prod.snd hτ
      rw [one_mul] at h0
      have hr : J (d, τ) ∈ P.rPlus := (hJp _).2 (hd.imp (fun h => (abs_of_nonneg h0).symm.trans h)
        fun h => ⟨h, h0⟩)
      rw [hFJ]
      exact ⟨⟨hr.1, (hJα _).2 d.2⟩, hr⟩
  have hminus : P.rim α ∩ P.rMinus = F '' {q | q ∈ double B ∧ 0 ≤ -1 * q.2} := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hx⟩
      obtain ⟨q, rfl⟩ := hJs x hx0.ge
      refine ⟨(⟨q.1, (hJα q).1 hx1⟩, q.2), ?_, hFJ _ q.2⟩
      rcases (hJm q).1 hx with h | ⟨h, h0⟩
      · exact ⟨⟨abs_le.2 q.2.2, .inl (by simp [h])⟩, by simp [h]⟩
      · exact ⟨⟨abs_le.2 q.2.2, .inr h⟩, by simpa using h0⟩
    · rintro ⟨⟨d, t⟩, ⟨⟨ht, hd⟩, h0⟩, rfl⟩
      obtain ⟨τ, hτ⟩ := hFv (d, t) ht
      obtain rfl : t = τ := congrArg Prod.snd hτ
      have h0' : (τ : ℝ) ≤ 0 := by linarith
      have hr : J (d, τ) ∈ P.rMinus := (hJm _).2 (hd.imp
        (fun h => by linarith [(abs_of_nonpos h0').symm.trans h]) fun h => ⟨h, h0'⟩)
      rw [hFJ]
      exact ⟨⟨hr.1, (hJα _).2 d.2⟩, hr⟩
  have hI : ConnectedSpace HeightInterval :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hsheet]
    exact isConnected_range hi.continuous
  · rw [hplus]
    exact (isConnected_half B (by simp)).image F hF.continuousOn
  · rw [hminus]
    exact (isConnected_half B (by simp)).image F hF.continuousOn
  -- the points on the sutures
  have hsut : P.rim α ∩ P.sutures = (fun d : D => J (d, ⟨0, by norm_num⟩)) '' B := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hx⟩
      obtain ⟨q, rfl⟩ := hJs x hx0.ge
      have h1 := (hJp q).1 ⟨hx0, hx.2.ge⟩
      have h2 := (hJm q).1 ⟨hx0, hx.2.le⟩
      have h3 : ((q.1 : M) ∈ γ.annuli) ∧ (q.2 : ℝ) = 0 := by
        rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
        · linarith
        · linarith
        · linarith
        · exact ⟨h1, le_antisymm h2' h1'⟩
      exact ⟨⟨q.1, (hJα q).1 hx1⟩, h3.1, congrArg J (Prod.ext rfl (Subtype.ext h3.2.symm))⟩
    · rintro ⟨d, hd, rfl⟩
      have h1 := (hJp (d, ⟨0, by norm_num⟩)).2 (.inr ⟨hd, le_rfl⟩)
      have h2 := (hJm (d, ⟨0, by norm_num⟩)).2 (.inr ⟨hd, le_rfl⟩)
      exact ⟨⟨h1.1, (hJα _).2 d.2⟩, h1.1, le_antisymm h2.2 h1.2⟩
  have hinj : Injective fun d : D => J (d, ⟨0, by norm_num⟩) := fun d d' h =>
    Subtype.ext (congrArg Prod.fst (hJ.injective h))
  have hB : B.Finite := Finite.of_finite_image (hsut ▸ hα.finite_rim_inter_sutures) hinj.injOn
  -- the rim is the double
  let i : double B → γ.rPlus × HeightInterval := fun q => (q.1.1, ⟨q.1.2, abs_le.1 q.2.1⟩)
  have hi' : IsEmbedding i := IsEmbedding.of_comp (by fun_prop)
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    ((IsEmbedding.subtypeVal.prodMap .id).comp IsEmbedding.subtypeVal :
      IsEmbedding fun q : double B => ((q.1.1 : γ.rPlus), q.1.2))
  have hiF : ∀ q : double B, J (i q) = F q := fun q => (hFJ q.1.1 ⟨q.1.2, abs_le.1 q.2.1⟩).symm
  have hrim : range (J ∘ i) = P.rim α := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      rw [comp_apply, hiF]
      rcases le_total 0 q.1.2 with h | h
      · exact (hplus.superset ⟨q, ⟨q.2, by linarith⟩, rfl⟩).1
      · exact (hminus.superset ⟨q, ⟨q.2, by linarith⟩, rfl⟩).1
    · intro hx
      rcases le_total 0 (P.sign x) with h | h
      · obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hplus.subset ⟨hx, hx.1, h⟩
        exact ⟨⟨q, hq⟩, hiF _⟩
      · obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hminus.subset ⟨hx, hx.1, h⟩
        exact ⟨⟨q, hq⟩, hiF _⟩
  have hχ : Canon.HasEulerChar (double B) 0 := hα.hasEulerChar_rim.of_homeomorph
    ((Homeomorph.setCongr hrim.symm).trans (hJ.comp hi').toHomeomorph.symm)
  obtain ⟨a, ha, hab⟩ := exists_hasEulerChar_of_double hB hχ
  have : ContractibleSpace HeightInterval :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  refine ⟨a, (ha.prod_contractible (Y := HeightInterval)).of_homeomorph
    (hi.toHomeomorph.trans (Homeomorph.setCongr hsheet)), ?_⟩
  rw [hab, zero_add, hsut, ncard_image_of_injective B hinj]

end FurtherTheorems.ZeroSurgery

end
