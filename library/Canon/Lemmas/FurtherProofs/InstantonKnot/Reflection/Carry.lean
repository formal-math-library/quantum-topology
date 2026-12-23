/-
Symmetries of a part which two manifolds have in common.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Symmetry

/-!
# Symmetries carried to another manifold

Let two manifolds with bundles have a part in common.  A symmetry of one of them which moves only a
compact piece of this part is a symmetry of the other one, too.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry.exists_carry`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {r : Λ → Equiv.Perm M} {U : Λ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M}
  {e : OpenPartialHomeomorph M N} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

open Classical in
/-- The map `g` of the common part. -/
private def carry (e : OpenPartialHomeomorph M N) (g : M → M) (y : N) : N :=
  if y ∈ e.target then e (g (e.symm y)) else y

omit [ChartedSpace H M] [IsManifold I ∞ M] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] in
private theorem carry_apply (g : M → M) {x : M} (hx : x ∈ e.source) :
    carry e g (e x) = e (g x) := by
  rw [carry, if_pos (e.map_source hx), e.left_inv hx]

omit [ChartedSpace H M] [IsManifold I ∞ M] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] in
private theorem carry_carry {g g' : M → M} (hg : ∀ x ∈ e.source, g x ∈ e.source)
    (hgg : ∀ x, g' (g x) = x) (y : N) : carry e g' (carry e g y) = y := by
  by_cases hy : y ∈ e.target
  · obtain ⟨x, hx, rfl⟩ := e.surjOn hy
    rw [carry_apply g hx, carry_apply g' (hg x hx), hgg]
  · rw [carry, carry, if_neg hy, if_neg hy]

omit [ChartedSpace H M] [IsManifold I ∞ M] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] in
private theorem carry_eq {g : M → M} (hg : ∀ x ∉ C, g x = x) {y : N} (hy : y ∉ e '' C) :
    carry e g y = y := by
  by_cases hy' : y ∈ e.target
  · obtain ⟨x, hx, rfl⟩ := e.surjOn hy'
    rw [carry_apply g hx, hg x fun h => hy (mem_image_of_mem e h)]
  · exact if_neg hy'

omit [ChartedSpace H M] [IsManifold I ∞ M] [ChartedSpace H' N] [IsManifold I' ∞ N] in
private theorem isClosed_image (hC : IsCompact C) (hCe : C ⊆ e.source) : IsClosed (e '' C) :=
  (hC.image_of_continuousOn (e.continuousOn.mono hCe)).isClosed

private theorem contMDiff_carry {g : Λ → M → M}
    (hg : ContMDiff (𝓘(ℝ, Λ).prod I) I ∞ fun q : Λ × M => g q.1 q.2)
    (hgs : ∀ l, ∀ x ∈ e.source, g l x ∈ e.source) (hgC : ∀ l, ∀ x ∉ C, g l x = x)
    (hC : IsCompact C) (hCe : C ⊆ e.source) (he : T.IsPositive T' e) :
    ContMDiff (𝓘(ℝ, Λ).prod I') I' ∞ fun q : Λ × N => carry e (g q.1) q.2 := fun q => by
  by_cases hq : q.2 ∈ e.target
  · have h1 : ContMDiffAt (𝓘(ℝ, Λ).prod I') (𝓘(ℝ, Λ).prod I) ∞
        (fun p : Λ × N => (p.1, e.symm p.2)) q := contMDiffAt_fst.prodMk
      ((he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hq)).comp q contMDiffAt_snd)
    refine ((he.contMDiffAt (hgs q.1 _ (e.map_target hq))).comp q
      ((hg _).comp q h1)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (e.open_target.mem_nhds hq)] with p hp
    exact if_pos hp
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually ((isClosed_image hC
      hCe).isOpen_compl.mem_nhds fun h =>
        hq (image_subset_iff.2 (fun x hx => e.map_source (hCe hx)) h))] with p hp
    exact carry_eq (hgC p.1) hp

/-- **A symmetry of a common part** of two manifolds with bundles, which moves a compact piece. -/
theorem exists_carry (h : F.IsSymmetry r U C) (hC : IsCompact C) (hCe : C ⊆ e.source)
    (he : T.IsPositive T' e) (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hc : F.IsCovered F'.toMetricBundle e V) :
    ∃ (r' : Λ → Equiv.Perm N) (U' : Λ → N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), F'.IsSymmetry r' U' (e '' C) ∧
      ∀ l, ∀ x ∈ e.source, r' l (e x) = e (r l x) ∧
        ∀ p, U' l (e x) (V x p) = V (r l x) (U l x p) := by
  classical
  have h1 (l : Λ) {x : M} (hx : x ∉ C) : (r l).symm x = x :=
    (r l).symm_apply_eq.2 (h.apply_eq l hx).symm
  have hs (l : Λ) : ∀ x ∈ e.source, r l x ∈ e.source := fun x hx => by
    by_cases hxC : r l x ∈ C
    · exact hCe hxC
    · rwa [← h1 l hxC, Equiv.symm_apply_apply]
  have hs' (l : Λ) : ∀ x ∈ e.source, (r l).symm x ∈ e.source := fun x hx => by
    by_cases hxC : (r l).symm x ∈ C
    · exact hCe hxC
    · rwa [← h.apply_eq l hxC, Equiv.apply_symm_apply]
  let r' (l : Λ) : Equiv.Perm N := ⟨carry e (r l), carry e (r l).symm,
    carry_carry (hs l) (r l).symm_apply_apply, carry_carry (hs' l) (r l).apply_symm_apply⟩
  let U' (l : Λ) (y : N) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if y ∈ e.target then
    (V (e.symm y)).symm.trans ((U l (e.symm y)).trans (V (r l (e.symm y)))) else .refl ℝ ℍ[ℝ]
  have hr (l : Λ) {x : M} (hx : x ∈ e.source) : r' l (e x) = e (r l x) := carry_apply _ hx
  have hU (l : Λ) {x : M} (hx : x ∈ e.source) :
      U' l (e x) = (V x).symm.trans ((U l x).trans (V (r l x))) := by
    simp only [U']
    rw [if_pos (e.map_source hx), e.left_inv hx]
  have hrC (l : Λ) {y : N} (hy : y ∉ e '' C) : r' l y = y := carry_eq (fun x => h.apply_eq l) hy
  have hUC (l : Λ) {y : N} (hy : y ∉ e '' C) : U' l y = .refl ℝ ℍ[ℝ] := by
    by_cases hy' : y ∈ e.target
    · obtain ⟨x, hx, rfl⟩ := e.surjOn hy'
      have hxC : x ∉ C := fun h => hy (mem_image_of_mem e h)
      rw [hU l hx, h.lift_eq l hxC, h.apply_eq l hxC]
      exact LinearIsometryEquiv.symm_trans_self _
    · exact if_neg hy'
  have hcl : ∀ {y : N}, y ∉ e.target → ∀ᶠ z in 𝓝 y, z ∉ e '' C := fun {y} hy =>
    (isClosed_image hC hCe).isOpen_compl.mem_nhds
      fun h => hy (image_subset_iff.2 (fun x hx => e.map_source (hCe hx)) h)
  refine ⟨r', U', ⟨contMDiff_carry h.contMDiff hs (fun l x => h.apply_eq l) hC hCe he,
    contMDiff_carry h.contMDiff_symm hs' (fun l x => h1 l) hC hCe he, fun l y => ?_,
    fun l y p q => ?_, fun {k m q} hk hm => ?_, fun l y => hrC l, fun l y => hUC l⟩, fun l x hx =>
      ⟨hr l hx, fun p => by rw [hU l hx]; simp⟩⟩
  · by_cases hy : y ∈ e.target
    · obtain ⟨B, hB, hB'⟩ := ((he.symm.trans (h.isPositive l)).trans he).exists_matrix y
        ⟨⟨hy, trivial⟩, hs l _ (e.map_target hy)⟩
      have h2 : r' l =ᶠ[𝓝 y] ((e.symm.trans
          (h.diffeomorph l).toHomeomorph.toOpenPartialHomeomorph).trans e) := by
        filter_upwards [e.open_target.mem_nhds hy] with z hz using if_pos hz
      refine ⟨B, hB, fun i => ?_⟩
      rw [h2.mfderiv_eq]
      exact (hB' i).trans (congrArg (fun z => (∑ j, B i j • (T'.frame j z : E') : E'))
        h2.eq_of_nhds.symm)
    · have h2 : r' l =ᶠ[𝓝 y] id := (hcl hy).mono fun z => hrC l
      refine ⟨1, by simp, fun i => ?_⟩
      rw [h2.mfderiv_eq, mfderiv_id]
      exact (by simp [Matrix.one_apply] : (T'.frame i y : E') =
        ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • (T'.frame j y : E')).trans (congrArg (fun z =>
          (∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • (T'.frame j z : E') : E')) h2.eq_of_nhds.symm)
  · by_cases hy : y ∈ e.target
    · obtain ⟨x, hx, rfl⟩ := e.surjOn hy
      have h2 (p q : ℍ[ℝ]) : (V x).symm (p * q) = (V x).symm p * (V x).symm q := by
        rw [LinearIsometryEquiv.symm_apply_eq, hV, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
      rw [hU l hx]
      simp [h2, h.map_mul, hV]
    · rw [show U' l y = .refl ℝ ℍ[ℝ] from if_neg hy]
      rfl
  · by_cases hq : q.2 ∈ e.target
    · have hx := e.map_target hq
      have h2 : ContMDiffAt (𝓘(ℝ, Λ).prod I') (𝓘(ℝ, Λ).prod I) ∞
          (fun p : Λ × N => (p.1, e.symm p.2)) q := contMDiffAt_fst.prodMk
        ((he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hq)).comp q contMDiffAt_snd)
      have h3 := hc k _ _ (hs q.1 _ hx) (by rwa [← hr q.1 hx, e.right_inv hq])
        (T.mem_source_index _)
      have h4 := h.contMDiffAt_lift (q := (q.1, e.symm q.2)) (T.mem_source_index _)
        (T.mem_source_index _)
      have h5 := MetricBundle.IsCovered.symm hc he.contMDiffOn_symm _ m q.2 hq
        (T.mem_source_index _) hm
      refine ((h3.comp q ((h.contMDiff _).comp q h2)).clm_comp ((h4.comp q h2).clm_comp
        (h5.comp q contMDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (e.open_target.mem_nhds hq)] with p hp
      obtain ⟨x, hx, hxp⟩ := e.surjOn hp
      refine ContinuousLinearMap.ext fun v => ?_
      simp [MetricBundle.readMap, ← hxp, hU _ hx, hr _ hx, e.left_inv hx]
    · have h2 := hcl hq
      rw [hrC _ h2.self_of_nhds] at hk
      have h3 : ContMDiffAt (𝓘(ℝ, Λ).prod I') 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
          (fun p : Λ × N => (F'.change k m p.2 : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) q :=
        (F'.contMDiffAt_change hk hm).comp q contMDiffAt_snd
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually h2] with p hp
      rw [hUC _ hp, hrC _ hp]
      rfl

end FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry
