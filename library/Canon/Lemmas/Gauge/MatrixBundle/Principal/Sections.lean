/-
Every smooth principal bundle is given by transition functions.
-/
import Canon.Lemmas.Gauge.MatrixBundle.Principal.Basic

/-!
# Transition functions of a smooth principal bundle

## Main results

* `Gauge.MatrixBundle.exists_presents_of_sections`: smooth sections over the members of an open
  cover have transition functions.
* `Gauge.MatrixBundle.exists_presents_bundle`: every smooth principal bundle is presented by
  transition functions.
-/

open Bundle MulOpposite Set Filter Function LieGroup
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u w uM uK

namespace Gauge.MatrixBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type uK} [TopologicalSpace K] [ChartedSpace F K] [Group K] [LieGroup 𝓘(ℝ, F) ∞ K]
  [CompactSpace K] [T2Space K]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {ι : K →* 𝔸}
  {B : PrincipalBundle.{u} K M} [ChartedSpace H' B.E] [IsManifold I' ∞ B.E]

/-- **Every smooth principal bundle with smooth sections over the members of an open cover** is
presented by transition functions. -/
theorem exists_presents_of_sections (hB : B.IsSmooth I 𝓘(ℝ, F) I') (hι : Continuous ι)
    (hinj : Injective ι) {κ : Type w} {U : κ → Set M} (hU : ∀ a, IsOpen (U a))
    (hc : ∀ x, ∃ a, x ∈ U a) {s : κ → M → B.E} (hs : ∀ a, ContMDiffOn I I' ∞ (s a) (U a))
    (hp : ∀ a, ∀ x ∈ U a, B.proj (s a x) = x) :
    ∃ (P : MatrixBundle.{w} I M (MonoidHom.mrange ι)) (e : P.ι ≃ κ),
      (∀ i, P.baseSet i = U (e i)) ∧ P.Presents I' ι B fun i => s (e i) := by
  choose τ hτ hτs using fun a => PrincipalBundle.exists_contMDiffOn_coord hB (hU a) (hs a) (hp a)
  have h1 (a b : κ) (x : M) (hx : x ∈ U a ∩ U b) : op (τ a (s b x)) • s a x = s b x := by
    have h := (hτs a (s b x) (by rw [hp b x hx.2]; exact hx.1) _).2 rfl
    rwa [hp b x hx.2] at h
  have h2 (p : B.E) (g g' : K) (h : op g • p = op g' • p) : g = g' :=
    PrincipalBundle.op_smul_eq_op_smul_iff.1 h
  refine ⟨⟨κ, U, hU, hc, fun a b x => ι (τ a (s b x)), fun a b => ?_, fun a b x _ => ⟨_, rfl⟩,
    fun a x hx => ?_, fun a b c x hx => ?_⟩, Equiv.refl κ, fun _ => rfl, hs, hp,
    fun a b x hx g hg => ?_⟩
  · refine (contMDiff_rep (E := F) hι).comp_contMDiffOn ((hτ a).comp
      ((hs b).mono inter_subset_right) fun x hx => ?_)
    show B.proj (s b x) ∈ U a
    rw [hp b x hx.2]
    exact hx.1
  · rw [h2 (s a x) _ 1 ((h1 a a x ⟨hx, hx⟩).trans (one_smul _ _).symm), map_one]
  · rw [← map_mul]
    refine congrArg ι (h2 (s a x) _ _ ?_)
    rw [op_mul, mul_smul, h1 a b x hx.1, h1 b c x ⟨hx.1.2, hx.2⟩, h1 a c x ⟨hx.1.1, hx.2⟩]
  · rw [hinj hg]
    exact (h1 a b x hx).symm

/-- **Every smooth principal bundle** is presented by transition functions. -/
theorem exists_presents_bundle (hB : B.IsSmooth I 𝓘(ℝ, F) I') (hι : Continuous ι)
    (hinj : Injective ι) :
    ∃ (P : MatrixBundle.{uM} I M (MonoidHom.mrange ι)) (s : P.ι → M → B.E),
      P.Presents I' ι B s := by
  choose e he _ _ h using hB.exists_trivialization
  have h1 (b : M) : ContMDiffOn I I' ∞ (fun x => (e b).toOpenPartialHomeomorph.symm (x, (1 : K)))
      (e b).baseSet :=
    (h b).comp (contMDiffOn_id.prodMk contMDiffOn_const) fun x hx => (e b).mem_target.2 hx
  obtain ⟨P, _, _, hP⟩ := exists_presents_of_sections hB hι hinj (fun b => (e b).open_baseSet)
    (fun x => ⟨x, he x⟩) h1 fun b x hx => (e b).proj_symm_apply ((e b).mem_target.2 hx)
  exact ⟨P, _, hP⟩

end Gauge.MatrixBundle
