/-
An onto Cauchy-Riemann operator on the marked half plane becomes bijective by values at points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Bordered
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Evaluation
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Framing of an onto operator

If no element of the kernel of an onto operator on the half plane with marked points vanishes on a
set, then the values on that set are coordinates of the kernel, and as many equations as it has
dimensions, each a sum of linear functions of values there, make the operator bijective.

## Main results

* `ScaledHalfPlane.exists_equiv_of_separating`: the same for any operator and linear functions.
* `ScaledHalfPlane.BorderedOperator.exists_isInvertible_of_surjective`: the framing.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

/-- Linear functions that separate the elements of the kernel of an onto operator have as many
combinations as it has dimensions that make the operator bijective. -/
theorem exists_equiv_of_separating {V W L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [AddCommMonoid L]
    [Module ℝ L] (T : V →L[ℝ] W) (hs : Function.Surjective T) [FiniteDimensional ℝ T.ker]
    (Φ : L →ₗ[ℝ] V →L[ℝ] ℝ) (S : Submodule ℝ L)
    (h : ∀ x, T x = 0 → (∀ ℓ ∈ S, Φ ℓ x = 0) → x = 0) :
    ∃ (f : Fin (Module.finrank ℝ T.ker) → L)
      (e : V ≃L[ℝ] W × (Fin (Module.finrank ℝ T.ker) → ℝ)),
      (∀ i, f i ∈ S) ∧ ∀ x, e x = (T x, fun i => Φ (f i) x) := by
  let Ψ : L →ₗ[ℝ] Module.Dual ℝ T.ker :=
    { toFun ℓ := (Φ ℓ).toLinearMap.comp T.ker.subtype
      map_add' ℓ ℓ' := by ext; simp
      map_smul' c ℓ := by ext; simp }
  have hΨ : S.map Ψ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S.map Ψ),
      ← Submodule.dualAnnihilator_bot]
    congr 1
    refine eq_bot_iff.2 fun x hx => Subtype.ext (h x x.2 fun ℓ hℓ => ?_)
    exact (Submodule.mem_dualCoannihilator x).1 hx _ (mem_image_of_mem Ψ hℓ)
  let b := Module.finBasis ℝ T.ker
  have h1 (i) : ∃ f ∈ S, Ψ f = b.coord i := hΨ.ge trivial
  choose f hfS hf using h1
  have hf' (i) (x : T.ker) : Φ (f i) x = b.repr x i := LinearMap.congr_fun (hf i) x
  let A : V →L[ℝ] W × (Fin (Module.finrank ℝ T.ker) → ℝ) := T.prod (.pi fun i => Φ (f i))
  have hA : Function.Bijective A := by
    refine ⟨(injective_iff_map_eq_zero A).2 fun x hx => ?_, fun ⟨y, c⟩ => ?_⟩
    · have h2 := Prod.mk.inj hx
      have h3 : (⟨x, h2.1⟩ : T.ker) = 0 := b.ext_elem fun i => by
        rw [← hf', map_zero]
        exact congrFun h2.2 i
      exact congrArg Subtype.val h3
    · obtain ⟨x, rfl⟩ := hs y
      set k := b.equivFun.symm fun i => c i - Φ (f i) x
      refine ⟨x + k, Prod.ext ?_ (funext fun i => ?_)⟩
      · exact (map_add T x k).trans (add_eq_left.2 k.2)
      · show Φ (f i) (x + k) = c i
        rw [map_add, hf', ← b.equivFun_apply, LinearEquiv.apply_symm_apply, add_sub_cancel]
  exact ⟨f, .ofBijective A (LinearMap.ker_eq_bot.2 hA.1) (LinearMap.range_eq_top.2 hA.2), hfS,
    fun x => rfl⟩

namespace BorderedOperator

/-- **Framing.**  An operator with added unknowns that is onto becomes bijective by as many
equations as its kernel has dimensions, with values in a set where no element of the kernel
vanishes. -/
theorem exists_isInvertible_of_surjective {d : ℕ} {U Q : Type*} [Fintype U]
    (P : BorderedOperator d U Q) {N : ℕ} {C : ℝ} (hP : P.IsAdmissible N C)
    {T : sections P.marks P.weight P.boundary × (U → ℝ) →L[ℝ]
      Lp (Fin d → ℂ) 4 (area P.marks P.weight)}
    (hT : ∀ x, T x =ᵐ[area P.marks P.weight] fun z =>
      operator P.marks P.weight P.boundary P.term x.1 z +
        scale P.marks z • ∑ j, x.2 j • P.vector j z)
    (hs : Function.Surjective T) [FiniteDimensional ℝ T.ker] {O : Set ℂ}
    (hO : O ⊆ upperHalf \ P.marks)
    (hker : ∀ x, T x = 0 → ∀ v : ℂ → Fin d → ℂ, ContinuousOn v (upperHalf \ P.marks) →
      (fun z => (x.1.1 z).1) =ᵐ[area P.marks P.weight] v → (∀ z ∈ O, v z = 0) → x = 0) :
    ∃ (f : Fin (Module.finrank ℝ T.ker) → ℂ →₀ ((Fin d → ℂ) →L[ℝ] ℝ)) (M : ℝ),
      (∀ i, ∀ z ∈ (f i).support, z ∈ O) ∧
      (⟨P.marks, P.weight, P.boundary, P.term, P.vector, f⟩ :
        BorderedOperator d U (Fin (Module.finrank ℝ T.ker))).IsInvertible M := by
  have hev (z : ℂ) : ∃ E : sections P.marks P.weight P.boundary →L[ℝ] Fin d → ℂ,
      z ∈ upperHalf \ P.marks → ∀ (ξ : sections P.marks P.weight P.boundary) (v : ℂ → Fin d → ℂ),
        ContinuousOn v (upperHalf \ P.marks) →
          (fun z => (ξ.1 z).1) =ᵐ[area P.marks P.weight] v → E ξ = v z := by
    by_cases hz : z ∈ upperHalf \ P.marks
    · obtain ⟨c, -, hc⟩ := exists_evaluation d P.marks.card C
      obtain ⟨E, -, hE⟩ := hc _ _ hP.isMarking le_rfl hP.isWeight P.boundary z hz
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose E hE using hev
  have : CompleteSpace (sections P.marks P.weight P.boundary) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Φ : (ℂ →₀ ((Fin d → ℂ) →L[ℝ] ℝ)) →ₗ[ℝ]
      sections P.marks P.weight P.boundary × (U → ℝ) →L[ℝ] ℝ := Finsupp.lsum ℝ fun z =>
    { toFun ℓ := (ℓ.comp (E z)).comp (.fst ℝ _ _)
      map_add' ℓ ℓ' := rfl
      map_smul' c ℓ := rfl }
  have hΦ (f : ℂ →₀ ((Fin d → ℂ) →L[ℝ] ℝ)) (x) : Φ f x = f.sum fun z ℓ => ℓ (E z x.1) := by
    simp only [Φ, Finsupp.lsum_apply, Finsupp.sum, sum_apply]
    rfl
  obtain ⟨f, e, hf, he⟩ := exists_equiv_of_separating T hs Φ
    (Finsupp.supported ((Fin d → ℂ) →L[ℝ] ℝ) ℝ O)
    fun x hx hℓ => by
      obtain ⟨c, hc, hrep⟩ := exists_representative d P.marks.card C
      obtain ⟨v, hv, -, hvx, -⟩ := hrep _ _ hP.isMarking le_rfl hP.isWeight P.boundary x.1
      refine hker x hx v hv hvx fun z hz => ?_
      rw [← hE z (hO hz) _ v hv hvx]
      refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ => ?_
      simpa [hΦ] using hℓ _ (Finsupp.single_mem_supported ℝ ℓ hz)
  have h1 (x) : (e x).1 =ᵐ[area P.marks P.weight] fun z =>
      operator P.marks P.weight P.boundary P.term x.1 z +
        scale P.marks z • ∑ j, x.2 j • P.vector j z := by
    rw [he]
    exact hT x
  have h2 (v : ℂ → Fin d → ℂ) (hv : IsTest P.marks P.boundary v)
      (ξ : sections P.marks P.weight P.boundary) (hξ : ξ =ᵐ[area P.marks P.weight] jet P.marks v)
      (y : U → ℝ) (i) : (e (ξ, y)).2 i = (f i).sum fun z ℓ => ℓ (v z) := by
    rw [he]
    refine (hΦ _ _).trans (Finsupp.sum_congr fun z hz => ?_)
    rw [hE z (hO (hf i hz)) ξ v (hv.contDiffOn.continuousOn.mono sdiff_subset)
      (hξ.mono fun z hz => congrArg Prod.fst hz)]
  exact ⟨f, _, fun i z hz => hf i hz, e, le_rfl, h1, h2⟩

end BorderedOperator

end ScaledHalfPlane

end
