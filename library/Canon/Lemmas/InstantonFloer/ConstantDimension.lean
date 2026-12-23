/-
The dimension of moduli spaces at constant solutions over the cylinder.
-/
import Canon.Lemmas.InstantonFloer.ConstantSolutions
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticSolutions

/-!
# Dimensions at constant solutions

## Main results

* `SingularInstanton.TranslationFamily.finrank_parameterSpace`: the number of parameters.
* `SingularInstanton.AuxData.hasDimension_constant`: at a critical point the moduli space over the
  cylinder has the dimension of the space of parameters.
-/

open scoped ContDiff Quaternion

noncomputable section

namespace SingularInstanton

namespace TranslationFamily

variable {N : ℕ} {I : Finset (Fin N)} (hI : I.Nonempty)
include hI

/-- The space of parameters is one dimension smaller than the number of moving pieces. -/
theorem finrank_parameterSpace : Module.finrank ℝ (parameterSpace I) = I.card - 1 := by
  classical
  set i₀ := I.min' hI
  have h₀ : i₀ ∈ I := I.min'_mem hI
  let f : parameterSpace I →ₗ[ℝ] (↥(I.erase i₀) → ℝ) :=
    { toFun := fun v j => v.1 j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hsum : ∀ v : Fin N → ℝ, (∀ i, i ∉ I → v i = 0) → ∑ i, v i = v i₀ + ∑ i ∈ I.erase i₀, v i :=
    fun v hv => by
      rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => hv i hi,
        Finset.add_sum_erase I v h₀]
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun v hv => Subtype.ext (funext fun i => ?_),
      fun w => ?_⟩
    · have h1 : ∀ i ∈ I.erase i₀, v.1 i = 0 := fun i hi => congrFun hv ⟨i, hi⟩
      by_cases hi : i ∈ I
      · by_cases hi0 : i = i₀
        · have h2 := hsum v.1 v.2.1
          rw [v.2.2, Finset.sum_eq_zero h1, add_zero] at h2
          rw [hi0]
          exact h2.symm
        · exact h1 i (Finset.mem_erase.2 ⟨hi0, hi⟩)
      · exact v.2.1 i hi
    · let u : Fin N → ℝ := fun i => if h : i ∈ I.erase i₀ then w ⟨i, h⟩ else 0
      have hu : ∀ i (h : i ∈ I.erase i₀), u i = w ⟨i, h⟩ := fun i h => dif_pos h
      let v : Fin N → ℝ := fun i => if i = i₀ then -∑ j ∈ I.erase i₀, u j else u i
      have hv : ∀ i ∈ I.erase i₀, v i = u i := fun i hi => if_neg (Finset.ne_of_mem_erase hi)
      have hv0 : ∀ i, i ∉ I → v i = 0 := fun i hi => by
        have h1 : i ≠ i₀ := fun e => hi (e ▸ h₀)
        simp only [v, if_neg h1]
        exact dif_neg fun h => hi (Finset.mem_of_mem_erase h)
      refine ⟨⟨v, hv0, ?_⟩, funext fun j => ?_⟩
      · rw [hsum v hv0, Finset.sum_congr rfl hv]
        simp [v]
      · exact (hv j j.2).trans (hu j j.2)
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Finset.card_erase_of_mem h₀]

/-- Where the linearised operator is a bijection the moduli space has the dimension of the space of
parameters. -/
theorem hasDimension_of_bijOn {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
    {P : (Fin N → ℝ) → ℝ → Form → Form} {τ : Fin N → ℝ} {A : PairPath}
    (h : let S := cobordismSpaces (W τ) (G τ)
      let D := cobordismOperator (W τ) (G τ) (P τ) A
      Set.BijOn (S.extend D 0) (S.domain D 0) (S.values 0)) :
    HasDimension I W G P τ A (I.card - 1) := by
  refine ⟨⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, ⟨fun j => j.elim0, fun i => i.elim0,
    fun _ _ _ _ => funext fun i => i.elim0, fun _ _ _ => funext fun i => i.elim0,
    fun f hf y => ?_⟩, ?_⟩
  · obtain ⟨u, hu, hf'⟩ := h.surjOn hf
    refine ⟨(u, Fin.elim0), ⟨hu, Prod.ext ?_ (funext fun i => i.elim0)⟩, fun x hx => ?_⟩
    · exact (add_zero _).trans hf'
    · refine Prod.ext (h.injOn hx.1 hu ?_) (funext fun j => j.elim0)
      exact ((add_zero _).symm.trans (congrArg Prod.fst hx.2)).trans hf'.symm
  · rw [finrank_parameterSpace hI, Nat.cast_sub hI.card_pos]
    simp

end TranslationFamily

namespace AuxData

open TranslationFamily

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  (a : AuxData Γ M) {N : ℕ} {I : Finset (Fin N)} (hI : I.Nonempty)
  (hM : M ∈ criticalSet Γ.complement a.metric M a.perturbation)
include hM

include hI in
/-- The dimension of the moduli space at a non-degenerate critical point. -/
theorem hasDimension_constant (ht : IsTame Γ.complement a.metric M a.perturbation)
    (τ : Fin N → ℝ) :
    HasDimension I (fun _ _ => Γ.complement) (fun _ _ x => productGram (a.metric x))
      (fun _ _ B => starTwo a.metric (variation Γ.complement a.perturbation B)) τ (fun _ => (0, M))
      (I.card - 1) :=
  hasDimension_of_bijOn hI (FurtherProofs.Orbifold.bijOn_cobordismOperator_of_isTame ht
    a.isAdmissible.2.2.1 a.isSingularModel hM.1 (a.isAdmissible.1 M hM).1).2

end AuxData

end SingularInstanton
