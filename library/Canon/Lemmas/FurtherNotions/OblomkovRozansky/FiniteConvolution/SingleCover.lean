import Canon.Lemmas.MatrixFactorization.WeightedCechLeading
import Canon.Lemmas.OblomkovRozansky.FixedPart

/-!
# Čech complexes of a cover with one member

When a cover has one member, on which the index acts by the identity, the Čech complex is the
module itself.  So if its homology is finite-dimensional in a weight, the cycles of that weight are
boundaries up to a finite-dimensional space.

## Main definitions

* `LocalizedCech.WeightedModule.restrictWeights`: the module with the weights of another monoid.

## Main results

* `LocalizedCech.WeightedModule.exists_fg_of_homology`: the cycles of a weight.
* `LocalizedCech.WeightedModule.IsLeadingPart.restrictWeights`: the leading part.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial OblomkovRozansky

namespace LocalizedCech.WeightedModule

section

variable {ι : Type} {Γ Γ' : Type*} [CommMonoid Γ] [CommMonoid Γ'] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}

/-- The same module with the weights of another monoid. -/
def restrictWeights (N : WeightedModule χ δ) (g : Γ' →* Γ) :
    WeightedModule (fun i => (χ i).comp g) (δ.comp g) where
  carrier := N.carrier
  action := N.action.comp g
  action_smul s := N.action_smul (g s)
  differential := N.differential
  differential_action s := N.differential_action (g s)
  iSup_weightVectors := iSup_weightVectors_comp N.iSup_weightVectors g

/-- The leading part stays one when the weights are restricted. -/
theorem IsLeadingPart.restrictWeights {N : WeightedModule χ δ}
    {A M : WeightedModule (countedIndex χ) (countedDegree δ)}
    {e : ℤ → Module.End (MvPolynomial ι ℂ) N.carrier} {m : ℕ}
    {d₀ d₁ : Module.End (MvPolynomial ι ℂ) N.carrier}
    {f : A.carrier →ₗ[MvPolynomial ι ℂ] N.carrier} {q : A.carrier →ₗ[MvPolynomial ι ℂ] M.carrier}
    (h : N.IsLeadingPart e m d₀ d₁ f q) (g : Γ' →* Γ) :
    (N.restrictWeights g).IsLeadingPart (A := A.restrictWeights (g.prodMap (MonoidHom.id ℂˣ)))
      (M := M.restrictWeights (g.prodMap (MonoidHom.id ℂˣ))) e m d₀ d₁ f q where
  sum_eq := h.sum_eq
  proj := h.proj
  proj_action z s := h.proj_action z (g s)
  lower := h.lower
  diag := h.diag
  next := h.next
  comm := h.comm
  base_action s := h.base_action (g s)
  step_action s := h.step_action (g s)
  injective := h.injective
  range_eq := h.range_eq
  surjective := h.surjective
  ker_eq := h.ker_eq
  action s r := h.action (g s) r
  map_action x := h.map_action (g x.1, x.2)
  map_differential := h.map_differential

end

variable {Γ : Type*} [CommMonoid Γ] {χ : Unit → Γ →* ℂˣ} {δ : Γ →* ℂˣ} (N : WeightedModule χ δ)

/-- The index acts by the identity. -/
def IsTrivialCover : Prop :=
  ∀ m : N.carrier, (X () : MvPolynomial Unit ℂ) • m = m

variable {N} (hX : N.IsTrivialCover)
include hX

theorem indexProd_pow_smul_eq (J : Finset Unit) (k : ℕ) (m : N.carrier) :
    indexProd J ^ k • m = m := by
  have h : indexProd J • m = m := by
    induction J using Finset.induction with
    | empty => simp [indexProd]
    | insert i J hi ih => rw [indexProd, Finset.prod_insert hi, mul_smul, ih, hX]
  induction k with
  | zero => rw [pow_zero, one_smul]
  | succ k ih => rw [pow_succ, mul_smul, h, ih]

/-- The sections are the elements of the module. -/
theorem toLocal_bijective (J : Finset Unit) : Function.Bijective (N.toLocal J) := by
  refine ⟨(injective_iff_map_eq_zero (N.toLocal J)).2 fun m hm => ?_, fun x => ?_⟩
  · obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers (indexProd J)) (N.toLocal J)).1 hm
    rw [← indexProd_pow_smul_eq hX J k m]
    exact hk
  · obtain ⟨⟨m, _, k, rfl⟩, hm⟩ :=
      IsLocalizedModule.surj (Submonoid.powers (indexProd J)) (N.toLocal J) x
    refine ⟨m, N.smul_pow_injective J k ?_⟩
    show indexProd J ^ k • N.toLocal J m = indexProd J ^ k • x
    rw [← map_smul, indexProd_pow_smul_eq hX]
    exact hm.symm

/-- The homology of a finite-dimensional module is finite-dimensional. -/
theorem finiteDimensional_homology_of_carrier [FiniteDimensional ℂ N.carrier] (I : Finset Unit)
    (c : Γ →* ℂˣ) : FiniteDimensional ℂ (N.Homology I c) := by
  have (J : Finset Unit) : FiniteDimensional ℂ (N.Local J) :=
    Module.Finite.of_surjective ((N.toLocal J).restrictScalars ℂ) (toLocal_bijective hX J).2
  infer_instance

/-- **Cycles.** When the homology of a weight is finite-dimensional, its cycles are boundaries up to
a finite-dimensional space. -/
theorem exists_fg_of_homology (hχ : χ () = 1) {c : Γ →* ℂˣ}
    (h : FiniteDimensional ℂ (N.Homology univ c)) :
    ∃ V : Submodule ℂ N.carrier, V.FG ∧ ∀ m ∈ N.weightSpace (c * δ), N.differential m = 0 →
      ∃ v ∈ V, ∃ m' ∈ N.weightSpace (c * δ * δ), m = v + N.differential m' := by
  obtain ⟨S, hS, hle⟩ := Submodule.finite_quotient_submoduleOf_iff.1 h
  let J : Finset Unit := univ
  have hJ : J ∈ cover univ := ⟨univ_nonempty, subset_rfl⟩
  let e : N.carrier ≃ₗ[ℂ] N.Local J :=
    LinearEquiv.ofBijective ((N.toLocal J).restrictScalars ℂ) (toLocal_bijective hX J)
  have hcover : ∀ K : Finset Unit, K ≠ J → K ∉ cover univ := fun K hK h' => hK
    (eq_univ_iff_forall.2 fun i => by obtain ⟨j, hj⟩ := h'.1; exact Subsingleton.elim j i ▸ hj)
  have hd : ∀ y : N.Cochain, y ∅ = 0 → ∀ m, y J = N.toLocal J m →
      N.coverDifferential univ y J = N.toLocal J (-N.differential m) := fun y hy m hm => by
    rw [coverDifferential_apply, proj_apply_of_mem hJ, LocalizedCech.differential_apply, hm,
      localEnd_apply, Finset.sum_eq_zero fun i _ => ?_, add_zero, map_neg]
    · simp [J]
    · have hy' : ∀ K : Finset Unit, (∀ j, j ∉ K) → y K = 0 := fun K hK =>
        eq_empty_of_forall_notMem hK ▸ hy
      refine (congrArg _ (congrArg _ (hy' _ fun j hj =>
        (mem_erase.1 hj).1 (Subsingleton.elim _ _)))).trans ?_
      rw [map_zero, smul_zero]
  refine ⟨(S.map (LinearMap.proj J)).map e.symm.toLinearMap, (hS.map _).map _, fun m hm h0 => ?_⟩
  have hx : Pi.single J (N.toLocal J m) ∈ N.cycles univ c := by
    refine ⟨⟨fun K hK => Pi.single_eq_of_ne (by rintro rfl; exact hK hJ) _, fun K => ?_⟩, ?_⟩
    · by_cases hK : K = J
      · subst hK
        rw [Pi.single_eq_same]
        exact ⟨0, m, N.weightSpace_congr (fun s => by simp [J]) hm, by simp⟩
      · rw [Pi.single_eq_of_ne hK]
        exact zero_mem _
    · refine funext fun K => ?_
      by_cases hK : K = J
      · subst hK
        rw [hd _ (Pi.single_eq_of_ne (univ_nonempty (α := Unit)).ne_empty.symm _) m
          (Pi.single_eq_same _ _), h0, neg_zero, map_zero, Pi.zero_apply]
      · rw [coverDifferential_apply, proj_apply_of_notMem (hcover K hK), Pi.zero_apply]
  obtain ⟨s, hs, _, ⟨y, hy, rfl⟩, hsum⟩ := Submodule.mem_sup.1 (hle hx)
  obtain ⟨k, m', hm', hk⟩ := hy.2 J
  have hyJ : y J = N.toLocal J m' := by
    obtain ⟨m₁, hm₁⟩ := (toLocal_bijective hX J).2 (y J)
    rw [← hk, ← hm₁, ← map_smul, indexProd_pow_smul_eq hX]
  refine ⟨_, Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hs), -m', neg_mem ?_, ?_⟩
  · exact N.weightSpace_congr (fun s => by simp [J, weightProd, hχ]) hm'
  · refine e.injective ?_
    have h₁ := congrFun hsum J
    rw [Pi.add_apply, hd y (hy.1 ∅ fun h' => not_nonempty_empty h'.1) m' hyJ,
      Pi.single_eq_same] at h₁
    rw [map_add, map_neg]
    exact h₁.symm.trans (congrArg (· + _) (e.apply_symm_apply (s J)).symm)

end LocalizedCech.WeightedModule
