import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.FurtherNotions.FredholmPaths.Invertible

/-!
# Paths of Fredholm operators

Two Fredholm operators of an infinite-dimensional separable real Hilbert space are joined by a path
of Fredholm operators if and only if they have the same index: up to an operator of finite rank one
is the product of the other and an invertible operator.

## Main results

* `FurtherNotions.index_quasiInverse`: the index of a quasi-inverse.
* `FurtherNotions.joinedIn_isFredholm_iff`: the index classifies Fredholm operators up to paths.
-/

open Topology Set Module
open ContinuousLinearMap (IsFredholm)
open scoped LinearMap.FiniteRangeSetoid

noncomputable section

namespace FurtherNotions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Operators that differ by one of finite rank from a Fredholm operator are Fredholm. -/
theorem isFredholm_of_equiv {S T : X →L[ℝ] Y} (hT : IsFredholm T)
    (h : S.toLinearMap ≈ T.toLinearMap) : IsFredholm S := by
  obtain ⟨v, hv⟩ := hT.exists_isQuasiInverse
  exact .of_isQuasiInverse (hv.congr (Setoid.refl _) h)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Fredholm operators that differ by one of finite rank are joined by Fredholm operators. -/
theorem joinedIn_isFredholm_of_equiv {S T : X →L[ℝ] Y} (hT : IsFredholm T)
    (h : S.toLinearMap ≈ T.toLinearMap) : JoinedIn {u : X →L[ℝ] Y | IsFredholm u} S T := by
  refine ⟨⟨⟨fun t => S + (t : ℝ) • (T - S), by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
  refine isFredholm_of_equiv hT ?_
  rw [LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange] at h ⊢
  convert h.smul (c := 1 - (t : ℝ)) using 1
  ext x
  simp
  module

/-- An operator of index zero becomes invertible when an operator of finite rank is added. -/
theorem exists_isUnit_equiv {T : X →L[ℝ] X} (hT : IsFredholm T) (h : T.toLinearMap.index = 0) :
    ∃ B : X →L[ℝ] X, IsUnit B ∧ B.toLinearMap ≈ T.toLinearMap := by
  have := hT.finite_ker
  have : FiniteDimensional ℝ (X ⧸ T.range) := hT.finite_coker
  obtain ⟨p, hp⟩ := hT.closedComplemented_ker
  obtain ⟨Z, hZ⟩ := T.range.exists_isCompl
  let q : (X ⧸ T.range) ≃ₗ[ℝ] Z := Submodule.quotientEquivOfIsCompl _ _ hZ
  have : FiniteDimensional ℝ Z := q.finiteDimensional
  let φ : T.ker ≃ₗ[ℝ] Z := LinearEquiv.ofFinrankEq _ _ (by
    rw [← q.finrank_eq]
    rw [LinearMap.index_eq_finrank_sub] at h
    omega)
  let F : X →L[ℝ] X := Z.subtypeL ∘L φ.toLinearMap.toContinuousLinearMap ∘L p
  have hF x : F x = φ (p x) := rfl
  refine ⟨T + F, ContinuousLinearMap.isUnit_iff_bijective.2 ⟨?_, fun y => ?_⟩, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    change T x + φ (p x) = 0 at hx
    have hx' : T x ∈ T.range ⊓ Z :=
      ⟨⟨x, rfl⟩, (eq_neg_of_add_eq_zero_left hx) ▸ Z.neg_mem (φ (p x)).2⟩
    rw [hZ.inf_eq_bot, Submodule.mem_bot] at hx'
    rw [hx', zero_add, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at hx
    have := hp ⟨x, hx'⟩
    rw [show p (⟨x, hx'⟩ : T.ker) = p x from rfl, hx] at this
    exact congrArg Subtype.val this.symm
  · obtain ⟨_, ⟨a, rfl⟩, b, hb, rfl⟩ :=
      Submodule.mem_sup.1 (hZ.sup_eq_top.ge (Submodule.mem_top (x := y)))
    refine ⟨a - p a + φ.symm ⟨b, hb⟩, ?_⟩
    have h₁ (k : T.ker) : T k = 0 := k.2
    change T (a - p a + φ.symm ⟨b, hb⟩) + φ (p (a - p a + φ.symm ⟨b, hb⟩)) = T a + b
    rw [map_add T, map_sub T, h₁, h₁, map_add p, map_sub p, hp, hp, sub_self, zero_add,
      φ.apply_symm_apply]
    simp
  · rw [LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange]
    have : (T + F).toLinearMap - T.toLinearMap = Z.subtype ∘ₗ (φ.toLinearMap ∘ₗ p.toLinearMap) := by
      ext x
      simp [hF]
    rw [this]
    rw [← LinearMap.comp_assoc]
    exact LinearMap.HasFiniteRange.comp_right
      (LinearMap.HasFiniteRange.of_finite_dom (f := Z.subtype ∘ₗ φ.toLinearMap)) _

omit [CompleteSpace X] in
/-- Composition with a Fredholm operator keeps paths of invertible operators Fredholm. -/
theorem joinedIn_isFredholm_mul {T A B : X →L[ℝ] X} (hT : IsFredholm T)
    (h : JoinedIn {u : X →L[ℝ] X | IsUnit u} A B) :
    JoinedIn {u : X →L[ℝ] X | IsFredholm u} (T * A) (T * B) := by
  refine (h.map (continuous_const_mul T)).mono ?_
  rintro _ ⟨_, ⟨⟨A, A', h, h'⟩, rfl⟩, rfl⟩
  obtain ⟨v, hv⟩ := hT.exists_isQuasiInverse
  have e : A'.toLinearMap ∘ₗ A.toLinearMap = .id := congrArg ContinuousLinearMap.toLinearMap h'
  have e' : A.toLinearMap ∘ₗ A'.toLinearMap = .id := congrArg ContinuousLinearMap.toLinearMap h
  have hA : A'.toLinearMap.IsQuasiInverse A.toLinearMap :=
    ⟨(e ▸ Setoid.refl _ : A'.toLinearMap ∘ₗ A.toLinearMap ≈ .id),
      (e' ▸ Setoid.refl _ : A.toLinearMap ∘ₗ A'.toLinearMap ≈ .id)⟩
  exact .of_isQuasiInverse (v := A' ∘L v) (hA.comp hv)

/-- The index is constant on paths of Fredholm operators. -/
theorem index_eq_of_joinedIn {S T : X →L[ℝ] Y} (h : JoinedIn {u : X →L[ℝ] Y | IsFredholm u} S T) :
    S.toLinearMap.index = T.toLinearMap.index := by
  obtain ⟨γ, hγ⟩ := h
  simpa using (FloerAnalysis.isFredholm_index_eq_of_preconnected γ.continuous
    (fun t => ⟨(hγ t).finite_ker, (hγ t).isClosed_range⟩) (hγ 1) 0).2

omit [CompleteSpace Y] in
/-- The index of a quasi-inverse is the negative of the index. -/
theorem index_quasiInverse {S : X →L[ℝ] Y} {v : Y →L[ℝ] X} (hv : v.IsQuasiInverse S) :
    v.toLinearMap.index = -S.toLinearMap.index := by
  have hS : IsFredholm S := .of_isQuasiInverse hv
  have hv' : IsFredholm v := .of_isQuasiInverse hv.symm
  have := hS.finite_ker
  have := hv'.finite_ker
  have : FiniteDimensional ℝ (Y ⧸ S.range) := hS.finite_coker
  have : FiniteDimensional ℝ (X ⧸ v.range) := hv'.finite_coker
  have h : (v.toLinearMap ∘ₗ S.toLinearMap).index = 0 :=
    (index_eq_of_joinedIn (S := v ∘L S) (T := .id ℝ X)
      (joinedIn_isFredholm_of_equiv (FloerAnalysis.isFredholm_equiv (.refl ℝ X)) hv.1)).trans
        LinearMap.index_id
  rw [LinearMap.index_comp] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **Fredholm operators of an infinite-dimensional separable real Hilbert space are joined by a
path of Fredholm operators if and only if they have the same index.** -/
theorem joinedIn_isFredholm_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ρ : H →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2) (hH : ¬ FiniteDimensional ℝ H)
    {S T : H →L[ℝ] H} (hS : IsFredholm S) (hT : IsFredholm T) :
    JoinedIn {u : H →L[ℝ] H | IsFredholm u} S T ↔ S.toLinearMap.index = T.toLinearMap.index := by
  refine ⟨index_eq_of_joinedIn, fun h => ?_⟩
  -- for a quasi-inverse `v` of `S` the operator `v ∘ T` has index zero
  obtain ⟨v, hv⟩ := hS.exists_isQuasiInverse
  obtain ⟨w, hw⟩ := hT.exists_isQuasiInverse
  have hvF : IsFredholm v := .of_isQuasiInverse hv.symm
  have := hT.finite_ker
  have := hvF.finite_ker
  have : FiniteDimensional ℝ (H ⧸ T.range) := hT.finite_coker
  have : FiniteDimensional ℝ (H ⧸ v.range) := hvF.finite_coker
  obtain ⟨B, hB, hBv⟩ := exists_isUnit_equiv (T := v ∘L T)
    (.of_isQuasiInverse (v := w ∘L S) (hw.comp hv.symm))
    ((LinearMap.index_comp _).trans (by rw [index_quasiInverse hv, h, neg_add_cancel]))
  refine JoinedIn.trans (y := S * B) ?_ (joinedIn_isFredholm_of_equiv hT ?_)
  · simpa using joinedIn_isFredholm_mul hS (joinedIn_isUnit_one ρ hH hB).symm
  · calc
      S.toLinearMap ∘ₗ B.toLinearMap ≈ S.toLinearMap ∘ₗ (v.toLinearMap ∘ₗ T.toLinearMap) := by
        grw [hBv]; rfl
      _ = (S.toLinearMap ∘ₗ v.toLinearMap) ∘ₗ T.toLinearMap := rfl
      _ ≈ .id ∘ₗ T.toLinearMap := by grw [hv.2.equiv]
      _ = T.toLinearMap := T.toLinearMap.id_comp

end FurtherNotions
