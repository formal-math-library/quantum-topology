/-
Complex linear operators with pairs of further unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Pairs of unknowns and equations

A Fredholm operator becomes invertible with finitely many further unknowns and equations. If it is
complex linear, these may be chosen in pairs that the complex structures exchange. The unknowns may
belong to a given dense set, and the equations to a given set that separates the points.

## Main result

* `FurtherProofs.InstantonKnot.exists_isInvertible_borderedBy_pairs`: the unknowns and equations.
-/

open Module

namespace FurtherProofs.InstantonKnot

/-- A space with a complex structure has a basis of pairs of vectors of a given set. -/
private theorem exists_basis_pairs {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {J : V →ₗ[ℝ] V} (hJ : ∀ x, J (J x) = -x) {S : Set V}
    (hS : Submodule.span ℝ S = ⊤) : ∃ (m : ℕ) (u : Fin m → V) (b : Basis (Fin (m * 2)) ℝ V),
      (∀ i, u i ∈ S) ∧ ∀ i, b i = if i.modNat = 0 then u i.divNat else J (u i.divNat) := by
  let φ : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.lift ⟨J, LinearMap.ext hJ⟩
  let : Module ℂ V := Module.compHom V φ.toRingHom
  have hφ (c : ℂ) (x : V) : c • x = c.re • x + c.im • J x := by
    change φ c x = _
    simp [φ, Complex.liftAux_apply]
  have : IsScalarTower ℝ ℂ V := ⟨fun a c x => by simp [hφ, mul_smul]⟩
  have : Module.Finite ℂ V := .of_restrictScalars_finite ℝ ℂ V
  obtain ⟨B, hB, hBS, hBi⟩ := exists_linearIndependent ℂ S
  have h1 : Submodule.span ℂ S = ⊤ := by
    rw [eq_top_iff, ← Submodule.restrictScalars_le (S := ℝ), Submodule.restrictScalars_top, ← hS]
    exact Submodule.span_le_restrictScalars ℝ ℂ S
  let b₀ : Basis B ℂ V := .mk hBi (by simpa [hBS] using h1.ge)
  have : Fintype B := FiniteDimensional.fintypeBasisIndex b₀
  let b₁ := b₀.reindex (Fintype.equivFin B)
  let b := (Complex.basisOneI.smulTower b₁).reindex ((Equiv.prodComm _ _).trans finProdFinEquiv)
  refine ⟨_, fun i => (Fintype.equivFin B).symm i, b, fun i => hB (Subtype.coe_prop _), fun i => ?_⟩
  have h2 : b i = Complex.basisOneI i.modNat • b₀ ((Fintype.equivFin B).symm i.divNat) := by
    simp [b, b₁, Basis.smulTower_apply]
  rw [h2, hφ]
  rcases Fin.exists_fin_two.1 ⟨i.modNat, rfl⟩ with h | h <;> simp [h, b₀]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Unknowns that form a basis of the cokernel and equations that form a basis of the linear forms
on the kernel. -/
private theorem bijective_borderedBy {T : E →L[ℝ] F} [FiniteDimensional ℝ T.ker] {p q : ℕ}
    {ψ : Fin p → F} {w : Fin q → E →L[ℝ] ℝ} (b : Basis (Fin p) ℝ (F ⧸ T.range))
    (hb : ∀ i, b i = T.range.mkQ (ψ i)) (c : Basis (Fin q) ℝ (Dual ℝ T.ker))
    (hc : ∀ i x, c i x = w i x) : Function.Bijective (borderedBy T ψ w 0) := by
  have h0 (x : E × (Fin p → ℝ)) :
      borderedBy T ψ w 0 x = (T x.1 + ∑ i, x.2 i • ψ i, fun j => w j x.1) := by
    simp [borderedBy_apply]
  have h1 (u : Fin p → ℝ) : T.range.mkQ (∑ i, u i • ψ i) = ∑ i, u i • b i := by
    simp [hb]
  let L : T.ker →ₗ[ℝ] Fin q → ℝ := LinearMap.pi fun i => c i
  have h2 : Function.Injective L := (injective_iff_map_eq_zero _).2 fun x hx => by
    refine (Module.forall_dual_apply_eq_zero_iff ℝ x).1 fun φ => ?_
    rw [← c.sum_repr φ, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [LinearMap.smul_apply, show c i x = 0 from congrFun hx i, smul_zero]
  have h3 : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [← Subspace.dual_finrank_eq, finrank_eq_card_basis c, finrank_fintype_fun_eq_card])).1 h2
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [h0, Prod.mk_eq_zero] at hx
    have h4 : x.2 = 0 := by
      have h4 := congrArg T.range.mkQ hx.1
      have h5 : T.range.mkQ (T x.1) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨x.1, rfl⟩
      rw [map_add, h1, map_zero, h5, zero_add] at h4
      exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent _ h4)
    have h5 : T x.1 = 0 := by simpa [h4] using hx.1
    have h6 : (⟨x.1, h5⟩ : T.ker) = 0 := (injective_iff_map_eq_zero L).1 h2 _
      (funext fun i => (hc i _).trans (congrFun hx.2 i))
    exact Prod.ext (congrArg Subtype.val h6) h4
  · intro y
    obtain ⟨x, hx⟩ : ∃ x, T x = y.1 - ∑ i, b.repr (T.range.mkQ y.1) i • ψ i := by
      have h4 : T.range.mkQ (y.1 - ∑ i, b.repr (T.range.mkQ y.1) i • ψ i) = 0 := by
        rw [map_sub, h1, b.sum_repr, sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).1 h4
    obtain ⟨k, hk⟩ := h3 fun i => y.2 i - w i x
    refine ⟨(x + k, b.repr (T.range.mkQ y.1)), (h0 _).trans (Prod.ext ?_ (funext fun i => ?_))⟩
    · have h4 : T k = 0 := k.2
      simp [hx, h4]
    · have h4 := (hc i k).symm.trans (congrFun hk i)
      simp [h4]

/-- **Complex unknowns and equations.** A complex linear Fredholm operator becomes invertible with
finitely many pairs of further unknowns and equations of given kinds. -/
theorem exists_isInvertible_borderedBy_pairs [CompleteSpace E] [CompleteSpace F] {T : E →L[ℝ] F}
    (hT : T.IsFredholm) {J : E →L[ℝ] E} {J' : F →L[ℝ] F} (hJ : ∀ x, J (J x) = -x)
    (hJ' : ∀ y, J' (J' y) = -y) (hTJ : ∀ x, T (J x) = J' (T x)) {U : Set F} (hU : Dense U)
    {W : Set (E →L[ℝ] ℝ)} (hW : ∀ x, (∀ w ∈ W, w x = 0) → x = 0) :
    ∃ (m n : ℕ) (u : Fin m → F) (w : Fin n → E →L[ℝ] ℝ), (∀ i, u i ∈ U) ∧ (∀ i, w i ∈ W) ∧
      (borderedBy T (fun i : Fin (m * 2) => if i.modNat = 0 then u i.divNat else J' (u i.divNat))
        (fun i : Fin (n * 2) => if i.modNat = 0 then w i.divNat else -(w i.divNat).comp J)
          0).IsInvertible := by
  have := hT.finite_ker
  have := hT.finite_coker
  have := hT.isClosed_range
  -- the unknowns
  have h1 : T.range ≤ T.range.comap J'.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨J x, hTJ x⟩
  have h2 : Submodule.span ℝ (T.range.mkQ '' U) = ⊤ := by
    have h2 : Dense (T.range.mkQ '' U) := T.range.mkQ_surjective.denseRange.dense_image
      T.range.mkQL.continuous hU
    have h3 := h2.mono (Submodule.subset_span (R := ℝ))
    rwa [Submodule.dense_iff_topologicalClosure_eq_top,
      (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq] at h3
  obtain ⟨m, u', b, hu, hb⟩ := exists_basis_pairs (J := T.range.mapQ T.range J'.toLinearMap h1)
    (fun x => by
      obtain ⟨x, rfl⟩ := T.range.mkQ_surjective x
      simp [hJ']) h2
  choose u hu hu' using hu
  -- the equations
  have h3 (x : T.ker) : J x ∈ T.ker := by
    rw [LinearMap.mem_ker]
    exact (hTJ x).trans (by rw [show T x = 0 from x.2, map_zero])
  have h4 : Submodule.span ℝ ((fun w : E →L[ℝ] ℝ => w.toLinearMap.domRestrict T.ker) '' W) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ _),
      ← Submodule.dualAnnihilator_bot]
    refine congrArg _ ((Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext (hW x fun w hw => ?_))
    exact (Submodule.mem_dualCoannihilator _).1 hx _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  let K : T.ker →ₗ[ℝ] T.ker := J.toLinearMap.restrict fun x hx => h3 ⟨x, hx⟩
  obtain ⟨n, w', c, hw, hc⟩ := exists_basis_pairs (J := -Dual.transpose (R := ℝ) K) (fun φ => by
    have h5 (x) : K (K x) = -x := Subtype.ext (hJ x)
    ext x
    simp [Dual.transpose_apply, h5]) h4
  choose w hw hw' using hw
  refine ⟨m, n, u, w, hu, hw, ?_⟩
  have h5 := bijective_borderedBy (T := T) (ψ := fun i : Fin (m * 2) => if i.modNat = 0 then
    u i.divNat else J' (u i.divNat)) (w := fun i : Fin (n * 2) => if i.modNat = 0 then w i.divNat
      else -(w i.divNat).comp J) b (fun i => ?_) c fun i x => ?_
  · exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h5.1) (LinearMap.range_eq_top.2 h5.2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · rw [hb, ← hu']
    split_ifs
    · rfl
    · rfl
  · rw [hc, ← hw']
    split_ifs
    · rfl
    · rfl

end FurtherProofs.InstantonKnot
