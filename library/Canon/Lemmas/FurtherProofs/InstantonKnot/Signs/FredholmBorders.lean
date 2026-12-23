/-
Fredholm operators become invertible with further unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Unknowns and equations for Fredholm operators

A Fredholm operator becomes invertible with finitely many further unknowns and equations. The
unknowns may be taken from a dense space of vectors, and the equations from a space of forms that
separates the points. In infinite dimension there may be an even number of unknowns.

## Main results

* `FurtherProofs.InstantonKnot.isInvertible_borderedBy`: coordinates of kernel and cokernel.
* `FurtherProofs.InstantonKnot.exists_isInvertible_borderedBy`
* `FurtherProofs.InstantonKnot.exists_even_isInvertible_borderedBy`
-/

open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F 𝒱 𝒲 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [AddCommGroup 𝒱] [Module ℝ 𝒱] [AddCommGroup 𝒲] [Module ℝ 𝒲]

/-- A dense space of vectors spans the cokernel of a Fredholm operator. -/
theorem surjective_mkQ_comp {D : E →L[ℝ] F} (hD : IsFredholm D) {f : 𝒱 →ₗ[ℝ] F}
    (hf : DenseRange f) : Function.Surjective (D.range.mkQ ∘ₗ f) := by
  have : FiniteDimensional ℝ (F ⧸ D.range) := hD.finite_coker
  have : IsClosed (D.range : Set F) := hD.isClosed_range
  have h1 : IsClosed (LinearMap.range (D.range.mkQ ∘ₗ f) : Set (F ⧸ D.range)) :=
    Submodule.closed_of_finiteDimensional _
  have h2 : DenseRange (D.range.mkQ ∘ f) :=
    (Submodule.Quotient.mk_surjective D.range).denseRange.comp hf continuous_quot_mk
  exact Set.range_eq_univ.1 (h1.closure_eq.symm.trans h2.closure_eq)

/-- Forms that separate points contain coordinates of a subspace of finite dimension. -/
private theorem exists_forms (K : Submodule ℝ E) [FiniteDimensional ℝ K] {g : 𝒲 →ₗ[ℝ] E →L[ℝ] ℝ}
    (hg : ∀ x, (∀ w, g w x = 0) → x = 0) :
    ∃ (n : ℕ) (w : Fin n → 𝒲), Function.Bijective fun (x : K) b => g (w b) x := by
  let R : 𝒲 →ₗ[ℝ] Module.Dual ℝ K :=
    (LinearMap.lcomp ℝ ℝ K.subtype) ∘ₗ ContinuousLinearMap.coeLM ℝ ∘ₗ g
  have h1 : LinearMap.range R = ⊤ := by
    have h2 : (LinearMap.range R).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext (hg x fun w => ?_)
      exact (Submodule.mem_dualCoannihilator x).1 hx _ ⟨w, rfl⟩
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range R), h2,
      Submodule.dualAnnihilator_bot]
  let b := Module.finBasis ℝ K
  have h2 (j) : ∃ w, R w = b.coord j := LinearMap.range_eq_top.1 h1 _
  choose w hw using h2
  refine ⟨_, w, ?_⟩
  have h3 : (fun (x : K) j => g (w j) x) = b.equivFun :=
    funext fun x => funext fun j => DFunLike.congr_fun (hw j) x
  rw [h3]
  exact b.equivFun.bijective

/-- **Coordinates** of the cokernel and of the kernel make an operator invertible. -/
theorem isInvertible_borderedBy [CompleteSpace E] [CompleteSpace F] {D : E →L[ℝ] F} {m n : ℕ}
    {ψ : Fin m → F} {w : Fin n → E →L[ℝ] ℝ}
    (hψ : Function.Bijective fun p : Fin m → ℝ => ∑ j, p j • D.range.mkQ (ψ j))
    (hw : Function.Bijective fun (x : D.ker) i => w i x) : (borderedBy D ψ w 0).IsInvertible := by
  have h1 (x : E × (Fin m → ℝ)) :
      borderedBy D ψ w 0 x = (D x.1 + ∑ j, x.2 j • ψ j, fun i => w i x.1) := by
    rw [borderedBy_apply, Matrix.zero_mulVec, add_zero]
  have h2 (x : E) : D.range.mkQ (D x) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  refine ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero
    (borderedBy D ψ w 0)).2 fun x hx => ?_)) (LinearMap.range_eq_top.2 fun y => ?_),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · rw [h1, Prod.mk_eq_zero] at hx
    have h3 := congrArg D.range.mkQ hx.1
    rw [map_add, h2, zero_add, map_sum, map_zero] at h3
    have h4 : x.2 = 0 := hψ.1 (by simpa using h3)
    have h5 : D x.1 = 0 := by simpa [h4] using hx.1
    exact Prod.ext (congrArg Subtype.val (hw.1 (a₁ := ⟨x.1, h5⟩) (a₂ := 0)
      (hx.2.trans (funext fun i => (map_zero (w i)).symm)))) h4
  · obtain ⟨p, hp⟩ := hψ.2 (D.range.mkQ y.1)
    obtain ⟨x, hx⟩ : y.1 - ∑ j, p j • ψ j ∈ D.range :=
      (Submodule.Quotient.mk_eq_zero _).1 <| show D.range.mkQ _ = 0 by
        simp only [map_sub, map_sum, map_smul, ← hp, sub_self]
    obtain ⟨k, hk⟩ := hw.2 (y.2 - fun i => w i x)
    have h3 : D k = 0 := k.2
    refine ⟨(x + k, p), (h1 _).trans (Prod.ext ?_ (funext fun i => ?_))⟩
    · change D (x + k) + _ = _
      rw [map_add, h3, add_zero]
      exact eq_sub_iff_add_eq.1 hx
    · have h4 : w i k = y.2 i - w i x := congrFun hk i
      change w i (x + k) = _
      rw [map_add, h4, add_sub_cancel]

/-- **Fredholm operators** become invertible with further unknowns in a dense space and equations
for forms that separate points. -/
theorem exists_isInvertible_borderedBy [CompleteSpace E] [CompleteSpace F] {D : E →L[ℝ] F}
    (hD : IsFredholm D) {f : 𝒱 →ₗ[ℝ] F} (hf : DenseRange f) {g : 𝒲 →ₗ[ℝ] E →L[ℝ] ℝ}
    (hg : ∀ x, (∀ w, g w x = 0) → x = 0) : ∃ (m n : ℕ) (ψ : Fin m → 𝒱) (w : Fin n → 𝒲),
      (borderedBy D (fun a => f (ψ a)) (fun b => g (w b)) 0).IsInvertible := by
  have := hD.finite_ker
  have : FiniteDimensional ℝ (F ⧸ D.range) := hD.finite_coker
  obtain ⟨n, w, hw⟩ := exists_forms D.ker hg
  let b := Module.finBasis ℝ (F ⧸ D.range)
  choose ψ hψ using fun j => surjective_mkQ_comp hD hf (b j)
  refine ⟨_, n, ψ, w, isInvertible_borderedBy ?_ hw⟩
  convert b.equivFun.symm.bijective using 1
  exact funext fun p => (Finset.sum_congr rfl fun j _ => congrArg (p j • ·) (hψ j)).trans
    (b.equivFun_symm_apply p).symm

/-- One more unknown and one more equation. -/
private theorem exists_snoc [CompleteSpace E] [CompleteSpace F] {D : E →L[ℝ] F}
    (hF : ¬FiniteDimensional ℝ F) {f : 𝒱 →ₗ[ℝ] F} (hf : DenseRange f) {g : 𝒲 →ₗ[ℝ] E →L[ℝ] ℝ}
    (hg : ∀ x, (∀ w, g w x = 0) → x = 0) {m n : ℕ} {ψ : Fin m → 𝒱} {w : Fin n → 𝒲}
    (h : (borderedBy D (fun a => f (ψ a)) (fun b => g (w b)) 0).IsInvertible) :
    ∃ (ψ' : Fin (m + 1) → 𝒱) (w' : Fin (n + 1) → 𝒲),
      (borderedBy D (fun a => f (ψ' a)) (fun b => g (w' b)) 0).IsInvertible := by
  obtain ⟨S, hS⟩ := h
  have h1 (x : E × (Fin m → ℝ)) :
      S x = (D x.1 + ∑ j, x.2 j • f (ψ j), fun b => g (w b) x.1) := by
    rw [← ContinuousLinearEquiv.coe_coe, hS, borderedBy_apply, Matrix.zero_mulVec, add_zero]
  obtain ⟨v, hv⟩ : ∃ v, (S.symm (f v, 0)).1 ≠ 0 := by
    by_contra! h2
    have h3 (y : F) : (S.symm (y, 0)).1 = 0 :=
      hf.induction_on y (isClosed_eq (by fun_prop) continuous_const) h2
    let L : F →ₗ[ℝ] Fin m → ℝ := .snd ℝ E _ ∘ₗ S.symm.toLinearMap ∘ₗ .inl ℝ F _
    have h4 : Function.Injective L := (injective_iff_map_eq_zero L).2 fun y hy => by
      have h5 : S.symm (y, 0) = 0 := Prod.ext (h3 y) hy
      simpa using congrArg S h5
    exact hF (Module.Finite.of_injective L h4)
  obtain ⟨u, hu⟩ : ∃ u, g u (S.symm (f v, 0)).1 ≠ 0 := by
    by_contra! h2
    exact hv (hg _ h2)
  refine ⟨Fin.snoc ψ v, Fin.snoc w u, ?_⟩
  set T := borderedBy D (fun a => f (Fin.snoc (α := fun _ => 𝒱) ψ v a))
    (fun b => g (Fin.snoc (α := fun _ => 𝒲) w u b)) 0
  set z := S.symm (f v, 0)
  have hz : S z = (f v, 0) := S.apply_symm_apply _
  rw [h1, Prod.mk.injEq] at hz
  -- the new operator by the old one
  have h2 (x : E × (Fin (m + 1) → ℝ)) : T x =
      ((S (x.1 + x.2 (.last m) • z.1, Fin.init x.2 + x.2 (.last m) • z.2)).1,
        Fin.snoc (S (x.1 + x.2 (.last m) • z.1, Fin.init x.2 + x.2 (.last m) • z.2)).2
          (g u x.1)) := by
    rw [h1]
    refine Prod.ext ?_ (funext fun b => Fin.lastCases ?_ (fun b => ?_) b)
    · simp [T, borderedBy_apply, Fin.sum_univ_castSucc, ← hz.1, Fin.init, add_smul, smul_add,
        Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      abel
    · simp [T, borderedBy_apply]
    · have h3 := congrFun hz.2 b
      simp [T, borderedBy_apply, h3]
  refine ⟨.ofBijective T (LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero T).2 fun x hx => ?_))
    (LinearMap.range_eq_top.2 fun y => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · rw [h2] at hx
    obtain ⟨hx1, hx2⟩ := Prod.mk_eq_zero.1 hx
    have h3 : x.1 + x.2 (.last m) • z.1 = 0 ∧ Fin.init x.2 + x.2 (.last m) • z.2 = 0 :=
      Prod.mk_eq_zero.1 ((map_eq_zero_iff S S.injective).1 (Prod.ext hx1 (funext fun b => by
        simpa using congrFun hx2 b.castSucc)))
    have h4 : g u x.1 = 0 := by simpa using congrFun hx2 (.last n)
    have h5 : x.2 (.last m) = 0 := by
      have h6 := congrArg (g u) h3.1
      rw [map_add, h4, zero_add, map_smul, map_zero] at h6
      exact (smul_eq_zero.1 h6).resolve_right hu
    rw [h5, zero_smul, zero_smul, add_zero, add_zero] at h3
    refine Prod.ext h3.1 (funext fun a => Fin.lastCases h5 (fun a => congrFun h3.2 a) a)
  · set q := S.symm (y.1, Fin.init y.2)
    set r := (g u q.1 - y.2 (.last n)) / g u z.1
    refine ⟨(q.1 - r • z.1, Fin.snoc (q.2 - r • z.2) r), ?_⟩
    have h3 := h2 (q.1 - r • z.1, Fin.snoc (q.2 - r • z.2) r)
    simp only [Fin.snoc_last, Fin.init_snoc, sub_add_cancel] at h3
    have h4 : g u (q.1 - r • z.1) = y.2 (.last n) := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu, sub_sub_cancel]
    have h5 : S (q.1, q.2) = (y.1, Fin.init y.2) := S.apply_symm_apply _
    rw [h4, h5] at h3
    exact h3.trans (Prod.ext rfl (Fin.snoc_init_self _))

/-- **An even number of unknowns** suffices in infinite dimension. -/
theorem exists_even_isInvertible_borderedBy [CompleteSpace E] [CompleteSpace F] {D : E →L[ℝ] F}
    (hD : IsFredholm D) (hF : ¬FiniteDimensional ℝ F) {f : 𝒱 →ₗ[ℝ] F} (hf : DenseRange f)
    {g : 𝒲 →ₗ[ℝ] E →L[ℝ] ℝ} (hg : ∀ x, (∀ w, g w x = 0) → x = 0) :
    ∃ (m n : ℕ) (ψ : Fin m → 𝒱) (w : Fin n → 𝒲), Even m ∧
      (borderedBy D (fun a => f (ψ a)) (fun b => g (w b)) 0).IsInvertible := by
  obtain ⟨m, n, ψ, w, h⟩ := exists_isInvertible_borderedBy hD hf hg
  rcases Nat.even_or_odd m with hm | hm
  · exact ⟨m, n, ψ, w, hm, h⟩
  · obtain ⟨ψ', w', h'⟩ := exists_snoc hF hf hg h
    exact ⟨m + 1, n + 1, ψ', w', hm.add_one, h'⟩

end FurtherProofs.InstantonKnot
