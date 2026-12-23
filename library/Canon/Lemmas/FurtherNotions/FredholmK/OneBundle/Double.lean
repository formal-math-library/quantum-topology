import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Complement
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Embed

/-!
# Infinitely many exchanges

The sum of a bundle and its opposite has the exchange of the summands as a family of involutions.  A
bundle on which a Fredholm family consists of involutions embeds in infinitely many copies of such a
sum, so that the family becomes the exchange.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.double`: the sum of the induced bundle and its opposite.
* `FurtherNotions.TwistedHilbertBundle.swap`: the exchange of the summands.
* `FurtherNotions.TwistedFredholm.involutions`: infinitely many exchanges.

## Main results

* `FurtherNotions.TwistedHilbertBundle.exists_complement`: the embedding, for the complement of a
  subbundle.
-/

noncomputable section

open KTheory TopologicalSpace
open scoped InnerProductSpace

namespace FurtherNotions

open HilbertSum

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist}

/-- The action before a family. -/
lemma OddFredholm.toFun_op {L : TwistedHilbertBundle τ} (G : L.OddFredholm)
    (e : τ.extension.carrier) (x : τ.space) (v : L.fiber) :
    G.toFun (τ.act (τ.extension.ext.rightHom e) x) (L.op e x v) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • L.op e x (G.toFun x v) := by
  rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with h | h <;>
  simp [G.op_toFun, h]

variable [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)]

variable (τ) in
/-- The induced bundle and its opposite. -/
abbrev double : TwistedHilbertBundle τ := (induced τ).prod (induced τ).opposite

variable (τ) in
/-- The exchange of the two summands. -/
def swap : (double τ).OddFredholm :=
  (0 : (induced τ).OddFredholm).cancel (c := 0) (s := 1) (by simp)

lemma fst_swap (x : τ.space) (v : (double τ).fiber) :
    WithLp.fst ((swap τ).toFun x v) = WithLp.snd v :=
  (fst_turn 0 1 _ v).trans (by simp)

lemma snd_swap (x : τ.space) (v : (double τ).fiber) :
    WithLp.snd ((swap τ).toFun x v) = WithLp.fst v :=
  (snd_turn 0 1 _ v).trans (by simp)

lemma swap_mul_self (x : τ.space) : (swap τ).toFun x * (swap τ).toFun x = 1 :=
  ContinuousLinearMap.ext fun v => sum_ext ((fst_swap x _).trans (snd_swap x v))
    ((snd_swap x _).trans (fst_swap x v))

instance : FiniteDimensional ℂ (double τ).fiber :=
  have : FiniteDimensional ℂ (induced τ).opposite.fiber :=
    inferInstanceAs (FiniteDimensional ℂ (induced τ).fiber)
  LinearEquiv.finiteDimensional
    (WithLp.linearEquiv 2 ℂ ((induced τ).fiber × (induced τ).opposite.fiber)).symm

instance : SeparableSpace (double τ).copies.fiber :=
  have := FiniteDimensional.proper ℂ (double τ).fiber
  inferInstance

variable (τ) in
/-- The exchange on infinitely many copies. -/
abbrev swaps : (double τ).copies.OddFredholm := (swap τ).copies swap_mul_self

section Pair

variable {L : TwistedHilbertBundle τ} (a : C(τ.space, L.fiber →L[ℂ] (induced τ).copies.fiber))
  (G : L.OddFredholm)

/-- A map to copies of the induced bundle and its composition with a family, as a map to copies of
the double. -/
def pair : C(τ.space, L.fiber →L[ℂ] (double τ).copies.fiber) where
  toFun x := (√2)⁻¹ • (Copies.mapC (inl (induced τ).fiber (induced τ).opposite.fiber) ∘L a x +
    Copies.mapC (inr (induced τ).fiber (induced τ).opposite.fiber) ∘L a x ∘L G.toFun x)
  continuous_toFun :=
    ((continuous_const.clm_comp a.continuous).add (continuous_const.clm_comp
      (a.continuous.clm_comp G.toFun.continuous))).const_smul (√2)⁻¹

lemma fst_pair (x : τ.space) (v : L.fiber) (n : ℕ) :
    WithLp.fst (Copies.eval (H := (double τ).fiber) n (pair a G x v)) =
      (√2)⁻¹ • Copies.eval (H := (induced τ).fiber) n (a x v) := by
  have e : WithLp.fst (Copies.eval (H := (double τ).fiber) n (pair a G x v)) =
      (√2)⁻¹ • (Copies.eval (H := (induced τ).fiber) n (a x v) + 0) := rfl
  rw [e, add_zero]

lemma snd_pair (x : τ.space) (v : L.fiber) (n : ℕ) :
    WithLp.snd (Copies.eval (H := (double τ).fiber) n (pair a G x v)) =
      (√2)⁻¹ • Copies.eval (H := (induced τ).fiber) n (a x (G.toFun x v)) := by
  have e : WithLp.snd (Copies.eval (H := (double τ).fiber) n (pair a G x v)) =
      (√2)⁻¹ • (0 + Copies.eval (H := (induced τ).fiber) n (a x (G.toFun x v))) := rfl
  rw [e, zero_add]

variable {a}

lemma isEven_pair (ha : L.IsEven (induced τ).copies a) :
    L.IsEven (double τ).copies (pair a G) where
  map_op e x v := Copies.ext fun n => sum_ext
    ((fst_pair a G _ _ n).trans (by
      rw [ha.map_op]
      refine (map_smul ((induced τ).op e x) (√2)⁻¹ _).symm.trans ?_
      exact ((fst_map _ _ _).trans (congrArg _ (fst_pair a G x v n))).symm))
    ((snd_pair a G _ _ n).trans (by
      rw [G.toFun_op, map_smul, ha.map_op]
      refine Eq.trans ?_ ((snd_map _ _ _).trans (congrArg _ (snd_pair a G x v n))).symm
      show (√2)⁻¹ • ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • (induced τ).op e x _ =
        ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℝ) • (induced τ).op e x ((√2)⁻¹ • _)
      rw [map_smul, smul_comm]
      rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with h | h <;>
      simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
      all_goals rfl))
  map_grading x v := Copies.ext fun n => sum_ext
    ((fst_pair a G _ _ n).trans (by
      rw [ha.map_grading]
      refine Eq.trans ?_ ((fst_mapC _ _ _).trans (congrArg _ (fst_pair a G x v n))).symm
      exact (((induced τ).grading x).map_smul_of_tower (√2)⁻¹ _).symm))
    ((snd_pair a G _ _ n).trans (by
      rw [G.odd, map_neg, ha.map_grading]
      refine Eq.trans ?_ ((snd_mapC _ _ _).trans (congrArg _ (snd_pair a G x v n))).symm
      show _ = -(induced τ).grading x ((√2)⁻¹ • _)
      rw [ContinuousLinearMap.map_smul_of_tower]
      exact smul_neg _ _))

lemma inner_pair (ha : ∀ x v, ‖a x v‖ = ‖v‖) (x : τ.space) (v w : L.fiber) :
    ⟪pair a G x v, pair a G x w⟫_ℂ =
      (1 / 2 : ℂ) * (⟪v, w⟫_ℂ + ⟪G.toFun x v, G.toFun x w⟫_ℂ) := by
  have h (v w : L.fiber) : HasSum (fun n => ⟪Copies.eval (H := (induced τ).fiber) n (a x v),
      Copies.eval (H := (induced τ).fiber) n (a x w)⟫_ℂ) ⟪v, w⟫_ℂ := by
    have e : ⟪a x v, a x w⟫_ℂ = ⟪v, w⟫_ℂ :=
      (LinearMap.norm_map_iff_inner_map_map (a x)).1 (ha x) v w
    rw [← e]
    exact Copies.hasSum_inner (H := (induced τ).fiber) (a x v) (a x w)
  have hs (v w : (induced τ).fiber) : ⟪(√2)⁻¹ • v, (√2)⁻¹ • w⟫_ℂ = 1 / 2 * ⟪v, w⟫_ℂ := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine (Copies.hasSum_inner (H := (double τ).fiber) (pair a G x v) (pair a G x w)).unique
    ((((h v w).add (h (G.toFun x v) (G.toFun x w))).mul_left (1 / 2)).congr_fun fun n => ?_)
  have h₁ (v : L.fiber) := fst_pair a G x v n
  have h₂ (v : L.fiber) := snd_pair a G x v n
  refine (WithLp.prod_inner_apply _ _).trans ((congrArg₂ (· + ·)
    ((congrArg₂ (inner ℂ) (h₁ v) (h₁ w)).trans (hs _ _))
    ((congrArg₂ (inner ℂ) (h₂ v) (h₂ w)).trans (hs _ _))).trans (mul_add _ _ _).symm)

variable (a) in
/-- The family becomes the exchange where it is an involution. -/
lemma pair_toFun {x : τ.space} {v : L.fiber} (hv : G.toFun x (G.toFun x v) = v) :
    pair a G x (G.toFun x v) = (swaps τ).toFun x (pair a G x v) :=
  Copies.ext fun n => sum_ext
    ((fst_pair a G x _ n).trans ((fst_swap x _).trans (snd_pair a G x v n)).symm)
    ((snd_pair a G x _ n).trans (Eq.trans (by rw [hv])
      ((snd_swap x _).trans (fst_pair a G x v n)).symm))

end Pair

variable {L B : TwistedHilbertBundle τ} {G : L.OddFredholm} {F : B.OddFredholm}
  {η : C(τ.space, B.fiber →L[ℂ] L.fiber)}

/-- **The complement of a subbundle on which a family consists of involutions embeds in infinitely
many copies of the double**, so that the family becomes the exchange. -/
theorem exists_complement [SeparableSpace L.fiber] (hη : B.IsEven L η)
    (hη₁ : ∀ x v, ‖η x v‖ = ‖v‖) (hF : ∀ x v, G.toFun x (η x v) = η x (F.toFun x v))
    (hG : ∀ x v, (∀ w, ⟪η x w, v⟫_ℂ = 0) → G.toFun x (G.toFun x v) = v) :
    ∃ κ : C(τ.space, L.fiber →L[ℂ] (double τ).copies.fiber), Complement η κ ∧
      ∀ x v, (swaps τ).toFun x (κ x v) = κ x (G.toFun x v) := by
  obtain ⟨f, hf⟩ := exists_hasSum_norm_inner_sq L.fiber
  have ha := L.isEven_embed hf
  have hn := L.norm_embed hf
  generalize L.embed hf = a at ha hn
  have h₀ (x v) : adj η x (η x v) = v :=
    DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (hη₁ x)) v
  let P : C(τ.space, L.fiber →L[ℂ] L.fiber) := 1 - ⟨fun x => η x ∘L adj η x,
    η.continuous.clm_comp (adj η).continuous⟩
  have hP (x v) : P x v = v - η x (adj η x v) := rfl
  have hP₁ (x v w) : ⟪η x w, P x v⟫_ℂ = 0 := by
    rw [hP, ← adj_inner_right, map_sub, h₀, sub_self, inner_zero_right]
  have hP₂ (x v) : G.toFun x (G.toFun x (P x v)) = P x v := hG x _ (hP₁ x v)
  have hP₃ (x v) : P x (G.toFun x v) = G.toFun x (P x v) := by
    rw [hP, hP, map_sub, hF, OddFredholm.adj_toFun hF]
  refine ⟨⟨fun x => pair a G x ∘L P x, (pair a G).continuous.clm_comp P.continuous⟩,
    ⟨hη, ⟨fun e x v => ?_, fun x v => ?_⟩, h₀, fun x v => ?_, fun x v => ?_⟩, fun x v => ?_⟩
  · have h : P (τ.act (τ.extension.ext.rightHom e) x) (L.op e x v) = L.op e x (P x v) := by
      rw [hP, hP, hη.adj.map_op, hη.map_op, map_sub]
    exact (congrArg _ h).trans ((isEven_pair G ha).map_op e x _)
  · have h : P x (L.grading x v) = L.grading x (P x v) := by
      rw [hP, hP, hη.adj.map_grading, hη.map_grading, map_sub]
    exact (congrArg _ h).trans ((isEven_pair G ha).map_grading x _)
  · show pair a G x (P x (η x v)) = 0
    rw [hP, h₀, sub_self, map_zero]
  · refine ext_inner_right ℂ fun w => ?_
    rw [inner_add_left, adj_inner_left]
    show _ + ⟪pair a G x (P x v), pair a G x (P x w)⟫_ℂ = _
    rw [inner_pair G hn, G.inner_left, hP₂]
    have h : ⟪P x v, P x w⟫_ℂ = ⟪P x v, w⟫_ℂ := by
      conv_lhs => rw [hP x w]
      rw [inner_sub_right, ← inner_conj_symm _ (η x _), hP₁, map_zero, sub_zero]
    rw [h, hP, inner_sub_left]
    ring
  · exact ((congrArg (pair a G x) (hP₃ x v)).trans (pair_toFun a G (hP₂ x v))).symm

end TwistedHilbertBundle

namespace TwistedFredholm

variable {τ : EquivariantTwist} [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)]

variable (τ) in
/-- Infinitely many exchanges, as a family with its bundle. -/
abbrev involutions : TwistedFredholm τ :=
  ⟨(TwistedHilbertBundle.double τ).copies, TwistedHilbertBundle.swaps τ⟩

end TwistedFredholm

end FurtherNotions
