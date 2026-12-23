/-
The field theory of the group with two elements.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.FieldTheoryLaws
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Theory
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.FamilyOfTrinion
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Basic
import Canon.Lemmas.Hamiltonian.FiniteTranslation

/-!
# The field theory of the group with two elements

The functions on the two elements, translated by every leg, are the value on a connected surface.
Joining two of them along a leg gives again such functions, and so they form a trinion; as the
group has no tangent vectors the moment ideals vanish and the theory composes through the
scheme-theoretic zero fibre as well as through its reduction.

## Main results

* `HamiltonianWitness.exists_fieldTheory_two`: the theory, with its value on the disc.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa
open CategoryTheory BordismB
open HamiltonianAlgebra (isomorphic_iff)
open scoped Manifold ContDiff

namespace HamiltonianWitness

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- The group with two elements, written multiplicatively. -/
abbrev TwoElements : Type := Multiplicative (ZMod 2)

/-- The group with two elements has no tangent vectors. -/
instance subsingleton_lieAlg_two : Subsingleton two.LieAlg :=
  ⟨fun ξ η ↦ Subtype.ext ((WithConv.linearEquiv ℂ _).injective (LinearMap.ext fun a ↦
    (toForm_two_eq_zero ξ a).trans (toForm_two_eq_zero η a).symm))⟩

/-- Every point of the group with two elements is an element. -/
theorem exists_constantPoint_two (g : two.Point) : ∃ c : TwoElements, g = constantPoint c := by
  let g' : (TwoElements → ℂ) →ₐ[ℂ] ℂ := g
  have hexp : ∀ f : TwoElements → ℂ, f = ∑ c, f c • (Pi.single c 1 : TwoElements → ℂ) :=
    pi_eq_sum_univ'
  have hne : ∃ c, g' (Pi.single c 1) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := map_one g'
    rw [hexp 1, map_sum] at h1
    simp [h] at h1
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, AlgHom.ext fun f ↦ ?_⟩
  let f' : TwoElements → ℂ := f
  change g' f' = f' c
  have hm : f' * (Pi.single c 1 : TwoElements → ℂ) = f' c • Pi.single c 1 := by
    funext x
    rcases eq_or_ne x c with rfl | hx
    · simp
    · simp [hx]
  have := congrArg g' hm
  rw [map_mul, map_smul, smul_eq_mul] at this
  exact mul_right_cancel₀ hc this

/-- The value of a pair of elements on the functions on pairs. -/
def pairEval (x z : TwoElements) : two.functions ⊗[ℂ] two.functions →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (constantPoint x) (constantPoint z) fun _ _ ↦ Commute.all _ _

/-- The value of a pair on an elementary tensor. -/
theorem pairEval_tmul (x z : TwoElements) (u v : two.functions) :
    pairEval x z (u ⊗ₜ v) = constantPoint x u * constantPoint z v :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- A pair evaluates the coproduct of a function at the product. -/
theorem pairEval_comul (x z : TwoElements) (f : two.functions) :
    pairEval x z (Coalgebra.comul f) = constantPoint (x * z) f :=
  Hadic.FunctionMonoid.lift_eval_comul f x z

/-- Functions on pairs are determined by their values. -/
theorem eq_of_pairEval {u v : two.functions ⊗[ℂ] two.functions}
    (h : ∀ x z, pairEval x z u = pairEval x z v) : u = v := by
  have : IsReduced two.functions := inferInstanceAs (IsReduced (TwoElements → ℂ))
  have : Algebra.FiniteType ℂ two.functions :=
    inferInstanceAs (Algebra.FiniteType ℂ (TwoElements → ℂ))
  refine sub_eq_zero.1 (tensor_eq_zero_of_forall_point fun χ ↦ ?_)
  obtain ⟨z, rfl⟩ := exists_constantPoint_two χ
  refine funext fun x : TwoElements ↦ ?_
  have key : ∀ w : two.functions ⊗[ℂ] two.functions,
      constantPoint x (TensorProduct.rid ℂ two.functions
        ((constantPoint z).toLinearMap.lTensor two.functions w)) = pairEval x z w := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [pairEval_tmul, mul_comm]
  exact (key _).trans (by rw [map_sub, h, sub_self]; rfl)

/-- An element translates the functions. -/
theorem translation_act (c y : TwoElements) (f : two.functions) :
    constantPoint y (translation.act (constantPoint c) f) = constantPoint (y * c) f := by
  rw [HamiltonianAction.act_apply, RightComodule.formAction_apply]
  have key : ∀ w : two.functions ⊗[ℂ] two.functions,
      constantPoint y (TensorProduct.rid ℂ two.functions
        ((constantPoint c).toLinearMap.lTensor two.functions w)) = pairEval y c w := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [pairEval_tmul, mul_comm]
  exact (key _).trans (pairEval_comul y c f)

/-- Functions are determined by their values. -/
theorem eq_of_constantPoint {f f' : two.functions}
    (h : ∀ x : TwoElements, constantPoint x f = constantPoint x f') : f = f' :=
  funext fun x : TwoElements ↦ h x

/-- The functions on the two elements, translated by every leg. -/
abbrev translations (α : Type) : HamiltonianAlgebra fun _ : α ↦ two where
  carrier := two.functions
  poisson := functionsBracket
  action _ := translation
  act_comm _ _ _ g h f := by
    obtain ⟨c, rfl⟩ := exists_constantPoint_two g
    obtain ⟨d, rfl⟩ := exists_constantPoint_two h
    refine eq_of_constantPoint fun y ↦ ?_
    simp only [translation_act]
    rw [mul_right_comm]
  act_comoment _ _ _ g ξ := map_zero _

variable {α β γ : Type}

/-- Relabelling the legs changes nothing. -/
theorem translations_reindex (σ : α ≃ β) :
    (translations α).Isomorphic ((translations β).reindex σ) :=
  isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A map of the first factor, evaluated at pairs. -/
theorem pairEval_map_left {c x z : TwoElements} (F : two.functions →ₐ[ℂ] two.functions)
    (hF : ∀ u, constantPoint x (F u) = constantPoint (x * c) u)
    (w : two.functions ⊗[ℂ] two.functions) :
    pairEval x z (Algebra.TensorProduct.map F (AlgHom.id ℂ two.functions) w) =
      pairEval (x * c) z w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [pairEval_tmul, hF]

/-- A map of the second factor, evaluated at pairs. -/
theorem pairEval_map_right {c x z : TwoElements} (F : two.functions →ₐ[ℂ] two.functions)
    (hF : ∀ v, constantPoint z (F v) = constantPoint (z * c) v)
    (w : two.functions ⊗[ℂ] two.functions) :
    pairEval x z (Algebra.TensorProduct.map (AlgHom.id ℂ two.functions) F w) =
      pairEval x (z * c) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [pairEval_tmul, hF]

/-- The translations of the two legs of a product, evaluated at pairs. -/
theorem pairEval_act (s : α ⊕ β) (c x z : TwoElements) (w : two.functions ⊗[ℂ] two.functions) :
    pairEval x z (((GarsideBaxter.MooreTachikawa.prod (translations α) (translations β)).action
      s).act (constantPoint c) w) =
      Sum.elim (fun _ ↦ pairEval (x * c) z w) (fun _ ↦ pairEval x (z * c) w) s := by
  rcases s with a | b
  · exact (congrArg (pairEval x z) (DFunLike.congr_fun
      (prod_act_inl (X := translations α) (Y := translations β) a (constantPoint c)) w)).trans
      (pairEval_map_left _ (translation_act c x) w)
  · exact (congrArg (pairEval x z) (DFunLike.congr_fun
      (prod_act_inr (X := translations α) (Y := translations β) b (constantPoint c)) w)).trans
      (pairEval_map_right _ (translation_act c z) w)

/-- The square of every element of the group with two elements is trivial. -/
theorem mul_self_two : ∀ c : TwoElements, c * c = 1 := by decide

/-- Inversion fixes every element of the group with two elements. -/
theorem inv_two : ∀ c : TwoElements, c⁻¹ = c := by decide

/-- A diagonal translation of two legs, evaluated at pairs. -/
theorem pairEval_pairAct (a : α) (b : β) (c x z : TwoElements)
    (w : two.functions ⊗[ℂ] two.functions) :
    pairEval x z (pairAct (GarsideBaxter.MooreTachikawa.prod (translations α) (translations β))
        (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) () (constantPoint c) w) =
      pairEval (x * c) (z * c) w :=
  (pairEval_act (.inl a) c x z _).trans (pairEval_act (.inr b) c (x * c) z w)

/-- Joining two translation algebras along any two legs gives a translation algebra. -/
theorem isJoin_translations (a : α) (b : β) (e : γ → α ⊕ β) :
    IsJoin (GroupInvolution.refl two) (translations α) (translations β) a b e
      (translations γ) := by
  refine IsContraction.of_isomorphic_source ?_ (twist_refl _ _)
  have : IsReduced two.functions := inferInstanceAs (IsReduced (TwoElements → ℂ))
  have : Algebra.FiniteType ℂ two.functions :=
    inferInstanceAs (Algebra.FiniteType ℂ (TwoElements → ℂ))
  have hred : IsReduced (two.functions ⊗[ℂ] two.functions) := isReduced_tensorProduct
  set P := GarsideBaxter.MooreTachikawa.prod (translations α) (translations β)
  set S := pairInvariants P (fun _ : Unit ↦ Sum.inl a) fun _ ↦ Sum.inr b
  have hinv : ∀ (w : two.functions ⊗[ℂ] two.functions), w ∈ S ↔
      ∀ c x z, pairEval (x * c) (z * c) w = pairEval x z w := by
    refine fun w ↦ mem_pairInvariants.trans ⟨fun h c x z ↦ ?_, fun h _ g ↦ ?_⟩
    · exact (pairEval_pairAct a b c x z w).symm.trans
        (congrArg (pairEval x z) (h () (constantPoint c)))
    · obtain ⟨c, rfl⟩ := exists_constantPoint_two g
      exact eq_of_pairEval fun x z ↦ (pairEval_pairAct a b c x z w).trans (h c x z)
  let π₀ : two.functions ⊗[ℂ] two.functions →ₐ[ℂ] two.functions :=
    (Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) (constantPoint (1 : TwoElements)))
  have hπ₀ : ∀ x w, constantPoint x (π₀ w) = pairEval x 1 w := fun x w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp [π₀, pairEval_tmul, mul_comm]
  have hzero : ∀ u v : two.functions ⊗[ℂ] two.functions,
      PoissonAlgebra.tensorProductBracket functionsBracket functionsBracket u v = 0 := fun u v ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | tmul p p' =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add q r hq hr => simp [map_add, hq, hr]
      | tmul q q' =>
        simp [PoissonAlgebra.tensorProductBracket_tmul, functionsBracket,
          PoissonPlane.zeroBracket_apply]
  have hI : (pairIdeal P (fun _ : Unit ↦ Sum.inl a) fun _ ↦ Sum.inr b).radical = ⊥ := by
    have h0 : pairIdeal P (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) = ⊥ := by
      refine Ideal.span_eq_bot.2 ?_
      rintro _ ⟨⟨k, ξ⟩, rfl⟩
      simp only [P, prod_comoment_inl, prod_comoment_inr]
      simp [translations, translation]
      exact add_zero _
    rw [h0]
    exact eq_bot_iff.2 fun x hx ↦ hx.elim fun n hn ↦ hred.eq_zero x ⟨n, hn⟩
  refine ⟨π₀.comp S.val, ⟨⟨fun f ↦ ?_, fun w ↦ ?_⟩, fun u v ↦ ?_, fun d g w ↦ ?_, fun d ξ ↦ ?_⟩⟩
  · have hm : Coalgebra.comul f ∈ S := (hinv _).2 fun c x z ↦ by
      rw [pairEval_comul, pairEval_comul, mul_mul_mul_comm, mul_self_two, mul_one]
    refine ⟨⟨_, hm⟩, eq_of_constantPoint fun x ↦ ?_⟩
    exact (hπ₀ x _).trans ((pairEval_comul x 1 f).trans (by rw [mul_one]))
  · rw [hI, Ideal.mem_bot]
    refine ⟨fun h ↦ eq_of_pairEval fun x z ↦ ?_, fun h ↦ ?_⟩
    · refine ((hinv _).1 w.2 z x z).symm.trans ?_
      rw [mul_self_two]
      exact (hπ₀ _ _).symm.trans
        ((congrArg (constantPoint (x * z)) h).trans ((map_zero _).trans (map_zero _).symm))
    · exact (congrArg π₀ h).trans (map_zero _)
  · refine ⟨0, (hzero _ _).symm, (map_zero _).trans ?_⟩
    exact (PoissonPlane.zeroBracket_apply ..).symm
  · obtain ⟨c, rfl⟩ := exists_constantPoint_two g
    refine ⟨⟨(P.action (e d)).act (constantPoint c) w.1, (hinv _).2 fun c' x z ↦ ?_⟩, rfl, ?_⟩
    · refine (pairEval_act (e d) c _ _ _).trans (Eq.trans ?_ (pairEval_act (e d) c x z _).symm)
      have hw := (hinv _).1 w.2 c'
      cases e d with
      | inl a' => exact (congrArg (pairEval · _ w.1) (mul_right_comm x c' c)).trans (hw _ _)
      | inr b' => exact (congrArg (pairEval _ · w.1) (mul_right_comm z c' c)).trans (hw _ _)
    · refine eq_of_constantPoint fun x ↦ ?_
      refine (hπ₀ x _).trans (((pairEval_act (e d) c x 1 _).trans ?_).trans
        ((hπ₀ (x * c) _).symm.trans (translation_act c x _).symm))
      cases e d with
      | inl a' => rfl
      | inr b' =>
        refine (congrArg (pairEval x · w.1) (one_mul c)).trans ?_
        exact ((hinv _).1 w.2 c x c).symm.trans
          (congrArg (pairEval (x * c) · w.1) (mul_self_two c))
  · refine ⟨0, ?_, map_zero _⟩
    cases e d with
    | inl a' =>
      rw [prod_comoment_inl]
      simp [translations, translation]
      rfl
    | inr b' =>
      rw [prod_comoment_inr]
      simp [translations, translation]
      rfl

/-- The functions with a translation on each side are the cotangent bundle. -/
theorem isCotangent_translations :
    (translations (Unit ⊕ Unit)).split.IsCotangent := by
  let φ : two.CotangentFunctions →ₐ[ℂ] two.functions :=
    (Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id ℂ _)
      (SymmetricAlgebra.lift (0 : two.LieAlg →ₗ[ℂ] ℂ)))
  have hφ : ∀ f, φ (baseFunction f) = f := fun f ↦ by simp [φ, baseFunction]
  have hf : ∀ η : two.LieAlg, fibreFunction η = 0 := fun η ↦ by
    rw [Subsingleton.elim η 0]
    simp [fibreFunction]
  let e : two.CotangentFunctions ≃ₐ[ℂ] two.functions :=
    AlgEquiv.ofAlgHom φ Algebra.TensorProduct.includeLeft (AlgHom.ext fun f ↦ hφ f)
      (Algebra.TensorProduct.ext (AlgHom.ext fun f ↦ congrArg baseFunction (hφ f))
        (SymmetricAlgebra.algHom_ext (LinearMap.ext fun η ↦ by
          rw [Subsingleton.elim η 0, map_zero, map_zero])))
  have heb : ∀ f, e (baseFunction f) = f := hφ
  have hef : ∀ η : two.LieAlg, e (fibreFunction η) = 0 := fun η ↦ by rw [hf, map_zero]
  refine isCotangent_iff.2 ⟨e, ⟨fun f f' ↦ ?_, fun η f ↦ ?_, fun η η' ↦ ?_, fun g f ↦ ?_,
    fun g η ↦ ?_, fun g f ↦ ?_, fun g η ↦ ?_, fun g ξ ↦ ?_, fun η ↦ ?_⟩⟩
  · exact PoissonPlane.zeroBracket_apply ..
  · refine (PoissonPlane.zeroBracket_apply ..).trans ?_
    rw [show PointDerivation.toForm ℂ two.functions η = 0 from
      LinearMap.ext (toForm_two_eq_zero η)]
    simp
    exact map_zero e
  · exact (PoissonPlane.zeroBracket_apply ..).trans
      ((congrArg Neg.neg (hef _)).trans neg_zero).symm
  · obtain ⟨c, rfl⟩ := exists_constantPoint_two g
    refine eq_of_constantPoint fun y ↦ ?_
    refine Eq.trans (congrArg (constantPoint y) (congrArg _ (heb f)))
      (Eq.trans ?_ (congrArg (constantPoint y) (heb _)).symm)
    refine (translation_act c y f).trans ?_
    rw [pointInv_constantPoint]
    change _ = constantPoint y (leftShift (constantPoint c⁻¹) f)
    have key : ∀ w : two.functions ⊗[ℂ] two.functions, constantPoint y
        (Algebra.TensorProduct.lid ℂ two.functions (Algebra.TensorProduct.map (constantPoint c⁻¹)
          (AlgHom.id ℂ two.functions) w)) = pairEval c⁻¹ y w := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [pairEval_tmul]
    refine Eq.trans ?_ ((key _).trans (pairEval_comul c⁻¹ y f)).symm
    rw [inv_two, mul_comm]
  · exact (congrArg _ (hef η)).trans ((map_zero _).trans (hef _).symm)
  · obtain ⟨c, rfl⟩ := exists_constantPoint_two g
    refine eq_of_constantPoint fun y ↦ ?_
    refine Eq.trans (congrArg (constantPoint y) (congrArg _ (heb f)))
      (Eq.trans ?_ (congrArg (constantPoint y) (heb _)).symm)
    refine (translation_act c y f).trans ?_
    have key : ∀ w : two.functions ⊗[ℂ] two.functions, constantPoint y
        (Algebra.TensorProduct.rid ℂ ℂ two.functions (Algebra.TensorProduct.map
          (AlgHom.id ℂ two.functions) (constantPoint c) w)) = pairEval y c w := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [pairEval_tmul, mul_comm]
    exact ((key _).trans (pairEval_comul y c f)).symm
  · exact (congrArg _ (hef η)).trans ((map_zero _).trans (hef _).symm)
  · rw [Subsingleton.elim ξ 0]
    simp
    exact (congrArg _ ((congrArg e.symm (LinearMap.map_zero _)).trans (map_zero e.symm))).trans
      (map_zero _)
  · exact Eq.trans rfl ((congrArg Neg.neg (hef η)).trans neg_zero).symm

/-- A translation algebra is tame and holonomic. -/
theorem hasTameCover_translations [Finite α] : HasTameCover (translations α) := by
  have : IsReduced (translations α).carrier := inferInstanceAs (IsReduced (TwoElements → ℂ))
  have : Algebra.FiniteType ℂ (translations α).carrier :=
    inferInstanceAs (Algebra.FiniteType ℂ (TwoElements → ℂ))
  refine IsTame.hasTameCover (fun χ v _ _ f hf ↦ ?_) fun K _ _ _ φ δ hδ _ ↦ ?_
  · have : f = 0 := eq_of_constantPoint fun x ↦
      (hf (constantPoint x) fun a ξ ↦ (map_zero _).trans (map_zero χ).symm).trans (map_zero _).symm
    rw [this, map_zero]
  · have hidem : ∀ p : two.functions, p * p = p → δ p = 0 := fun p hp ↦ by
      have h1 := hδ p p
      rw [hp] at h1
      rcases IsIdempotentElem.iff_eq_zero_or_one.1
        (show φ p * φ p = φ p by rw [← map_mul, hp]) with h | h <;> rw [h] at h1 <;>
        simpa using h1
    have : δ = 0 := by
      refine LinearMap.ext fun f : TwoElements → ℂ ↦ ?_
      rw [pi_eq_sum_univ' f]
      refine (map_sum δ _ _).trans (Finset.sum_eq_zero fun c _ ↦ (map_smul δ (f c) _).trans ?_)
      rw [hidem _ (funext fun x : TwoElements ↦ ?_), smul_zero]
      change (Pi.single c 1 : TwoElements → ℂ) x * (Pi.single c 1 : TwoElements → ℂ) x =
        (Pi.single c 1 : TwoElements → ℂ) x
      rcases eq_or_ne x c with rfl | hx
      · simp
      · simp [hx]
    rw [this]
    exact zero_mem _

/-- The trinion of the group with two elements. -/
def translationTrinion : Trinion two where
  involution := GroupInvolution.refl two
  pants := translations (Fin 3)
  cap := translations Unit
  finiteType_pants := inferInstanceAs (Algebra.FiniteType ℂ (TwoElements → ℂ))
  isReduced_pants := inferInstanceAs (IsReduced (TwoElements → ℂ))
  finiteType_cap := inferInstanceAs (Algebra.FiniteType ℂ (TwoElements → ℂ))
  isReduced_cap := inferInstanceAs (IsReduced (TwoElements → ℂ))
  tameCover_pants := hasTameCover_translations
  tameCover_cap := hasTameCover_translations
  pants_symm := translations_reindex
  pants_cap _ hT := isCotangent_split_of_isomorphic
    (isomorphic_trans ((isJoin_translations _ _ _).isomorphic hT)
      (isomorphic_symm (twist_refl _ _)))
    isCotangent_translations
  pants_swap _ hQ := isomorphic_trans ((hQ.isomorphic (isJoin_translations _ _ _)))
    (isomorphic_trans (translations_reindex (Equiv.swap 1 2))
      (isomorphic_reindex (isomorphic_symm (hQ.isomorphic (isJoin_translations _ _ _))) _))

/-- The functions on the two elements have a normalised integral. -/
theorem exists_integral_two :
    ∃ μ : two.functions →ₗ[ℂ] ℂ, RightComodule.IsNormalizedIntegral μ := by
  let μ : two.functions →ₗ[ℂ] ℂ :=
    (2⁻¹ : ℂ) • ((constantPoint (1 : TwoElements)).toLinearMap +
      (constantPoint (Multiplicative.ofAdd (1 : ZMod 2))).toLinearMap)
  have hμ : ∀ f, μ f = 2⁻¹ * (constantPoint (1 : TwoElements) f +
      constantPoint (Multiplicative.ofAdd (1 : ZMod 2)) f) := fun f ↦ rfl
  refine ⟨μ, ⟨by rw [hμ, map_one, map_one]; norm_num, fun f ↦ eq_of_constantPoint fun y ↦ ?_⟩⟩
  have key : ∀ w : two.functions ⊗[ℂ] two.functions, constantPoint y
      (TensorProduct.rid ℂ two.functions (μ.lTensor two.functions w)) =
      2⁻¹ * (pairEval y 1 w + pairEval y (Multiplicative.ofAdd (1 : ZMod 2)) w) := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; ring
    | tmul a b => simp [pairEval_tmul, hμ]; ring
  rw [key, pairEval_comul, pairEval_comul, mul_one]
  refine Eq.trans ?_ ((map_smul (constantPoint y) (μ f) _).trans
    ((congrArg (μ f • ·) (map_one (constantPoint y))).trans ((mul_one (μ f)).trans (hμ f)))).symm
  obtain rfl | rfl : y = 1 ∨ y = Multiplicative.ofAdd (1 : ZMod 2) :=
    (by decide : ∀ z : TwoElements, z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2)) y
  · rw [one_mul]
  · rw [show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 from by decide,
      add_comm]

/-- A field theory for the group with two elements: it composes through the scheme-theoretic and
through the reduced zero fibres, and both its discs are the two points with their translation. -/
theorem exists_fieldTheory_two :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          two,
      HamiltonianAlgebra.IsFieldTheory Z True ∧ HamiltonianAlgebra.IsReducedFieldTheory Z True ∧
        HamiltonianAlgebra.IsCapValue Z (translations Unit) ∧
        (translations Unit).IsIsomorphicAlong (Z (Hom.mk disc)) discBoundary := by
  have : Algebra.Smooth ℂ two.functions := smooth_constantGroup _
  obtain ⟨μ, hμ⟩ := exists_integral_two
  obtain ⟨Z, hZ, hfin, -, -, hcap, hdisc⟩ :=
    (translationTrinion.family hμ).exists_isReducedFieldTheory_values hμ
      (translationTrinion.family_value_cotangent hμ)
  have hc := translationTrinion.family_value_cap hμ
  replace hZ : HamiltonianAlgebra.IsReducedFieldTheory Z True := hZ.of_imp fun _ ↦ rfl
  refine ⟨Z, (HamiltonianAlgebra.isFieldTheory_iff_isReducedFieldTheory fun {M N P} f g ↦ ?_).2 hZ,
    hZ, isCapValue_iff.2 (isomorphic_trans (isomorphic_symm hc) (isCapValue_iff.1 hcap)),
    isomorphic_trans ?_ hdisc⟩
  · have := (hfin f).2
    have := (hfin g).2
    have := (hfin g).1
    have h0 : HamiltonianAlgebra.momentIdeal (Z f).split (Z g).split = ⊥ := by
      refine Ideal.span_eq_bot.2 ?_
      rintro _ ⟨⟨k, ξ⟩, rfl⟩
      rw [Subsingleton.elim ξ 0]
      simp
      exact (congrArg₂ (· + ·) ((congrArg (· ⊗ₜ[ℂ] _) (LinearMap.map_zero _)).trans (zero_tmul _ _))
        ((congrArg (_ ⊗ₜ[ℂ] ·) (LinearMap.map_zero _)).trans (tmul_zero _ _))).trans (add_zero _)
    rw [h0]
    have : IsReduced ((Z f).split.carrier ⊗[ℂ] (Z g).split.carrier) :=
      isReduced_tensorProduct (A := (Z f).carrier) (B := (Z g).carrier)
    exact fun x hx ↦ hx.elim fun n hn ↦ IsReduced.eq_zero x ⟨n, hn⟩
  · exact isomorphic_trans (isomorphic_symm hc) (isomorphic_symm (twist_refl _ _))

end HamiltonianWitness

end
