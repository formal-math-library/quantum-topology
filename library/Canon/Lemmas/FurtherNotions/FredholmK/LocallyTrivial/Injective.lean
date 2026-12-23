import Canon.Lemmas.FurtherNotions.FredholmK.DirectSum
import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Charts
import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Product
import Canon.Lemmas.FurtherNotions.FredholmK.Push
import Canon.Lemmas.FurtherNotions.FredholmK.ToKaroubi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Classes of families on subbundles of product bundles

A Fredholm family on a locally trivial bundle that is embedded in a product bundle gives a second
gradation of the product bundle.  Its class does not depend on the embedding.

## Main definitions

* `FurtherNotions.LocalHilbertBundle.Embedding.cls`: the class of a family on an embedded bundle.

## Main results

* `FurtherNotions.FredholmK.injective_toLocal`: the map from families on product bundles to families on
  locally trivial ones is injective.
-/

noncomputable section

open KTheory Topology
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

open HilbertSum TwistedHilbertBundle

variable {τ : EquivariantTwist}

/-- Maps that carry the gradation and a family along carry the difference of the gradations. -/
lemma TwistedHilbertBundle.OddFredholm.map_diff_second {H H' : TwistedHilbertBundle τ}
    (F : H.OddFredholm) {F' : H'.OddFredholm} {x : τ.space} {p : H.fiber →L[ℂ] H'.fiber}
    (hg : ∀ v, p (H.grading x v) = H'.grading x (p v))
    (hF : ∀ v, p (F.toFun x v) = F'.toFun x (p v)) (v : H.fiber) :
    p (F.second.diff x v) = F'.second.diff x (p v) := by
  rw [SecondGradation.diff_apply, map_sub, F.map_second hg hF, hg]
  rfl

namespace LocalHilbertBundle

/-- Continuous families with another parameter. -/
lemma IsContinuous.comp {E : LocalHilbertBundle τ} {S T : Type} [TopologicalSpace S]
    [TopologicalSpace T] {F : T → τ.space → E.fiber →L[ℂ] E.fiber} (hF : E.IsContinuous F)
    {g : S → T} (hg : Continuous g) : E.IsContinuous fun s => F (g s) where
  continuous := hF.continuous.comp (hg.prodMap continuous_id)
  continuousAt_sq s x := by
    obtain ⟨U, φ, hx, h, hk⟩ := hF.continuousAt_sq (g s) x
    exact ⟨U, φ, hx, h, hk.comp (x := (s, x)) (f := Prod.map g id) (by fun_prop)⟩

namespace Embedding

variable {E : LocalHilbertBundle τ} {H : TwistedHilbertBundle τ}

/-- The second gradations of families on embedded bundles are continuous. -/
lemma continuous_push {T : Type} [TopologicalSpace T] {κ : T → E.Embedding H}
    {F : T → E.OddFredholm}
    (hκ : Continuous fun p : T × Total τ.space E.fiber => (κ p.1).toFun p.2.proj p.2.snd)
    (hF : E.IsContinuous fun t => (F t).toFun) : Continuous fun p : T × τ.space =>
      ((F p.1).second.push (κ p.1).isEven (κ p.1).norm_map).toFun p.2 := by
  obtain ⟨f, hf, e⟩ := exists_eq_mul_of_eq_zero (f := fun t => Real.cos (Real.pi * t) + 1)
    (by fun_prop) (by simp) (by simp)
  obtain ⟨g, hg, e'⟩ := exists_eq_mul_of_eq_zero (f := fun t => Real.sin (Real.pi * t))
    (by fun_prop) (by simp) (by simp)
  have hs (t x) := (F t).isSelfAdjoint x
  have hc (t x) := (F t).isCompactOperator x
  have h {f : ℝ → ℝ} (hf : Continuous f) := hF.continuous_sandwich hs hc
    (A := fun t x => (κ t).toFun x) (B := fun t x => (κ t).toFun x) hκ hκ hf
  have h₁ := h hf
  have h₂ := h hg
  rw [← e] at h₁
  rw [← e'] at h₂
  have hε := H.grading.continuous.comp (continuous_snd (X := T))
  refine (hε.sub ((hε.clm_comp h₁).add h₂)).congr fun p => ContinuousLinearMap.ext fun v => ?_
  have := hs p.1 p.2
  let k := (κ p.1).toFun p.2
  let a : E.fiber := k.adjoint v
  let c := cfc (fun t => Real.cos (Real.pi * t)) ((F p.1).toFun p.2)
  let s := cfc (fun t => Real.sin (Real.pi * t)) ((F p.1).toFun p.2)
  have e₁ : cfc (fun t => Real.cos (Real.pi * t) + 1) ((F p.1).toFun p.2) a = c a + a := by
    rw [cfc_add _ _ _ (by fun_prop) (by fun_prop), cfc_const_one ℝ ((F p.1).toFun p.2)]
    rfl
  have e₂ (v : E.fiber) : H.grading p.2 (k v) = k (E.grading p.2 v) :=
    ((κ p.1).isEven.map_grading p.2 v).symm
  show H.grading p.2 v - (H.grading p.2 (k (cfc (fun t => Real.cos (Real.pi * t) + 1)
      ((F p.1).toFun p.2) a)) + k (s a)) =
    H.grading p.2 v + k (-(E.grading p.2 (c a) + s a) - E.grading p.2 a)
  rw [e₁, e₂, map_add, map_add, map_sub, map_neg, map_add]
  abel

/-- The second gradation of a family on an embedded bundle. -/
def gradation (κ : E.Embedding H) (F : E.OddFredholm) : H.SecondGradation where
  toFun := ⟨(F.second.push κ.isEven κ.norm_map).toFun,
    (continuous_push (T := Unit) (κ := fun _ => κ) (κ.continuous.comp continuous_snd)
      F.isContinuous).comp (.prodMk_right ())⟩
  isField := ⟨(F.second.push κ.isEven κ.norm_map).isField.isSelfAdjoint,
    (F.second.push κ.isEven κ.norm_map).isField.op_apply⟩
  mul_self := (F.second.push κ.isEven κ.norm_map).mul_self

lemma gradation_apply (κ : E.Embedding H) (F : E.OddFredholm) (x : τ.space) (v : H.fiber) :
    (κ.gradation F).toFun x v =
      H.grading x v + κ.toFun x (F.second.diff x ((κ.toFun x).adjoint v)) := rfl

/-- The second gradation of a family is the first one up to compact operators. -/
lemma isCompactOperator_neg (κ : E.Embedding H) (F : E.OddFredholm) (x : τ.space) :
    IsCompactOperator ((κ.gradation F).neg x) := by
  have e : (κ.gradation F).toFun x - H.grading x =
      κ.toFun x ∘L F.second.diff x ∘L (κ.toFun x).adjoint := add_sub_cancel_left _ _
  refine (κ.gradation F).isCompactOperator_neg ?_
  rw [e]
  exact ((F.isCompactOperator_diff_second x).comp_clm _).clm_comp _

/-- The class of a family on an embedded bundle. -/
def cls (κ : E.Embedding H) (F : E.OddFredholm) : FredholmK τ :=
  (κ.gradation F).cls (κ.isCompactOperator_neg F)

/-- The class is constant along paths. -/
lemma cls_eq_of_path {κ : I → E.Embedding H} {F : I → E.OddFredholm}
    (hκ : Continuous fun p : I × Total τ.space E.fiber => (κ p.1).toFun p.2.proj p.2.snd)
    (hF : E.IsContinuous fun t => (F t).toFun) : (κ 0).cls (F 0) = (κ 1).cls (F 1) :=
  TwistedHilbertBundle.SecondGradation.cls_eq_of_path (fun t => (κ t).gradation (F t))
    (continuous_push hκ hF) fun t => (κ t).isCompactOperator_neg (F t)

section Pair

variable {H' : TwistedHilbertBundle τ} {a : τ.space → E.fiber →L[ℂ] H.fiber}
  {b : τ.space → E.fiber →L[ℂ] H'.fiber}
  (ha : E.toTwistedHilbertBundle.IsEven H.discrete ⟨a, continuous_of_discreteTopology⟩)
  (hb : E.toTwistedHilbertBundle.IsEven H'.discrete ⟨b, continuous_of_discreteTopology⟩)
  (h : ∀ x v, ‖a x v‖ ^ 2 + ‖b x v‖ ^ 2 = ‖v‖ ^ 2)
  (ha' : Continuous fun p : Total τ.space E.fiber => a p.proj p.snd)
  (hb' : Continuous fun p : Total τ.space E.fiber => b p.proj p.snd)

/-- Two maps to product bundles as an embedding in the sum. -/
def pair : E.Embedding (H.prod H') where
  toFun x := HilbertSum.pair (a x) (b x)
  isEven := ⟨fun e x v => sum_ext (ha.map_op e x v) (hb.map_op e x v),
    fun x v => sum_ext (ha.map_grading x v) (hb.map_grading x v)⟩
  norm_map x v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← h x v]
    exact norm_sq_pair _ _ _
  continuous := (WithLp.prodContinuousLinearEquiv 2 ℂ H.fiber H'.fiber).symm.continuous.comp
    (ha'.prodMk hb')

/-- The class of a family on a bundle that is embedded in a sum. -/
lemma cls_pair (F : E.OddFredholm) {η : H.SecondGradation} {η' : H'.SecondGradation}
    (hη : ∀ x, IsCompactOperator (η.neg x)) (hη' : ∀ x, IsCompactOperator (η'.neg x))
    (h₁ : ∀ x u w, H.grading x u + a x (F.second.diff x ((a x).adjoint u + (b x).adjoint w)) =
      η.toFun x u)
    (h₂ : ∀ x u w, H'.grading x w + b x (F.second.diff x ((a x).adjoint u + (b x).adjoint w)) =
      η'.toFun x w) : (pair ha hb h ha' hb').cls F = η.cls hη + η'.cls hη' := by
  refine TwistedHilbertBundle.SecondGradation.cls_eq_add (H.prodSplitting H') _ _ _
    (fun x v => ?_) fun x v => ?_
  · exact (congrArg (fun z => H.grading x _ + a x (F.second.diff x z))
      (adjoint_pair_apply (a x) (b x) v)).trans (h₁ x _ _)
  · exact (congrArg (fun z => H'.grading x _ + b x (F.second.diff x z))
      (adjoint_pair_apply (a x) (b x) v)).trans (h₂ x _ _)

end Pair

/-- Multiples of an embedding are equivariant. -/
lemma isEven_smul (κ : E.Embedding H) (r : ℝ) : E.toTwistedHilbertBundle.IsEven H.discrete
    ⟨fun x => r • κ.toFun x, continuous_of_discreteTopology⟩ where
  map_op e x v := (congrArg (r • ·) (κ.isEven.map_op e x v)).trans (map_smul (H.op e x) r _).symm
  map_grading x v := (congrArg (r • ·) (κ.isEven.map_grading x v)).trans
    ((H.grading x).map_smul_of_tower r _).symm

/-- **The class does not depend on the embedding.** -/
theorem cls_eq {H' : TwistedHilbertBundle τ} (κ : E.Embedding H) (κ' : E.Embedding H')
    (F : E.OddFredholm) : κ.cls F = κ'.cls F := by
  have hκ := κ.continuous
  have hκ' := κ'.continuous
  let θ (t : I) : ℝ := Real.pi / 2 * t
  let m (t : I) : E.Embedding (H.prod H') := pair (κ.isEven_smul (Real.cos (θ t)))
    (κ'.isEven_smul (Real.sin (θ t))) (fun x v => by
      show ‖Real.cos (θ t) • κ.toFun x v‖ ^ 2 + ‖Real.sin (θ t) • κ'.toFun x v‖ ^ 2 = ‖v‖ ^ 2
      rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs, κ.norm_map, κ'.norm_map, ← add_mul, Real.cos_sq_add_sin_sq, one_mul])
    (hκ.const_smul _) (hκ'.const_smul _)
  have hm : Continuous fun p : I × Total τ.space E.fiber => (m p.1).toFun p.2.proj p.2.snd :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H.fiber H'.fiber).symm.continuous.comp
      (.prodMk (.smul (by fun_prop) (hκ.comp continuous_snd))
        (.smul (by fun_prop) (hκ'.comp continuous_snd)))
  have h := cls_eq_of_path hm (F.isContinuous.comp (g := fun _ : I => ()) continuous_const)
  have h₀ : (m 0).cls F = κ.cls F + 0 := by
    rw [← H'.gradingAsSecond.cls_eq_zero fun _ => SecondGradation.neg_eq_zero _ rfl]
    refine cls_pair _ _ _ _ _ _ _ _ (fun x u w => ?_) fun x u w => ?_
    · simp [θ, gradation_apply]
    · simp [θ, gradingAsSecond]
  have h₁ : (m 1).cls F = 0 + κ'.cls F := by
    rw [← H.gradingAsSecond.cls_eq_zero fun _ => SecondGradation.neg_eq_zero _ rfl]
    refine cls_pair _ _ _ _ _ _ _ _ (fun x u w => ?_) fun x u w => ?_
    · simp [θ, gradingAsSecond]
    · simp [θ, gradation_apply]
  rw [← add_zero (κ.cls F), ← h₀, h, h₁, zero_add]

/-- **The class of a direct sum.** -/
theorem cls_eq_add {P Q R : LocalFredholm τ} (h : P.IsDirectSum Q R)
    {H₁ H₂ : TwistedHilbertBundle τ} (κ : P.bundle.Embedding H) (κ₁ : Q.bundle.Embedding H₁)
    (κ₂ : R.bundle.Embedding H₂) :
    κ.cls P.operator = κ₁.cls Q.operator + κ₂.cls R.operator := by
  obtain ⟨f, hf, hf₁, hf₂, hop, hg, hF⟩ := h
  let p (x : τ.space) := WithLp.fstL 2 ℂ Q.bundle.fiber R.bundle.fiber ∘L f x
  let q (x : τ.space) := WithLp.sndL 2 ℂ Q.bundle.fiber R.bundle.fiber ∘L f x
  rw [κ.cls_eq (pair (a := fun x => κ₁.toFun x ∘L p x) (b := fun x => κ₂.toFun x ∘L q x)
    ⟨fun e x v => ?_, fun x v => ?_⟩ ⟨fun e x v => ?_, fun x v => ?_⟩ (fun x v => ?_)
    (κ₁.continuous.comp hf₁) (κ₂.continuous.comp hf₂))]
  · have hz (x : τ.space) (u : H₁.fiber) (w : H₂.fiber) : f x ((κ₁.toFun x ∘L p x).adjoint u +
        (κ₂.toFun x ∘L q x).adjoint w) =
          WithLp.toLp 2 ((κ₁.toFun x).adjoint u, (κ₂.toFun x).adjoint w) := by
      obtain ⟨z, hz⟩ := (hf x).1 (WithLp.toLp 2 ((κ₁.toFun x).adjoint u, (κ₂.toFun x).adjoint w))
      rw [ContinuousLinearMap.adjoint_comp _ (p x), ContinuousLinearMap.adjoint_comp _ (q x), ← hz]
      refine congrArg (f x) ((adjoint_pair_apply (p x) (q x) (WithLp.toLp 2
        ((κ₁.toFun x).adjoint u, (κ₂.toFun x).adjoint w))).symm.trans ?_)
      rw [← hz]
      exact DFunLike.congr_fun
        ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self (f x)).1 (hf x).2) z
    refine cls_pair _ _ _ _ _ _ (κ₁.isCompactOperator_neg _) (κ₂.isCompactOperator_neg _)
      (fun x u w => ?_) fun x u w => ?_
    · have h := P.operator.map_diff_second (p := p x) (fun v => congrArg WithLp.fst (hg x v))
        (fun v => congrArg WithLp.fst (hF x v)) ((κ₁.toFun x ∘L p x).adjoint u +
          (κ₂.toFun x ∘L q x).adjoint w)
      exact congrArg (fun z => H₁.grading x u + κ₁.toFun x z)
        (h.trans (congrArg (fun z => Q.operator.second.diff x z.fst) (hz x u w)))
    · have h := P.operator.map_diff_second (p := q x) (fun v => congrArg WithLp.snd (hg x v))
        (fun v => congrArg WithLp.snd (hF x v)) ((κ₁.toFun x ∘L p x).adjoint u +
          (κ₂.toFun x ∘L q x).adjoint w)
      exact congrArg (fun z => H₂.grading x w + κ₂.toFun x z)
        (h.trans (congrArg (fun z => R.operator.second.diff x z.snd) (hz x u w)))
  · exact (congrArg (fun z => κ₁.toFun _ z.fst) (hop e x v)).trans (κ₁.isEven.map_op e x _)
  · exact (congrArg (fun z => κ₁.toFun _ z.fst) (hg x v)).trans (κ₁.isEven.map_grading x _)
  · exact (congrArg (fun z => κ₂.toFun _ z.snd) (hop e x v)).trans (κ₂.isEven.map_op e x _)
  · exact (congrArg (fun z => κ₂.toFun _ z.snd) (hg x v)).trans (κ₂.isEven.map_grading x _)
  · rw [← (hf x).2 v, WithLp.prod_norm_sq_eq_of_L2]
    exact congrArg₂ (fun a b => a ^ 2 + b ^ 2) (κ₁.norm_map x _) (κ₂.norm_map x _)

/-- The class of a family of involutions. -/
lemma cls_eq_zero (κ : E.Embedding H) {F : E.OddFredholm} (h : ∀ x, F.toFun x * F.toFun x = 1) :
    κ.cls F = 0 :=
  SecondGradation.cls_eq_zero _ fun x => SecondGradation.neg_eq_zero _
    (ContinuousLinearMap.ext fun v => by
      rw [gradation_apply, F.diff_second_eq_zero (h x)]
      simp)

/-- A product bundle in itself. -/
def id (H : TwistedHilbertBundle τ) : H.toLocal.Embedding H where
  toFun _ := .id ℂ H.fiber
  isEven := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  norm_map _ _ := rfl
  continuous := continuous_toLocal_proj.2

/-- The class of a family on a product bundle. -/
lemma cls_id (F : H.OddFredholm) : (id H).cls F.toLocal = FredholmK.mk ⟨H, F⟩ := by
  have h : (id H).gradation F.toLocal = F.second := SecondGradation.ext (ContinuousMap.ext fun x =>
    ContinuousLinearMap.ext fun v => (congrArg (fun w => H.grading x v + F.second.diff x w)
      (DFunLike.congr_fun ContinuousLinearMap.adjoint_id v)).trans (add_sub_cancel _ _))
  rw [← F.cls_turned]
  simp only [cls, h]

end Embedding

end LocalHilbertBundle

/-- Families on product bundles with one class on locally trivial bundles have one class, if all
locally trivial bundles embed in product bundles. -/
theorem FredholmK.injective_toLocal
    (h : ∀ E : LocalHilbertBundle τ, ∃ H, Nonempty (E.Embedding H)) :
    Function.Injective (toLocal τ) := by
  choose H κ using h
  let κ (E : LocalHilbertBundle τ) : E.Embedding (H E) := (κ E).some
  let ρ : LocalFredholmK τ →+ FredholmK τ :=
    LocalFredholmK.lift (fun P => (κ P.bundle).cls P.operator)
      (by
        rintro _ _ ⟨E, F, hF, rfl, rfl⟩
        exact LocalHilbertBundle.Embedding.cls_eq_of_path (κ := fun _ => κ E)
          ((κ E).continuous.comp continuous_snd) hF)
      (fun P Q R h => LocalHilbertBundle.Embedding.cls_eq_add h _ _ _)
      fun P h => (κ P.bundle).cls_eq_zero h
  have hρ : ρ.comp (toLocal τ) = .id _ := hom_ext fun P => by
    show ρ (toLocal τ (mk P)) = mk P
    rw [toLocal_mk, LocalFredholmK.lift_mk]
    exact ((κ P.toLocal.bundle).cls_eq (.id P.bundle) _).trans
      (LocalHilbertBundle.Embedding.cls_id P.operator)
  exact Function.LeftInverse.injective (DFunLike.congr_fun hρ)

end FurtherNotions
