import Canon.Lemmas.FurtherNotions.FredholmK.DirectSum

/-!
# Stable homotopy of Fredholm families

Two Fredholm families have one class if and only if they are homotopic up to isomorphism when
families of involutions are added.  So the group is that of the homotopy classes of families on all
twisted Hilbert bundles, up to isomorphism and sums with involutions.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.Iso`: unitary equivalences of bundles.
* `FurtherNotions.TwistedFredholm.IsHomotopic`: homotopy up to isomorphism.

## Main results

* `FurtherNotions.FredholmK.mk_eq_mk_iff`: when two families have one class.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

open HilbertSum

variable {τ : EquivariantTwist}

/-- A unitary equivalence of twisted graded Hilbert bundles. -/
structure TwistedHilbertBundle.Iso (H H' : TwistedHilbertBundle τ) where
  /-- The maps. -/
  toFun : C(τ.space, H.fiber →L[ℂ] H'.fiber)
  /-- They are isometric. -/
  norm_map : ∀ x v, ‖toFun x v‖ = ‖v‖
  /-- They are surjective. -/
  surjective : ∀ x, Function.Surjective (toFun x)
  /-- They commute with the actions. -/
  map_op : ∀ e x v,
    toFun (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) = H'.op e x (toFun x v)
  /-- They commute with the gradations. -/
  map_grading : ∀ x v, toFun x (H.grading x v) = H'.grading x (toFun x v)

namespace TwistedHilbertBundle.Iso

variable {H H' H'' : TwistedHilbertBundle τ} (f : H.Iso H')

/-- The inverse at a point. -/
def inv (x : τ.space) : H'.fiber →L[ℂ] H.fiber := (f.toFun x).adjoint

lemma injective (x : τ.space) : Function.Injective (f.toFun x) :=
  (AddMonoidHomClass.isometry_of_norm (f.toFun x) (f.norm_map x)).injective

lemma inv_apply (x : τ.space) (v : H.fiber) : f.inv x (f.toFun x v) = v :=
  DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (f.norm_map x)) v

lemma apply_inv (x : τ.space) (w : H'.fiber) : f.toFun x (f.inv x w) = w := by
  obtain ⟨v, rfl⟩ := f.surjective x w
  rw [f.inv_apply]

/-- The inverse of a unitary equivalence. -/
def symm : H'.Iso H where
  toFun := ⟨f.inv, (ContinuousLinearMap.adjoint (𝕜 := ℂ)).continuous.comp f.toFun.continuous⟩
  norm_map x w := by
    obtain ⟨v, rfl⟩ := f.surjective x w
    exact (congrArg norm (f.inv_apply x v)).trans (f.norm_map x v).symm
  surjective x v := ⟨f.toFun x v, f.inv_apply x v⟩
  map_op e x w := by
    refine f.injective _ ((f.apply_inv _ _).trans ?_)
    rw [f.map_op]
    exact congrArg _ (f.apply_inv x w).symm
  map_grading x w := by
    refine f.injective _ ((f.apply_inv _ _).trans ?_)
    rw [f.map_grading]
    exact congrArg _ (f.apply_inv x w).symm

/-- The composition of unitary equivalences. -/
def trans (g : H'.Iso H'') : H.Iso H'' where
  toFun := ⟨fun x => (g.toFun x).comp (f.toFun x), g.toFun.continuous.clm_comp f.toFun.continuous⟩
  norm_map x v := (g.norm_map x _).trans (f.norm_map x v)
  surjective x := (g.surjective x).comp (f.surjective x)
  map_op e x v := (congrArg _ (f.map_op e x v)).trans (g.map_op e x _)
  map_grading x v := (congrArg _ (f.map_grading x v)).trans (g.map_grading x _)

/-- A family carried along a unitary equivalence. -/
def pull (F : H'.OddFredholm) : H.OddFredholm where
  toFun := ⟨fun x => (f.inv x).comp ((F.toFun x).comp (f.toFun x)),
    f.symm.toFun.continuous.clm_comp (F.toFun.continuous.clm_comp f.toFun.continuous)⟩
  isSelfAdjoint x := (F.isSelfAdjoint x).adjoint_conj _
  odd x v := by
    show f.inv x (F.toFun x (f.toFun x (H.grading x v))) = -H.grading x (f.inv x _)
    rw [f.map_grading, F.odd, map_neg]
    exact congrArg _ (f.symm.map_grading x _)
  isCompactOperator x := by
    have e : (f.inv x).comp ((F.toFun x).comp (f.toFun x)) *
        (f.inv x).comp ((F.toFun x).comp (f.toFun x)) - 1 =
          (f.inv x).comp ((F.toFun x * F.toFun x - 1).comp (f.toFun x)) :=
      ContinuousLinearMap.ext fun v => by simp [f.apply_inv, f.inv_apply]
    have h : IsCompactOperator ((f.inv x).comp ((F.toFun x * F.toFun x - 1).comp (f.toFun x))) :=
      ((F.isCompactOperator x).comp_clm (f.toFun x)).clm_comp (f.inv x)
    rw [← e] at h
    exact h
  op_toFun e x v := by
    show H.op e x (f.inv x (F.toFun x (f.toFun x v))) =
      _ • f.inv _ (F.toFun _ (f.toFun _ (H.op e x v)))
    rw [f.map_op, ← map_smul, ← F.op_toFun]
    exact (f.symm.map_op e x _).symm

/-- The carried family. -/
lemma toFun_pull (F : H'.OddFredholm) (x : τ.space) (v : H.fiber) :
    f.toFun x ((f.pull F).toFun x v) = F.toFun x (f.toFun x v) := f.apply_inv x _

end TwistedHilbertBundle.Iso

namespace TwistedFredholm

variable {P P' Q Q' R : TwistedFredholm τ}

/-- Two families are isomorphic. -/
def IsIso (P Q : TwistedFredholm τ) : Prop :=
  ∃ f : P.bundle.Iso Q.bundle, ∀ x v,
    f.toFun x (P.operator.toFun x v) = Q.operator.toFun x (f.toFun x v)

lemma IsIso.symm (h : P.IsIso Q) : Q.IsIso P := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, fun x w => ?_⟩
  refine f.injective x ((f.apply_inv x _).trans ?_)
  rw [hf]
  exact congrArg _ (f.apply_inv x w).symm

lemma IsIso.trans (h : P.IsIso Q) (h' : Q.IsIso R) : P.IsIso R := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f.trans g, fun x v => (congrArg _ (hf x v)).trans (hg x _)⟩

/-- The direct sum of two families. -/
abbrev prod (P Q : TwistedFredholm τ) : TwistedFredholm τ :=
  ⟨P.bundle.prod Q.bundle, P.operator.prod Q.operator⟩

/-- A direct sum of two families is isomorphic to their sum. -/
lemma isDirectSum_iff : P.IsDirectSum Q R ↔ P.IsIso (Q.prod R) := by
  constructor
  · rintro ⟨f, h₁, h₂, h₃, h₄⟩
    exact ⟨⟨f, fun x => (h₁ x).2, fun x => (h₁ x).1, h₂, h₃⟩, h₄⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.toFun, fun x => ⟨f.surjective x, f.norm_map x⟩, f.map_op, f.map_grading, hf⟩

lemma Homotopic.symm (h : P.Homotopic Q) : Q.Homotopic P := by
  obtain ⟨H, F, hF, rfl, rfl⟩ := h
  exact ⟨H, fun t => F (σ t),
    hF.comp (by fun_prop : Continuous fun p : I × τ.space => (σ p.1, p.2)), by simp, by simp⟩

lemma Homotopic.trans (h : P.Homotopic Q) (h' : Q.Homotopic R) : P.Homotopic R := by
  obtain ⟨H, F, hF, rfl, rfl⟩ := h
  obtain ⟨H', F', hF', h, rfl⟩ := h'
  obtain ⟨rfl, h⟩ := TwistedFredholm.mk.inj h
  replace h := eq_of_heq h
  let p (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r
  have hp : Continuous p := continuous_projIcc
  refine ⟨H, fun t => if (t : ℝ) ≤ 1 / 2 then F (p (2 * t)) else F' (p (2 * t - 1)), ?_, ?_, ?_⟩
  · have hc := Continuous.if_le
      (hF.comp (by fun_prop : Continuous fun q : I × τ.space => (p (2 * q.1), q.2)))
      (hF'.comp (by fun_prop : Continuous fun q : I × τ.space => (p (2 * q.1 - 1), q.2)))
      (by fun_prop : Continuous fun q : I × τ.space => (q.1 : ℝ))
      (continuous_const : Continuous fun _ => (1 / 2 : ℝ)) fun q hq => by simp [hq, p, h]
    refine hc.congr fun q => ?_
    by_cases h : (q.1 : ℝ) ≤ 1 / 2 <;> simp only [Function.comp, h, if_true, if_false]
  · simp [p]
  · norm_num [p]

/-- A homotopy is carried along an isomorphism. -/
lemma IsIso.exists_homotopic (h : P.IsIso Q) (h' : Q.Homotopic R) :
    ∃ T, P.Homotopic T ∧ T.IsIso R := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨H, F, hF, rfl, rfl⟩ := h'
  refine ⟨⟨P.bundle, f.pull (F 1)⟩, ⟨P.bundle, fun t => f.pull (F t), ?_, ?_, rfl⟩, f,
    f.toFun_pull _⟩
  · exact (f.symm.toFun.continuous.comp continuous_snd).clm_comp
      (hF.clm_comp (f.toFun.continuous.comp continuous_snd))
  · obtain ⟨H', F'⟩ := P
    congr 1
    exact TwistedHilbertBundle.OddFredholm.ext fun x => ContinuousLinearMap.ext fun v =>
      (f.inv_apply x _).symm.trans (congrArg (f.inv x) (hf x v))

/-- Two families are homotopic up to isomorphism. -/
def IsHomotopic (P Q : TwistedFredholm τ) : Prop := ∃ T, P.Homotopic T ∧ T.IsIso Q

lemma Homotopic.refl (P : TwistedFredholm τ) : P.Homotopic P :=
  ⟨P.bundle, fun _ => P.operator, P.operator.toFun.continuous.comp continuous_snd, rfl, rfl⟩

lemma IsIso.refl (P : TwistedFredholm τ) : P.IsIso P :=
  ⟨⟨.const _ (.id ℂ _), fun _ _ => rfl, fun _ => Function.surjective_id, fun _ _ _ => rfl,
    fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma IsIso.isHomotopic (h : P.IsIso Q) : P.IsHomotopic Q := ⟨P, .refl P, h⟩

lemma Homotopic.isHomotopic (h : P.Homotopic Q) : P.IsHomotopic Q := ⟨Q, h, .refl Q⟩

lemma IsHomotopic.trans (h : P.IsHomotopic Q) (h' : Q.IsHomotopic R) : P.IsHomotopic R := by
  obtain ⟨T, h₁, h₂⟩ := h
  obtain ⟨U, h₃, h₄⟩ := h'
  obtain ⟨V, h₅, h₆⟩ := h₂.exists_homotopic h₃
  exact ⟨V, h₁.trans h₅, h₆.trans h₄⟩

lemma IsHomotopic.symm (h : P.IsHomotopic Q) : Q.IsHomotopic P := by
  obtain ⟨T, h₁, h₂⟩ := h
  exact h₂.symm.isHomotopic.trans h₁.symm.isHomotopic

end TwistedFredholm

namespace TwistedHilbertBundle

variable {H H' : TwistedHilbertBundle τ}

/-- A sum with one summand replaced by an equivalent one. -/
def Iso.splitting (f : H.Iso H') (K : TwistedHilbertBundle τ) : (H.prod K).Splitting H' K where
  fst := ⟨fun x => (f.toFun x).comp (WithLp.fstL 2 ℂ H.fiber K.fiber),
    f.toFun.continuous.clm_comp continuous_const⟩
  snd := .const _ (WithLp.sndL 2 ℂ H.fiber K.fiber)
  norm_sq x v := by
    show ‖f.toFun x (WithLp.fst v)‖ ^ 2 + ‖WithLp.snd v‖ ^ 2 = _
    rw [f.norm_map]
    exact (WithLp.prod_norm_sq_eq_of_L2 v).symm
  surjective x v w := by
    obtain ⟨u, rfl⟩ := f.surjective x v
    exact ⟨WithLp.toLp 2 (u, w), rfl, rfl⟩
  fst_op e x v := f.map_op e x v.fst
  snd_op _ _ _ := rfl
  fst_grading x v := f.map_grading x v.fst
  snd_grading _ _ := rfl

variable (H H')

/-- A sum in the other order. -/
def commSplitting : (H.prod H').Splitting H' H where
  fst := .const _ (WithLp.sndL 2 ℂ H.fiber H'.fiber)
  snd := .const _ (WithLp.fstL 2 ℂ H.fiber H'.fiber)
  norm_sq _ v := (add_comm _ _).trans (WithLp.prod_norm_sq_eq_of_L2 v).symm
  surjective _ v w := ⟨WithLp.toLp 2 (w, v), rfl, rfl⟩
  fst_op _ _ _ := rfl
  snd_op _ _ _ := rfl
  fst_grading _ _ := rfl
  snd_grading _ _ := rfl

/-- A sum of three in the other order. -/
def assocSplitting (K : TwistedHilbertBundle τ) :
    ((H.prod H').prod K).Splitting H (H'.prod K) where
  fst := .const _ ((WithLp.fstL 2 ℂ H.fiber H'.fiber).comp (WithLp.fstL 2 ℂ _ K.fiber))
  snd := .const _ (mapC (WithLp.sndL 2 ℂ H.fiber H'.fiber) (.id ℂ K.fiber))
  norm_sq x v := by
    let u : WithLp 2 (H.fiber × H'.fiber) := WithLp.fst v
    show ‖u.fst‖ ^ 2 + ‖mapC (WithLp.sndL 2 ℂ H.fiber H'.fiber) (.id ℂ K.fiber) v‖ ^ 2 = ‖v‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 v, fst_mapC, snd_mapC,
      ← add_assoc]
    exact congrArg (· + _) (WithLp.prod_norm_sq_eq_of_L2 u).symm
  surjective _ v w := ⟨WithLp.toLp 2 (WithLp.toLp 2 (v, WithLp.fst w), WithLp.snd w), rfl, rfl⟩
  fst_op _ _ _ := rfl
  snd_op _ _ _ := rfl
  fst_grading _ _ := rfl
  snd_grading _ _ := rfl

end TwistedHilbertBundle

/-- The sum of two involutions. -/
lemma HilbertSum.mapC_mul_self {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {A : V →L[ℂ] V} {B : W →L[ℂ] W}
    (hA : A * A = 1) (hB : B * B = 1) : mapC A B * mapC A B = 1 :=
  ContinuousLinearMap.ext fun v =>
    sum_ext (DFunLike.congr_fun hA v.fst) (DFunLike.congr_fun hB v.snd)

namespace TwistedFredholm

variable {P P' Q Q' R : TwistedFredholm τ}

lemma isIso_prod_comm (P Q : TwistedFredholm τ) : (P.prod Q).IsIso (Q.prod P) :=
  isDirectSum_iff.1 ((P.bundle.commSplitting Q.bundle).isDirectSum (P := P.prod Q)
    (fun _ _ => rfl) fun _ _ => rfl)

lemma isIso_prod_assoc (P Q R : TwistedFredholm τ) :
    ((P.prod Q).prod R).IsIso (P.prod (Q.prod R)) :=
  isDirectSum_iff.1 ((P.bundle.assocSplitting Q.bundle R.bundle).isDirectSum
    (P := (P.prod Q).prod R) (R := Q.prod R) (fun _ _ => rfl) fun _ _ => rfl)

/-- The sum with a family keeps homotopies up to isomorphism. -/
lemma IsHomotopic.prod_left (h : P.IsHomotopic Q) (R : TwistedFredholm τ) :
    (P.prod R).IsHomotopic (Q.prod R) := by
  obtain ⟨_, ⟨H, F, hF, rfl, rfl⟩, f, hf⟩ := h
  refine ⟨_, ⟨H.prod R.bundle, fun t => (F t).prod R.operator, continuous_mapC hF
    (R.operator.toFun.continuous.comp continuous_snd), rfl, rfl⟩, ?_⟩
  exact isDirectSum_iff.1 ((f.splitting R.bundle).isDirectSum
    (P := ⟨H.prod R.bundle, (F 1).prod R.operator⟩) (fun x v => hf x v.fst) fun _ _ => rfl)

lemma IsHomotopic.prod (h : P.IsHomotopic Q) (h' : P'.IsHomotopic Q') :
    (P.prod P').IsHomotopic (Q.prod Q') :=
  (h.prod_left P').trans ((isIso_prod_comm _ _).isHomotopic.trans ((h'.prod_left Q).trans
    (isIso_prod_comm _ _).isHomotopic))

variable (τ) in
/-- The family on the bundle with fibre zero. -/
def trivial : TwistedFredholm τ :=
  have : FiniteDimensional ℂ (TwistedHilbertBundle.trivial τ).fiber :=
    inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ Empty))
  ⟨.trivial τ, 0⟩

instance : Subsingleton (trivial τ).bundle.fiber :=
  inferInstanceAs (Subsingleton (EuclideanSpace ℂ Empty))

lemma isIso_prod_trivial (P : TwistedFredholm τ) : P.IsIso (P.prod (trivial τ)) :=
  isDirectSum_iff.1 ((TwistedHilbertBundle.Splitting.ofEquiv (.const _ (.id ℂ _))
    (fun _ => ⟨Function.surjective_id, fun _ => rfl⟩) (fun _ _ _ => rfl) fun _ _ => rfl).isDirectSum
      (R := trivial τ) (fun _ _ => rfl) fun _ _ => Subsingleton.elim _ _)

/-- The operators are involutions. -/
def IsInvolution (P : TwistedFredholm τ) : Prop :=
  ∀ x, P.operator.toFun x * P.operator.toFun x = 1

lemma isInvolution_trivial : (trivial τ).IsInvolution := fun _ =>
  ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _

lemma IsInvolution.prod (h : P.IsInvolution) (h' : Q.IsInvolution) : (P.prod Q).IsInvolution :=
  fun x => mapC_mul_self (h x) (h' x)

/-- Two families are homotopic up to isomorphism. -/
instance homotopySetoid : Setoid (TwistedFredholm τ) where
  r := IsHomotopic
  iseqv := ⟨fun P => (IsIso.refl P).isHomotopic, .symm, .trans⟩

variable (τ) in
/-- Families up to homotopy and isomorphism. -/
def HomotopyClass : Type 1 := Quotient (homotopySetoid (τ := τ))

instance : Zero (HomotopyClass τ) := ⟨⟦trivial τ⟧⟩

instance : Add (HomotopyClass τ) := ⟨Quotient.map₂ prod fun _ _ h _ _ h' => h.prod h'⟩

instance : AddCommMonoid (HomotopyClass τ) where
  add_assoc := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨R⟩
    exact Quotient.sound (isIso_prod_assoc P Q R).isHomotopic
  add_comm := by
    rintro ⟨P⟩ ⟨Q⟩
    exact Quotient.sound (isIso_prod_comm P Q).isHomotopic
  add_zero := by
    rintro ⟨P⟩
    exact Quotient.sound (isIso_prod_trivial P).symm.isHomotopic
  zero_add := by
    rintro ⟨P⟩
    exact Quotient.sound ((isIso_prod_comm _ P).trans (isIso_prod_trivial P).symm).isHomotopic
  nsmul := nsmulRec

/-- The class of a family. -/
def cls (P : TwistedFredholm τ) : HomotopyClass τ := ⟦P⟧

lemma cls_eq_iff : P.cls = Q.cls ↔ P.IsHomotopic Q := Quotient.eq

lemma cls_prod (P Q : TwistedFredholm τ) : (P.prod Q).cls = P.cls + Q.cls := rfl

variable (τ) in
/-- The congruence that makes families of involutions zero. -/
def stableCon : AddCon (HomotopyClass τ) where
  r a b := ∃ R R' : TwistedFredholm τ, R.IsInvolution ∧ R'.IsInvolution ∧ a + R.cls = b + R'.cls
  iseqv :=
    { refl := fun a => ⟨_, _, isInvolution_trivial, isInvolution_trivial, rfl⟩
      symm := fun ⟨R, R', h, h', e⟩ => ⟨R', R, h', h, e.symm⟩
      trans := fun {a b c} ⟨R, R', h₁, h₂, e⟩ ⟨S, S', h₃, h₄, e'⟩ =>
        ⟨R.prod S, S'.prod R', h₁.prod h₃, h₄.prod h₂, by
          rw [cls_prod, cls_prod, ← add_assoc, e, add_right_comm, e', add_assoc]⟩ }
  add' := fun {a b c d} ⟨R, R', h₁, h₂, e⟩ ⟨S, S', h₃, h₄, e'⟩ =>
    ⟨R.prod S, R'.prod S', h₁.prod h₃, h₂.prod h₄, by
      rw [cls_prod, cls_prod, add_add_add_comm, e, e', add_add_add_comm]⟩

/-- A family of involutions is zero. -/
lemma IsInvolution.stableCon (h : P.IsInvolution) : stableCon τ P.cls 0 :=
  ⟨trivial τ, P, isInvolution_trivial, h, by
    rw [zero_add]
    exact add_zero _⟩

/-- A family and its negative are stably zero. -/
lemma stableCon_opposite (P : TwistedFredholm τ) :
    TwistedFredholm.stableCon τ (P.cls + cls ⟨P.bundle.opposite, P.operator.opposite⟩) 0 := by
  obtain ⟨J, hJ, h⟩ := FredholmK.exists_homotopic_involution P.operator
  rw [show P.cls + cls ⟨P.bundle.opposite, P.operator.opposite⟩ = cls ⟨_, J⟩ from
    Quotient.sound h.isHomotopic]
  exact IsInvolution.stableCon hJ

/-- A family as an element of a group. -/
def stableClass (P : TwistedFredholm τ) : AddUnits (stableCon τ).Quotient where
  val := P.cls
  neg := cls ⟨P.bundle.opposite, P.operator.opposite⟩
  val_neg := (AddCon.eq _).2 P.stableCon_opposite
  neg_val := (AddCon.eq _).2 (by
    show TwistedFredholm.stableCon τ (_ + P.cls) 0
    rw [add_comm]
    exact P.stableCon_opposite)

end TwistedFredholm

namespace FredholmK

open TwistedFredholm

/-- The stable class of a class. -/
def toStable : FredholmK τ →+ AddUnits (TwistedFredholm.stableCon τ).Quotient :=
  lift TwistedFredholm.stableClass
    (fun _ _ h => AddUnits.ext (congrArg (stableCon τ).mk' (cls_eq_iff.2 h.isHomotopic)))
    (fun _ _ _ h => AddUnits.ext (congrArg (stableCon τ).mk'
      (cls_eq_iff.2 (isDirectSum_iff.1 h).isHomotopic)))
    fun _ h => AddUnits.ext ((AddCon.eq _).2 (TwistedFredholm.IsInvolution.stableCon h))

/-- **Two families have one class if and only if they are homotopic up to isomorphism when families
of involutions are added.** -/
theorem mk_eq_mk_iff {P Q : TwistedFredholm τ} : mk P = mk Q ↔
    ∃ R R' P' Q' : TwistedFredholm τ, (∀ x, R.operator.toFun x * R.operator.toFun x = 1) ∧
      (∀ x, R'.operator.toFun x * R'.operator.toFun x = 1) ∧ P'.IsDirectSum P R ∧
        Q'.IsDirectSum Q R' ∧ P'.Homotopic Q' := by
  constructor
  · intro h
    have h₁ (P : TwistedFredholm τ) : toStable (mk P) = P.stableClass := lift_mk _ _ _ _ P
    have h₂ : P.stableClass = Q.stableClass := (h₁ P).symm.trans ((congrArg _ h).trans (h₁ Q))
    obtain ⟨R, R', hR, hR', e⟩ := (AddCon.eq _).1 (congrArg AddUnits.val h₂)
    obtain ⟨T, h₃, h₄⟩ := cls_eq_iff.1 ((cls_prod P R).trans e)
    exact ⟨R, R', P.prod R, T, hR, hR', isDirectSum_iff.2 (.refl _), isDirectSum_iff.2 h₄, h₃⟩
  · rintro ⟨R, R', P', Q', h₁, h₂, h₃, h₄, h₅⟩
    have h := mk_eq_of_homotopic h₅
    rwa [mk_eq_add h₃, mk_eq_add h₄, mk_eq_zero h₁, mk_eq_zero h₂, add_zero, add_zero] at h

end FredholmK

end FurtherNotions

end
