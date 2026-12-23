import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Connect
import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.TwistClass

/-!
# Supercohomology classes of a finite supergroup as cocycles

If `ε` is not the unit of a finite supergroup `(G, ε)`, its supercohomology classes are those of
normalised cocycles on `G` with a given trivialisation of the twist.  Elementary changes, one layer
at a time, connect any two cocycles with the same class.
-/

open CategoryTheory Opposite HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable (S : FiniteSupergroup.{0})

/-- Multiplication of the elements of a family by powers of `ε` on the left and by an element on the
right. -/
def shift {κ : Type} (p : κ → ZMod 2) (g : S.carrier) (v : κ → S.carrier) (i : κ) : S.carrier :=
  (if p i = 0 then 1 else S.parity) * v i * g

/-- A normalised twisted supercohomology cocycle on a supergroup `(G, ε)` with `ε ≠ 1` and a given
trivialisation of its twist.  Its layers are functions of the cosets of `ε`, and right translations
keep them.  For `ε = 1` there are none (`GroupCocycle.isFermionic`). -/
structure GroupCocycle (γ : S.carrier → S.carrier → ZMod 2) where
  /-- The cocycle. -/
  val : Supersimplex S.carrier
  /-- Its trivialisation of the twist. -/
  parity_eq : val.parity = γ
  /-- The layers are functions of the cosets of `ε`, and right translations keep them. -/
  pullback_shift {κ : Type} (v : κ → S.carrier) (p : κ → ZMod 2) (g : S.carrier) :
    pullback (shift S p g v) val = translate p (pullback v val)
  /-- The layers are trivial where two neighbouring vertices agree. -/
  isNormalised : IsNormalised val

variable {S} {γ : S.carrier → S.carrier → ZMod 2}

namespace GroupCocycle

theorem isInvariant (x : GroupCocycle S γ) : IsInvariant (move S) x.val := ⟨x.pullback_shift⟩

theorem parity_move (x : GroupCocycle S γ) (p q : ZMod 2) (g a b : S.carrier) :
    γ (move S p g a) (move S q g b) = γ a b + (p + q) := by
  have h := x.isInvariant.parity p q g a b
  rwa [x.parity_eq] at h

theorem parity_self (x : GroupCocycle S γ) (a : S.carrier) : γ a a = 0 := by
  have h := x.isNormalised.parity a
  rwa [x.parity_eq] at h

/-- Only a supergroup with `ε ≠ 1` has such cocycles: multiplication of one end of an edge by `ε`
changes the trivialisation of the twist there by one. -/
theorem isFermionic (x : GroupCocycle S γ) : S.IsFermionic := fun hS => by
  have h := x.parity_move 1 0 1 1 1
  simp [move, hS] at h

/-- The class of a cocycle on a supergroup. -/
noncomputable def cls (x : GroupCocycle S γ) :
    supercohomologyFour.obj (op (classifyingSuperspace S)) :=
  x.isInvariant.cls

/-- Every class is that of a cocycle with the given trivialisation of the twist. -/
theorem exists_cls_eq (hS : S.IsFermionic) (x₀ : GroupCocycle S γ)
    (ω : supercohomologyFour.obj (op (classifyingSuperspace S))) :
    ∃ x : GroupCocycle S γ, x.cls = ω := by
  obtain ⟨x, h, h1, h2, h3⟩ := exists_isInvariant hS x₀.parity_move x₀.parity_self ω
  exact ⟨⟨x, h1, h.pullback_act, h2⟩, h3⟩

end GroupCocycle

/-- A function of tuples of cosets of `ε` that right translations keep. -/
def IsBasic {n : ℕ} {A : Type} (f : (Fin n → S.carrier) → A) : Prop :=
  ∀ p g v, f (shift S p g v) = f v

/-- The elementary changes of a cocycle.  They keep its class modulo the point. -/
inductive Move (x y : GroupCocycle S γ) : Prop
  /-- The phases change by a coboundary. -/
  | phases (F : S.carrier → S.carrier → S.carrier → S.carrier → ℂˣ)
      (hF : IsBasic fun v : Fin 4 → S.carrier => F (v 0) (v 1) (v 2) (v 3))
      (hF' : ∀ a b c, F a a b c = 1 ∧ F a b b c = 1 ∧ F a b c c = 1)
      (h : y.val = rephase F x.val)
  /-- The fermion layer changes by a coboundary. -/
  | fermion (k : S.carrier → S.carrier → S.carrier → ZMod 2)
      (hk : IsBasic fun v : Fin 3 → S.carrier => k (v 0) (v 1) (v 2))
      (hk' : ∀ a b, k a a b = 0 ∧ k a b b = 0)
      (h : y.val = gauge k 0 x.val)
  /-- The Majorana layer changes by a coboundary. -/
  | majorana (s : S.carrier → S.carrier → ZMod 2)
      (hs : IsBasic fun v : Fin 2 → S.carrier => s (v 0) (v 1))
      (hs' : ∀ a, s a a = 0)
      (h : y.val = stack x.val (boundary x.val.parity s) rfl)
  /-- The twist is added to the Majorana layer: a class of the point. -/
  | point (h : y.val = stack x.val (ofTwist x.val.parity) rfl)

/-- A cocycle that an invariant cocycle on `G × {0, 1}` joins to `x` becomes `x` by three changes:
one of the Majorana layer, one of the fermion layer and one of the phases. -/
theorem exists_steps_of_isHomotopy {x y : GroupCocycle S γ} {X : Supersimplex (S.carrier × Fin 2)}
    (hX : IsHomotopy S.parity X x.val y.val) :
    ∃ (s : S.carrier → S.carrier → ZMod 2) (k : S.carrier → S.carrier → S.carrier → ZMod 2)
      (F : S.carrier → S.carrier → S.carrier → S.carrier → ℂˣ) (y₂ y₃ : GroupCocycle S γ),
      ((IsBasic fun v : Fin 2 → S.carrier => s (v 0) (v 1)) ∧ (∀ a, s a a = 0) ∧
        y₂.val = stack y.val (boundary y.val.parity s) rfl) ∧
      ((IsBasic fun v : Fin 3 → S.carrier => k (v 0) (v 1) (v 2)) ∧
        (∀ a b, k a a b = 0 ∧ k a b b = 0) ∧ y₃.val = gauge k 0 y₂.val) ∧
      (IsBasic fun v : Fin 4 → S.carrier => F (v 0) (v 1) (v 2) (v 3)) ∧
        (∀ a b c, F a a b c = 1 ∧ F a b b c = 1 ∧ F a b c c = 1) ∧ x.val = rephase F y₃.val := by
  have h0 := isInvariant_of_isHomotopy hX
  let γ' (u v : S.carrier × Fin 2) := γ u.1 v.1
  let X1 := withParity γ' X
  have h1 : IsInvariant (moveFirst S) X1 :=
    h0.withParity (γ := γ') fun p q g a b => x.parity_move p q g a.1 b.1
  have hγ {z : Supersimplex S.carrier} (h : z.parity = γ) : withParity γ z = z := by
    rw [← h, withParity_parity]
  have a1 : pullback (·, 0) X1 = x.val :=
    (congrArg (withParity γ) hX.pullback_zero).trans (hγ x.parity_eq)
  have b1 : pullback (·, 1) X1 = y.val :=
    (congrArg (withParity γ) hX.pullback_one).trans (hγ y.parity_eq)
  have p1 : X1.parity = γ' := parity_withParity γ' X
  let Z : Supersimplex (S.carrier × Fin 2) := pullback Prod.fst x.val
  have hZ : IsInvariant (moveFirst S) Z := x.isInvariant.pullback_fst
  let P (v : S.carrier × Fin 2) : S.carrier × Fin 2 := (v.1, 0)
  -- the Majorana layer
  let s := prismTwo P (X1.majorana - Z.majorana)
  have hs := twist_prismTwo (x := X1) (z := Z) (P := P) fun a b c =>
    congrArg (fun x => x.majorana a.1 b.1 c.1) a1
  have hs' (p q g a b) : s (moveFirst S p g a) (moveFirst S q g b) = s a b :=
    congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (h1.majorana p p q g (P a) a b) (hZ.majorana p p q g (P a) a b))
      (congrArg₂ (· - ·) (h1.majorana p q q g (P a) (P b) b) (hZ.majorana p q q g (P a) (P b) b))
  have hs0 : (fun a b => s (a, 0) (b, 0)) = 0 := by
    have h (a b c : S.carrier) : (X1.majorana - Z.majorana) (a, 0) (b, 0) (c, 0) = 0 :=
      sub_eq_zero.2 (congrArg (fun x => x.majorana a b c) a1)
    exact funext fun a => funext fun b => (congrArg₂ (· - ·) (h a a b) (h a b b)).trans (sub_zero 0)
  let X2 := stack X1 (boundary X1.parity s) rfl
  have h2 : IsInvariant (moveFirst S) X2 := h1.stack (.boundary h1.parity hs') rfl
  have a2 : pullback (·, 0) X2 = x.val := by
    refine (congrArg (fun x : Supersimplex S.carrier => stack x (boundary x.parity
      fun a b => s (a, 0) (b, 0)) rfl) a1).trans ?_
    rw [hs0]
    exact stack_boundary_zero x.val
  have b2 : pullback (·, 1) X2 =
      stack y.val (boundary y.val.parity fun a b => s (a, 1) (b, 1)) rfl :=
    congrArg (fun x : Supersimplex S.carrier => stack x (boundary x.parity
      fun a b => s (a, 1) (b, 1)) rfl) b1
  have m2 : X2.majorana = Z.majorana := by
    funext a b c
    refine (congrArg (X1.majorana a b c + ·) (hs a b c)).trans ?_
    have h3 : (2 : ZMod 2) = 0 := rfl
    linear_combination (X1.majorana a b c - Z.majorana a b c) * h3
  have p2 : X2.parity = Z.parity :=
    p1.trans (funext fun a => funext fun b => (congrFun (congrFun x.parity_eq a.1) b.1).symm)
  -- the fermion layer
  let c := X2.fermion - Z.fermion
  have hc (p q r t g a b d e) : c (moveFirst S p g a) (moveFirst S q g b) (moveFirst S r g d)
      (moveFirst S t g e) = c a b d e :=
    congrArg₂ (· - ·) (h2.fermion p q r t g a b d e) (hZ.fermion p q r t g a b d e)
  have hc0 (a b d e : S.carrier) : c (a, 0) (b, 0) (d, 0) (e, 0) = 0 :=
    sub_eq_zero.2 (congrArg (fun x => x.fermion a b d e) a2)
  let k := connectFermion P c
  have hk := coboundaryTwo_connectFermion (x := X2) (z := Z) (P := P) p2 m2 fun a b c d =>
    congrArg (fun x => x.fermion a.1 b.1 c.1 d.1) a2
  have hP (p g a) : P (moveFirst S p g a) = moveFirst S p g (P a) := rfl
  have hk' (p q r g a b d) :
      k (moveFirst S p g a) (moveFirst S q g b) (moveFirst S r g d) = k a b d := by
    simp only [k, connectFermion, prismThree, hP, hc]
  have hk0 : (fun a b d => k (a, 0) (b, 0) (d, 0)) = 0 := by
    funext a b d
    simp only [k, connectFermion, prismThree, P, hc0]
    rfl
  let X3 := gauge k 0 X2
  have h3 : IsInvariant (moveFirst S) X3 := h2.gauge hk'
  have a3 : pullback (·, 0) X3 = x.val := by
    refine (congrArg (gauge (fun a b d => k (a, 0) (b, 0) (d, 0)) 0) a2).trans ?_
    rw [hk0, gauge_zero]
  have b3 : pullback (·, 1) X3 = gauge (fun a b d => k (a, 1) (b, 1) (d, 1)) 0
      (stack y.val (boundary y.val.parity fun a b => s (a, 1) (b, 1)) rfl) :=
    congrArg (gauge (fun a b d => k (a, 1) (b, 1) (d, 1)) 0) b2
  have m3 : X3.fermion = Z.fermion := by
    funext a b d e
    refine (congrArg (X2.fermion a b d e + ·) (hk a b d e)).trans ?_
    have h3 : (2 : ZMod 2) = 0 := rfl
    linear_combination (X2.fermion a b d e - Z.fermion a b d e) * h3
  -- the phases
  let ν a b d e f := Additive.ofMul (X3.phase a b d e f) - Additive.ofMul (Z.phase a b d e f)
  have hν (p q r t u g a b d e f) : ν (moveFirst S p g a) (moveFirst S q g b) (moveFirst S r g d)
      (moveFirst S t g e) (moveFirst S u g f) = ν a b d e f :=
    congrArg₂ (fun z w => Additive.ofMul z - Additive.ofMul w) (h3.phase p q r t u g a b d e f)
      (hZ.phase p q r t u g a b d e f)
  let F := connectPhase P ν
  have hF := rephase_connectPhase (x := X3) (z := Z) (P := P) p2 m2 m3 fun a b c d e =>
    congrArg (fun x => x.phase a.1 b.1 c.1 d.1 e.1) a3
  have hF' (p q r t g a b d e) : F (moveFirst S p g a) (moveFirst S q g b) (moveFirst S r g d)
      (moveFirst S t g e) = F a b d e := by
    simp only [F, connectPhase, prismFour, deltaTwo, fillThree, hP, hν]
  -- the changes at the other end
  have hs1 (a : S.carrier) : s (a, 1) (a, 1) = 0 := by
    have h4 := hs (a, 1) (a, 1) (a, 1)
    have h5 : X1.majorana (a, 1) (a, 1) (a, 1) = y.val.majorana a a a :=
      congrArg (fun x => x.majorana a a a) b1
    rw [h5, (y.isNormalised.majorana a a).1] at h4
    refine Eq.trans ?_ (h4.trans ((congrArg (0 - ·) (x.isNormalised.majorana a a).1).trans
      (sub_zero 0)))
    simp [twist, CharTwo.add_self_eq_zero]
    rfl
  let y2 : GroupCocycle S γ :=
    { val := stack y.val (boundary y.val.parity fun a b => s (a, 1) (b, 1)) rfl
      parity_eq := y.parity_eq
      pullback_shift := (y.isInvariant.stack (.boundary y.isInvariant.parity
        fun p q g a b => hs' p q g (a, 1) (b, 1)) rfl).pullback_act
      isNormalised := y.isNormalised.stack (.boundary y.isNormalised.parity hs1) rfl }
  have hc1 (a b d e : S.carrier) : c (a, 1) (b, 1) (d, 1) (e, 1) =
      y2.val.fermion a b d e - x.val.fermion a b d e :=
    congrArg (fun z => z.fermion a b d e - x.val.fermion a b d e) b2
  have hk1 (a b : S.carrier) : k (a, 1) (a, 1) (b, 1) = 0 ∧ k (a, 1) (b, 1) (b, 1) = 0 := by
    have h4 := connectFermion_self (P := P) (c := c) hk (a, 1) (b, 1)
    simpa only [hc1, y2.isNormalised.fermion, x.isNormalised.fermion, sub_zero] using h4
  let y3 : GroupCocycle S γ :=
    { val := gauge (fun a b d => k (a, 1) (b, 1) (d, 1)) 0 y2.val
      parity_eq := y.parity_eq
      pullback_shift := (y2.isInvariant.gauge
        fun p q r g a b d => hk' p q r g (a, 1) (b, 1) (d, 1)).pullback_act
      isNormalised := y2.isNormalised.gauge hk1 }
  have hF1 (a b d : S.carrier) : F (a, 1) (a, 1) (b, 1) (d, 1) = 0 ∧
      F (a, 1) (b, 1) (b, 1) (d, 1) = 0 ∧ F (a, 1) (b, 1) (d, 1) (d, 1) = 0 := by
    let f a b d e := prismFour P ν (a, 1) (b, 1) (d, 1) (e, 1)
    have h4 (a b d e g : S.carrier) : deltaThree f a b d e g =
        Additive.ofMul (y3.val.phase a b d e g) - Additive.ofMul (x.val.phase a b d e g) :=
      (deltaThree_prismFour_phase (x := X3) (z := Z) (P := P) p2 m2 m3 (fun a b c d e => congrArg
        (fun x => x.phase a.1 b.1 c.1 d.1 e.1) a3) (a, 1) (b, 1) (d, 1) (e, 1) (g, 1)).trans
        (congrArg (fun z => Additive.ofMul (z.phase a b d e g) -
          Additive.ofMul (x.val.phase a b d e g)) b3)
    have h5 := deltaTwo_fillThree (c := f) (fun p q r s => by
      simp [h4, y3.isNormalised.phase, x.isNormalised.phase]) a b d
    exact ⟨sub_eq_zero.2 h5.1.symm, sub_eq_zero.2 h5.2.1.symm, sub_eq_zero.2 h5.2.2.symm⟩
  exact ⟨_, _, fun a b d e => (-F (a, 1) (b, 1) (d, 1) (e, 1)).toMul, y2, y3,
    ⟨fun p g v => hs' (p 0) (p 1) g (v 0, 1) (v 1, 1), hs1, rfl⟩,
    ⟨fun p g v => hk' (p 0) (p 1) (p 2) g (v 0, 1) (v 1, 1) (v 2, 1), hk1, rfl⟩,
    fun p g v => congrArg (fun z => (-z).toMul)
      (hF' (p 0) (p 1) (p 2) (p 3) g (v 0, 1) (v 1, 1) (v 2, 1) (v 3, 1)),
    fun a b d => by simp [hF1], (congrArg (pullback fun a => (a, 1)) hF).symm.trans
      (congrArg (rephase fun a b d e => (-F (a, 1) (b, 1) (d, 1) (e, 1)).toMul) b3)⟩

/-- Cocycles that an invariant cocycle on `G × {0, 1}` joins are connected by elementary changes. -/
theorem eqvGen_of_isHomotopy {x y : GroupCocycle S γ} {X : Supersimplex (S.carrier × Fin 2)}
    (hX : IsHomotopy S.parity X x.val y.val) : Relation.EqvGen Move x y := by
  obtain ⟨s, k, F, y₂, y₃, ⟨h1, h1', h1''⟩, ⟨h2, h2', h2''⟩, h3, h3', h3''⟩ :=
    exists_steps_of_isHomotopy hX
  exact .symm _ _ (.trans _ _ _ (.rel _ _ (.majorana s h1 h1' h1''))
    (.trans _ _ _ (.rel _ _ (.fermion k h2 h2' h2'')) (.rel _ _ (.phases F h3 h3' h3''))))

namespace GroupCocycle

theorem cls_congr {x y : GroupCocycle S γ} {z : Supersimplex S.carrier}
    (hz : IsInvariant (move S) z) (h : y.val = z) (h' : hz.cls = x.cls) : y.cls = x.cls := by
  subst h
  exact h'

/-- Cocycles in one class are joined by an invariant cocycle on `G × {0, 1}`. -/
theorem exists_isHomotopy_of_cls_eq (hS : S.IsFermionic) {x y : GroupCocycle S γ}
    (h : x.cls = y.cls) : ∃ X, IsHomotopy S.parity X x.val y.val := by
  obtain ⟨X, hX⟩ := exists_isHomotopy (θ := parityInvolution S) rfl hS h
  have h' (z : GroupCocycle S γ) := mapCocycle_groupClass (θ := parityInvolution S) rfl z.val
    z.isInvariant.pullback_mul z.isInvariant.pullback_parity
  exact ⟨X, hX.pullback_mul, hX.pullback_parity, hX.pullback_zero.trans (h' x),
    hX.pullback_one.trans (h' y)⟩

/-- Cocycles in one class are connected by elementary changes. -/
theorem eqvGen_of_cls_eq (hS : S.IsFermionic) {x y : GroupCocycle S γ} (h : x.cls = y.cls) :
    Relation.EqvGen Move x y :=
  (exists_isHomotopy_of_cls_eq hS h).elim fun _ => eqvGen_of_isHomotopy

/-- The cocycle with the twist added to its Majorana layer. -/
noncomputable def addTwist (x : GroupCocycle S γ) : GroupCocycle S γ where
  val := stack x.val (ofTwist x.val.parity) rfl
  parity_eq := x.parity_eq
  pullback_shift := (x.isInvariant.stack (.ofTwist x.isInvariant.parity) rfl).pullback_act
  isNormalised := x.isNormalised.stack (.ofTwist x.isNormalised.parity) rfl

theorem cls_addTwist (x : GroupCocycle S γ) : x.addTwist.cls = x.cls + twistClass S :=
  (x.isInvariant.cls_stack (.ofTwist x.isInvariant.parity) rfl).trans
    (congrArg (x.cls + ·) (cls_ofTwist x.isInvariant.parity))

/-- Elementary changes add any multiple of the class of the point. -/
theorem exists_cls_eq_add (x : GroupCocycle S γ) (n : ℕ) :
    ∃ y : GroupCocycle S γ, Relation.EqvGen Move x y ∧ y.cls = x.cls + n • twistClass S := by
  induction n with
  | zero => exact ⟨x, .refl x, by rw [zero_smul, add_zero]⟩
  | succ n ih =>
    obtain ⟨y, h, h'⟩ := ih
    refine ⟨y.addTwist, .trans _ _ _ h (.rel _ _ (.point rfl)), ?_⟩
    rw [cls_addTwist, h', succ_nsmul, add_assoc]

end GroupCocycle

/-- Elementary changes keep the class modulo the point. -/
theorem Move.mk_cls_eq {x y : GroupCocycle S γ} (h : Move x y) :
    (QuotientAddGroup.mk x.cls : SupercohomologyModPoint S) = QuotientAddGroup.mk y.cls := by
  cases h with
  | phases F hF hF' h =>
    exact congrArg _ (GroupCocycle.cls_congr _ h (x.isInvariant.cls_rephase
      fun p q r s g a b c d => hF ![p, q, r, s] g ![a, b, c, d])).symm
  | fermion k hk hk' h =>
    exact congrArg _ (GroupCocycle.cls_congr _ h (x.isInvariant.cls_gauge
      fun p q r g a b c => hk ![p, q, r] g ![a, b, c])).symm
  | majorana s hs hs' h =>
    exact congrArg _ (GroupCocycle.cls_congr _ h (x.isInvariant.cls_stack_boundary
      fun p q g a b => hs ![p, q] g ![a, b])).symm
  | point h =>
    have h1 : y.cls = x.cls + twistClass S :=
      (GroupCocycle.cls_congr (x := x.addTwist) x.addTwist.isInvariant h rfl).trans x.cls_addTwist
    refine QuotientAddGroup.eq.2 ⟨twistClass _, ?_⟩
    rw [h1, neg_add_cancel_left]
    exact map_twistClass

/-- The cocycle with another trivialisation of its twist has the same class. -/
theorem exists_cls_withParity {γ' : S.carrier → S.carrier → ZMod 2} (x : GroupCocycle S γ)
    (x₀ : GroupCocycle S γ') :
    ∃ y : GroupCocycle S γ', y.val = withParity γ' x.val ∧ y.cls = x.cls :=
  ⟨{ val := withParity γ' x.val
     parity_eq := parity_withParity _ _
     pullback_shift := (x.isInvariant.withParity x₀.parity_move).pullback_act
     isNormalised := x.isNormalised.retwist fun a => by
      rw [x.isNormalised.parity, x₀.parity_self, add_zero] }, rfl,
    x.isInvariant.cls_withParity x₀.parity_move⟩

/-- There is a cocycle on every fermionic supergroup. -/
theorem nonempty_groupCocycle (hS : S.IsFermionic) :
    ∃ γ : S.carrier → S.carrier → ZMod 2, Nonempty (GroupCocycle S γ) := by
  obtain ⟨e, he⟩ := exists_injective_nat S.carrier
  have h1 (g : S.carrier) : S.parity * (S.parity * g) = g := by
    rw [← mul_assoc, S.parity_mul_self, one_mul]
  let φ (g : S.carrier) : ZMod 2 := if e g < e (S.parity * g) then 0 else 1
  have h2 (g : S.carrier) : φ (S.parity * g) = φ g + 1 := by
    have h3 : e g ≠ e (S.parity * g) := fun h => hS (mul_eq_right.1 (he h).symm)
    simp only [φ, h1]
    rcases lt_or_gt_of_ne h3 with h | h
    · rw [if_pos h, if_neg h.not_gt, zero_add]
    · rw [if_pos h, if_neg h.not_gt]
      rfl
  let γ (a b : S.carrier) := φ (b * a⁻¹) + φ 1
  have h3 (p q : ZMod 2) (g a b : S.carrier) :
      γ (move S p g a) (move S q g b) = γ a b + (p + q) := by
    have h4 (c : S.carrier) : c * S.parity⁻¹ = S.parity * c := by
      rw [inv_eq_of_mul_eq_one_left S.parity_mul_self]
      exact Subgroup.mem_center_iff.1 S.parity_mem_center c
    have h5 (u v : S.carrier) : v * b * g * (u * a * g)⁻¹ = v * (b * a⁻¹ * u⁻¹) := by group
    have h6 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h7 (z w : ZMod 2) : z + 1 + w = z + w + 1 := add_right_comm _ _ _
    simp only [γ, move, h5]
    rcases h6 p with rfl | rfl <;> rcases h6 q with rfl | rfl <;>
      simp [h4, h1, h2, h7, CharTwo.add_self_eq_zero]
  have h4 (a : S.carrier) : γ a a = 0 := by
    simp only [γ, mul_inv_cancel]
    exact CharTwo.add_self_eq_zero _
  exact ⟨γ, ⟨⟨ofTwist γ, rfl, (IsInvariant.ofTwist h3).pullback_act, .ofTwist h4⟩⟩⟩

/-- Homomorphisms of supergroups pull cocycles back, vertex by vertex. -/
theorem exists_cls_comap {T : FiniteSupergroup.{0}} (f : FiniteSupergroup.Hom T S)
    (x : GroupCocycle S γ) : ∃ y : GroupCocycle T fun a b => γ (f.1 a) (f.1 b),
      y.val = pullback f.1 x.val ∧
        y.cls = (supercohomologyFour.map (classifyingMap f).op).hom x.cls := by
  have h (p : ZMod 2) (g a : T.carrier) : f.1 (move T p g a) = move S p (f.1 g) (f.1 a) := by
    simp only [move, map_mul, apply_ite f.1, map_one, f.2]
  refine ⟨{
    val := pullback f.1 x.val
    parity_eq := congrArg (fun γ a b => γ (f.1 a) (f.1 b)) x.parity_eq
    pullback_shift := fun v p g => ?_
    isNormalised := ?_ }, rfl, ?_⟩
  · refine Eq.trans ?_ (x.pullback_shift (fun i => f.1 (v i)) p (f.1 g))
    exact congrArg (pullback · x.val) (funext fun i => h (p i) g (v i))
  · exact ⟨fun _ => x.isNormalised.parity _, fun _ _ => x.isNormalised.majorana _ _,
      fun _ _ _ => x.isNormalised.fermion _ _ _, fun _ _ _ _ => x.isNormalised.phase _ _ _ _⟩
  · rfl

end FurtherProofs.EmergentFermions
