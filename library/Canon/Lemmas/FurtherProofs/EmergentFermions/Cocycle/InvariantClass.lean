import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Invariance
import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Normal
import Canon.Lemmas.StatementNotions.Supercohomology.Invariant
import Canon.StatementNotions.Supercohomology

/-!
# Classes of invariant cocycles on a finite supergroup

An invariant cocycle on a finite supergroup `(G, ε)` has a class in the supercohomology of `BG`.
Another trivialisation of the twist and changes of the layers by coboundaries of invariant cochains
keep the class.  If `ε` is not the unit, every class is that of a normalised invariant cocycle.
-/

open CategoryTheory Opposite HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable (S : FiniteSupergroup.{0})

/-- Multiplication by a power of `ε` on the left and by an element on the right. -/
def move (z : ZMod 2) (g a : S.carrier) : S.carrier := (if z = 0 then 1 else S.parity) * a * g

/-- Multiplication of the first component. -/
def moveFirst (z : ZMod 2) (g : S.carrier) (v : S.carrier × Fin 2) : S.carrier × Fin 2 :=
  (move S z g v.1, v.2)

variable {S} {x y : Supersimplex S.carrier} {X : Supersimplex (S.carrier × Fin 2)}

theorem IsInvariant.pullback_mul (h : IsInvariant (move S) x) (g : S.carrier) :
    pullback (· * g) x = x := by
  refine Eq.trans ?_ ((h.pullback_act id (fun _ => 0) g).trans (translate_zero _))
  exact congrArg (pullback · x) (funext fun a => by simp [move])

theorem IsInvariant.pullback_parity (h : IsInvariant (move S) x) {κ : Type} (v : κ → S.carrier)
    (p : κ → ZMod 2) : pullback (fun i => (if p i = 0 then 1 else S.parity) * v i) x =
      translate p (pullback v x) := by
  refine Eq.trans ?_ (h.pullback_act v p 1)
  exact congrArg (pullback · x) (funext fun a => by simp [move])

/-- The class of an invariant cocycle on a supergroup. -/
noncomputable def IsInvariant.cls (h : IsInvariant (move S) x) :
    supercohomologyFour.obj (op (classifyingSuperspace S)) :=
  SSet.π₀.mk (Superspace.toMapSpace (groupClass (θ := parityInvolution S) (ε := S.parity) rfl x
    h.pullback_mul h.pullback_parity))

theorem isHomotopy (h : IsInvariant (moveFirst S) X) :
    IsHomotopy S.parity X (pullback (·, 0) X) (pullback (·, 1) X) where
  pullback_mul g := by
    refine Eq.trans ?_ ((h.pullback_act id (fun _ => 0) g).trans (translate_zero _))
    exact congrArg (pullback · X) (funext fun a => by simp [moveFirst, move])
  pullback_parity v p := by
    refine Eq.trans ?_ (h.pullback_act v p 1)
    exact congrArg (pullback · X) (funext fun a => by simp [moveFirst, move])
  pullback_zero := rfl
  pullback_one := rfl

theorem isInvariant_of_isHomotopy (h : IsHomotopy S.parity X x y) :
    IsInvariant (moveFirst S) X := by
  refine ⟨fun v p g => Eq.trans ?_ (h.pullback_parity v p)⟩
  exact congrArg (pullback fun i => ((if p i = 0 then 1 else S.parity) * (v i).1, (v i).2))
    (h.pullback_mul g)

/-- Cocycles that an invariant cocycle joins have the same class. -/
theorem IsInvariant.cls_eq (hx : IsInvariant (move S) x) (hy : IsInvariant (move S) y)
    (h : IsInvariant (moveFirst S) X) (h0 : pullback (·, 0) X = x) (h1 : pullback (·, 1) X = y) :
    hx.cls = hy.cls := by
  subst h0 h1
  exact (isHomotopy h).mk_groupClass_eq (θ := parityInvolution S) rfl hx.pullback_mul
    hx.pullback_parity hy.pullback_mul hy.pullback_parity

theorem IsInvariant.pullback_fst (h : IsInvariant (move S) x) :
    IsInvariant (moveFirst S) (pullback Prod.fst x) :=
  ⟨fun v p g => h.pullback_act (fun i => (v i).1) p g⟩

theorem boundary_zero {ι : Type} (γ : ι → ι → ZMod 2) : boundary γ 0 = zeroWith γ := by
  have h : twist (0 : ι → ι → ZMod 2) = 0 := rfl
  ext a b c : 4
  · rfl
  · rfl
  · simp [boundary, zeroWith, zero]
  · simp [boundary, zeroWith, zero, trivialisationRoot, closedFermion, h, lift_zero, root_zero]

theorem stack_boundary_zero {ι : Type} (x : Supersimplex ι) :
    Supersimplex.stack x (boundary x.parity 0) rfl = x :=
  (stack_congr (x := x) (boundary_zero x.parity) rfl).trans (stack_zero x)

theorem rephase_one {ι : Type} (x : Supersimplex ι) : rephase 1 x = x := by
  ext a b c : 4
  · rfl
  · rfl
  · rfl
  · simp [rephase]

/-- Another trivialisation of the twist gives the same class. -/
theorem IsInvariant.cls_withParity (hx : IsInvariant (move S) x)
    {γ : S.carrier → S.carrier → ZMod 2}
    (hγ : ∀ p q g a b, γ (move S p g a) (move S q g b) = γ a b + (p + q)) :
    (hx.withParity hγ).cls = hx.cls := by
  let δ (u v : S.carrier × Fin 2) := if u.2 = 0 then x.parity u.1 v.1 else γ u.1 v.1
  refine (hx.cls_eq (hx.withParity hγ) (X := Supersimplex.withParity δ (pullback Prod.fst x))
    (hx.pullback_fst.withParity fun p q g a b => ?_) (withParity_parity x) rfl).symm
  change (if a.2 = 0 then _ else _) = (if a.2 = 0 then _ else _) + _
  split_ifs
  exacts [hx.parity p q g a.1 b.1, hγ p q g a.1 b.1]

/-- The coboundary of a cochain of degree one does not change the class. -/
theorem IsInvariant.cls_stack_boundary (hx : IsInvariant (move S) x)
    {s : S.carrier → S.carrier → ZMod 2}
    (hs : ∀ p q g a b, s (move S p g a) (move S q g b) = s a b) :
    (hx.stack (.boundary hx.parity hs) rfl).cls = hx.cls := by
  let s' (u v : S.carrier × Fin 2) := if u.2 = 0 then 0 else s u.1 v.1
  refine (hx.cls_eq _ (X := Supersimplex.stack (pullback Prod.fst x)
    (EmergentFermions.boundary (pullback Prod.fst x).parity s') rfl)
    (hx.pullback_fst.stack (.boundary hx.pullback_fst.parity fun p q g a b => ?_) rfl)
    (stack_boundary_zero x) rfl).symm
  change (if a.2 = 0 then _ else _) = (if a.2 = 0 then _ else _)
  rw [← hs p q g a.1 b.1]
  rfl

/-- The coboundary of a cochain of degree two does not change the class. -/
theorem IsInvariant.cls_gauge (hx : IsInvariant (move S) x)
    {k : S.carrier → S.carrier → S.carrier → ZMod 2}
    (hk : ∀ p q r g a b c, k (move S p g a) (move S q g b) (move S r g c) = k a b c) :
    (hx.gauge hk).cls = hx.cls := by
  let k' (u v w : S.carrier × Fin 2) := if u.2 = 0 then 0 else k u.1 v.1 w.1
  refine (hx.cls_eq _ (X := Supersimplex.gauge k' 0 (pullback Prod.fst x))
    (hx.pullback_fst.gauge fun p q r g a b c => ?_) (gauge_zero x) rfl).symm
  change (if a.2 = 0 then _ else _) = (if a.2 = 0 then _ else _)
  rw [← hk p q r g a.1 b.1 c.1]
  rfl

/-- The coboundary of a cochain of degree three does not change the class. -/
theorem IsInvariant.cls_rephase (hx : IsInvariant (move S) x)
    {F : S.carrier → S.carrier → S.carrier → S.carrier → ℂˣ}
    (hF : ∀ p q r s g a b c d,
      F (move S p g a) (move S q g b) (move S r g c) (move S s g d) = F a b c d) :
    (hx.rephase hF).cls = hx.cls := by
  let F' (u v w z : S.carrier × Fin 2) := if u.2 = 0 then 1 else F u.1 v.1 w.1 z.1
  refine (hx.cls_eq _ (X := EmergentFermions.rephase F' (pullback Prod.fst x))
    (hx.pullback_fst.rephase fun p q r s g a b c d => ?_) (rephase_one x) rfl).symm
  change (if a.2 = 0 then _ else _) = (if a.2 = 0 then _ else _)
  rw [← hF p q r s g a.1 b.1 c.1 d.1]
  rfl


/-- The cocycle of an equivariant map is invariant. -/
theorem isInvariant_mapCocycle (f : classifyingSuperspace S ⟶ supercohomologySpace) :
    IsInvariant (move S) (mapCocycle (θ := parityInvolution S) f) := by
  refine ⟨fun v p g => Eq.trans ?_
    (pullback_parity_mapCocycle (θ := parityInvolution S) rfl f v p)⟩
  exact congrArg (pullback fun i => (if p i = 0 then 1 else S.parity) * v i)
    (pullback_mul_mapCocycle (θ := parityInvolution S) f g)

theorem IsInvariant.fillThree_fermion (h : IsInvariant (move S) x) (p q r : ZMod 2)
    (g a b c : S.carrier) :
    fillThree x.fermion (move S p g a) (move S q g b) (move S r g c) = fillThree x.fermion a b c :=
  congrArg₂ (· - ·) (h.fermion q q q r g b b b c) (h.fermion p q q q g a b b b)

theorem IsInvariant.fillFour_phase (h : IsInvariant (move S) x) (p q r s : ZMod 2)
    (g a b c d : S.carrier) :
    let ν a b c d e := Additive.ofMul (x.phase a b c d e)
    (-fillFour ν (move S p g a) (move S q g b) (move S r g c) (move S s g d)).toMul =
      (-fillFour ν a b c d).toMul := by
  simp only [fillFour, h.phase]

/-- Every class is that of a normalised invariant cocycle with a given trivialisation of its
twist. -/
theorem exists_isInvariant (hS : S.IsFermionic) {γ : S.carrier → S.carrier → ZMod 2}
    (hγ : ∀ p q g a b, γ (move S p g a) (move S q g b) = γ a b + (p + q)) (hγ' : ∀ a, γ a a = 0)
    (ω : supercohomologyFour.obj (op (classifyingSuperspace S))) :
    ∃ (x : Supersimplex S.carrier) (h : IsInvariant (move S) x),
      x.parity = γ ∧ IsNormalised x ∧ h.cls = ω := by
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective ω
  obtain ⟨f, hf⟩ := exists_toMapSpace (smulApp_injective (θ := parityInvolution S) rfl hS) a
  have h0 := isInvariant_mapCocycle f
  have h1 := h0.withParity hγ
  let x1 := withParity γ (mapCocycle (θ := parityInvolution S) f)
  have p1 : x1.parity = γ := parity_withParity _ _
  let s : S.carrier → S.carrier → ZMod 2 := fun a _ => x1.majorana a a a
  have hs p q g a b : s (move S p g a) (move S q g b) = s a b := h1.majorana p p p g a a a
  have h2 := h1.stack (.boundary h1.parity hs) rfl
  let x2 := stack x1 (boundary x1.parity s) rfl
  have m2 := majorana_self x1
  have h3 := h2.gauge h2.fillThree_fermion
  let x3 := gauge (fillThree x2.fermion) 0 x2
  have p3 (a) : x3.parity a a = 0 := (congrFun (congrFun p1 a) a).trans (hγ' a)
  have m3 := fermion_gauge_self (x := x2) p3 m2
  refine ⟨_, h3.rephase h3.fillFour_phase, p1, isNormalised_rephase p3 m2 m3, ?_⟩
  refine (h3.cls_rephase h3.fillFour_phase).trans ((h2.cls_gauge h2.fillThree_fermion).trans
    ((h1.cls_stack_boundary hs).trans ((h0.cls_withParity hγ).trans (Eq.trans ?_ hf))))
  exact (mk_groupClass_mapCocycle (θ := parityInvolution S) rfl f).symm

end FurtherProofs.EmergentFermions
