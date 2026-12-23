import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.NaturalCochains
import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.TwistClass
import Canon.Lemmas.StatementNotions.Supercohomology.PointOrder

/-!
# Natural supercohomology cocycles

A natural cocycle assigns a supercohomology cocycle to every trivialisation of a twist, compatible
with all maps of vertices and with fermion parity.  It gives a supercohomology class of every
superspace.  On symmetric trivialisations its layers are functions of the values of the twist at the
first vertex.
-/

open CategoryTheory Opposite HigherFusion HigherCat StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- A supercohomology cocycle on every set of vertices with a given trivialisation of its twist,
natural in all maps of vertices. -/
structure NaturalCocycle where
  /-- The cocycle. -/
  val {ι : Type} (γ : ι → ι → ZMod 2) : Supersimplex ι
  /-- Its trivialisation of the twist. -/
  parity_eq {ι : Type} (γ : ι → ι → ZMod 2) : (val γ).parity = γ
  /-- Maps of vertices pull the cocycles back. -/
  val_comp {ι κ : Type} (φ : κ → ι) (γ : ι → ι → ZMod 2) :
    val (fun i j => γ (φ i) (φ j)) = pullback φ (val γ)
  /-- The layers depend on the twist alone. -/
  val_translate {ι : Type} (p : ι → ZMod 2) (γ : ι → ι → ZMod 2) :
    val (fun i j => γ i j + (p i + p j)) = translate p (val γ)

theorem twist_eq {ι : Type} (γ : ι → ι → ZMod 2) (a b c d : ι) :
    twist γ b c d = twist γ a c d + twist γ a b d + twist γ a b c := by
  have h := twist_closed γ a b c d
  rwa [add_assoc, add_assoc, CharTwo.add_eq_zero, ← add_assoc] at h

theorem pentachoron_self (w : Fin 6 → ZMod 2) (i : Fin 5) : pentachoron w i i = 0 := by
  fin_cases i <;> rfl

theorem pentachoron_comm (w : Fin 6 → ZMod 2) (i j : Fin 5) :
    pentachoron w i j = pentachoron w j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The symmetric function of pairs with the same values on ordered pairs. -/
def symmetrise {n : ℕ} (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2) (i j : Fin (n + 1)) : ZMod 2 :=
  γ (min i j) (max i j)

theorem universalParity_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (z : (homotopyFixedPoints.universalSpace BZTwo.{0}.X).obj m) (i j : Fin (n.unop.len + 1)) :
    universalParity ((homotopyFixedPoints.universalSpace BZTwo.{0}.X).map θ z) i j =
      universalParity z (θ.unop.toOrderHom i) (θ.unop.toOrderHom j) := by
  have h (u v w : ZMod 2) : u - w + (v - w) = u + v := by
    revert u v w
    decide
  exact (congrArg₂ (· + ·) (potential_map θ _ i) (potential_map θ _ j)).trans (h _ _ _)

theorem universalParity_mul {n : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj n)
    (w : (homotopyFixedPoints.universalSpace BZTwo.{0}.X).obj n) (i j : Fin (n.unop.len + 1)) :
    universalParity (fun k => mulApp BZTwo.X z (w k)) i j =
      universalParity w i j + (potential z i + potential z j) := by
  have h (u v w k : ZMod 2) : u + v + (w + k) = v + k + (u + w) := by ring
  exact (congrArg₂ (· + ·) (potential_mulApp z _ i) (potential_mulApp z _ j)).trans (h _ _ _ _)

theorem symmetrise_self {n : SimplexCategoryᵒᵖ}
    (z : (homotopyFixedPoints.universalSpace BZTwo.{0}.X).obj n) (i : Fin (n.unop.len + 1)) :
    symmetrise (universalParity z) i i = 0 := by
  unfold symmetrise
  rw [min_self, max_self]
  exact CharTwo.add_self_eq_zero _

theorem symmetrise_symm {n : ℕ} (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2) (i j : Fin (n + 1)) :
    symmetrise γ i j = symmetrise γ j i := by
  unfold symmetrise
  rw [min_comm, max_comm]

theorem symmetrise_add {n : ℕ} (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2) (p : Fin (n + 1) → ZMod 2)
    (i j : Fin (n + 1)) : symmetrise (fun i j => γ i j + (p i + p j)) i j =
      symmetrise γ i j + (p i + p j) := by
  unfold symmetrise
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm (p i)]

namespace NaturalCocycle

variable (Φ Ψ : NaturalCocycle) (X : Superspace.{0})

/-- The map of superspaces up to coherent homotopy of a natural cocycle. -/
noncomputable def map :
    (Superspace.mapSpace X supercohomologySpace).obj (op (SimplexCategory.mk 0)) :=
  ⟨{ app := fun _ _ => ↾fun p => Φ.val (symmetrise (universalParity p.1))
     naturality := fun {c d} θ _ => by
      ext p
      refine Eq.trans ?_ (Φ.val_comp θ.unop.toOrderHom (symmetrise (universalParity p.1)))
      refine congrArg Φ.val (funext fun i => funext fun j => ?_)
      refine (universalParity_map θ p.1 _ _).trans ?_
      exact congrArg₂ (universalParity p.1) (θ.unop.toOrderHom.monotone.map_min)
        (θ.unop.toOrderHom.monotone.map_max) },
    fun c _ z p => by
      refine Eq.trans ?_ (Φ.val_translate (potential z) (symmetrise (universalParity p.1)))
      refine congrArg Φ.val (funext fun i => funext fun j => ?_)
      exact (universalParity_mul z p.1 _ _).trans (symmetrise_add (universalParity p.1) _ i j)⟩

/-- The class of a natural cocycle. -/
noncomputable def cls : supercohomologyFour.obj (op X) := SSet.π₀.mk (Φ.map X)

/-- The stack of two natural cocycles. -/
noncomputable def add : NaturalCocycle where
  val γ := stack (Φ.val γ) (Ψ.val γ) ((Ψ.parity_eq γ).trans (Φ.parity_eq γ).symm)
  parity_eq := Φ.parity_eq
  val_comp φ γ := by
    simp only [val_comp]
    rfl
  val_translate p γ := by
    simp only [val_translate]
    exact stack_translate p (Φ.val γ) (Ψ.val γ) _

theorem cls_add : (Φ.add Ψ).cls X = Φ.cls X + Ψ.cls X :=
  ((existsUnique_addCommGroup X).choose_spec.1 _ _ _ fun _ _ _ =>
    isStack_iff.2 ⟨(Ψ.parity_eq _).trans (Φ.parity_eq _).symm, rfl⟩).symm

/-- The natural cocycle whose Majorana layer is the twist. -/
def generator : NaturalCocycle where
  val := ofTwist
  parity_eq _ := rfl
  val_comp _ _ := rfl
  val_translate _ _ := Supersimplex.ext rfl (twist_add _ _) rfl rfl

theorem cls_generator : generator.cls X = SSet.π₀.mk (twistMap X) :=
  mk_eq_of_ofTwist (fun _ => rfl) fun _ => rfl

section Symmetric

variable {Φ} {ι : Type} {γ : ι → ι → ZMod 2}

theorem val_comp_eq {n : ℕ} (v : Fin (n + 1) → ι) :
    pullback v (Φ.val γ) = translate (fun i => γ (v 0) (v i))
      (Φ.val fun i j => twist γ (v 0) (v i) (v j)) := by
  rw [← val_comp, ← val_translate]
  refine congrArg Φ.val (funext fun i => funext fun j => ?_)
  have h2 (u v w : ZMod 2) : u = u + v + w + (w + v) := by
    revert u v w
    decide
  exact h2 _ _ _

variable (h : ∀ i, γ i i = 0) (h' : ∀ i j, γ i j = γ j i)

include h h'

theorem majorana_eq (a b c : ι) : (Φ.val γ).majorana a b c =
    (Φ.val (triangle (twist γ a b c))).majorana 0 1 2 := by
  refine (congrArg (fun x => x.majorana 0 1 2) (val_comp_eq (Φ := Φ) (γ := γ) ![a, b, c])).trans ?_
  refine congrArg (fun γ => (Φ.val γ).majorana 0 1 2) (funext fun i => funext fun j => ?_)
  have h := twist_symm h h' a
  fin_cases i <;> fin_cases j <;> first
    | exact (h _).1.symm | exact (h _).2.1.symm | exact (h _).2.2.1.symm | rfl
    | exact (h _).2.2.2 _

theorem fermion_eq (a b c d : ι) : (Φ.val γ).fermion a b c d =
    (Φ.val (tetrahedron (twist γ a b c) (twist γ a b d)
      (twist γ a c d))).fermion 0 1 2 3 := by
  refine (congrArg (fun x => x.fermion 0 1 2 3)
    (val_comp_eq (Φ := Φ) (γ := γ) ![a, b, c, d])).trans ?_
  refine congrArg (fun γ => (Φ.val γ).fermion 0 1 2 3) (funext fun i => funext fun j => ?_)
  have h := twist_symm h h' a
  fin_cases i <;> fin_cases j <;> first
    | exact (h _).1.symm | exact (h _).2.1.symm | exact (h _).2.2.1.symm | rfl
    | exact (h _).2.2.2 _

theorem phase_eq (a b c d e : ι) : (Φ.val γ).phase a b c d e =
    (Φ.val (pentachoron (edges (twist γ) a b c d e))).phase 0 1 2 3 4 := by
  refine (congrArg (fun x => x.phase 0 1 2 3 4)
    (val_comp_eq (Φ := Φ) (γ := γ) ![a, b, c, d, e])).trans ?_
  refine congrArg (fun γ => (Φ.val γ).phase 0 1 2 3 4) (funext fun i => funext fun j => ?_)
  unfold edges
  have h := twist_symm h h' a
  generalize twist γ = t at h ⊢
  fin_cases i <;> fin_cases j <;> first
    | exact (h _).1.symm | exact (h _).2.1.symm | exact (h _).2.2.1.symm | rfl
    | exact (h _).2.2.2 _

end Symmetric

/-! ### Changes that keep the class -/

theorem stack_boundary_translate {ι : Type} (p : ι → ZMod 2) (x : Supersimplex ι)
    (s : ι → ι → ZMod 2) :
    stack (translate p x) (boundary (translate p x).parity s) rfl =
      translate p (stack x (boundary x.parity s) rfl) :=
  (stack_congr (x := translate p x) (boundary_translate p x.parity s) rfl).trans
    (stack_translate p x (boundary x.parity s) rfl)

/-- The stack with the coboundary of a constant cochain of degree one. -/
noncomputable def addConst (c : ZMod 2) : NaturalCocycle where
  val γ := stack (Φ.val γ) (boundary (Φ.val γ).parity fun _ _ => c) rfl
  parity_eq := Φ.parity_eq
  val_comp φ γ := by
    simp only [val_comp]
    rfl
  val_translate p γ := by
    simp only [val_translate]
    exact stack_boundary_translate p (Φ.val γ) _

theorem cls_addConst (c : ZMod 2) : (Φ.addConst c).cls X = Φ.cls X := by
  refine (mk_eq_mk ![Φ.map X] (fun w x => stack (x 0) (boundary (x 0).parity
    fun i _ => if w i = 0 then 0 else c) rfl) (fun φ w x => rfl)
    (fun p w x => stack_boundary_translate p (x 0) _) (fun p => (stack_boundary_zero _).symm)
    fun p => rfl).symm

/-- Natural cocycles without Majorana and fermion layers have the same class if their phases differ
by a coboundary. -/
theorem cls_eq_of_phase {Φ Ψ : NaturalCocycle} (g : ZMod 2 → ZMod 2 → ZMod 2 → Additive ℂˣ)
    (h : ∀ {n : ℕ} {γ : Fin (n + 1) → Fin (n + 1) → ZMod 2}, (∀ i, γ i i = 0) →
      (∀ i j, γ i j = γ j i) → Φ.val γ =
        rephase (fun a b c d => (natural g (twist γ) a b c d).toMul) (Ψ.val γ)) :
    Φ.cls X = Ψ.cls X := by
  refine mk_eq_mk ![Ψ.map X] (fun w x => rephase (fun i j k l => if w i = 0 then
    (natural g (twist (x 0).parity) i j k l).toMul else 1) (x 0)) (fun φ w x => rfl)
    (fun p w x => ?_) (fun p => ?_) fun p => ?_
  · exact congrArg (fun t => rephase (fun i j k l => if w i = 0 then
      (natural g t i j k l).toMul else 1) (translate p (x 0))) (twist_add (x 0).parity p)
  · refine (h (symmetrise_self _) (symmetrise_symm _)).trans ?_
    exact congrArg (fun γ => rephase (fun a b c d => (natural g (twist γ) a b c d).toMul)
      (Ψ.val (symmetrise (universalParity p.1)))) (Ψ.parity_eq _).symm
  · exact (rephase_one _).symm

end NaturalCocycle

end FurtherProofs.EmergentFermions
