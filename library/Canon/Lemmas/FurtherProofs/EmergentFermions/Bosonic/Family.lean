import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.PointClasses

/-!
# Families of supercohomology cocycles over a classifying space

For a finite supergroup `(G, 1)` fermion parity acts trivially on `BG`.  A supercohomology class of
`BG` is given by supercohomology cocycles for all sets of vertices with a symmetric trivialisation
of a twist and a function from the vertices to `G`, natural in all maps of vertices.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat StatementNotions
  Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- A symmetric function of pairs of vertices that vanishes on the diagonal, as a trivialisation of
a twist. -/
@[ext]
structure Pairing (ι : Type) where
  /-- The value of a pair. -/
  val : ι → ι → ZMod 2
  /-- The value on the diagonal. -/
  self (i : ι) : val i i = 0
  /-- The function is symmetric. -/
  symm (i j : ι) : val i j = val j i

namespace Pairing

variable {ι κ : Type}

/-- The pullback along a map of vertices. -/
def comp (γ : Pairing ι) (φ : κ → ι) : Pairing κ where
  val i j := γ.val (φ i) (φ j)
  self i := γ.self (φ i)
  symm i j := γ.symm (φ i) (φ j)

/-- The translate by a coboundary. -/
def shift (γ : Pairing ι) (p : ι → ZMod 2) : Pairing ι where
  val i j := γ.val i j + (p i + p j)
  self i := by rw [γ.self, CharTwo.add_self_eq_zero, add_zero]
  symm i j := by rw [γ.symm, add_comm (p i)]

/-- The trivialisation of a simplex of the universal space. -/
def universal {n : SimplexCategoryᵒᵖ}
    (z : (homotopyFixedPoints.universalSpace BZTwo.{0}.X).obj n) :
    Pairing (Fin (n.unop.len + 1)) where
  val := symmetrise (universalParity z)
  self := symmetrise_self z
  symm := symmetrise_symm _

theorem universal_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (z : (homotopyFixedPoints.universalSpace BZTwo.{0}.X).obj m) :
    universal ((homotopyFixedPoints.universalSpace BZTwo.{0}.X).map θ z) =
      (universal z).comp θ.unop.toOrderHom := by
  refine Pairing.ext (funext fun i => funext fun j => ?_)
  refine (universalParity_map θ z _ _).trans ?_
  exact congrArg₂ (universalParity z) θ.unop.toOrderHom.monotone.map_min
    θ.unop.toOrderHom.monotone.map_max

theorem universal_mul {n : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj n)
    (w : (homotopyFixedPoints.universalSpace BZTwo.{0}.X).obj n) :
    universal (fun k => mulApp BZTwo.X z (w k)) = (universal w).shift (potential z) := by
  refine Pairing.ext (funext fun i => funext fun j => ?_)
  exact (universalParity_mul z w _ _).trans (symmetrise_add (universalParity w) _ i j)

end Pairing

/-- A supercohomology cocycle for every set of vertices with a symmetric trivialisation of a twist
and a function from the vertices to `V`, natural in all maps of vertices. -/
@[ext]
structure Family (V : Type) where
  /-- The cocycle. -/
  val {ι : Type} (γ : Pairing ι) (v : ι → V) : Supersimplex ι
  /-- Its trivialisation of the twist. -/
  parity_eq {ι : Type} (γ : Pairing ι) (v : ι → V) : (val γ v).parity = γ.val
  /-- Maps of vertices pull the cocycles back. -/
  val_comp {ι κ : Type} (φ : κ → ι) (γ : Pairing ι) (v : ι → V) :
    val (γ.comp φ) (v ∘ φ) = pullback φ (val γ v)
  /-- The layers depend on the twist alone. -/
  val_shift {ι : Type} (p : ι → ZMod 2) (γ : Pairing ι) (v : ι → V) :
    val (γ.shift p) v = translate p (val γ v)

namespace Family

variable {V W : Type}

/-- The family of functions to another set. -/
def comap (a : W → V) (Φ : Family V) : Family W where
  val γ v := Φ.val γ (a ∘ v)
  parity_eq γ v := Φ.parity_eq γ (a ∘ v)
  val_comp φ γ v := Φ.val_comp φ γ (a ∘ v)
  val_shift p γ v := Φ.val_shift p γ (a ∘ v)

variable {S : FiniteSupergroup.{0}} (hS : S.parity = 1)

/-- Right translations of the group preserve the family. -/
def IsInvariant (Φ : Family S.carrier) : Prop := ∀ g, Φ.comap (· * g) = Φ

theorem IsInvariant.val_mul {Φ : Family S.carrier} (h : Φ.IsInvariant) {ι : Type}
    (γ : Pairing ι) (v : ι → S.carrier) (g : S.carrier) :
    Φ.val γ (fun i => v i * g) = Φ.val γ v :=
  congrArg (fun Ψ : Family S.carrier => Ψ.val γ v) (h g)

include hS in
theorem vertexElement_smul_eq {n : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj n)
    (σ : (classifyingSuperspace S).X.obj n) (i : Fin (n.unop.len + 1)) :
    vertexElement (θ := parityInvolution S) (smulApp BZTwo.X (classifyingSuperspace S).X z σ) i =
      vertexElement (θ := parityInvolution S) σ i := by
  refine (vertexElement_smul (θ := parityInvolution S) (ε := S.parity) rfl z σ i).trans ?_
  rw [hS, ite_self, one_mul]

/-- The map of superspaces up to coherent homotopy of an invariant family. -/
noncomputable def map {Φ : Family S.carrier} (h : Φ.IsInvariant) :
    (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋0⦌ :=
  ⟨{ app := fun _ _ => ↾fun p => Φ.val (.universal p.1)
       (vertexElement (θ := parityInvolution S) p.2)
     naturality := fun {c d} θ _ => by
      ext p
      refine Eq.trans ?_ (Φ.val_comp θ.unop.toOrderHom (.universal p.1)
        (vertexElement (θ := parityInvolution S) p.2))
      refine Eq.trans ?_ (h.val_mul _ _
        (vertexElement (θ := parityInvolution S) p.2 (θ.unop.toOrderHom 0))⁻¹)
      exact congrArg₂ Φ.val (Pairing.universal_map θ p.1)
        (funext (vertexElement_map (θ := parityInvolution S) θ p.2)) },
    fun c _ z p => by
      refine Eq.trans ?_ (Φ.val_shift (potential z) (.universal p.1) _)
      exact congrArg₂ Φ.val (Pairing.universal_mul z p.1)
        (funext (vertexElement_smul_eq hS z p.2))⟩

/-- The class of an invariant family. -/
noncomputable def cls {Φ : Family S.carrier} (h : Φ.IsInvariant) :
    supercohomologyFour.obj (op (classifyingSuperspace S)) :=
  SSet.π₀.mk (map hS h)

theorem cls_congr {Φ Ψ : Family S.carrier} (e : Φ = Ψ) (hΦ : Φ.IsInvariant)
    (hΨ : Ψ.IsInvariant) : cls hS hΦ = cls hS hΨ := by
  subst e
  rfl

/-- Families that an invariant family over `G × {0, 1}` joins have the same class. -/
theorem cls_eq (X : Family (S.carrier × Fin 2))
    (hX : ∀ g, X.comap (fun v => (v.1 * g, v.2)) = X) {Φ Ψ : Family S.carrier}
    (hΦ : Φ.IsInvariant) (hΨ : Ψ.IsInvariant) (h0 : X.comap (·, 0) = Φ) (h1 : X.comap (·, 1) = Ψ) :
    cls hS hΦ = cls hS hΨ := by
  subst h0 h1
  let v {n : SimplexCategoryᵒᵖ} (σ : (classifyingSuperspace S).X.obj n) :=
    vertexElement (θ := parityInvolution S) σ
  let e : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋1⦌ :=
    ⟨{ app := fun c b => ↾fun p => X.val (.universal p.1) fun i => (v p.2 i, b.unop.toOrderHom i)
       naturality := fun {c d} θ b => by
        ext p
        refine Eq.trans ?_ (X.val_comp θ.unop.toOrderHom (.universal p.1)
          fun i => (v p.2 i, b.unop.toOrderHom i))
        refine Eq.trans ?_ (congrArg (fun Y : Family (S.carrier × Fin 2) => Y.val _ _)
          (hX (v p.2 (θ.unop.toOrderHom 0))⁻¹))
        exact congrArg₂ X.val (Pairing.universal_map θ p.1) (funext fun i =>
          Prod.ext (vertexElement_map (θ := parityInvolution S) θ p.2 i) rfl) },
      fun c b z p => by
        refine Eq.trans ?_ (X.val_shift (potential z) (.universal p.1) _)
        exact congrArg₂ X.val (Pairing.universal_mul z p.1)
          (funext fun i => Prod.ext (vertexElement_smul_eq hS z p.2 i) rfl)⟩
  refine SSet.π₀.sound ⟨e, ?_, ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg (X.val _) (funext fun i => Prod.ext rfl
      (congrArg (Fin.succAbove (1 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0)))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg (X.val _) (funext fun i => Prod.ext rfl
      (congrArg (Fin.succAbove (0 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0)))

end Family

end FurtherProofs.EmergentFermions
