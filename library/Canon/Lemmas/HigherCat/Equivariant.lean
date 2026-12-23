/-
Pointwise laws of simplicial monoids, groups and their actions; freeness and contraction of
the universal space.
-/
import Canon.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.DiscreteAction
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Lemmas on simplicial monoids acting on simplicial sets

The laws of a monoid object, a group object and a module object of the category of simplicial
sets, read on the simplices of a fixed dimension through `HigherCat.mulApp`, `HigherCat.oneApp`
and `HigherCat.smulApp`; the action on the universal space is free, and the universal space
contracts simplicially onto its unit vertex. The underlying point of a homotopy fixed point is
joined by an edge to its translates; for a discrete group acting on a set the underlying points
are the fixed points, and for the trivial group the underlying point map is an isomorphism.
Equivariant maps out of the monoid acting on itself are given by their value at the unit.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

open homotopyFixedPoints (universalSpace)

section Operators

variable (G : SSet.{u})

/-- A face of a simplex of the universal space omits one entry and takes the corresponding
face of the others. -/
theorem universalSpace_δ_apply {q : ℕ} (i : Fin (q + 2)) (x : (universalSpace G) _⦋q + 1⦌)
    (j : Fin (q + 1)) :
    (universalSpace G).δ i x j = G.δ i (x (i.succAbove j)) :=
  rfl

end Operators

section Monoid

variable (G : SSet.{u}) [MonObj G]

/-- Associativity of the product of simplices of a simplicial monoid. -/
theorem mulApp_assoc {n : SimplexCategoryᵒᵖ} (a b c : G.obj n) :
    mulApp G (mulApp G a b) c = mulApp G a (mulApp G b c) :=
  congrArg (fun f => f.app n ((a, b), c)) (MonObj.mul_assoc G)

/-- The unit simplex is a left unit for the product of simplices. -/
theorem oneApp_mulApp {n : SimplexCategoryᵒᵖ} (a : G.obj n) :
    mulApp G (oneApp G n) a = a :=
  congrArg (fun f => f.app n (PUnit.unit, a)) (MonObj.one_mul G)

/-- The unit simplex is a right unit for the product of simplices. -/
theorem mulApp_oneApp {n : SimplexCategoryᵒᵖ} (a : G.obj n) :
    mulApp G a (oneApp G n) = a :=
  congrArg (fun f => f.app n (a, PUnit.unit)) (MonObj.mul_one G)

/-- Simplicial operators preserve the unit simplices. -/
theorem map_oneApp {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    G.map θ (oneApp G n) = oneApp G m :=
  (congrArg (fun f => f PUnit.unit) ((MonObj.one (X := G)).naturality θ)).symm

variable (P : SSet.{u}) [ModObj G P]

/-- The unit simplex acts trivially. -/
theorem oneApp_smulApp {n : SimplexCategoryᵒᵖ} (p : P.obj n) :
    smulApp G P (oneApp G n) p = p :=
  congrArg (fun f => f.app n (PUnit.unit, p)) (ModObj.one_smul (M := G) P)

/-- A product of simplices acts as the composite of the two actions. -/
theorem mulApp_smulApp {n : SimplexCategoryᵒᵖ} (a b : G.obj n) (p : P.obj n) :
    smulApp G P (mulApp G a b) p = smulApp G P a (smulApp G P b p) :=
  congrArg (fun f => f.app n ((a, b), p)) (ModObj.mul_smul (M := G) P)

/-- Simplicial operators are compatible with the action. -/
theorem map_smulApp {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (a : G.obj n) (p : P.obj n) :
    P.map θ (smulApp G P a p) = smulApp G P (G.map θ a) (P.map θ p) :=
  (congrArg (fun f => f (a, p)) ((ModObj.smul (M := G) (X := P)).naturality θ)).symm

/-- The action on the universal space multiplies every entry on the left. -/
theorem smulApp_universalSpace_apply {n : SimplexCategoryᵒᵖ} (g : G.obj n)
    (x : (universalSpace G).obj n) (i : Fin (n.unop.len + 1)) :
    smulApp G (universalSpace G) g x i = mulApp G g (x i) :=
  rfl

end Monoid

section Group

variable (G : SSet.{u}) [GrpObj G]

/-- The inverse of a simplex of a simplicial group. -/
def invApp {n : SimplexCategoryᵒᵖ} (g : G.obj n) : G.obj n :=
  (GrpObj.inv (X := G)).app n g

/-- The inverse simplex is a left inverse. -/
theorem invApp_mulApp {n : SimplexCategoryᵒᵖ} (g : G.obj n) :
    mulApp G (invApp G g) g = oneApp G n :=
  congrArg (fun f => f.app n g) (GrpObj.left_inv G)

/-- The inverse simplex is a right inverse. -/
theorem mulApp_invApp {n : SimplexCategoryᵒᵖ} (g : G.obj n) :
    mulApp G g (invApp G g) = oneApp G n :=
  congrArg (fun f => f.app n g) (GrpObj.right_inv G)

/-- Right cancellation in the simplices of a simplicial group. -/
theorem mulApp_right_cancel {n : SimplexCategoryᵒᵖ} {a b c : G.obj n}
    (h : mulApp G a c = mulApp G b c) : a = b := by
  have h' := congrArg (fun x => mulApp G x (invApp G c)) h
  simpa only [mulApp_assoc, mulApp_invApp, mulApp_oneApp] using h'

/-- Left cancellation in the simplices of a simplicial group. -/
theorem mulApp_left_cancel {n : SimplexCategoryᵒᵖ} {a b c : G.obj n}
    (h : mulApp G c a = mulApp G c b) : a = b := by
  have h' := congrArg (fun x => mulApp G (invApp G c) x) h
  simpa only [← mulApp_assoc, invApp_mulApp, oneApp_mulApp] using h'

/-- Simplicial operators preserve the inverses of simplices. -/
theorem map_invApp {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (g : G.obj n) :
    G.map θ (invApp G g) = invApp G (G.map θ g) :=
  (congrArg (fun f => f g) ((GrpObj.inv (X := G)).naturality θ)).symm

/-- The inverse of the unit simplex is the unit simplex. -/
theorem invApp_oneApp (n : SimplexCategoryᵒᵖ) : invApp G (oneApp G n) = oneApp G n :=
  mulApp_left_cancel G ((mulApp_invApp G _).trans (mulApp_oneApp G _).symm)

/-- The inverse of a product of simplices is the product of the inverses in the other order. -/
theorem invApp_mulApp_rev {n : SimplexCategoryᵒᵖ} (a b : G.obj n) :
    invApp G (mulApp G a b) = mulApp G (invApp G b) (invApp G a) := by
  apply mulApp_left_cancel G (c := mulApp G a b)
  rw [mulApp_invApp, mulApp_assoc, ← mulApp_assoc G b, mulApp_invApp, oneApp_mulApp,
    mulApp_invApp]

/-- The action of a simplicial group on its universal space is free: a simplex of the group
fixing a simplex of the universal space is the unit simplex. -/
theorem universalSpace_free {n : SimplexCategoryᵒᵖ} (g : G.obj n) (x : (universalSpace G).obj n)
    (h : smulApp G (universalSpace G) g x = x) : g = oneApp G n := by
  have h0 := congrFun h 0
  rw [smulApp_universalSpace_apply] at h0
  exact mulApp_right_cancel G (h0.trans (oneApp_mulApp G (x 0)).symm)

end Group

section Contraction

variable (G : SSet.{u}) [MonObj G]

/-- The contraction of the universal space of a simplicial monoid onto its unit vertex: an
entry is kept where the simplex of the interval takes the value zero and is replaced by the
unit simplex where it takes the value one. -/
def universalSpaceContraction : universalSpace G ⊗ (Δ[1] : SSet.{u}) ⟶ universalSpace G where
  app n := ↾fun x i => if SSet.stdSimplex.asOrderHom x.2 i = 0 then x.1 i else oneApp G n
  naturality n m θ := by
    ext x
    funext i
    change (if SSet.stdSimplex.asOrderHom x.2 (θ.unop.toOrderHom i) = 0
        then G.map θ (x.1 (θ.unop.toOrderHom i)) else oneApp G m) =
      G.map θ (if SSet.stdSimplex.asOrderHom x.2 (θ.unop.toOrderHom i) = 0
        then x.1 (θ.unop.toOrderHom i) else oneApp G n)
    split_ifs
    · rfl
    · exact (map_oneApp G θ).symm

/-- The unit vertex of the universal space of a simplicial monoid. -/
def universalSpaceUnit : (universalSpace G) _⦋0⦌ :=
  fun _ => oneApp G _

theorem universalSpaceContraction_ι₀ :
    SSet.ι₀ ≫ universalSpaceContraction G = 𝟙 (universalSpace G) := by
  ext n x
  funext i
  rfl

theorem universalSpaceContraction_ι₁ :
    SSet.ι₁ ≫ universalSpaceContraction G = SSet.const (universalSpaceUnit G) := by
  ext n x
  funext i
  exact (map_oneApp G _).symm

/-- The universal space of a simplicial monoid contracts simplicially onto its unit vertex. -/
noncomputable def universalSpaceHomotopy :
    SSet.Homotopy (𝟙 (universalSpace G)) (SSet.const (universalSpaceUnit G)) where
  h := universalSpaceContraction G
  h₀ := universalSpaceContraction_ι₀ G
  h₁ := universalSpaceContraction_ι₁ G
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end Contraction

section Maps

variable (G P Y : SSet.{u}) [MonObj G] [ModObj G P] [ModObj G Y]

theorem isModHom_iff_smulApp (f : P ⟶ Y) :
    IsModHom G f ↔ ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (p : P.obj c),
      f.app c (smulApp G P g p) = smulApp G Y g (f.app c p) := by
  constructor
  · intro h c g p
    exact congrArg (fun φ => φ.app c (g, p)) h.smul_hom
  · intro h
    refine ⟨?_⟩
    ext c x
    exact h c x.1 x.2

theorem ofNatTrans_mem_equivariantHom_iff (f : P ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    (Functor.HomObj.ofNatTrans f : ((ihom P).obj Y).obj n) ∈ (equivariantHom G P Y).obj n ↔
      IsModHom G f := by
  rw [isModHom_iff_smulApp]
  constructor
  · intro h c g p
    exact h c (c.unop.const n.unop 0).op g p
  · intro h c b g p
    exact h c g p

/-- The simplex of the internal hom attached to a map from a product with a standard simplex. -/
def ihomSimplex {n : ℕ} (φ : P ⊗ (Δ[n] : SSet.{u}) ⟶ Y) : ((ihom P).obj Y).obj (op ⦋n⦌) :=
  SSet.yonedaEquiv ((FunctorToTypes.functorHomEquiv P Δ[n] Y).symm φ)

theorem ihomSimplex_app {n : ℕ} (φ : P ⊗ (Δ[n] : SSet.{u}) ⟶ Y) (c : SimplexCategoryᵒᵖ)
    (b : op ⦋n⦌ ⟶ c) (p : P.obj c) :
    (ihomSimplex P Y φ).app c b p = φ.app c (p, SSet.stdSimplex.objEquiv.symm b.unop) := by
  have h : (Δ[n] : SSet.{u}).map b (SSet.yonedaEquiv (𝟙 _)) =
      SSet.stdSimplex.objEquiv.symm b.unop := by
    rw [SSet.stdSimplex.map_apply]
    congr 1
    exact Category.comp_id _
  rw [← h]
  rfl

theorem ihomSimplex_mem_equivariantHom_iff {n : ℕ} (φ : P ⊗ (Δ[n] : SSet.{u}) ⟶ Y) :
    ihomSimplex P Y φ ∈ (equivariantHom G P Y).obj (op ⦋n⦌) ↔
      (α_ G P Δ[n]).inv ≫ (ModObj.smul (M := G) (X := P)) ▷ Δ[n] ≫ φ =
        G ◁ φ ≫ ModObj.smul (M := G) (X := Y) := by
  constructor
  · intro h
    ext c x
    have := h c (SSet.stdSimplex.objEquiv x.2.2).op x.1 x.2.1
    rw [ihomSimplex_app, ihomSimplex_app] at this
    exact this
  · intro h c b g p
    rw [ihomSimplex_app, ihomSimplex_app]
    exact congrArg (fun ψ => ψ.app c (g, p, SSet.stdSimplex.objEquiv.symm b.unop)) h

end Maps

section Discrete

variable (S : Type u)

variable (G : SSet.{u})

/-- The edge of the universal space joining two vertices. -/
def universalSpaceEdge (x y : (universalSpace G).obj (op ⦋0⦌)) :
    (universalSpace G).obj (op ⦋1⦌) :=
  fun i => G.map (⦋1⦌.const ⦋0⦌ 0).op (if i = 0 then x 0 else y 0)

theorem universalSpaceEdge_zero (x y : (universalSpace G).obj (op ⦋0⦌)) :
    (universalSpace G).map (⦋0⦌.const ⦋1⦌ 0).op (universalSpaceEdge G x y) = x := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  change G.map (⦋0⦌.const ⦋1⦌ 0).op (G.map (⦋1⦌.const ⦋0⦌ 0).op (x 0)) = x 0
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  simp

theorem universalSpaceEdge_one (x y : (universalSpace G).obj (op ⦋0⦌)) :
    (universalSpace G).map (⦋0⦌.const ⦋1⦌ 1).op (universalSpaceEdge G x y) = y := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  change G.map (⦋0⦌.const ⦋1⦌ 1).op (G.map (⦋1⦌.const ⦋0⦌ 0).op (y 0)) = y 0
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  simp

/-- A simplex of the internal hom from a universal space to a constant simplicial set is
constant. -/
theorem ihom_universalSpace_discreteSSet_app_eq {n : SimplexCategoryᵒᵖ}
    (a : ((ihom (universalSpace G)).obj (discreteSSet S)).obj n) (c : SimplexCategoryᵒᵖ)
    (b : n ⟶ c) (x y : (universalSpace G).obj c) :
    discreteSSet.toPoint (a.app c b x) = discreteSSet.toPoint (a.app c b y) := by
  let θ : c ⟶ op ⦋0⦌ := (⦋0⦌.const c.unop 0).op
  let x0 := (universalSpace G).map θ x
  let y0 := (universalSpace G).map θ y
  let e := universalSpaceEdge G x0 y0
  let σ : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋1⦌ := (⦋1⦌.const ⦋0⦌ 0).op
  have hσ : ∀ i : Fin 2, σ ≫ (⦋0⦌.const ⦋1⦌ i).op = 𝟙 _ := by
    intro i
    rw [← op_comp, SimplexCategory.const_comp]
    simp
  have h0 := ihom_discreteSSet_app_map S a ((b ≫ θ) ≫ σ) (⦋0⦌.const ⦋1⦌ 0).op e
  have h1 := ihom_discreteSSet_app_map S a ((b ≫ θ) ≫ σ) (⦋0⦌.const ⦋1⦌ 1).op e
  rw [Category.assoc, hσ, Category.comp_id, universalSpaceEdge_zero] at h0
  rw [Category.assoc, hσ, Category.comp_id, universalSpaceEdge_one] at h1
  rw [← ihom_discreteSSet_app_map S a b θ x, ← ihom_discreteSSet_app_map S a b θ y]
  exact h0.trans h1.symm

end Discrete

section DiscreteMonoid

variable (M S T : Type u) [Monoid M] [MulAction M S] [MulAction M T]

/-- A map of discrete sets with an action of a discrete monoid is a map of module objects
exactly when it commutes with the action. -/
theorem isModHom_discreteSSetMap_iff (f : S → T) :
    IsModHom (discreteSSet M) (discreteSSetMap f) ↔ ∀ (m : M) (s : S), f (m • s) = m • f s := by
  rw [isModHom_iff_smulApp]
  constructor
  · intro h m s
    exact h (op ⦋0⦌) (discreteSSet.ofPoint _ m) (discreteSSet.ofPoint _ s)
  · intro h c g p
    exact h (discreteSSet.toPoint g) (discreteSSet.toPoint p)

end DiscreteMonoid

section DiscreteGroup

variable (Γ S T : Type u) [Group Γ] [MulAction Γ S] [MulAction Γ T]

/-- The action of a constant simplicial group on a constant simplicial set is the action of the
group. -/
theorem smulApp_discreteSSet {n : SimplexCategoryᵒᵖ} (g : (discreteSSet Γ).obj n)
    (s : (discreteSSet S).obj n) :
    discreteSSet.toPoint (smulApp (discreteSSet Γ) (discreteSSet S) g s) =
      discreteSSet.toPoint g • discreteSSet.toPoint s :=
  rfl

/-- A simplex of the mapping space from the universal space of a discrete group to a discrete
set with an action underlies a simplex of the homotopy fixed points exactly when it is constant
at a fixed point. -/
theorem exists_homotopyFixedPoints_discreteSSet_iff {n : SimplexCategoryᵒᵖ}
    (a : ((ihom (universalSpace (discreteSSet Γ))).obj (discreteSSet S)).obj n) :
    (∃ x : (homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)).obj n, x.1 = a) ↔
      ∃ s ∈ MulAction.fixedPoints Γ S, ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
        (x : (universalSpace (discreteSSet Γ)).obj c), discreteSSet.toPoint (a.app c b x) = s := by
  rw [show (∃ x : (homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)).obj n, x.1 = a) ↔
      a ∈ (equivariantHom (discreteSSet Γ) (universalSpace (discreteSSet Γ))
        (discreteSSet S)).obj n from ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩]
  constructor
  · intro h
    let x0 : (universalSpace (discreteSSet Γ)).obj n := fun _ => oneApp _ n
    refine ⟨discreteSSet.toPoint (a.app n (𝟙 n) x0), ?_, ?_⟩
    · intro γ
      have h1 := congrArg discreteSSet.toPoint (h n (𝟙 n) (discreteSSet.ofPoint n γ) x0)
      rw [smulApp_discreteSSet] at h1
      exact h1.symm.trans (ihom_universalSpace_discreteSSet_app_eq S (discreteSSet Γ) a n (𝟙 n) _ _)
    · intro c b x
      rw [← ihom_discreteSSet_app_map S a (𝟙 n) b x0, Category.id_comp]
      exact ihom_universalSpace_discreteSSet_app_eq S (discreteSSet Γ) a c b _ _
  · rintro ⟨s, hs, ha⟩ c b g p
    have : discreteSSet.toPoint (a.app c b (smulApp _ _ g p)) =
        discreteSSet.toPoint (smulApp (discreteSSet Γ) (discreteSSet S) g (a.app c b p)) := by
      rw [smulApp_discreteSSet, ha, ha]
      exact (hs _).symm
    exact this

/-- The homotopy fixed points of a discrete set with an action of a discrete group have a
simplex in a given dimension exactly when the action has a fixed point. -/
theorem nonempty_homotopyFixedPoints_discreteSSet_iff (n : SimplexCategoryᵒᵖ) :
    Nonempty ((homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)).obj n) ↔
      (MulAction.fixedPoints Γ S).Nonempty := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨s, hs, -⟩ := (exists_homotopyFixedPoints_discreteSSet_iff Γ S x.1).1 ⟨x, rfl⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, -⟩ := (exists_homotopyFixedPoints_discreteSSet_iff Γ S (ihomConst S _ n s)).2
      ⟨s, hs, fun c b x => ihomConst_app S _ n s c b x⟩
    exact ⟨x⟩

end DiscreteGroup

section PermBool

/-- No simplex of the universal space of the group of permutations of the booleans is fixed by
the transposition. -/
theorem swap_smulApp_universalSpace_ne (n : SimplexCategoryᵒᵖ)
    (x : (universalSpace (discreteSSet (Equiv.Perm Bool))).obj n) :
    smulApp (discreteSSet (Equiv.Perm Bool)) (universalSpace (discreteSSet (Equiv.Perm Bool)))
      (discreteSSet.ofPoint n (Equiv.swap true false)) x ≠ x := by
  intro h
  have h1 : Equiv.swap true false = (1 : Equiv.Perm Bool) :=
    universalSpace_free (discreteSSet (Equiv.Perm Bool)) _ x h
  exact absurd (congrArg (fun σ : Equiv.Perm Bool => σ true) h1) (by decide)

end PermBool

section Cardinality

/-- The number of simplices of a given dimension of the universal space of a discrete set. -/
theorem natCard_universalSpace_discreteSSet (Γ : Type u) (n : SimplexCategoryᵒᵖ) :
    Nat.card ((universalSpace (discreteSSet Γ)).obj n) = Nat.card Γ ^ (n.unop.len + 1) := by
  change Nat.card (Fin (n.unop.len + 1) → Γ) = _
  rw [Nat.card_fun, Nat.card_fin]

end Cardinality

section WeakContraction

variable (G : SSet.{u}) [MonObj G]

/-- The universal space of a simplicial monoid is weakly contractible. -/
theorem isWeakEquivalence_toUnit_universalSpace :
    IsWeakEquivalence (toUnit (universalSpace G)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (SSet.const (universalSpaceUnit G)) ?_ ?_
  · exact (HomotopyClass.mk_eq_of_homotopy (universalSpaceHomotopy G)).symm
  · exact congrArg HomotopyClass.mk (toUnit_unique _ _)

end WeakContraction

section Unit

variable (P Y : SSet.{u})

/-- The universal space of the trivial simplicial group is a point. -/
theorem isIso_toUnit_universalSpace_tensorUnit :
    IsIso (toUnit (universalSpace (𝟙_ SSet.{u}))) := by
  refine ⟨⟨SSet.const fun _ => PUnit.unit, ?_, toUnit_unique _ _⟩⟩
  ext n x
  funext i
  rfl

/-- Every simplex of the internal hom is equivariant for the trivial monoid. -/
theorem equivariantHom_tensorUnit : equivariantHom (𝟙_ SSet.{u}) P Y = ⊤ := by
  ext n a
  refine ⟨fun _ => trivial, fun _ c b g p => ?_⟩
  rfl

end Unit

section Vertices

variable (G : SSet.{u}) [GrpObj G]

/-- The simplices of a simplicial group act simply transitively on the families with one entry,
and in particular on the vertices of the universal space. -/
theorem universalSpace_vertex_transitive (x y : (universalSpace G) _⦋0⦌) :
    ∃! g : G _⦋0⦌, smulApp G (universalSpace G) g x = y := by
  refine ⟨mulApp G (y 0) (invApp G (x 0)), ?_, ?_⟩
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [smulApp_universalSpace_apply, mulApp_assoc, invApp_mulApp, mulApp_oneApp]
  · intro g hg
    have h0 := congrFun hg 0
    rw [smulApp_universalSpace_apply] at h0
    rw [← h0, mulApp_assoc, mulApp_invApp, mulApp_oneApp]

end Vertices

section Fixed

variable (G Y : SSet.{u}) [GrpObj G] [ModObj G Y]

/-- The identity of the universal space is a homotopy fixed point of the universal space. -/
theorem exists_homotopyFixedPoints_universalSpace_eq_id (n : SimplexCategoryᵒᵖ) :
    ∃ x : (homotopyFixedPoints G (universalSpace G)).obj n,
      x.1 = Functor.HomObj.ofNatTrans (𝟙 (universalSpace G)) :=
  ⟨⟨_, (ofNatTrans_mem_equivariantHom_iff G _ _ _ n).2 inferInstance⟩, rfl⟩

/-- A vertex all of whose degeneracies are fixed by the simplices of the group gives the
constant homotopy fixed point. -/
theorem exists_homotopyFixedPoints_eq_const (y : Y _⦋0⦌)
    (hy : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
      smulApp G Y g (Y.map (c.unop.const ⦋0⦌ 0).op y) = Y.map (c.unop.const ⦋0⦌ 0).op y)
    (n : SimplexCategoryᵒᵖ) :
    ∃ x : (homotopyFixedPoints G Y).obj n, x.1 = Functor.HomObj.ofNatTrans (SSet.const y) :=
  ⟨⟨_, fun c _ g _ => (hy c g).symm⟩, rfl⟩

end Fixed

section Forget

/-- A simplex of the internal hom is compatible with the simplicial operators. -/
theorem ihom_app_map {P Y : SSet.{u}} {n : SimplexCategoryᵒᵖ} (a : ((ihom P).obj Y).obj n)
    {c d : SimplexCategoryᵒᵖ} (b : n ⟶ c) (θ : c ⟶ d) (x : P.obj c) :
    a.app d (b ≫ θ) (P.map θ x) = Y.map θ (a.app c b x) :=
  congrArg (fun f => f x) (a.naturality θ b)

/-- The value of a simplex of the internal hom along a simplicial operator, on the image of a
simplex under that operator. -/
theorem ihom_app_map_id {P Y : SSet.{u}} {n : SimplexCategoryᵒᵖ} (a : ((ihom P).obj Y).obj n)
    {d : SimplexCategoryᵒᵖ} (θ : n ⟶ d) (x : P.obj n) :
    a.app d θ (P.map θ x) = Y.map θ (a.app n (𝟙 n) x) :=
  (congrArg (fun b => a.app d b (P.map θ x)) (Category.id_comp θ).symm).trans
    (ihom_app_map a (𝟙 n) θ x)

theorem universalSpaceEdge_δ_one (G : SSet.{u}) (x y : (universalSpace G) _⦋0⦌) :
    (universalSpace G).δ 1 (universalSpaceEdge G x y) = x := by
  have e : SimplexCategory.δ (1 : Fin 2) = ⦋0⦌.const ⦋1⦌ 0 := by
    ext i
    fin_cases i
    rfl
  change (universalSpace G).map (SimplexCategory.δ 1).op _ = x
  rw [e]
  exact universalSpaceEdge_zero G x y

theorem universalSpaceEdge_δ_zero (G : SSet.{u}) (x y : (universalSpace G) _⦋0⦌) :
    (universalSpace G).δ 0 (universalSpaceEdge G x y) = y := by
  have e : SimplexCategory.δ (0 : Fin 2) = ⦋0⦌.const ⦋1⦌ 1 := by
    ext i
    fin_cases i
    rfl
  change (universalSpace G).map (SimplexCategory.δ 0).op _ = y
  rw [e]
  exact universalSpaceEdge_one G x y

variable (G Y : SSet.{u}) [GrpObj G] [ModObj G Y]

/-- The evaluation at a vertex of the universal space takes the value of a simplex of the
homotopy fixed points on the degenerate simplex on that vertex. -/
theorem homotopyFixedPoints.evalAt_app_apply (x : (universalSpace G) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (a : (homotopyFixedPoints G Y).obj n) :
    (homotopyFixedPoints.evalAt G Y x).app n a =
      a.1.app n (𝟙 n) fun _ => G.map (n.unop.const ⦋0⦌ 0).op (x 0) := by
  change a.1.app n (𝟙 n) ((universalSpace G).map (n.unop.const ⦋0⦌ 0).op x) = _
  congr 1

/-- The underlying simplex of a simplex of the homotopy fixed points is its value on the
family of unit simplices. -/
theorem homotopyFixedPoints.forget_app_apply (n : SimplexCategoryᵒᵖ)
    (a : (homotopyFixedPoints G Y).obj n) :
    (homotopyFixedPoints.forget G Y).app n a = a.1.app n (𝟙 n) fun _ => oneApp G n := by
  refine (homotopyFixedPoints.evalAt_app_apply G Y _ n a).trans ?_
  congr 1
  funext i
  exact map_oneApp G _

/-- The evaluation at the vertex of the universal space given by a vertex of the group is the
translate by that vertex of the underlying point. -/
theorem homotopyFixedPoints.evalAt_app_eq_smulApp_forget (x : (universalSpace G) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (a : (homotopyFixedPoints G Y).obj n) :
    (homotopyFixedPoints.evalAt G Y x).app n a =
      smulApp G Y (G.map (n.unop.const ⦋0⦌ 0).op (x 0))
        ((homotopyFixedPoints.forget G Y).app n a) := by
  rw [homotopyFixedPoints.evalAt_app_apply, homotopyFixedPoints.forget_app_apply,
    ← a.2 n (𝟙 n) (G.map (n.unop.const ⦋0⦌ 0).op (x 0)) fun _ => oneApp G n]
  congr 1
  funext i
  exact ((smulApp_universalSpace_apply G _ _ i).trans (mulApp_oneApp G _)).symm

/-- The underlying point of a constant homotopy fixed point is the degenerate simplex on its
value. -/
theorem homotopyFixedPoints.forget_app_of_eq_const (y : Y _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (a : (homotopyFixedPoints G Y).obj n)
    (ha : a.1 = Functor.HomObj.ofNatTrans (SSet.const y)) :
    (homotopyFixedPoints.forget G Y).app n a = Y.map (n.unop.const ⦋0⦌ 0).op y := by
  rw [homotopyFixedPoints.forget_app_apply, ha]
  rfl

/-- The underlying point of the identity of the universal space is the family of unit
simplices. -/
theorem homotopyFixedPoints.forget_app_of_eq_id (n : SimplexCategoryᵒᵖ)
    (a : (homotopyFixedPoints G (universalSpace G)).obj n)
    (ha : a.1 = Functor.HomObj.ofNatTrans (𝟙 (universalSpace G))) :
    (homotopyFixedPoints.forget G (universalSpace G)).app n a = fun _ => oneApp G n := by
  rw [homotopyFixedPoints.forget_app_apply, ha]
  rfl

/-- The underlying point of a homotopy fixed point is joined by an edge to each of its
translates by the vertices of the group. -/
theorem homotopyFixedPoints.exists_edge_forget_smulApp (a : (homotopyFixedPoints G Y) _⦋0⦌)
    (g : G _⦋0⦌) :
    ∃ e : Y _⦋1⦌, Y.δ 1 e = (homotopyFixedPoints.forget G Y).app _ a ∧
      Y.δ 0 e = smulApp G Y g ((homotopyFixedPoints.forget G Y).app _ a) := by
  let σ : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋1⦌ := (⦋1⦌.const ⦋0⦌ 0).op
  have hσ : ∀ i : Fin 2, σ ≫ (SimplexCategory.δ i).op = 𝟙 _ := by
    intro i
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  let x1 : (universalSpace G) _⦋0⦌ := fun _ => oneApp G _
  let xg : (universalSpace G) _⦋0⦌ := fun _ => g
  refine ⟨a.1.app (op ⦋1⦌) σ (universalSpaceEdge G x1 xg), ?_, ?_⟩
  · refine (ihom_app_map a.1 σ (SimplexCategory.δ 1).op _).symm.trans ?_
    rw [hσ]
    refine Eq.trans ?_ (homotopyFixedPoints.forget_app_apply G Y _ a).symm
    exact congrArg _ (universalSpaceEdge_δ_one G x1 xg)
  · refine (ihom_app_map a.1 σ (SimplexCategory.δ 0).op _).symm.trans ?_
    rw [hσ]
    have e : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    have hg : G.map (⦋0⦌.const ⦋0⦌ 0).op g = g := by
      rw [e, op_id, Functor.map_id_apply]
    have hx : (universalSpace G).map (⦋0⦌.const ⦋0⦌ 0).op xg = xg := by
      rw [e, op_id, Functor.map_id_apply]
    have h := homotopyFixedPoints.evalAt_app_eq_smulApp_forget G Y xg (op ⦋0⦌) a
    rw [show G.map ((unop (op ⦋0⦌)).const ⦋0⦌ 0).op (xg 0) = g from hg] at h
    refine Eq.trans ?_ h
    change _ = a.1.app _ (𝟙 _) ((universalSpace G).map (⦋0⦌.const ⦋0⦌ 0).op xg)
    rw [hx]
    exact congrArg _ (universalSpaceEdge_δ_zero G x1 xg)

end Forget

section ForgetDiscrete

variable (Γ S : Type u) [Group Γ] [MulAction Γ S]

/-- A simplex of the homotopy fixed points of a discrete set with an action of a discrete group
takes everywhere the value of its underlying point. -/
theorem homotopyFixedPoints.app_discreteSSet_eq_forget {n : SimplexCategoryᵒᵖ}
    (a : (homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)).obj n) (c : SimplexCategoryᵒᵖ)
    (b : n ⟶ c) (x : (universalSpace (discreteSSet Γ)).obj c) :
    discreteSSet.toPoint (a.1.app c b x) = discreteSSet.toPoint
      ((homotopyFixedPoints.forget (discreteSSet Γ) (discreteSSet S)).app n a) := by
  obtain ⟨s, -, hs⟩ := (exists_homotopyFixedPoints_discreteSSet_iff Γ S a.1).1 ⟨a, rfl⟩
  exact (hs c b x).trans ((congrArg discreteSSet.toPoint
    (homotopyFixedPoints.forget_app_apply _ _ n a)).trans (hs n (𝟙 n) _)).symm

/-- The underlying point of a homotopy fixed point of a discrete set with an action of a
discrete group is a fixed point. -/
theorem homotopyFixedPoints.forget_discreteSSet_mem_fixedPoints {n : SimplexCategoryᵒᵖ}
    (a : (homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)).obj n) :
    discreteSSet.toPoint ((homotopyFixedPoints.forget (discreteSSet Γ) (discreteSSet S)).app n a) ∈
      MulAction.fixedPoints Γ S := by
  obtain ⟨s, hs, h⟩ := (exists_homotopyFixedPoints_discreteSSet_iff Γ S a.1).1 ⟨a, rfl⟩
  have e := (congrArg discreteSSet.toPoint
    (homotopyFixedPoints.forget_app_apply _ _ n a)).trans (h n (𝟙 n) _)
  rw [e]
  exact hs

/-- A homotopy fixed point of a discrete set with an action of a discrete group is determined
by its underlying point. -/
theorem homotopyFixedPoints.forget_discreteSSet_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((homotopyFixedPoints.forget (discreteSSet Γ) (discreteSSet S)).app n) := by
  intro a a' h
  apply Subtype.ext
  apply Functor.HomObj.ext
  funext c b
  ext x
  exact (homotopyFixedPoints.app_discreteSSet_eq_forget Γ S a c b x).trans
    ((congrArg discreteSSet.toPoint h).trans
      (homotopyFixedPoints.app_discreteSSet_eq_forget Γ S a' c b x).symm)

/-- The underlying points of the homotopy fixed points of a discrete set with an action of a
discrete group are the fixed points of the action. -/
theorem homotopyFixedPoints.range_forget_discreteSSet (n : SimplexCategoryᵒᵖ) :
    Set.range (fun a : (homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)).obj n =>
      discreteSSet.toPoint
        ((homotopyFixedPoints.forget (discreteSSet Γ) (discreteSSet S)).app n a)) =
      MulAction.fixedPoints Γ S := by
  ext s
  constructor
  · rintro ⟨a, rfl⟩
    exact homotopyFixedPoints.forget_discreteSSet_mem_fixedPoints Γ S a
  · intro hs
    obtain ⟨a, ha⟩ := (exists_homotopyFixedPoints_discreteSSet_iff Γ S (ihomConst S _ n s)).2
      ⟨s, hs, fun c b x => ihomConst_app S _ n s c b x⟩
    refine ⟨a, (congrArg discreteSSet.toPoint
      (homotopyFixedPoints.forget_app_apply _ _ n a)).trans ?_⟩
    rw [ha]
    rfl

end ForgetDiscrete

section ForgetUnit

variable (Y : SSet.{u})

/-- For the trivial group the underlying point map is an isomorphism from the homotopy fixed
points, the mapping space out of a point, to the simplicial set. -/
theorem homotopyFixedPoints.isIso_forget_tensorUnit :
    IsIso (homotopyFixedPoints.forget (𝟙_ SSet.{u}) Y) := by
  have hbij : ∀ n : SimplexCategoryᵒᵖ,
      Function.Bijective ((homotopyFixedPoints.forget (𝟙_ SSet.{u}) Y).app n) := by
    intro n
    have key : ∀ (a : (homotopyFixedPoints (𝟙_ SSet.{u}) Y).obj n) (c : SimplexCategoryᵒᵖ)
        (b : n ⟶ c) (p : (universalSpace (𝟙_ SSet.{u})).obj c),
        a.1.app c b p = Y.map b ((homotopyFixedPoints.forget (𝟙_ SSet.{u}) Y).app n a) := by
      intro a c b p
      have hp : p = (universalSpace (𝟙_ SSet.{u})).map b fun _ => oneApp (𝟙_ SSet.{u}) n :=
        funext fun _ => rfl
      exact (congrArg (a.1.app c b) hp).trans ((ihom_app_map_id a.1 b _).trans
        (congrArg (Y.map b) (homotopyFixedPoints.forget_app_apply _ Y n a).symm))
    constructor
    · intro a a' h
      apply Subtype.ext
      apply Functor.HomObj.ext
      funext c b
      ext p
      exact (key a c b p).trans ((congrArg (Y.map b) h).trans (key a' c b p).symm)
    · intro y
      refine ⟨⟨{ app := fun c b => ↾fun _ => Y.map b y, naturality := ?_ }, fun _ _ _ _ => rfl⟩, ?_⟩
      · intro c d θ b
        ext p
        exact (Functor.map_comp_apply Y b θ y)
      · exact (homotopyFixedPoints.forget_app_apply _ Y n _).trans (Functor.map_id_apply Y n y)
  have : ∀ n, IsIso ((homotopyFixedPoints.forget (𝟙_ SSet.{u}) Y).app n) := fun n =>
    (isIso_iff_bijective _).2 (hbij n)
  exact NatIso.isIso_of_isIso_app _

end ForgetUnit

section Regular

variable (G Y : SSet.{u}) [MonObj G] [ModObj G Y]

/-- A simplex of the equivariant mapping space out of a simplicial monoid acting on itself by
left multiplication is determined by its value at the unit, and every simplex of the target is
such a value. -/
theorem equivariantHom_regular_eval_bijective (n : SimplexCategoryᵒᵖ) :
    letI := ModObj.regular G
    Function.Bijective
      fun a : (equivariantHom G G Y).obj n => a.1.app n (𝟙 n) (oneApp G n) := by
  let _ := ModObj.regular G
  have key : ∀ (a : (equivariantHom G G Y).obj n) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
      (g : G.obj c), a.1.app c b g = smulApp G Y g (Y.map b (a.1.app n (𝟙 n) (oneApp G n))) := by
    intro a c b g
    have h1 := a.2 c b g (oneApp G c)
    have h2 : smulApp G G g (oneApp G c) = g := mulApp_oneApp G g
    rw [h2] at h1
    rw [h1, ← ihom_app_map_id a.1 b (oneApp G n), map_oneApp]
  constructor
  · intro a a' h
    apply Subtype.ext
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext g
    exact (key a c b g).trans ((congrArg (fun y => smulApp G Y g (Y.map b y)) h).trans
      (key a' c b g).symm)
  · intro y
    refine ⟨⟨⟨fun c b => ↾fun g => smulApp G Y g (Y.map b y), ?_⟩, ?_⟩, ?_⟩
    · intro c d θ b
      ext g
      change smulApp G Y (G.map θ g) (Y.map (b ≫ θ) y) = Y.map θ (smulApp G Y g (Y.map b y))
      rw [map_smulApp, Functor.map_comp_apply]
    · intro c b g p
      change smulApp G Y (mulApp G g p) (Y.map b y) = smulApp G Y g (smulApp G Y p (Y.map b y))
      rw [mulApp_smulApp]
    · change smulApp G Y (oneApp G n) (Y.map (𝟙 n) y) = y
      rw [oneApp_smulApp]
      exact congrArg (fun f => f y) (Y.map_id n)

end Regular

end HigherCat
