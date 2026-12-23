import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.Lemmas.LanglandsTheory.HalfTwist.BaseRoots

/-!
# Chains of modifications over base outputs are tuples

Over an operation whose output is of base kind a chain of modifications has no bundles and no
roots, and its morphisms are those of its tuple.  So every diagram of such tuples comes from
exactly one diagram of chains.

## Main definitions

* `LanglandsTheory.rootedTuples k H X`: the tuple of a chain with roots.

## Main results

* `LanglandsTheory.existsUnique_rootedTuples_obj`, `LanglandsTheory.bijective_rootedTuples_map`
* `LanglandsTheory.existsUnique_comp_rootedTuples`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.FactorisationOperation

noncomputable section

namespace LanglandsTheory

/-- A diagram lifts in exactly one way along a functor that is bijective on the objects and on the
maps that occur. -/
theorem existsUnique_comp_eq {J C D : Type*} [Category* J] [Category* C] [Category* D] (F : C ⥤ D)
    {P : D → Prop} (hobj : ∀ d, P d → ∃! c, F.obj c = d)
    (hmap : ∀ c c', P (F.obj c) → P (F.obj c') → Function.Bijective (F.map : (c ⟶ c') → _))
    (G : J ⥤ D) (hG : ∀ j, P (G.obj j)) : ∃! G' : J ⥤ C, G' ⋙ F = G := by
  choose o ho hu using fun j => hobj (G.obj j) (hG j)
  have hP : ∀ j, P (F.obj (o j)) := fun j => (ho j).symm ▸ hG j
  choose m hm using fun (i j : J) (f : i ⟶ j) => (hmap (o i) (o j) (hP i) (hP j)).2
    (eqToHom (ho i) ≫ G.map f ≫ eqToHom (ho j).symm)
  let G' : J ⥤ C :=
    { obj := o
      map := m _ _
      map_id := fun i => (hmap _ _ (hP i) (hP i)).1 (by rw [hm]; simp)
      map_comp := fun {i j l} f g => (hmap _ _ (hP i) (hP l)).1 (by
        rw [F.map_comp, hm, hm, hm]; simp) }
  refine ⟨G', CategoryTheory.Functor.ext ho fun i j f => hm i j f, fun G'' h => ?_⟩
  subst h
  refine CategoryTheory.Functor.ext (fun j => hu j _ rfl) fun i j f => (hmap _ _ (hG i) (hG j)).1 ?_
  rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  change _ = eqToHom _ ≫ F.map (m i j f) ≫ eqToHom _
  rw [hm]
  simp

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A chain over a base output is known from its tuple. -/
theorem chain_ext_of_base {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (hB : (colour B.operation).isHecke = false) (ho : A.operation = B.operation)
    (hR : A.algebra = B.algebra) (hx : HEq A.points B.points) : A = B := by
  obtain ⟨ρ, R, x, hx₁, t, r, r₁, r₂⟩ := A
  obtain ⟨ρ', R', x', hx₁', t', r', r₁', r₂'⟩ := B
  dsimp only at ho hR hx hB
  subst ho hR
  obtain rfl := eq_of_heq hx
  have : IsEmpty (ChainNode ρ) := ⟨fun n => Bool.false_ne_true (hB.symm.trans n.isHecke)⟩
  simp only [ChainPoint.mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext isEmptyElim, Function.hfunext rfl fun n => isEmptyElim n⟩

variable (H) in
/-- A tuple over a base output is that of a chain. -/
theorem exists_chain_toTuples_obj (e : (operationTupleFunctor X).Elements)
    (he : (colour e.1.1).isHecke = false) :
    ∃ A : ChainPoint.{u, u + 1} X (hopfGroup k H),
      (ChainPoint.toTuples X (hopfGroup k H)).obj A = e := by
  have hn : ChainNode e.1.1 → False := fun n => Bool.false_ne_true (he.symm.trans n.isHecke)
  obtain ⟨t⟩ : Nonempty (∀ n : ChainNode e.1.1, SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc e.2.down.1)))) :=
    ⟨fun n => (hn n).elim⟩
  obtain ⟨r⟩ : Nonempty (∀ (n n' : ChainNode e.1.1) (h : n ≤ n'),
      SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom e.2.down.2 h)) (t n') (t n)) :=
    ⟨fun n => (hn n).elim⟩
  have h₁ : ∀ n, (r n n (le_refl n)).hom = 𝟙 _ := fun n => (hn n).elim
  have h₂ : ∀ (n n' n'' : ChainNode e.1.1) (h : n ≤ n') (h' : n' ≤ n''),
    (r n' n'' h').hom ≫ (r n n' h).hom = (r n n'' (h.trans h')).hom := fun n => (hn n).elim
  exact ⟨{
    operation := e.1.1
    algebra := e.1.2
    points := e.2.down.1
    disjoint := e.2.down.2
    torsor := t
    restrict := r _ _
    restrict_refl := h₁
    restrict_trans := h₂ _ _ _ }, rfl⟩

/-- A tuple over a base output is that of exactly one chain. -/
theorem existsUnique_chain_toTuples_obj (e : (operationTupleFunctor X).Elements)
    (he : (colour e.1.1).isHecke = false) :
    ∃! A : ChainPoint.{u, u + 1} X (hopfGroup k H),
      (ChainPoint.toTuples X (hopfGroup k H)).obj A = e := by
  obtain ⟨A, rfl⟩ := exists_chain_toTuples_obj H e he
  refine ⟨A, rfl, fun B h => ?_⟩
  have h₁ : (B.operation, B.algebra) = (A.operation, A.algebra) := congrArg Sigma.fst h
  exact chain_ext_of_base he (Prod.mk.inj h₁).1 (Prod.mk.inj h₁).2
    (congr_arg_heq (fun e : (operationTupleFunctor X).Elements => e.2.down.1) h)

/-- A map of tuples to one over a base output is that of a map of chains. -/
theorem exists_chainHom_of_base {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (m : (ChainPoint.toTuples X (hopfGroup k H)).obj A ⟶
      (ChainPoint.toTuples X (hopfGroup k H)).obj B)
    (hB : (colour B.operation).isHecke = false) :
    ∃ c : ChainPoint.Hom A B, c.operation = m.1.1 ∧ c.map = m.1.2 := by
  have hn : ChainNode B.operation → False := fun n => Bool.false_ne_true (hB.symm.trans n.isHecke)
  have hp : ∀ i, B.points i = testHom m.1.2 ≫ A.points (labelMap m.1.1 i) := fun i =>
    (congrArg (fun z : (operationTupleFunctor X).obj (B.operation, B.algebra) => z.down.1 i)
      m.2).symm
  obtain ⟨t⟩ : Nonempty (∀ n : ChainNode B.operation,
      SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom m.1.1 m.1.2 hp n))
        (B.torsor n) (A.torsor (n.lift m.1.1))) := ⟨fun n => (hn n).elim⟩
  have h : ∀ (n n' : ChainNode B.operation) (h : n ≤ n'), (B.restrict h).hom ≫ (t n).hom =
      (t n').hom ≫ (A.restrict (ChainNode.lift_monotone m.1.1 h)).hom := fun n => (hn n).elim
  exact ⟨{
    operation := m.1.1
    map := m.1.2
    points_eq := hp
    torsor := t
    naturality := h _ _ }, rfl, rfl⟩

variable [Algebra.FiniteType k H]

variable (k H X) in
/-- The tuple of a chain with roots, over its operation and its algebra. -/
abbrev rootedTuples : RootedChainPoint.{u, u + 1} k H X ⥤ (operationTupleFunctor X).Elements :=
  RootedChainPoint.toChain k H X ⋙ ChainPoint.toTuples X (hopfGroup k H)

/-- A tuple over a base output is that of exactly one chain with roots. -/
theorem existsUnique_rootedTuples_obj (e : (operationTupleFunctor X).Elements)
    (he : (colour e.1.1).isHecke = false) :
    ∃! A : RootedChainPoint.{u, u + 1} k H X, (rootedTuples k H X).obj A = e := by
  obtain ⟨B, rfl, hB⟩ := existsUnique_chain_toTuples_obj (H := H) e he
  obtain ⟨A, rfl, hA⟩ := existsUnique_rooted_of_isHecke_eq_false B he
  exact ⟨A, rfl, fun A' h => hA A' (hB _ h)⟩

/-- The maps of chains with roots over base outputs are those of their tuples. -/
theorem bijective_rootedTuples_map (A B : RootedChainPoint.{u, u + 1} k H X)
    (hA : (colour A.chain.operation).isHecke = false)
    (hB : (colour B.chain.operation).isHecke = false) :
    Function.Bijective ((rootedTuples k H X).map : (A ⟶ B) → _) := by
  have hn : ChainNode B.chain.operation → False := fun n =>
    Bool.false_ne_true (hB.symm.trans n.isHecke)
  have hD : RootSet A.chain.operation → False := fun D =>
    Bool.false_ne_true (hA.symm.trans D.isHecke)
  refine ⟨fun f g h => ?_, fun m => ?_⟩
  · have h₁ : (f.chain.operation, f.chain.map) = (g.chain.operation, g.chain.map) :=
      congrArg Subtype.val h
    exact RootedChainPoint.Hom.ext' (ChainPoint.Hom.ext' (Prod.mk.inj h₁).1 (Prod.mk.inj h₁).2
      fun n => (hn n).elim) fun {D} => (hD D).elim
  · obtain ⟨c, hc, hc'⟩ := exists_chainHom_of_base (A := A.chain) (B := B.chain) m hB
    exact ⟨{
      chain := c
      root := fun {D} => (hD D).elim
      span_root := fun {D} => (hD D).elim
      root_square := fun {D} => (hD D).elim
      root_mul := fun {D} => (hD D).elim }, Subtype.ext (Prod.ext hc hc')⟩

/-- A diagram of tuples over base outputs is that of exactly one diagram of chains. -/
theorem existsUnique_comp_rootedTuples {J : Type*} [Category* J]
    (G : J ⥤ (operationTupleFunctor X).Elements)
    (hG : ∀ j, (colour (G.obj j).1.1).isHecke = false) :
    ∃! G' : J ⥤ RootedChainPoint.{u, u + 1} k H X, G' ⋙ rootedTuples k H X = G :=
  existsUnique_comp_eq (rootedTuples k H X) (P := fun e => (colour e.1.1).isHecke = false)
    existsUnique_rootedTuples_obj (fun A B hA hB => bijective_rootedTuples_map A B hA hB) G hG

end LanglandsTheory

end
