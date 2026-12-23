import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.LanglandsStatement.GlobalChain.TowerChains

/-!
# Chains by which two Hecke colours act are composable pairs of points of the Hecke stack

When two Hecke colours act and every label of the module belongs to one of them, the chains over the
operation are towers of two modifications at different points.  These are the points of the fibre
product of two Hecke stacks along the bundle between the modifications.

## Main definitions

* `LanglandsStatement.IteratedChains.toPair`: the two modifications of a tower.

## Main results

* `LanglandsStatement.IteratedChains.exists_equivalence`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry
open LanglandsStatement.ChainSteps (IsSteps)
open LanglandsStatement.TowerChains
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsStatement.IteratedChains

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

section Towers

variable [IsSeparated X.hom]

/-- A modification of a bundle carries over to every bundle that the first one maps to. -/
theorem exists_source {κ : Type u} [Fintype κ] (H : HeckePoint (k := CommRingCat.of k) X G κ)
    {B : BunPoint (k := CommRingCat.of k) X G} (θ : (heckeSource X G κ).obj H ⟶ B) :
    ∃ x P β, ∃ f : H ⟶ ⟨B.algebra, x, B.torsor, P, β⟩, (heckeSource X G κ).map f = θ := by
  let f : H ⟶ ⟨B.algebra, _, B.torsor, _, (BunPoint.Hom.torsor θ).pullIso
      (MapOver.ofPullback H.target (X ◁ testHom (BunPoint.Hom.map θ)))
      (graphsComplementMap _ H.points _ fun _ => rfl) (graphsComplementMap_ι _ _ _ _)
      H.modification⟩ :=
    { map := BunPoint.Hom.map θ
      points_eq _ := rfl
      source := BunPoint.Hom.torsor θ
      target := MapOver.ofPullback _ _
      modification_comm := MapOver.pullIso_hom_fst _ _ _ _ _ }
  exact ⟨_, _, _, f, rfl⟩

variable {s : ℕ} {ι : Fin 2 → Type u} [∀ i, Fintype (ι i)] {l : ∀ i, ι i → Fin s}

variable (X G l) in
/-- The two modifications of a tower, as a point of the fibre product. -/
def toPair : BundleTower X G l ⥤
    (ClassicalPrestack.fiberProduct (heckeModified X G (ι 0)) (heckeSource X G (ι 1))).obj where
  obj T :=
    { fst := T.step 0
      snd := T.step 1
      iso := Iso.refl _
      isHomLift := IsHomLift.id rfl }
  map f :=
    { fst := BundleTower.stepMap f 0
      snd := BundleTower.stepMap f 1
      w := BunPoint.Hom.ext
        ((Category.comp_id _).trans (((BundleTower.stepMap_map f 0).trans
          (BundleTower.stepMap_map f 1).symm).trans (Category.id_comp _).symm))
        ((Category.id_comp _).trans (((BundleTower.stepMap_target f 0).trans
          (BundleTower.stepMap_source f 1).symm).trans (Category.comp_id _).symm)) }
  map_id T := ClassicalPrestack.FiberProductPoint.Hom.ext
    ((BundleTower.stepFunctor X G l 0).map_id T) ((BundleTower.stepFunctor X G l 1).map_id T)
  map_comp f g := ClassicalPrestack.FiberProductPoint.Hom.ext
    ((BundleTower.stepFunctor X G l 0).map_comp f g)
    ((BundleTower.stepFunctor X G l 1).map_comp f g)

instance : (toPair X G l).Faithful where
  map_injective {_ _} f g e := by
    have h₀ : BundleTower.stepMap f 0 = BundleTower.stepMap g 0 :=
      congrArg (fun q => ClassicalPrestack.FiberProductPoint.Hom.fst q) e
    have h₁ : BundleTower.stepMap f 1 = BundleTower.stepMap g 1 :=
      congrArg (fun q => ClassicalPrestack.FiberProductPoint.Hom.snd q) e
    refine BundleTower.Hom.ext' ((BundleTower.stepMap_map f 0).symm.trans
      ((congrArg HeckePoint.Hom.map h₀).trans (BundleTower.stepMap_map g 0))) fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    · exact (BundleTower.stepMap_source f 0).symm.trans ((congrArg
        (fun q => (HeckePoint.Hom.source q).hom) h₀).trans (BundleTower.stepMap_source g 0))
    · exact (BundleTower.stepMap_target f 0).symm.trans ((congrArg
        (fun q => (HeckePoint.Hom.target q).hom) h₀).trans (BundleTower.stepMap_target g 0))
    · exact (BundleTower.stepMap_target f 1).symm.trans ((congrArg
        (fun q => (HeckePoint.Hom.target q).hom) h₁).trans (BundleTower.stepMap_target g 1))

/-- The points are those of one of the two modifications. -/
def IsSplit (l : ∀ i, ι i → Fin s) : Prop :=
  Function.Bijective (Sum.elim (l 0) (l 1))

/-- Morphisms of pairs are morphisms of towers. -/
theorem full_toPair (hl : IsSplit l) : (toPair X G l).Full where
  map_surjective {T T'} q := by
    obtain ⟨q₀, q₁, w⟩ := q
    have hm : HeckePoint.Hom.map q₀ = HeckePoint.Hom.map q₁ :=
      (Category.comp_id _).symm.trans ((congrArg BunPoint.Hom.map w).trans (Category.id_comp _))
    have hw : (HeckePoint.Hom.target q₀).hom = (HeckePoint.Hom.source q₁).hom :=
      (Category.id_comp _).symm.trans ((congrArg (fun q => (BunPoint.Hom.torsor q).hom) w).trans
        (Category.comp_id _))
    obtain ⟨φ, hx, S, Q, hc⟩ := q₁
    obtain rfl : HeckePoint.Hom.map q₀ = φ := hm
    let f : T ⟶ T' :=
      { map := HeckePoint.Hom.map q₀
        points_eq j := by
          obtain ⟨t | t, rfl⟩ := hl.2 j
          · exact HeckePoint.Hom.points_eq q₀ t
          · exact hx t
        bundle := fun
          | 0 => HeckePoint.Hom.source q₀
          | 1 => HeckePoint.Hom.target q₀
          | 2 => Q
        exists_step := fun
          | 0 => ⟨q₀, rfl, rfl, rfl⟩
          | 1 => ⟨⟨_, hx, S, Q, hc⟩, rfl, hw.symm, rfl⟩ }
    exact ⟨f, ClassicalPrestack.FiberProductPoint.Hom.ext
      (HeckePoint.Hom.ext (BundleTower.stepMap_map f 0) (BundleTower.stepMap_source f 0)
        (BundleTower.stepMap_target f 0))
      (HeckePoint.Hom.ext (BundleTower.stepMap_map f 1) ((BundleTower.stepMap_source f 1).trans hw)
        (BundleTower.stepMap_target f 1))⟩

/-- Every pair comes from a tower. -/
theorem essSurj_toPair (hl : IsSplit l) : (toPair X G l).EssSurj where
  mem_essImage := by
    rintro ⟨H, H', θ, hθ⟩
    obtain ⟨x', Q, β', f, hf⟩ := exists_source H' θ.inv
    obtain ⟨R, x₁, S, P, β⟩ := H
    obtain ⟨x, rfl, rfl⟩ : ∃ x : Fin s → (testScheme R ⟶ X),
        (fun t => x (l 0 t)) = x₁ ∧ (fun t => x (l 1 t)) = x' :=
      ⟨fun j => Sum.elim x₁ x' ((Equiv.ofBijective _ hl).symm j),
        funext fun t => congrArg (Sum.elim x₁ x')
          ((Equiv.ofBijective _ hl).symm_apply_apply (Sum.inl t)),
        funext fun t => congrArg (Sum.elim x₁ x')
          ((Equiv.ofBijective _ hl).symm_apply_apply (Sum.inr t))⟩
    let T : BundleTower X G l :=
      ⟨R, x, fun | 0 => S | 1 => P | 2 => Q, fun | 0 => β | 1 => β'⟩
    let g : (⟨_, H', θ, hθ⟩ : (ClassicalPrestack.fiberProduct (heckeModified X G (ι 0))
        (heckeSource X G (ι 1))).obj) ⟶ (toPair X G l).obj T :=
      { fst := 𝟙 _
        snd := f
        w := (Category.comp_id _).trans (((heckeModified X G (ι 0)).map_id _).trans
          (θ.hom_inv_id.symm.trans (congrArg (θ.hom ≫ ·) hf.symm))) }
    let B := ClassicalPrestack.fiberProduct (heckeModified X G (ι 0)) (heckeSource X G (ι 1))
    have := B.isStronglyCocartesian g
    have : IsIso (B.p.map g) := inferInstanceAs (IsIso (𝟙 R))
    have hg : IsIso g := Functor.IsStronglyCocartesian.isIso_of_base_isIso B.p (B.p.map g) g
    exact ⟨T, ⟨(@asIso _ _ _ _ g hg).symm⟩⟩

end Towers

variable [IsProper X.hom] {ρ : ModuleOperation.{w}} {a b : Fin ρ.src.points.index.card}

/-- The two colours are all of the colours that act, in their order. -/
theorem isSteps (hab : ρ.hom.before a b) (ha : ModuleOperation.actingInputs ρ = {a, b}) :
    IsSteps ![a, b] where
  acting := ha.trans (by simp [Matrix.range_cons, Set.pair_comm])
  before_iff := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact iff_of_false (ρ.hom.before_irrefl a) (lt_irrefl _)
    · exact iff_of_true hab Fin.zero_lt_one
    · exact iff_of_false (fun h => ρ.hom.before_irrefl a (ρ.hom.before_trans _ _ _ hab h))
        (Fin.not_lt_zero _)
    · exact iff_of_false (ρ.hom.before_irrefl b) (lt_irrefl _)

open scoped Classical in
/-- **The chains by which two colours act are the composable pairs of points of the Hecke stack**,
over the algebras, and their bundles are those of the pair. -/
theorem exists_equivalence (hab : ρ.hom.before a b) (ha : ModuleOperation.actingInputs ρ = {a, b})
    (hr : ∀ j, Xor (ModuleOperation.Reaches ρ a j) (ModuleOperation.Reaches ρ b j)) :
    ∃ e : (ClassicalPrestack.fiberProduct
        (heckeModified (k := CommRingCat.of k) X G (ULift.{u} {j // ModuleOperation.Reaches ρ a j}))
        (heckeSource X G (ULift.{u} {j // ModuleOperation.Reaches ρ b j}))).obj ≌
          (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ,
      Nonempty (e.functor ⋙ Functor.Fiber.fiberInclusion ⋙ GlobalChain.toAlgebra ≅
        (ClassicalPrestack.fiberProduct _ _).p) ∧
      ∀ P (n : GlobalNode (e.functor.obj P).1.operation) (hn : n.punctured = ∅),
        (n.inputs.ncard = 0 → Nonempty ((e.functor.obj P).1.cutBundle n hn ≅
          (heckeSource X G _).obj P.fst)) ∧
        (n.inputs.ncard = 1 → Nonempty ((e.functor.obj P).1.cutBundle n hn ≅
          (heckeModified X G _).obj P.fst)) ∧
        (n.inputs.ncard = 2 → Nonempty ((e.functor.obj P).1.cutBundle n hn ≅
          (heckeModified X G _).obj P.snd)) := by
  let l (i : Fin 2) (t : ULift.{u} {j // ModuleOperation.Reaches ρ (![a, b] i) j}) :
      Fin ρ.tgt.size := t.down.1
  have hl : HasLabels l ![a, b] := fun i => Set.ext fun j =>
    ⟨fun ⟨t, ht⟩ => ht ▸ t.down.2, fun h => ⟨⟨j, h⟩, rfl⟩⟩
  have hne {i j : Fin ρ.tgt.size} (hi : ModuleOperation.Reaches ρ a i)
      (hj : ModuleOperation.Reaches ρ b j) : i ≠ j := fun e =>
    (hr j).elim (fun h => h.2 hj) fun h => h.2 (e ▸ hi)
  have hl' : IsSplit l := by
    refine ⟨?_, fun j => ?_⟩
    · rintro (t | t) (t' | t') h
      · exact congrArg Sum.inl (ULift.ext _ _ (Subtype.ext h))
      · exact (hne t.down.2 t'.down.2 h).elim
      · exact (hne t'.down.2 t.down.2 h.symm).elim
      · exact congrArg Sum.inr (ULift.ext _ _ (Subtype.ext h))
    · rcases hr j with ⟨h, -⟩ | ⟨h, -⟩
      exacts [⟨Sum.inl ⟨j, h⟩, rfl⟩, ⟨Sum.inr ⟨j, h⟩, rfl⟩]
  have := full_toPair (X := X) (G := G) hl'
  have := essSurj_toPair (X := X) (G := G) hl'
  have : (toPair X G l).IsEquivalence := { }
  let e := equivalence (isSteps hab ha) hl (toPair X G l)
  let i : toPair X G l ⋙ (ClassicalPrestack.fiberProduct _ _).p ≅ BundleTower.toAlgebra X G l :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id _).trans ((BundleTower.stepMap_map f 0).trans (Category.id_comp _).symm)
  refine ⟨e, ⟨equivalenceCompToAlgebra (isSteps hab ha) hl (toPair X G l) i⟩, fun P n hn => ?_⟩
  obtain ⟨T, ⟨t⟩, h⟩ := exists_tower (isSteps hab ha) hl (toPair X G l) P
  refine ⟨fun h₀ => (h 0 n hn h₀).map fun e => e ≪≫ ?_,
    fun h₁ => (h 1 n hn h₁).map fun e => e ≪≫ ?_, fun h₂ => (h 2 n hn h₂).map fun e => e ≪≫ ?_⟩
  · exact (heckeSource X G _).toFunctor.mapIso
      ((ClassicalPrestack.fiberProductFst _ _).toFunctor.mapIso t)
  · exact (heckeModified X G _).toFunctor.mapIso
      ((ClassicalPrestack.fiberProductFst _ _).toFunctor.mapIso t)
  · exact (heckeModified X G _).toFunctor.mapIso
      ((ClassicalPrestack.fiberProductSnd _ _).toFunctor.mapIso t)

end LanglandsStatement.IteratedChains

end
