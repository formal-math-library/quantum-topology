import Canon.Lemmas.FoundationalLemmas.LittleCubesComparison
import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes.NerveProj
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# The coherent nerve of `Operad.LittleCubesTensor` is the operad of little cubes

`topCoherentNerve (Operad.LittleCubesTensor k)`, the coherent nerve of the topological category
with cubes given by their corners, is isomorphic to `InfinityCat.LittleCubesOperad k`, the
coherent nerve of the topological category with cubes given by their coefficients.

## Main declarations

* `FoundationalLemmas.LittleCubes.nerveIso`: the isomorphism of simplicial sets.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat

noncomputable section

namespace FoundationalLemmas.LittleCubes

/-- The simplicial category of `Operad.LittleCubesTensor k`: the singular simplicial sets of its
spaces of morphisms. -/
abbrev TensorSimplicial (k : ℕ) : Type :=
  ForgetEnrichment SSet.{0}
    (TransportEnrichment TopCat.toSSet.{0} (Operad.LittleCubesTensor k))

/-- The homeomorphism of spaces of morphisms as a continuous map. -/
def cornersMap (k m n : ℕ) :
    TopCat.of (CubeFam.Hom k m n) ⟶ TopCat.of (Operad.LittleCubesTensor.Hom k m n) :=
  TopCat.ofHom ⟨homHomeo k m n, (homHomeo k m n).continuous⟩

/-- The inverse homeomorphism of spaces of morphisms as a continuous map. -/
def cornersInv (k m n : ℕ) :
    TopCat.of (Operad.LittleCubesTensor.Hom k m n) ⟶ TopCat.of (CubeFam.Hom k m n) :=
  TopCat.ofHom ⟨(homHomeo k m n).symm, (homHomeo k m n).symm.continuous⟩

/-- The singular simplicial sets send a compatibility with identities to the same for the
transported enrichment. -/
theorem toSSet_map_id_eq {A B : TopCat.{0}} (e : 𝟙_ TopCat.{0} ⟶ A) (f : A ⟶ B)
    (e' : 𝟙_ TopCat.{0} ⟶ B) (h : e ≫ f = e') :
    (Functor.LaxMonoidal.ε TopCat.toSSet.{0} ≫ TopCat.toSSet.map e) ≫ TopCat.toSSet.map f =
      Functor.LaxMonoidal.ε TopCat.toSSet.{0} ≫ TopCat.toSSet.map e' := by
  rw [Category.assoc, ← Functor.map_comp, h]

/-- The singular simplicial sets send a compatibility with composition to the same for the
transported enrichment. -/
theorem toSSet_map_comp_eq {A B C A' B' C' : TopCat.{0}} (c : A ⊗ B ⟶ C) (c' : A' ⊗ B' ⟶ C')
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (hc : c ≫ h = (f ⊗ₘ g) ≫ c') :
    (Functor.LaxMonoidal.μ TopCat.toSSet.{0} A B ≫ TopCat.toSSet.map c) ≫ TopCat.toSSet.map h =
      (TopCat.toSSet.map f ⊗ₘ TopCat.toSSet.map g) ≫
        Functor.LaxMonoidal.μ TopCat.toSSet.{0} A' B' ≫ TopCat.toSSet.map c' := by
  rw [Functor.LaxMonoidal.μ_natural_assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, hc]

/-- The singular simplicial sets send inverse maps to inverse maps. -/
theorem toSSet_map_map_eq {A B : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 A) :
    TopCat.toSSet.map f ≫ TopCat.toSSet.map g = 𝟙 _ := by
  rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]

/-- The two continuous maps are inverse to each other. -/
theorem cornersMap_cornersInv (k m n : ℕ) :
    cornersMap k m n ≫ cornersInv k m n = 𝟙 _ ∧ cornersInv k m n ≫ cornersMap k m n = 𝟙 _ :=
  ⟨TopCat.hom_ext (ContinuousMap.ext (homHomeo k m n).symm_apply_apply),
    TopCat.hom_ext (ContinuousMap.ext (homHomeo k m n).apply_symm_apply)⟩

/-- Rewriting by corners, as a functor of simplicial categories. -/
def toTensorSimplicial (k : ℕ) :
    EnrichedFunctor SSet.{0} (CubeFam k) (TensorSimplicial k) where
  obj n := ForgetEnrichment.of SSet.{0} (show TransportEnrichment TopCat.toSSet.{0}
    (Operad.LittleCubesTensor k) from n)
  map m n := TopCat.toSSet.map (cornersMap k m n)
  map_id n := by
    refine toSSet_map_id_eq _ (cornersMap k n n) _ ?_
    ext x
    exact homHomeo_id k n
  map_comp l m n := by
    refine toSSet_map_comp_eq _ _ (cornersMap k l m) (cornersMap k m n) (cornersMap k l n) ?_
    ext x
    exact homHomeo_comp x.1 x.2

/-- The number of cubes of an object of the simplicial category. -/
def TensorSimplicial.size {k : ℕ} (n : TensorSimplicial k) : ℕ :=
  ForgetEnrichment.to (C := TransportEnrichment TopCat.toSSet.{0} (Operad.LittleCubesTensor k))
    SSet.{0} n

/-- Rewriting from corners back to coefficients, as a functor of simplicial categories. -/
def ofTensorSimplicial (k : ℕ) :
    EnrichedFunctor SSet.{0} (TensorSimplicial k) (CubeFam k) where
  obj n := n.size
  map m n := TopCat.toSSet.map (cornersInv k m.size n.size)
  map_id n := by
    refine toSSet_map_id_eq _ (cornersInv k n.size n.size) _ ?_
    ext x
    exact homHomeo_symm_id k _
  map_comp l m n := by
    refine toSSet_map_comp_eq _ _ (cornersInv k l.size m.size) (cornersInv k m.size n.size)
      (cornersInv k l.size n.size) ?_
    ext x
    exact homHomeo_symm_comp x.1 x.2

/-- The two functors of simplicial categories are inverse to each other. -/
theorem toTensorSimplicial_comp_ofTensorSimplicial (k : ℕ) :
    (toTensorSimplicial k).comp SSet.{0} (ofTensorSimplicial k) =
        EnrichedFunctor.id SSet.{0} (CubeFam k) ∧
      (ofTensorSimplicial k).comp SSet.{0} (toTensorSimplicial k) =
        EnrichedFunctor.id SSet.{0} (TensorSimplicial k) := by
  refine ⟨EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun m n => ?_,
    EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun m n => ?_⟩
  · exact (Category.comp_id _).trans
      (toSSet_map_map_eq _ _ (cornersMap_cornersInv k m n).1)
  · exact (Category.comp_id _).trans
      (toSSet_map_map_eq _ _ (cornersMap_cornersInv k m.size n.size).2)

/-- Composing a simplex with the identity functor of simplicial categories gives it back. -/
theorem comp_id_eq {C D : Type*} [EnrichedCategory SSet.{0} C] [EnrichedCategory SSet.{0} D]
    (F : EnrichedFunctor SSet.{0} C D) :
    F.comp SSet.{0} (EnrichedFunctor.id SSet.{0} D) = F :=
  EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun _ _ =>
    (Category.comp_id _).trans (Category.comp_id _)

/-- The operad of little cubes of `InfinityCat` is the coherent nerve of the topological category
`Operad.LittleCubesTensor k`. -/
def nerveIso (k : ℕ) :
    LittleCubesOperad k ≅ topCoherentNerve (Operad.LittleCubesTensor k) where
  hom := SimplicialNerve.map (toTensorSimplicial k)
  inv := SimplicialNerve.map (ofTensorSimplicial k)
  hom_inv_id := by
    ext d σ
    exact (congrArg (EnrichedFunctor.comp SSet.{0} σ)
      (toTensorSimplicial_comp_ofTensorSimplicial k).1).trans (comp_id_eq σ)
  inv_hom_id := by
    ext d σ
    exact (congrArg (EnrichedFunctor.comp SSet.{0} σ)
      (toTensorSimplicial_comp_ofTensorSimplicial k).2).trans (comp_id_eq σ)

/-- The map `topCoherentNerve (Operad.LittleCubesTensor k) ⟶ N(Fin∗)` that forgets the cubes. -/
def tensorProj (k : ℕ) :
    topCoherentNerve (Operad.LittleCubesTensor k) ⟶ SSet.finPointedNerve.{0} :=
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap
      (Operad.LittleCubesTensor.continuous_eComp k) (fun _ _ _ => continuous_of_discreteTopology)
      (Operad.LittleCubesTensor.forget k ⋙ LocallyDiscreteTop.of FinPointed)
      (Operad.LittleCubesTensor.continuous_forget_map k)) ≫
    LocallyDiscreteTop.toFinPointedNerve

/-- The isomorphism of coherent nerves lies over `N(Fin∗)`. -/
theorem nerveIso_hom_comp_tensorProj (k : ℕ) :
    (nerveIso k).hom ≫ tensorProj k = LittleCubesOperad.proj k ≫ nfinHom := by
  ext d σ
  refine congrArg ULift.up (ComposableArrows.ext (fun _ => rfl) fun i hi => ?_)
  refine Eq.trans ?_ ((Category.id_comp (obj := FinPointed) _).trans
    (Category.comp_id (obj := FinPointed) _)).symm
  let a : ULift.{0} (Fin (d.unop.len + 1)) := ⟨⟨i, by omega⟩⟩
  let b : ULift.{0} (Fin (d.unop.len + 1)) := ⟨⟨i + 1, by omega⟩⟩
  have hab : a ≤ b := Nat.le_succ i
  have hp : LocallyDiscreteTop.fullHom a b hab = CoherentNerve.edgePath a b hab :=
    SimplicialThickening.Path.ext <| Set.ext fun t => by
      constructor
      · rintro ⟨h₁, h₂⟩
        rcases Nat.lt_or_ge i t.down.val with h | h
        · exact Or.inr (ULift.ext _ _ (Fin.ext (le_antisymm h₂ h)))
        · exact Or.inl (ULift.ext _ _ (Fin.ext (le_antisymm h h₁)))
      · rintro (rfl | rfl)
        exacts [⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩]
  have hv : SimplicialCategory.homEquiv' _ _ (CoherentNerve.edgePath a b hab) =
      nerveEquiv.symm (LocallyDiscreteTop.fullHom a b hab) := by
    rw [hp]
    exact ComposableArrows.ext₀ rfl
  let v := (σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (nerveEquiv.symm (LocallyDiscreteTop.fullHom a b hab))
  have hu : (CoherentNerve.underlying σ).map (CoherentNerve.edgePath a b hab) =
      TopCat.toSSetObj₀Equiv v :=
    ((CoherentNerve.underlying_map σ _).trans (CubeFam.homEquiv'_symm_eq _)).trans
      (congrArg (fun x => TopCat.toSSetObj₀Equiv ((σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) x)) hv)
  refine Eq.trans ?_ (congrArg (fun f => FinPtd.toFinPointed.map
    ((CubeFam.indexFunctor k).map f)) hu).symm
  exact congrArg FinPointed.ofPartial (funext fun c => homHomeo_index _ c)

end FoundationalLemmas.LittleCubes
