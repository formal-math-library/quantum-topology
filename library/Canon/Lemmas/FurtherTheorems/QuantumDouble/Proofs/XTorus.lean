import Canon.Lemmas.Cluster.QuantumXTorus
import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.UnitMultipliers
import Canon.FurtherTheorems.QuantumModularAction.Witnesses.XInclusion

/-!
# Relations for the quantum torus algebras of feeds

For multipliers `1` the embeddings of the quantum torus algebras of feeds in those of their doubles
commute with the relabellings and the quantum mutations.  So a relation between composites of
quantum mutations and relabellings that holds for the doubles holds for the quantum torus algebras.

## Main definitions and results

* `FurtherTheorems.QuantumDouble.xHom`: the embedding.
* `FurtherTheorems.QuantumDouble.pathFunctor_eq`: relations for the doubles are relations for the
  quantum torus algebras.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open CategoryTheory Opposite
open Cluster Cluster.Feed Cluster.Feed.QuantumTorus Cluster.IsQuantumDouble
open Cluster.QuantumXVarietySanity (unitFeed unitFeed_ε relabelHom relabelHom_X relabelHom_qRoot
  mutationTorusHom mutationTorusHom_X mutationTorusHom_qRoot pathFunctor pathFunctor_isoPath
  pathFunctor_mutationPath)

variable {x g : IndexedFeed.{0}}

/-- The embedding of the quantum torus algebra of a feed in that of its double. -/
def xHom (x : IndexedFeed.{0}) :
    QuantumTorusCat.of (unitFeed x) ⟶ QuantumTorusCat.of (doubleFeed (unitFeed x)) :=
  (exists_xHom (unitFeed x)).choose

/-- The embedding fixes `q`. -/
theorem xHom_qRoot (x : IndexedFeed.{0}) :
    TorusHom.toRingHom (xHom x) (SkewField.qRoot (unitFeed x)) =
      SkewField.qRoot (doubleFeed (unitFeed x)) :=
  (exists_xHom (unitFeed x)).choose_spec.1

/-- The embedding sends the generators to the generators. -/
theorem xHom_X (x : IndexedFeed.{0}) (k : x.1) :
    TorusHom.toRingHom (xHom x) (SkewField.X (unitFeed x) k) = IsQuantumDouble.X (unitFeed x) k :=
  (exists_xHom (unitFeed x)).choose_spec.2.1 k

/-- The embedding is injective. -/
theorem xHom_injective (x : IndexedFeed.{0}) : Function.Injective (TorusHom.toRingHom (xHom x)) :=
  (exists_xHom (unitFeed x)).choose_spec.2.2

/-- The embeddings commute with the relabellings. -/
theorem relabelHom_comp_xHom (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) :
    relabelHom σ h ≫ xHom x = xHom g ≫ doubleRelabelHom σ h := by
  refine QuantumTorusCatSanity.hom_ext (fun k => ?_) ?_
  · obtain ⟨a, rfl⟩ := σ.surjective k
    exact ((congrArg (TorusHom.toRingHom (xHom x)) (relabelHom_X σ h a)).trans (xHom_X x a)).trans
      ((congrArg (TorusHom.toRingHom (doubleRelabelHom σ h)) (xHom_X g (σ a))).trans
        (doubleRelabelHom_X σ h a)).symm
  · exact ((congrArg (TorusHom.toRingHom (xHom x)) (relabelHom_qRoot σ h)).trans
      (xHom_qRoot x)).trans
      ((congrArg (TorusHom.toRingHom (doubleRelabelHom σ h)) (xHom_qRoot g)).trans
        (doubleRelabelHom_qRoot σ h)).symm

/-- The embeddings commute with the quantum mutations. -/
theorem mutationTorusHom_comp_xHom (hd : ∀ a, x.2.d a = 1) (k : x.1) (μ : x.1 ≃ g.1)
    (h : x.2.IsMutation g.2 k μ) :
    mutationTorusHom k μ h ≫ xHom x = xHom g ≫ doubleMutationHom k μ h := by
  refine QuantumTorusCatSanity.hom_ext (fun j => ?_) ?_
  · obtain ⟨a, rfl⟩ := μ.surjective j
    refine (congrArg (TorusHom.toRingHom (xHom x)) (mutationTorusHom_X hd k μ h a)).trans
      ((map_mutationImage ..).trans ?_)
    refine Eq.trans ?_ ((congrArg (TorusHom.toRingHom (doubleMutationHom k μ h))
      (xHom_X g (μ a))).trans (doubleMutationHom_X k μ h a)).symm
    exact congrArg₂ (fun t X => IsQuantumXVariety.mutationImage (unitFeed x) t X k a)
      (xHom_qRoot x) (funext (xHom_X x))
  · exact ((congrArg (TorusHom.toRingHom (xHom x)) (mutationTorusHom_qRoot hd k μ h)).trans
      (xHom_qRoot x)).trans
      ((congrArg (TorusHom.toRingHom (doubleMutationHom k μ h)) (xHom_qRoot g)).trans
        (doubleMutationHom_qRoot k μ h)).symm

/-- The embeddings commute with the morphisms of the letters. -/
theorem xHom_op_comp_letter (hx : HasUnitMultipliers x) (e : x ⟶ g) :
    (xHom x).op ≫ pathFunctor.map ((Paths.of IndexedFeed.{0}).map e) =
      doublePathFunctor.map ((Paths.of IndexedFeed.{0}).map e) ≫ (xHom g).op := by
  rcases e with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
  · refine (congrArg ((xHom x).op ≫ ·) (pathFunctor_isoPath σ hσ)).trans (Eq.trans ?_
      (congrArg (· ≫ (xHom g).op) (doublePathFunctor_isoPath σ hσ)).symm)
    exact op_comp.symm.trans ((congrArg Quiver.Hom.op (relabelHom_comp_xHom σ hσ)).trans op_comp)
  · refine (congrArg ((xHom x).op ≫ ·) (pathFunctor_mutationPath k μ hμ)).trans (Eq.trans ?_
      (congrArg (· ≫ (xHom g).op) (doublePathFunctor_mutationPath k μ hμ)).symm)
    exact op_comp.symm.trans
      ((congrArg Quiver.Hom.op (mutationTorusHom_comp_xHom hx k μ hμ)).trans op_comp)

/-- A family of morphisms that commutes with the letters commutes with the paths. -/
theorem comp_map_eq_map_comp {V : Type*} [Quiver V] {C : Type*} [Category C] {F G : Paths V ⥤ C}
    (j : ∀ x : Paths V, G.obj x ⟶ F.obj x) (P : Paths V → Prop)
    (hP : ∀ {x y : Paths V}, (x ⟶ y) → P x → P y)
    (h : ∀ {x y : V} (e : x ⟶ y), P ((Paths.of V).obj x) →
      j ((Paths.of V).obj x) ≫ F.map ((Paths.of V).map e) =
        G.map ((Paths.of V).map e) ≫ j ((Paths.of V).obj y))
    {x y : Paths V} (p : x ⟶ y) : P x → j x ≫ F.map p = G.map p ≫ j y := by
  induction p using Paths.induction with
  | id => exact fun _ => by rw [F.map_id, G.map_id, Category.comp_id, Category.id_comp]
  | comp p e ih =>
    intro hx
    rw [F.map_comp, G.map_comp, ← Category.assoc, ih hx, Category.assoc, h e (hP p hx),
      Category.assoc]

/-- The embeddings commute with all composites of quantum mutations and relabellings. -/
theorem xHom_op_comp_pathFunctor {x y : Paths IndexedFeed.{0}} (hx : HasUnitMultipliers x)
    (p : x ⟶ y) : (xHom x).op ≫ pathFunctor.map p = doublePathFunctor.map p ≫ (xHom y).op :=
  comp_map_eq_map_comp (F := pathFunctor) (G := doublePathFunctor) (fun x => (xHom x).op)
    HasUnitMultipliers hasUnitMultipliers_of_path (fun e h => xHom_op_comp_letter h e) p hx

/-- Composites of quantum mutations and relabellings that agree on the double agree on the quantum
torus algebra. -/
theorem pathFunctor_eq {x y : Paths IndexedFeed.{0}} (hx : HasUnitMultipliers x) {p q : x ⟶ y}
    (h : doublePathFunctor.map p = doublePathFunctor.map q) :
    pathFunctor.map p = pathFunctor.map q := by
  have h1 : (xHom x).op ≫ pathFunctor.map p = (xHom x).op ≫ pathFunctor.map q := by
    rw [xHom_op_comp_pathFunctor hx, xHom_op_comp_pathFunctor hx, h]
  have h2 : (pathFunctor.map p).unop ≫ xHom x = (pathFunctor.map q).unop ≫ xHom x :=
    congrArg Quiver.Hom.unop h1
  exact Quiver.Hom.unop_inj (Subtype.ext (RingHom.ext fun z => xHom_injective x
    (congrArg (fun m => TorusHom.toRingHom m z) h2)))

end FurtherTheorems.QuantumDouble
