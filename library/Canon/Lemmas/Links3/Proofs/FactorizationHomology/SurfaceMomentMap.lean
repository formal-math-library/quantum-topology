/-
The quantum moment map of a punctured surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MomentMapCentral
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.BridgesMomentMap
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Loops

/-!
# The quantum moment map of a punctured surface

`Canon.MarkedInterval.BoundaryAction.IsQuantumMomentMap` singles out one algebra map from the coend
algebra to the moduli algebra of a punctured surface, by carrying a disc round the puncture.  The
official `CoendAlgebra.IsQuantumMomentMap` is the property of an algebra map to be central through
the field goal.

## Main results

* `Published3.Links.SurfaceMomentMap.isQuantumMomentMap`: the map of the punctured surface has the
  property.
-/

open CategoryTheory MonoidalCategory MonObj
open BraidedCategory (fieldGoal)
open Canon Functor.OplaxMonoidal

noncomputable section

namespace Published3.Links.SurfaceMomentMap

universe w v u uD uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {D : PresentableLinearCategory.{w, v, uD} k} {S : Type uS} [TopologicalSpace S] [T2Space S]
  {o : SurfaceOrientation S} {d : DiscEmbeddings o 1}
  {σ : DiscCocone k A D (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}

attribute [local instance] endofunctorMonoidalCategory

/-- **Agreement.**  On the factorization homology of a punctured surface, the quantum moment map of
the puncture is a quantum moment map in the official sense. -/
theorem isQuantumMomentMap (hσ : σ.IsUniversal) (T : d.punctureInterval.BoundaryAction σ)
    {B : Mon A} {F : Canon.CoendAlgebra A} {f : F.toMon ⟶ B} (h : T.IsQuantumMomentMap B F f) :
    (FactorizationHomology.Bridge.coendOfOther F).IsQuantumMomentMap (A := B.X) f.hom := by
  let := T.monoidal
  obtain ⟨ev, ⟨hbij, -, hmul⟩, hf⟩ := h
  let L : LoopedAction T.act := T.loopedAction hσ
  refine ⟨f.isMonHom_hom.one_hom, f.isMonHom_hom.mul_hom, fun V _ => (hbij _).1 ?_⟩
  have hc := (hf V).trans (T.contraction_distinguished L (T.loopedAction_app hσ) V).symm
  rw [← T.δ_distinguished] at hmul
  change (T.act.map (B.X ◁ (F.ι V ≫ f.hom) ≫ μ[B.X])).app σ.distinguished ≫ ev =
    (T.act.map (LoopedAction.linkPair B.X V ≫ (F.ι V ≫ f.hom) ▷ B.X ≫ μ[B.X])).app
      σ.distinguished ≫ ev
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, hmul, Functor.map_comp, Functor.map_comp,
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc, hmul,
    ← δ_naturalityᵣ_assoc, ← δ_naturalityₗ_assoc, ← NatTrans.naturality_assoc,
    ← Functor.map_comp_assoc, hc, L.contraction_natural, reassoc_of% (L.contraction_act)]

end Published3.Links.SurfaceMomentMap

end
