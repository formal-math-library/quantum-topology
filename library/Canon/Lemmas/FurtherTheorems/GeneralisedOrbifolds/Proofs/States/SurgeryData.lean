/-
Surgeries in the system of pairs of coloured triangulated bordisms.
-/
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Splitting
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.ThinCylinders
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PairSystem
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.SphereTorus
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.ThreeSphere
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.Faithful

/-!
# Surgeries in the system of pairs of coloured triangulated bordisms

The balls, the solid tori and the tubes join all bordisms to each other, and the pairs of these few
pieces are known.  So the spaces of the second theory are retracts of those of the first.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.nonempty_surgeryData`: the surgeries.
* `FurtherTheorems.GeneralisedOrbifolds.exists_retracts_bordismPairs`: the retracts.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold DGGPR
open BordismB (ballClass capClass solidClass turnedClass exteriorClass)
open BordismB.ClosedOrientedManifold (exactPairing)
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
  (hD : D.IsSimple) (hθ' : TensorCat.IsModular k (orbifoldTwist D))
  (hr' : D.sqrtDim r ^ 2 = TensorCat.premodularDim k (orbifoldTwist D)) (Z : RTTheory k θ r)
  (Z' : RTTheory k (orbifoldTwist D) (D.sqrtDim r))

/-- **The surgeries of the system of pairs.** -/
theorem nonempty_surgeryData : Nonempty (bordismPairSystem hθ hr hD hθ' hr' Z Z').SurgeryData := by
  obtain ⟨o, ho⟩ := exists_eq_colouredSurface D.CrossingObject
  have hspan : ∀ {M N : BordismB.ClosedOrientedManifold 2} {f : M ⟶ N},
      BordismB.Hom.IsConnected f → ∀ (a : ColouredSurface D.CrossingObject M)
        (b : ColouredSurface D.CrossingObject N) (z : Z'.obj a.marked ⟶ Z'.obj b.marked),
        ∃ y, (y, z) ∈ Submodule.span k (bordismPairs Z Z' f a b) :=
    fun hf => exists_mem_span_bordismPairs hθ hr hD rfl Z Z' hf
  obtain ⟨τ, hτ⟩ := exists_faithful_sphere hθ hr hD Z Z' o
    (fun c => hspan BordismB.isConnected_ballClass o c)
    (fun c => hspan BordismB.isConnected_capClass c o)
  let A := BordismB.CircleChart.flat
  let e : BordismB.TorusCoordinates A.surface.surface := A.prod
  have he := A.isProd.1
  obtain ⟨τ'⟩ := FurtherTheory.BordismStateSum.nonempty_orderedTriangulation A.surface.surface
  obtain ⟨F⟩ := nonempty_foamMaps hθ hr hθ' hr' Z Z'
  let S₀ : BordismB.ExtendedSurface :=
    ⟨BordismB.ClosedOrientedManifold.sphere 2, τ.lagrangian, τ.isLagrangian⟩
  obtain ⟨m, hm, hm'⟩ := F.exists_thin hθ hr hD S₀ τ.triangulation
  obtain ⟨n, hn, hn'⟩ := F.exists_thin hθ hr hD A.surface τ'
  have hlin : Module.finrank k (Z.obj (strandSurface D o.marked)) = 1 :=
    (congrArg (fun S => Module.finrank k (Z.obj S)) eq_decoratedSurface_empty).trans
      (Z.unit.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k))
  obtain ⟨v, hv, hv'⟩ := finrank_eq_one_iff'.1 hlin
  exact ⟨{
    S := BordismB.ClosedOrientedManifold.sphere 2
    S' := (BordismB.ClosedOrientedManifold.sphere 2).reverse
    pairing := exactPairing _
    pairing' := BraidedCategory.exactPairing_swap _ _
    ball := ballClass
    cap := capClass
    T := A.surface.surface
    solid := solidClass e he
    turned := turnedClass e he
    exterior := exteriorClass e he
    exterior_solid := BordismB.exteriorClass_comp_solidClass e he
    exterior_turned := BordismB.exteriorClass_comp_turnedClass e he
    IsConnected := BordismB.Hom.IsConnected
    connected_ball := BordismB.isConnected_ballClass
    connected_cap := BordismB.isConnected_capClass
    connected_id_sphere := BordismB.isConnected_id_sphere
    connected_solid := BordismB.isConnected_solidClass e he
    connected_turned := BordismB.isConnected_turnedClass e he
    connected_exterior := BordismB.isConnected_exteriorClass e he
    connected_id_torus := BordismB.isConnected_id_torus e
    IsInhabited M := Nonempty M.carrier
    inhabited_sphere := (Manifold.connectedSpace_sphere 2).toNonempty
    inhabited_or_iso := BordismB.nonempty_or_iso
    exists_through_sphere := BordismB.exists_through_sphere
    surgery := BordismB.hom_of_isConnected e he
    tube := BordismB.hom_of_tube
    o := o
    eq_o := ho
    one := v
    one_ne_zero := hv
    exists_smul_one x := (hv' x).imp fun _ => Eq.symm
    finrank_snd_o := finrank_obj_marked_empty Z' o
    span := hspan
    span_caps := exists_mem_span_bordismPairs_caps hθ hr hD rfl Z Z' o
    sphere := (plainSkeleton D (S := DecoratedSurface.ofExtended S₀) rfl τ.triangulation).coloured
    faithful_ball c hc := (hτ c hc).1
    faithful_cap c hc := (hτ c hc).2
    finrank_snd_sphere := (F.iso _).toLinearEquiv.finrank_eq.trans
      (finrank_obj_sphere_eq_one hθ' hr' Z' τ.isLagrangian)
    finite_fst_sphere := RT.finite_obj_of_isModular hθ hr Z _
    exists_thin_sphere := ⟨m, Submodule.subset_span hm,
      hm'.trans (finrank_obj_sphere_eq_one hθ' hr' Z' τ.isLagrangian).le⟩
    exists_threeSphere := exists_threeSphere_mem hθ hr hD rfl Z Z' o
    torus := _
    exists_faithful_solid := exists_faithful_solidTorus hθ hr hD Z Z' o e he
      fun c => hspan (BordismB.isConnected_solidClass e he) c o
    exists_faithful_turned := exists_faithful_solidTorus hθ hr hD Z Z' o _ _
      fun c => hspan (BordismB.isConnected_turnedClass e he) c o
    finite_fst_torus := RT.finite_obj_of_isModular hθ hr Z _
    finrank_snd_torus := (finrank_obj_torus_pos hθ' hr' Z' e).trans_eq
      (F.iso _).toLinearEquiv.finrank_eq.symm
    exists_thin_torus := ⟨n, Submodule.subset_span hn,
      hn'.trans (F.iso _).toLinearEquiv.finrank_eq.ge⟩ }⟩

include hθ hr hD hθ' hr' in
/-- **The pairs of coloured triangulated bordisms split**: the spaces of the second theory are
retracts of those of the first, by maps that are natural in the pairs. -/
theorem exists_retracts_bordismPairs :
    ∃ (proj : ∀ {M : BordismB.ClosedOrientedManifold 2} (a : ColouredSurface D.CrossingObject M),
        Z.obj (strandSurface D a.marked) ⟶ Z'.obj a.marked)
      (incl : ∀ {M : BordismB.ClosedOrientedManifold 2} (a : ColouredSurface D.CrossingObject M),
        Z'.obj a.marked ⟶ Z.obj (strandSurface D a.marked)),
      (∀ {M : BordismB.ClosedOrientedManifold 2} (a : ColouredSurface D.CrossingObject M),
        incl a ≫ proj a = 𝟙 _) ∧
      ∀ {M N : BordismB.ClosedOrientedManifold 2} {f : M ⟶ N}
        (a : ColouredSurface D.CrossingObject M) (b : ColouredSurface D.CrossingObject N),
        ∀ p ∈ bordismPairs Z Z' f a b,
          p.1 ≫ proj b = proj a ≫ p.2 ∧ proj a ≫ incl a ≫ p.1 = p.1 := by
  obtain ⟨𝒟⟩ := nonempty_surgeryData hθ hr hD hθ' hr' Z Z'
  obtain ⟨φ⟩ := 𝒟.nonempty_iso_o
  obtain ⟨τ⟩ := nonempty_lagrangianTriangulation (𝒟.S ⊗ 𝒟.S')
  obtain ⟨proj, incl, h₁, -, h₃⟩ := 𝒟.exists_splitting τ φ
  exact ⟨proj, incl, h₁, fun a b p hp =>
    h₃ a b p (PairSystem.hull_le_total _ _ _ (Submodule.subset_span hp))⟩

end FurtherTheorems.GeneralisedOrbifolds

end
