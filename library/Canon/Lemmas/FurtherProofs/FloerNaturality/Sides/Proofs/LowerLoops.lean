/-
The Floer complexes of a based manifold as a functor of steps read in a theory of bends.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CoreLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.AllLinked
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ReadBends

/-!
# Loops of steps of the Floer complexes

When the Floer complexes of a based manifold are read in a theory of bends, so is their functor of
steps. If towers agree in the theory, the loops of steps off a parallel copy of the lower part of a
splitting are trivial.

## Main definitions

* `FurtherProofs.FloerNaturality.ComplexReading.sideReading`: the reading of the functor of steps.

## Main results

* `FurtherProofs.FloerNaturality.ComplexReading.isSimpleOffLower`: loops of steps are trivial.
-/

noncomputable section

open CategoryTheory Set Topology Canon FloerAnalysis HeegaardFloer
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {M : ModelTheory bodyPairs (VariableComplex.{0, 0} (ZMod 2))} (R : ComplexReading f s M)
  (H : HasSurfaceSystem f s) (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)

/-- A diffeomorphism from one side to another carries the lower handlebodies along. -/
theorem image_lowerBody_vertexOver {U V : BasedSide X} {δ : BasedDiffeomorphism X X}
    (h : δ.toDiffeomorph '' U.carrier = V.carrier) :
    δ.toDiffeomorph '' (vertexOver f s U).diagram.lowerBody =
      (vertexOver f s V).diagram.lowerBody := by
  rw [← closure_side, ← closure_side, side_vertexOver, side_vertexOver, ← h]
  exact δ.toDiffeomorph.toHomeomorph.image_closure _

/-- The basepoint of the vertex over a side is fixed. -/
theorem inclusion_basepoint_vertexOver (U V : BasedSide X) (δ : BasedDiffeomorphism X X) :
    (vertexOver f s V).diagram.inclusion (vertexOver f s V).diagram.basepoint =
      δ ((vertexOver f s U).diagram.inclusion (vertexOver f s U).diagram.basepoint) := by
  rw [(vertexOver f s V).inclusion_basepoint, (vertexOver f s U).inclusion_basepoint]
  exact δ.map_basepoint.symm

include hne in
/-- Diffeomorphisms carry the pairs of the sides along. -/
theorem move_pair {U V : BasedSide X} (u : VertexReading (vertexOver f s U))
    (v : VertexReading (vertexOver f s V)) {δ : BasedDiffeomorphism X X} (hδ : δ.IsIsotopicToId)
    (h : δ.toDiffeomorph '' U.carrier = V.carrier) {g : Diffeo u.surface v.surface}
    (hg : ∀ x, v.incl (g x) = δ (u.incl x)) : BodyPair.move g u.pair = v.pair :=
  u.isDiagramPair.move_eq v.isDiagramPair (hne _) (hne _) (pushesForward_of_isIsotopicToId hδ s)
    (image_lowerBody_vertexOver h) (inclusion_basepoint_vertexOver U V δ) hg

/-- **The functor of steps of the Floer complexes**, read in the theory of bends. -/
def ComplexReading.sideReading (r : ∀ V : BasedSide X, VertexReading (vertexOver f s V)) :
    SideReading (complexSteps H) M.toBendTheory where
  surface V := (r V).surface
  incl V := (r V).incl
  isSmoothEmbedding V := (r V).isSmoothEmbedding_incl
  range_incl V := by rw [(r V).range_incl, side_vertexOver]
  incl_point V := (r V).incl_point
  pair V := (r V).pair
  lower_pair V h :=
    have e := congrArg (fun U : BasedSide X => closure U.carrier) (side_vertexOver (f := f) V)
    ((r V).lower_pair fun x => e ▸ h x).trans (dyingLoops_congr e _ _)
  upper_pair V h :=
    have e := congrArg (fun U : BasedSide X => U.carrierᶜ) (side_vertexOver (f := f) V)
    ((r V).upper_pair fun x => e ▸ h x).trans (dyingLoops_congr e _ _)
  hom V := R.homAll (r V).isDiagramPair
  mono_hom V := R.mono_homAll _
  exists_diffeo {U V} δ h := (r U).isDiagramPair.exists_diffeo (r V).isDiagramPair
    (image_lowerBody_vertexOver h) (inclusion_basepoint_vertexOver U V δ)
  move_pair δ hδ h g hg := move_pair hne _ _ hδ h hg
  carry_hom {U V} δ hδ h g hg := by
    have h1 := move_pair hne (r U) (r V) hδ h hg
    have h2 := h1 ▸ (r U).isDiagramPair.map g
    refine (R.carry_homAll H (pushesForward_of_isIsotopicToId hδ s) (image_side_vertexOver h) h2
      (r V).isDiagramPair (funext fun y => ?_)).trans (R.homAll_map g _ h1 h2).symm
    have h3 := hg (g.symm y)
    rwa [show g (g.symm y) = y from g.toDiffeomorph.apply_symm_apply y] at h3
  exists_bend {U V ψ φ} hψ hw hφ := exists_bend R hne H (r U) (r V) hψ hφ

/-- When a structure has no generators at some vertex, all complexes are zero up to homotopy. -/
theorem subsingleton_hom (n : FloerVertex X f s) (hn : ¬ (n.diagram.spinGenerators s).Nonempty)
    (U : BasedSide X) : Subsingleton ((complexSteps H).obj U ⟶ (complexSteps H).obj U) := by
  obtain ⟨φ, hφ⟩ := exists_isNaturalityMap (vertexOver f s U) n
  obtain ⟨-, c, -, -⟩ := isStepComposite_of_isNaturalityMap H hφ
  let i : (complexSteps H).obj U ≅ vertexComplex n :=
    H.vertexIso (vertexOver f s U) ≪≫ c ≪≫ (H.vertexIso n).symm
  have : IsEmpty (n.diagram.spinGenerators s) := isEmpty_coe_sort.2 (not_nonempty_iff_eq_empty.1 hn)
  have : Subsingleton (vertexComplex n).carrier :=
    inferInstanceAs (Subsingleton (n.diagram.spinGenerators s × f.levels →₀ ZMod 2))
  refine ⟨fun a b => ?_⟩
  obtain ⟨α, hα, ha⟩ := exists_eq_homMk (i.inv ≫ a ≫ i.hom)
  obtain ⟨β, hβ, hb⟩ := exists_eq_homMk (i.inv ≫ b ≫ i.hom)
  obtain rfl : α = β := LinearMap.ext fun x => Subsingleton.elim _ _
  have h1 := ha.trans hb.symm
  rwa [Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right] at h1

include R in
/-- **Loops of steps off a parallel copy of the lower part are trivial** when the Floer complexes
are read in a theory of bends in which towers agree. -/
theorem ComplexReading.isSimpleOffLower (hT : M.toBendTheory.TowersAgree) :
    IsSimpleOffLower (complexSteps H) := by
  by_cases hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty
  · exact (R.sideReading H hne fun V => (nonempty_vertexReading (H.genus_pos _) (hne _)).some)
      |>.isSimpleOffLower hT (H.system.isNatural_steps isChainBendClass)
  · obtain ⟨n, hn⟩ := not_forall.1 hne
    intro _ _ _ U _ _ _ _ _ _ _ φ _
    have := subsingleton_hom H n hn U
    exact Iso.ext (Subsingleton.elim _ _)

end FurtherProofs.FloerNaturality

end
