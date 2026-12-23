/-
Guarded families of circles under diffeomorphisms of the surface.
-/
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.MovedTriple
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.CutClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.MarkedSides
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedSettings

/-!
# Guards under diffeomorphisms

A diffeomorphism of the surface of a diagram that preserves the orientation and the basepoints
carries related families of circles, their cuts and guards for a pairing to the images, with the
pairing read before the diffeomorphism.  The pairing with a class of the surface is carried to the
pairing with the image of the class.

## Main definition

* `FurtherProofs.FloerNaturality.SurfaceMotion.push`: the carried pairing.

## Main results

* `FurtherProofs.FloerNaturality.IsGuardedSetting.map`: guarded settings are carried along.
* `FurtherProofs.FloerNaturality.IsClassPairing.map`: pairings with classes are carried along.
-/

open FurtherProofs.DInvariant
open Set Function Bruschlinsky HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
  FurtherTheory.FloerNaturality FloerTheory.MirrorDegree Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} (X : SurfaceMotion E) {N : ℕ} {c : Fin N → CircleFamily E}
  {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {m : Fin E.k} {f : Flavour} {T T' : Set (Fin N)}
  {a₀ b₀ a₀' b₀' : CircleFamily E}

namespace SurfaceMotion

/-- The images of families in general position. -/
theorem areFamilies (h : AreFamilies E c) : AreFamilies E fun i => X.family (c i) where
  two_le := h.two_le
  isDiagramFamily i := X.isDiagramFamily (h.isDiagramFamily i)
  crosses i j hij := X.crosses (h.isDiagramFamily i) (h.isDiagramFamily j) (h.crosses i j hij)
  no_triple i j l hij hjl hil := by
    have e : ∀ i, circleSet (X.family (c i)) = X.map '' circleSet (c i) := fun i =>
      HS.circleSet_diffeomorph_comp X.map (c i)
    rw [e, e, e, ← image_inter (f := ⇑X.map) X.map.injective,
      ← image_inter (f := ⇑X.map) X.map.injective,
      h.no_triple i j l hij hjl hil, image_empty]

/-- The diffeomorphism as a continuous map. -/
abbrev toMap : C(E.Surface, E.Surface) := X.map.toHomeomorph

/-- The function of maps to the circle whose value at a map is that of `χ` at the diffeomorphism
followed by the map. -/
def push (χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ) : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ :=
  χ.comp (ContinuousMap.compAddMonoidHom' X.toMap)

/-- Related families stay so. -/
theorem areEquivalentFamilies {a b : CircleFamily E} (h : AreEquivalentFamilies (E.w m) a b) :
    AreEquivalentFamilies (E.w m) (X.family a) (X.family b) := by
  have h := areEquivalentFamilies_map X.map h
  rwa [show X.map (E.w m) = E.w m from congrFun X.comp_w m] at h

end SurfaceMotion

section Cuts

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {F : κ → CutFamily E.Surface ι}

/-- The values of the carried cuts. -/
theorem cutValue_comap (q : (κ → ι → ℤ) × C(E.Surface, ℝ)) (x : E.Surface) :
    cutValue (fun a => (F a).comap X.map.symm.toHomeomorph) (X.map x) q =
      cutValue F x (q.1, q.2.comp X.toMap) := by
  have h : X.map.symm.toHomeomorph (X.map x) = x := X.map.symm_apply_apply x
  simp only [cutValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, CutFamily.combo_comap, h]
  rfl

/-- The classes of the carried cuts. -/
theorem cutClass_comap (n : κ → ι → ℤ) :
    (cutClass (fun a => (F a).comap X.map.symm.toHomeomorph) n).comp X.toMap = cutClass F n := by
  ext x
  have h : X.map.symm.toHomeomorph (X.map x) = x := X.map.symm_apply_apply x
  refine (cutClass_apply _ (X.map x)).trans (Eq.trans ?_ (cutClass_apply _ x).symm)
  simp only [CutFamily.combo_comap, h]

end Cuts

/-- **Guards are carried along.** -/
theorem AreGuarded.map (h : AreGuarded χ m f c T T') :
    AreGuarded (X.push χ) m f (fun i => X.family (c i)) T T' := by
  obtain ⟨F, hF, hg⟩ := h
  have hu : ∀ a, ((F a).comap X.map.symm.toHomeomorph).union = X.map '' (F a).union := fun a =>
    (CutFamily.union_comap _ _).trans (X.map.toEquiv.image_eq_preimage_symm _).symm
  refine ⟨fun a => (F a).comap X.map.symm.toHomeomorph, fun a => ?_, fun q hq hU k hk hP hle => ?_⟩
  · rw [hu, hF]
    exact (HS.circleSet_diffeomorph_comp X.map (c a)).symm
  have hw : X.map (E.w m) = E.w m := congrFun X.comp_w m
  obtain ⟨h1, h2⟩ := mem_cutLifts.1 hq
  refine hg (q.1, q.2.comp X.toMap) (mem_cutLifts.2 ⟨?_, ?_⟩) hU k (hk.trans ?_) hP fun x hx => ?_
  · rw [← cutClass_comap X, ← h1]
    rfl
  · rw [← cutValue_comap, hw, h2]
  · exact congrArg (fun u => -χ u) (cutClass_comap X _)
  · rw [← cutValue_comap]
    refine hle _ fun h => hx ?_
    simp only [hu] at h
    obtain ⟨a, y, hy, hyx⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨a, X.map.injective hyx ▸ hy⟩

/-- **Guarded settings are carried along.** -/
theorem IsGuardedSetting.map (h : IsGuardedSetting χ m a₀ b₀ f c T T')
    (ha : AreEquivalentFamilies (E.w m) a₀' (X.family a₀))
    (hb : AreEquivalentFamilies (E.w m) b₀' (X.family b₀)) :
    IsGuardedSetting (X.push χ) m a₀' b₀' f (fun i => X.family (c i)) T T' where
  areFamilies := X.areFamilies h.areFamilies
  disjoint := h.disjoint
  lower a hT := ha.trans (X.areEquivalentFamilies (h.lower a hT))
  upper a hT := hb.trans (X.areEquivalentFamilies (h.upper a hT))
  isGuarded := h.isGuarded.map X

/-- **The pairing with a class is carried along.** -/
theorem IsClassPairing.map {κ κ' : H1 E.Surface} (h : IsClassPairing χ κ)
    (hκ : pullback X.toMap κ' = κ) : IsClassPairing (X.push χ) κ' := by
  obtain ⟨d, a, b, z, ha, hb, hS, hd, h⟩ := h
  refine ⟨d, fun i => X.map ∘ a i, fun i => X.map ∘ b i, X.map z, isAttachingFamily_moved ha,
    isAttachingFamily_moved hb, hS, hd.diffeomorph_comp (fun i => (ha.1 i).contMDiff)
      (fun i => (hb.1 i).contMDiff) X.map, fun u => (h (u.comp X.toMap)).trans ?_⟩
  have hu : angleClass (u.comp X.toMap) = pullback X.toMap (angleClass u) := rfl
  rw [hu, ← hκ]
  refine congrArg (fun n : ℤ => -(n : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [degree_pullback, degree_pullback, degree_pullback, degree_pullback]
  refine congrArg (· * _) ?_
  exact (algebraicIntersection_moved (fun x => X.isOrientationPreservingOn x trivial)
    (ha.1 i).contMDiff (hb.1 i).contMDiff).symm

end FurtherProofs.FloerNaturality
