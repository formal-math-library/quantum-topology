/-
Guarded families of circles under diffeomorphisms that reverse the orientation.
-/
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.MirroredSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedGuards

/-!
# Guards under mirrors

A diffeomorphism of the surface of a diagram that reverses the orientation and preserves the
basepoints carries families of circles with guarded periodic domains to such families, where the
lower and the upper ones change places.  The pairing changes its sign, and so does the intersection
form.  So the pairing with a class of the surface is carried to the pairing with the image of the
class.

## Main results

* `FurtherProofs.FloerNaturality.AreGuarded.mirror`,
  `FurtherProofs.FloerNaturality.IsGuardedSetting.mirror`: guarded settings are carried along.
* `FurtherProofs.FloerNaturality.IsClassPairing.mirror`: pairings with classes are carried along.
-/

open FurtherProofs.DInvariant
open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FloerAnalysis.Isotopy FurtherTheory.FloerNaturality FloerTheory.MirrorDegree Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} (X : SurfaceMirror E) {N : ℕ} {c : Fin N → CircleFamily E}
  {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {m : Fin E.k} {f : Flavour} {T T' : Set (Fin N)}
  {a₀ b₀ a₀' b₀' : CircleFamily E}

namespace SurfaceMirror

/-- The images of families in general position. -/
theorem areFamilies (h : AreFamilies E c) : AreFamilies E fun i => X.family (c i) where
  two_le := h.two_le
  isDiagramFamily i := X.isDiagramFamily (h.isDiagramFamily i)
  crosses i j hij := X.crosses (h.isDiagramFamily j) (h.isDiagramFamily i) (h.crosses j i hij.symm)
  no_triple i j l hij hjl hil := by
    have e : ∀ i, circleSet (X.family (c i)) = X.map '' circleSet (c i) := fun i =>
      HS.circleSet_diffeomorph_comp X.map (c i)
    rw [e, e, e, ← image_inter (f := ⇑X.map) X.map.injective,
      ← image_inter (f := ⇑X.map) X.map.injective,
      h.no_triple i j l hij hjl hil, image_empty]

/-- Related families stay so. -/
theorem areEquivalentFamilies {a b : CircleFamily E} (h : AreEquivalentFamilies (E.w m) a b) :
    AreEquivalentFamilies (E.w m) (X.family a) (X.family b) := by
  have h := areEquivalentFamilies_map X.map h
  rwa [show X.map (E.w m) = E.w m from congrFun X.comp_w m] at h

end SurfaceMirror

section Cuts

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {F : κ → CutFamily E.Surface ι}

/-- The values of the cuts that a mirror carries along. -/
theorem cutValue_mirror (q : (κ → ι → ℤ) × C(E.Surface, ℝ)) (x : E.Surface) :
    cutValue (fun a => (F a).comap X.map.symm.toHomeomorph) (X.map x) q =
      cutValue F x (q.1, q.2.comp X.toMap) := by
  have h : X.map.symm.toHomeomorph (X.map x) = x := X.map.symm_apply_apply x
  simp only [cutValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, CutFamily.combo_comap, h]
  rfl

/-- The classes of the cuts that a mirror carries along. -/
theorem cutClass_mirror (n : κ → ι → ℤ) :
    (cutClass (fun a => (F a).comap X.map.symm.toHomeomorph) n).comp X.toMap = cutClass F n := by
  ext x
  have h : X.map.symm.toHomeomorph (X.map x) = x := X.map.symm_apply_apply x
  refine (cutClass_apply _ (X.map x)).trans (Eq.trans ?_ (cutClass_apply _ x).symm)
  simp only [CutFamily.combo_comap, h]

end Cuts

/-- **Guards are carried along**, and the two sides change places. -/
theorem AreGuarded.mirror (hχ : ∀ g, χ (realClass g) = 0) (hd : Disjoint T T')
    (h : AreGuarded χ m f c T T') :
    AreGuarded (X.push χ) m f (fun i => X.family (c i)) T' T := by
  obtain ⟨F, hF, hg⟩ := h
  have hu : ∀ a, ((F a).comap X.map.symm.toHomeomorph).union = X.map '' (F a).union := fun a =>
    (CutFamily.union_comap _ _).trans (X.map.toEquiv.image_eq_preimage_symm _).symm
  refine ⟨fun a => (F a).comap X.map.symm.toHomeomorph, fun a => ?_, fun q hq hU k hk hP hle => ?_⟩
  · rw [hu, hF]
    exact (HS.circleSet_diffeomorph_comp X.map (c a)).symm
  have hw : X.map (E.w m) = E.w m := congrFun X.comp_w m
  obtain ⟨h1, h2⟩ := mem_cutLifts.1 hq
  have h3 : realClass (q.2.comp X.toMap) = cutClass F q.1 := by
    rw [← cutClass_mirror X, ← h1]
    rfl
  refine hg (q.1, q.2.comp X.toMap) (mem_cutLifts.2 ⟨h3, ?_⟩) (fun a ha => hU a fun h => ha h.symm)
    k (hk.trans ?_) hP fun x hx => ?_
  · rw [← cutValue_mirror, hw, h2]
  · have e : T.indicator q.1 + T'.indicator q.1 = q.1 :=
      (indicator_union_of_disjoint hd q.1).symm.trans
        (indicator_eq_self.2 fun a ha => by_contra fun h => ha (hU a fun h' => h h'.symm))
    have h4 := congrArg χ (congrArg (cutClass F) e)
    rw [map_add, map_add, ← h3, hχ] at h4
    show -(-χ ((cutClass _ (T'.indicator q.1)).comp X.toMap)) = -χ (cutClass F (T.indicator q.1))
    rw [cutClass_mirror]
    linarith
  · rw [← cutValue_mirror]
    refine hle _ fun h => hx ?_
    simp only [hu] at h
    obtain ⟨a, y, hy, hyx⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨a, X.map.injective hyx ▸ hy⟩

/-- **Guarded settings are carried along**, and the two sides change places. -/
theorem IsGuardedSetting.mirror (hχ : ∀ g, χ (realClass g) = 0)
    (h : IsGuardedSetting χ m a₀ b₀ f c T T')
    (ha : AreEquivalentFamilies (E.w m) b₀' (X.family a₀))
    (hb : AreEquivalentFamilies (E.w m) a₀' (X.family b₀)) :
    IsGuardedSetting (X.push χ) m a₀' b₀' f (fun i => X.family (c i)) T' T where
  areFamilies := X.areFamilies h.areFamilies
  disjoint := h.disjoint.symm
  lower a hT := hb.trans (X.areEquivalentFamilies (h.upper a hT))
  upper a hT := ha.trans (X.areEquivalentFamilies (h.lower a hT))
  isGuarded := h.isGuarded.mirror X hχ h.disjoint

/-- The images of two curves in the other order have the same intersection number. -/
theorem algebraicIntersection_mirror {γ δ : Circle → E.Surface}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) (hδ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) :
    algebraicIntersection (X.map ∘ δ) (X.map ∘ γ) = algebraicIntersection γ δ := by
  have h := algebraicIntersection_moved (g := (conjMarking X.map X.det_neg).map)
    (fun x => (conjMarking X.map X.det_neg).isOrientationPreservingOn x trivial)
    ((conjDiffeo E.Surface).contMDiff.comp hδ) ((conjDiffeo E.Surface).contMDiff.comp hγ)
  exact h.trans (Reflection.algebraicIntersection_reflect γ δ)

/-- **The pairing with a class is carried along.** -/
theorem IsClassPairing.mirror {κ κ' : H1 E.Surface} (h : IsClassPairing χ κ)
    (hκ : pullback X.toMap κ' = κ) : IsClassPairing (X.push χ) κ' := by
  obtain ⟨d, a, b, z, ha, hb, hS, hd, h⟩ := h
  refine ⟨d, fun i => X.map ∘ b i, fun i => X.map ∘ a i, X.map z, isAttachingFamily_moved hb,
    isAttachingFamily_moved ha, hS, hd.symm.diffeomorph_comp (fun i => (hb.1 i).contMDiff)
      (fun i => (ha.1 i).contMDiff) X.map,
    fun u => (congrArg Neg.neg (h (u.comp X.toMap))).trans ?_⟩
  have hu : angleClass (u.comp X.toMap) = pullback X.toMap (angleClass u) := rfl
  rw [hu, ← hκ, neg_neg, ← Int.cast_neg]
  refine congrArg (fun n : ℤ => (n : ℝ)) ?_
  unfold dualValue
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ {n n' p q r s : ℤ}, n' = n → n * (p * q - r * s) = -(n' * (r * s - p * q)) := by
    rintro n _ p q r s rfl
    ring
  rw [degree_pullback, degree_pullback, degree_pullback, degree_pullback]
  exact key (algebraicIntersection_mirror X (ha.1 i).contMDiff (hb.1 i).contMDiff)

end FurtherProofs.FloerNaturality
