/-
Isotopic doubly pointed diagrams have equivalent minus complexes, given short steps.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FloerAnalysis.ISO.FourMoves
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Valid

/-!
# The minus complex along an isotopy

An isotopy of doubly pointed diagrams is traced through short steps as for the hat complex.  All
the diagrams met on the way are valid, so each has good paths and relative gradings, and the
equivalences up to shifts compose.

## Main definitions

* `FloerAnalysis.MinusMoves.IsotopyInputs`: what is needed of paths and of single steps.

## Main results

* `FloerAnalysis.MinusMoves.areEquivalentForGoodPaths_of_isIsotopic`: isotopic diagrams.
-/

open Set HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open Isotopy
open FloerAnalysis.BP (MarkedDiagram)

variable (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop)

/-- What the invariance under isotopies takes from other results: good paths are generic and
relative gradings exist on valid diagrams, biholomorphisms and the interchange of the families
keep the complexes, and so does a short step between valid diagrams with a witness. -/
structure IsotopyInputs : Prop where
  /-- Good paths are generic. -/
  generic : ∀ P : DoublyPointed, P.IsValid → ∀ A : AnalyticData P.D,
    A.HoldsForGenericPath (Good P A)
  /-- Relative gradings exist. -/
  gradings : ∀ P : DoublyPointed, P.IsValid → ∃ M L, P.IsRelativeGrading M L
  /-- Biholomorphisms that carry circles and points. -/
  biholomorphism : ∀ (P Q : DoublyPointed) (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface),
    range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower) →
    range (fun i => range (e ∘ P.D.upper i)) = range (range ∘ Q.D.upper) →
    e (P.D.w P.m) = Q.D.w Q.m → e P.z = Q.z → P.IsValid → Q.IsValid →
    P.AreEquivalentForGoodPaths Good Q
  /-- The families interchanged. -/
  dual : ∀ P Q : DoublyPointed, P.IsValid → Q.IsValid →
    P.dual.AreEquivalentForGoodPaths Good Q.dual → P.AreEquivalentForGoodPaths Good Q
  /-- One short step. -/
  step : ∀ (P : DoublyPointed) (Q : Set P.D.Surface) (c c' : Fin P.D.d → Circle → P.D.Surface)
    (hc : IsDiagramFamily P.D c) (hc' : IsDiagramFamily P.D c')
    (hx : CurveFamily.Crosses P.D.lower c) (hx' : CurveFamily.Crosses P.D.lower c')
    (G : Fin P.D.d → ℝ × ℝ → P.D.Surface),
    Q.Finite → IsCircleWitness (range P.D.w) Q P.D.lower c →
    IsBandFamily (range P.D.w ∪ {P.z} ∪ Q) G → (∀ i, range (c i) = range fun t => G i (t, 0)) →
    (∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t)) →
    (∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet P.D.lower) →
    P.z ∉ circleSet P.D.lower →
    DoublyPointed.IsValid ⟨withCircles (isDiagramFamily_lower P.D) hc hx, P.m, P.k_eq_one, P.z⟩ →
    DoublyPointed.IsValid ⟨withCircles (isDiagramFamily_lower P.D) hc' hx', P.m, P.k_eq_one, P.z⟩ →
    DoublyPointed.AreEquivalentForGoodPaths Good
      ⟨withCircles (isDiagramFamily_lower P.D) hc hx, P.m, P.k_eq_one, P.z⟩
      ⟨withCircles (isDiagramFamily_lower P.D) hc' hx', P.m, P.k_eq_one, P.z⟩

/-- A doubly pointed diagram as a marked diagram. -/
@[reducible] def toMarked (P : DoublyPointed) : MarkedDiagram := ⟨P.D, {P.z}⟩

/-- A marked diagram comes from a valid doubly pointed one. -/
def IsValidMarked (X : MarkedDiagram) : Prop :=
  ∃ P : DoublyPointed, toMarked P = X ∧ P.IsValid

/-- Two marked diagrams are both valid or neither, and valid ones have equivalent minus
complexes for good paths. -/
structure SameMinus (X Y : MarkedDiagram) : Prop where
  /-- Both are valid or neither. -/
  valid_iff : IsValidMarked X ↔ IsValidMarked Y
  /-- The complexes are equivalent. -/
  equiv : ∀ P Q : DoublyPointed, toMarked P = X → toMarked Q = Y → P.IsValid → Q.IsValid →
    P.AreEquivalentForGoodPaths Good Q

variable {Good}

/-- A move from a valid marked diagram leads to one. -/
theorem IsValidMarked.of_isMove {X Y : MarkedDiagram} (h : IsValidMarked X)
    (hm : PointedDiagram.IsMove X.1 (X.2 : Set X.1.Surface) Y.1 (Y.2 : Set Y.1.Surface)) :
    IsValidMarked Y := by
  obtain ⟨P, rfl, hP⟩ := h
  obtain ⟨E, s⟩ := Y
  rw [Finset.coe_singleton] at hm
  obtain ⟨⟨E', m, hk, q⟩, hQ⟩ := P.exists_of_isMove hm
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hQ
  have hs : s = {q} :=
    Finset.coe_injective (by rw [Finset.coe_singleton]; exact (eq_of_heq h2).symm)
  subst hs
  exact ⟨⟨E', m, hk, q⟩, rfl, hP.of_isMove (by rwa [Finset.coe_singleton] at hm)⟩

/-- Marked diagrams one move apart are valid together. -/
theorem isValidMarked_iff_of_isMove {X Y : MarkedDiagram}
    (hm : PointedDiagram.IsMove X.1 (X.2 : Set X.1.Surface) Y.1 (Y.2 : Set Y.1.Surface)) :
    IsValidMarked X ↔ IsValidMarked Y :=
  ⟨fun h => h.of_isMove hm, fun h => h.of_isMove (MOV.isMove_symm hm)⟩

/-- A marked diagram is valid exactly when the one with the families interchanged is. -/
theorem isValidMarked_dual_iff (D : PointedDiagram) (z : Finset D.Surface) :
    IsValidMarked ⟨Duality.dual D, z⟩ ↔ IsValidMarked ⟨D, z⟩ := by
  constructor
  · rintro ⟨⟨E, m, hk, q⟩, h, hP⟩
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h2
    exact ⟨⟨D, m, hk, q⟩, rfl, (DoublyPointed.isValid_dual_iff (P := ⟨D, m, hk, q⟩)).1 hP⟩
  · rintro ⟨⟨E, m, hk, q⟩, h, hP⟩
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h2
    exact ⟨DoublyPointed.dual ⟨E, m, hk, q⟩, rfl, DoublyPointed.isValid_dual_iff.2 hP⟩

/-- **The relation of valid diagrams with equivalent minus complexes can be traced through
isotopies.** -/
theorem isMoveRelation_sameMinus (I : IsotopyInputs Good) : IsMoveRelation (SameMinus Good) where
  symm h := ⟨h.valid_iff.symm, fun P Q hP hQ hvP hvQ => (h.equiv Q P hQ hP hvQ hvP).symm⟩
  trans {X Y Z} h h' := by
    refine ⟨h.valid_iff.trans h'.valid_iff, fun P S hP hS hvP hvS => ?_⟩
    obtain ⟨R, hR, hvR⟩ := h.valid_iff.1 ⟨P, hP, hvP⟩
    obtain ⟨B⟩ := Diag.nonempty_analyticData R.D
    obtain ⟨J, hJ, -⟩ := B.toNearlySymmetricData.exists_of_holdsForGenericPath
      (I.generic R hvR B) (I.generic R hvR B)
    exact (h.equiv P R hP hR hvP hvR).trans (h'.equiv R S hR hS hvR hvS) ⟨B, J, hJ⟩
      (I.gradings R hvR)
  biholomorphism {D D'} e hl hu hw {z z'} hez _ _ := by
    have he : D.IsPointedDiffeomorphism D' (Transport.realMap e) :=
      ⟨fun x _ => BP.det_mfderiv_pos_of_complex (e.contMDiff.mdifferentiable (by simp) x)
        (e.mfderivToContinuousLinearEquiv (by simp) x).injective, hl, hu, hw⟩
    refine ⟨isValidMarked_iff_of_isMove (Or.inl ⟨Transport.realMap e, he, hez⟩),
      fun P Q hP hQ hvP hvQ => ?_⟩
    obtain ⟨E, m, hk, q⟩ := P
    obtain ⟨E', m', hk', q'⟩ := Q
    obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 hP
    obtain ⟨rfl, hq'⟩ := Sigma.mk.inj_iff.1 hQ
    obtain rfl := eq_of_heq hq
    obtain rfl := eq_of_heq hq'
    refine I.biholomorphism _ _ e hl hu ?_ (by simpa using hez) hvP hvQ
    obtain ⟨i, hi⟩ := hw.subset (mem_image_of_mem e (mem_range_self m))
    exact hi.symm.trans (congrArg E'.w (Fin.ext (by
      have h1 : (i : ℕ) < E'.k := i.isLt
      have h2 : (m' : ℕ) < E'.k := m'.isLt
      change E'.k = 1 at hk'
      show (i : ℕ) = (m' : ℕ)
      omega)))
  dual {D D' z z'} h := by
    refine ⟨(isValidMarked_dual_iff D z).symm.trans
      (h.valid_iff.trans (isValidMarked_dual_iff D' z')), fun P Q hP hQ hvP hvQ => ?_⟩
    obtain ⟨E, m, hk, q⟩ := P
    obtain ⟨E', m', hk', q'⟩ := Q
    obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 hP
    obtain ⟨rfl, hq'⟩ := Sigma.mk.inj_iff.1 hQ
    obtain rfl := eq_of_heq hq
    obtain rfl := eq_of_heq hq'
    exact I.dual _ _ hvP hvQ (h.equiv _ _ rfl rfl (DoublyPointed.isValid_dual_iff.2 hvP)
      (DoublyPointed.isValid_dual_iff.2 hvQ))

/-- A short step keeps the relation. -/
theorem isStepInvariant_sameMinus (I : IsotopyInputs Good) :
    IsStepInvariant (SameMinus Good) := by
  intro D z Q c c' hc hc' hx hx' G hQ hwit hG h0 h1 hoff hz
  obtain ⟨F, hF, hF0, hF1, ht⟩ := hG.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := (1 / 4, 0))
    (by simp) (by norm_num)
  have hiso : PointedDiagram.IsIsotopic (withCircles (isDiagramFamily_lower D) hc hx)
      (z : Set D.Surface) (withCircles (isDiagramFamily_lower D) hc' hx') (z : Set D.Surface) := by
    refine ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_id _,
      ⟨fun i p => D.lower i p.2, fun i =>
          (D.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_snd,
        rfl, rfl, fun _ _ => ⟨fun i => ⟨D.lower_isSmoothEmbedding i, ?_⟩, D.lower_disjoint⟩⟩,
      ⟨F, hF, hF0.trans ?_, hF1.trans ?_, fun t hI => ⟨fun i => ⟨((ht t hI).1 i).1,
        ((ht t hI).1 i).2.mono_right subset_union_left⟩, (ht t hI).2⟩⟩⟩
    · refine disjoint_left.2 fun p hp hp' => ?_
      rcases hp' with ⟨k, rfl⟩ | hp'
      exacts [D.w_notMem k (Or.inl (mem_iUnion.2 ⟨i, hp⟩)), hz p hp' (mem_iUnion.2 ⟨i, hp⟩)]
    · exact congrArg range (funext fun i => (hG.range_bandCurve_zero i).trans (h0 i).symm)
    · exact congrArg range (funext fun i => by
        show range (bandCurve G (1 / 4, 0) i) = range (c' i)
        rw [hG.range_bandCurve, h1]
        simp [wave])
  refine ⟨isValidMarked_iff_of_isMove (Or.inr (Or.inl hiso)), fun P R hP hR hvP hvR => ?_⟩
  obtain ⟨E, m, hk, q⟩ := P
  obtain ⟨E', m', hk', q'⟩ := R
  obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 hP
  obtain ⟨rfl, hq'⟩ := Sigma.mk.inj_iff.1 hR
  obtain rfl := eq_of_heq hq
  obtain rfl : q = q' := Finset.singleton_inj.1 (eq_of_heq hq').symm
  obtain rfl : m = m' := Fin.ext (by omega)
  exact I.step ⟨D, m, hk, q⟩ Q c c' hc hc' hx hx' G hQ hwit (by simpa using hG) h0 h1 hoff
    (hz q (Finset.mem_singleton_self q)) hvP hvR

/-- **Isotopic doubly pointed diagrams have equivalent minus complexes**, for all data and good
paths. -/
theorem areEquivalentForGoodPaths_of_isIsotopic (I : IsotopyInputs Good) {P Q : DoublyPointed}
    (hP : P.IsValid) (h : P.D.IsIsotopic {P.z} Q.D {Q.z}) :
    P.AreEquivalentForGoodPaths Good Q := by
  have hQ : Q.IsValid := (DoublyPointed.isValid_iff_of_isIsotopic h).1 hP
  exact ((isMoveRelation_sameMinus I).of_isIsotopic (isStepInvariant_sameMinus I)
    hP.isRigid.notMem_range hP.isAdmissible hQ.isAdmissible (by simpa using h)).equiv P Q rfl rfl
      hP hQ

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

end
