/-
The system of a structure on the surface of a diagram, carried to that of a pair of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ChosenCircles

/-!
# Structures and pairs of handlebodies

A diagram with generators of a `Spin^c` structure has a pair of handlebodies on each based surface
on which its own surface is read.  On the surface of any other diagram that is read there, the
transitive system of the structure is a part of that of the pair.

## Main results

* `FurtherProofs.FloerNaturality.IsDiagramPair.isCarriedSystem`: the systems.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FloerTheory.AbsoluteGrading Manifold3
open FloerAnalysis.Isotopy
open FloerTheory.TriangleEdges (windingSpan_eq_of_areEquivalentFamilies)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X : BasedThreeManifold} {s : X.SpinClass} {B : AnalyticDiagram X.orientation}
  {hg : 0 < B.genus + 1 - 1} {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ} {F : BasedSurface}
  {d : B.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F} {E : PointedDiagram}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}

/-- **The label of a pair** is that of the generators of the structure. -/
theorem IsDiagramPair.exists_forall_hasLabel (h : IsDiagramPair s B d P)
    (hne : (B.spinGenerators s).Nonempty) (hg : 0 < B.genus + 1 - 1) :
    ∃ κ, P.label = chernLabel P.lower P.upper κ ∧
      (∀ x ∈ B.spinGenerators s,
        HasLabel (pullback (d.toHomeomorph : C(B.Surface, F)) κ) B.lower B.upper B.basepoint x.1) ∧
      ∀ {a b : CircleFamily (AnalyticBridge.pointed B hg)}, IsRelatedPair hg a b →
        ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b), x ∈ spinTuples s B a b →
          HasLabel (pullback (d.toHomeomorph : C(B.Surface, F)) κ) a b B.basepoint x := by
  obtain ⟨κ, hκ, hl⟩ := h.exists_label
  obtain ⟨κ', hκ'⟩ := FurtherProofs.FloerNaturality.exists_forall_hasLabel (B := B)
    (by omega) hne
  obtain ⟨x₀, hx₀⟩ := hne
  have hS := (AnalyticBridge.pointed B hg).isOfType
  have := hS.compactSpace
  have : Nonempty B.Surface := ⟨B.basepoint⟩
  have hat : ∀ {a : CircleFamily (AnalyticBridge.pointed B hg)},
      IsDiagramFamily (AnalyticBridge.pointed B hg) a → IsAttachingFamily a B.basepoint :=
    fun ha => isAttachingFamily_of_isDiagramFamily (D := AnalyticBridge.pointed B hg) rfl ha
      (0 : Fin 1)
  refine ⟨κ, hκ, hl, fun {a b} hr x hx hxs => ?_⟩
  have ha := hat hr.lower
  have hb := hat hr.upper
  refine (hκ' hr.isPointed hS ha hb hr.crosses x hx hxs).congr ha.isCurveFamily hb.isCurveFamily
    hr.crosses (fun k => (ha.1 k).isEmbedding) (fun k => (hb.1 k).isEmbedding) fun L hL => ?_
  rw [← windingSpan_eq_of_areEquivalentFamilies hr.lower_rel,
    ← windingSpan_eq_of_areEquivalentFamilies hr.upper_rel] at hL
  have ha₀ := hat (isDiagramFamily_lower (AnalyticBridge.pointed B hg))
  have hb₀ := hat (isDiagramFamily_upper (AnalyticBridge.pointed B hg))
  exact (hκ' B.isDiagram.isPointed hS ha₀ hb₀ (AnalyticBridge.pointed B hg).crosses _ x₀.2
    hx₀).eqOn hS ha₀ hb₀ (AnalyticBridge.pointed B hg).crosses x₀.2 (hl x₀ hx₀) hL

/-- **The system of a structure** is a part of that of the pair of handlebodies. -/
theorem IsDiagramPair.isCarriedSystem (h : IsDiagramPair s B d P)
    (hne : (B.spinGenerators s).Nonempty) (hχ : IsChernFunction B.inclusion X.orientation s χ)
    (hk : E.k = 1) (he : F.IsReadOn (E.w m) e) :
    IsCarriedSystem (P := AnalyticBridge.pointed B hg) (d.trans e.symm) (0 : Fin 1) (spinTuples s B)
      (fun {_} => IsGuardedSetting χ (0 : Fin 1) B.lower B.upper) B.lower B.upper m
      (pairTuples e m P) (IsPairSetting e m P) (bodyCircles e m P.lower)
      (bodyCircles e m P.upper) := by
  obtain ⟨κ, hκ, hl, hlab⟩ := h.exists_forall_hasLabel hne hg
  obtain ⟨x₀, hx₀⟩ := hne
  set D := AnalyticBridge.pointed B hg
  set Φ := d.trans e.symm with hΦd
  have hde : ∀ x, e (Φ x) = d x := fun x => e.apply_symm_apply _
  have hΦ : IsOrientationPreservingOn Φ univ := h.isReadOn.isOrientationPreservingOn he
  have hw : Φ (D.w (0 : Fin 1)) = E.w m := by
    refine e.injective ((hde _).trans ?_)
    exact h.isReadOn.map_point.trans he.map_point.symm
  have hdE : E.d = D.d := by
    have h1 := E.isOfType.genus_unique (D.isOfType.of_homeomorph Φ.toHomeomorph)
    have h2 := E.d_add_one
    have h3 := D.d_add_one
    have h4 : D.k = 1 := rfl
    omega
  have hpull : pullback (Φ.toHomeomorph : C(D.Surface, E.Surface))
      (pullback (e.toHomeomorph : C(E.Surface, F)) κ) =
        pullback (d.toHomeomorph : C(B.Surface, F)) κ := by
    rw [← pullback_comp]
    exact congrArg (pullback · κ) (ContinuousMap.ext hde)
  -- circles of one side
  have hside : ∀ {V : Body F} {a₀ a : CircleFamily D} {a' : CircleFamily E}, V.IsReadBy d a₀ →
      IsDiagramFamily D a₀ → AreEquivalentFamilies B.basepoint a₀ a → IsDiagramFamily E a' →
      (range fun k => range (Φ ∘ a k)) = range (range ∘ a') →
        AreEquivalentFamilies (E.w m) (bodyCircles e m V) a' := by
    intro V a₀ a a' hV ha₀ hr ha' hc
    have h1 := isDiagramFamily_imageCircles hdE rfl hk hw ha₀
    obtain ⟨σ, hσ⟩ := exists_equiv_of_carried ha₀ h1 (range_imageCircles hdE a₀)
    exact ((hV.of_carried hde hσ).areEquivalentFamilies_bodyCircles hk he
      h1.isSmoothEmbedding).trans (areEquivalentFamilies_of_image hdE hk hw hr h1 ha'
        (range_imageCircles hdE a₀) hc)
  have hlower := fun {a a'} => hside (a := a) (a' := a') h.lower (isDiagramFamily_lower D)
  have hupper := fun {a a'} => hside (a := a) (a' := a') h.upper (isDiagramFamily_upper D)
  refine ⟨hlower, hupper, fun {N f c c' T T'} hs hc' hc => ?_, fun {a b a' b'} ha hb hab hra hrb ha'
    hb' hca hcb x y hx hxs hxy => ?_⟩
  · have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := D.isOfType
    have := hS.compactSpace
    obtain ⟨χ₁, hχ₁⟩ := exists_isClassPairing hS (isAttachingFamily_of_isDiagramFamily
      (D := D) rfl (isDiagramFamily_lower D) (0 : Fin 1))
        (pullback (d.toHomeomorph : C(B.Surface, F)) κ)
    refine ⟨_, ⟨κ, hκ, IsClassPairing.of_carried hΦ (hpull ▸ hχ₁)⟩, ?_, hs.disjoint,
      fun a ha => hlower (hs.lower a ha) (hc' a) (hc a),
      fun a ha => hupper (hs.upper a ha) (hc' a) (hc a),
      AreGuarded.of_carried hdE hw (hs.isGuarded.congr hs.lower hs.upper fun u hu₁ hu₂ =>
        hχ.eq_of_hasLabel hg hx₀ (hl x₀ hx₀) hχ₁ hu₁ hu₂) hc⟩
    exact areFamilies_of_range_eq hs.areFamilies.multi (Φ := Φ.symm)
      (MOV.isOrientationPreservingOn_symm hΦ) hc' fun a => range_range_symm_comp Φ.toEquiv (hc a)
  · refine ⟨κ, hκ, HasLabel.of_carried hΦ rfl hk hw ha hb hab ha' hb' hca hcb hx hxy ?_⟩
    rw [hpull]
    exact hlab ⟨⟨ha, hb, hab⟩, hra, hrb⟩ x hx hxs

end FurtherProofs.FloerNaturality
