/-
All realisations of two systems with a common tuple have one parity.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.Diffeomorphism

/-!
# The parity of two systems is well defined

Two realisations of one pair differ by a diffeomorphism of Riemann surfaces that preserves the
complex orientations and carries the circles and the tuple of the one to those of the other, so
they have one parity.

## Main definitions

* `FloerAnalysis.MinusParity.IsDiagramPath`: a regular path of a diagram with one basepoint.

## Main results

* `FloerAnalysis.MinusParity.isWellDefined_isDiagramPath`: all realisations agree.
-/

open scoped Manifold ContDiff ENNReal ComplexConjugate
open Set Function Canon HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusParity

open _root_.FloerAnalysis _root_.FloerAnalysis.MinusParity
open FurtherProofs.RationalSurgery

/-- A regular path of nearly symmetric structures for analytic data of a diagram with one
basepoint. -/
inductive IsDiagramPath : {n : ℕ} → (C : Target) → (Fin n → Circle → C.Surface) →
    (Fin n → Circle → C.Surface) → C.Path n → Prop
  | intro [Fact (1 ≤ (3 : ℝ≥0∞))] (D : PointedDiagram) (hk : D.k = 1) (A : AnalyticData D)
      (J : D.target.Path D.d) (hJ : A.IsPath J) (hreg : D.IsMinusRegular 3 J) :
      IsDiagramPath D.target D.lower D.upper J

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

/-- Some pair of vectors at a point has positive area. -/
theorem exists_area_pos (o : Canon.ManifoldOrientation (𝓡 2) F) (p : F) :
    ∃ u v, 0 < area o p u v := by
  set om := (o.orient p).someVector.domDomCongr (finCongr finrank_euclideanSpace_fin) with hom
  have h0 : om ≠ 0 := fun h => Module.Ray.someVector_ne_zero (o.orient p)
    ((AlternatingMap.domDomCongr_eq_zero_iff _ _).1 h)
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h0
  have e : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  rcases lt_or_gt_of_ne hv with h | h
  · refine ⟨v 1, v 0, ?_⟩
    have e' : v ∘ Equiv.swap 0 1 = ![v 1, v 0] := funext fun i => by fin_cases i <;> rfl
    have hs := om.map_swap v (show (0 : Fin 2) ≠ 1 by decide)
    rw [e'] at hs
    show 0 < om ![v 1, v 0]
    rw [hs]
    simpa using h
  · refine ⟨v 0, v 1, ?_⟩
    show 0 < om ![v 0, v 1]
    rw [← e]
    simpa using h

/-- The change of one positive map to another preserves the complex orientations. -/
theorem IsPositive.isOrientationPreservingOn_trans {o : Canon.ManifoldOrientation (𝓡 2) F}
    {C C' : Target}
    {e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface} {e' : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C'.Surface}
    (he : IsPositive o e) (he' : IsPositive o e') :
    IsOrientationPreservingOn (⇑(e.symm.trans e')) univ := by
  intro q _
  obtain ⟨p, rfl⟩ := e.surjective q
  obtain ⟨u, v, huv⟩ := exists_area_pos o p
  set g : C.Surface → C'.Surface := ⇑(e.symm.trans e')
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (e p)
  have hcomp : g ∘ e = e' := funext fun r => congrArg e' (e.symm_apply_apply r)
  have hM : ∀ w, differential (𝓡 2) 𝓘(ℝ, ℂ) e' p w = M (differential (𝓡 2) 𝓘(ℝ, ℂ) e p w) :=
    fun w => by
      have := mfderiv_comp p ((e.symm.trans e').contMDiff.mdifferentiable (by simp) (e p))
        (e.contMDiff.mdifferentiable (by simp) p)
      rw [hcomp] at this
      exact ContinuousLinearMap.ext_iff.1 this w
  have h' := he' p u v huv
  rw [hM, hM, im_conj_map_mul] at h'
  exact pos_of_mul_pos_left h' (he p u v huv).le

/-- A realisation by a diagram has the parity of another one carried to it. -/
theorem parity_eq_of_isDiagramPath [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram} (hk : D.k = 1)
    (A : AnalyticData D) {J : D.target.Path D.d} (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J)
    {C : Target} {a b : Fin n → Circle → C.Surface} {J' : C.Path n}
    (hgood : IsDiagramPath C a b J') (hn : n = D.d)
    (g : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface) (hg : IsOrientationPreservingOn g univ)
    (hl : range (fun i => range (g ∘ D.lower i)) = range (range ∘ a))
    (hu : range (fun i => range (g ∘ D.upper i)) = range (range ∘ b))
    (x : D.Generator) (x' : Degeneration.Gen a b)
    (hx : ∀ p : Fin D.d → D.Surface, SymmetricProductSpace.mk p = x.1 →
      SymmetricProductSpace.mk (g ∘ p ∘ Fin.cast hn) = x'.1) :
    Degeneration.parity a b J' x' = Degeneration.parity D.lower D.upper J x := by
  cases hgood with
  | intro D' hk' A' J' hJ' hr' =>
    exact Degeneration.parity_eq_of_diffeomorph hk hk' g hg hl hu A hJ hr A' hJ' hr' hn x x' hx

/-- **The parity of two systems is well defined**: all realisations by regular paths of diagrams
with one basepoint agree. -/
theorem isWellDefined_isDiagramPath (o : Canon.ManifoldOrientation (𝓡 2) F) :
    IsWellDefined (n := n) (fun C a b J => IsDiagramPath C a b J) o := by
  intro α β Z R R'
  obtain ⟨C, e, he, a, b, ha, hb, -, J, hgood, x, hx⟩ := R
  obtain ⟨C', e', he', a', b', ha', hb', -, J', hgood', x', hx'⟩ := R'
  show Degeneration.parity a b J x = Degeneration.parity a' b' J' x'
  cases hgood with
  | intro D hk A J hJ hr =>
    set g : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.Surface := e.symm.trans e'
    have hrange : ∀ {c : Fin D.d → Circle → D.Surface} {c' : Fin D.d → Circle → C'.Surface}
        {γ : Fin D.d → SimpleClosedCurve (𝓡 2) F},
        IsImageFamily (C := D.target) e γ c → IsImageFamily e' γ c' →
        range (fun i => range (g ∘ c i)) = range (range ∘ c') := by
      intro c c' γ h h'
      refine congrArg range (funext fun i => ?_)
      rw [Function.comp_apply, h'.range_eq, range_comp, h.range_eq, ← image_comp]
      exact image_congr fun r _ => congrArg e' (e.symm_apply_apply r)
    refine (parity_eq_of_isDiagramPath hk A hJ hr hgood' rfl g
      (he.isOrientationPreservingOn_trans he') (hrange ha ha') (hrange hb hb') x x'
      fun p hp => ?_).symm
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p (⇑e ∘ Z)).1 (hp.trans hx)
    rw [hx']
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun k => ?_⟩
    have hk' := congrFun hσ k
    simp only [Function.comp_apply, Fin.cast_eq_self] at hk' ⊢
    rw [← hk']
    exact (congrArg e' (e.symm_apply_apply (Z k))).symm

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusParity

end
