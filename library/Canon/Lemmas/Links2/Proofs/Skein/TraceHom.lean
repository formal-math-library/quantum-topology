/-
The trace homomorphisms from skein algebras to coordinate rings of character varieties.
-/
import Canon.Lemmas.Links2.Proofs.Skein.ClassicalShadow
import Canon.Lemmas.Links2.Proofs.Spin.SpinStructure
import Canon.Lemmas.Skein.ChebyshevFrobenius.InteriorGenerators
import Canon.Lemmas.Skein.TraceHomCurve
import Canon.Other.Proofs.Skein.TraceHom
import Canon.Published2.CharacterTrace

/-!
# Trace homomorphisms of skein algebras

At `A = -1` and at `A = 1` the skein algebra of a connected oriented surface maps to the coordinate
ring of its `SL₂(ℂ)`-character variety.  In the proofs such a trace homomorphism is given by its
values at all simple closed curves, also those that touch the boundary.  Officially it is given at
`A = -1` by its values at all framed knots, and at `A = 1` by its values at the simple closed curves
in the interior.  Under the isomorphism of the two skein algebras these are the same homomorphisms,
on every surface, with or without boundary and corners.

## Main results

* `Published2.Links.CharacterTrace.isSpinTraceHom_iff`: the trace homomorphism of a spin structure.
* `Published2.Links.CharacterTrace.isTraceHom_iff`: the trace homomorphism at `A = -1`.
* `Published2.Links.CharacterTrace.isTraceHom_one_iff`: at `A = 1` the trace homomorphisms of the
  proofs are those of all spin structures.
* `Published2.Links.CharacterTrace.eq_neg_one_or_eq_one`: there are no others.
-/

open scoped Manifold ContDiff
open Set Manifold CharacterVariety

noncomputable section

namespace Published2.Links.CharacterTrace

open Skein SkeinBoundary
open Published2.Links.SkeinAlgebra
  (circleMap isInteriorPoint_circleMap onCircle_curveOfCircle exists_interior)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- The trace homomorphisms of the proofs exist at the parameters `-1` and `1` only. -/
theorem eq_neg_one_or_eq_one {o : Canon.ManifoldOrientation I F} {A : ℂˣ} {x : F}
    {e : Canon.SkeinAlgebra o ℂ A →ₐ[ℂ]
      Canon.CharacterVariety.coordinateRing (FundamentalGroup F x)}
    (h : Canon.SkeinAlgebra.IsTraceHom x e) : A = -1 ∨ A = 1 :=
  h.2.2.imp And.left fun ⟨_, _, h⟩ => h.1

variable [T2Space F] [SecondCountableTopology F] [ConnectedSpace F] (o : Manifold.Orientation I F)
  (x : F)

/-- **The trace homomorphisms of a spin structure agree.**  A homomorphism from the skein algebra of
a connected oriented surface at `A = 1` to the coordinate ring of the character variety is the trace
homomorphism of a spin structure in the sense of the proofs exactly when it is so officially. -/
theorem isSpinTraceHom_iff [hF : Fact (Module.finrank ℝ E = 2)] {v₀ : PuncturedTangentBundle I F}
    (σ : Canon.SpinStructure v₀)
    (e : SkeinAlgebra o ℂ 1 →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)) :
    Canon.SkeinAlgebra.IsSpinTraceHom x σ (e.comp (algebraEquiv o hF.out ℂ 1).toAlgHom) ↔
      CharacterTrace.IsSpinTraceHom o x (Spin.spinStructureEquiv v₀ σ) e := by
  constructor
  · rintro ⟨-, -, h⟩ K hinj hK hreg hint g g' hg hg'
    let γ := SkeinAlgebra.curveOfCircle K hinj hK hreg
    have hγ : Surface.onCircle γ = K := onCircle_curveOfCircle hinj hK hreg
    have hv : Surface.tangentLift γ = PuncturedTangentBundle.tangentLift K hK hreg :=
      ContinuousMap.ext fun z =>
        Subtype.ext (congrArg (fun f => PuncturedTangentBundle.circleVelocity f z) hγ)
    have h1 := h γ g g' ((Topology.loopRepresents_iff_representsLoop fun _ => rfl).2 hg)
      ((Surface.loopRepresents_velocityLift_iff γ).2 (hv ▸ hg'))
    rw [← hγ, Surface.range_onCircle, ← algebraEquiv_skein o hF.out ℂ 1 γ]
    exact h1
  · intro h
    refine ⟨rfl, hF.out, fun γ g g' hg hg' => ?_⟩
    obtain ⟨δ, hint, hclass, hδ, hδ'⟩ := exists_interior γ
    have h1 := h (circleMap δ) (Surface.injective_onCircle δ) (Surface.contMDiff_onCircle_exp δ)
      (Surface.mfderiv_onCircle_exp_ne_zero δ) (isInteriorPoint_circleMap hint) g g'
      ((Topology.loopRepresents_iff_representsLoop (Surface.onCircle_exp δ)).1 (hδ hg))
      ((Surface.loopRepresents_velocityLift_iff δ).1 (hδ' hg'))
    rw [show range (circleMap δ) = δ.range from Surface.range_onCircle δ, ← hclass,
      ← algebraEquiv_skein o hF.out ℂ 1 γ] at h1
    exact h1

/-- **The trace homomorphisms at `A = -1` agree.**  A homomorphism from the skein algebra of a
connected oriented surface at `A = -1` to the coordinate ring of the character variety sends every
simple closed curve to minus its trace function exactly when it sends every framed knot to minus the
trace function of its core. -/
theorem isTraceHom_iff (hF : Module.finrank ℝ E = 2)
    (e : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)) :
    Canon.SkeinAlgebra.IsTraceHom x (e.comp (algebraEquiv o hF ℂ (-1)).toAlgHom) ↔
      CharacterTrace.IsTraceHom o x e := by
  have : PathConnectedSpace F := ChartedSpace.pathConnectedSpace_of_modelWithCorners I F
  constructor
  · rintro ⟨-, -, ⟨-, h⟩ | ⟨_, _, h, -⟩⟩
    · intro K c g hK hg
      refine funext fun χ => ?_
      obtain ⟨_, r, rfl⟩ := χ
      let ev : characterCoordinateRing (FundamentalGroup F x) →ₐ[ℂ] ℂ :=
        (Pi.evalAlgHom ℂ (fun _ => ℂ) (characterMapB r)).comp (Subalgebra.val _)
      have hr : ev.comp e = Skein.SkeinAlgebra.traceHom hF o x r := by
        refine AlgHom.ext_of_adjoin_eq_top (KCF.adjoin_interior_curveClass_eq_top hF o ℂ (-1)) ?_
        rintro _ ⟨c, hinj, hsm, hreg, hint, rfl⟩
        obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x c
        rw [Skein.SkeinAlgebra.traceHom_curveClass hF o x r c hinj hsm hreg hint hg]
        have h1 := h (SkeinAlgebra.curveOfCircle c hinj hsm hreg) g
          ((Topology.loopRepresents_iff_representsLoop fun _ => rfl).2 hg)
        rw [← onCircle_curveOfCircle hinj hsm hreg, Surface.range_onCircle,
          ← algebraEquiv_skein o hF ℂ (-1)]
        exact congrFun h1 (characterMapB r)
      exact (AlgHom.congr_fun hr _).trans (Classical.choose_spec
        (Skein.SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hF o x r).exists K c g hK hg)
    · exact absurd (congrArg Units.val h) (by norm_num)
  · intro h
    refine ⟨hF, this, .inl ⟨rfl, fun γ g hg => ?_⟩⟩
    obtain ⟨δ, hint, hclass, hδ, -⟩ := exists_interior γ
    obtain ⟨K, hK, hc⟩ := KCF.exists_hasCores_curveClass o ℂ (-1) (circleMap δ)
      (Surface.injective_onCircle δ) (Surface.contMDiff_onCircle_exp δ)
      (Surface.mfderiv_onCircle_exp_ne_zero δ) (isInteriorPoint_circleMap hint)
    have h1 := h K _ g hc
      ((Topology.loopRepresents_iff_representsLoop (Surface.onCircle_exp δ)).1 (hδ hg))
    rw [← hK, show range (circleMap δ) = δ.range from Surface.range_onCircle δ, ← hclass,
      ← algebraEquiv_skein o hF ℂ (-1) γ] at h1
    exact h1

/-- **The trace homomorphisms at `A = 1`** in the sense of the proofs are the official trace
homomorphisms of all spin structures. -/
theorem isTraceHom_one_iff [hF : Fact (Module.finrank ℝ E = 2)]
    (e : SkeinAlgebra o ℂ 1 →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)) :
    Canon.SkeinAlgebra.IsTraceHom x (e.comp (algebraEquiv o hF.out ℂ 1).toAlgHom) ↔
      ∃ (v₀ : PuncturedTangentBundle I F) (σ : Surface.SpinStructureB I F v₀),
        CharacterTrace.IsSpinTraceHom o x σ e := by
  constructor
  · rintro ⟨-, -, ⟨h, -⟩ | ⟨v₀, σ, h⟩⟩
    · exact absurd (congrArg Units.val h) (by norm_num)
    · exact ⟨v₀, Spin.spinStructureEquiv v₀ σ, (isSpinTraceHom_iff o x σ e).1 h⟩
  · rintro ⟨v₀, σ, h⟩
    exact ⟨hF.out, ChartedSpace.pathConnectedSpace_of_modelWithCorners I F,
      .inr ⟨v₀, (Spin.spinStructureEquiv v₀).symm σ, (isSpinTraceHom_iff o x _ e).2 h⟩⟩

end Published2.Links.CharacterTrace

end
