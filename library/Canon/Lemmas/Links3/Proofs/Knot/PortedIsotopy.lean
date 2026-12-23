/-
Ambient isotopy of subsets and of parametrised knots: the ported versions and the official ones.
-/
import Canon.Knot.TameLink
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Pushes
import Canon.Lemmas.Links3.Proofs.Manifold.AmbientIsotopy
import Canon.Lemmas.Port.Compare.OrientedIsotopy
import Canon.Lemmas.Port.Manifold.Isotopy

/-!
# Ported isotopies

`Port.AreAmbientIsotopic` and `Port.AreAmbientIsotopicParametrized` ask for an isotopy of the space
that carries a subset onto another, or a parametrised knot to another with the parameters.  The
first agrees with `Knot.AmbientIsotopic` on manifolds.  The second agrees with ambient isotopy of
oriented knots, which allows changes of parameter, as soon as the second knot is the core of a tube:
a change of parameter of the core extends over the tube.

## Main results

* `Published3.Links.PortedIsotopy.areAmbientIsotopic_iff`
* `Published3.Links.PortedIsotopy.exists_isotopicB_core`: changes of parameter extend over tubes.
* `Published3.Links.PortedIsotopy.areAmbientIsotopicParametrized_iff`
-/

open Set Topology unitInterval

namespace Published3.Links.PortedIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- **Ambient isotopy of subsets.**  Two subsets of a locally compact and locally connected
Hausdorff space, in particular of a manifold, are ambient isotopic in the ported sense exactly when
they are in the official one. -/
theorem areAmbientIsotopic_iff [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X]
    {A B : Set X} : Port.AreAmbientIsotopic A B ↔ Knot.AmbientIsotopic A B :=
  Links.areAmbientIsotopic_iff

variable [CompactSpace X] [T2Space X]

/-- A change of parameter of the core of a tube that keeps the direction extends to an isotopy of
the space. -/
theorem exists_isotopicB_core {f : Circle × ℂ → X} (hf : IsOpenEmbedding f) (φ : Circle ≃ₜ Circle)
    (hφ : (φ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle)) :
    ∃ P : X ≃ₜ X, (Homeomorph.refl X).IsotopicB P ∧ ∀ z, P (f (z, 0)) = f (φ z, 0) := by
  obtain ⟨F⟩ := Knot.circle_isotopicB_refl_of_homotopic_id' φ hφ
  have hF : ∀ t : I, IsHomeomorph fun z => F (t, z) := fun t => F.prop' t
  have hF0 : ∀ z, F (0, z) = z := F.apply_zero
  -- the turn dies out towards the boundary of the tube
  let c : I → ℂ → I := fun t w => projIcc 0 1 zero_le_one (t * (1 - ‖w‖))
  let g : I → Circle × ℂ → Circle × ℂ := fun t p => (F (c t p.2, p.1), p.2)
  have hb : ∀ t, Function.Bijective (g t) := fun t => by
    refine ⟨fun ⟨z, w⟩ ⟨z', w'⟩ h => ?_, fun ⟨z, w⟩ => ?_⟩
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
      exact Prod.ext ((hF _).injective h1) rfl
    · obtain ⟨z', hz⟩ := (hF (c t w)).surjective z
      exact ⟨(z', w), Prod.ext hz rfl⟩
  have hS : ∀ t p, p ∉ univ ×ˢ Metric.closedBall (0 : ℂ) 1 → g t p = p := fun t p hp => by
    have h1 : 1 < ‖p.2‖ := by simpa using hp
    have h2 : c t p.2 = 0 :=
      projIcc_of_le_left _ (mul_nonpos_of_nonneg_of_nonpos t.2.1 (by linarith))
    exact Prod.ext ((congrArg (fun u => F (u, p.1)) h2).trans (hF0 _)) rfl
  obtain ⟨P, hP, h0, hPf, -⟩ := BordismPresentation.Surgery.exists_family_extend hf (g := g)
    (by fun_prop) hb
    (fun p => Prod.ext ((congrArg (fun u => F (u, p.1)) (by simp [c])).trans (hF0 _)) rfl)
    (isCompact_univ.prod (isCompact_closedBall 0 1)) hS
  refine ⟨P 1, ⟨⟨⟨⟨fun p => P p.1 p.2, hP⟩, DFunLike.congr_fun h0, fun x => rfl⟩,
    fun t => (P t).isHomeomorph⟩⟩, fun z => ?_⟩
  rw [hPf, ← show F (1, z) = φ z from F.apply_one z]
  simp [g, c]

/-- **Ambient isotopy of parametrised knots.**  In a compact Hausdorff space let `γ'` be the core of
a tube.  Then an isotopy of the space carries `γ` to `γ'` with its parameter exactly when `γ` and
`γ'` are ambient isotopic as oriented knots in the official sense. -/
theorem areAmbientIsotopicParametrized_iff {γ γ' : Circle → X} {f : Circle × ℂ → X}
    (hf : IsOpenEmbedding f) (hγ' : ∀ z, f (z, 0) = γ' z) :
    Port.AreAmbientIsotopicParametrized γ γ' ↔
      Knot.OrientedLinkAmbientIsotopic (fun (_ : Fin 1) t => γ (Circle.exp t))
        fun _ t => γ' (Circle.exp t) := by
  constructor
  · rintro ⟨h, hh, he⟩
    exact ⟨h, .refl _, fun _ => .refl _, hh.isotopicB, fun _ _ => rfl, fun _ _ => he _⟩
  · rintro ⟨g, s, θ, hg, hθ, he⟩
    obtain ⟨P, hP, hPφ⟩ := exists_isotopicB_core hf
      (Circle.homeomorphOfOrderIso (θ 0).symm (Circle.orderIso_symm_add_two_pi (hθ 0)))
      (Circle.homotopic_homeomorphOfOrderIso _ _)
    refine ⟨g.trans P, Port.AreIsotopic.trans_congr
      (Port.areIsotopic_iff_isotopicB_of_compactSpace.2 hg)
      (Port.areIsotopic_iff_isotopicB_of_compactSpace.2 hP), fun z => ?_⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h1 : g (γ (Circle.exp t)) = γ' (Circle.exp (θ 0 t)) := he 0 t
    show P (g (γ (Circle.exp t))) = _
    rw [h1, ← hγ', hPφ, Circle.homeomorphOfOrderIso_exp, OrderIso.symm_apply_apply, hγ']

end Published3.Links.PortedIsotopy
