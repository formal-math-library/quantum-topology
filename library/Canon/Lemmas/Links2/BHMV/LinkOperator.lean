import Canon.Lemmas.Links2.BHMV.SkeinAction
import Canon.Published2.BHMV.LinkOperator

/-!
# The operators of framed links on the state space of standard handlebodies

## Main results

* `Published2.BHMV.isLinkOperator_iff`: the operators of framed links are those of their classes.
* `Published2.BHMV.existsUnique_isLinkOperator`: every framed link has exactly one operator.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.BHMV

open Export Skein Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {oF : Manifold.Orientation I F} {genera : List ℕ}
  {e : F × ℝ → standardHandlebodies genera}
  {R : Type*} [CommRing R] {A : Rˣ} {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {T : Module.End R (StandardStateSpace genera R A)}

/-- **The operator of a framed link is that of its class.**  An endomorphism `T` of the state space
is the operator of the framed link `L` along a collar of the boundary exactly when it sends the
vector of each skein `u` of the handlebodies to that of `[L] · u`. -/
theorem isLinkOperator_iff [T2Space F]
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e) :
    IsLinkOperator oF e L T ↔ ∀ u, T (skeinVector genera R A u) = skeinVector genera R A
      (collarAction h.1 R A (SkeinModule.mk (thickenedOrientation oF) R A L) u) := by
  constructor
  · intro hT u
    refine LinearMap.congr_fun (SkeinModule.hom_ext (standardHandlebodiesOrientation genera) R A
      (g := T.comp (skeinVector genera R A)) (g' := (skeinVector genera R A).comp
        (collarAction h.1 R A (SkeinModule.mk (thickenedOrientation oF) R A L))) fun K => ?_) u
    obtain ⟨a, ha⟩ : ∃ a, (L : Set (F × ℝ)) ⊆ {q | a < q.2} := by
      obtain ⟨a, ha⟩ := (L.isCompact_coe.image continuous_snd).bddBelow
      refine ⟨a - 1, fun q hq => ?_⟩
      have := ha (mem_image_of_mem _ hq)
      show a - 1 < q.2
      linarith
    have : LocallyCompactSpace (standardHandlebodies genera) :=
      (standardHandlebodies genera).isOpen.locallyCompactSpace
    obtain ⟨K', hK', hKK'⟩ := h.exists_mk_eq_below R A a K
    have hLe := FramedLink.coe_map h.1.1.contMDiff h.1.2.1 h.1.2.2.1 L
    have hW : (((L.map e).union K' : FramedLink (𝓡 3) (standardHandlebodies genera)) :
        Set (standardHandlebodies genera)) = e '' (L : Set (F × ℝ)) ∪
          (K' : Set (standardHandlebodies genera)) := by
      rw [FramedLink.coe_union, hLe]
      rw [hLe]
      exact hK'.mono_left (image_mono fun q hq => (show a < q.2 from ha hq).le)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hKK',
      collarAction_mk_mk_of_height h.1 R A ha hK' hW]
    exact hT.2 a K' _ ha hK' hW
  · exact fun hT => ⟨h, fun a K W ha hK hW => (hT _).trans
      (congrArg _ (collarAction_mk_mk_of_height h.1 R A ha hK hW))⟩

/-- **Every framed link has an operator.**  Along a collar of the boundary, exactly one endomorphism
of the state space is the operator of a given framed link of the thickened surface. -/
theorem existsUnique_isLinkOperator
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e) (R : Type*) [CommRing R]
    (A : Rˣ) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃! T : Module.End R (StandardStateSpace genera R A), IsLinkOperator oF e L T := by
  have := t2Space_of_isBoundaryCollar h
  refine ⟨skeinAction h R A (SkeinModule.mk (thickenedOrientation oF) R A L),
    (isLinkOperator_iff h).2 fun u => skeinAction_skeinVector h R A _ u,
    fun T hT => LinearMap.ext fun v => ?_⟩
  obtain ⟨u, rfl⟩ := skeinVector_surjective genera R A v
  exact (isLinkOperator_iff h).1 hT u

end Published2.BHMV
