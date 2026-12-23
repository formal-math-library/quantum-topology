/-
Pairs that are connected by the steps have the same cohomology with dots.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Existence
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Motion
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Steps

/-!
# Cohomology with dots of connected pairs

Isotopies, diffeomorphisms and cores keep the Floer cohomology of a pair of products of spheres
together with the dots of its mark.  So pairs that are connected by these steps have the same
cohomology with dots, the degrees moved.

## Main results

* `SeidelSmith.IsSpherePair.joinedByMotion`: an isotopy is a motion.
* `SeidelSmith.MarkedPair.IsSame.exists_hasDots`,
  `SeidelSmith.MarkedPair.IsSame.isSame_of_hasDots`: connected pairs.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov HeegaardFloer Set
open scoped ContDiff Manifold Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

section Motion

variable {E W M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {d n : ℕ}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {G : E → W} {ι : M → E}
  {L₀ L₁ L₁' : Set E} {a₀ a₁ a₁' : E → ℝ} {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {deg deg' : M → ℤ}

/-- **An isotopy of the second submanifold is a motion** that joins the two regular pairs. -/
theorem IsSpherePair.joinedByMotion (hY : IsRegularFibre G (range ι))
    (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg) (h' : IsSpherePair n η L₀ a₀ L₁' a₁' ι J' deg')
    (hL : AreJoined η (fun _ => range ι) L₁ a₁ L₁' a₁') :
    JoinedByMotion (ι ⁻¹' L₀) J (ι ⁻¹' L₁) deg J' (ι ⁻¹' L₁') deg' := by
  obtain rfl := h.dim_eq
  have hι := h.isKahlerEmbedding
  have h₀ := h.isGradedLagrangian_fst
  obtain ⟨f, θ, hf, hθ, rfl, hθ'⟩ := hL
  obtain ⟨K, hK, hJ⟩ := h.isTamedStructure
  obtain ⟨K', hK', hJ'⟩ := h'.isTamedStructure
  have hr : L₁ ⊆ range ι := h.isGradedLagrangian_snd.1
  obtain ⟨F, F', A, g, hF, hA, hA0, hA1, hF0, hF1, hst₀, hst₁, hc, hc', hex, hg, hdeg₀, hdeg₁⟩ :=
    exists_isGradedMotion (K := K ∪ K') hι hY h.isVolumeFormOn h₀ h.isCompact_fst hf
      ⟨hJ.1, hJ.2, fun s hs p hp => hJ.3 s hs p fun h => hp (.inl h)⟩
      ⟨hJ'.1, hJ'.2, fun s hs p hp => hJ'.3 s hs p fun h => hp (.inr h)⟩ h.inf_eq_bot h'.inf_eq_bot
      (fun x hx₀ hx₁ => hθ _ hx₁ ▸ h.hasMaslovDegree x hx₀ hx₁)
      fun x hx₀ y hy hyx => by
        rw [← hθ' y hy, hyx]
        exact h'.hasMaslovDegree x hx₀ ⟨y, hy, hyx⟩
  obtain ⟨hs₀, hfr₀⟩ := simplyConnected_preimage_of_isSpherePower hι.1.isEmbedding h₀.1
    h.isSpherePower_fst
  obtain ⟨hs₁, hfr₁⟩ := simplyConnected_preimage_of_isSpherePower hι.1.isEmbedding hr
    h.isSpherePower_snd
  obtain ⟨V, V', hV⟩ := exists_isConfinedMotion hι hF hA (hK.union hK') hc hc'
  exact .intro hV hF hι hA hA0 hA1 hF0 hF1 hst₀ hst₁ hex hg hdeg₀ hdeg₁ h.isRegularFor
    h'.isRegularFor hfr₀ hfr₁ hs₀ hs₁

end Motion

attribute [local instance] MarkedPair.topologicalSpace MarkedPair.chartedSpace
  MarkedPair.isManifold instChartedSpaceJoined instIsManifoldJoined

variable {m : ℕ} {P Q : MarkedPair (Fin m → Matrix (Fin 2) (Fin 2) ℂ)} {c : ℤ}

/-- The entries of tuples of matrices are smooth. -/
theorem contDiff_tuple_entry (k : Fin m) (i j : Fin 2) :
    ContDiff ℝ ∞ fun w : Fin m → Matrix (Fin 2) (Fin 2) ℂ => w k i j :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.comp
    (contDiff_apply ℝ (Matrix (Fin 2) (Fin 2) ℂ) k)

/-- **Connected pairs have the same cohomology with dots**, the degrees of the first moved. -/
theorem MarkedPair.IsSame.exists_hasDots (h : P.IsSame (singularTuples m) Q c) (F : Type)
    [Field F] : ∃ V W : DottedSpace F, P.HasDots F V ∧ Q.HasDots F W ∧ W.IsSame V c := by
  have h0 := h
  induction h with
  | symm h ih =>
    obtain ⟨V, W, hV, hW, hVW⟩ := ih h
    exact ⟨W, V, hW, hV, hVW.symm⟩
  | trans h h' ih ih' =>
    obtain ⟨V, W, hV, hW, hVW⟩ := ih h
    obtain ⟨V', W', hV', hW', hVW'⟩ := ih' h'
    refine ⟨V, W', hV, hW', ?_⟩
    simpa using (hVW'.trans (hV'.isSame hW)).trans hVW
  | @isotopy E W M _ _ _ _ _ _ d n _ _ _ _ η G ι L₀ L₁ L₁' a₀ a₁ a₁' J J' deg deg' hY h h' hL v hv
      hS =>
    have hb : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
        fun p : M × PlanePair => (bend p.2, p.1) :=
      (contMDiff_bend.comp (contMDiff_snd.comp contMDiff_ofJoined)).prodMk
        (contMDiff_fst.comp contMDiff_ofJoined)
    have hv' := fun k i j => (contDiff_tuple_entry (m := m) k i j).contMDiff.comp (hv.comp hb)
    have hw (r : ℝ) (k : Fin m) (i j : Fin 2) : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞
        fun x => v (r, x) k i j := (contDiff_tuple_entry (m := m) k i j).contMDiff.comp
      (hv.comp (contMDiff_const.prodMk contMDiff_id))
    obtain ⟨V, hV, hV'⟩ := h.exists_hasDots_marked (hw 0) (fun x => hS (0, x)) F
    have hH (b : Bool × Bool) (r : ℝ) (hr : bend (corners b) = r) :
        (fun k => (lineCondition (fun p : M × PlanePair => v (bend p.2, p.1) k) (hv' k)).onFibre
          (corners b)) = fun k => lineCondition (fun x => v (r, x) k) (hw r k) := by
      subst hr
      rfl
    have key := (h.joinedByMotion hY h' hL).hasDots (V := V)
      (fun k => isClosed_fibre_lineCondition (hv' k) fun x => hS _ k)
      ((hH (true, true) 0 (by simp [bend_corners])).symm ▸ hV')
    exact ⟨V, V, ⟨hV, hV'⟩, ⟨hw 1, hH (true, false) 1 (by simp [bend_corners]) ▸ key⟩, .refl V⟩
  | diffeomorph h h' e hO hJ h₀ h₁ hO₀ hO₁ hc hc' hdeg hv hS =>
    have hv' := fun k i j => (contDiff_tuple_entry (m := m) k i j).contMDiff.comp hv
    obtain ⟨V, hV, hV'⟩ := h.exists_hasDots_marked
      (fun k i j => (hv' k i j).comp e.contMDiff) (fun x => hS (e x)) F
    refine ⟨V, V, ⟨hV, hV'⟩, ⟨hv', ?_⟩, .refl V⟩
    exact h.hasDots_of_intertwinesOn e hO hJ (union_subset hO₀ hO₁) hc h'.isTamedPath.1 h₀ h₁ hc'
      hdeg h'.finite_rigidStrips (h'.sameSignedCohomology_self F).nonempty_fst
      (fun k => isClosed_fibre_lineCondition (hv' k) fun x => hS _ k) hV'
  | transport h e hJ hdeg hv hS =>
    have hv' := fun k i j => (contDiff_tuple_entry (m := m) k i j).contMDiff.comp hv
    obtain ⟨V, hV, hV'⟩ := h.exists_hasDots_marked
      (fun k i j => (hv' k i j).comp e.contMDiff) (fun x => hS (e x)) F
    refine ⟨V, V, ⟨hV, hV'⟩, ⟨hv', ?_⟩, .refl V⟩
    exact h.hasDots_of_intertwinesOn e isOpen_univ hJ (subset_univ _)
      (fun _ _ _ _ _ _ _ _ => trivial) (hJ.isAlmostComplexPath e h.isTamedPath.1) rfl rfl
      (fun _ _ _ _ _ _ _ _ => ⟨_, trivial, e.apply_symm_apply _⟩) hdeg
      (h.finite_rigidStrips_image e hJ) (h0.sameSignedCohomology F).symm.nonempty_fst
      (fun k => isClosed_fibre_lineCondition (hv' k) fun x => hS _ k) hV'
  | core h h' hc hJ hν hπ hV hA hB hdeg hv hS =>
    have hv' := fun k i j => (contDiff_tuple_entry (m := m) k i j).contMDiff.comp hv
    obtain ⟨W, hW, hW'⟩ := h'.exists_hasDots_marked
      (fun k i j => (hv' k i j).comp hJ.isSmoothEmbedding.contMDiff) (fun x => hS _) F
    refine ⟨W.shift _, W, ⟨hv', ?_⟩, ⟨hW, hW'⟩, W.isSame_shift _⟩
    exact h.hasDots h' hc hJ hν hπ hV hA hB hdeg
      (fun k => isClosed_fibre_lineCondition (hv' k) fun x => hS _ k) hW'

/-- The cohomologies with dots of connected pairs are the same, the degrees of the first moved. -/
theorem MarkedPair.IsSame.isSame_of_hasDots (h : P.IsSame (singularTuples m) Q c) {F : Type}
    [Field F] {V W : DottedSpace F} (hV : P.HasDots F V) (hW : Q.HasDots F W) : W.IsSame V c := by
  obtain ⟨V', W', hV', hW', h'⟩ := h.exists_hasDots F
  simpa using ((hW.isSame hW').trans h').trans (hV'.isSame hV)

end SeidelSmith
