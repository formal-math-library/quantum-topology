/-
Converging stable curves as curves of a model family.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Recognition
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Converge
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Normalisation
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff

/-!
# Parameters of converging curves

Stable curves that converge to `C` are isomorphic to the model curves at `C`, for parameters that
converge to zero.

## Main results

* `GromovWitten.exists_tendsto_of_image_mem_nhds`: preimages that converge.
* `GromovWitten.exists_tendsto_param_of_normalises`, `GromovWitten.exists_tendsto_param`: the
  parameters.
-/

open Filter Function Module Set Topology StableMappingClass.Moduli
open StableMappingClass.Moduli.CoverDiscs

noncomputable section

namespace GromovWitten

/-- Let a map send the neighbourhoods of `e` to neighbourhoods.  Then points that tend to the image
of `e` have preimages that tend to `e`. -/
theorem exists_tendsto_of_image_mem_nhds {α E X : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] [TopologicalSpace X] [T1Space X] {φ : E → X} {e : E}
    (hφ : ContinuousAt φ e) (h : ∀ V ∈ 𝓝 e, φ '' V ∈ 𝓝 (φ e)) {l : Filter α} {x : α → X}
    (hx : Tendsto x l (𝓝 (φ e))) :
    ∃ w : α → E, Tendsto w l (𝓝 e) ∧ ∀ᶠ a in l, φ (w a) = x a := by
  obtain ⟨V, hV⟩ := (𝓝 e).exists_antitone_basis
  have hex : ∀ a, ∃ v, (x a ∈ φ '' V 0 → φ v = x a) ∧ ∀ k, x a ∈ φ '' V k → v ∈ V k := by
    intro a
    by_cases ha : ∀ k, x a ∈ φ '' V k
    · have hxa : x a = φ e := by
        by_contra hne
        obtain ⟨k, hk⟩ := hV.mem_iff.1 (hφ (isOpen_ne.mem_nhds (Ne.symm hne)))
        obtain ⟨v, hv, hvx⟩ := ha k
        exact hk hv hvx
      exact ⟨e, fun _ => hxa.symm, fun k _ => mem_of_mem_nhds (hV.mem k)⟩
    · push Not at ha
      classical
      by_cases h0 : x a ∈ φ '' V 0
      · obtain ⟨k, hk⟩ : ∃ k, Nat.find ha = k + 1 :=
          Nat.exists_eq_succ_of_ne_zero fun h => Nat.find_spec ha (h ▸ h0)
        obtain ⟨v, hv, hvx⟩ : x a ∈ φ '' V k :=
          not_not.1 (Nat.find_min ha (hk ▸ Nat.lt_succ_self k))
        refine ⟨v, fun _ => hvx, fun j hj => hV.antitone ?_ hv⟩
        by_contra hlt
        exact Nat.find_spec ha (image_mono (hV.antitone (by omega)) hj)
      · exact ⟨e, fun h => absurd h h0, fun k hk => mem_of_mem_nhds (hV.mem k)⟩
  choose w hw₁ hw₂ using hex
  refine ⟨w, hV.tendsto_right_iff.2 fun k _ => ?_, ?_⟩
  · filter_upwards [hx (h _ (hV.mem k))] with a ha using hw₂ a k ha
  · filter_upwards [hx (h _ (hV.mem 0))] with a ha using hw₁ a ha

universe u

variable {g n : ℕ} (C : StableNodalCurve g n)

/-- Stable curves that tend to `C` are, in the end, isomorphic to the model curves of any normalised
cover with many poles, for parameters that tend to zero. -/
theorem exists_tendsto_param_of_normalises {C : StableNodalCurve g n} {F : CoverDiscs C}
    {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ} (hF : F.Normalises f P r)
    (hf0 : ∀ p ∈ P, f p = 0)
    (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 +
      2 * C.nodes ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard)
    {α : Type u} {l : Filter α} {D : α → StableNodalCurve g n}
    (hD : Tendsto (fun a => StableNodalCurve.Moduli.mk (D a)) l
      (𝓝 (StableNodalCurve.Moduli.mk C))) :
    ∃ (w : α → Param F.crit C.nodes n) (hw : ∀ a, ‖w a‖ < 1 / 8), Tendsto w l (𝓝 0) ∧
      ∀ᶠ a in l, Isomorphic (F.curve (w a) ⟨f, P, r, hF⟩ (hw a)) (D a) := by
  have hN : ∃ f P r, F.Normalises f P r := ⟨f, P, r, hF⟩
  have := t2Space g n
  have h8 : IsOpen {w : Param F.crit C.nodes n | ‖w‖ < 1 / 8} :=
    isOpen_lt continuous_norm continuous_const
  have hnhds : ∀ V ∈ 𝓝 (⟨0, F.norm_zero_lt⟩ : {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8}),
      (fun w : {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8} =>
        StableNodalCurve.Moduli.mk (F.curve w hN w.2)) '' V ∈
          𝓝 (StableNodalCurve.Moduli.mk (F.curve 0 hN F.norm_zero_lt)) := fun V hV => by
    rw [F.mk_curve_zero hN F.norm_zero_lt]
    refine mem_of_superset (hF.mk_curve_mem_nhds hf0 hmany
      (h8.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hV)) ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, _, rfl⟩
    exact ⟨v, hv, rfl⟩
  rw [← F.mk_curve_zero hN F.norm_zero_lt] at hD
  obtain ⟨w, hw, hwD⟩ :=
    exists_tendsto_of_image_mem_nhds (continuousAt_mk_curve hN ⟨0, F.norm_zero_lt⟩) hnhds hD
  exact ⟨fun a => w a, fun a => (w a).2, tendsto_subtype_rng.1 hw,
    hwD.mono fun a ha => mk_eq_mk_iff.1 ha⟩

/-- Stable curves that tend to `C` are, in the end, isomorphic to model curves at `C` whose
parameters tend to zero. -/
theorem exists_tendsto_param :
    ∃ (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r),
      Isomorphic C (F.curve 0 hN (by simp)) ∧
      ∀ {α : Type u} {l : Filter α} {D : α → StableNodalCurve g n},
        Tendsto (fun a => StableNodalCurve.Moduli.mk (D a)) l (𝓝 (StableNodalCurve.Moduli.mk C)) →
        ∃ (w : α → Param F.crit C.nodes n) (hw : ∀ a, ‖w a‖ < 1 / 8), Tendsto w l (𝓝 0) ∧
          ∀ᶠ a in l, Isomorphic (F.curve (w a) hN (hw a)) (D a) := by
  obtain ⟨F, f, P, r, hF, hf0, hmany⟩ := exists_coverDiscs C
    (2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
  exact ⟨F, ⟨f, P, r, hF⟩, mk_eq_mk_iff.1 (F.mk_curve_zero _ _).symm,
    exists_tendsto_param_of_normalises hF hf0 hmany⟩

end GromovWitten
