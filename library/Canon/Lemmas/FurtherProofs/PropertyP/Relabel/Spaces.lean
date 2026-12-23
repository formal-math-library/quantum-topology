/-
Twisted functions on a twisted space on which the group acts through an automorphism.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Forms

/-!
# Spaces of twisted functions with other labels

If the group acts on a twisted space through an automorphism, then conjugation by a constant unit
quaternion carries the spaces of twisted forms of class `L²` and `L²_1` to each other.

## Main results

* `FurtherProofs.PropertyP.IsLabelTurn.exists_turnLp`,
  `FurtherProofs.PropertyP.IsLabelTurn.exists_turnJets`: the isomorphisms.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)} {w : ℍ[ℝ]} {ε : (Fin 2 → ℤˣ) → ℝ}

section Equiv

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {p : Submodule ℝ F} {q : Submodule ℝ F'}

/-- An isomorphism of subspaces. -/
private theorem map_eq_of_mem_iff {e : F ≃L[ℝ] F'} (h : ∀ x, e x ∈ q ↔ x ∈ p) :
    p.map e.toLinearMap = q := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [h]
  exact e.injective.mem_set_image

end Equiv

section Values

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : (Fin 2 → ℤˣ) → W →L[ℝ] W}
  {W₀ : Submodule ℝ W} {c c' : W →L[ℝ] W} (h1 : ∀ v, c' (c v) = v)
  (hs : ∀ g v, c (s (σ g) v) = s g (c v)) (hc : ∀ v, c v ∈ W₀ ↔ v ∈ W₀)

include h1 hs hc

/-- A map of the values which carries one action of the group to the other acts on twisted
functions. -/
private theorem isCarried_iff {F : X → W} :
    IsCarried (M := X.relabel σ) s W₀ (fun x => c (F x)) ↔ IsCarried s W₀ F := by
  refine ⟨fun h => ⟨fun x => (hc _).1 (h.mem x), fun g x => ?_⟩,
    fun h => ⟨fun x => (hc _).2 (h.mem x), fun g x => ?_⟩⟩
  · have h2 : c (F (σ (σ.symm g) • x)) = _ := h.smul (σ.symm g) x
    rw [← hs, σ.apply_symm_apply] at h2
    rw [← h1 (F (g • x)), h2, h1]
  · exact (congrArg c (h.smul (σ g) x)).trans (hs g _)

/-- The isomorphism of the Lebesgue spaces. -/
private theorem exists_turnEquiv (h2 : ∀ v, c (c' v) = v) :
    ∃ e : Lp W 2 (frameVolume X.frame) ≃L[ℝ] Lp W 2 (frameVolume (X.relabel σ).frame),
      (∀ F, e F =ᵐ[frameVolume X.frame] fun x => c (F x)) ∧
        ∀ F, e F ∈ twistedLp s W₀ 2 (frameVolume (X.relabel σ).frame) ↔
          F ∈ twistedLp s W₀ 2 (frameVolume X.frame) := by
  let μ := frameVolume X.frame
  let e : Lp W 2 μ ≃L[ℝ] Lp W 2 μ := .equivOfInverse (c.compLpL 2 μ) (c'.compLpL 2 μ)
    (fun F => Lp.ext (by
      filter_upwards [c'.coeFn_compLpL (c.compLpL 2 μ F), c.coeFn_compLpL F] with x h3 h4
      rw [h3, h4, h1]))
    fun F => Lp.ext (by
      filter_upwards [c.coeFn_compLpL (c'.compLpL 2 μ F), c'.coeFn_compLpL F] with x h3 h4
      rw [h3, h4, h2])
  refine ⟨e, fun F => c.coeFn_compLpL F, fun F => ⟨?_, ?_⟩⟩
  · rintro ⟨F', hF, hF'⟩
    refine ⟨fun x : X => c' (F' x), ?_, (isCarried_iff h1 hs hc).1 (by simpa only [h2] using hF')⟩
    filter_upwards [c.coeFn_compLpL F, hF] with x h3 h4
    rw [← h4, ← h1 (F x), ← h3]
    rfl
  · rintro ⟨F', hF, hF'⟩
    exact ⟨fun x : X => c (F' x), (c.coeFn_compLpL F).trans (hF.fun_comp c),
      (isCarried_iff h1 hs hc).2 hF'⟩

end Values

namespace IsLabelTurn

variable (h : IsLabelTurn σ w ε)

include h

private theorem twistForm_twistForm (g : Fin 2 → ℤˣ) (a : FormSpace) :
    twistForm id w (twistForm pairTwist (σ g) a) = twistForm pairTwist g (twistForm id w a) := by
  ext i : 1
  exact h.conj_eq g (a i)

theorem twistForm_inv_twistForm (a : FormSpace) : twistForm id w⁻¹ (twistForm id w a) = a := by
  ext i : 1
  simp [mul_assoc, h.ne_zero]

theorem twistForm_twistForm_inv (a : FormSpace) : twistForm id w (twistForm id w⁻¹ a) = a := by
  ext i : 1
  simp [mul_assoc, h.ne_zero]

private theorem twistForm_mem_iff (a : FormSpace) :
    twistForm id w a ∈ imaginaryForms ↔ a ∈ imaginaryForms :=
  forall_congr' fun i => by
    show (w * a i * w⁻¹).re = 0 ↔ _
    rw [re_mul_comm, inv_mul_cancel_left₀ h.ne_zero]

/-- **Twisted forms** correspond. -/
theorem isCarried_iff {a : X → FormSpace} : IsCarried (M := X.relabel σ) (twistForm pairTwist)
    imaginaryForms (fun x => twistForm id w (a x)) ↔
      IsCarried (twistForm pairTwist) imaginaryForms a :=
  PropertyP.isCarried_iff h.twistForm_inv_twistForm h.twistForm_twistForm h.twistForm_mem_iff

/-- **Twisted forms of class `L²`** correspond. -/
theorem exists_turnLp : ∃ S : TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)
    ≃L[ℝ] TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (X.relabel σ).frame),
      ∀ F, (S F).1 =ᵐ[frameVolume X.frame] fun x => twistForm id w (F.1 x) := by
  obtain ⟨e, he, h1⟩ := exists_turnEquiv (X := X) h.twistForm_inv_twistForm h.twistForm_twistForm
    h.twistForm_mem_iff h.twistForm_twistForm_inv
  exact ⟨e.ofSubmodules _ _ (map_eq_of_mem_iff h1), fun F => he F.1⟩

/-- **Twisted forms of class `L²_1`** correspond. -/
theorem exists_turnJets : ∃ T : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn
    ≃L[ℝ] TwistedJets (twistForm pairTwist) imaginaryForms (X.relabel σ).isLocalFrameOn,
      ∀ J, (T J).1.1 =ᵐ[frameVolume X.frame] fun x =>
        (twistForm id w (J.1.1 x).1, fun i => twistForm id w ((J.1.1 x).2 i)) := by
  obtain ⟨e, he, h1⟩ := exists_turnEquiv (X := X) (σ := σ)
    (c := jetAction (ι := Fin 4) (twistForm id) w) (c' := jetAction (twistForm id) w⁻¹)
    (s := jetAction (twistForm pairTwist)) (W₀ := jetSubspace (Fin 4) imaginaryForms)
    (fun a => by simp [h.twistForm_inv_twistForm])
    (fun g a => by simp [h.twistForm_twistForm])
    (fun a => by simp [mem_jetSubspace, h.twistForm_mem_iff])
    fun a => by simp [h.twistForm_twistForm_inv]
  have h2 : ∀ J, e J ∈ frameSobolevJets FormSpace (X.relabel σ).isLocalFrameOn ↔
      J ∈ frameSobolevJets FormSpace X.isLocalFrameOn := fun J => by
    refine forall_congr' fun i => ⟨fun hJ => ?_, fun hJ => ?_⟩
    · refine IsWeakFrameDeriv.congr (he := X.isLocalFrameOn) (hJ.clm_comp (twistForm id w⁻¹)) ?_ ?_
      all_goals
        filter_upwards [he J] with x hx
        rw [hx, jetAction_apply, h.twistForm_inv_twistForm]
    · refine (hJ.clm_comp (twistForm id w)).congr ?_ ?_
      all_goals
        filter_upwards [he J] with x hx
        rw [hx, jetAction_apply]
  set e' := e.ofSubmodules _ _ (map_eq_of_mem_iff h2)
  exact ⟨e'.ofSubmodules _ _ (map_eq_of_mem_iff fun J => h1 J.1), fun J => he J.1.1⟩

end IsLabelTurn

end FurtherProofs.PropertyP
