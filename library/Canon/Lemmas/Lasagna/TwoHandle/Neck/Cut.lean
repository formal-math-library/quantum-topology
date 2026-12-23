/-
Values across a fold, given those of the fillings with a split neck.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Value
import Canon.Lemmas.Lasagna.TwoHandle.Neck.SplitFilling
import Canon.Lemmas.Lasagna.TwoHandle.ValueInsertion
import Canon.Lemmas.Lasagna.TwoHandle.ValueReindex

/-!
# Cutting the neck of a fold

A filling with a fold box has as value a linear function of the label of the unit ball of the
model.  Since the values of a split diagram span the module of the link of the waist, this
function is the same at two positions of the cocores as soon as the fillings with a split neck
have the same values at both.

## Main results

* `Lasagna.HandleChart.IsFoldBox.hasValue_shift_iff_of_splitNeck`: the reduction to split necks.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

open FoldModel

variable {H : HandleChart o g η T}

section

variable {ι ι' : Type} [Finite ι] [Finite ι'] {Ls : ι → SphereLink} {Ls' : ι' → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m} {pos : ℝ → ℂ}
  {K : FoldModel.Space → ℂ × ℂ} {P : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
  {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w}

/-- A filling whose surface is part of that of a filling with a fold box and whose balls are
balls of it or lie in the unit ball of the model is transverse to the cocores at a height outside
that ball, if the filling with the box is. -/
theorem IsFoldBox.isTransverse_shift_of_image (h : H.IsFoldBox i F pos 60 60 K) {c : ℝ}
    (hc : 1 < |c|) (hi : P i 0 = pos c)
    (hF : (H.shift P hP).IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    {F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls'}
    (hball : ∀ j, (F'.ball j).image ⊆ (H i ∘ K ∘ unstretchMap) '' closedBall 0 1 ∨
      ∃ j', (F'.ball j).image = (F.ball j').image)
    (hfr : F'.surface.frames ⊆ F.surface.frames) :
    (H.shift P hP).IsTransverse (fun j => (F'.ball j).image) F'.surface.frames := by
  obtain ⟨h1, h2⟩ := (isTransverse_shift_iff H P hP).1 hF
  obtain ⟨-, h4, -, -, hpt, -, -⟩ := h.modelChart
  refine (isTransverse_shift_iff H P hP).2 ⟨fun j l z hz hmem => ?_,
    fun l Q hQ => h2 l Q (hfr hQ)⟩
  rcases hball j with hj | ⟨j', hj⟩
  · obtain ⟨x, hx, e⟩ := hj hmem
    have hxU := h4 ((closedBall_subset_closedBall (by norm_num)) hx)
    have hd : ((P l 0, z) : ℂ × ℂ) ∈ handleDomain :=
      ⟨mem_ball_zero_iff.2 ((norm_apply_lt_one (P l) (hP l) (by simp)).trans one_lt_two),
        mem_ball_zero_iff.2 hz⟩
    obtain ⟨rfl, e'⟩ := H.injective' i l _ (h.mapsTo hxU) _ hd e
    have hx0 := (((hpt x hxU).2.2.2.2 c).1 (by rw [e', ← hi])).1
    have hle : |x 0| ≤ 1 := (PiLp.norm_apply_le x 0).trans (mem_closedBall_zero_iff.1 hx)
    rw [hx0] at hle
    linarith
  · exact h1 j' l z hz (hj ▸ hmem)

end

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m} {pos : ℝ → ℂ}
  {K : FoldModel.Space → ℂ × ℂ} {A : Theory.{v} R N} {d : ι → ℤ × ℤ}
  {v : ∀ j, A.space (Ls j) (d j)}
  {P₀ P₁ : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {hP₀ : ∀ j w, 1 ≤ ‖w‖ → P₀ j w = w}
  {hP₁ : ∀ j w, 1 ≤ ‖w‖ → P₁ j w = w}

/-- **The neck of a fold cut.**  If every filling with a split neck in the box has the same values
for cocores at two heights outside the unit ball of the model, so has the filling with the box. -/
theorem IsFoldBox.hasValue_shift_iff_of_splitNeck (hm : IsHandleMaps o T g η)
    (hA : A.IsNeckCutting)
    (huniq : ∀ (H : HandleChart o g η T) {ι : Type} [Fintype ι] [LinearOrder ι]
      {Ls : ι → SphereLink} {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
      {d : ι → ℤ × ℤ} {v : ∀ j, A.space (Ls j) (d j)}
      {x y : ⨁ α : Fin m → ℤ, CabledHomology A T α},
      H.HasValue A F d v x → H.HasValue A F d v y → x = y)
    (h : H.IsFoldBox i F pos 60 60 K) {c₀ c₁ : ℝ} (hc₀ : 1 < |c₀|) (hc₁ : 1 < |c₁|)
    (hi₀ : P₀ i 0 = pos c₀) (hi₁ : P₁ i 0 = pos c₁)
    (hF₀ : (H.shift P₀ hP₀).IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hF₁ : (H.shift P₁ hP₁).IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hsplit : ∀ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (Sum.elim sideLink Ls),
      IsSplitNeck (H i ∘ K ∘ unstretchMap) (unstretchMap ⁻¹' ball 0 60) F' →
      (∀ j, F'.ball (.inr j) = F.ball j) → F'.surface.frames ⊆ F.surface.frames →
      (H.shift P₀ hP₀).IsTransverse (fun j => (F'.ball j).image) F'.surface.frames →
      (H.shift P₁ hP₁).IsTransverse (fun j => (F'.ball j).image) F'.surface.frames →
      ∀ (dE : Bool → ℤ × ℤ) (u : ∀ j, A.space (Sum.elim sideLink Ls j) (Sum.elim dE d j)),
        (∀ j, u (.inr j) = v j) → ∀ x : ⨁ α : Fin m → ℤ, CabledHomology A T α,
        letI := sumOrder Bool ι
        (H.shift P₀ hP₀).HasValue A F' (Sum.elim dE d) u x ↔
          (H.shift P₁ hP₁).HasValue A F' (Sum.elim dE d) u x)
    (x : ⨁ α : Fin m → ℤ, CabledHomology A T α) :
    (H.shift P₀ hP₀).HasValue A F d v x ↔ (H.shift P₁ hP₁).HasValue A F d v x := by
  classical
  obtain ⟨F₀, D, F₂, E, F', hF, hD, hE, hins, hF₂n, hF₂s, hF₂f, hsn, hF's, hF'f⟩ :=
    h.exists_splitNeck
  let _ : LinearOrder (Option ι) := optionOrder ι
  have hball₂ : ∀ j, (F₂.ball j).image ⊆ (H i ∘ K ∘ unstretchMap) '' closedBall 0 1 ∨
      ∃ j', (F₂.ball j).image = (F.ball j').image
    | none => Or.inl hF₂n.le
    | some j => Or.inr ⟨j, by rw [hF₂s]⟩
  have hball' : ∀ j, (F'.ball j).image ⊆ (H i ∘ K ∘ unstretchMap) '' closedBall 0 1 ∨
      ∃ j', (F'.ball j).image = (F.ball j').image
    | .inl b => Or.inl <| by
      refine subset_trans ?_ hF₂n.le
      rintro _ ⟨p, hp, rfl⟩
      rw [hins.1 b p hp]
      exact mem_image_of_mem _ (ball_subset_closedBall (E.image_subset' b (mem_image_of_mem _ hp)))
    | .inr j => Or.inr ⟨j, by rw [hF's]⟩
  -- the values as functions of the label of the unit ball
  obtain ⟨x₀, hx₀⟩ := exists_hasValue (H.shift P₀ hP₀) hm F₂
    (h.isTransverse_shift_of_image hc₀ hi₀ hF₀ hball₂ hF₂f) A (fun j => j.elim 0 d)
    (insertLabel v 0)
  obtain ⟨x₁, hx₁⟩ := exists_hasValue (H.shift P₁ hP₁) hm F₂
    (h.isTransverse_shift_of_image hc₁ hi₁ hF₁ hball₂ hF₂f) A (fun j => j.elim 0 d)
    (insertLabel v 0)
  obtain ⟨Φ₀, hΦ₀⟩ := hx₀.exists_linear d v
  obtain ⟨Φ₁, hΦ₁⟩ := hx₁.exists_linear d v
  -- they agree on the values of the split diagram
  have hΦ : Φ₀ = Φ₁ := by
    let _ : LinearOrder (Bool ⊕ ι) := sumOrder Bool ι
    refine LinearMap.ext_on_range (hA.span_split E hE) fun q => ?_
    have h₀ := (hΦ₀ _ (A.evaluate E q.1 q.2)).of_isInsertion hm E hins
    have h₁ := (hΦ₁ _ (A.evaluate E q.1 q.2)).of_isInsertion hm E hins
    exact huniq (H.shift P₁ hP₁) ((hsplit F' hsn hF's hF'f
      (h.isTransverse_shift_of_image hc₀ hi₀ hF₀ hball' hF'f)
      (h.isTransverse_shift_of_image hc₁ hi₁ hF₁ hball' hF'f) q.1 _
      (fun _ => rfl) _).1 h₀) h₁
  -- the filling with the box
  let d₁ : Fin 0 → ℤ × ℤ := fun z => z.elim0
  let v₁ : ∀ z : Fin 0, A.space (z.elim0 : SphereLink) (d₁ z) := fun z => z.elim0
  let _ : LinearOrder (Fin 0 ⊕ ι) := sumOrder (Fin 0) ι
  have h₀ := ((hΦ₀ _ (A.evaluate D d₁ v₁)).of_isInsertion hm D hD).reindex
    (Equiv.emptySum (Fin 0) ι).symm fun a b hab => Sum.Lex.inr_lt_inr_iff.2 hab
  have h₁ := ((hΦ₁ _ (A.evaluate D d₁ v₁)).of_isInsertion hm D hD).reindex
    (Equiv.emptySum (Fin 0) ι).symm fun a b hab => Sum.Lex.inr_lt_inr_iff.2 hab
  rw [hF] at h₀ h₁
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [huniq (H.shift P₀ hP₀) hx h₀, hΦ]
    exact h₁
  · rw [huniq (H.shift P₁ hP₁) hx h₁, ← hΦ]
    exact h₀

end HandleChart

end Lasagna

end
