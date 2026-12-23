/-
Charts at a hole of a cut cylinder at the levels of the drawings over a banded point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorChart
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StackedCylinders
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PositiveEmbedding

/-!
# Charts at a hole at the levels of the drawings

Coordinates round a hole of a cut cylinder read the lines over a banded point at some levels.  A
change of the cylinder makes them the levels at which tangles are drawn over the point.  The hole
lies at the level `7` of the drawings.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDoorChart.exists_standard`
-/

noncomputable section

open BordismB hiding cylinder
open Function GilmerMasbaum FurtherTheorems.IntegralForm Set
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)
open CGP (cylinderPoint cylinderDiffeomorph_cylinderPoint)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-- Positive coordinates of a 3-manifold followed by a diffeomorphism that preserves the orientation
are positive. -/
theorem isPositiveEmbedding_diffeomorph {M N : ClosedOrientedManifold 2} {W W' : BordismB M N}
    (Ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hΨ : W.orientation.Preserves W'.orientation Ψ) {φ : Space → W.carrier}
    (hφ : IsPositiveEmbedding W.toOther.orientation (W.toOtherDiffeomorph ∘ φ)) :
    IsPositiveEmbedding W'.toOther.orientation (W'.toOtherDiffeomorph ∘ Ψ ∘ φ) := by
  have h : ∀ W : BordismB M N, W.orientation.Preserves (.ofOther W.toOther.orientation)
      W.toOtherDiffeomorph := fun W => (Manifold.Orientation.preserves_ofOther_iff _ _ _).2
    W.isOrientationPreserving_toOtherDiffeomorph
  let f := W.toOtherDiffeomorph.symm.trans (Ψ.trans W'.toOtherDiffeomorph)
  have hf := isPositiveEmbedding_comp hφ (f := f) (o' := W'.toOther.orientation) f.injective
    (fun p => f.contMDiff _) fun p =>
      (h W).diffeomorph_symm.diffeomorph_trans (hΨ.diffeomorph_trans (h W')) _
  exact (funext fun p => by simp [f] : f ∘ W.toOtherDiffeomorph ∘ φ =
    W'.toOtherDiffeomorph ∘ Ψ ∘ φ) ▸ hf

variable {S T : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count}
  {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {l₁ : D.toBordismB.carrier → (BordismB.cylinder S.surface).carrier}
  {l₂ : C.toBordismB.carrier → (BordismB.cylinder S.surface).carrier}
  {Φ : Space → (BordismB.cylinder S.surface).carrier} {τ : ℝ → ℝ} {d : ℝ}

/-- **A chart at the levels of the drawings.**  The parts of the cylinder are moved along the
lines. -/
theorem IsDoorChart.exists_standard (hP : P.count = 1) (hDC : D.IsGluing C (cylinder S) l₁ l₂)
    (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d) :
    ∃ (θ τ' : ℝ → ℝ)
      (Ψ : (BordismB.cylinder S.surface).carrier → (BordismB.cylinder S.surface).carrier),
      IsPictureLevels θ 1 ∧ (∀ v ∈ Icc (-22 : ℝ) 22, θ v = τ (v - 7)) ∧ Injective Ψ ∧
      (∀ z, (cylinderDiffeomorph S.surface (Ψ z)).2 = (cylinderDiffeomorph S.surface z).2) ∧
      (∀ z ∈ pictureWindow, Ψ (pictureChart P θ i z) = pictureChart P stripLevel i z) ∧
      D.IsGluing C (cylinder S) (Ψ ∘ l₁) (Ψ ∘ l₂) ∧
      IsDoorChart P i (range (Ψ ∘ l₁)) (range (Ψ ∘ l₂)) (Ψ ∘ Φ) τ' d ∧
      ∀ v ∈ Icc (-22 : ℝ) 22, τ' (v - 7) = stripLevel v := by
  have : Subsingleton (Fin P.count) := by rw [hP]; infer_instance
  obtain ⟨a, b, ha, hb, hr⟩ := hΦ.exists_range_eq
  -- the levels of the lines
  obtain ⟨θ, hθ, hθτ, -⟩ := exists_pictureLevels P (Φ := fun _ => Φ ∘ (!₂[0, -7, 0] + ·))
    (τ := fun _ v => τ (v - 7)) (a := fun _ => a) (b := fun _ => b)
    (fun _ => isPositiveEmbedding_change hΦ.isPositiveEmbedding (isPositiveEmbedding_add_left _))
    (fun _ => ⟨fun _ _ h => hΦ.strictAnti (sub_lt_sub_right h 7),
      hΦ.contDiff.comp (contDiff_id.sub contDiff_const), ha, hb,
      ((Equiv.subRight (7 : ℝ)).surjective.range_comp τ).trans hr⟩)
    (fun j s hs v => by
      have e : !₂[0, -7, 0] + (!₂[3 + 3 / 2 * s, v, 1 / 2] : Space) =
          !₂[3 + 3 / 2 * s, v - 7, 1 / 2] := by
        ext k
        fin_cases k <;> simp [sub_eq_neg_add]
      rw [comp_apply, e]
      exact Subsingleton.elim i j ▸ hΦ.line s hs (v - 7))
    fun j j' p s hs e => by
      obtain ⟨h0, h2⟩ := hΦ.eq_of_interval (!₂[0, -7, 0] + p) s hs (Subsingleton.elim j' i ▸ e)
      exact ⟨Subsingleton.elim _ _, (zero_add _).symm.trans h0, (zero_add _).symm.trans h2⟩
  -- the change of the cylinder
  obtain ⟨η, Ψ, hη, hηθ, hΨ, hΨη, ε, hε, hc⟩ :=
    exists_levelExchange S.surface (hθ i) stripLevel_spec.1
  obtain ⟨e0, e1, -, hb'⟩ := (hθ i).bounds
  obtain ⟨f0, f1, -, -⟩ := stripLevel_spec.1.bounds
  have hηm := strictMono_of_deriv_pos hη.2
  have hη0 : η 0 = 0 := by rw [← e1, hηθ _ (by simp), f1, e1]
  have hη1 : η 1 = 1 := by rw [← e0, hηθ _ (by simp), f0, e0]
  have hz : ∀ z, ((cylinderDiffeomorph S.surface (Ψ z)).1 : ℝ) =
      η (cylinderDiffeomorph S.surface z).1 ∧
      (cylinderDiffeomorph S.surface (Ψ z)).2 = (cylinderDiffeomorph S.surface z).2 := fun z => by
    obtain ⟨t, ht, hz⟩ := CGP.exists_eq_cylinderPoint S.surface z
    have hηt : η t ∈ Icc (0 : ℝ) 1 := ⟨hη0 ▸ hηm.monotone ht.1, hη1 ▸ hηm.monotone ht.2⟩
    rw [hz, hΨη t ht, cylinderDiffeomorph_cylinderPoint, cylinderDiffeomorph_cylinderPoint,
      projIcc_of_mem _ ht, projIcc_of_mem _ hηt]
    exact ⟨rfl, rfl⟩
  have hinj : Injective Ψ := Ψ.injective
  have hmem : ∀ {X : Type} (f : X → (BordismB.cylinder S.surface).carrier) z,
      Ψ z ∈ range (Ψ ∘ f) ↔ z ∈ range f := fun f z => by
    rw [range_comp, hinj.mem_set_image]
  obtain ⟨B, hB, hw⟩ := hDC.2
  refine ⟨θ i, η ∘ τ, Ψ, hθ i, hθτ i, hinj, fun z => (hz z).2, fun z hz' =>
      (hΨη _ (hb' _ hz'.2) _).trans (congrArg (cylinderPoint S.surface · _) (hηθ _ hz'.2)),
    ⟨hDC.1.of_equiv_target Ψ hΨ ⟨ε, hε, fun q hq => (hc q hq).1⟩
      ⟨ε, hε, fun q hq => (hc q hq).2⟩, B, hB, hw⟩,
    { isPositiveEmbedding := isPositiveEmbedding_diffeomorph Ψ hΨ hΦ.isPositiveEmbedding
      level_mem := fun p => ?_
      notMem_right := fun p h1 h2 h3 h4 => (hmem _ _).not.2 (hΦ.notMem_right p h1 h2 h3 h4)
      notMem_left := fun p hp => (hmem _ _).not.2 (hΦ.notMem_left p hp)
      strictAnti := hηm.comp_strictAnti hΦ.strictAnti
      contDiff := hη.1.comp hΦ.contDiff
      exists_range_eq := ?_
      line := fun s hs v => ?_
      eq_of_interval := fun p s hs e => hΦ.eq_of_interval p s hs ((hz _).2.symm.trans e)
      stem := fun s hs z e => ?_ }, fun v hv => ?_⟩
  · obtain ⟨h1, h2⟩ := hΦ.level_mem p
    rw [comp_apply, (hz _).1]
    exact ⟨hη0.symm.trans_lt (hηm h1), (hηm h2).trans_eq hη1⟩
  · refine ⟨η a, η b, hη0 ▸ hηm ha, hη1 ▸ hηm hb, ?_⟩
    have hab : a < b := by
      obtain ⟨h1, h2⟩ := hr.subset (mem_range_self 0)
      exact h1.trans h2
    rw [range_comp, hr]
    refine subset_antisymm ?_ (intermediate_value_Ioo hab.le hη.1.continuous.continuousOn)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hηm ht.1, hηm ht.2⟩
  · obtain ⟨h1, h2⟩ := hΦ.line s hs v
    rw [comp_apply, (hz _).1, (hz _).2, h1, h2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨z, rfl⟩ : ∃ y, Ψ y = z := Ψ.surjective z
    rw [(hz _).2] at e
    obtain ⟨h1, h2⟩ := hΦ.stem s hs z e
    rw [(hz _).1, hmem, hmem, comp_apply, comp_apply, hηm.le_iff_le, hηm.le_iff_le]
    exact ⟨h1, h2⟩
  · rw [comp_apply, ← hθτ i v hv, hηθ v ⟨by linarith [hv.1], by linarith [hv.2]⟩]

end FurtherTheorems.GraphLikeBasis

end
