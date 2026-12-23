/-
The strata of bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel

/-!
# Strata of bifolds with cylindrical ends

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.meetStrata`: the ends meet all strata.
-/

open scoped Manifold
open Set InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}

/-- **The ends meet all strata** if each point of the bifold is joined to them in its stratum. -/
theorem meetStrata (m : D.Model ho hA S δ) (h : ∀ x, ∃ C : Set W, IsPreconnected C ∧ x ∈ C ∧
    (∃ e, (C ∩ D.collar e '' {p | ρ e < ε e * p.1}).Nonempty) ∧ ∀ y ∈ C, y ∈ R ↔ x ∈ R) :
    m.ends.MeetStrata := fun x => by
  obtain ⟨C, hC, hxC, ⟨e, _, hz, ⟨t, y⟩, ht, rfl⟩, hCR⟩ := h x
  set j := (D.isPiece e).map
  have hj {s : ℝ} (hs : ρ e < ε e * s) : (s, y) ∈ j.source := ⟨hs, mem_univ _⟩
  have h1 {s : ℝ} (hs : ρ e < ε e * s) :
      j (s, y) ∈ singularSet 𝓘(ℝ, Coord 4) (Bifold A) ↔
        y ∈ singularSet 𝓘(ℝ, Coord 3) (N e).Slice := by
    obtain ⟨f, hf, -⟩ := (D.isPiece e).isIsometry ho hA (N e).isOriented (N e).convex_domain _
      (hj hs)
    exact hf.mem_singularSet_iff.trans ((Set.ext_iff.1 (singularSet_prod (X := (N e).Slice))
      (s, y)).trans (and_iff_right (mem_univ _)))
  have h2 : IsPreconnected ((fun s => j (s, y)) '' {s | ρ e < ε e * s}) := by
    refine IsPreconnected.image ?_ _ fun s hs => (ContinuousAt.comp (f := fun s => (s, y))
      (j.continuousAt (hj hs)) (by fun_prop)).continuousWithinAt
    exact (convex_halfSpace_gt (LinearMap.mulLeft ℝ (ε e)).isLinear _).isPreconnected
  have h3 : 0 < ε e * (ε e * (|δ| + 1)) := by
    rw [← mul_assoc, D.sign_mul_self, one_mul]
    positivity
  refine ⟨C ∪ (fun s => j (s, y)) '' {s | ρ e < ε e * s}, hC.union _ hz ⟨t, ht, rfl⟩ h2, .inl hxC,
    ⟨e, _, .inr ⟨_, ?_, (m.map_eq e (_, y) h3).symm⟩,
      (m.ends.endAt e).map.map_source (((m.ends.endAt e).mem_source_map _).2 h3)⟩, ?_⟩
  · rw [mem_ofPred_eq, D.sign_mul_time, ← mul_assoc, D.sign_mul_self]
    linarith [neg_abs_le δ]
  · rintro _ (hz' | ⟨s, hs, rfl⟩)
    · exact mem_singularSet_iff.trans ((hCR _ hz').trans mem_singularSet_iff.symm)
    · exact (h1 hs).trans ((h1 ht).symm.trans
        (mem_singularSet_iff.trans ((hCR _ hz).trans mem_singularSet_iff.symm)))

end FurtherProofs.Orbifold.Official.BifoldEnds.Model
