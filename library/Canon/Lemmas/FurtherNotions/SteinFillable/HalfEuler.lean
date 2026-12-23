/-
The Euler measure of one half of a closed surface that two circles cut into two homeomorphic parts.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift

/-!
# Half the Euler characteristic

Two disjoint circles on a closed surface have no crossings, so the Euler measure of a union of
regions is the sum of the Euler characteristics of these regions, which a homeomorphism keeps.  If
the complement of the circles is the disjoint union of two homeomorphic open sets, then these have
the same Euler measure, and together they have the Euler characteristic of the surface.

## Main results

* `FurtherNotions.SteinFillable.two_mul_eulerMeasure_half`: twice the Euler measure of one half.
-/

open Set FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SteinFillable

section Regions

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S} {U V : Set S}

/-- A region of the curves that meets one of two disjoint open sets which fill the complement of
the curves is a component of this set. -/
theorem region_eq (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hc : U ∪ V = offCurves a b) {x : S} (hx : x ∈ U) :
    connectedComponentIn (offCurves a b) x = connectedComponentIn U x := by
  have hx' : x ∈ offCurves a b := hc ▸ Or.inl hx
  refine (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx') ?_).antisymm
    (connectedComponentIn_mono x (hc ▸ subset_union_left))
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
    (hc ▸ connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn hx', hx⟩

/-- If no region has a corner, then the Euler measure of one of two disjoint open sets that fill the
complement of the curves is the sum of the Euler characteristics of its components. -/
theorem eulerMeasure_indicator (h0 : ∀ R, cornerCount a b R = 0) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hc : U ∪ V = offCurves a b) :
    eulerMeasure a b (U.indicator 1) =
      ∑ᶠ R ∈ connectedComponentIn U '' U, (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) := by
  classical
  rw [eulerMeasure, finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun R => ?_
  by_cases hR : R ∈ connectedComponentIn U '' U
  · obtain ⟨x, hx, rfl⟩ := hR
    have hR' : connectedComponentIn U x ∈ regions a b :=
      ⟨x, hc ▸ Or.inl hx, region_eq hU hV hUV hc hx⟩
    have hv : regionValue (U.indicator 1) (connectedComponentIn U x) = 1 := by
      have hne : (connectedComponentIn U x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
      rw [regionValue, dif_pos hne, indicator_of_mem
        (connectedComponentIn_subset _ _ hne.some_mem), Pi.one_apply]
    rw [indicator_of_mem hR', indicator_of_mem (mem_image_of_mem _ hx), hv, h0]
    simp
  · rw [indicator_of_notMem hR, indicator_apply_eq_zero]
    rintro ⟨x, hx, rfl⟩
    have hne : (connectedComponentIn (offCurves a b) x).Nonempty :=
      ⟨x, mem_connectedComponentIn hx⟩
    rw [regionValue, dif_pos hne, indicator_of_notMem, Int.cast_zero, zero_mul]
    intro h
    refine hR ⟨_, h, ?_⟩
    rw [← region_eq hU hV hUV hc h, ← connectedComponentIn_eq hne.some_mem]

/-- Homeomorphic sets have the same sums of Euler characteristics of components. -/
theorem finsum_component_eq (e : U ≃ₜ V) :
    ∑ᶠ R ∈ connectedComponentIn U '' U, (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) =
      ∑ᶠ R ∈ connectedComponentIn V '' V, (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) := by
  have key : ∀ {A B : Set S} (e : A ≃ₜ B) (x : A),
      ((↑) '' (e '' ((↑) ⁻¹' connectedComponentIn A (x : S))) : Set S) =
        connectedComponentIn B (e x) := fun {A B} e x => by
    rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image (e x).2,
      preimage_image_eq _ Subtype.val_injective, ← connectedComponentIn_univ,
      e.image_connectedComponentIn (mem_univ x), image_univ, e.surjective.range_eq,
      connectedComponentIn_univ]
  have maps : ∀ {A B : Set S} (e : A ≃ₜ B),
      MapsTo (fun R : Set S => ((↑) '' (e '' ((↑) ⁻¹' R)) : Set S))
        (connectedComponentIn A '' A) (connectedComponentIn B '' B) := by
    rintro A B e _ ⟨x, hx, rfl⟩
    exact ⟨_, (e ⟨x, hx⟩).2, (key e ⟨x, hx⟩).symm⟩
  have inv : ∀ {A B : Set S} (e : A ≃ₜ B), LeftInvOn
      (fun R : Set S => ((↑) '' (e.symm '' ((↑) ⁻¹' R)) : Set S))
      (fun R : Set S => ((↑) '' (e '' ((↑) ⁻¹' R)) : Set S)) (connectedComponentIn A '' A) := by
    rintro A B e _ ⟨x, hx, rfl⟩
    simp only
    rw [key e ⟨x, hx⟩, key e.symm, e.symm_apply_apply]
  refine finsum_mem_eq_of_bijOn _ (InvOn.bijOn ⟨inv e, ?_⟩ (maps e) (maps e.symm)) ?_
  · simpa using inv e.symm
  · rintro _ ⟨x, hx, rfl⟩
    have hR : ((↑) '' ((↑) ⁻¹' connectedComponentIn U x : Set U) : Set S) =
        connectedComponentIn U x :=
      Subtype.image_preimage_coe _ _ |>.trans (inter_eq_right.2 (connectedComponentIn_subset _ _))
    conv_lhs => rw [← hR]
    exact congrArg _ (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
        ((e.image _).trans (Topology.IsEmbedding.subtypeVal.homeomorphImage _))))

end Regions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {a b : Fin 1 → Circle → S}

/-- **Half the Euler characteristic.**  If two disjoint circles cut a closed surface into two
homeomorphic parts, then twice the Euler measure of one part is the Euler characteristic. -/
theorem two_mul_eulerMeasure_half (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Disjoint (range (a 0)) (range (b 0)))
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {U V : Set S}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hc : U ∪ V = offCurves (range ∘ a) (range ∘ b)) (e : U ≃ₜ V) :
    2 * eulerMeasure (range ∘ a) (range ∘ b) (U.indicator 1) =
      AlgebraicTopology.eulerCharacteristic S := by
  have hdis : ∀ i j s t, a i s ≠ b j t := fun i j s t h => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at h
    exact disjoint_left.1 hab ⟨s, rfl⟩ ⟨t, h.symm⟩
  have h0 : ∀ R, cornerCount (range ∘ a) (range ∘ b) R = 0 := fun R => by
    have : IsEmpty {p : S // IsCrossing (range ∘ a) (range ∘ b) p} := ⟨fun p => by
      obtain ⟨c, -, hp, hax⟩ := p.2
      have h := hax 0 (Metric.mem_ball_self one_pos)
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (h.1.2 Complex.zero_im)
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 (h.2.2 Complex.zero_re)
      exact hdis i j s t (hs.trans ht.symm)⟩
    simp [cornerCount_eq_ncard_crossings, eq_empty_of_isEmpty]
  have hsame : eulerMeasure (range ∘ a) (range ∘ b) (U.indicator 1) =
      eulerMeasure (range ∘ a) (range ∘ b) (V.indicator 1) := by
    rw [eulerMeasure_indicator h0 hU hV hUV hc, eulerMeasure_indicator h0 hV hU hUV.symm
      ((union_comm V U).trans hc), finsum_component_eq e]
  have hconst : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, ∀ t ∈ R, s ∈ V → t ∈ V := by
    rintro _ ⟨x, -, rfl⟩ s hs t ht hsV
    rw [connectedComponentIn_eq hs, region_eq hV hU hUV.symm ((union_comm V U).trans hc) hsV] at ht
    exact connectedComponentIn_subset _ _ ht
  have hf : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R,
      (-V.indicator 1 : S → ℤ) s = regionValue (-V.indicator 1) R := fun R hR s hs => by
    classical
    have hne : R.Nonempty := ⟨s, hs⟩
    rw [regionValue, dif_pos hne, Pi.neg_apply, Pi.neg_apply, indicator_apply, indicator_apply,
      if_congr ⟨hconst R hR s hs _ hne.some_mem, hconst R hR _ hne.some_mem s hs⟩ rfl rfl]
    rfl
  have hadd := eulerMeasure_add_const ha hb (fun i j s t h => (hdis i j s t h).elim) hsa hsb hf 1
  have hneg : eulerMeasure (range ∘ a) (range ∘ b) (-V.indicator 1) =
      -eulerMeasure (range ∘ a) (range ∘ b) (V.indicator 1) := by
    rw [eulerMeasure, eulerMeasure, ← finsum_neg_distrib]
    refine finsum_congr fun R => ?_
    rw [← finsum_neg_distrib]
    refine finsum_congr fun _ => ?_
    rw [regionValue, regionValue]
    split_ifs <;> simp
  have hone : eulerMeasure (range ∘ a) (range ∘ b) (fun p => (-V.indicator 1 : S → ℤ) p + 1) =
      eulerMeasure (range ∘ a) (range ∘ b) (U.indicator 1) := eulerMeasure_congr fun p hp => by
    rcases hc.ge hp with h | h
    · simp [h, disjoint_left.1 hUV h]
    · simp [h, disjoint_right.1 hUV h]
  rw [hone, hneg, ← hsame] at hadd
  push_cast at hadd
  linarith

end FurtherNotions.SteinFillable
