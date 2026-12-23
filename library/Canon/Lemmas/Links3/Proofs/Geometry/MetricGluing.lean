import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.WedgeDoubling
import Canon.Published3.Geometry.MetricGluing

/-!
# Doubles of parts of hyperbolic space

The proofs about cone manifolds double a part of hyperbolic space along a part of its boundary.  The
double is a space with segments that is covered by two copies of the given set.  These are the
gluings in the official sense in which any two points are joined by a segment.
-/

open Set

namespace Published3.Links

variable {C : Type*} [MetricSpace C] {side face : Set Hyperbolic.UpperHalfSpace} {L : Set Bool}
  {F : Hyperbolic.UpperHalfSpace → Bool → C}

/-- A segment from one layer of a double to the other passes through the face. -/
theorem exists_dist_eq_of_isDoubling (h : Hyperbolic.IsDoubling side face L F)
    (hside : IsClosed side) {b b' : Bool} (hb : b ∈ L) (hb' : b' ∈ L) (hbb : b ≠ b')
    {Y Y' : Hyperbolic.UpperHalfSpace} (hY : Y ∈ side) (hY' : Y' ∈ side) :
    ∃ Z ∈ side ∩ face, dist (F Y b) (F Y' b') = dist Y Z + dist Z Y' := by
  obtain ⟨γ, h0, h1, hγ⟩ := h.segment (F Y b) (F Y' b')
  set d := dist (F Y b) (F Y' b')
  have hd0 : 0 ≤ d := dist_nonneg
  have hcl : ∀ c ∈ L, IsClosed ((fun Y => F Y c) '' side) := fun c hc => by
    have hi : Isometry fun Y : side => F Y c := Isometry.of_dist_eq fun Y Z =>
      h.dist_eq c hc _ Y.2 _ Z.2
    have := hside.completeSpace_coe
    rw [image_eq_range]
    exact hi.isClosedEmbedding.isClosed_range
  let γ' : Icc 0 d → C := fun s => γ s
  have hcont : Continuous γ' :=
    (Isometry.of_dist_eq fun s t : Icc 0 d => hγ s s.2 t t.2).continuous
  have : PreconnectedSpace (Icc 0 d) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨s, -, ⟨Z, hZ, hs⟩, ⟨Z', hZ', hs'⟩⟩ := isPreconnected_closed_iff.1 isPreconnected_univ
    (γ' ⁻¹' ((fun Y => F Y b) '' side)) (γ' ⁻¹' ((fun Y => F Y b') '' side))
    ((hcl b hb).preimage hcont) ((hcl b' hb').preimage hcont) (fun s _ => by
      obtain ⟨Z, hZ, c, -, hc⟩ := h.surj (γ' s)
      rcases eq_or_ne c b with rfl | hcb
      · exact .inl ⟨Z, hZ, hc⟩
      · exact .inr ⟨Z, hZ, (Bool.eq_not_of_ne hcb).trans (Bool.eq_not_of_ne hbb.symm).symm ▸ hc⟩)
    ⟨⟨0, le_rfl, hd0⟩, trivial, Y, hY, h0.symm⟩ ⟨⟨d, hd0, le_rfl⟩, trivial, Y', hY', h1.symm⟩
  obtain ⟨rfl, hbb' | hZf⟩ := (h.eq_iff Z hZ Z' hZ' b hb b' hb').1 (hs.trans hs'.symm)
  · exact absurd hbb' hbb
  · refine ⟨Z, ⟨hZ, hZf⟩, ?_⟩
    have e1 : dist (F Y b) (F Z b) = s := by
      rw [← h0, show F Z b = γ s from hs, hγ 0 ⟨le_rfl, hd0⟩ s s.2, zero_sub, abs_neg,
        abs_of_nonneg s.2.1]
    have e2 : dist (F Z b') (F Y' b') = d - s := by
      rw [← h1, show F Z b' = γ s from hs', hγ s s.2 d ⟨hd0, le_rfl⟩, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 s.2.2)]
    rw [← h.dist_eq b hb Y hY Z hZ, ← h.dist_eq b' hb' Z hZ Y' hY', e1, e2]
    ring

/-- **Doubles.**  Let `side` be a closed set of hyperbolic space and `face` a set that meets it in a
closed set with a point.  A metric space is the double of `side` along `face`, with layers `L`,
exactly when it is the official gluing of the layers and any two of its points are joined by a
segment. -/
theorem isDoubling_iff (hside : IsClosed side) (hface : IsClosed (side ∩ face))
    (hne : (side ∩ face).Nonempty) :
    Hyperbolic.IsDoubling side face L F ↔
      IsMetricGluing (fun (_ : L) (Y : ↥(side ∩ face)) => (⟨Y, Y.2.1⟩ : side))
        (fun (b : L) (Y : side) => F Y b) ∧
      ∀ p q : C, ∃ γ : ℝ → C, γ 0 = p ∧ γ (dist p q) = q ∧
        ∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q), dist (γ s) (γ t) = |s - t| := by
  have := hne.to_subtype
  constructor
  · intro h
    refine ⟨⟨inferInstance, fun _ => Isometry.of_dist_eq fun _ _ => rfl, fun _ => ?_,
      fun b => Isometry.of_dist_eq fun Y Z => h.dist_eq b b.2 _ Y.2 _ Z.2, fun c => ?_,
      fun b b' Y => (h.eq_iff Y Y.2.1 Y Y.2.1 b b.2 b' b'.2).2 ⟨rfl, .inr Y.2.2⟩,
      fun {b b'} hbb Y Y' => le_antisymm (le_ciInf fun Z => ?_) ?_⟩, h.segment⟩
    · have h1 : range (fun Y : ↥(side ∩ face) => (⟨Y, Y.2.1⟩ : side)) =
          Subtype.val ⁻¹' (side ∩ face) := by
        ext Y
        exact ⟨fun ⟨Z, hZ⟩ => hZ ▸ Z.2, fun hY => ⟨⟨Y, hY⟩, rfl⟩⟩
      rw [h1]
      exact hface.preimage continuous_subtype_val
    · obtain ⟨Y, hY, b, hb, hc⟩ := h.surj c
      exact ⟨⟨b, hb⟩, ⟨Y, hY⟩, hc⟩
    · have h1 : F Z b = F Z b' :=
        (h.eq_iff Z Z.2.1 Z Z.2.1 b b.2 b' b'.2).2 ⟨rfl, .inr Z.2.2⟩
      refine (dist_triangle _ (F Z b) _).trans_eq (congrArg₂ _ (h.dist_eq b b.2 Y Y.2 Z Z.2.1) ?_)
      rw [h1]
      exact h.dist_eq b' b'.2 Z Z.2.1 Y' Y'.2
    · obtain ⟨Z, hZ, h1⟩ := exists_dist_eq_of_isDoubling h hside b.2 b'.2
        (fun e => hbb (Subtype.ext e)) Y.2 Y'.2
      rw [h1]
      exact ciInf_le ⟨0, by rintro _ ⟨Z, rfl⟩; positivity⟩ (⟨Z, hZ⟩ : ↥(side ∩ face))
  · rintro ⟨h, hs⟩
    refine ⟨fun b hb Y hY Y' hY' => (h.isometry ⟨b, hb⟩).dist_eq ⟨Y, hY⟩ ⟨Y', hY'⟩, ?_, ?_, hs⟩
    · intro Y hY Y' hY' b hb b' hb'
      rcases eq_or_ne b b' with rfl | hbb
      · refine ⟨fun e => ⟨?_, .inl rfl⟩, fun e => e.1 ▸ rfl⟩
        exact congrArg Subtype.val ((h.isometry ⟨b, hb⟩).injective (a₁ := ⟨Y, hY⟩)
          (a₂ := ⟨Y', hY'⟩) e)
      refine ⟨fun e => ?_, ?_⟩
      · have h1 := h.dist_eq (l := ⟨b, hb⟩) (m := ⟨b', hb'⟩) (fun e => hbb (congrArg Subtype.val e))
          ⟨Y, hY⟩ ⟨Y', hY'⟩
        rw [show F Y b = F Y' b' from e, dist_self] at h1
        obtain rfl : Y = Y' := dist_le_zero.1 ((le_ciInf fun Z => dist_triangle Y _ Y').trans_eq
          h1.symm)
        refine ⟨rfl, .inr (hface.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)).2⟩
        obtain ⟨Z, hZ⟩ := exists_lt_of_ciInf_lt (h1.symm.trans_lt hε)
        exact ⟨Z, Z.2, (le_add_of_nonneg_right dist_nonneg).trans_lt hZ⟩
      · rintro ⟨rfl, e | hf⟩
        · exact absurd e hbb
        · exact h.apply_inclusion ⟨b, hb⟩ ⟨b', hb'⟩ ⟨Y, hY, hf⟩
    · intro c
      obtain ⟨b, Y, hc⟩ := h.exists_eq c
      exact ⟨Y, Y.2, b, b.2, hc⟩

end Published3.Links
