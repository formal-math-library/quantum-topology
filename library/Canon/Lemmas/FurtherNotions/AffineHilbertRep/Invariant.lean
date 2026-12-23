/-
The invariant of an irreducible Hilbert representation of the affine Temperley-Lieb category.
-/
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.LowestWeight

/-!
# The invariant of an irreducible representation of the affine category

An irreducible representation has exactly one invariant, which fixes it up to unitary equivalence;
whole turns act trivially exactly when the invariant is one of the annular category.

## Main results

* `FurtherNotions.AffineHilbertRep.IsIrreducible.existsUnique_hasInvariant`.
* `FurtherNotions.AffineHilbertRep.IsIrreducible.isValid_iff`.
* `FurtherNotions.AffineHilbertRep.IsIrreducible.unitarilyEquivalent_iff`.
-/

universe u v

open scoped InnerProductSpace
open AnnularTL AnnularTL.HilbertRep

namespace FurtherNotions.AffineHilbertRep

variable {δ : ℝ} {V : AffineHilbertRep.{u} δ}

/-- Whole turns act trivially on an irreducible representation with a nonzero space at an empty
boundary, as a turn does not change a diagram from there. -/
theorem IsIrreducible.map_eq_of_looselyEquivalent (hV : V.IsIrreducible) {s : Bool}
    [Nontrivial (V.space (.empty s))] {x y : ShadedObj} (D D' : ShadedDiagram x y)
    (h : D.1.LooselyEquivalent D'.1) : V.map D = V.map D' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.empty s))
  refine ContinuousLinearMap.ext_on (hV.dense_span_range_map hv x) ?_
  rintro _ ⟨E, rfl⟩
  have h1 := congr($(V.map_comp D E) v)
  have h2 := congr($(V.map_comp D' E) v)
  obtain ⟨h3, h4⟩ := Diagram.twist_comp D.1 E.1 c
  rw [hc] at h3 h4
  have h5 : D'.1.comp E.1 = D.1.comp E.1 := by
    rw [h3]
    show (D.1.comp E.1).shiftInner (c * (0 : ℕ)) = _
    rw [Nat.cast_zero, mul_zero, Diagram.shiftInner_zero]
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [h4]
  exact congrArg (fun F : ShadedDiagram (.empty s) y => ((δ : ℂ) ^ D.1.circles E.1 • V.map F) v)
    (Subtype.ext h5.symm)

/-- At lowest weight zero the invariant is that of the representation of the annular category. -/
theorem hasInvariant_toAnnular
    (h : ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y), D.1.LooselyEquivalent D'.1 →
      V.map D = V.map D') (inv : Invariant) :
    (V.toAnnular h).HasInvariant inv ↔ V.HasInvariant inv := by
  have h0 : (V.toAnnular h).HasLowestWeight 0 ↔ ∃ s, Nontrivial (V.space (.empty s)) := by
    refine ⟨fun h0 => exists_nontrivial_empty h0, fun ⟨s, hs⟩ => ⟨⟨.empty s, rfl, hs⟩, ?_⟩⟩
    exact fun x hx => absurd hx (Nat.not_lt_zero _)
  match inv with
  | .rotation k ω =>
    constructor
    · rintro ⟨hk, hω⟩
      exact ⟨fun x hx => hk.2 x (Nat.mul_lt_mul_of_pos_left hx Nat.two_pos), nontrivial_marked hk,
        fun v => hω v (mem_lowestWeightVectors hk v)⟩
    · rintro ⟨hlow, hn, hω⟩
      exact ⟨⟨⟨.marked k, rfl, hn⟩, fun x hx => hlow x (Nat.lt_of_mul_lt_mul_left hx)⟩,
        fun v _ => hω v⟩
  | .loop t =>
    exact and_congr h0 (and_congr Iff.rfl (forall_congr' fun s =>
      ⟨fun h v => congr($h v), fun h => ContinuousLinearMap.ext h⟩))
  | .shading s =>
    constructor
    · rintro ⟨-, hl, hs, hs'⟩
      exact ⟨hs, hs', fun s' v => congr($(hl s') v)⟩
    · rintro ⟨hs, hs', hl⟩
      exact ⟨h0.2 ⟨s, hs⟩, fun s' => ContinuousLinearMap.ext (hl s'), hs, hs'⟩

/-- A representation has at most one invariant. -/
theorem HasInvariant.unique {i i' : Invariant} (h : V.HasInvariant i) (h' : V.HasInvariant i') :
    i = i' := by
  have hempty : ∀ {k : ℕ+} {ω : ℂ}, V.HasInvariant (.rotation k ω) →
      ∀ s, ¬ Nontrivial (V.space (.empty s)) := fun {k ω} hk s =>
    not_nontrivial_iff_subsingleton.2 (hk.1 (.empty s) k.pos)
  have hscalar : ∀ {x : ShadedObj} (a b : ℂ), Nontrivial (V.space x) →
      (∀ v : V.space x, a • v = b • v) → a = b := fun {x} a b hx hab => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V.space x)
    exact smul_left_injective ℂ hv (hab v)
  match i, h, i', h' with
  | .rotation k ω, h, .rotation k' ω', h' =>
    obtain rfl : k = k' := by
      rcases lt_trichotomy k k' with hlt | rfl | hlt
      · exact absurd (h'.1 (.marked k) hlt) (not_subsingleton_iff_nontrivial.2 h.2.1)
      · rfl
      · exact absurd (h.1 (.marked k') hlt) (not_subsingleton_iff_nontrivial.2 h'.2.1)
    rw [hscalar ω ω' h.2.1 fun v => (h.2.2 v).symm.trans (h'.2.2 v)]
  | .rotation k _, h, .loop _, h' => exact absurd h'.1.choose_spec (hempty h _)
  | .rotation k _, h, .shading _, h' => exact absurd h'.1 (hempty h _)
  | .loop _, h, .rotation k _, h' => exact absurd h.1.choose_spec (hempty h' _)
  | .shading _, h, .rotation k _, h' => exact absurd h.1 (hempty h' _)
  | .loop t, h, .loop t', h' =>
    obtain ⟨s, hs⟩ := h.1
    rw [Complex.ofReal_injective
      (hscalar (t : ℂ) t' hs fun v => (h.2.2 s v).symm.trans (h'.2.2 s v))]
  | .loop t, h, .shading s, h' =>
    refine absurd (Complex.ofReal_eq_zero.1 (hscalar (t : ℂ) 0 h'.1 fun v => ?_)) h.2.1.ne'
    rw [← h.2.2 s v, h'.2.2 s v, zero_smul]
  | .shading s, h, .loop t, h' =>
    refine absurd (Complex.ofReal_eq_zero.1 (hscalar (t : ℂ) 0 h.1 fun v => ?_)) h'.2.1.ne'
    rw [← h'.2.2 s v, h.2.2 s v, zero_smul]
  | .shading s, h, .shading s', h' =>
    by_contra hne
    have e : s' = !s := Bool.eq_not.2 fun h0 => hne (by rw [h0])
    exact not_nontrivial_iff_subsingleton.2 h.2.1 (e ▸ h'.1)

/-- Irreducibility does not depend on whether whole turns are divided out. -/
theorem IsIrreducible.toAnnular (hV : V.IsIrreducible)
    (h : ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y), D.1.LooselyEquivalent D'.1 →
      V.map D = V.map D') : (V.toAnnular h).IsIrreducible :=
  ⟨hV.1, fun W hW => hV.2 W hW.1 hW.2⟩

/-- **An irreducible representation of the affine category has exactly one invariant.** -/
theorem IsIrreducible.existsUnique_hasInvariant (hV : V.IsIrreducible) :
    ∃! inv : Invariant, V.HasInvariant inv := by
  suffices ∃ inv : Invariant, V.HasInvariant inv from
    this.imp fun inv h => ⟨h, fun inv' h' => h'.unique h⟩
  by_cases h0 : ∃ s, Nontrivial (V.space (.empty s))
  · obtain ⟨s, hs⟩ := h0
    have h : ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y), D.1.LooselyEquivalent D'.1 →
        V.map D = V.map D' := fun x y => hV.map_eq_of_looselyEquivalent (s := s)
    obtain ⟨inv, ⟨-, hinv⟩, -⟩ := HilbertRep.existsUnique_invariant (fun E D => E.2.comp D.2)
      (fun D => D.2.adjoint) (hV.toAnnular h)
    exact ⟨inv, (hasInvariant_toAnnular h inv).1 hinv⟩
  classical
  have hex : ∃ k : ℕ, ∃ hk : 0 < k, Nontrivial (V.space (.marked ⟨k, hk⟩)) := by
    obtain ⟨x | k, hx⟩ := hV.1
    · exact absurd ⟨x, hx⟩ h0
    · exact ⟨k, k.pos, hx⟩
  obtain ⟨hk, hn⟩ := Nat.find_spec hex
  have hlow : ∀ z : ShadedObj, z.weight < (⟨Nat.find hex, hk⟩ : ℕ+) →
      Subsingleton (V.space z) := by
    rintro (s | j) hz
    · exact not_nontrivial_iff_subsingleton.1 fun h => h0 ⟨s, h⟩
    · exact not_nontrivial_iff_subsingleton.1 fun h => Nat.find_min hex hz ⟨j.pos, h⟩
  obtain ⟨-, ω, hω⟩ := hV.exists_rotation_scalar hlow
  exact ⟨.rotation ⟨Nat.find hex, hk⟩ ω, hlow, hn, hω⟩

/-- **Whole turns act trivially on an irreducible representation exactly when its invariant is one
of the annular category**, that is, unless the rotation of `[k]` acts by `ω` with `ω ^ k ≠ 1`. -/
theorem IsIrreducible.isValid_iff (hV : V.IsIrreducible) {inv : Invariant}
    (hi : V.HasInvariant inv) :
    inv.IsValid ↔ ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y), D.1.LooselyEquivalent D'.1 →
      V.map D = V.map D' := by
  match inv, hi with
  | .loop t, hi =>
    obtain ⟨s, hs⟩ := hi.1
    exact iff_of_true hi.2.1 fun x y => hV.map_eq_of_looselyEquivalent (s := s)
  | .shading s, hi =>
    have := hi.1
    exact iff_of_true trivial fun x y => hV.map_eq_of_looselyEquivalent (s := s)
  | .rotation k ω, hi =>
    have := hi.2.1
    have hω := rotation_scalar_ne_zero hi.2.2
    obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.marked k))
    constructor
    · rintro (hk : ω ^ (k : ℕ) = 1) x y D D' ⟨c, hc⟩
      refine ContinuousLinearMap.ext_on (hV.dense_span_range_map hv x) ?_
      rintro _ ⟨E, rfl⟩
      have h1 := congr($(V.map_comp D E) v)
      have h2 := congr($(V.map_comp D' E) v)
      obtain ⟨h3, h4⟩ := Diagram.twist_comp D.1 E.1 c
      rw [hc] at h3 h4
      have h5 : (D.1.comp E.1).comp (turn k (c * k)).1 = D'.1.comp E.1 := by
        rw [h3]
        refine (Diagram.comp_rotation _ _).1.trans (congrArg (Diagram.shiftInner · _) ?_)
        show 2 * (c * (k : ℤ)) = c * ((2 * (k : ℕ) : ℕ) : ℤ)
        push_cast
        ring
      have h6 := congr($(V.map_comp_map (E := ⟨D.1.comp E.1, D.2.comp E.2⟩) (D := turn k (c * k))
        (F := ⟨D'.1.comp E.1, D'.2.comp E.2⟩) h5 (Diagram.comp_rotation _ _).2) v)
      rw [ContinuousLinearMap.comp_apply, map_turn_apply hi.2.2 hω, mul_comm c, zpow_mul,
        zpow_natCast, hk, one_zpow, one_smul] at h6
      refine h1.trans (Eq.trans ?_ h2.symm)
      rw [h4, smul_apply, smul_apply, h6]
    · intro h
      have h1 := congr($(h _ _ (turn k 0) (turn k k) (Diagram.rotation_looselyEquivalent
        ⟨1, by simp [ShadedObj.weight]⟩)) v)
      rw [map_turn_apply hi.2.2 hω, map_turn_apply hi.2.2 hω, zpow_zero, zpow_natCast] at h1
      exact smul_left_injective ℂ hv h1.symm

/-- An invariant passes to a unitarily equivalent representation. -/
theorem HasInvariant.of_unitarilyEquivalent {W : AffineHilbertRep.{v} δ}
    (h : V.UnitarilyEquivalent W) {inv : Invariant} (hi : V.HasInvariant inv) :
    W.HasInvariant inv := by
  obtain ⟨U, hU⟩ := h
  have hn : ∀ {x}, Nontrivial (V.space x) → Nontrivial (W.space x) :=
    fun {x} h => (U x).toLinearEquiv.toEquiv.nontrivial_congr.1 h
  have hs : ∀ {x}, Subsingleton (V.space x) → Subsingleton (W.space x) :=
    fun {x} h => (U x).toLinearEquiv.toEquiv.subsingleton_congr.1 h
  have hop : ∀ {x} (D : ShadedDiagram x x) {a : ℂ}, (∀ v, V.map D v = a • v) →
      ∀ w, W.map D w = a • w := fun {x} D a h w => by
    obtain ⟨v, rfl⟩ := (U x).surjective w
    rw [← hU, h, map_smul]
  match inv, hi with
  | .rotation k ω, hi => exact ⟨fun x hx => hs (hi.1 x hx), hn hi.2.1, hop _ hi.2.2⟩
  | .loop t, hi => exact ⟨hi.1.imp fun _ => hn, hi.2.1, fun s => hop _ (hi.2.2 s)⟩
  | .shading s, hi =>
    refine ⟨hn hi.1, hs hi.2.1, fun s' w => ?_⟩
    rw [hop _ (a := 0) (fun v => (hi.2.2 s' v).trans (zero_smul ℂ v).symm), zero_smul]

/-- A nonzero space has a unit vector. -/
theorem exists_norm_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] :
    ∃ v : E, ‖v‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- **Irreducible representations of the affine category are unitarily equivalent exactly when they
have the same invariant.** -/
theorem IsIrreducible.unitarilyEquivalent_iff {W : AffineHilbertRep.{v} δ} (hV : V.IsIrreducible)
    (hW : W.IsIrreducible) {inv : Invariant} (hi : V.HasInvariant inv) :
    V.UnitarilyEquivalent W ↔ W.HasInvariant inv := by
  refine ⟨fun h => hi.of_unitarilyEquivalent h, fun hi' => ?_⟩
  match inv, hi, hi' with
  | .rotation k ω, hi, hi' =>
    have := hi.2.1
    have := hi'.2.1
    obtain ⟨v, hv⟩ := exists_norm_eq_one (E := V.space (.marked k))
    obtain ⟨w, hw⟩ := exists_norm_eq_one (E := W.space (.marked k))
    refine hV.unitarilyEquivalent_of_inner_eq hW (v := v) (w := w)
      (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)) fun D => ?_
    by_cases h : D.1.throughCount = 2 * (k : ℕ)
    · obtain ⟨j, rfl⟩ := exists_eq_turn D h
      rw [map_turn_apply hi.2.2 (rotation_scalar_ne_zero hi.2.2),
        map_turn_apply hi'.2.2 (rotation_scalar_ne_zero hi'.2.2), inner_smul_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv, hw]
    · rw [V.map_eq_zero_of_throughCount_ne (x := .marked k) hi.1 D h,
        W.map_eq_zero_of_throughCount_ne (x := .marked k) hi'.1 D h]
      simp
  | .loop t, hi, hi' =>
    obtain ⟨s, hs⟩ := hi.1
    obtain ⟨s', hs'⟩ := hi'.1
    have h := fun x y => hV.map_eq_of_looselyEquivalent (s := s) (x := x) (y := y)
    have h' := fun x y => hW.map_eq_of_looselyEquivalent (s := s') (x := x) (y := y)
    exact (HilbertRep.unitarilyEquivalent_iff_invariant (fun E D => E.2.comp D.2)
      (fun D => D.2.adjoint) (hV.toAnnular h) (hW.toAnnular h') (inv := .loop t) (inv' := .loop t)
      hi.2.1 ((hasInvariant_toAnnular h _).2 hi) hi.2.1 ((hasInvariant_toAnnular h' _).2 hi')).2 rfl
  | .shading s, hi, hi' =>
    have := hi.1
    have := hi'.1
    have h := fun x y => hV.map_eq_of_looselyEquivalent (s := s) (x := x) (y := y)
    have h' := fun x y => hW.map_eq_of_looselyEquivalent (s := s) (x := x) (y := y)
    exact (HilbertRep.unitarilyEquivalent_iff_invariant (fun E D => E.2.comp D.2)
      (fun D => D.2.adjoint) (hV.toAnnular h) (hW.toAnnular h') (inv := .shading s)
      (inv' := .shading s) trivial ((hasInvariant_toAnnular h _).2 hi) trivial
      ((hasInvariant_toAnnular h' _).2 hi')).2 rfl

end FurtherNotions.AffineHilbertRep
