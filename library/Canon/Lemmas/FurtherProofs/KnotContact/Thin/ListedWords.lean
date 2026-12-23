/-
The words in the differentials of a family of thin knots, from the list of their discs.
-/
import Canon.Lemmas.KnotContact.WeightUnique
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ListedDiscs

/-!
# The words of a family of thin knots

If every disc of the thin knots is listed, then the parts of their differentials have the words of
the list.  This is so for structures near the model.

## Main results

* `KnotContact.Thin.KnotFamily.IsThin.hasFamilyWords`
* `KnotContact.Thin.KnotFamily.eventually_hasFamilyWords`
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Thin.KnotFamily

open NgDGA

variable {n M q : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ}
  {cap : ∀ β, ReebChord (T.knot β) → EndOperator} {J : Phase → Phase →L[ℝ] Phase}
  {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
    FreeAlgebra Coefficient (SlicedChord n (M * q))}

/-- **The words of a family of thin knots** are those of its list of discs. -/
theorem IsThin.hasFamilyWords (hT : T.IsThin δ b ε) (hm : 0 < M * q) (hε : 0 < ε)
    (h : T.IsDifferential cap J flat half)
    (hlist : ∀ β, β.IsClosed M → ∀ (D : ConeDisc (T.knot β) J) (x : SlicedChord n (M * q))
      (y : Fin D.arity → SlicedChord n (M * q)), D.positive = T.name β x →
      (∀ i, D.negative i = T.name β (y i)) → T.IsListed β D x y) :
    HasFamilyWords flat half := by
  have hdeg {β} (hβ : β.IsClosed M) {D : ConeDisc (T.knot β) J} {x : SlicedChord n (M * q)}
      {y : Fin D.arity → SlicedChord n (M * q)} (hx : D.positive = T.name β x)
      (hy : ∀ i, D.negative i = T.name β (y i)) (hD : D.IsRigid) :
      ((List.ofFn y).map SlicedChord.degree).sum + 1 = x.degree := by
    have h1 := (hT.isNaming β hβ).degree
    have h2 : D.positive.degree = ∑ i, (D.negative i).degree + 1 := hD
    simp only [hx, hy, h1] at h2
    rw [h2, List.map_ofFn, List.sum_ofFn]
    rfl
  have hpi (σ : ℤˣ) : ((σ : ℤ) : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero) Real.pi_ne_zero
  have hhalf {β} (hβ : β.IsClosed M) {σ : ℤˣ} {x : SlicedChord n (M * q)}
      {w : List (SlicedChord n (M * q))} {a : Fin 3 → ℤ} (hw : wordCount w a (half β σ x) ≠ 0) :
      x.IsLong ∧ (∀ y ∈ w, y ∈ x.halfChords σ) ∧ (w.map SlicedChord.degree).sum + 1 = x.degree ∧
        ∀ i j, x = .c (restSlice (M * q) σ) i j → ∃ δ : ℤˣ, a = turnClass σ δ ∧
          w.length ≤ 1 ∧ (w.length = 0 → i = j) ∧ ∀ y ∈ w, ∃ s o, (y = .a s o ∨ y = .b s o) ∧
            o.1 = (i, j) ∧ if δ = 1 then i < j else j < i := by
    obtain ⟨D, y, rfl, hx, hy, hr, hP, ha⟩ :=
      (h.half β hβ σ x).exists_disc (hT.isNaming β hβ).bijective hw
    obtain ⟨h1, -⟩ | ⟨σ', δ, τ, h1, -, -, h2, h3, h4⟩ := hlist β hβ D x y hx hy
    · exact absurd (hP.eq h1) (hpi σ)
    · obtain rfl : σ' = σ := by
        have h5 := mul_right_cancel₀ Real.pi_ne_zero (h1.eq hP)
        exact Units.ext (by exact_mod_cast h5)
      refine ⟨h2, fun z hz => ?_, hdeg hβ hx hy hr, fun i j hx => ⟨δ, ?_, ?_⟩⟩
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hz
        exact h3 l
      · exact hasFramedWeight_eq D ha (h4 i j hx).1
      · obtain ⟨-, h5, h6, h7⟩ := h4 i j hx
        rw [List.length_ofFn]
        refine ⟨h5, h6, fun z hz => ?_⟩
        obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hz
        exact h7 l
  refine ⟨fun β hβ => ⟨fun x => (T.name β x).length, fun x w a hw => ?_⟩, fun β hβ σ x w a hw => ?_,
    fun β hβ σ i j w a hw => ?_, fun β hβ => ?_⟩
  · obtain ⟨D, y, rfl, hx, hy, hr, hP, ha⟩ :=
      (h.flat β hβ x).exists_disc (hT.isNaming β hβ).bijective hw
    obtain ⟨-, h1, h2⟩ | ⟨σ, -, -, h1, -⟩ := hlist β hβ D x y hx hy
    · exact ⟨h1, hasFramedWeight_eq D ha h2, hdeg hβ hx hy hr⟩
    · exact absurd (h1.eq hP) (hpi σ)
  · obtain ⟨h1, h2, h3, -⟩ := hhalf hβ hw
    exact ⟨h1, h2, h3⟩
  · obtain ⟨-, -, h1, h2⟩ := hhalf hβ hw
    obtain ⟨δ, h3, h4, h5, h6⟩ := h2 i j rfl
    refine ⟨δ, h3, ?_⟩
    rcases w with _ | ⟨y, _ | _⟩
    · exact .inl ⟨h5 rfl, rfl⟩
    · obtain ⟨s, o, rfl | rfl, h7, h8⟩ := h6 y (by simp)
      · exact .inr ⟨s, o, h7, rfl, h8⟩
      · simp [SlicedChord.degree] at h1
    · simp at h4
  · obtain ⟨g, hg⟩ := hT.exists_turns hm hε hβ
    have key {P : ConeDisc (T.knot β) J → Prop} {x p} (h : T.IsPart cap J β P x p) {k : ℤ}
        (hP : ∀ D, P D → D.RotatesBy (k * Real.pi)) : p ∈ homog Coefficient g (g x + k) := by
      refine mem_of_wordCount (S := (homog Coefficient g (g x + k)).toAddSubgroup)
        fun w a hw => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, ?_, rfl⟩)
      obtain ⟨D, y, rfl, hx, hy, -, hD, -⟩ := h.exists_disc (hT.isNaming β hβ).bijective hw
      rw [List.map_ofFn, List.sum_ofFn]
      exact hg D x y hx hy k (hP D hD)
    refine ⟨g, fun x => ⟨?_, fun σ => key (h.half β hβ σ x) fun D hD => hD⟩⟩
    have h1 := key (h.flat β hβ x) (k := 0) fun D hD => by rwa [Int.cast_zero, zero_mul]
    rwa [Int.cast_zero, add_zero] at h1

/-- **Near the model the parts of the differentials have the words of the list**, since all discs
are listed. -/
theorem eventually_hasFamilyWords (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      (∀ β : Blocks n, β.IsClosed M → ∀ s, ‖T.knot β 0 s‖ ≤ 3) →
      ∀ {cap : ∀ β, ReebChord (T.knot β) → EndOperator} {J : ℕ → Phase → Phase →L[ℝ] Phase}
        {flat : ℕ → Blocks n → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))}
        {half : ℕ → Blocks n → ℤˣ → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))},
      T.IsApproximation cap J flat half → ∀ᶠ j in atTop,
        (∀ β, β.IsClosed M → ∀ (D : ConeDisc (T.knot β) (J j)) (x : SlicedChord n (M * q))
          (y : Fin D.arity → SlicedChord n (M * q)), D.positive = T.name β x →
          (∀ i, D.negative i = T.name β (y i)) → T.IsListed β D x y) ∧
        HasFamilyWords (flat j) (half j) := by
  filter_upwards [eventually_isListed n hM hδ b, eventually_gt_atTop 0] with q h1 hq
  filter_upwards [h1, self_mem_nhdsWithin] with ε h1 (hε : 0 < ε) T hT hR cap J flat half h
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  filter_upwards [(eventually_all_finite hfin).2 fun β _ => eventually_imp_distrib_left.2
    fun hβ : β.IsClosed M =>
      h1 T hT β hβ ((h.isDifferential 0).isRegular β hβ).transverse.1.hasMorseChords (hR β hβ) J
        h.tendsto fun j => ((h.isDifferential j).isRegular β hβ).admissible.1] with j hj
  have h2 := fun β (hβ : β.IsClosed M) => hj β hβ.length_eq hβ
  exact ⟨h2, hT.hasFamilyWords (Nat.mul_pos hM hq) hε (h.isDifferential j) h2⟩

end KnotContact.Thin.KnotFamily

end
