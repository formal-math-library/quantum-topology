/-
Coordinates of cusps and official systems of horoballs.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.CuspRegion

/-!
# Coordinates of cusps and systems of horoballs

The official `Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem` asks that the closed
horoballs with coordinates `g i` are embedded and disjoint in the quotient, with compact
complement. The proofs use `Hyperbolic.CompleteStructure.IsCuspCoordinates`, which asks this of
the open horoballs.

## Main results

* `Published2.Links.HoroballSystem.isCuspCoordinates_iff`: coordinates in the sense of the proofs
  are those for which the horoballs of all heights greater than one are an official system.
* `Published2.Links.HoroballSystem.isHoroballSystem_iff`: the official systems are those that are
  coordinates in the sense of the proofs for some height smaller than one.
* `Published2.Links.HoroballSystem.finite_of_horoballs`: such horoballs are finite in number.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups

namespace Published2.Links.HoroballSystem

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- The dilations by two factors compose to the dilation by the product. -/
theorem dilationMatrix_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    dilationMatrix c hc * dilationMatrix d hd = dilationMatrix (c * d) (mul_pos hc hd) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [dilationMatrix, Real.sqrt_mul hc.le, mul_comm]

/-- The dilation by one is the identity. -/
theorem dilationMatrix_one : dilationMatrix 1 one_pos = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilationMatrix]

/-- An isometry is a translation by one vector only in a coordinate. -/
theorem eq_of_apply_smul_eq {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : SL(2, ℂ)} {a a' : ℂ}
    (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift a p)
    (h' : ∀ p, γ (g • p) = g • UpperHalfSpace.shift a' p) : a = a' :=
  add_left_cancel (congrArg UpperHalfSpace.z
    (smul_left_cancel g ((h (.mk 0 1 one_pos)).symm.trans (h' _))))

/-- **The coordinates of the proofs are limits of official horoball systems.** In the coordinates
`g i` let the elements `m i`, `l i` of the group be the translations by `a i`, `b i`. Then these
are coordinates of the cusps in the sense of the proofs exactly when the elements form a cusp
basis for which the horoballs of any heights greater than one are an official horoball system. -/
theorem isCuspCoordinates_iff {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} :
    S.IsCuspCoordinates m l g a b ↔
      (∀ i p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift (a i) p) ∧
      (∀ i p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift (b i) p) ∧
      ∃ B : S.CuspBasis k, B.meridian = m ∧ B.longitude = l ∧
        ∀ (c : Fin k → ℝ) (hc : ∀ i, 1 < c i),
          B.IsHoroballSystem fun i => g i * dilationMatrix (c i) (one_pos.trans (hc i)) := by
  constructor
  · intro h
    obtain ⟨K, hK, hcov⟩ := h.exists_cover
    exact ⟨h.shift_meridian, h.shift_longitude, ⟨m, l, g, a, b, h.linearIndependent,
      h.shift_meridian, h.shift_longitude, h.eq_of_nonempty, h.exists_cover⟩, rfl, rfl,
      fun c hc => S.closed_cusps_mul_dilationMatrix h.linearIndependent h.shift_meridian
        h.shift_longitude h.eq_of_nonempty hK hcov c hc⟩
  · rintro ⟨hm, hl, B, rfl, rfl, hB⟩
    refine ⟨fun i => ?_, hm, hl, ?_, ?_⟩
    · obtain ⟨a', b', hli, hm', hl'⟩ := (hB (fun _ => 2) fun _ => one_lt_two).1 i
      have ha := eq_of_apply_smul_eq hm' (apply_mul_dilationMatrix_smul (hm i) 2 two_pos)
      have hb := eq_of_apply_smul_eq hl' (apply_mul_dilationMatrix_smul (hl i) 2 two_pos)
      have := linearIndependent_pair_div hli (a := 1 / 2) (by norm_num)
      rw [ha, hb] at this
      simpa using this
    · rintro i j γ hγ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, hpq⟩
      have h1 : 1 < min p.t q.t := lt_min hp hq
      refine (hB (fun _ => min p.t q.t) fun _ => h1).2.1 i j γ hγ
        ⟨g j • q, ⟨g i • p, ?_, hpq.symm⟩, ?_⟩
      all_goals rw [closedHoroball_mul_dilationMatrix]
      · exact ⟨p, min_le_left p.t q.t, rfl⟩
      · exact ⟨q, min_le_right p.t q.t, rfl⟩
    · obtain ⟨-, -, K, hK, hcov⟩ := hB (fun _ => 2) fun _ => one_lt_two
      refine ⟨K, hK, fun p => ?_⟩
      obtain ⟨γ, hγ, hp⟩ := hcov p
      refine ⟨γ, hγ, hp.imp_right fun h => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      rw [horoball_mul_dilationMatrix] at hi
      obtain ⟨q, hq, hqp⟩ := hi
      exact mem_iUnion.2 ⟨i, q, one_lt_two.trans (show 2 < q.t from hq), hqp⟩

/-- A translation in a coordinate of another height is a translation in the coordinate. -/
theorem apply_smul_of_apply_mul_dilationMatrix_smul {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SL(2, ℂ)} {w : ℂ} {c : ℝ} {hc : 0 < c}
    (h : ∀ p, γ ((g * dilationMatrix c hc) • p) =
      (g * dilationMatrix c hc) • UpperHalfSpace.shift (w / c) p) (p : UpperHalfSpace) :
    γ (g • p) = g • UpperHalfSpace.shift w p := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h1 := apply_mul_dilationMatrix_smul h c⁻¹ (inv_pos.2 hc) p
  simpa only [mul_assoc, dilationMatrix_mul, mul_inv_cancel₀ hc.ne', dilationMatrix_one, mul_one,
    Complex.ofReal_inv, div_inv_eq_mul, div_mul_cancel₀ _ hc'] using h1

/-- The same for horoballs of any heights `h i` in the coordinates `g i`: in these coordinates the
translations by `a i` and `b i` are generators of the cusps with precisely invariant open horoballs
of heights `h i` exactly when they are a cusp basis for which the closed horoballs of all greater
heights are an official horoball system. -/
theorem exists_isCuspCoordinates_iff {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {h : Fin k → ℝ}
    (hh : ∀ i, 0 < h i) :
    (∃ m l : Fin k → S.Γ, S.IsCuspCoordinates m l (fun i => g i * dilationMatrix (h i) (hh i))
        (fun i => a i / h i) fun i => b i / h i) ↔
      ∃ B : S.CuspBasis k,
        (∀ i p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift (a i) p) ∧
        (∀ i p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift (b i) p) ∧
        ∀ (c : Fin k → ℝ) (hc : ∀ i, h i < c i),
          B.IsHoroballSystem fun i => g i * dilationMatrix (c i) ((hh i).trans (hc i)) := by
  simp only [isCuspCoordinates_iff, mul_assoc, dilationMatrix_mul]
  constructor
  · rintro ⟨_, _, hm, hl, B, rfl, rfl, hB⟩
    refine ⟨B, fun i => apply_smul_of_apply_mul_dilationMatrix_smul (hm i),
      fun i => apply_smul_of_apply_mul_dilationMatrix_smul (hl i), fun c hc => ?_⟩
    have := hB (fun i => c i / h i) fun i => (one_lt_div (hh i)).2 (hc i)
    simpa only [mul_div_cancel₀ _ (hh _).ne'] using this
  · rintro ⟨B, hm, hl, hB⟩
    refine ⟨_, _, fun i => apply_mul_dilationMatrix_smul (hm i) _ _,
      fun i => apply_mul_dilationMatrix_smul (hl i) _ _, B, rfl, rfl, fun c hc => ?_⟩
    exact hB (fun i => h i * c i) fun i => lt_mul_of_one_lt_right (hh i) (hc i)

/-- The points of bounded horizontal coordinate and of heights between `1 / 2` and `T`. -/
private def box (R T : ℝ) : Set UpperHalfSpace :=
  {p | ‖p.z‖ ≤ R ∧ p.t ∈ Icc (1 / 2 : ℝ) T}

private theorem isCompact_box (R T : ℝ) : IsCompact (box R T) :=
  isCompact_setOf_norm_z_le_and_t_mem_Icc R one_half_pos T

/-- The horoballs of an official system can be enlarged a little: an element of the group that
moves a point of height greater than some `c < 1` of one cusp to such a point of another fixes the
cusp. -/
theorem exists_lt_one {B : S.CuspBasis k} {g : Fin k → SL(2, ℂ)} (h : B.IsHoroballSystem g) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ i j, ∀ γ ∈ S.Γ, ∀ p q : UpperHalfSpace, c < p.t → c < q.t →
      γ (g i • p) = g j • q → i = j ∧ γ ∈ Subgroup.closure
        {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
          (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
  obtain ⟨hab, hsep, -⟩ := h
  choose a b hli hm hl using hab
  set G : Fin k → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) := fun i => Subgroup.closure
    {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} with hG
  have hGle : ∀ i, G i ≤ S.Γ := fun i => (Subgroup.closure_le _).2 (by
    rintro _ (rfl | rfl)
    exacts [(B.meridian i).2, (B.longitude i).2])
  obtain ⟨R, hR⟩ := (finite_range fun i => ‖a i‖ + ‖b i‖).bddAbove
  -- the group of a cusp moves every point over a bounded part of the plane
  have hmove : ∀ i (p : UpperHalfSpace), ∃ δ ∈ G i, ∃ p' : UpperHalfSpace,
      δ (g i • p) = g i • p' ∧ ‖p'.z‖ ≤ R ∧ p'.t = p.t := fun i p => by
    obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (hli i) p.z
    refine ⟨_, (mem_closure_pair_iff_exists_zpow_mul_zpow (hm i) (hl i)).2 ⟨-x, -y, rfl⟩, _,
      zpow_mul_zpow_apply_smul (hm i) (hl i) _ _ p, ?_, rfl⟩
    refine le_trans (le_of_eq ?_) (hxy.trans (hR ⟨i, rfl⟩))
    show ‖p.z + _‖ = _
    congr 1
    push_cast
    ring
  -- a point that an element moves below height one has bounded height
  have hK₁ : IsCompact (⋃ i, moebius (g i) '' box R 1) :=
    isCompact_iUnion fun i => (isCompact_box R 1).image (moebius (g i)).continuous
  choose T hT1 hT using fun i =>
    S.exists_forall_lt_t_apply_notMem (by simpa using (hli i).ne_zero 0) (hm i) hK₁
  obtain ⟨T', hT'⟩ := (finite_range T).bddAbove
  have hbound : ∀ i j, ∀ γ ∈ S.Γ, ∀ p q : UpperHalfSpace, γ (g i • p) = g j • q → ‖q.z‖ ≤ R →
      1 / 2 ≤ q.t → q.t ≤ 1 → p.t ≤ T' := fun i j γ hγ p q he hq h1 h2 => by
    by_contra hlt
    exact hT i p ((hT' ⟨i, rfl⟩).trans_lt (not_le.1 hlt)) γ hγ
      (mem_iUnion.2 ⟨j, q, ⟨hq, h1, h2⟩, he.symm⟩)
  -- only finitely many elements matter
  have hK : IsCompact (⋃ i, moebius (g i) '' box R T') :=
    isCompact_iUnion fun i => (isCompact_box R T').image (moebius (g i)).continuous
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (UpperHalfSpace.mk 0 1 one_pos)
  have hF := S.properlyDiscontinuous (UpperHalfSpace.mk 0 1 one_pos) r
  have key : ∀ᶠ c in 𝓝[<] (1 : ℝ), ∀ γ ∈ {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ S.Γ ∧
      (γ '' Metric.closedBall (UpperHalfSpace.mk 0 1 one_pos) r ∩
        Metric.closedBall (UpperHalfSpace.mk 0 1 one_pos) r).Nonempty}, ∀ i j,
      ∀ p ∈ box R T', ∀ q : UpperHalfSpace, c < p.t → c < q.t → γ (g i • p) = g j • q →
        i = j ∧ γ ∈ G i := by
    refine (Filter.eventually_all_finite hF).2 fun γ hγ => Filter.eventually_all.2 fun i =>
      Filter.eventually_all.2 fun j => ?_
    by_cases hgood : i = j ∧ γ ∈ G i
    · exact Filter.Eventually.of_forall fun c p _ q _ _ _ => hgood
    set f : UpperHalfSpace → ℝ := fun p => min p.t ((g j)⁻¹ • γ (g i • p)).t with hf
    have ht : Continuous UpperHalfSpace.t := continuous_snd.comp UpperHalfSpace.continuous_coords
    have hfc : Continuous f := ht.min (ht.comp
      ((continuous_const_smul _).comp (γ.continuous.comp (continuous_const_smul _))))
    have hlt : ∀ p, f p < 1 := fun p => by
      by_contra hle
      obtain ⟨h1, h2⟩ := le_min_iff.1 (not_lt.1 hle)
      exact hgood (hsep i j γ hγ.1 ⟨_, ⟨_, ⟨p, h1, rfl⟩, rfl⟩, _, h2, smul_inv_smul _ _⟩)
    rcases (box R T').eq_empty_or_nonempty with he | hne
    · exact Filter.Eventually.of_forall fun c p hp => by simp [he] at hp
    obtain ⟨p₀, -, hp₀⟩ := (isCompact_box R T').exists_isMaxOn hne hfc.continuousOn
    filter_upwards [Ioo_mem_nhdsLT (hlt p₀)] with c hc p hp q h1 h2 he
    have h3 : f p = min p.t q.t := by
      simp only [hf, he, inv_smul_smul]
    exact absurd (hc.1.trans ((lt_min h1 h2).trans_eq h3.symm)) (not_lt.2 (hp₀ hp))
  obtain ⟨c, ⟨hc, hc1⟩, hc2⟩ := ((key.and self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))).exists
  refine ⟨c, one_half_pos.trans hc2, hc1, fun i j γ hγ p q hp hq he => ?_⟩
  by_cases h1 : 1 ≤ p.t ∧ 1 ≤ q.t
  · exact hsep i j γ hγ ⟨_, ⟨_, ⟨p, h1.1, rfl⟩, rfl⟩, q, h1.2, he.symm⟩
  obtain ⟨δ, hδ, p', hp', hpR, hpt⟩ := hmove i p
  obtain ⟨ε, hε, q', hq', hqR, hqt⟩ := hmove j q
  have he' : (ε * γ * δ⁻¹) (g i • p') = g j • q' := by
    rw [← hp', ← hq', ← he]
    show ε (γ (δ⁻¹ (δ (g i • p)))) = _
    rw [← IsometryEquiv.mul_apply δ⁻¹, inv_mul_cancel]
    rfl
  have he'' : (ε * γ * δ⁻¹)⁻¹ (g j • q') = g i • p' := by
    rw [← he', ← IsometryEquiv.mul_apply, inv_mul_cancel]
    rfl
  have hmem : ε * γ * δ⁻¹ ∈ S.Γ := S.Γ.mul_mem (S.Γ.mul_mem (hGle j hε) hγ)
    (S.Γ.inv_mem (hGle i hδ))
  rw [← hpt] at hp h1
  rw [← hqt] at hq h1
  have hbox : p' ∈ box R T' ∧ q' ∈ box R T' := by
    have hT1' : ∀ i, (1 : ℝ) ≤ T' := fun i => (hT1 i).trans (hT' ⟨i, rfl⟩)
    rcases not_and_or.1 h1 with h | h
    · have hp1 : p'.t ≤ 1 := (not_le.1 h).le
      exact ⟨⟨hpR, (hc2.trans hp).le, hp1.trans (hT1' i)⟩, hqR, (hc2.trans hq).le,
        hbound j i _ (S.Γ.inv_mem hmem) q' p' he'' hpR (hc2.trans hp).le hp1⟩
    · have hq1 : q'.t ≤ 1 := (not_le.1 h).le
      exact ⟨⟨hpR, (hc2.trans hp).le, hbound i j _ hmem p' q' he' hqR (hc2.trans hq).le hq1⟩,
        hqR, (hc2.trans hq).le, hq1.trans (hT1' i)⟩
  obtain ⟨hij, hmem'⟩ := hc _ ⟨hmem, g j • q', ⟨g i • p', hr (mem_iUnion.2 ⟨i, p', hbox.1, rfl⟩),
    he'⟩, hr (mem_iUnion.2 ⟨j, q', hbox.2, rfl⟩)⟩ i j p' hbox.1 q' hp hq he'
  subst hij
  refine ⟨rfl, ?_⟩
  have := (G i).mul_mem ((G i).mul_mem ((G i).inv_mem hε) hmem') hδ
  simpa [mul_assoc] using this

/-- **Official horoball systems are the coordinates of the proofs with a margin.** For a cusp basis
`B` the closed horoballs with coordinates `g i` are an official horoball system exactly when, for
some `c < 1`, the larger horoballs of height `c` in these coordinates are coordinates of the cusps
in the sense of the proofs. -/
theorem isHoroballSystem_iff {B : S.CuspBasis k} {g : Fin k → SL(2, ℂ)} :
    B.IsHoroballSystem g ↔ ∃ (c : ℝ) (hc : 0 < c), c < 1 ∧ ∃ a b : Fin k → ℂ,
      S.IsCuspCoordinates B.meridian B.longitude (fun i => g i * dilationMatrix c hc) a b := by
  constructor
  · intro h
    obtain ⟨c, hc, hc1, hsep⟩ := exists_lt_one h
    obtain ⟨hab, -, K, hK, hcov⟩ := h
    choose a b hli hm hl using hab
    refine ⟨c, hc, hc1, fun i => a i / c, fun i => b i / c,
      fun i => linearIndependent_pair_div (hli i) hc.ne',
      fun i => apply_mul_dilationMatrix_smul (hm i) c hc,
      fun i => apply_mul_dilationMatrix_smul (hl i) c hc, fun i j γ hγ hne => ?_, K, hK,
      fun p => ?_⟩
    · simp only [horoball_mul_dilationMatrix] at hne
      obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, he⟩ := hne
      exact hsep i j γ hγ p q hp hq he.symm
    · obtain ⟨γ, hγ, hp⟩ := hcov p
      refine ⟨γ, hγ, hp.imp_right fun h => ?_⟩
      obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [horoball_mul_dilationMatrix]
      exact ⟨q, hc1.trans hq, he⟩
  · rintro ⟨c, hc, hc1, a, b, h⟩
    obtain ⟨-, -, B', hm, hl, hB'⟩ := isCuspCoordinates_iff.1 h
    have h1 := hB' (fun _ => c⁻¹) fun _ => (one_lt_inv₀ hc).2 hc1
    simp only [mul_assoc, dilationMatrix_mul, mul_inv_cancel₀ hc.ne', dilationMatrix_one,
      mul_one] at h1
    obtain rfl : B' = B := by
      cases B; cases B'; congr
    exact h1

/-! ### The number of cusps -/

/-- A translation in the coordinate of a horoball keeps the horoball. -/
theorem image_horoball_subset {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : SL(2, ℂ)} {w : ℂ}
    (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) : γ '' horoball g ⊆ horoball g := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact ⟨UpperHalfSpace.shift w p, hp, (h p).symm⟩

/-- **There are only finitely many cusps**: horoballs that a group of isometries moves onto each
other only by keeping each of them, and whose translates cover everything but the translates of a
compact set, are finite in number. -/
theorem finite_of_horoballs {ι : Type*} {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {g : ι → SL(2, ℂ)}
    (hsep : ∀ i j, ∀ γ ∈ Γ, (γ '' horoball (g i) ∩ horoball (g j)).Nonempty →
      i = j ∧ γ '' horoball (g i) ⊆ horoball (g i))
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ Γ, γ p ∈ K ∪ ⋃ i, horoball (g i)) : Finite ι := by
  have hopen : IsOpen {p : UpperHalfSpace | 1 < p.t} :=
    isOpen_lt continuous_const (continuous_snd.comp UpperHalfSpace.continuous_coords)
  set o : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos with ho
  set q : UpperHalfSpace := UpperHalfSpace.mk 0 2 two_pos with hq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen q (one_lt_two : (1 : ℝ) < 2)
  -- the highest point of the boundary of each horoball is moved into the compact set
  have hmove : ∀ i, ∃ γ ∈ Γ, γ (moebius (g i) o) ∈ K := fun i => by
    obtain ⟨γ, hγ, h | h⟩ := hcov (moebius (g i) o)
    · exact ⟨γ, hγ, h⟩
    exfalso
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    have hcl : moebius (g i) o ∈ closure (horoball (g i)) :=
      (closure_image_smul_setOf_one_lt_t (g i)).symm ▸ ⟨o, le_refl (1 : ℝ), rfl⟩
    obtain ⟨x, hxj, hxi⟩ :=
      mem_closure_iff.1 hcl _ ((isOpen_horoball (g j)).preimage γ.continuous) hj
    obtain ⟨rfl, -⟩ := hsep i j γ hγ ⟨_, ⟨x, hxi, rfl⟩, hxj⟩
    obtain ⟨-, hsub⟩ := hsep i i γ⁻¹ (Γ.inv_mem hγ) ⟨x, ⟨γ x, hxj, γ.inv_apply_self x⟩, hxi⟩
    obtain ⟨y, hy, hyo⟩ := hsub ⟨_, hj, γ.inv_apply_self _⟩
    obtain rfl : y = o := (moebius (g i)).injective hyo
    exact lt_irrefl (1 : ℝ) hy
  choose γ hγ hγK using hmove
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall o
  have hmem : ∀ i, γ i (moebius (g i) q) ∈ Metric.closedBall o (R + dist q o) := fun i => by
    refine (dist_triangle _ (γ i (moebius (g i) o)) _).trans ?_
    rw [(γ i).dist_eq, (moebius (g i)).dist_eq, add_comm]
    exact add_le_add_left (hR (hγK i)) _
  obtain ⟨T, -, hT, hcover⟩ :=
    (isCompact_closedBall o (R + dist q o)).finite_cover_balls (half_pos hr)
  choose f hfT hf using fun i => mem_iUnion₂.1 (hcover (hmem i))
  have : Finite T := hT
  refine Finite.of_injective (fun i => (⟨f i, hfT i⟩ : T)) fun i j hij => ?_
  have hij' : f i = f j := congrArg Subtype.val hij
  have hd : dist (γ i (moebius (g i) q)) (γ j (moebius (g j) q)) < r := by
    have h1 := hf i
    have h2 := hf j
    rw [← hij'] at h2
    calc _ ≤ _ := dist_triangle_right _ _ (f i)
      _ < r / 2 + r / 2 := add_lt_add h1 h2
      _ = r := add_halves r
  have hx : ∀ i (x : UpperHalfSpace), dist x (γ i (moebius (g i) q)) < r →
      (γ i)⁻¹ x ∈ horoball (g i) := fun i x hx => by
    refine ⟨(moebius (g i))⁻¹ ((γ i)⁻¹ x), hball ?_, (moebius (g i)).apply_inv_self _⟩
    rw [Metric.mem_ball, ← (moebius (g i)).dist_eq, (moebius (g i)).apply_inv_self,
      ← (γ i).dist_eq, (γ i).apply_inv_self]
    exact hx
  refine (hsep i j ((γ j)⁻¹ * γ i) (Γ.mul_mem (Γ.inv_mem (hγ j)) (hγ i))
    ⟨(γ j)⁻¹ (γ i (moebius (g i) q)), ⟨_, ?_, rfl⟩, hx j _ hd⟩).1
  exact ⟨q, (one_lt_two : (1 : ℝ) < 2), rfl⟩

end Published2.Links.HoroballSystem

end
