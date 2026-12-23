/-
Motions of the domain of maps near buildings in which a disc hangs at one that hangs itself.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.JoinedBranch
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NestedPieces

/-!
# Motions near branches

A small motion near a branch is a small motion of each of its discs, at the place and the scale of
this disc.  The punctures keep their order, in which those of the first disc come before those of
the middle one, and these before the others.

## Main definitions

* `KnotContact.Gluing.branchMark`: the places of the punctures of a map near a branch.
* `KnotContact.Gluing.branchParameters`: the parameters of a motion, from those of the discs.
* `KnotContact.Gluing.IsBranchMotion`: motions near a branch, as motions of its discs.

## Main results

* `KnotContact.Gluing.branchMark_lt`, `KnotContact.Gluing.Motion.IsMotion.strictMono_re`: the order
  of the punctures, before and after a motion.
* `KnotContact.Gluing.isBranchMotion`: small motions near a branch.
-/

open Set

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target)

/-- Small motions preserve the order of the real line. -/
theorem Motion.IsMotion.strictMono_re {U : Type*} {m : Motion U} {X : Finset ℝ} {q : U → ℝ}
    (h : m.IsMotion X) (hq : m.IsSmall q) : StrictMono fun s : ℝ => (m.map q s).re := by
  have hr (s : ℝ) : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
  have h1 : Continuous fun s : ℝ => (m.map q s).re := Complex.continuous_re.comp
    ((h.contDiffOn q hq).continuousOn.comp_continuous Complex.continuous_ofReal hr)
  obtain h2 | h2 := h1.strictMono_of_inj fun s t hst => Complex.ofReal_injective
    ((h.bijOn q hq).injOn (hr s) (hr t) (Complex.ext hst (by
      rw [h.im_eq_zero q hq, h.im_eq_zero q hq])))
  · exact h2
  obtain ⟨R, hR⟩ := h.affine_top
  obtain ⟨c, hc, h3⟩ := hR q hq
  have h4 (s : ℝ) (hs : |R| ≤ s) : (m.map q s).re = c * s := by
    rw [h3 s (hr s) ((le_abs_self R).trans (hs.trans ((le_abs_self s).trans
      (by rw [Complex.norm_real, Real.norm_eq_abs])))), ← Complex.ofReal_mul, Complex.ofReal_re]
  have h5 := h2 (lt_add_one |R|)
  simp only at h5
  rw [h4 _ le_rfl, h4 _ (by linarith)] at h5
  nlinarith

variable {ι : Type*} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ}

/-- The parameters of motions near a branch. -/
abbrev BranchParameter (k₀ k₁ : ℕ) (k' : ι → ℕ) : Type _ :=
  (Fin k₀ × Fin 2 ⊕ Unit) ⊕ Σ _ : Unit, MiddleParameter k₁ k'

/-- The parameters of a motion near a branch, from those of the motions of its discs. -/
def branchParameters (δ l : ℝ) (lam : ι → ℝ) (θ₀ : Fin k₀ × Fin 2 ⊕ Unit → ℝ)
    (θ₁ : Fin k₁ × Fin 2 → ℝ) (θ' : ∀ i, Fin (k' i) × Fin 2 → ℝ) : BranchParameter k₀ k₁ k' → ℝ :=
  Sum.elim θ₀ fun x => (l ^ δ)⁻¹ * Sum.elim θ₁ (fun y => (lam y.1 ^ δ)⁻¹ * θ' y.1 y.2) x.2

/-- The motion `φ` near a branch is that of its discs, with the parameters `θ₀`, `θ₁` and `θ' i`.
The coordinate of the middle disc is then `(z - x) / t`, and that of the disc `E i` is
`(z - x' i) / t' i`. -/
structure IsBranchMotion (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (p₀ : Fin k₀) (p : ι → Fin k₁) (r C l : ℝ) (lam : ι → ℝ)
    (φ : ℂ → ℂ) (θ₀ : Fin k₀ × Fin 2 ⊕ Unit → ℝ) (θ₁ : Fin k₁ × Fin 2 → ℝ)
    (θ' : ∀ i, Fin (k' i) × Fin 2 → ℝ) (x t : ℝ) (x' t' : ι → ℝ) : Prop where
  map_first : ∀ z : ℂ, 2 * C * l ≤ ‖z - D₀.point p₀‖ → φ z = D₀.closedPiece.motion.map θ₀ z
  map_middle : ∀ z ∈ upperHalf, l * ‖z‖ ≤ r → (∀ i, C * lam i ≤ ‖z - D₁.point (p i)‖) →
    φ (D₀.point p₀ + l * z) = x + t * D₁.openPiece.motion.map θ₁ z
  map_last : ∀ i, ∀ z ∈ upperHalf, lam i * ‖z‖ ≤ r → l * ‖(D₁.point (p i) + lam i * z : ℂ)‖ ≤ r →
    φ (D₀.point p₀ + l * (D₁.point (p i) + lam i * z)) =
      x' i + t' i * (E i).openPiece.motion.map (θ' i) z

/-- The places of the punctures of a map near a branch. -/
def branchMark (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁) (E : ∀ i, MarkedDisc (k' i) (n' i))
    (p₀ : Fin k₀) (p : ι → Fin k₁) (l : ℝ) (lam : ι → ℝ) : BranchIndex p₀ p k' → ℝ :=
  Sum.elim (fun j => D₀.point j) (Sum.elim (fun j => D₀.point p₀ + l * D₁.point j)
    fun x => D₀.point p₀ + l * (D₁.point (p x.1) + lam x.1 * (E x.1).point x.2))

section Parameters

variable {δ l : ℝ} {lam : ι → ℝ} {θ₀ : Fin k₀ × Fin 2 ⊕ Unit → ℝ} {θ₁ : Fin k₁ × Fin 2 → ℝ}
  {θ' : ∀ i, Fin (k' i) × Fin 2 → ℝ}

theorem exists_eq_branchParameters (hl : 0 < l) (hlam : ∀ i, 0 < lam i)
    (q : BranchParameter k₀ k₁ k' → ℝ) : ∃ θ₀ θ₁ θ', q = branchParameters δ l lam θ₀ θ₁ θ' := by
  refine ⟨fun j => q (.inl j), fun j => l ^ δ * q (.inr ⟨(), .inl j⟩),
    fun i j => lam i ^ δ * (l ^ δ * q (.inr ⟨(), .inr ⟨i, j⟩⟩)), funext ?_⟩
  rintro (j | ⟨⟨⟩, j | ⟨i, j⟩⟩)
  · rfl
  · exact (inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hl δ).ne' _).symm
  · simp only [branchParameters, Sum.elim_inr]
    rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (hlam i) δ).ne',
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hl δ).ne']

theorem rpow_mul_branchParameters (hl : 0 < l) :
    (fun j => l ^ δ * branchParameters δ l lam θ₀ θ₁ θ' (.inr ⟨(), j⟩)) =
      Sum.elim θ₁ fun y => (lam y.1 ^ δ)⁻¹ * θ' y.1 y.2 :=
  funext fun _ => mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hl δ).ne' _

theorem rpow_mul_middleParameters (hlam : ∀ i, 0 < lam i) (i : ι) :
    (fun j => lam i ^ δ * (Sum.elim θ₁ fun y : Σ i, Fin (k' i) × Fin 2 =>
      (lam y.1 ^ δ)⁻¹ * θ' y.1 y.2) (.inr ⟨i, j⟩)) = θ' i :=
  funext fun _ => mul_inv_cancel_left₀ (Real.rpow_pos_of_pos (hlam i) δ).ne' _

end Parameters

variable {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)}
  {p₀ : Fin k₀} {p : ι → Fin k₁} {r C l δ ε : ℝ} {lam : ι → ℝ} {T : Target} {v u : ℂ → Phase}
  (h₀ : IsNest D₀.closedPiece (fun _ : Unit => D₁.openPiece) (fun _ => D₀.point p₀) r C)
  (h₁ : IsNest D₁.openPiece (fun i => (E i).openPiece) (fun i => D₁.point (p i)) r C) (hr : 0 < r)
  (hl : 0 < l ∧ 2 * (2 * C * l) ≤ r) (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1 ∧ 2 * (C * lam i) ≤ r)

include h₀ h₁ hr hl hlam

/-- The punctures of a map near a branch are ordered by their discs and by their places there. -/
theorem branchMark_lt (hp : Function.Injective p) (hlast : (∀ j, j ≤ p₀) ∧ ∀ i j, j ≤ p i)
    (hmono : StrictMono D₀.point ∧ StrictMono D₁.point ∧ ∀ i, StrictMono (E i).point)
    {x y : BranchIndex p₀ p k'} (h : branchLevel p₀ p k' x < branchLevel p₀ p k' y ∨
      branchLevel p₀ p k' x = branchLevel p₀ p k' y ∧
        branchPoint D₀ D₁ E p₀ p x < branchPoint D₀ D₁ E p₀ p y) :
    branchMark D₀ D₁ E p₀ p l lam x < branchMark D₀ D₁ E p₀ p l lam y := by
  have habs {k n : ℕ} {D : MarkedDisc k n} {C : ℝ} (h : ∀ a ∈ D.marks, ‖a‖ ≤ C) (j : Fin k) :
      |D.point j| ≤ C := by
    simpa using h _ (MarkedDisc.point_mem_marks j)
  have hgap {k n : ℕ} {D : MarkedDisc k n} {j₀ : Fin k} (hD : StrictMono D.point)
      (hj₀ : ∀ j, j ≤ j₀) (h : ∀ a ∈ D.marks, a ≠ D.point j₀ → 3 * r ≤ ‖a - D.point j₀‖)
      {j : Fin k} (hj : j ≠ j₀) : D.point j + 3 * r ≤ D.point j₀ := by
    have h1 := hD (lt_of_le_of_ne (hj₀ j) hj)
    have h2 := h _ (MarkedDisc.point_mem_marks j) fun h2 => h1.ne (Complex.ofReal_injective h2)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_pos (sub_pos.2 h1)] at h2
    linarith
  have hC₁ := habs (h₀.norm_le_marks ())
  have hC' i := habs (h₁.norm_le_marks i)
  have hfar (j : {j // j ≠ p₀}) {t : ℝ} (ht : |t| ≤ 2 * C) :
      D₀.point j < D₀.point p₀ + l * t := by
    have h1 := hgap hmono.1 hlast.1 (h₀.apart ()) j.2
    nlinarith [neg_abs_le t, hl.1, hl.2]
  have hlam' i (m : Fin (k' i)) :
      |lam i * (E i).point m| ≤ r / 2 ∧ |lam i * (E i).point m| ≤ C := by
    rw [abs_mul, abs_of_pos (hlam i).1]
    have h1 := hC' i m
    constructor <;> nlinarith [hlam i, abs_nonneg ((E i).point m)]
  have hsum i (m : Fin (k' i)) : |D₁.point (p i) + lam i * (E i).point m| ≤ 2 * C :=
    (abs_add_le _ _).trans (by linarith [hC₁ (p i), (hlam' i m).2])
  obtain j | j | ⟨i, m⟩ := x <;> obtain j' | j' | ⟨i', m'⟩ := y <;>
    simp [branchLevel, branchPoint] at h
  · exact h
  · exact hfar j ((hC₁ j').trans (by linarith [abs_nonneg (D₁.point j'), hC₁ j']))
  · exact hfar j (hsum i' m')
  · exact add_lt_add_right (mul_lt_mul_of_pos_left h hl.1) _
  · refine add_lt_add_right (mul_lt_mul_of_pos_left ?_ hl.1) _
    have h1 := hgap hmono.2.1 (hlast.2 i') (h₁.apart i') fun h => j.2 ⟨i', h.symm⟩
    linarith [neg_abs_le (lam i' * (E i').point m'), (hlam' i' m').1]
  · obtain rfl : i = i' := hp (le_antisymm (hlast.2 i' _) (hlast.2 i _))
    exact add_lt_add_right (mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left h
      (hlam i).1) _) hl.1) _

variable [Fintype ι] [DecidableEq ι] {θ₀ : Fin k₀ × Fin 2 ⊕ Unit → ℝ} {θ₁ : Fin k₁ × Fin 2 → ℝ}
  {θ' : ∀ i, Fin (k' i) × Fin 2 → ℝ}

omit [DecidableEq ι] h₀ h₁ hr in
/-- A motion near a branch is as small as those of its discs. -/
theorem norm_part_branchPiece_le (z : ℂ) :
    ‖(branchPiece D₀ D₁ E p₀ p δ l lam T v u).motion.part z (branchParameters δ l lam θ₀ θ₁ θ')‖ ≤
      ‖D₀.closedPiece.motion.part z θ₀‖ +
        (‖D₁.openPiece.motion.part ((z - D₀.point p₀) / l) θ₁‖ + ∑ i, ‖(E i).openPiece.motion.part
          (((z - D₀.point p₀) / l - D₁.point (p i)) / lam i) (θ' i)‖) := by
  have h1 := Motion.glue_part_apply (m := D₀.closedPiece.motion)
    (m' := fun _ : Unit => (middlePiece D₁ E p δ lam T v).motion) (x := fun _ => D₀.point p₀)
    (r := fun _ => l) (s := fun _ => l ^ δ) z (branchParameters δ l lam θ₀ θ₁ θ')
  have h2 := Motion.glue_part_apply (m := D₁.openPiece.motion)
    (m' := fun i => (E i).openPiece.motion) (x := fun i => D₁.point (p i))
    (r := lam) (s := fun i => lam i ^ δ) ((z - D₀.point p₀) / l)
    (Sum.elim θ₁ fun y => (lam y.1 ^ δ)⁻¹ * θ' y.1 y.2)
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
    rpow_mul_branchParameters hl.1] at h1
  simp only [rpow_mul_middleParameters fun i => (hlam i).1] at h2
  refine (congrArg norm h1).trans_le ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
  exact (congrArg norm h2).trans_le ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))

omit [DecidableEq ι] in
/-- The motions of the discs are small if the whole motion is. -/
theorem norm_part_le_of_branchPiece (hε : 0 ≤ ε)
    (hq : ∀ z, ‖(branchPiece D₀ D₁ E p₀ p δ l lam T v u).motion.part z
      (branchParameters δ l lam θ₀ θ₁ θ')‖ ≤ ε) :
    (∀ z, ‖D₀.closedPiece.motion.part z θ₀‖ ≤ ε) ∧ (∀ z, ‖D₁.openPiece.motion.part z θ₁‖ ≤ ε) ∧
      ∀ i z, ‖(E i).openPiece.motion.part z (θ' i)‖ ≤ ε := by
  obtain ⟨h2, h3⟩ := (h₀.glue h₁ (δ := δ) (T := T) (v := v) hr hlam).norm_part_le hr (fun _ => hl)
    hε hq
  have h4 := h3 ()
  simp only [rpow_mul_branchParameters hl.1] at h4
  obtain ⟨h6, h7⟩ := h₁.norm_part_le hr (fun i => ⟨(hlam i).1, (hlam i).2.2⟩) hε h4
  simp only [rpow_mul_middleParameters fun i => (hlam i).1] at h7
  exact ⟨h2, h6, h7⟩

omit [DecidableEq ι] in
/-- So are the parameters of these motions. -/
theorem norm_le_of_branchPiece (hD₀ : D₀.IsSpread) (hD₁ : D₁.IsSpread) (hE : ∀ i, (E i).IsSpread)
    (hε : 0 ≤ ε) (hq : ∀ z, ‖(branchPiece D₀ D₁ E p₀ p δ l lam T v u).motion.part z
      (branchParameters δ l lam θ₀ θ₁ θ')‖ ≤ ε) : ‖θ₀‖ ≤ ε ∧ ‖θ₁‖ ≤ ε ∧ ∀ i, ‖θ' i‖ ≤ ε := by
  obtain ⟨h2, h6, h7⟩ := norm_part_le_of_branchPiece h₀ h₁ hr hl hlam hε hq
  exact ⟨norm_le_of_discMotion hD₀.radius_pos hD₀.apart (inv_pos.2 hD₀.radius_pos) hD₀.abs_lt hε h2,
    norm_le_of_endMotion hD₁.radius_pos hD₁.apart hε h6,
    fun i => norm_le_of_endMotion (hE i).radius_pos (hE i).apart hε (h7 i)⟩

/-- **Motions near a branch.**  Small ones are motions of its discs, at their places and scales. -/
theorem isBranchMotion (hD₀ : D₀.IsSpread) (hD₁ : D₁.IsSpread) (hE : ∀ i, (E i).IsSpread)
    (hr₀ : r ≤ D₀.radius) (hr₁ : r ≤ D₁.radius) {x t : ℝ} {x' t' : ι → ℝ}
    (hx : x = D₀.point p₀ + D₀.radius * θ₀ (.inl (p₀, 0))) (ht : t = (1 + θ₀ (.inl (p₀, 1))) * l)
    (hx' : ∀ i, x' i = x + t * (D₁.point (p i) + D₁.radius * θ₁ (p i, 0)))
    (ht' : ∀ i, t' i = t * ((1 + θ₁ (p i, 1)) * lam i))
    (hq : ∀ z, ‖(branchPiece D₀ D₁ E p₀ p δ l lam T v u).motion.part z
      (branchParameters δ l lam θ₀ θ₁ θ')‖ ≤ 1 / 4) :
    IsBranchMotion D₀ D₁ E p₀ p r C l lam ((branchPiece D₀ D₁ E p₀ p δ l lam T v u).motion.map
      (branchParameters δ l lam θ₀ θ₁ θ')) θ₀ θ₁ θ' x t x' t' := by
  have hlam' i := And.intro (hlam i).1 (hlam i).2.2
  have hmid := h₀.glue h₁ (δ := δ) (T := T) (v := v) hr hlam
  obtain ⟨-, h3⟩ := hmid.norm_part_le hr (fun _ => hl) (by norm_num) hq
  have h3' := h3 ()
  simp only [rpow_mul_branchParameters hl.1] at h3'
  obtain ⟨-, h4⟩ := h₁.norm_part_le hr hlam' (by norm_num) h3'
  -- the middle disc with the others in it
  have h5 : ∀ z ∈ upperHalf, l * ‖z‖ ≤ r → (branchPiece D₀ D₁ E p₀ p δ l lam T v u).motion.map
      (branchParameters δ l lam θ₀ θ₁ θ') (D₀.point p₀ + l * z) = x + t *
        (middlePiece D₁ E p δ lam T v).motion.map
          (Sum.elim θ₁ fun y => (lam y.1 ^ δ)⁻¹ * θ' y.1 y.2) z := by
    intro z hz hz'
    have hpun {k n : ℕ} {D : MarkedDisc k n} (hD : D.IsSpread) :
        D.openPiece.motion.IsMotion D.openPiece.punctures := by
      convert hD.isMotion_openPiece
      ext a
      rw [Piece.mem_punctures]
      exact MarkedDisc.ofReal_mem_marks.trans (by simp)
    have h5 := hmid.mul_norm_map_le (i := ()) (lam := fun _ => l) hl
      (h₁.isMotion_glue (δ := δ) (T := T) (u := v) hr (hpun hD₁) (fun i => hpun (hE i)) hlam') h3'
        hz hz'
    refine (hmid.map_glue_of_mul_le hr (fun _ => hl) h3 (i := ()) hz').trans ?_
    rw [rpow_mul_branchParameters hl.1]
    refine (MarkedDisc.closedPiece_map_eq (j := p₀) hD₀ _ ?_).trans ?_
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hl.1.le]
      exact h5.trans hr₀
    · rw [add_sub_cancel_left, hx, ht]
      push_cast
      rw [mul_assoc]
      rfl
  refine ⟨fun z hz => hmid.map_glue_of_le (fun _ => hl.1) h3 fun _ => hz, fun z hz hz' hzi => ?_,
    fun i z hz hz' hzi => ?_⟩
  · rw [h5 z hz hz']
    exact congrArg _ (congrArg _ (h₁.map_glue_of_le (fun i => (hlam i).1) h4 hzi))
  · rw [h5 _ (by simpa [upperHalf] using mul_nonneg (hlam i).1.le hz) hzi]
    have h6 := (h₁.map_glue_of_mul_le (δ := δ) (T := T) (u := v) hr hlam' h4 hz').trans
      ((MarkedDisc.openPiece_map_eq (j := p i) hD₁ _ ?_).trans rfl)
    · refine (congrArg (fun w : ℂ => x + t * w) h6).trans ?_
      rw [add_sub_cancel_left, hx', ht', rpow_mul_middleParameters fun i => (hlam i).1]
      push_cast
      simp only [Sum.elim_inl]
      ring
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (hlam i).1.le]
      exact (h₁.mul_norm_map_le (hlam' i) (hE i).isMotion_openPiece (h4 i) hz hz').trans hr₁

end KnotContact.Gluing
