/-
Foams with a single node.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Curves
import Canon.Lemmas.FoamCategories.SpaceFoam.Isotopic

/-!
# Foams with a single node

Every node is read from a foam.

## Main results

* `FoamCat.SpaceFoam.areIsotopic_node`: a node is read from a foam that does not move.
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {N : ℕ} {O : Finset ℕ}

theorem contDiff_re : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff

theorem contDiff_im : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff

theorem dx_eq_of_hasDerivAt {f : ℂ → ℝ} {z : ℂ} {c : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : HasDerivAt (fun x => f ⟨x, z.im⟩) c z.re) : dx f z = c :=
  (hasDerivAt_dx (hf.differentiable (by simp) z)).unique h

theorem dt_eq_of_hasDerivAt {f : ℂ → ℝ} {z : ℂ} {c : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : HasDerivAt (fun t => f ⟨z.re, t⟩) c z.im) : dt f z = c :=
  (hasDerivAt_dt (hf.differentiable (by simp) z)).unique h

/-- A slice given by its vertices. -/
theorem isSlice_of_forall {F : SpaceFoam Empty} {t : ℝ} {I : Set ℝ} {w : List ℕ} (xs : List ℝ)
    (hl : xs.length = w.length) (hx : xs.Pairwise (· < ·))
    (h : ∀ x ∈ I, ∀ k, F.gap k ⟨x, t⟩ = 0 ↔ (x, k) ∈ xs.zip w) (hI : ∀ x ∈ xs, x ∈ I)
    (hd : ∀ x ∈ I, ∀ k, F.gap k ⟨x, t⟩ = 0 → dx (F.gap k) ⟨x, t⟩ ≠ 0) : F.IsSlice I t w :=
  ⟨⟨xs, hl, hx, fun x k => ⟨fun h' => (h x h'.1 k).1 h'.2, fun h' =>
    have hx := hI x (List.of_mem_zip h').1
    ⟨hx, (h x hx k).2 h'⟩⟩⟩, hd, fun i => i.elim⟩

/-! ### A minimum -/

/-- The function whose zeros are a minimum. -/
noncomputable def cupFun (z : ℂ) : ℝ := 1 + z.im * (z.re ^ 2 - 5 / 4)

theorem contDiff_cupFun : ContDiff ℝ ∞ cupFun :=
  contDiff_const.add (contDiff_im.mul ((contDiff_re.pow 2).sub contDiff_const))

theorem dx_cupFun (z : ℂ) : dx cupFun z = 2 * z.im * z.re :=
  dx_eq_of_hasDerivAt contDiff_cupFun <| by
    have := (((hasDerivAt_id z.re).pow 2).sub_const (5 / 4)).const_mul z.im |>.const_add 1
    refine this.congr_deriv ?_
    simp
    ring

theorem dt_cupFun (z : ℂ) : dt cupFun z = z.re ^ 2 - 5 / 4 :=
  dt_eq_of_hasDerivAt contDiff_cupFun <|
    (((hasDerivAt_id z.im).mul_const (z.re ^ 2 - 5 / 4)).const_add 1).congr_deriv (one_mul _)

theorem dx_dx_cupFun (z : ℂ) : dx (dx cupFun) z = 2 * z.im := by
  refine dx_eq_of_hasDerivAt (contDiff_dx contDiff_cupFun) ?_
  simp only [dx_cupFun]
  simpa using (hasDerivAt_id z.re).const_mul (2 * z.im)

/-- A foam with a minimum of a seam of the colour `k`. -/
noncomputable def cupFoam (k : ℕ) : SpaceFoam Empty where
  gap l := if l = k then cupFun else 1
  dot := Empty.elim

theorem cupFoam_gap_eq_zero {k l : ℕ} {z : ℂ} : (cupFoam k).gap l z = 0 ↔ l = k ∧ cupFun z = 0 := by
  by_cases h : l = k <;> simp [cupFoam, h]

theorem cupFoam_gap_self (k : ℕ) : (cupFoam k).gap k = cupFun := if_pos rfl

theorem reads_cupFoam (κ : Empty → ℕ × ℕ × ℕ) (k : ℕ) :
    (cupFoam k).Reads κ 0 [] [([], .cup k, [])] 1 [k, k] := by
  have h₁ : ∀ s : ℝ, ∀ I : Set ℝ, (∀ x ∈ I, 1 + s * (x ^ 2 - 5 / 4) ≠ 0) →
      (cupFoam k).IsSlice I s [] := fun s I h =>
    isSlice_of_forall [] rfl .nil (fun x hx l => by
      rw [cupFoam_gap_eq_zero]
      simpa [cupFun] using fun _ => h x hx) (by simp) fun x hx l hl =>
        absurd (cupFoam_gap_eq_zero.1 hl).2 (h x hx)
  have h₂ : ∀ s : ℝ, 4 / 5 < s → (cupFoam k).IsSlice univ s [k, k] := fun s hs => by
    have hs₀ : 0 < s := by linarith
    have hr₀ : 0 < 5 / 4 - 1 / s := by
      rw [sub_pos, div_lt_div_iff₀ hs₀ (by norm_num)]
      linarith
    have hr : 0 < √(5 / 4 - 1 / s) := Real.sqrt_pos.2 hr₀
    have hr₁ := Real.sq_sqrt hr₀.le
    have hz : ∀ x, cupFun ⟨x, s⟩ = 0 ↔ x = -√(5 / 4 - 1 / s) ∨ x = √(5 / 4 - 1 / s) := fun x => by
      have h : cupFun ⟨x, s⟩ = s * (x ^ 2 - (5 / 4 - 1 / s)) := by
        simp only [cupFun]
        field_simp
        ring
      rw [or_comm, ← sq_eq_sq_iff_eq_or_eq_neg, hr₁, h, mul_eq_zero_iff_left hs₀.ne', sub_eq_zero]
    refine isSlice_of_forall [-√(5 / 4 - 1 / s), √(5 / 4 - 1 / s)] rfl
      (List.pairwise_pair.2 (by linarith))
      (fun x _ l => ?_) (by simp) fun x _ l hl => ?_
    · rw [cupFoam_gap_eq_zero, hz]
      simp
      tauto
    · obtain ⟨rfl, hl'⟩ := cupFoam_gap_eq_zero.1 hl
      rw [cupFoam_gap_self, dx_cupFun]
      rcases (hz x).1 hl' with rfl | rfl
      · exact mul_ne_zero (by positivity) (neg_ne_zero.2 hr.ne')
      · positivity
  refine .cons (u := []) (v := []) (g := .cup k) (t := 4 / 5) (t' := 1) (by norm_num) (by norm_num)
    (fun s hs => h₁ s _ fun x _ => ?_) ⟨0, ⟨?_, ?_, ?_, fun l hl => ?_, fun i => i.elim⟩,
      h₁ _ _ fun x hx => ?_, h₁ _ _ fun x hx => ?_⟩ (fun s hs => h₂ s hs.1)
    (.nil le_rfl fun s hs => h₂ s (by linarith [hs.1]))
  · nlinarith [hs.1, hs.2, sq_nonneg x, mul_nonneg hs.1 (sq_nonneg x)]
  · rw [cupFoam_gap_self, cupFun]
    norm_num
  · rw [cupFoam_gap_self, dx_cupFun]
    simp
  · rw [cupFoam_gap_self, dx_dx_cupFun, dt_cupFun]
    norm_num
  · exact mt cupFoam_gap_eq_zero.1 fun h => hl h.1
  · have : 0 < x ^ 2 := sq_pos_of_neg hx
    nlinarith
  · have : 0 < x ^ 2 := sq_pos_of_pos hx
    nlinarith

theorem areIsotopic_cup {k : ℕ} (hk : 0 < k ∧ k < N) :
    AreIsotopic N O [] [k, k] [([], .cup k, [])] [([], .cup k, [])] := by
  have hs : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 → 1 ≤ |z.re| → cupFun z ≠ 0 := fun z h₀ h₁ h₂ => by
    have : 1 ^ 2 ≤ z.re ^ 2 := sq_le_sq.2 (by rwa [abs_one])
    rw [cupFun]
    nlinarith
  have h₁ : ∀ l l' z, l < l' → (cupFoam k).gap l z = 0 → (cupFoam k).gap l' z ≠ 0 :=
    fun l l' z h h₀ h₁ => h.ne ((cupFoam_gap_eq_zero.1 h₀).1.trans (cupFoam_gap_eq_zero.1 h₁).1.symm)
  refine areIsotopic_of_curves (fun _ => cupFoam k) (fun l => ?_) (fun _ l hl z => ?_)
    ⟨[], rfl, .nil, by simp, fun l => ⟨1, contDiff_const, fun _ => one_pos, fun a => ?_⟩⟩
    (fun _ _ _ => rfl) ⟨[-(1 / 2), 1 / 2], rfl, List.pairwise_pair.2 (by norm_num), by
      simp [abs_of_pos]; norm_num, fun l => ⟨1, contDiff_const, fun _ => one_pos, fun a => ?_⟩⟩
    (fun _ _ _ => rfl) (fun _ _ l z h₀ h₁ h₂ h₃ => hs z h₀ h₁ h₂ (cupFoam_gap_eq_zero.1 h₃).2)
    (fun _ _ l z h₀ _ hl => .inr ?_) (fun _ _ l l' z _ _ h₀ h₂ h₃ => (h₁ l l' z h₀ h₂ h₃).elim)
    (fun _ _ l l' _ z _ _ h₀ _ h₂ h₃ => (h₁ l l' z h₀ h₂ h₃).elim)
    (fun κ => reads_cupFoam κ k) fun κ => reads_cupFoam κ k
  · by_cases h : l = k
    · simpa [cupFoam, h, Function.comp_def] using contDiff_cupFun.comp contDiff_snd
    · simpa [cupFoam, h] using contDiff_const
  · have h : l ≠ k := by omega
    simp [cupFoam, h]
  · by_cases h : l = k <;> simp [cupFoam, h, cupFun, rowProd]
  · by_cases h : l = k
    · simp [cupFoam, h, cupFun, rowProd]
      ring
    · simp [cupFoam, h, rowProd, Ne.symm h]
  · obtain ⟨rfl, hz⟩ := cupFoam_gap_eq_zero.1 hl
    rw [cupFoam_gap_self, dt_cupFun]
    intro h
    rw [cupFun, h] at hz
    simp at hz

theorem areIsotopic_cap {k : ℕ} (hk : 0 < k ∧ k < N) :
    AreIsotopic N O [k, k] [] [([], .cap k, [])] [([], .cap k, [])] :=
  (areIsotopic_cup hk).flip

/-! ### A crossing -/

/-- A seam which goes up with the velocity `c` and is in the middle at the height `1 / 2`. -/
noncomputable def lineFun (c : ℝ) (z : ℂ) : ℝ := z.re - c * (z.im - 1 / 2)

theorem contDiff_lineFun (c : ℝ) : ContDiff ℝ ∞ (lineFun c) :=
  contDiff_re.sub (contDiff_const.mul (contDiff_im.sub contDiff_const))

theorem dx_lineFun (c : ℝ) (z : ℂ) : dx (lineFun c) z = 1 :=
  dx_eq_of_hasDerivAt (contDiff_lineFun c)
    ((hasDerivAt_id z.re).sub_const (c * (z.im - 1 / 2)))

theorem dt_lineFun (c : ℝ) (z : ℂ) : dt (lineFun c) z = -c :=
  dt_eq_of_hasDerivAt (contDiff_lineFun c)
    (((((hasDerivAt_id z.im).sub_const (1 / 2)).const_mul c).const_sub z.re).congr_deriv (by ring))

/-- A foam with a crossing of the seams of the colours `k` and `l`. -/
noncomputable def crossFoam (k l : ℕ) : SpaceFoam Empty where
  gap m := if m = k then lineFun 1 else if m = l then lineFun (-1) else 1
  dot := Empty.elim

theorem crossFoam_gap_left (k l : ℕ) : (crossFoam k l).gap k = lineFun 1 := if_pos rfl

section

variable {k l : ℕ} (hkl : k ≠ l)

include hkl

theorem crossFoam_gap_right : (crossFoam k l).gap l = lineFun (-1) := by
  simp [crossFoam, hkl.symm]

theorem crossFoam_gap_eq_zero {m : ℕ} {z : ℂ} : (crossFoam k l).gap m z = 0 ↔
    m = k ∧ z.re = z.im - 1 / 2 ∨ m = l ∧ z.re = 1 / 2 - z.im := by
  by_cases h : m = k
  · subst h
    simp [crossFoam, lineFun, hkl, sub_eq_zero]
  · by_cases h' : m = l
    · subst h'
      simp [crossFoam, lineFun, h, sub_eq_zero]
    · simp [crossFoam, h, h']

theorem dx_crossFoam {m : ℕ} {z : ℂ} (h : (crossFoam k l).gap m z = 0) :
    dx ((crossFoam k l).gap m) z = 1 := by
  rcases (crossFoam_gap_eq_zero hkl).1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [crossFoam_gap_left, dx_lineFun]
  · rw [crossFoam_gap_right hkl, dx_lineFun]

theorem reads_crossFoam (κ : Empty → ℕ × ℕ × ℕ) :
    (crossFoam k l).Reads κ 0 [k, l] [([], .cross k l, [])] 1 [l, k] := by
  have hd : ∀ (I : Set ℝ) (s : ℝ), ∀ x ∈ I, ∀ m, (crossFoam k l).gap m ⟨x, s⟩ = 0 →
      dx ((crossFoam k l).gap m) ⟨x, s⟩ ≠ 0 := fun I s x _ m hm => by
    rw [dx_crossFoam hkl hm]
    exact one_ne_zero
  have h₁ : ∀ s : ℝ, s < 1 / 2 → (crossFoam k l).IsSlice univ s [k, l] := fun s hs =>
    isSlice_of_forall [s - 1 / 2, 1 / 2 - s] rfl (List.pairwise_pair.2 (by linarith)) (fun x _ m => by
      rw [crossFoam_gap_eq_zero hkl]
      simp
      tauto) (by simp) (hd _ s)
  have h₂ : ∀ s : ℝ, 1 / 2 < s → (crossFoam k l).IsSlice univ s [l, k] := fun s hs =>
    isSlice_of_forall [1 / 2 - s, s - 1 / 2] rfl (List.pairwise_pair.2 (by linarith)) (fun x _ m => by
      rw [crossFoam_gap_eq_zero hkl]
      simp
      tauto) (by simp) (hd _ s)
  have h₃ : ∀ I : Set ℝ, (0 : ℝ) ∉ I → (crossFoam k l).IsSlice I (1 / 2) [] := fun I hI =>
    isSlice_of_forall [] rfl .nil (fun x hx m => by
      rw [crossFoam_gap_eq_zero hkl]
      have : x ≠ 0 := fun h => hI (h ▸ hx)
      simp [this]) (by simp) (hd _ _)
  refine .cons (u := []) (v := []) (g := .cross k l) (t := 1 / 2) (t' := 1) (by norm_num)
    (by norm_num) (fun s hs => h₁ s hs.2) ⟨0, ?_, h₃ _ (by simp), h₃ _ (by simp)⟩
    (fun s hs => h₂ s hs.1) (.nil le_rfl fun s hs => h₂ s (by linarith [hs.1]))
  have hz : ∀ m, (crossFoam k l).gap m ⟨0, 1 / 2⟩ = 0 ↔ m = k ∨ m = l := fun m => by
    simp [crossFoam_gap_eq_zero hkl]
  refine ⟨(hz k).2 (.inl rfl), (hz l).2 (.inr rfl), ?_, ?_, ?_, fun m h h' => mt (hz m).1 (by tauto),
    fun i => i.elim⟩
  · rw [crossFoam_gap_left, dx_lineFun]
    exact one_ne_zero
  · rw [crossFoam_gap_right hkl, dx_lineFun]
    exact one_ne_zero
  · rw [crossFoam_gap_left, crossFoam_gap_right hkl, dx_lineFun, dt_lineFun, dx_lineFun,
      dt_lineFun]
    norm_num

theorem areIsotopic_cross (hk : 0 < k ∧ k < N) (hl : 0 < l ∧ l < N) :
    AreIsotopic N O [k, l] [l, k] [([], .cross k l, [])] [([], .cross k l, [])] := by
  have ho : ∀ m, m = 0 ∨ N ≤ m → m ≠ k ∧ m ≠ l := by omega
  have hr : ∀ a, rowProd [-(1 / 2), 1 / 2] [k, l] k a = a + 1 / 2 ∧
      rowProd [-(1 / 2), 1 / 2] [k, l] l a = a - 1 / 2 := fun a => by
    simp [rowProd, hkl, hkl.symm]
  refine areIsotopic_of_curves (fun _ => crossFoam k l) (fun m => ?_) (fun _ m hm z => ?_)
    ⟨[-(1 / 2), 1 / 2], rfl, List.pairwise_pair.2 (by norm_num), by
      simp [abs_of_pos]; norm_num, fun m => ⟨1, contDiff_const, fun _ => one_pos, fun a => ?_⟩⟩
    (fun _ _ _ => rfl) ⟨[-(1 / 2), 1 / 2], rfl, List.pairwise_pair.2 (by norm_num), by
      simp [abs_of_pos]; norm_num, fun m => ⟨1, contDiff_const, fun _ => one_pos, fun a => ?_⟩⟩
    (fun _ _ _ => rfl) (fun _ _ m z h₀ h₁ h₂ h₃ => ?_)
    (fun _ _ m z _ _ hm => .inl (by rw [dx_crossFoam hkl hm]; exact one_ne_zero))
    (fun _ _ m m' z _ _ h₀ h₂ h₃ => .inr ?_) (fun _ _ l l' _ z _ _ h₀ h₁ h₂ h₃ h₄ => ?_)
    (fun κ => reads_crossFoam hkl κ) fun κ => reads_crossFoam hkl κ
  · by_cases h : m = k
    · simpa [crossFoam, h, Function.comp_def] using (contDiff_lineFun 1).comp contDiff_snd
    · by_cases h' : m = l
      · simpa [crossFoam, h, h', hkl.symm, Function.comp_def] using
          (contDiff_lineFun (-1)).comp contDiff_snd
      · simpa [crossFoam, h, h'] using contDiff_const
  · simp [crossFoam, ho m hm]
  · by_cases h : m = k
    · simp [crossFoam, h, lineFun, rowProd, hkl.symm]
    · by_cases h' : m = l
      · simp [crossFoam, h', lineFun, rowProd, hkl, hkl.symm, sub_eq_add_neg]
      · simp [crossFoam, h, h', rowProd, Ne.symm h, Ne.symm h']
  · by_cases h : m = k
    · simp [crossFoam, h, lineFun, rowProd, hkl.symm]
      norm_num
    · by_cases h' : m = l
      · simp [crossFoam, h', lineFun, rowProd, hkl, hkl.symm]
        norm_num
      · simp [crossFoam, h, h', rowProd, Ne.symm h, Ne.symm h']
  · have : |z.re| ≤ 1 / 2 := by
      rw [abs_le]
      rcases (crossFoam_gap_eq_zero hkl).1 h₃ with ⟨-, h⟩ | ⟨-, h⟩ <;> constructor <;> linarith
    linarith
  · rcases (crossFoam_gap_eq_zero hkl).1 h₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    rcases (crossFoam_gap_eq_zero hkl).1 h₃ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd h₀ (lt_irrefl _)
    · rw [crossFoam_gap_left, crossFoam_gap_right hkl, dx_lineFun, dt_lineFun, dx_lineFun,
        dt_lineFun]
      norm_num
    · rw [crossFoam_gap_left, crossFoam_gap_right hkl, dx_lineFun, dt_lineFun, dx_lineFun,
        dt_lineFun]
      norm_num
    · exact absurd h₀ (lt_irrefl _)
  · have h₅ := (crossFoam_gap_eq_zero hkl).1 h₂
    have h₆ := (crossFoam_gap_eq_zero hkl).1 h₃
    have h₇ := (crossFoam_gap_eq_zero hkl).1 h₄
    omega

end

/-! ### A dot -/

/-- A foam without seams, with one dot. -/
noncomputable def dotFoam (N : ℕ) (O : Finset ℕ) : SpaceFoam Unit where
  gap k _ := sign N O k
  dot _ := ⟨0, 1 / 2⟩

theorem reads_dotFoam {b a j : ℕ} :
    (dotFoam N O).Reads (fun _ => (b, a, j)) 0 [] [([], .dot b a j, [])] 1 [] := by
  have hz : ∀ k z, (dotFoam N O).gap k z ≠ 0 := fun k _ => sign_ne_zero k
  have h₁ : ∀ s : ℝ, ∀ I : Set ℝ, s ≠ 1 / 2 ∨ (0 : ℝ) ∉ I → (dotFoam N O).IsSlice I s [] :=
    fun s I h => ⟨⟨[], rfl, .nil, fun x k => by simpa using fun _ => hz k _⟩,
      fun x _ k hk => (hz k _ hk).elim, fun _ hs => h.resolve_left (· hs.symm)⟩
  exact .cons (u := []) (v := []) (g := .dot b a j) (t := 1 / 2) (t' := 1) (by norm_num)
    (by norm_num) (fun s hs => h₁ s _ (.inl hs.2.ne)) ⟨0, ⟨fun k => hz k _, (), rfl, rfl,
      fun _ _ => rfl⟩, h₁ _ _ (.inr (by simp)), h₁ _ _ (.inr (by simp))⟩
    (fun s hs => h₁ s _ (.inl hs.1.ne'))
    (.nil le_rfl fun s hs => h₁ s _ (.inl (by linarith [hs.1])))

theorem areIsotopic_dot {b a j : ℕ} (h : (Node.dot b a j).Fits N O) :
    AreIsotopic N O [] [] [([], .dot b a j, [])] [([], .dot b a j, [])] := by
  have hs : ∀ k, k = 0 ∨ N ≤ k ∨ k ∈ O → sign N O k = 1 := fun k hk => if_pos hk
  have hr : IsRow N O [] fun k _ => sign N O k :=
    ⟨by simp, fun k hk _ => hs k (by tauto), [], rfl, .nil, by simp, fun k hk hk' => ⟨1, contDiff_const,
      fun _ => one_pos, fun a => by simp [sign, rowProd, hk.ne', hk'.not_ge]⟩⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine IsModel.areIsotopic (κ := fun _ => (b, a, j)) (F := fun _ => dotFoam N O)
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ k hk _ => hs k (by tauto),
      ⟨hr, fun _ _ _ _ => rfl⟩, ⟨hr, fun _ _ _ _ => rfl⟩, fun _ _ k _ _ _ _ => sign_ne_zero k,
      fun _ _ k _ _ _ h => (sign_ne_zero k h).elim, fun _ _ k _ _ _ _ _ h => (sign_ne_zero k h).elim,
      fun _ _ k _ _ _ _ _ _ _ h => (sign_ne_zero k h).elim, fun _ _ _ b' a' j' h => ?_⟩
    reads_dotFoam reads_dotFoam
  obtain ⟨rfl, rfl, rfl⟩ : b = b' ∧ a = a' ∧ j = j' := by simpa using h
  refine ⟨h₁, h₂, by simp [dotFoam], rfl, ?_, ?_, fun k hk hk' => ?_⟩
  · exact (hs b (h₃.imp_right .inr)).trans_gt one_pos
  · exact (hs (b + a) (.inr (h₄.imp_left Eq.ge))).trans_gt one_pos
  · have : sign N O k = -1 := if_neg fun h => by
      rcases h with h | h | h
      · omega
      · omega
      · exact h₅ k hk hk' h
    exact this.trans_lt (by norm_num)

/-- **Every node is read from a foam that does not move.** -/
theorem areIsotopic_node (g : Node) (hg : g.Fits N O) :
    AreIsotopic N O g.dom g.cod [([], g, [])] [([], g, [])] := by
  cases g with
  | cup k => exact areIsotopic_cup hg
  | cap k => exact areIsotopic_cap hg
  | cross k l => exact areIsotopic_cross hg.2.2 hg.1 hg.2.1
  | dot b a j => exact areIsotopic_dot hg

end FoamCat.SpaceFoam
