/-
Reading left-directed foams: pictures above each other and mirror images.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Reading left-directed foams

* `FoamCat.SpaceFoam.Reads.append`: foams read above each other.
* `FoamCat.SpaceFoam.Reads.scale`: gaps may be multiplied by functions without zeros.
* `FoamCat.SpaceFoam.Reads.mirror`, `FoamCat.SpaceFoam.Reads.flip`: the words of the images of a
  foam under the reflections of the plane.
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι}

/-! ### Derivatives along the axes -/

theorem hasDerivAt_dx {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun x : ℝ => f ⟨x, z.im⟩) (dx f z) z.re := by
  have h : HasDerivAt (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) 1 z.re := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * Complex.I)
    refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun x => ?_)
    apply Complex.ext <;> simp
  exact hf.hasFDerivAt.comp_hasDerivAt z.re (f := fun x : ℝ => (⟨x, z.im⟩ : ℂ)) h

theorem hasDerivAt_dt {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f ⟨z.re, t⟩) (dt f z) z.im := by
  have h : HasDerivAt (fun t : ℝ => (⟨z.re, t⟩ : ℂ)) Complex.I z.im := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_add
      (z.re : ℂ)
    refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun x => ?_)
    apply Complex.ext <;> simp
  exact hf.hasFDerivAt.comp_hasDerivAt z.im (f := fun t : ℝ => (⟨z.re, t⟩ : ℂ)) h

theorem fderiv_eq_zero_iff {f : ℂ → ℝ} {z : ℂ} : fderiv ℝ f z = 0 ↔ dx f z = 0 ∧ dt f z = 0 := by
  refine ⟨fun h => by simp [dx, dt, h], fun ⟨h₁, h₂⟩ => ContinuousLinearMap.ext fun w => ?_⟩
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [hw, map_add, map_smul, map_smul]
  simp [show fderiv ℝ f z 1 = 0 from h₁, show fderiv ℝ f z Complex.I = 0 from h₂]

theorem dx_add {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun z => f z + g z) z = dx f z + dx g z := by
  simp [dx, fderiv_fun_add hf hg]

theorem dx_mul {a f : ℂ → ℝ} {z : ℂ} (ha : DifferentiableAt ℝ a z) (hf : DifferentiableAt ℝ f z) :
    dx (fun z => a z * f z) z = a z * dx f z + f z * dx a z := by
  simp [dx, fderiv_fun_mul ha hf]

theorem dt_mul {a f : ℂ → ℝ} {z : ℂ} (ha : DifferentiableAt ℝ a z) (hf : DifferentiableAt ℝ f z) :
    dt (fun z => a z * f z) z = a z * dt f z + f z * dt a z := by
  simp [dt, fderiv_fun_mul ha hf]

theorem contDiff_dx {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_dt {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dt f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-! ### Slices as lists of vertices -/

/-- The vertices of a slice with their colours, from left to right. -/
theorem isSlice_iff {I : Set ℝ} {t : ℝ} {w : List ℕ} : F.IsSlice I t w ↔
    (∃ L : List (ℝ × ℕ), L.map Prod.snd = w ∧ (L.map Prod.fst).Pairwise (· < ·) ∧
      ∀ x k, x ∈ I ∧ F.gap k ⟨x, t⟩ = 0 ↔ (x, k) ∈ L) ∧
    (∀ x ∈ I, ∀ k, F.gap k ⟨x, t⟩ = 0 → dx (F.gap k) ⟨x, t⟩ ≠ 0) ∧
    ∀ i, (F.dot i).im = t → (F.dot i).re ∉ I := by
  constructor
  · rintro ⟨⟨xs, h, h₁, h₂⟩, h₃, h₄⟩
    exact ⟨⟨xs.zip w, by rw [List.map_snd_zip h.ge], by rwa [List.map_fst_zip h.le], h₂⟩, h₃, h₄⟩
  · rintro ⟨⟨L, rfl, h₁, h₂⟩, h₃, h₄⟩
    refine ⟨⟨L.map Prod.fst, by simp, h₁, fun x k => ?_⟩, h₃, h₄⟩
    rw [h₂, List.zip_map']
    simp

/-! ### Foams above each other -/

theorem Reads.lower {t t₀ t₁ : ℝ} {x y : List ℕ} {D : List Layer} (h : F.Reads κ t₀ x D t₁ y)
    (ht : t ≤ t₀) (hs : ∀ s ∈ Icc t t₀, F.IsSlice univ s x) : F.Reads κ t x D t₁ y := by
  cases h with
  | nil h slice =>
    exact .nil (ht.trans h) fun s h' => (le_total s t₀).elim (fun h₁ => hs s ⟨h'.1, h₁⟩)
      fun h₁ => slice s ⟨h₁, h'.2⟩
  | cons h₀ h₁ below node above rest =>
    exact .cons (ht.trans_lt h₀) h₁ (fun s h' => (le_total s t₀).elim
      (fun h₁ => hs s ⟨h'.1, h₁⟩) fun h₁ => below s ⟨h₁, h'.2⟩) node above rest

theorem Reads.append {t₀ t₁ t₂ : ℝ} {x y z : List ℕ} {D E : List Layer}
    (h : F.Reads κ t₀ x D t₁ y) (h' : F.Reads κ t₁ y E t₂ z) : F.Reads κ t₀ x (D ++ E) t₂ z := by
  induction h with
  | nil h slice => exact h'.lower h slice
  | cons h₀ h₁ below node above rest ih => exact .cons h₀ h₁ below node above (ih h')

/-! ### Gaps multiplied by functions without zeros -/

/-- The foam with the gaps multiplied by the functions `a k`. -/
def scale (a : ℕ → ℂ → ℝ) (F : SpaceFoam ι) : SpaceFoam ι where
  gap k z := a k z * F.gap k z
  dot := F.dot

variable {a : ℕ → ℂ → ℝ}

/-- The vertices of a slice stay when the gaps are multiplied by functions without zeros there. -/
theorem IsSlice.scale {I : Set ℝ} {t : ℝ} {w : List ℕ} (h : F.IsSlice I t w)
    (ha : ∀ k, Differentiable ℝ (a k)) (hF : ∀ k, Differentiable ℝ (F.gap k))
    (hz : ∀ x ∈ I, ∀ k, a k ⟨x, t⟩ ≠ 0) : (F.scale a).IsSlice I t w := by
  obtain ⟨⟨xs, h₀, h₁, h₂⟩, h₃, h₄⟩ := h
  have hk : ∀ x ∈ I, ∀ k, (F.scale a).gap k ⟨x, t⟩ = 0 ↔ F.gap k ⟨x, t⟩ = 0 := fun x hx k =>
    mul_eq_zero_iff_left (hz x hx k)
  refine ⟨⟨xs, h₀, h₁, fun x k => by rw [← h₂]; exact and_congr_right fun hx => hk x hx k⟩,
    fun x hx k h' => ?_, h₄⟩
  change dx (fun z => a k z * F.gap k z) _ ≠ 0
  rw [dx_mul (ha k _) (hF k _), (hk x hx k).1 h', zero_mul, add_zero]
  exact mul_ne_zero (hz x hx k) (h₃ x hx k ((hk x hx k).1 h'))

theorem IsNodeAt.scale {z : ℂ} {g : Node} (h : F.IsNodeAt κ z g) (ha : ∀ k, ContDiff ℝ ∞ (a k))
    (hF : ∀ k, ContDiff ℝ ∞ (F.gap k)) (hz : ∀ k, a k z ≠ 0) : (F.scale a).IsNodeAt κ z g := by
  have hk : ∀ k, (F.scale a).gap k z = 0 ↔ F.gap k z = 0 := fun k => mul_eq_zero_iff_left (hz k)
  have ha' := fun k => (ha k).differentiable (by simp)
  have hF' := fun k => (hF k).differentiable (by simp)
  have hx : ∀ k, F.gap k z = 0 → dx ((F.scale a).gap k) z = a k z * dx (F.gap k) z :=
    fun k h' => by
      change dx (fun z => a k z * F.gap k z) _ = _
      rw [dx_mul (ha' k _) (hF' k _), h', zero_mul, add_zero]
  have ht : ∀ k, F.gap k z = 0 → dt ((F.scale a).gap k) z = a k z * dt (F.gap k) z :=
    fun k h' => by
      change dt (fun z => a k z * F.gap k z) _ = _
      rw [dt_mul (ha' k _) (hF' k _), h', zero_mul, add_zero]
  have hxx : ∀ k, F.gap k z = 0 → dx (F.gap k) z = 0 →
      dx (dx ((F.scale a).gap k)) z = a k z * dx (dx (F.gap k)) z := fun k h₀ h₁ => by
    have : dx ((F.scale a).gap k) =
        fun z => a k z * dx (F.gap k) z + F.gap k z * dx (a k) z :=
      funext fun z => dx_mul (ha' k _) (hF' k _)
    have h₂ := (contDiff_dx (hF k)).differentiable (by simp)
    have h₃ := (contDiff_dx (ha k)).differentiable (by simp)
    rw [this, dx_add ((ha' k _).fun_mul (h₂ _)) ((hF' k _).fun_mul (h₃ _)), dx_mul (ha' k _) (h₂ _),
      dx_mul (hF' k _) (h₃ _), h₀, h₁]
    ring
  have hp : ∀ k, 0 < a k z * a k z := fun k => mul_self_pos.2 (hz k)
  cases g with
  | cup k =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    refine ⟨(hk k).2 h₀, by rw [hx k h₀, h₁, mul_zero], ?_, fun l hl => mt (hk l).1 (h₃ l hl), h₄⟩
    rw [hxx k h₀ h₁, ht k h₀, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (hp k) h₂
  | cap k =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    refine ⟨(hk k).2 h₀, by rw [hx k h₀, h₁, mul_zero], ?_, fun l hl => mt (hk l).1 (h₃ l hl), h₄⟩
    rw [hxx k h₀ h₁, ht k h₀, mul_mul_mul_comm]
    exact mul_pos (hp k) h₂
  | cross k l =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    refine ⟨(hk k).2 h₀, (hk l).2 h₁, ?_, ?_, ?_, fun m h h' => mt (hk m).1 (h₅ m h h'), h₆⟩
    · rw [hx k h₀]
      exact mul_ne_zero (hz k) h₂
    · rw [hx l h₁]
      exact mul_ne_zero (hz l) h₃
    · rwa [hx k h₀, ht k h₀, hx l h₁, ht l h₁, mul_div_mul_left _ _ (hz k),
        mul_div_mul_left _ _ (hz l)]
  | dot b c j =>
    obtain ⟨h₀, h₁⟩ := h
    exact ⟨fun k => mt (hk k).1 (h₀ k), h₁⟩

/-- A foam is read in the same way when its gaps are multiplied by functions without zeros. -/
theorem Reads.scale {t₀ t₁ : ℝ} {x y : List ℕ} {D : List Layer} (h : F.Reads κ t₀ x D t₁ y)
    (ha : ∀ k, ContDiff ℝ ∞ (a k)) (hF : ∀ k, ContDiff ℝ ∞ (F.gap k)) (hz : ∀ k z, a k z ≠ 0) :
    (F.scale a).Reads κ t₀ x D t₁ y := by
  have hs : ∀ {I t w}, F.IsSlice I t w → (F.scale a).IsSlice I t w := fun h =>
    h.scale (fun k => (ha k).differentiable (by simp)) (fun k => (hF k).differentiable (by simp))
      fun x _ k => hz k _
  induction h with
  | nil h slice => exact .nil h fun t ht => hs (slice t ht)
  | cons h₀ h₁ below node above rest ih =>
    obtain ⟨x, hx, hl, hr⟩ := node
    exact .cons h₀ h₁ (fun s h => hs (below s h))
      ⟨x, hx.scale ha hF fun k => hz k _, hs hl, hs hr⟩ (fun s h => hs (above s h)) ih


/-! ### Reflections -/

/-- The image of a foam under the exchange of left and right. -/
noncomputable def mirror (F : SpaceFoam ι) : SpaceFoam ι where
  gap k z := F.gap k (-starRingEnd ℂ z)
  dot i := -starRingEnd ℂ (F.dot i)

/-- The image of a foam under the exchange of below and above. -/
noncomputable def flip (F : SpaceFoam ι) : SpaceFoam ι where
  gap k z := F.gap k (starRingEnd ℂ z)
  dot i := starRingEnd ℂ (F.dot i)

theorem dx_comp_conj (f : ℂ → ℝ) (z : ℂ) :
    dx (fun z => f (starRingEnd ℂ z)) z = dx f (starRingEnd ℂ z) := by
  have := congrArg (· 1) (Complex.conjCLE.comp_right_fderiv (f := f) (x := z))
  simpa [dx, Function.comp_def] using this

theorem dt_comp_conj (f : ℂ → ℝ) (z : ℂ) :
    dt (fun z => f (starRingEnd ℂ z)) z = -dt f (starRingEnd ℂ z) := by
  have := congrArg (· Complex.I) (Complex.conjCLE.comp_right_fderiv (f := f) (x := z))
  simpa [dt, Function.comp_def] using this

theorem dx_comp_neg_conj (f : ℂ → ℝ) (z : ℂ) :
    dx (fun z => f (-starRingEnd ℂ z)) z = -dx f (-starRingEnd ℂ z) := by
  have := congrArg (· 1) ((Complex.conjCLE.trans (.neg ℝ)).comp_right_fderiv (f := f) (x := z))
  simpa [dx, Function.comp_def] using this

theorem dt_comp_neg_conj (f : ℂ → ℝ) (z : ℂ) :
    dt (fun z => f (-starRingEnd ℂ z)) z = dt f (-starRingEnd ℂ z) := by
  have := congrArg (· Complex.I)
    ((Complex.conjCLE.trans (.neg ℝ)).comp_right_fderiv (f := f) (x := z))
  simpa [dt, Function.comp_def] using this

/-- The node that is seen when left and right are exchanged. -/
def Node.mirror : Node → Node
  | .cross k l => .cross l k
  | g => g

/-- The node that is seen when below and above are exchanged. -/
def Node.flip : Node → Node
  | .cup k => .cap k
  | .cap k => .cup k
  | .cross k l => .cross l k
  | g => g

@[simp]
theorem Node.dom_mirror (g : Node) : g.mirror.dom = g.dom.reverse := by
  cases g <;> rfl

@[simp]
theorem Node.cod_mirror (g : Node) : g.mirror.cod = g.cod.reverse := by
  cases g <;> rfl

@[simp]
theorem Node.dom_flip (g : Node) : g.flip.dom = g.cod := by
  cases g <;> rfl

@[simp]
theorem Node.cod_flip (g : Node) : g.flip.cod = g.dom := by
  cases g <;> rfl

theorem IsSlice.mirror {I : Set ℝ} {t : ℝ} {w : List ℕ} (h : F.IsSlice I t w) :
    F.mirror.IsSlice (Neg.neg ⁻¹' I) t w.reverse := by
  have hz : ∀ x : ℝ, -starRingEnd ℂ (⟨x, t⟩ : ℂ) = ⟨-x, t⟩ := fun x => by
    apply Complex.ext <;> simp
  rw [isSlice_iff] at h ⊢
  obtain ⟨⟨L, rfl, h₁, h₂⟩, h₃, h₄⟩ := h
  refine ⟨⟨(L.map (Prod.map Neg.neg id)).reverse, by simp, ?_, fun x k => ?_⟩,
    fun x hx k hk => ?_, fun i hi => ?_⟩
  · rw [List.map_reverse, List.pairwise_reverse, List.map_map, List.pairwise_map]
    rw [List.pairwise_map] at h₁
    exact h₁.imp fun h => neg_lt_neg h
  · rw [List.mem_reverse, List.mem_map]
    change -x ∈ I ∧ F.gap k (-starRingEnd ℂ ⟨x, t⟩) = 0 ↔ _
    rw [hz, h₂]
    constructor
    · exact fun h => ⟨_, h, by simp⟩
    · rintro ⟨⟨y, l⟩, h, he⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simpa using h
  · change F.gap k (-starRingEnd ℂ ⟨x, t⟩) = 0 at hk
    rw [hz] at hk
    change dx (fun z => F.gap k (-starRingEnd ℂ z)) _ ≠ 0
    rw [dx_comp_neg_conj, hz]
    exact neg_ne_zero.2 (h₃ _ hx k hk)
  · have := h₄ i (by simpa [SpaceFoam.mirror] using hi)
    simpa [SpaceFoam.mirror] using this

theorem IsSlice.flip {I : Set ℝ} {t : ℝ} {w : List ℕ} (h : F.IsSlice I t w) :
    F.flip.IsSlice I (-t) w := by
  have hz : ∀ x : ℝ, starRingEnd ℂ (⟨x, -t⟩ : ℂ) = ⟨x, t⟩ := fun x => by
    apply Complex.ext <;> simp
  obtain ⟨⟨xs, h₀, h₁, h₂⟩, h₃, h₄⟩ := h
  refine ⟨⟨xs, h₀, h₁, fun x k => ?_⟩, fun x hx k hk => ?_, fun i hi => ?_⟩
  · change x ∈ I ∧ F.gap k (starRingEnd ℂ ⟨x, -t⟩) = 0 ↔ _
    rw [hz, h₂]
  · change F.gap k (starRingEnd ℂ ⟨x, -t⟩) = 0 at hk
    rw [hz] at hk
    change dx (fun z => F.gap k (starRingEnd ℂ z)) _ ≠ 0
    rw [dx_comp_conj, hz]
    exact h₃ _ hx k hk
  · have := h₄ i (by simpa [SpaceFoam.flip] using hi)
    simpa [SpaceFoam.flip] using this

theorem IsNodeAt.mirror {z : ℂ} {g : Node} (h : F.IsNodeAt κ (-starRingEnd ℂ z) g) :
    F.mirror.IsNodeAt κ z g.mirror := by
  have hd : ∀ i, F.mirror.dot i = z ↔ F.dot i = -starRingEnd ℂ z := fun i => by
    change -starRingEnd ℂ (F.dot i) = z ↔ _
    rw [neg_eq_iff_eq_neg, ← (starRingEnd ℂ).injective.eq_iff]
    simp
  have hx : ∀ k z, dx (F.mirror.gap k) z = -dx (F.gap k) (-starRingEnd ℂ z) := fun k z =>
    dx_comp_neg_conj _ _
  have ht : ∀ k z, dt (F.mirror.gap k) z = dt (F.gap k) (-starRingEnd ℂ z) := fun k z =>
    dt_comp_neg_conj _ _
  have hxx : ∀ k z, dx (dx (F.mirror.gap k)) z = dx (dx (F.gap k)) (-starRingEnd ℂ z) := by
    intro k z
    have : dx (F.mirror.gap k) = fun z => (fun z => -dx (F.gap k) z) (-starRingEnd ℂ z) :=
      funext (hx k)
    rw [this, dx_comp_neg_conj (fun z => -dx (F.gap k) z)]
    simp only [dx, fderiv_fun_neg, neg_apply, neg_neg]
    rfl
  cases g with
  | cup k =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨h₀, by rw [hx, h₁, neg_zero], by rwa [hxx, ht], h₃, fun i => mt (hd i).1 (h₄ i)⟩
  | cap k =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨h₀, by rw [hx, h₁, neg_zero], by rwa [hxx, ht], h₃, fun i => mt (hd i).1 (h₄ i)⟩
  | cross k l =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    exact ⟨h₁, h₀, by rwa [hx, neg_ne_zero], by rwa [hx, neg_ne_zero],
      by rwa [hx, hx, ht, ht, div_neg, div_neg, neg_lt_neg_iff], fun m hm hm' => h₅ m hm' hm,
      fun i => mt (hd i).1 (h₆ i)⟩
  | dot b a j =>
    obtain ⟨h₀, i, h₁, h₂, h₃⟩ := h
    exact ⟨h₀, i, (hd i).2 h₁, h₂, fun i' hi' => h₃ i' ((hd i').1 hi')⟩

theorem IsNodeAt.flip {z : ℂ} {g : Node} (h : F.IsNodeAt κ (starRingEnd ℂ z) g) :
    F.flip.IsNodeAt κ z g.flip := by
  have hd : ∀ i, F.flip.dot i = z ↔ F.dot i = starRingEnd ℂ z := fun i => by
    change starRingEnd ℂ (F.dot i) = z ↔ _
    rw [← (starRingEnd ℂ).injective.eq_iff]
    simp
  have hx : ∀ k z, dx (F.flip.gap k) z = dx (F.gap k) (starRingEnd ℂ z) := fun k z =>
    dx_comp_conj _ _
  have ht : ∀ k z, dt (F.flip.gap k) z = -dt (F.gap k) (starRingEnd ℂ z) := fun k z =>
    dt_comp_conj _ _
  have hxx : ∀ k z, dx (dx (F.flip.gap k)) z = dx (dx (F.gap k)) (starRingEnd ℂ z) := by
    intro k z
    have : dx (F.flip.gap k) = fun z => dx (F.gap k) (starRingEnd ℂ z) := funext (hx k)
    rw [this, dx_comp_conj]
  cases g with
  | cup k =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨h₀, by rw [hx, h₁], by rwa [hxx, ht, mul_neg, neg_pos], h₃,
      fun i => mt (hd i).1 (h₄ i)⟩
  | cap k =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨h₀, by rw [hx, h₁], by rwa [hxx, ht, mul_neg, neg_lt_zero], h₃,
      fun i => mt (hd i).1 (h₄ i)⟩
  | cross k l =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    exact ⟨h₁, h₀, by rwa [hx], by rwa [hx],
      by rwa [hx, hx, ht, ht, neg_div, neg_div, neg_lt_neg_iff], fun m hm hm' => h₅ m hm' hm,
      fun i => mt (hd i).1 (h₆ i)⟩
  | dot b a j =>
    obtain ⟨h₀, i, h₁, h₂, h₃⟩ := h
    exact ⟨h₀, i, (hd i).2 h₁, h₂, fun i' hi' => h₃ i' ((hd i').1 hi')⟩

theorem IsLayerAt.mirror {t : ℝ} {l : Layer} (h : F.IsLayerAt κ t l) :
    F.mirror.IsLayerAt κ t (l.2.2.reverse, l.2.1.mirror, l.1.reverse) := by
  obtain ⟨x, h₀, h₁, h₂⟩ := h
  have hz : -starRingEnd ℂ (⟨-x, t⟩ : ℂ) = ⟨x, t⟩ := by
    apply Complex.ext <;> simp
  refine ⟨-x, IsNodeAt.mirror (by rwa [hz]), ?_, ?_⟩
  · simpa using h₂.mirror
  · simpa using h₁.mirror

theorem IsLayerAt.flip {t : ℝ} {l : Layer} (h : F.IsLayerAt κ t l) :
    F.flip.IsLayerAt κ (-t) (l.1, l.2.1.flip, l.2.2) := by
  obtain ⟨x, h₀, h₁, h₂⟩ := h
  have hz : starRingEnd ℂ (⟨x, -t⟩ : ℂ) = ⟨x, t⟩ := by
    apply Complex.ext <;> simp
  exact ⟨x, IsNodeAt.flip (by rwa [hz]), h₁.flip, h₂.flip⟩

/-- The picture seen when left and right are exchanged. -/
theorem Reads.mirror {t₀ t₁ : ℝ} {x y : List ℕ} {D : List Layer} (h : F.Reads κ t₀ x D t₁ y) :
    F.mirror.Reads κ t₀ x.reverse (D.map fun l => (l.2.2.reverse, l.2.1.mirror, l.1.reverse))
      t₁ y.reverse := by
  induction h with
  | nil h slice => exact .nil h fun t ht => by simpa using (slice t ht).mirror
  | @cons t₀ t t' t₁ u v y g D h₀ h₁ below node above rest ih =>
    have := Reads.cons (κ := κ) (F := F.mirror) (u := v.reverse) (v := u.reverse) (g := g.mirror)
      (y := y.reverse) h₀ h₁ (fun s hs => by simpa using (below s hs).mirror) node.mirror
      (fun s hs => by simpa using (above s hs).mirror) (by simpa using ih)
    simpa using this

/-- The picture seen when below and above are exchanged. -/
theorem Reads.flip {t₀ t₁ : ℝ} {x y : List ℕ} {D : List Layer} (h : F.Reads κ t₀ x D t₁ y) :
    F.flip.Reads κ (-t₁) y (D.map fun l => (l.1, l.2.1.flip, l.2.2)).reverse (-t₀) x := by
  induction h with
  | nil h slice =>
    exact .nil (neg_le_neg h) fun t ht => by
      simpa using (slice (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).flip
  | @cons t₀ t t' t₁ u v y g D h₀ h₁ below node above rest ih =>
    rw [List.map_cons, List.reverse_cons]
    refine ih.append ?_
    have := Reads.cons (κ := κ) (F := F.flip) (u := u) (v := v) (g := g.flip) (D := [])
      (t₀ := -t') (t := -t) (t' := -t₀) (t₁ := -t₀) (y := u ++ g.flip.cod ++ v)
      (neg_lt_neg h₁) (neg_lt_neg h₀)
      (fun s hs => by simpa using (above (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).flip)
      node.flip
      (fun s hs => by simpa using (below (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).flip)
      (.nil le_rfl fun s hs => by
        obtain rfl : s = -t₀ := le_antisymm hs.2 hs.1
        simpa using (below t₀ ⟨le_rfl, h₀⟩).flip)
    simpa using this

/-- The image of a left-directed foam under the exchange of below and above. -/
theorem IsLeftDirected.flip {N : ℕ} (h : F.IsLeftDirected κ N) :
    F.flip.IsLeftDirected κ N where
  smooth k := (h.smooth k).comp Complex.conjCLE.contDiff
  outer k hk z := h.outer k hk _
  side k z hz := h.side k _ (by simpa using hz)
  ends t ht := by
    obtain ⟨w, hw⟩ := h.ends (-t) (by rwa [abs_neg])
    exact ⟨w, by simpa using hw.flip⟩
  seam k z hz := by
    change fderiv ℝ (fun z => F.gap k (starRingEnd ℂ z)) z ≠ 0
    have := h.seam k _ hz
    rwa [Ne, fderiv_eq_zero_iff, dx_comp_conj, dt_comp_conj, neg_eq_zero, ← fderiv_eq_zero_iff]
  vertex k l z hkl hk hl := by
    refine (h.vertex k l _ hkl hk hl).imp_right fun h' => ?_
    change dx (fun z => F.gap k (starRingEnd ℂ z)) z * dt (fun z => F.gap l (starRingEnd ℂ z)) z ≠
      dt (fun z => F.gap k (starRingEnd ℂ z)) z * dx (fun z => F.gap l (starRingEnd ℂ z)) z
    rw [dx_comp_conj, dx_comp_conj, dt_comp_conj, dt_comp_conj, mul_neg, neg_mul]
    exact fun he => h' (neg_injective he)
  corner k l m z h₁ h₂ h₃ h₄ h₅ := h.corner k l m _ h₁ h₂ h₃ h₄ h₅
  dot i b a j hi := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.dot i b a j hi
    have : ∀ k, F.flip.gap k (F.flip.dot i) = F.gap k (F.dot i) := fun k => by
      simp [SpaceFoam.flip]
    simp only [this]
    exact ⟨h₁, h₂, by simpa [SpaceFoam.flip] using h₃, by simpa [SpaceFoam.flip] using h₄, h₅⟩

theorem IsIsotopy.flip {N : ℕ} {F : ℝ → SpaceFoam ι} (h : IsIsotopy κ N F) :
    IsIsotopy κ N fun s => (F s).flip where
  isLeftDirected s := (h.isLeftDirected s).flip
  gap k := (h.gap k).comp (contDiff_fst.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd))
  dot i := Complex.conjCLE.contDiff.comp (h.dot i)
  fixed s k z hz := h.fixed s k _ (by simpa using hz)

end FoamCat.SpaceFoam
