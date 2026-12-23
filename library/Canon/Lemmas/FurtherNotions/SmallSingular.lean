import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.SingularHomology.MayerVietoris
import Mathlib.Data.Sum.Order

/-!
# Small singular simplices

Let `𝒰` be a family of subsets of a space `X` whose interiors cover `X`.  The singular simplices
with image in a member of `𝒰` include into the singular simplicial set of `X` by a weak homotopy
equivalence.

The proof subdivides edgewise.  The vertices of a simplex are ordered, and the simplices that occur
have vertices on which the average of every increasing function on the vertices increases.  They
are closed under composition, and one edgewise subdivision halves the variation of these averages
in every dimension at once.

## Main results

* `FurtherNotions.SmallSingular.isWeakEquivalence_smallSubcomplex_ι`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat SingularHomology

noncomputable section

namespace FurtherNotions.SmallSingular

section Affine

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The average of a function on the vertices at a point of the simplex. -/
def mean (f : α → ℝ) (x : stdSimplex ℝ α) : ℝ :=
  ∑ i, x i * f i

open scoped Classical in
/-- A vertex of the simplex. -/
def point (a : α) : stdSimplex ℝ α :=
  stdSimplex.vertex a

/-- The average at a vertex is the value there. -/
theorem mean_point (f : α → ℝ) (a : α) : mean f (point a) = f a := by
  classical
  change ∑ i, (Pi.single a 1 : α → ℝ) i * f i = f a
  simp [Pi.single_apply]

/-- Averages separate the points of the simplex. -/
theorem eq_of_mean {x y : stdSimplex ℝ α} (h : ∀ f, mean f x = mean f y) : x = y := by
  classical
  refine Subtype.ext (funext fun i ↦ ?_)
  change x i = y i
  simpa [mean, Pi.single_apply] using h (Pi.single i 1)

/-- The average of a function with small variation has small variation. -/
theorem mean_sub_mean_le {f : α → ℝ} {c : ℝ} (h : ∀ i j, f i - f j ≤ c) (x y : stdSimplex ℝ α) :
    mean f x - mean f y ≤ c := by
  have hx : ∀ j, mean f x ≤ c + f j := fun j ↦ by
    calc mean f x ≤ ∑ i, x i * (c + f j) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by linarith [h i j]) (x.2.1 i)
      _ = c + f j := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  have hy : mean f x - c ≤ mean f y := by
    calc mean f x - c = ∑ i, y i * (mean f x - c) := by
          rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
      _ ≤ mean f y :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by linarith [hx i]) (y.2.1 i)
  linarith

/-- The middle of two points of the simplex. -/
def middle (x y : stdSimplex ℝ α) : stdSimplex ℝ α :=
  ⟨fun i ↦ (x i + y i) / 2, fun i ↦ div_nonneg (add_nonneg (x.2.1 i) (y.2.1 i)) zero_le_two, by
    rw [← Finset.sum_div, Finset.sum_add_distrib, stdSimplex.sum_eq_one, stdSimplex.sum_eq_one]
    norm_num⟩

/-- The average at the middle of two points is the middle of the averages. -/
theorem mean_middle (f : α → ℝ) (x y : stdSimplex ℝ α) :
    mean f (middle x y) = (mean f x + mean f y) / 2 := by
  simp only [mean, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (x i + y i) / 2 * f i = _
  ring

/-- The affine map between simplices with given images of the vertices. -/
def affine (v : β → stdSimplex ℝ α) : C(stdSimplex ℝ β, stdSimplex ℝ α) where
  toFun x := ⟨fun i ↦ mean (fun r ↦ v r i) x,
    fun i ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (x.2.1 r) ((v r).2.1 i), by
      simp only [mean]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuous_finsetSum _ fun r _ ↦
      ((continuous_apply r).comp continuous_subtype_val).mul continuous_const

/-- The average at the image of a point under an affine map. -/
theorem mean_affine (f : α → ℝ) (v : β → stdSimplex ℝ α) (x : stdSimplex ℝ β) :
    mean f (affine v x) = mean (fun r ↦ mean f (v r)) x := by
  change ∑ i, (∑ r, x r * v r i) * f i = ∑ r, x r * ∑ i, v r i * f i
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- An affine map has the prescribed values at the vertices. -/
theorem affine_point (v : β → stdSimplex ℝ α) (b : β) : affine v (point b) = v b :=
  eq_of_mean fun f ↦ by rw [mean_affine, mean_point]

/-- The affine map which fixes the vertices is the identity. -/
theorem affine_points (x : stdSimplex ℝ α) : affine point x = x :=
  eq_of_mean fun f ↦ by simp only [mean_affine, mean_point]

/-- Affine maps preserve middles. -/
theorem affine_middle (v : β → stdSimplex ℝ α) (x y : stdSimplex ℝ β) :
    affine v (middle x y) = middle (affine v x) (affine v y) :=
  eq_of_mean fun f ↦ by simp only [mean_affine, mean_middle]

/-- The composite of two affine maps is affine. -/
theorem affine_affine (w : β → stdSimplex ℝ α) (v : γ → stdSimplex ℝ β) (x : stdSimplex ℝ γ) :
    affine w (affine v x) = affine (fun r ↦ affine w (v r)) x :=
  eq_of_mean fun f ↦ by simp only [mean_affine]

/-- Simplicial operators are affine. -/
theorem map_eq_affine (f : β → α) (x : stdSimplex ℝ β) :
    stdSimplex.map f x = affine (fun r ↦ point (f r)) x := by
  classical
  refine Subtype.ext (funext fun i ↦ ?_)
  change FunOnFinite.linearMap ℝ ℝ f x i = ∑ r, x r * (Pi.single (f r) 1 : α → ℝ) i
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Pi.single_apply]
  split_ifs <;> simp_all

end Affine

section Thin

variable {α β γ : Type*} [Fintype α] [Preorder α] [Preorder β] [Preorder γ]

/-- The vertices `v` increase, and they vary by at most `ε`, as far as the averages of the
increasing functions can tell. -/
structure Thin (ε : ℝ) (v : β → stdSimplex ℝ α) : Prop where
  /-- The averages of increasing functions increase. -/
  mono : ∀ f : α → ℝ, Monotone f → Monotone fun r ↦ mean f (v r)
  /-- The averages of increasing functions vary little. -/
  size : ∀ f : α → ℝ, Monotone f → ∀ c, (∀ i j, f i - f j ≤ c) →
    ∀ r s, mean f (v r) - mean f (v s) ≤ ε * c

/-- Sizes multiply under composition. -/
theorem Thin.comp [Fintype β] {δ ε : ℝ} {w : β → stdSimplex ℝ α} {v : γ → stdSimplex ℝ β}
    (hw : Thin δ w) (hv : Thin ε v) : Thin (ε * δ) fun r ↦ affine w (v r) where
  mono f hf := by
    simp only [mean_affine]
    exact hv.mono _ (hw.mono f hf)
  size f hf c hc r s := by
    simp only [mean_affine]
    rw [mul_assoc]
    exact hv.size _ (hw.mono f hf) _ (hw.size f hf c hc) r s

/-- A simplex of small size has every larger size. -/
theorem Thin.of_le {δ ε : ℝ} {v : β → stdSimplex ℝ α} (h : Thin δ v) (hδ : δ ≤ ε) : Thin ε v where
  mono := h.mono
  size f hf c hc r s := by
    obtain ⟨i⟩ : Nonempty α := by
      by_contra hα
      rw [not_nonempty_iff] at hα
      simpa using (v r).2.2
    exact (h.size f hf c hc r s).trans
      (mul_le_mul_of_nonneg_right hδ (by simpa using hc i i))

/-- Vertices that increase vary by at most `1`. -/
theorem Thin.of_mono {v : β → stdSimplex ℝ α}
    (h : ∀ f : α → ℝ, Monotone f → Monotone fun r ↦ mean f (v r)) : Thin 1 v where
  mono := h
  size f _ c hc r s := by
    rw [one_mul]
    exact mean_sub_mean_le hc _ _

/-- Simplicial operators have size `1`. -/
theorem thin_point {f : β → α} (hf : Monotone f) :
    Thin 1 fun r ↦ (point (f r) : stdSimplex ℝ α) :=
  Thin.of_mono fun g hg ↦ by
    simp only [mean_point]
    exact hg.comp hf

/-- A thin affine simplex has small diameter. -/
theorem Thin.dist_le {α : Type*} [Fintype α] [PartialOrder α] {β : Type*} [Fintype β] [Preorder β]
    {ε : ℝ} {v : β → stdSimplex ℝ α} (hv : Thin ε v) (hε : 0 ≤ ε) (x y : stdSimplex ℝ β) :
    dist (affine v x) (affine v y) ≤ 2 * ε := by
  classical
  have key : ∀ f : α → ℝ, Monotone f → (∀ i j, f i - f j ≤ 1) →
      |mean f (affine v x) - mean f (affine v y)| ≤ ε := fun f hf h ↦ by
    have h' := fun r s ↦ (hv.size f hf 1 h r s).trans_eq (mul_one ε)
    rw [mean_affine, mean_affine, abs_sub_le_iff]
    exact ⟨mean_sub_mean_le h' x y, mean_sub_mean_le h' y x⟩
  have hmean : ∀ (i : α) (z : stdSimplex ℝ α), z i =
      mean (fun j ↦ if i ≤ j then 1 else 0) z - mean (fun j ↦ if i < j then 1 else 0) z := by
    intro i z
    rw [mean, mean, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [lt_iff_le_and_ne, hj.symm]
    · simp
  rw [Subtype.dist_eq]
  refine (dist_pi_le_iff (by linarith)).2 fun i ↦ ?_
  change dist (affine v x i) (affine v y i) ≤ _
  have h₁ := key (fun j ↦ if i ≤ j then 1 else 0)
    (fun j k hjk ↦ by
      dsimp only
      split_ifs with h h' h'
      · exact le_rfl
      · exact absurd (h.trans hjk) h'
      · exact zero_le_one
      · exact le_rfl)
    (fun j k ↦ by split_ifs <;> norm_num)
  have h₂ := key (fun j ↦ if i < j then 1 else 0)
    (fun j k hjk ↦ by
      dsimp only
      split_ifs with h h' h'
      · exact le_rfl
      · exact absurd (h.trans_le hjk) h'
      · exact zero_le_one
      · exact le_rfl)
    (fun j k ↦ by split_ifs <;> norm_num)
  rw [hmean i, hmean i (affine v y), Real.dist_eq]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

end Thin

section Comp

variable {X : Type u} [TopologicalSpace X] {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Composition with the affine map which fixes the vertices. -/
theorem comp_points (σ : C(stdSimplex ℝ α, X)) {u : α → stdSimplex ℝ α}
    (e : ∀ r, u r = point r) : σ.comp (affine u) = σ :=
  ContinuousMap.ext fun x ↦ congrArg σ <| by
    rw [funext e, affine_points]

/-- Composition with two affine maps is composition with one. -/
theorem comp_comp (σ : C(stdSimplex ℝ α, X)) {w : β → stdSimplex ℝ α} {v : γ → stdSimplex ℝ β}
    {u : γ → stdSimplex ℝ α} (e : ∀ r, affine w (v r) = u r) :
    (σ.comp (affine w)).comp (affine v) = σ.comp (affine u) :=
  ContinuousMap.ext fun x ↦ congrArg σ <| by
    rw [affine_affine, funext e]

end Comp

section Join

variable {α α' β β' γ : Type*} [Preorder α] [Preorder α'] [Preorder β] [Preorder β'] [Preorder γ]

/-- A map out of an ordered sum. -/
def glue {γ : Type*} (f : α → γ) (g : β → γ) (x : α ⊕ₗ β) : γ :=
  Sum.elim f g (ofLex x)

/-- A map out of an ordered sum is increasing when both parts are and the first lies below the
second. -/
theorem monotone_glue {f : α → γ} {g : β → γ} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ a b, f a ≤ g b) : Monotone (glue f g) := by
  intro x y hxy
  rcases x with a | b <;> rcases y with a' | b'
  · exact hf (Sum.Lex.inl_le_inl_iff.1 hxy)
  · exact h a b'
  · exact (Sum.Lex.not_inr_le_inl hxy).elim
  · exact hg (Sum.Lex.inr_le_inr_iff.1 hxy)

/-- The ordered sum of two maps. -/
def join (f : α → α') (g : β → β') : α ⊕ₗ β → α' ⊕ₗ β' :=
  glue (fun a ↦ Sum.inlₗ (f a)) fun b ↦ Sum.inrₗ (g b)

/-- The ordered sum of two increasing maps is increasing. -/
theorem monotone_join {f : α → α'} {g : β → β'} (hf : Monotone f) (hg : Monotone g) :
    Monotone (join f g) :=
  monotone_glue (fun _ _ h ↦ Sum.Lex.inl_mono (hf h)) (fun _ _ h ↦ Sum.Lex.inr_mono (hg h))
    fun _ _ ↦ Sum.Lex.inl_le_inr _ _

end Join

section Middle

variable {n : ℕ}

/-- The middle between the two copies of a vertex. -/
def mid (r : Fin (n + 1)) : stdSimplex ℝ (Fin (n + 1) ⊕ₗ Fin (n + 1)) :=
  middle (point (Sum.inlₗ r)) (point (Sum.inrₗ r))

/-- The average at the middle between the two copies of a vertex. -/
theorem mean_mid (f : Fin (n + 1) ⊕ₗ Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    mean f (mid r) = (f (Sum.inlₗ r) + f (Sum.inrₗ r)) / 2 := by
  rw [mid, mean_middle, mean_point, mean_point]

/-- The edgewise subdivision halves the size. -/
theorem thin_mid : Thin (1 / 2) (mid (n := n)) where
  mono f hf r s hrs := by
    simp only [mean_mid]
    have h₁ := hf (Sum.Lex.inl_mono hrs)
    have h₂ := hf (Sum.Lex.inr_mono hrs)
    simp only [Function.comp_apply] at h₁ h₂
    linarith
  size f hf c hc r s := by
    simp only [mean_mid]
    rcases le_total r s with h | h
    · have h₁ := hf (Sum.Lex.inl_mono h)
      have h₂ := hf (Sum.Lex.inr_mono h)
      have h₃ := hc (Sum.inlₗ r) (Sum.inlₗ r)
      simp only [Function.comp_apply] at h₁ h₂
      linarith
    · have h₁ := hf (Sum.Lex.inl_le_inr r s)
      have h₂ := hc (Sum.inrₗ r) (Sum.inlₗ s)
      linarith

/-- The vertices on the way from the middle to the second copy. -/
def moving (χ : Fin (n + 1) → Fin 2) (r : Fin (n + 1)) :
    stdSimplex ℝ (Fin (n + 1) ⊕ₗ Fin (n + 1)) :=
  if χ r = 0 then mid r else point (Sum.inrₗ r)

/-- The vertices on the way from the middle to the second copy increase. -/
theorem thin_moving {χ : Fin (n + 1) → Fin 2} (hχ : Monotone χ) : Thin 1 (moving χ) :=
  Thin.of_mono fun f hf r s hrs ↦ by
    have h := hχ hrs
    have h₁ := hf (Sum.Lex.inl_mono hrs)
    have h₂ := hf (Sum.Lex.inr_mono hrs)
    have h₃ := hf (Sum.Lex.inl_le_inr r s)
    simp only [Function.comp_apply] at h₁ h₂
    simp only [moving]
    split_ifs with hr hs hs
    · rw [mean_mid, mean_mid]
      linarith
    · rw [mean_mid, mean_point]
      linarith
    · exact absurd (Fin.le_zero_iff.1 (hs ▸ h)) hr
    · rw [mean_point, mean_point]
      exact h₂

/-- Simplicial operators preserve the middles between the two copies. -/
theorem affine_join_mid {m : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (r : Fin (m + 1)) :
    affine (fun r ↦ point (join θ θ r)) (mid r) = mid (θ r) := by
  rw [mid, affine_middle, affine_point, affine_point]
  rfl

/-- Simplicial operators preserve the way from the middles to the second copy. -/
theorem affine_join_moving {m : ℕ} (χ : Fin (n + 1) → Fin 2) (θ : Fin (m + 1) → Fin (n + 1))
    (r : Fin (m + 1)) :
    affine (fun r ↦ point (join θ θ r)) (moving (fun i ↦ χ (θ i)) r) = moving χ (θ r) := by
  simp only [moving]
  split_ifs
  · exact affine_join_mid θ r
  · exact affine_point _ _

end Middle

section Cell

variable {X : Type u} [TopologicalSpace X] (𝒰 : Set (Set X))

/-- The thin affine simplices of size `ε` in a singular simplex are small. -/
def Near {α : Type} [Fintype α] [Preorder α] (ε : ℝ) (σ : C(stdSimplex ℝ α, X)) : Prop :=
  ∀ (n : ℕ) (v : Fin (n + 1) → stdSimplex ℝ α), Thin ε v → ∃ V ∈ 𝒰, ∀ x, σ (affine v x) ∈ V

/-- The singular simplices with vertices `α` whose thin affine simplices of size `ε` are small. -/
def Cell (ε : ℝ) (α : Type) [Fintype α] [Preorder α] : Type u :=
  {σ : C(stdSimplex ℝ α, X) // Near 𝒰 ε σ}

variable {𝒰} {α β : Type} [Fintype α] [Fintype β] [Preorder α] [Preorder β] {δ ε ε' : ℝ}

/-- Composition with a thin affine map. -/
def Cell.comp (w : β → stdSimplex ℝ α) (hw : Thin δ w) (h : ε' * δ ≤ ε) (σ : Cell 𝒰 ε α) :
    Cell 𝒰 ε' β :=
  ⟨σ.1.comp (affine w), fun n v hv ↦ by
    obtain ⟨V, hV, hσ⟩ := σ.2 n _ ((hw.comp hv).of_le h)
    refine ⟨V, hV, fun x ↦ ?_⟩
    rw [ContinuousMap.comp_apply, affine_affine]
    exact hσ x⟩

end Cell

section Simplicial

variable {X : Type u} [TopologicalSpace X] (𝒰 : Set (Set X)) (ε : ℝ)

/-- The singular simplices whose thin affine simplices of size `ε` are small. -/
def cells : SSet.{u} where
  obj m := Cell 𝒰 ε (Fin (m.unop.len + 1))
  map θ := ↾Cell.comp (fun r ↦ point (θ.unop r)) (thin_point θ.unop.toOrderHom.monotone)
    (mul_one ε).le
  map_id m := by
    ext σ
    exact Subtype.ext (comp_points σ.1 fun r ↦ rfl)
  map_comp θ φ := by
    ext σ
    refine Subtype.ext (comp_comp σ.1 fun r ↦ ?_).symm
    exact affine_point _ _

/-- The bisimplicial set of the cells on ordered sums. -/
def rows : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj k :=
    { obj a := Cell 𝒰 ε (Fin (a.unop.len + 1) ⊕ₗ Fin (k.unop.len + 1))
      map θ := ↾Cell.comp (fun r ↦ point (join θ.unop id r))
        (thin_point (monotone_join θ.unop.toOrderHom.monotone monotone_id)) (mul_one ε).le
      map_id a := by
        ext σ
        refine Subtype.ext (comp_points σ.1 fun r ↦ ?_)
        rcases r with r | r <;> rfl
      map_comp θ φ := by
        ext σ
        refine Subtype.ext (comp_comp σ.1 fun r ↦ ?_).symm
        rw [affine_point]
        rcases r with r | r <;> rfl }
  map φ :=
    { app a := ↾Cell.comp (fun r ↦ point (join id φ.unop r))
        (thin_point (monotone_join monotone_id φ.unop.toOrderHom.monotone)) (mul_one ε).le
      naturality a b θ := by
        ext σ
        refine Subtype.ext ((comp_comp (u := fun r ↦ point (join θ.unop φ.unop r)) σ.1
          fun r ↦ ?_).trans (comp_comp σ.1 fun r ↦ ?_).symm)
        all_goals
          rw [affine_point]
          rcases r with r | r <;> rfl }
  map_id k := by
    ext a σ
    refine Subtype.ext (comp_points σ.1 fun r ↦ ?_)
    rcases r with r | r <;> rfl
  map_comp θ φ := by
    ext a σ
    refine Subtype.ext (comp_comp σ.1 fun r ↦ ?_).symm
    rw [affine_point]
    rcases r with r | r <;> rfl

/-- Restriction to the second summand. -/
def toCells : rows 𝒰 ε ⟶ cells 𝒰 ε ⋙ Functor.const _ where
  app k :=
    { app a := ↾Cell.comp (fun r ↦ point (Sum.inrₗ r)) (thin_point Sum.Lex.inr_mono) (mul_one ε).le
      naturality a b θ := by
        ext σ
        refine Subtype.ext (comp_comp σ.1 fun r ↦ ?_)
        exact affine_point _ _ }
  naturality k l φ := by
    ext a σ
    refine Subtype.ext ((comp_comp (u := fun r ↦ point (Sum.inrₗ (φ.unop r))) σ.1
      fun r ↦ ?_).trans (comp_comp σ.1 fun r ↦ ?_).symm)
    · exact affine_point _ _
    · exact affine_point _ _

/-- The map which sends the first summand to the first vertex of the second one is increasing. -/
theorem monotone_collapse (n : ℕ) {α : Type} [Preorder α] :
    Monotone (glue (fun _ ↦ 0) id : α ⊕ₗ Fin (n + 1) → Fin (n + 1)) :=
  monotone_glue monotone_const monotone_id fun _ b ↦ Fin.zero_le b

/-- The section of the restriction to the second summand. -/
def fromCell (k : SimplexCategoryᵒᵖ) :
    (cells 𝒰 ε ⋙ Functor.const _).obj k ⟶ (rows 𝒰 ε).obj k where
  app a := ↾Cell.comp (fun r ↦ point (glue (fun _ ↦ 0) id r)) (thin_point (monotone_collapse _))
    (mul_one ε).le
  naturality a b θ := by
    ext σ
    refine Subtype.ext (comp_comp σ.1 fun r ↦ ?_).symm
    rw [affine_point]
    rcases r with r | r <;> rfl

/-- The map of ordered sums which moves the first summand to the first vertex of the second one,
from a given time on. -/
def slide {n m : ℕ} (χ : Fin (n + 1) → Fin 2) :
    Fin (n + 1) ⊕ₗ Fin (m + 1) → Fin (n + 1) ⊕ₗ Fin (m + 1) :=
  glue (fun i ↦ if χ i = 0 then Sum.inlₗ i else Sum.inrₗ 0) fun j ↦ Sum.inrₗ j

/-- Moving the first summand into the second one is increasing at each time. -/
theorem monotone_slide {n m : ℕ} {χ : Fin (n + 1) → Fin 2} (hχ : Monotone χ) :
    Monotone (slide (m := m) χ) := by
  refine monotone_glue (fun i j hij ↦ ?_) Sum.Lex.inr_mono fun i j ↦ ?_
  · have := hχ hij
    split_ifs with hi hj hj
    · exact Sum.Lex.inl_mono hij
    · exact Sum.Lex.inl_le_inr _ _
    · exact absurd (Fin.le_zero_iff.1 (hj ▸ this)) hi
    · exact le_rfl
  · split_ifs
    · exact Sum.Lex.inl_le_inr _ _
    · exact Sum.Lex.inr_mono (Fin.zero_le j)

/-- Moving the first summand commutes with simplicial operators. -/
theorem join_slide {n n' m : ℕ} (χ : Fin (n + 1) → Fin 2) (θ : Fin (n' + 1) → Fin (n + 1))
    (r : Fin (n' + 1) ⊕ₗ Fin (m + 1)) :
    join θ id (slide (fun i ↦ χ (θ i)) r) = slide χ (join θ id r) := by
  rcases r with r | r
  · change join θ id (if χ (θ r) = 0 then Sum.inlₗ r else Sum.inrₗ 0) =
      if χ (θ r) = 0 then Sum.inlₗ (θ r) else Sum.inrₗ 0
    split_ifs <;> rfl
  · rfl

/-- The contraction of the first summand. -/
def contraction (k : SimplexCategoryᵒᵖ) : (rows 𝒰 ε).obj k ⊗ Δ[1] ⟶ (rows 𝒰 ε).obj k where
  app a := ↾fun z ↦ Cell.comp (fun r ↦ point (slide (SSet.stdSimplex.asOrderHom z.2) r))
    (thin_point (monotone_slide (SSet.stdSimplex.asOrderHom z.2).monotone)) (mul_one ε).le z.1
  naturality a b θ := by
    ext ⟨σ, t⟩
    refine Subtype.ext ?_
    change ((Subtype.val σ).comp (affine fun r ↦ point (join θ.unop id r))).comp
      (affine fun r ↦ point (slide (fun i ↦ SSet.stdSimplex.asOrderHom t (θ.unop i)) r)) =
        ((Subtype.val σ).comp (affine fun r ↦ point (slide (SSet.stdSimplex.asOrderHom t) r))).comp
          (affine fun r ↦ point (join θ.unop id r))
    rw [comp_comp _ fun r ↦ affine_point _ _, comp_comp _ fun r ↦ affine_point _ _]
    simp only [join_slide]

/-- The bisimplicial set of the cells on ordered sums is equivalent to the cells in each degree. -/
theorem isWeakEquivalence_toCells_app (k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((toCells 𝒰 ε).app k) := by
  refine isWeakEquivalence_of_homotopyInverse _ (fromCell 𝒰 ε k)
    (HomotopyClass.mk_eq_of_homotopy ?_).symm (congrArg _ ?_)
  · exact
      { h := contraction 𝒰 ε k
        h₀ := by
          ext a σ
          refine Subtype.ext (comp_points σ.1 fun r ↦ ?_)
          rcases r with r | r <;> rfl
        h₁ := by
          ext a σ
          refine Subtype.ext (comp_comp (u := fun r ↦ point (slide (fun _ ↦ 1) r)) σ.1
            fun r ↦ ?_).symm
          refine (affine_point _ _).trans (congrArg point ?_)
          rcases r with r | r <;> rfl
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  · ext a σ
    refine Subtype.ext ((comp_comp (u := point) σ.1 fun r ↦ ?_).trans
      (comp_points σ.1 fun r ↦ rfl))
    exact affine_point _ _

/-- The edgewise subdivision of the cells: the cells on two copies of the vertices. -/
abbrev subdivision : SSet.{u} :=
  CobordismProgram.Bisimplicial.diag.obj (rows 𝒰 ε)

/-- The diagonal of a bisimplicial set which is constant in one direction. -/
def diagConst (A : SSet.{u}) :
    CobordismProgram.Bisimplicial.diag.obj (A ⋙ Functor.const _) ≅ A :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- Restriction of the cells of the subdivision to the second copy of the vertices. -/
def secondHalf : subdivision 𝒰 ε ⟶ cells 𝒰 ε :=
  CobordismProgram.Bisimplicial.diag.map (toCells 𝒰 ε) ≫ (diagConst _).hom

/-- Edgewise subdivision does not change the homotopy type. -/
theorem isWeakEquivalence_secondHalf : IsWeakEquivalence (secondHalf 𝒰 ε) :=
  (CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map _
    (isWeakEquivalence_toCells_app 𝒰 ε)).comp (isWeakEquivalence_of_isIso _)

/-- Simplicial operators act on both copies of the vertices. -/
theorem subdivision_map {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) (σ : (subdivision 𝒰 ε).obj a) :
    ((subdivision 𝒰 ε).map θ σ).1 =
      (Subtype.val σ).comp (affine fun r ↦ point (join θ.unop θ.unop r)) := by
  refine comp_comp (Subtype.val σ) fun r ↦ ?_
  refine (affine_point _ _).trans (congrArg point ?_)
  rcases r with r | r <;> rfl

variable {ε} {ε' : ℝ}

/-- The cells of the subdivision as smaller cells. -/
def fold (h : ε' * (1 / 2) ≤ ε) : subdivision 𝒰 ε ⟶ cells 𝒰 ε' where
  app m := ↾Cell.comp mid thin_mid h
  naturality a b θ := by
    ext σ
    refine Subtype.ext ?_
    change ((subdivision 𝒰 ε).map θ σ).1.comp (affine mid) =
      ((Subtype.val σ).comp (affine mid)).comp (affine fun r ↦ point (θ.unop r))
    rw [subdivision_map, comp_comp _ (affine_join_mid _), comp_comp _ fun r ↦ affine_point _ _]

variable (ε) in
/-- The cells of the subdivision move to their second half. -/
def move : subdivision 𝒰 ε ⊗ Δ[1] ⟶ cells 𝒰 ε where
  app m := ↾fun z ↦ Cell.comp (moving (SSet.stdSimplex.asOrderHom z.2))
    (thin_moving (SSet.stdSimplex.asOrderHom z.2).monotone) (mul_one ε).le z.1
  naturality a b θ := by
    ext ⟨σ, t⟩
    refine Subtype.ext ?_
    change ((subdivision 𝒰 ε).map θ σ).1.comp
      (affine (moving fun i ↦ SSet.stdSimplex.asOrderHom t (θ.unop i))) =
        ((Subtype.val σ).comp (affine (moving (SSet.stdSimplex.asOrderHom t)))).comp
          (affine fun r ↦ point (θ.unop r))
    rw [subdivision_map]
    exact (comp_comp _ (affine_join_moving _ _)).trans (comp_comp _ fun r ↦ affine_point _ _).symm

/-- The map from the subdivision to the cells which cuts a cell in the middle is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_fold (h : ε * (1 / 2) ≤ ε) : IsWeakEquivalence (fold 𝒰 h) :=
  (isWeakEquivalence_secondHalf 𝒰 ε).of_homotopyClass_eq <| Eq.symm <|
    HomotopyClass.mk_eq_of_homotopy
      { h := move 𝒰 ε
        h₀ := rfl
        h₁ := rfl
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }

/-- The inclusion of cells into more cells. -/
def widen (h : ε' ≤ ε) : cells 𝒰 ε ⟶ cells 𝒰 ε' where
  app _ := ↾fun σ ↦ ⟨σ.1, fun n v hv ↦ σ.2 n v (hv.of_le h)⟩
  naturality _ _ _ := rfl

/-- The inclusion of cells into more cells, on ordered sums. -/
def widenRows (h : ε' ≤ ε) : rows 𝒰 ε ⟶ rows 𝒰 ε' where
  app _ :=
    { app _ := ↾fun σ ↦ ⟨σ.1, fun n v hv ↦ σ.2 n v (hv.of_le h)⟩
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- Halving the size gives more cells, but the same homotopy type: the subdivision maps the new
cells back to the old ones. -/
theorem isWeakEquivalence_widen (hε : 0 ≤ ε) :
    IsWeakEquivalence (widen 𝒰 (half_le_self hε)) := by
  have h₁ := isWeakEquivalence_fold 𝒰 (ε := ε) (by linarith)
  have h₂ := isWeakEquivalence_fold 𝒰 (ε := ε / 2) (by linarith)
  let g : subdivision 𝒰 (ε / 2) ⟶ cells 𝒰 ε := fold 𝒰 (by linarith)
  intro W _
  have e₁ : fold 𝒰 (ε := ε) (ε' := ε) (by linarith) =
      CobordismProgram.Bisimplicial.diag.map (widenRows 𝒰 (half_le_self hε)) ≫ g := rfl
  have e₂ : fold 𝒰 (ε := ε / 2) (ε' := ε / 2) (by linarith) = g ≫ widen 𝒰 (half_le_self hε) := rfl
  have h₁ := h₁ W
  have h₂ := h₂ W
  rw [e₁, HomotopyClass.precomp_comp] at h₁
  rw [e₂, HomotopyClass.precomp_comp] at h₂
  exact (Function.Bijective.of_comp_iff' ⟨h₁.1.of_comp, h₂.2.of_comp⟩ _).1 h₂

end Simplicial

section Exhaustion

variable (X : TopCat.{u}) (𝒰 : Set (Set X))

/-- The cells of size `ε` as a subcomplex of the singular simplicial set. -/
def near (ε : ℝ) : (TopCat.toSSet.obj X).Subcomplex where
  obj m := {σ | Near 𝒰 ε (TopCat.toSSetObjEquiv X m σ)}
  map := by
    intro m m' θ σ hσ
    have h := ((cells 𝒰 ε).map θ ⟨_, hσ⟩).2
    have e : TopCat.toSSetObjEquiv X m' ((TopCat.toSSet.obj X).map θ σ) =
        ((cells 𝒰 ε).map θ ⟨_, hσ⟩).1 :=
      ContinuousMap.ext fun x ↦ congrArg (TopCat.toSSetObjEquiv X m σ) (map_eq_affine θ.unop x)
    change Near 𝒰 ε _
    rw [e]
    exact h

/-- The cells of size `ε` form this subcomplex. -/
def nearIso (ε : ℝ) : cells 𝒰 ε ≅ (near X 𝒰 ε : SSet.{u}) :=
  NatIso.ofComponents (fun m ↦ Equiv.toIso
    { toFun σ := ⟨(TopCat.toSSetObjEquiv X m).symm σ.1, by
        change Near 𝒰 ε _
        rw [Equiv.apply_symm_apply]
        exact σ.2⟩
      invFun σ := ⟨TopCat.toSSetObjEquiv X m σ.1, σ.2⟩
      left_inv σ := Subtype.ext (Equiv.apply_symm_apply _ _)
      right_inv σ := Subtype.ext (Equiv.symm_apply_apply _ _) }) fun {m m'} θ ↦ by
    ext σ
    refine Subtype.ext ((TopCat.toSSetObjEquiv X m').injective ?_)
    refine (Equiv.apply_symm_apply _ _).trans ?_
    refine ContinuousMap.ext fun x ↦ ?_
    refine (congrArg (σ : Cell 𝒰 ε _).1 (map_eq_affine θ.unop x)).symm.trans ?_
    exact (DFunLike.congr_fun (Equiv.apply_symm_apply (TopCat.toSSetObjEquiv X m) σ.1) _).symm

/-- The cells of size `1` are the small simplices. -/
theorem near_one : near X 𝒰 1 = smallSubcomplex X 𝒰 := by
  ext m σ
  constructor
  · intro h
    obtain ⟨V, hV, hσ⟩ := h _ point (thin_point monotone_id)
    refine ⟨V, hV, ?_⟩
    rintro _ ⟨x, rfl⟩
    have := hσ x
    rwa [affine_points] at this
  · rintro ⟨V, hV, hσ⟩ n v hv
    exact ⟨V, hV, fun x ↦ hσ ⟨_, rfl⟩⟩

/-- Each singular simplex is a cell of some size. -/
theorem exists_mem_near (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) (m : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj m) : ∃ n : ℕ, σ ∈ (near X 𝒰 ((1 / 2) ^ n)).obj m := by
  let s := TopCat.toSSetObjEquiv X m σ
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric
    (s := (Set.univ : Set (stdSimplex ℝ (Fin (m.unop.len + 1))))) isCompact_univ
    (c := fun V : 𝒰 ↦ s ⁻¹' interior V.1) (fun V ↦ isOpen_interior.preimage s.continuous)
    (fun x _ ↦ by
      have : s x ∈ ⋃ V ∈ 𝒰, interior V := h𝒰 ▸ Set.mem_univ _
      simpa using this)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n, fun k v hv ↦ ?_⟩
  obtain ⟨V, hV⟩ := h (affine v (point 0)) (Set.mem_univ _)
  refine ⟨V.1, V.2, fun x ↦ interior_subset (hV ?_)⟩
  have := hv.dist_le (by positivity) x (point 0)
  exact Metric.mem_ball.2 (this.trans_lt (by linarith))

/-- The inclusion of the cells of one size into those of half that size is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_homOfLE_near {ε ε' : ℝ} (hε : 0 ≤ ε) (e : ε' = ε / 2)
    (h : near X 𝒰 ε ≤ near X 𝒰 ε') : IsWeakEquivalence (SSet.Subcomplex.homOfLE h) := by
  subst e
  have := ((isWeakEquivalence_of_isIso (nearIso X 𝒰 ε).inv).comp
    (isWeakEquivalence_widen 𝒰 hε)).comp (isWeakEquivalence_of_isIso (nearIso X 𝒰 (ε / 2)).hom)
  convert this using 1
  ext m σ
  exact Subtype.ext (Equiv.symm_apply_apply (TopCat.toSSetObjEquiv X m) _).symm

/-- **The theorem on small simplices.**  Let `𝒰` be a family of subsets of a space `X` whose
interiors cover `X`.  The inclusion of the singular simplices with image in a member of `𝒰` into
all singular simplices is a weak homotopy equivalence. -/
theorem isWeakEquivalence_smallSubcomplex_ι (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) :
    IsWeakEquivalence (smallSubcomplex X 𝒰).ι := by
  have hle : ∀ n : ℕ, near X 𝒰 ((1 / 2) ^ n) ≤ near X 𝒰 ((1 / 2) ^ (n + 1)) :=
    fun n m σ hσ k v hv ↦ hσ k v (hv.of_le (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      n.le_succ))
  have h := CobordismProgram.Bisimplicial.isWeakEquivalence_ι_of_chain _ hle
    (exists_mem_near X 𝒰 h𝒰) fun n ↦
      isWeakEquivalence_homOfLE_near X 𝒰 (by positivity) (by ring) _
  rwa [pow_zero, near_one] at h

end Exhaustion

end FurtherNotions.SmallSingular
