/-
Weighted grids read on some of their circles.
-/
import Canon.Lemmas.Dowlin.WeightedMatrix
import Canon.Lemmas.Grid.EmptyRect
import Canon.Lemmas.Grid.SpinSign

/-!
# The fused grid on some of the circles of a grid

Let some `q` of the `N` vertical and `q` of the horizontal circles of a toroidal grid be given.
The grid states sending the first to the second and taking fixed values elsewhere are the states
of a grid of size `q`, whose cells are the blocks of cells between two successive given circles.
If every block with a point of the fixed part of the states has weight zero, the entries of the
weighted matrix between these states are those of the fused grid, with the products of the
weights of the blocks (`Grid.weightedMatrix_fuse`).  The signs are those of a sign assignment of
the fused grid when they come from the spin signs (`Grid.IsSpinSign.restrict`).

## Main declarations

* `Grid.fuseIndex`, `Grid.fuseWeight`, `Grid.fuseLift`.
* `Grid.weightedMatrix_fuse`.
-/

open Finset

namespace Grid

variable {N q : ℕ} (ι κ : Fin (q + 1) ↪o Fin N)

/-- The given circle that comes last at or before `c`, cyclically. -/
def fuseIndex (c : Fin N) : Fin (q + 1) :=
  if h : (univ.filter fun i => ι i ≤ c).Nonempty then
    (univ.filter fun i => ι i ≤ c).max' h else Fin.last q

/-- At or after the first given circle, the index is the greatest one not after the point. -/
theorem le_iff_le_fuseIndex {c : Fin N} (h : ι 0 ≤ c) (i : Fin (q + 1)) :
    ι i ≤ c ↔ i ≤ fuseIndex ι c := by
  have hne : (univ.filter fun i => ι i ≤ c).Nonempty := ⟨0, by simp [h]⟩
  rw [fuseIndex, dif_pos hne]
  constructor
  · exact fun hi => le_max' _ _ (by simp [hi])
  · intro hi
    have := (mem_filter.1 (max'_mem _ hne)).2
    exact (ι.monotone hi).trans this

/-- Before the first given circle the index is the last one. -/
theorem fuseIndex_of_lt {c : Fin N} (h : c < ι 0) : fuseIndex ι c = Fin.last q := by
  rw [fuseIndex, dif_neg]
  rintro ⟨i, hi⟩
  exact absurd ((ι.monotone (Fin.zero_le i)).trans (mem_filter.1 hi).2) (not_le.2 h)

/-- A given circle has its own index. -/
theorem fuseIndex_apply (i : Fin (q + 1)) : fuseIndex ι (ι i) = i := by
  have h := le_iff_le_fuseIndex ι (ι.monotone (Fin.zero_le i))
  exact le_antisymm (ι.le_iff_le.1 ((h _).2 le_rfl)) ((h i).1 le_rfl)

/-- An arc between two given circles consists of whole blocks. -/
theorem inArc_fuseIndex (a b : Fin (q + 1)) (c : Fin N) :
    InArc (ι a) (ι b) c ↔ InArc a b (fuseIndex ι c) := by
  have hlt : ι b < ι a ↔ b < a := ι.lt_iff_lt
  have hab : ι a = ι b ↔ a = b := ι.injective.eq_iff
  by_cases h : ι 0 ≤ c
  · have ha := le_iff_le_fuseIndex ι h a
    have hb := le_iff_le_fuseIndex ι h b
    simp only [InArc]
    omega
  · have hf := fuseIndex_of_lt ι (not_le.1 h)
    have ha := ι.monotone (Fin.zero_le a)
    have hb := ι.monotone (Fin.zero_le b)
    simp only [InArc, hf, Fin.le_def, Fin.lt_def, Fin.val_last] at *
    omega

/-- An open arc of the grid at a given circle. -/
theorem inOpenArc_fuse (a b i : Fin (q + 1)) :
    InOpenArc (ι a) (ι b) (ι i) ↔ InOpenArc a b i := by
  simp only [InOpenArc, ι.lt_iff_lt]

/-- An open arc of the grid away from the given circles is the arc of the blocks. -/
theorem inOpenArc_iff_inArc_of_notMem {a b : Fin (q + 1)} {c : Fin N} (hc : c ∉ Set.range ι) :
    InOpenArc (ι a) (ι b) c ↔ InArc a b (fuseIndex ι c) := by
  rw [← inArc_fuseIndex]
  have h : c ≠ ι a := fun e => hc ⟨a, e.symm⟩
  simp only [InOpenArc, InArc]
  omega

/-- The weight of a block: the product of the weights of its cells. -/
def fuseWeight {A : Type*} [CommRing A] (w : Fin N × Fin N → A)
    (p : Fin (q + 1) × Fin (q + 1)) : A :=
  ∏ z ∈ univ.filter (fun z : Fin N × Fin N => fuseIndex ι z.1 = p.1 ∧ fuseIndex κ z.2 = p.2), w z

/-- The state that is `x` on the given circles and `y₀` elsewhere. -/
def fuseLift (y₀ : Equiv.Perm (Fin N)) (x : Equiv.Perm (Fin (q + 1))) : Equiv.Perm (Fin N) :=
  y₀ * x.viaFintypeEmbedding ι.toEmbedding

variable {ι κ} {y₀ : Equiv.Perm (Fin N)}

/-- The lifted state on a given circle. -/
theorem fuseLift_apply (hy : ∀ i, y₀ (ι i) = κ i) (x : Equiv.Perm (Fin (q + 1)))
    (i : Fin (q + 1)) : fuseLift ι y₀ x (ι i) = κ (x i) := by
  rw [fuseLift, Equiv.Perm.mul_apply, ← RelEmbedding.coe_toEmbedding,
    Equiv.Perm.viaFintypeEmbedding_apply_image, RelEmbedding.coe_toEmbedding, hy]

/-- The lifted state elsewhere. -/
theorem fuseLift_of_notMem (x : Equiv.Perm (Fin (q + 1))) {c : Fin N} (hc : c ∉ Set.range ι) :
    fuseLift ι y₀ x c = y₀ c := by
  rw [fuseLift, Equiv.Perm.mul_apply,
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by simpa using hc)]

/-- A value of a lifted state off the given circles is off the given ones. -/
theorem fuseLift_notMem_range (hy : ∀ i, y₀ (ι i) = κ i) {c : Fin N} (hc : c ∉ Set.range ι) :
    y₀ c ∉ Set.range κ := by
  rintro ⟨i, hi⟩
  exact hc ⟨i, y₀.injective ((hy i).trans hi)⟩

/-- Lifting commutes with exchanging two points. -/
theorem fuseLift_mul_swap (hy : ∀ i, y₀ (ι i) = κ i) (x : Equiv.Perm (Fin (q + 1)))
    (a b : Fin (q + 1)) :
    fuseLift ι y₀ (x * Equiv.swap a b) = fuseLift ι y₀ x * Equiv.swap (ι a) (ι b) := by
  refine Equiv.ext fun c => ?_
  by_cases hc : c ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hc
    rw [fuseLift_apply hy, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      ← ι.injective.map_swap, fuseLift_apply hy]
  · rw [fuseLift_of_notMem _ hc, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (fun h => hc ⟨a, h.symm⟩) (fun h => hc ⟨b, h.symm⟩),
      fuseLift_of_notMem _ hc]

/-- Different states have different lifts. -/
theorem fuseLift_injective (hy : ∀ i, y₀ (ι i) = κ i) :
    Function.Injective (fuseLift ι y₀) := fun x x' h => Equiv.ext fun i => κ.injective (by
  rw [← fuseLift_apply hy x i, ← fuseLift_apply hy x' i, h])

/-- The four rules of the spin signs. -/
structure IsSpinSign {n : ℕ} (s : Equiv.Perm (Fin n) → Fin n → Fin n → ℤˣ) : Prop where
  /-- A vertical annulus. -/
  same : ∀ (x : Equiv.Perm (Fin n)) (a b : Fin n), a ≠ b →
    s x a b * s (x * Equiv.swap a b) a b = -1
  /-- A horizontal annulus. -/
  opposite : ∀ (x : Equiv.Perm (Fin n)) (a b : Fin n), a ≠ b →
    s x a b * s (x * Equiv.swap a b) b a = 1
  /-- Two disjoint pairs. -/
  disjoint : ∀ (x : Equiv.Perm (Fin n)) (a b c d : Fin n), a ≠ b → c ≠ d → a ≠ c → a ≠ d →
    b ≠ c → b ≠ d →
    s x a b * s (x * Equiv.swap a b) c d = -(s x c d * s (x * Equiv.swap c d) a b)
  /-- The two readings of a hexagon. -/
  hexagon : ∀ (x : Equiv.Perm (Fin n)) (a b c d a' b' c' d' : Fin n), a ≠ b → c ≠ d → a' ≠ b' →
    c' ≠ d' → Equiv.swap a b * Equiv.swap c d = Equiv.swap a' b' * Equiv.swap c' d' →
    b = c ∨ a = d → a' = c' ∨ b' = d' →
    s x a b * s (x * Equiv.swap a b) c d = -(s x a' b' * s (x * Equiv.swap a' b') c' d')

/-- Spin signs exist. -/
theorem exists_isSpinSign (n : ℕ) :
    ∃ s : Equiv.Perm (Fin n) → Fin n → Fin n → ℤˣ, IsSpinSign s := by
  obtain ⟨s, h1, h2, h3, h4⟩ := exists_spinSign n
  exact ⟨s, h1, h2, h3, h4⟩

/-- Spin signs restrict to the given circles. -/
theorem IsSpinSign.restrict {s : Equiv.Perm (Fin N) → Fin N → Fin N → ℤˣ} (hs : IsSpinSign s)
    (hy : ∀ i, y₀ (ι i) = κ i) :
    IsSpinSign fun x a b => s (fuseLift ι y₀ x) (ι a) (ι b) where
  same x a b h := by
    rw [fuseLift_mul_swap hy]
    exact hs.same _ _ _ (ι.injective.ne h)
  opposite x a b h := by
    rw [fuseLift_mul_swap hy]
    exact hs.opposite _ _ _ (ι.injective.ne h)
  disjoint x a b c d h₁ h₂ h₃ h₄ h₅ h₆ := by
    rw [fuseLift_mul_swap hy, fuseLift_mul_swap hy]
    exact hs.disjoint _ _ _ _ _ (ι.injective.ne h₁) (ι.injective.ne h₂) (ι.injective.ne h₃)
      (ι.injective.ne h₄) (ι.injective.ne h₅) (ι.injective.ne h₆)
  hexagon x a b c d a' b' c' d' h₁ h₂ h₃ h₄ h hht hss := by
    rw [fuseLift_mul_swap hy, fuseLift_mul_swap hy]
    refine hs.hexagon _ _ _ _ _ _ _ _ _ (ι.injective.ne h₁) (ι.injective.ne h₂)
      (ι.injective.ne h₃) (ι.injective.ne h₄) ?_ (hht.imp (congrArg ι) (congrArg ι))
      (hss.imp (congrArg ι) (congrArg ι))
    refine mul_left_cancel (a := fuseLift ι y₀ 1) ?_
    simp only [← mul_assoc, ← fuseLift_mul_swap hy]
    rw [mul_assoc, h, ← mul_assoc]

/-- Spin signs give a sign assignment. -/
theorem IsSpinSign.exists_signAssignment {n : ℕ} {s : Equiv.Perm (Fin n) → Fin n → Fin n → ℤˣ}
    (hs : IsSpinSign s) :
    ∃ T : SignAssignment n, ∀ r : EmptyRectB n, T.sign r = s r.src r.rect.left r.rect.right :=
  exists_signAssignment_of_spinSign s hs.same hs.opposite hs.disjoint hs.hexagon

/-- The weight of a rectangle between given circles is that of the blocks. -/
theorem cellWeight_fuse {A : Type*} [CommRing A] (w : Fin N × Fin N → A) (a b u v : Fin (q + 1)) :
    cellWeight w (fun p => if InArc (ι a) (ι b) p.1 ∧ InArc (κ u) (κ v) p.2 then 1 else 0) =
      cellWeight (fuseWeight ι κ w)
        (fun p => if InArc a b p.1 ∧ InArc u v p.2 then 1 else 0) := by
  classical
  rw [cellWeight, cellWeight,
    ← prod_fiberwise univ (fun z => (fuseIndex ι z.1, fuseIndex κ z.2)) _]
  refine prod_congr rfl fun p _ => ?_
  rw [fuseWeight, ← prod_pow]
  refine prod_congr (filter_congr fun z _ => by simp [Prod.ext_iff]) fun z hz => ?_
  obtain ⟨h1, h2⟩ := (mem_filter.1 hz).2
  simp only [inArc_fuseIndex, h1, h2]

open scoped Classical in
/-- An entry of the weighted matrix, by columns. -/
theorem weightedMatrix_apply_cols {n : ℕ} {A : Type*} [CommRing A] (S : SignAssignment n)
    {s : Equiv.Perm (Fin n) → Fin n → Fin n → ℤˣ}
    (hS : ∀ r : EmptyRectB n, S.sign r = s r.src r.rect.left r.rect.right)
    (w : Fin n × Fin n → A) (x y : Equiv.Perm (Fin n)) :
    weightedMatrix S w x y = ∑ a, ∑ b,
      if a ≠ b ∧ EmptyAt x a b ∧ x * Equiv.swap a b = y then
        (s x a b : ℤ) • cellWeight w
          (fun p => if InArc a b p.1 ∧ InArc (x a) (x b) p.2 then 1 else 0) else 0 := by
  classical
  rw [weightedMatrix, rectMatrix_apply, ← Fintype.sum_prod_type', ← sum_filter, ← sum_filter]
  refine sum_bij' (fun r _ => (r.rect.left, r.rect.right))
    (fun p hp => EmptyRectB.ofCols x p.1 p.2 (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2.1)
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr₁, hr₂⟩ := mem_filter.1 hr
    obtain rfl := (mem_filter.1 hr₁).2
    exact mem_filter.2 ⟨mem_univ _, r.rect.left_ne_right, r.emptyAt, r.tgt_eq ▸ hr₂⟩
  · intro p hp
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, (mem_filter.1 hp).2.2.2⟩
  · intro r hr
    obtain rfl := (mem_filter.1 (mem_filter.1 hr).1).2
    exact r.ofCols_eq
  · intro p hp
    rfl
  · intro r hr
    obtain rfl := (mem_filter.1 (mem_filter.1 hr).1).2
    rw [hS]
    congr 2
    funext p
    rw [RectB.chain, r.bottom_eq, r.top_eq]

/-- **The fused grid.**  Between lifted states the weighted matrix is that of the fused grid. -/
theorem weightedMatrix_fuse {A : Type*} [CommRing A] (hy : ∀ i, y₀ (ι i) = κ i)
    (w : Fin N × Fin N → A)
    (hw : ∀ c ∉ Set.range ι, fuseWeight ι κ w (fuseIndex ι c, fuseIndex κ (y₀ c)) = 0)
    {s : Equiv.Perm (Fin N) → Fin N → Fin N → ℤˣ} (S : SignAssignment N)
    (hS : ∀ r : EmptyRectB N, S.sign r = s r.src r.rect.left r.rect.right)
    (T : SignAssignment (q + 1))
    (hT : ∀ r : EmptyRectB (q + 1),
      T.sign r = s (fuseLift ι y₀ r.src) (ι r.rect.left) (ι r.rect.right))
    (x x' : Equiv.Perm (Fin (q + 1))) :
    weightedMatrix S w (fuseLift ι y₀ x) (fuseLift ι y₀ x') =
      weightedMatrix T (fuseWeight ι κ w) x x' := by
  classical
  rw [weightedMatrix_apply_cols S hS,
    weightedMatrix_apply_cols T (s := fun z a b => s (fuseLift ι y₀ z) (ι a) (ι b)) hT]
  have hcol : ∀ c, c ∉ Set.range ι → ∀ b, c ≠ b →
      ¬ fuseLift ι y₀ x * Equiv.swap c b = fuseLift ι y₀ x' := by
    intro c hc b hb h
    have h' := DFunLike.congr_fun h c
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, fuseLift_of_notMem _ hc,
      ← fuseLift_of_notMem x hc] at h'
    exact hb ((fuseLift ι y₀ x).injective h').symm
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine ((Finset.sum_subset (subset_univ ((univ : Finset (Fin (q + 1) × Fin (q + 1))).map
    (ι.toEmbedding.prodMap ι.toEmbedding))) ?_).symm.trans ?_)
  · rintro ⟨c, b⟩ - hcb
    rw [if_neg]
    rintro ⟨hne, -, h⟩
    by_cases hc : c ∈ Set.range ι
    · have hb : b ∉ Set.range ι := by
        rintro ⟨j, rfl⟩
        obtain ⟨i, rfl⟩ := hc
        exact hcb (mem_map.2 ⟨(i, j), mem_univ _, rfl⟩)
      exact hcol b hb c (Ne.symm hne) (by rwa [Equiv.swap_comm])
    · exact hcol c hc b hne h
  rw [sum_map]
  refine sum_congr rfl fun ⟨a, b⟩ _ => ?_
  show (if ι a ≠ ι b ∧ _ ∧ _ then _ else _) = _
  simp only [RelEmbedding.coe_toEmbedding, Function.Embedding.coe_prodMap, Prod.map_apply,
    fuseLift_apply hy]
  rw [cellWeight_fuse]
  simp only [← fuseLift_mul_swap hy, (fuseLift_injective hy).eq_iff, ι.injective.ne_iff]
  by_cases hab : a ≠ b ∧ x * Equiv.swap a b = x'
  · obtain ⟨hab, hx⟩ := hab
    simp only [hab, hx, and_true, true_and, ne_eq, not_false_eq_true]
    by_cases he : EmptyAt x a b
    · rw [if_pos he]
      by_cases he' : EmptyAt (fuseLift ι y₀ x) (ι a) (ι b)
      · rw [if_pos he']
      · rw [if_neg he']
        simp only [EmptyAt, not_forall, not_not, exists_prop] at he'
        obtain ⟨c, hc₁, hc₂⟩ := he'
        have hc : c ∉ Set.range ι := by
          rintro ⟨i, rfl⟩
          rw [fuseLift_apply hy, fuseLift_apply hy, fuseLift_apply hy, inOpenArc_fuse] at hc₂
          exact he i ((inOpenArc_fuse ι a b i).1 hc₁) hc₂
        rw [fuseLift_apply hy, fuseLift_apply hy, fuseLift_of_notMem _ hc,
          inOpenArc_iff_inArc_of_notMem κ (fuseLift_notMem_range hy hc)] at hc₂
        rw [cellWeight, prod_eq_zero (mem_univ (fuseIndex ι c, fuseIndex κ (y₀ c)))]
        · simp
        · rw [hw c hc, if_pos ⟨(inOpenArc_iff_inArc_of_notMem ι hc).1 hc₁, hc₂⟩]
          simp
    · rw [if_neg he, if_neg]
      intro he'
      refine he fun i hi hi' => he' (ι i) ((inOpenArc_fuse ι a b i).2 hi) ?_
      rw [fuseLift_apply hy, fuseLift_apply hy, fuseLift_apply hy, inOpenArc_fuse]
      exact hi'
  · rw [if_neg fun h => hab ⟨h.1, h.2.2⟩, if_neg fun h => hab ⟨h.1, h.2.2⟩]

end Grid
