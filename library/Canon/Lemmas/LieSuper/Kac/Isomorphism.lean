/-
The isomorphism theorem for Chevalley generators of simple Lie superalgebras.
-/
import Canon.Lemmas.LieSuper.Kac.Defs
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# The isomorphism theorem for Chevalley generators

Two simple Lie superalgebras over a field of characteristic zero that have Chevalley generators
(`LieSuperalgebraB.CartanDatum`) with the same matrix and the same parities are isomorphic, and
the isomorphism carries the generators of the first to those of the second.  No finiteness and no
invariant form is asked.

The proof is the classical one.  In the product of the two algebras take the subspace `S`
spanned by the pairs `(h i, h' i)` and by the iterated brackets of the pairs `(e i, e' i)`, and of
the pairs `(f i, f' i)`, the brackets being taken component by component.  It is stable under
the brackets with the pairs of generators and graded, and it projects onto both algebras.  The
brackets with the pairs `(h k, h' k)` act on it diagonally, with weights that are combinations
with natural coefficients of the columns of the matrix; such a combination vanishes only when all
coefficients do, since the matrix is invertible, so the part of weight zero of `S` is the span of
the pairs `(h i, h' i)`.  Therefore the elements `y` with `(0, y) ∈ S` form a proper ideal of the
second algebra, and likewise for the first: both ideals vanish, and `S` is the graph of the
isomorphism.

## Main results

* `LieSuperalgebraB.CartanDatum.exists_linearEquiv_of_eq`: the isomorphism, with its values on
  the generators.
* `LieSuperalgebraB.CartanDatum.isIsomorphic_of_eq`,
  `LieSuperalgebraB.CartanDatum.isIsomorphic_of_hasGram`: the two algebras are isomorphic, for
  equal matrices and for matrices that are row rescalings of one matrix.
-/

namespace LieSuperalgebraB

open Jacobi.Diagram (ksgn)

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {L' : Type*} [AddCommGroup L'] [Module K L']

/-- The super Jacobi identity as a rule for the bracket with a bracket of homogeneous elements. -/
private theorem bracket_bracket_apply (g : LieSuperalgebraB K L) {i j : ZMod 2} {a x : L}
    (ha : a ∈ g.part i) (hx : x ∈ g.part j) (y : L) :
    g.bracket (g.bracket a x) y =
      g.bracket a (g.bracket x y) - ksgn K i j • g.bracket x (g.bracket a y) := by
  have h := congrArg (fun f : Module.End K L => f y) (bracket_bracket_eq_comp_sub (g := g) ha hx)
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply] using h

/-- A subspace that is stable under the brackets with a set of homogeneous generators is stable
under the brackets with all elements. -/
theorem bracket_mem_of_lieSpan_eq_top (g : LieSuperalgebraB K L) {X : Set L}
    (hX : ∀ x ∈ X, ∃ i, x ∈ g.part i) (htop : g.lieSpan X = ⊤) {J : Submodule K L}
    (hJ : ∀ x ∈ X, ∀ z ∈ J, g.bracket x z ∈ J) (y : L) {z : L} (hz : z ∈ J) :
    g.bracket y z ∈ J := by
  set T : Submodule K L :=
    Submodule.span K {y | (∃ j, y ∈ g.part j) ∧ ∀ z ∈ J, g.bracket y z ∈ J} with hT
  have hXT : X ⊆ T := fun x hx => Submodule.subset_span ⟨hX x hx, hJ x hx⟩
  have hstab : ∀ x ∈ X, ∀ y ∈ T, g.bracket x y ∈ T := by
    intro x hx y hy
    obtain ⟨i, hi⟩ := hX x hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨j, hj⟩, hy⟩ := hy
      refine Submodule.subset_span ⟨⟨i + j, g.bracket_mem i j x y hi hj⟩, fun z hz => ?_⟩
      rw [g.bracket_bracket_apply hi hj]
      exact J.sub_mem (hJ x hx _ (hy z hz)) (J.smul_mem _ (hy _ (hJ x hx z hz)))
    | zero => rw [map_zero]; exact T.zero_mem
    | add y y' _ _ h h' => rw [map_add]; exact T.add_mem h h'
    | smul c y _ h => rw [map_smul]; exact T.smul_mem c h
  have hy : y ∈ T := by
    have := g.lieSpan_le hXT hstab
    rw [htop] at this
    exact this Submodule.mem_top
  clear hstab hXT
  induction hy using Submodule.span_induction with
  | mem y hy => exact hy.2 z hz
  | zero => rw [map_zero, LinearMap.zero_apply]; exact J.zero_mem
  | add y y' _ _ h h' => rw [map_add, LinearMap.add_apply]; exact J.add_mem h h'
  | smul c y _ h => rw [map_smul, LinearMap.smul_apply]; exact J.smul_mem c h

/-- A linear map that preserves the degrees and the brackets with a set of homogeneous
generators preserves all brackets. -/
theorem map_bracket_of_lieSpan_eq_top (g : LieSuperalgebraB K L) (g' : LieSuperalgebraB K L')
    {X : Set L} (hX : ∀ x ∈ X, ∃ i, x ∈ g.part i) (htop : g.lieSpan X = ⊤) (φ : L →ₗ[K] L')
    (hφ : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → φ x ∈ g'.part i)
    (hφX : ∀ x ∈ X, ∀ y, φ (g.bracket x y) = g'.bracket (φ x) (φ y)) (x y : L) :
    φ (g.bracket x y) = g'.bracket (φ x) (φ y) := by
  set T : Submodule K L :=
    Submodule.span K {x | (∃ j, x ∈ g.part j) ∧ ∀ y, φ (g.bracket x y) = g'.bracket (φ x) (φ y)}
    with hT
  have hXT : X ⊆ T := fun x hx => Submodule.subset_span ⟨hX x hx, hφX x hx⟩
  have hstab : ∀ a ∈ X, ∀ x ∈ T, g.bracket a x ∈ T := by
    intro a ha x hx
    obtain ⟨i, hi⟩ := hX a ha
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨j, hj⟩, hx⟩ := hx
      refine Submodule.subset_span ⟨⟨i + j, g.bracket_mem i j a x hi hj⟩, fun y => ?_⟩
      rw [g.bracket_bracket_apply hi hj, map_sub, map_smul, hφX a ha, hx, hx, hφX a ha,
        hφX a ha, g'.bracket_bracket_apply (hφ i a hi) (hφ j x hj)]
    | zero => rw [map_zero]; exact T.zero_mem
    | add y y' _ _ h h' => rw [map_add]; exact T.add_mem h h'
    | smul c y _ h => rw [map_smul]; exact T.smul_mem c h
  have hx : x ∈ T := by
    have := g.lieSpan_le hXT hstab
    rw [htop] at this
    exact this Submodule.mem_top
  clear hstab hXT
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx.2 y
  | zero => simp
  | add x x' _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | smul c x _ h => simp only [map_smul, LinearMap.smul_apply, h]

/-! ### Pairs -/

section Pair

variable (g : LieSuperalgebraB K L) (g' : LieSuperalgebraB K L')

/-- The bracket with a pair of elements of two Lie superalgebras, component by component. -/
def pairBracket (a : L × L') : Module.End K (L × L') :=
  (g.bracket a.1).prodMap (g'.bracket a.2)

/-- The bracket of two pairs is taken component by component. -/
theorem pairBracket_apply (a s : L × L') :
    pairBracket g g' a s = (g.bracket a.1 s.1, g'.bracket a.2 s.2) :=
  rfl

/-- The bracket of pairs is homogeneous in its first argument. -/
theorem pairBracket_smul_left (c : K) (a s : L × L') :
    pairBracket g g' (c • a) s = c • pairBracket g g' a s := by
  simp [pairBracket_apply]

/-- The bracket with the pair zero is zero. -/
theorem pairBracket_zero_left (s : L × L') : pairBracket g g' 0 s = 0 := by
  simp [pairBracket_apply]

/-- The bracket of pairs is additive in its first argument. -/
theorem pairBracket_add_left (a a' s : L × L') :
    pairBracket g g' (a + a') s = pairBracket g g' a s + pairBracket g g' a' s := by
  simp [pairBracket_apply]

/-- The pairs of homogeneous elements of one degree. -/
def pairPart (i : ZMod 2) : Submodule K (L × L') :=
  (g.part i).prod (g'.part i)

variable {g g'}

/-- The bracket of pairs of degrees `i` and `j` has degree `i + j`. -/
theorem pairBracket_mem_pairPart {i j : ZMod 2} {a x : L × L'} (ha : a ∈ pairPart g g' i)
    (hx : x ∈ pairPart g g' j) : pairBracket g g' a x ∈ pairPart g g' (i + j) :=
  ⟨g.bracket_mem i j _ _ ha.1 hx.1, g'.bracket_mem i j _ _ ha.2 hx.2⟩

/-- The bracket of pairs of homogeneous elements is skew-symmetric in the graded sense. -/
theorem pairBracket_skew {i j : ZMod 2} {a x : L × L'} (ha : a ∈ pairPart g g' i)
    (hx : x ∈ pairPart g g' j) :
    pairBracket g g' a x = -((-1 : K) ^ (i.val * j.val) • pairBracket g g' x a) := by
  refine Prod.ext ?_ ?_
  · exact g.bracket_skew i j _ _ ha.1 hx.1
  · exact g'.bracket_skew i j _ _ ha.2 hx.2

/-- The super Jacobi identity for pairs, as a rule for the bracket with a bracket of pairs of
homogeneous elements. -/
theorem pairBracket_pairBracket {i j : ZMod 2} {a x : L × L'} (ha : a ∈ pairPart g g' i)
    (hx : x ∈ pairPart g g' j) (s : L × L') :
    pairBracket g g' (pairBracket g g' a x) s =
      pairBracket g g' a (pairBracket g g' x s) -
        ksgn K i j • pairBracket g g' x (pairBracket g g' a s) := by
  refine Prod.ext ?_ ?_
  · exact g.bracket_bracket_apply ha.1 hx.1 s.1
  · exact g'.bracket_bracket_apply ha.2 hx.2 s.2

/-- The bracket with an even pair is a derivation of the bracket of pairs. -/
theorem pairBracket_pairBracket_of_even {a : L × L'} (ha : a ∈ pairPart g g' 0) (x s : L × L') :
    pairBracket g g' a (pairBracket g g' x s) =
      pairBracket g g' (pairBracket g g' a x) s + pairBracket g g' x (pairBracket g g' a s) := by
  refine Prod.ext ?_ ?_
  · exact g.bracket_bracket_of_mem_part_zero ha.1 x.1 s.1
  · exact g'.bracket_bracket_of_mem_part_zero ha.2 x.2 s.2

variable (g g')

/-- The smallest subspace of the product that contains the pairs `x i` and is stable under the
brackets with them. -/
def pairSpan {ι : Type*} (x : ι → L × L') : Submodule K (L × L') :=
  sInf {N | (∀ i, x i ∈ N) ∧ ∀ i, ∀ s ∈ N, pairBracket g g' (x i) s ∈ N}

variable {g g'} {ι : Type*}

/-- The pairs `x i` lie in the subspace that they generate. -/
theorem mem_pairSpan (x : ι → L × L') (i : ι) : x i ∈ pairSpan g g' x :=
  (Submodule.mem_sInf).mpr fun _ hN => hN.1 i

/-- The subspace generated by the pairs `x i` is stable under the brackets with them. -/
theorem pairBracket_mem_pairSpan {x : ι → L × L'} (i : ι) {s : L × L'}
    (hs : s ∈ pairSpan g g' x) : pairBracket g g' (x i) s ∈ pairSpan g g' x :=
  (Submodule.mem_sInf).mpr fun N hN => hN.2 i s ((Submodule.mem_sInf).mp hs N hN)

/-- The subspace generated by the pairs `x i` lies in a subspace `N` that contains them, when
the brackets with them carry its members that lie in `N` into `N`. -/
theorem pairSpan_le {x : ι → L × L'} {N : Submodule K (L × L')} (h1 : ∀ i, x i ∈ N)
    (h2 : ∀ i, ∀ s ∈ pairSpan g g' x, s ∈ N → pairBracket g g' (x i) s ∈ N) :
    pairSpan g g' x ≤ N := by
  have h : pairSpan g g' x ≤ N ⊓ pairSpan g g' x :=
    sInf_le ⟨fun i => ⟨h1 i, mem_pairSpan x i⟩,
      fun i s hs => ⟨h2 i s hs.2 hs.1, pairBracket_mem_pairSpan i hs.2⟩⟩
  exact h.trans inf_le_left

/-- The subspace generated by homogeneous pairs is graded: it is the sum of its even part and
of its odd part. -/
theorem pairSpan_le_graded {p : ι → ZMod 2} {x : ι → L × L'}
    (hx : ∀ i, x i ∈ pairPart g g' (p i)) :
    pairSpan g g' x ≤
      (pairSpan g g' x ⊓ pairPart g g' 0) ⊔ (pairSpan g g' x ⊓ pairPart g g' 1) := by
  have key : ∀ j : ZMod 2, pairSpan g g' x ⊓ pairPart g g' j ≤
      (pairSpan g g' x ⊓ pairPart g g' 0) ⊔ (pairSpan g g' x ⊓ pairPart g g' 1) := by
    intro j
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  refine pairSpan_le (fun i => key (p i) ⟨mem_pairSpan x i, hx i⟩) fun i s _ hs => ?_
  obtain ⟨s₀, hs₀, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp hs
  rw [map_add]
  exact Submodule.add_mem _
    (key (p i + 0) ⟨pairBracket_mem_pairSpan i hs₀.1, pairBracket_mem_pairPart (hx i) hs₀.2⟩)
    (key (p i + 1) ⟨pairBracket_mem_pairSpan i hs₁.1, pairBracket_mem_pairPart (hx i) hs₁.2⟩)

end Pair

/-! ### The triangular decomposition -/

section Triangular

variable {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'} {ι : Type*}
  {p : ι → ZMod 2} {X Y H : ι → L × L'} {a b : ι → ι → K}

/-- Even pairs that act on the `X i` by scalars keep the subspace generated by the `X i`. -/
theorem pairBracket_mem_pairSpan_of_even (hH : ∀ k, H k ∈ pairPart g g' 0)
    (hHX : ∀ k i, pairBracket g g' (H k) (X i) = a k i • X i) (k : ι) {s : L × L'}
    (hs : s ∈ pairSpan g g' X) : pairBracket g g' (H k) s ∈ pairSpan g g' X := by
  have h : pairSpan g g' X ≤ (pairSpan g g' X).comap (pairBracket g g' (H k)) := by
    refine pairSpan_le (fun i => ?_) fun i s hs hs' => ?_
    · rw [Submodule.mem_comap, hHX]
      exact Submodule.smul_mem _ _ (mem_pairSpan X i)
    · rw [Submodule.mem_comap] at hs' ⊢
      rw [pairBracket_pairBracket_of_even (hH k), hHX, pairBracket_smul_left]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (pairBracket_mem_pairSpan i hs))
        (pairBracket_mem_pairSpan i hs')
  exact h hs

/-- The combinations of even pairs that act on the `X i` by scalars keep the subspace generated
by the `X i`. -/
theorem pairBracket_span_mem_pairSpan (hH : ∀ k, H k ∈ pairPart g g' 0)
    (hHX : ∀ k i, pairBracket g g' (H k) (X i) = a k i • X i) {t s : L × L'}
    (ht : t ∈ Submodule.span K (Set.range H)) (hs : s ∈ pairSpan g g' X) :
    pairBracket g g' t s ∈ pairSpan g g' X := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨k, rfl⟩ := ht
    exact pairBracket_mem_pairSpan_of_even hH hHX k hs
  | zero => rw [pairBracket_zero_left]; exact Submodule.zero_mem _
  | add t t' _ _ h h' => rw [pairBracket_add_left]; exact Submodule.add_mem _ h h'
  | smul c t _ h => rw [pairBracket_smul_left]; exact Submodule.smul_mem _ c h

/-- The bracket of an `X i` with a combination of even pairs that act on the `X i` by scalars
lies in the subspace generated by the `X i`. -/
theorem pairBracket_mem_pairSpan_of_mem_span (hX : ∀ i, X i ∈ pairPart g g' (p i))
    (hH : ∀ k, H k ∈ pairPart g g' 0)
    (hHX : ∀ k i, pairBracket g g' (H k) (X i) = a k i • X i) (i : ι) {t : L × L'}
    (ht : t ∈ Submodule.span K (Set.range H)) : pairBracket g g' (X i) t ∈ pairSpan g g' X := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨k, rfl⟩ := ht
    rw [pairBracket_skew (hX i) (hH k), hHX]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_pairSpan X i)))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add t t' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  | smul c t _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- When the brackets of the `X i` with the `Y j` are combinations of even pairs `H k` that act
on the `Y i` by scalars, the brackets with the `X i` carry the subspace generated by the `Y i`
into its sum with the span of the `H k`. -/
theorem pairBracket_mem_pairSpan_sup_span (hX : ∀ i, X i ∈ pairPart g g' (p i))
    (hY : ∀ i, Y i ∈ pairPart g g' (p i)) (hH : ∀ k, H k ∈ pairPart g g' 0)
    (hHY : ∀ k i, pairBracket g g' (H k) (Y i) = b k i • Y i)
    (hXY : ∀ i j, pairBracket g g' (X i) (Y j) ∈ Submodule.span K (Set.range H)) (i : ι)
    {s : L × L'} (hs : s ∈ pairSpan g g' Y) :
    pairBracket g g' (X i) s ∈ pairSpan g g' Y ⊔ Submodule.span K (Set.range H) := by
  have h : pairSpan g g' Y ≤
      (pairSpan g g' Y ⊔ Submodule.span K (Set.range H)).comap (pairBracket g g' (X i)) := by
    refine pairSpan_le (fun j => ?_) fun j s hs hs' => ?_
    · exact Submodule.mem_comap.mpr (Submodule.mem_sup_right (hXY i j))
    · rw [Submodule.mem_comap] at hs' ⊢
      have h1 := pairBracket_pairBracket (hX i) (hY j) s
      have h2 : pairBracket g g' (X i) (pairBracket g g' (Y j) s) =
          pairBracket g g' (pairBracket g g' (X i) (Y j)) s +
            ksgn K (p i) (p j) • pairBracket g g' (Y j) (pairBracket g g' (X i) s) := by
        rw [h1]; abel
      rw [h2]
      refine Submodule.mem_sup_left (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_))
      · exact pairBracket_span_mem_pairSpan hH hHY (hXY i j) hs
      · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hs'
        rw [← huv, map_add]
        exact Submodule.add_mem _ (pairBracket_mem_pairSpan j hu)
          (pairBracket_mem_pairSpan_of_mem_span hY hH hHY j hv)
  exact h hs

/-- The sum of the span of the `H k` and of the subspaces generated by the `X i` and by the
`Y i` is stable under the brackets with the `X i`. -/
theorem pairBracket_mem_triangular (hX : ∀ i, X i ∈ pairPart g g' (p i))
    (hY : ∀ i, Y i ∈ pairPart g g' (p i)) (hH : ∀ k, H k ∈ pairPart g g' 0)
    (hHX : ∀ k i, pairBracket g g' (H k) (X i) = a k i • X i)
    (hHY : ∀ k i, pairBracket g g' (H k) (Y i) = b k i • Y i)
    (hXY : ∀ i j, pairBracket g g' (X i) (Y j) ∈ Submodule.span K (Set.range H)) (i : ι)
    {s : L × L'}
    (hs : s ∈ Submodule.span K (Set.range H) ⊔ pairSpan g g' X ⊔ pairSpan g g' Y) :
    pairBracket g g' (X i) s ∈
      Submodule.span K (Set.range H) ⊔ pairSpan g g' X ⊔ pairSpan g g' Y := by
  obtain ⟨t, ht, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨h, hh, u, hu, rfl⟩ := Submodule.mem_sup.mp ht
  rw [map_add, map_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (pairBracket_mem_pairSpan_of_mem_span hX hH hHX i hh))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (pairBracket_mem_pairSpan i hu))
  · have h3 := pairBracket_mem_pairSpan_sup_span hX hY hH hHY hXY i hv
    obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Submodule.mem_sup.mp h3
    rw [← h12]
    exact Submodule.add_mem _ (Submodule.mem_sup_right hv₁)
      (Submodule.mem_sup_left (Submodule.mem_sup_left hv₂))

/-- The triangular sum is graded. -/
theorem triangular_le_graded (hX : ∀ i, X i ∈ pairPart g g' (p i))
    (hY : ∀ i, Y i ∈ pairPart g g' (p i)) (hH : ∀ k, H k ∈ pairPart g g' 0) :
    Submodule.span K (Set.range H) ⊔ pairSpan g g' X ⊔ pairSpan g g' Y ≤
      ((Submodule.span K (Set.range H) ⊔ pairSpan g g' X ⊔ pairSpan g g' Y) ⊓ pairPart g g' 0) ⊔
      ((Submodule.span K (Set.range H) ⊔ pairSpan g g' X ⊔ pairSpan g g' Y) ⊓ pairPart g g' 1) := by
  set S := Submodule.span K (Set.range H) ⊔ pairSpan g g' X ⊔ pairSpan g g' Y with hS
  have hHS : Submodule.span K (Set.range H) ≤ S := le_sup_left.trans le_sup_left
  have hXS : pairSpan g g' X ≤ S := le_sup_right.trans le_sup_left
  have hYS : pairSpan g g' Y ≤ S := le_sup_right
  refine sup_le (sup_le ?_ ?_) ?_
  · refine le_sup_of_le_left (le_inf hHS (Submodule.span_le.mpr ?_))
    rintro _ ⟨k, rfl⟩
    exact hH k
  · exact (pairSpan_le_graded hX).trans
      (sup_le_sup (inf_le_inf_right _ hXS) (inf_le_inf_right _ hXS))
  · exact (pairSpan_le_graded hY).trans
      (sup_le_sup (inf_le_inf_right _ hYS) (inf_le_inf_right _ hYS))

end Triangular

/-! ### Weights -/

section Weight

variable (g : LieSuperalgebraB K L) (g' : LieSuperalgebraB K L') {ι : Type*}

/-- The pairs on which the brackets with the pairs `H k` act by the scalars `χ k`. -/
def pairWeight (H : ι → L × L') (χ : ι → K) : Submodule K (L × L') :=
  ⨅ k, (pairBracket g g' (H k)).eigenspace (χ k)

variable {g g'}

/-- The pairs of a weight space are those on which the brackets with the `H k` act by the
scalars `χ k`. -/
theorem mem_pairWeight {H : ι → L × L'} {χ : ι → K} {s : L × L'} :
    s ∈ pairWeight g g' H χ ↔ ∀ k, pairBracket g g' (H k) s = χ k • s := by
  simp [pairWeight]

variable [Fintype ι] [DecidableEq ι] {X Y H : ι → L × L'} {a b : ι → ι → K}

/-- The sum of a family against the indicator of an index is the member of that index. -/
private theorem sum_mul_single (c : ι → K) (i : ι) :
    ∑ j, c j * (((Pi.single i 1 : ι → ℕ) j : ℕ) : K) = c i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The subspace generated by weight vectors `X i` is a sum of weight spaces, for the nonzero
combinations of their weights with natural coefficients. -/
theorem pairSpan_le_iSup_pairWeight (hH : ∀ k, H k ∈ pairPart g g' 0)
    (hHX : ∀ k i, pairBracket g g' (H k) (X i) = a k i • X i) :
    pairSpan g g' X ≤
      ⨆ n : {n : ι → ℕ // n ≠ 0}, pairWeight g g' H fun k => ∑ i, a k i * (n.1 i : K) := by
  refine pairSpan_le (fun i => ?_) fun i s _ hs => ?_
  · refine Submodule.mem_iSup_of_mem ⟨Pi.single i 1, by simp⟩ (mem_pairWeight.mpr fun k => ?_)
    rw [hHX, sum_mul_single]
  · refine Submodule.iSup_induction _ (motive := fun s => pairBracket g g' (X i) s ∈
      ⨆ n : {n : ι → ℕ // n ≠ 0}, pairWeight g g' H fun k => ∑ i, a k i * (n.1 i : K)) hs
      (fun n s hs => ?_) ?_ fun s t hs ht => ?_
    · rw [mem_pairWeight] at hs
      refine Submodule.mem_iSup_of_mem ⟨n.1 + Pi.single i 1, fun h => ?_⟩
        (mem_pairWeight.mpr fun k => ?_)
      · have := congrFun h i
        simp at this
      · have e : ∑ j, a k j * (((n.1 + Pi.single i 1 : ι → ℕ) j : ℕ) : K) =
            a k i + ∑ j, a k j * ((n.1 j : ℕ) : K) := by
          simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib, sum_mul_single]
          ring
        rw [pairBracket_pairBracket_of_even (hH k), hHX, pairBracket_smul_left, hs k, map_smul,
          ← add_smul, e]
    · rw [map_zero]; exact Submodule.zero_mem _
    · rw [map_add]; exact Submodule.add_mem _ hs ht

/-- In the triangular sum, the pairs killed by the brackets with all `H k` are the combinations
of the `H k`, when no nonzero combination of the weights with natural coefficients vanishes. -/
theorem mem_span_of_mem_triangular (hH : ∀ k, H k ∈ pairPart g g' 0)
    (hHH : ∀ k l, pairBracket g g' (H k) (H l) = 0)
    (hHX : ∀ k i, pairBracket g g' (H k) (X i) = a k i • X i)
    (hHY : ∀ k i, pairBracket g g' (H k) (Y i) = b k i • Y i)
    (ha : ∀ n : ι → ℕ, n ≠ 0 → (fun k => ∑ i, a k i * (n i : K)) ≠ 0)
    (hb : ∀ n : ι → ℕ, n ≠ 0 → (fun k => ∑ i, b k i * (n i : K)) ≠ 0) {s : L × L'}
    (hs : s ∈ Submodule.span K (Set.range H) ⊔ pairSpan g g' X ⊔ pairSpan g g' Y)
    (hs0 : ∀ k, pairBracket g g' (H k) s = 0) : s ∈ Submodule.span K (Set.range H) := by
  set f : ι → Module.End K (L × L') := fun k => pairBracket g g' (H k) with hf
  have hcomm : ∀ k l, Commute (f k) (f l) := by
    intro k l
    refine LinearMap.ext fun s => ?_
    change pairBracket g g' (H k) (pairBracket g g' (H l) s) =
      pairBracket g g' (H l) (pairBracket g g' (H k) s)
    rw [pairBracket_pairBracket_of_even (hH k), hHH, pairBracket_zero_left, zero_add]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ
  have hW : ∀ χ : ι → K, pairWeight g g' H χ ≤ ⨅ k, (f k).maxGenEigenspace (χ k) :=
    fun χ => iInf_mono fun k => Module.End.eigenspace_le_maxGenEigenspace
  have hle : ∀ {c : ι → ι → K}, (∀ n : ι → ℕ, n ≠ 0 → (fun k => ∑ i, c k i * (n i : K)) ≠ 0) →
      (⨆ n : {n : ι → ℕ // n ≠ 0}, pairWeight g g' H fun k => ∑ i, c k i * (n.1 i : K)) ≤
        ⨆ χ : ι → K, ⨆ (_ : χ ≠ 0), ⨅ k, (f k).maxGenEigenspace (χ k) :=
    fun {c} hc => iSup_le fun n => (hW _).trans (le_iSup₂_of_le _ (hc n.1 n.2) le_rfl)
  obtain ⟨t, ht, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨h, hh, u, hu, rfl⟩ := Submodule.mem_sup.mp ht
  have hspan : Submodule.span K (Set.range H) ≤ pairWeight g g' H 0 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact mem_pairWeight.mpr fun k => by rw [hHH, Pi.zero_apply, zero_smul]
  have hr0 : u + v ∈ ⨅ k, (f k).maxGenEigenspace ((0 : ι → K) k) := by
    refine hW 0 (mem_pairWeight.mpr fun k => ?_)
    have h1 := hs0 k
    have h2 := mem_pairWeight.mp (hspan hh) k
    rw [Pi.zero_apply, zero_smul] at h2 ⊢
    rw [add_assoc, map_add, h2, zero_add] at h1
    exact h1
  have hr1 : u + v ∈ ⨆ χ : ι → K, ⨆ (_ : χ ≠ 0), ⨅ k, (f k).maxGenEigenspace (χ k) :=
    Submodule.add_mem _ (hle ha (pairSpan_le_iSup_pairWeight hH hHX hu))
      (hle hb (pairSpan_le_iSup_pairWeight hH hHY hv))
  have hr : u + v = 0 := Submodule.disjoint_def.mp (hind 0) _ hr0 hr1
  rw [add_assoc, hr, add_zero]
  exact hh

end Weight

/-! ### The graph of the isomorphism -/

namespace CartanDatum

variable {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The generators `h i` are even. -/
theorem h_mem (d : g.CartanDatum ι) (i : ι) : d.h i ∈ g.part 0 := by
  rw [← d.bracket_e_f i]
  have h := g.bracket_mem _ _ _ _ (d.e_mem i) (d.f_mem i)
  rwa [CharTwo.add_self_eq_zero] at h

/-- The generators `e i` and `f i` are homogeneous. -/
theorem exists_mem_part (d : g.CartanDatum ι) {x : L} (hx : x ∈ Set.range d.e ∪ Set.range d.f) :
    ∃ i, x ∈ g.part i := by
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨_, d.e_mem i⟩
  · exact ⟨_, d.f_mem i⟩

/-- The index set of Chevalley generators of a simple Lie superalgebra is not empty. -/
theorem nonempty_of_isSimple (d : g.CartanDatum ι) (hs : g.IsSimple) : Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  obtain ⟨x, y, hxy⟩ := hs.1
  have h : g.lieSpan (Set.range d.e ∪ Set.range d.f) ≤ ⊥ :=
    g.lieSpan_le (by simp [Set.range_eq_empty]) (by simp [Set.range_eq_empty])
  rw [d.lieSpan_eq_top, top_le_iff] at h
  have hx : x ∈ (⊥ : Submodule K L) := h ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hx
  rw [hx, map_zero, LinearMap.zero_apply] at hxy
  exact hxy rfl

/-- No nonzero combination with natural coefficients of the columns of the matrix of Chevalley
generators vanishes. -/
theorem sum_mul_natCast_ne_zero [CharZero K] (d : g.CartanDatum ι) {n : ι → ℕ} (hn : n ≠ 0) :
    (fun k => ∑ i, d.A k i * (n i : K)) ≠ 0 := by
  intro h
  have h1 : d.A.mulVec (fun i => (n i : K)) = 0 := h
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero d.det_ne_zero h1
  refine hn (funext fun i => ?_)
  have h3 : (n i : K) = 0 := congrFun h2 i
  exact_mod_cast h3

variable (d : g.CartanDatum ι) (d' : g'.CartanDatum ι)

/-- The pair of the raising generators of index `i` of two systems of Chevalley generators. -/
def pairE (i : ι) : L × L' := (d.e i, d'.e i)

/-- The pair of the lowering generators of index `i`. -/
def pairF (i : ι) : L × L' := (d.f i, d'.f i)

/-- The pair of the generators of index `i` of the two Cartan subspaces. -/
def pairH (i : ι) : L × L' := (d.h i, d'.h i)

/-- The subspace of the product generated, under the componentwise bracket, by the pairs of
generators of two systems of Chevalley generators, in its triangular form.  For simple Lie
superalgebras with the same matrix and parities it is the graph of an isomorphism. -/
def graph : Submodule K (L × L') :=
  Submodule.span K (Set.range (pairH d d')) ⊔ pairSpan g g' (pairE d d') ⊔
    pairSpan g g' (pairF d d')

variable {d d'}

/-- The pairs of Cartan generators are even. -/
theorem pairH_mem (i : ι) : pairH d d' i ∈ pairPart g g' 0 :=
  ⟨d.h_mem i, d'.h_mem i⟩

/-- The pairs of Cartan generators commute. -/
theorem pairBracket_pairH_pairH (k l : ι) :
    pairBracket g g' (pairH d d' k) (pairH d d' l) = 0 :=
  Prod.ext (d.bracket_h_h k l) (d'.bracket_h_h k l)

section

variable (hA : d.A = d'.A) (hp : d.p = d'.p)

include hp in
/-- The pair of raising generators of index `i` has the parity of `i`. -/
theorem pairE_mem (i : ι) : pairE d d' i ∈ pairPart g g' (d.p i) :=
  ⟨d.e_mem i, hp ▸ d'.e_mem i⟩

include hp in
/-- The pair of lowering generators of index `i` has the parity of `i`. -/
theorem pairF_mem (i : ι) : pairF d d' i ∈ pairPart g g' (d.p i) :=
  ⟨d.f_mem i, hp ▸ d'.f_mem i⟩

include hA in
/-- The pairs of Cartan generators act on the pairs of raising generators by the entries of the
matrix. -/
theorem pairBracket_pairH_pairE (k i : ι) :
    pairBracket g g' (pairH d d' k) (pairE d d' i) = d.A k i • pairE d d' i :=
  Prod.ext (d.bracket_h_e k i) (by rw [hA]; exact d'.bracket_h_e k i)

include hA in
/-- The pairs of Cartan generators act on the pairs of lowering generators by the opposites of
the entries of the matrix. -/
theorem pairBracket_pairH_pairF (k i : ι) :
    pairBracket g g' (pairH d d' k) (pairF d d' i) = (-d.A) k i • pairF d d' i :=
  Prod.ext (d.bracket_h_f k i) (by rw [hA]; exact d'.bracket_h_f k i)

/-- The bracket of a pair of raising generators with a pair of lowering generators is a
combination of the pairs of Cartan generators. -/
theorem pairBracket_pairE_pairF_mem (i j : ι) :
    pairBracket g g' (pairE d d' i) (pairF d d' j) ∈
      Submodule.span K (Set.range (pairH d d')) := by
  by_cases hij : i = j
  · subst hij
    have h : pairBracket g g' (pairE d d' i) (pairF d d' i) = pairH d d' i :=
      Prod.ext (d.bracket_e_f i) (d'.bracket_e_f i)
    rw [h]
    exact Submodule.subset_span ⟨i, rfl⟩
  · have h : pairBracket g g' (pairE d d' i) (pairF d d' j) = 0 :=
      Prod.ext (d.bracket_e_f_ne i j hij) (d'.bracket_e_f_ne i j hij)
    rw [h]
    exact Submodule.zero_mem _

include hp in
/-- The bracket of a pair of lowering generators with a pair of raising generators is a
combination of the pairs of Cartan generators. -/
theorem pairBracket_pairF_pairE_mem (i j : ι) :
    pairBracket g g' (pairF d d' i) (pairE d d' j) ∈
      Submodule.span K (Set.range (pairH d d')) := by
  rw [pairBracket_skew (pairF_mem hp i) (pairE_mem hp j)]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (pairBracket_pairE_pairF_mem j i))

include hA hp in
/-- The graph is stable under the brackets with the pairs of raising generators. -/
theorem pairBracket_pairE_mem_graph (i : ι) {s : L × L'} (hs : s ∈ graph d d') :
    pairBracket g g' (pairE d d' i) s ∈ graph d d' :=
  pairBracket_mem_triangular (pairE_mem hp) (pairF_mem hp) pairH_mem
    (pairBracket_pairH_pairE hA) (pairBracket_pairH_pairF hA) pairBracket_pairE_pairF_mem i hs

include hA hp in
/-- The graph is stable under the brackets with the pairs of lowering generators. -/
theorem pairBracket_pairF_mem_graph (i : ι) {s : L × L'} (hs : s ∈ graph d d') :
    pairBracket g g' (pairF d d' i) s ∈ graph d d' := by
  rw [graph, sup_right_comm] at hs ⊢
  exact pairBracket_mem_triangular (pairF_mem hp) (pairE_mem hp) pairH_mem
    (pairBracket_pairH_pairF hA) (pairBracket_pairH_pairE hA) (pairBracket_pairF_pairE_mem hp)
    i hs

/-- The pairs of raising generators lie in the graph. -/
theorem pairE_mem_graph (i : ι) : pairE d d' i ∈ graph d d' :=
  Submodule.mem_sup_left (Submodule.mem_sup_right (mem_pairSpan _ i))

/-- The pairs of lowering generators lie in the graph. -/
theorem pairF_mem_graph (i : ι) : pairF d d' i ∈ graph d d' :=
  Submodule.mem_sup_right (mem_pairSpan _ i)

include hp in
/-- The graph is graded: it is the sum of its even part and of its odd part. -/
theorem graph_le_graded :
    graph d d' ≤ (graph d d' ⊓ pairPart g g' 0) ⊔ (graph d d' ⊓ pairPart g g' 1) :=
  triangular_le_graded (pairE_mem hp) (pairF_mem hp) pairH_mem

include hA hp in
/-- The graph projects onto the first algebra. -/
theorem map_fst_graph : (graph d d').map (LinearMap.fst K L L') = ⊤ := by
  rw [eq_top_iff, ← d.lieSpan_eq_top]
  refine g.lieSpan_le ?_ ?_
  · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, pairE_mem_graph i, rfl⟩
    · exact ⟨_, pairF_mem_graph i, rfl⟩
  · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) y ⟨s, hs, rfl⟩
    · exact ⟨_, pairBracket_pairE_mem_graph hA hp i hs, rfl⟩
    · exact ⟨_, pairBracket_pairF_mem_graph hA hp i hs, rfl⟩

include hA hp in
/-- The graph projects onto the second algebra. -/
theorem map_snd_graph : (graph d d').map (LinearMap.snd K L L') = ⊤ := by
  rw [eq_top_iff, ← d'.lieSpan_eq_top]
  refine g'.lieSpan_le ?_ ?_
  · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, pairE_mem_graph i, rfl⟩
    · exact ⟨_, pairF_mem_graph i, rfl⟩
  · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) y ⟨s, hs, rfl⟩
    · exact ⟨_, pairBracket_pairE_mem_graph hA hp i hs, rfl⟩
    · exact ⟨_, pairBracket_pairF_mem_graph hA hp i hs, rfl⟩

include hA in
/-- A pair of the graph that is killed by the brackets with the pairs of Cartan generators is a
combination of these pairs. -/
theorem mem_span_pairH_of_mem_graph [CharZero K] {s : L × L'} (hs : s ∈ graph d d')
    (hs0 : ∀ k, pairBracket g g' (pairH d d' k) s = 0) :
    s ∈ Submodule.span K (Set.range (pairH d d')) := by
  refine mem_span_of_mem_triangular pairH_mem pairBracket_pairH_pairH
    (pairBracket_pairH_pairE hA) (pairBracket_pairH_pairF hA)
    (fun n hn => d.sum_mul_natCast_ne_zero hn) (fun n hn h => ?_) hs hs0
  refine d.sum_mul_natCast_ne_zero hn (funext fun k => ?_)
  have h1 := congrFun h k
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply,
    neg_eq_zero] at h1
  exact h1

include hA in
/-- The graph does not contain the pair of zero and of a Cartan generator of the second
algebra. -/
theorem inr_h_notMem_graph [CharZero K] (i : ι) : (0, d'.h i) ∉ graph d d' := by
  intro hs
  have h0 : ∀ k, pairBracket g g' (pairH d d' k) (0, d'.h i) = 0 := fun k =>
    Prod.ext (map_zero (g.bracket (d.h k))) (d'.bracket_h_h k i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (mem_span_pairH_of_mem_graph hA hs h0)
  have h1 : ∑ k, c k • d.h k = 0 := by
    have := congrArg Prod.fst hc
    simpa [pairH, Prod.fst_sum] using this
  have hc0 := Fintype.linearIndependent_iff.mp d.linearIndependent_h c h1
  have h2 : d'.h i = 0 := by
    have := congrArg Prod.snd hc
    simp only [hc0, zero_smul, Finset.sum_const_zero] at this
    exact this.symm
  exact d'.linearIndependent_h.ne_zero i h2

include hA in
/-- The graph does not contain the pair of a Cartan generator of the first algebra and of
zero. -/
theorem inl_h_notMem_graph [CharZero K] (i : ι) : (d.h i, 0) ∉ graph d d' := by
  intro hs
  have h0 : ∀ k, pairBracket g g' (pairH d d' k) (d.h i, 0) = 0 := fun k =>
    Prod.ext (d.bracket_h_h k i) (map_zero (g'.bracket (d'.h k)))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (mem_span_pairH_of_mem_graph hA hs h0)
  have h1 : ∑ k, c k • d'.h k = 0 := by
    have := congrArg Prod.snd hc
    simpa [pairH, Prod.snd_sum] using this
  have hc0 := Fintype.linearIndependent_iff.mp d'.linearIndependent_h c h1
  have h2 : d.h i = 0 := by
    have := congrArg Prod.fst hc
    simp only [hc0, zero_smul, Finset.sum_const_zero] at this
    exact this.symm
  exact d.linearIndependent_h.ne_zero i h2

end

end CartanDatum

namespace CartanDatum

section Main

variable {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {d : g.CartanDatum ι} {d' : g'.CartanDatum ι}

/-- The elements `y` of the second algebra with `(0, y)` in the graph form an ideal. -/
theorem isIdeal_comap_inr_graph (hA : d.A = d'.A) (hp : d.p = d'.p) :
    g'.IsIdeal ((graph d d').comap (LinearMap.inr K L L')) := by
  refine ⟨fun y hy => ?_, fun x y hy => ?_⟩
  · obtain ⟨s₀, hs₀, s₁, hs₁, h01⟩ := Submodule.mem_sup.mp (graph_le_graded hp hy)
    have hsum : s₀.1 + s₁.1 = 0 := congrArg Prod.fst h01
    have h0 : s₀.1 = 0 := by
      have hmem : s₀.1 ∈ g.part 0 ⊓ g.part 1 :=
        ⟨hs₀.2.1, by rw [eq_neg_of_add_eq_zero_left hsum]; exact (g.part 1).neg_mem hs₁.2.1⟩
      rwa [g.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have h1 : s₁.1 = 0 := by rwa [h0, zero_add] at hsum
    have hy' : y = s₀.2 + s₁.2 := (congrArg Prod.snd h01).symm
    rw [hy']
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨?_, hs₀.2.2⟩)
      (Submodule.mem_sup_right ⟨?_, hs₁.2.2⟩)
    · have h : s₀ = LinearMap.inr K L L' s₀.2 := Prod.ext h0 rfl
      exact Submodule.mem_comap.mpr (h ▸ hs₀.1)
    · have h : s₁ = LinearMap.inr K L L' s₁.2 := Prod.ext h1 rfl
      exact Submodule.mem_comap.mpr (h ▸ hs₁.1)
  · refine g'.bracket_mem_of_lieSpan_eq_top (fun x hx => d'.exists_mem_part hx) d'.lieSpan_eq_top
      ?_ x hy
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) z hz
    · have h := pairBracket_pairE_mem_graph hA hp i (Submodule.mem_comap.mp hz)
      have e : pairBracket g g' (pairE d d' i) (LinearMap.inr K L L' z) =
          LinearMap.inr K L L' (g'.bracket (d'.e i) z) :=
        Prod.ext (map_zero (g.bracket (d.e i))) rfl
      exact Submodule.mem_comap.mpr (e ▸ h)
    · have h := pairBracket_pairF_mem_graph hA hp i (Submodule.mem_comap.mp hz)
      have e : pairBracket g g' (pairF d d' i) (LinearMap.inr K L L' z) =
          LinearMap.inr K L L' (g'.bracket (d'.f i) z) :=
        Prod.ext (map_zero (g.bracket (d.f i))) rfl
      exact Submodule.mem_comap.mpr (e ▸ h)

/-- The elements `x` of the first algebra with `(x, 0)` in the graph form an ideal. -/
theorem isIdeal_comap_inl_graph (hA : d.A = d'.A) (hp : d.p = d'.p) :
    g.IsIdeal ((graph d d').comap (LinearMap.inl K L L')) := by
  refine ⟨fun y hy => ?_, fun x y hy => ?_⟩
  · obtain ⟨s₀, hs₀, s₁, hs₁, h01⟩ := Submodule.mem_sup.mp (graph_le_graded hp hy)
    have hsum : s₀.2 + s₁.2 = 0 := congrArg Prod.snd h01
    have h0 : s₀.2 = 0 := by
      have hmem : s₀.2 ∈ g'.part 0 ⊓ g'.part 1 :=
        ⟨hs₀.2.2, by rw [eq_neg_of_add_eq_zero_left hsum]; exact (g'.part 1).neg_mem hs₁.2.2⟩
      rwa [g'.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have h1 : s₁.2 = 0 := by rwa [h0, zero_add] at hsum
    have hy' : y = s₀.1 + s₁.1 := (congrArg Prod.fst h01).symm
    rw [hy']
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨?_, hs₀.2.1⟩)
      (Submodule.mem_sup_right ⟨?_, hs₁.2.1⟩)
    · have h : s₀ = LinearMap.inl K L L' s₀.1 := Prod.ext rfl h0
      exact Submodule.mem_comap.mpr (h ▸ hs₀.1)
    · have h : s₁ = LinearMap.inl K L L' s₁.1 := Prod.ext rfl h1
      exact Submodule.mem_comap.mpr (h ▸ hs₁.1)
  · refine g.bracket_mem_of_lieSpan_eq_top (fun x hx => d.exists_mem_part hx) d.lieSpan_eq_top
      ?_ x hy
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) z hz
    · have h := pairBracket_pairE_mem_graph hA hp i (Submodule.mem_comap.mp hz)
      have e : pairBracket g g' (pairE d d' i) (LinearMap.inl K L L' z) =
          LinearMap.inl K L L' (g.bracket (d.e i) z) :=
        Prod.ext rfl (map_zero (g'.bracket (d'.e i)))
      exact Submodule.mem_comap.mpr (e ▸ h)
    · have h := pairBracket_pairF_mem_graph hA hp i (Submodule.mem_comap.mp hz)
      have e : pairBracket g g' (pairF d d' i) (LinearMap.inl K L L' z) =
          LinearMap.inl K L L' (g.bracket (d.f i) z) :=
        Prod.ext rfl (map_zero (g'.bracket (d'.f i)))
      exact Submodule.mem_comap.mpr (e ▸ h)

/-- When the subspace generated by the pairs of generators contains no pair `(x, 0)` or
`(0, y)` other than zero, it is the graph of an isomorphism, which carries the generators of the
first algebra to those of the second. -/
theorem exists_linearEquiv_of_comap_graph_eq_bot (d : g.CartanDatum ι) (d' : g'.CartanDatum ι)
    (hA : d.A = d'.A) (hp : d.p = d'.p)
    (hJ : (graph d d').comap (LinearMap.inl K L L') = ⊥)
    (hJ' : (graph d d').comap (LinearMap.inr K L L') = ⊥) :
    ∃ φ : L ≃ₗ[K] L', (∀ (i : ZMod 2) (x : L), x ∈ g.part i → φ x ∈ g'.part i) ∧
      (∀ x y : L, φ (g.bracket x y) = g'.bracket (φ x) (φ y)) ∧
      (∀ i, φ (d.e i) = d'.e i) ∧ (∀ i, φ (d.f i) = d'.f i) ∧ ∀ i, φ (d.h i) = d'.h i := by
  set p₁ : graph d d' →ₗ[K] L := (LinearMap.fst K L L').comp (graph d d').subtype with hp₁
  set p₂ : graph d d' →ₗ[K] L' := (LinearMap.snd K L L').comp (graph d d').subtype with hp₂
  have hinj₁ : Function.Injective p₁ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨s, hs⟩ (h0 : s.1 = 0)
    have h : s = LinearMap.inr K L L' s.2 := Prod.ext h0 rfl
    have h2 : s.2 ∈ (graph d d').comap (LinearMap.inr K L L') := Submodule.mem_comap.mpr (h ▸ hs)
    rw [hJ', Submodule.mem_bot] at h2
    exact Subtype.ext (Prod.ext h0 h2)
  have hinj₂ : Function.Injective p₂ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨s, hs⟩ (h0 : s.2 = 0)
    have h : s = LinearMap.inl K L L' s.1 := Prod.ext rfl h0
    have h2 : s.1 ∈ (graph d d').comap (LinearMap.inl K L L') := Submodule.mem_comap.mpr (h ▸ hs)
    rw [hJ, Submodule.mem_bot] at h2
    exact Subtype.ext (Prod.ext h2 h0)
  have hsurj₁ : Function.Surjective p₁ := by
    intro x
    have hx : x ∈ (graph d d').map (LinearMap.fst K L L') := by
      rw [map_fst_graph hA hp]; exact Submodule.mem_top
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨⟨s, hs⟩, rfl⟩
  have hsurj₂ : Function.Surjective p₂ := by
    intro x
    have hx : x ∈ (graph d d').map (LinearMap.snd K L L') := by
      rw [map_snd_graph hA hp]; exact Submodule.mem_top
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨⟨s, hs⟩, rfl⟩
  set φ : L ≃ₗ[K] L' := (LinearEquiv.ofBijective p₁ ⟨hinj₁, hsurj₁⟩).symm.trans
    (LinearEquiv.ofBijective p₂ ⟨hinj₂, hsurj₂⟩) with hφ
  have key : ∀ s ∈ graph d d', φ s.1 = s.2 := by
    intro s hs
    have h1 : (LinearEquiv.ofBijective p₁ ⟨hinj₁, hsurj₁⟩).symm s.1 = ⟨s, hs⟩ := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [hφ, LinearEquiv.trans_apply, h1]
    rfl
  have hex : ∀ x : L, (x, φ x) ∈ graph d d' := by
    intro x
    obtain ⟨⟨s, hs⟩, rfl⟩ := hsurj₁ x
    have h : ((p₁ ⟨s, hs⟩, φ (p₁ ⟨s, hs⟩)) : L × L') = s := Prod.ext rfl (key s hs)
    rw [h]; exact hs
  have hdeg : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → φ x ∈ g'.part i := by
    intro i x hx
    obtain ⟨s₀, hs₀, s₁, hs₁, h01⟩ := Submodule.mem_sup.mp (graph_le_graded hp (hex x))
    have hsum : s₀.1 + s₁.1 = x := congrArg Prod.fst h01
    have hφx : φ x = s₀.2 + s₁.2 := (congrArg Prod.snd h01).symm
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · have h1 : s₁.1 = 0 := by
        have hmem : s₁.1 ∈ g.part 0 ⊓ g.part 1 :=
          ⟨by rw [← add_sub_cancel_left s₀.1 s₁.1, hsum]; exact (g.part 0).sub_mem hx hs₀.2.1,
            hs₁.2.1⟩
        rwa [g.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem
      have h2 : s₁.2 = 0 := by
        have := key s₁ hs₁.1
        rw [h1, map_zero] at this
        exact this.symm
      rw [hφx, h2, add_zero]
      exact hs₀.2.2
    · have h1 : s₀.1 = 0 := by
        have hmem : s₀.1 ∈ g.part 0 ⊓ g.part 1 :=
          ⟨hs₀.2.1, by
            rw [← add_sub_cancel_right s₀.1 s₁.1, hsum]; exact (g.part 1).sub_mem hx hs₁.2.1⟩
        rwa [g.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem
      have h2 : s₀.2 = 0 := by
        have := key s₀ hs₀.1
        rw [h1, map_zero] at this
        exact this.symm
      rw [hφx, h2, zero_add]
      exact hs₁.2.2
  have hE : ∀ i, φ (d.e i) = d'.e i := fun i => key _ (pairE_mem_graph i)
  have hF : ∀ i, φ (d.f i) = d'.f i := fun i => key _ (pairF_mem_graph i)
  refine ⟨φ, hdeg, ?_, hE, hF, fun i => ?_⟩
  · have hbr : ∀ x y : L, φ.toLinearMap (g.bracket x y) =
        g'.bracket (φ.toLinearMap x) (φ.toLinearMap y) := by
      refine g.map_bracket_of_lieSpan_eq_top g' (fun x hx => d.exists_mem_part hx)
        d.lieSpan_eq_top φ.toLinearMap hdeg ?_
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) y
      · have h := key _ (pairBracket_pairE_mem_graph hA hp i (hex y))
        change φ (g.bracket (d.e i) y) = g'.bracket (φ (d.e i)) (φ y)
        rw [hE]
        exact h
      · have h := key _ (pairBracket_pairF_mem_graph hA hp i (hex y))
        change φ (g.bracket (d.f i) y) = g'.bracket (φ (d.f i)) (φ y)
        rw [hF]
        exact h
    exact hbr
  · exact key _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.subset_span ⟨i, rfl⟩)))

variable [CharZero K]

/-- When the second algebra is simple, the graph contains no pair `(0, y)` with `y ≠ 0`. -/
theorem comap_inr_graph_eq_bot (hA : d.A = d'.A) (hp : d.p = d'.p) (hs' : g'.IsSimple) :
    (graph d d').comap (LinearMap.inr K L L') = ⊥ := by
  rcases hs'.2 _ (isIdeal_comap_inr_graph hA hp) with h | h
  · exact h
  · exfalso
    obtain ⟨i⟩ := d'.nonempty_of_isSimple hs'
    have hi : d'.h i ∈ (graph d d').comap (LinearMap.inr K L L') := h ▸ Submodule.mem_top
    exact inr_h_notMem_graph hA i hi

/-- When the first algebra is simple, the graph contains no pair `(x, 0)` with `x ≠ 0`. -/
theorem comap_inl_graph_eq_bot (hA : d.A = d'.A) (hp : d.p = d'.p) (hs : g.IsSimple) :
    (graph d d').comap (LinearMap.inl K L L') = ⊥ := by
  rcases hs.2 _ (isIdeal_comap_inl_graph hA hp) with h | h
  · exact h
  · exfalso
    obtain ⟨i⟩ := d.nonempty_of_isSimple hs
    have hi : d.h i ∈ (graph d d').comap (LinearMap.inl K L L') := h ▸ Submodule.mem_top
    exact inl_h_notMem_graph hA i hi

/-- **The isomorphism theorem.**  Two simple Lie superalgebras with Chevalley generators for the
same matrix and the same parities are isomorphic, by an isomorphism that carries the generators
of the first to those of the second. -/
theorem exists_linearEquiv_of_eq (d : g.CartanDatum ι) (d' : g'.CartanDatum ι) (hs : g.IsSimple)
    (hs' : g'.IsSimple) (hA : d.A = d'.A) (hp : d.p = d'.p) :
    ∃ φ : L ≃ₗ[K] L', (∀ (i : ZMod 2) (x : L), x ∈ g.part i → φ x ∈ g'.part i) ∧
      (∀ x y : L, φ (g.bracket x y) = g'.bracket (φ x) (φ y)) ∧
      (∀ i, φ (d.e i) = d'.e i) ∧ (∀ i, φ (d.f i) = d'.f i) ∧ ∀ i, φ (d.h i) = d'.h i :=
  exists_linearEquiv_of_comap_graph_eq_bot d d' hA hp (comap_inl_graph_eq_bot hA hp hs)
    (comap_inr_graph_eq_bot hA hp hs')

/-- Two simple Lie superalgebras with Chevalley generators for the same matrix and the same
parities are isomorphic. -/
theorem isIsomorphic_of_eq (d : g.CartanDatum ι) (d' : g'.CartanDatum ι) (hs : g.IsSimple)
    (hs' : g'.IsSimple) (hA : d.A = d'.A) (hp : d.p = d'.p) : g.IsIsomorphic g' := by
  obtain ⟨φ, h1, h2, -⟩ := exists_linearEquiv_of_eq d d' hs hs' hA hp
  exact ⟨φ, h1, h2⟩

end Main

end CartanDatum

namespace CartanDatum

section Rescale

variable {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- Chevalley generators with the rows of the matrix divided by nonzero scalars `c i`: the
generators `h i` and `e i` are divided by `c i`. -/
def rescale (d : g.CartanDatum ι) (c : ι → K) (hc : ∀ i, c i ≠ 0) : g.CartanDatum ι where
  A := fun i j => (c i)⁻¹ * d.A i j
  p := d.p
  h := fun i => (c i)⁻¹ • d.h i
  e := fun i => (c i)⁻¹ • d.e i
  f := d.f
  e_mem := fun i => (g.part _).smul_mem _ (d.e_mem i)
  f_mem := d.f_mem
  bracket_e_f := fun i => by rw [map_smul, LinearMap.smul_apply, d.bracket_e_f]
  bracket_e_f_ne := fun i j hij => by
    rw [map_smul, LinearMap.smul_apply, d.bracket_e_f_ne i j hij, smul_zero]
  bracket_h_h := fun i j => by
    rw [map_smul, map_smul, LinearMap.smul_apply, d.bracket_h_h, smul_zero, smul_zero]
  bracket_h_e := fun i j => by
    rw [map_smul, map_smul, LinearMap.smul_apply, d.bracket_h_e, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  bracket_h_f := fun i j => by
    rw [map_smul, LinearMap.smul_apply, d.bracket_h_f, smul_smul]
    congr 1
    ring
  linearIndependent_h := by
    have h := d.linearIndependent_h.units_smul fun i => Units.mk0 (c i)⁻¹ (inv_ne_zero (hc i))
    exact h
  det_ne_zero := by
    have h : (fun i j => (c i)⁻¹ * d.A i j : Matrix ι ι K) =
        Matrix.diagonal (fun i => (c i)⁻¹) * d.A := by
      ext i j
      rw [Matrix.diagonal_mul]
    rw [h, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hc i)) d.det_ne_zero
  lieSpan_eq_top := by
    rw [eq_top_iff, ← d.lieSpan_eq_top]
    refine g.lieSpan_le ?_ ?_
    · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · have h : d.e i = c i • ((c i)⁻¹ • d.e i) := by
          rw [smul_smul, mul_inv_cancel₀ (hc i), one_smul]
        rw [h]
        exact Submodule.smul_mem _ _ (g.subset_lieSpan _ (Or.inl ⟨i, rfl⟩))
      · exact g.subset_lieSpan _ (Or.inr ⟨i, rfl⟩)
    · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) y hy
      · have h : d.e i = c i • ((c i)⁻¹ • d.e i) := by
          rw [smul_smul, mul_inv_cancel₀ (hc i), one_smul]
        rw [h, map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (g.bracket_mem_lieSpan (Or.inl ⟨i, rfl⟩) hy)
      · exact g.bracket_mem_lieSpan (Or.inr ⟨i, rfl⟩) hy

/-- Two simple Lie superalgebras with Chevalley generators whose matrices are row rescalings of
one matrix, with the same parities, are isomorphic. -/
theorem isIsomorphic_of_hasGram [CharZero K] (d : g.CartanDatum ι) (d' : g'.CartanDatum ι)
    (hs : g.IsSimple) (hs' : g'.IsSimple) {G : Matrix ι ι K} {p : ι → ZMod 2}
    (hd : d.HasGram G p) (hd' : d'.HasGram G p) : g.IsIsomorphic g' := by
  obtain ⟨hp, c, hc, hA⟩ := hd
  obtain ⟨hp', c', hc', hA'⟩ := hd'
  refine isIsomorphic_of_eq (d.rescale c hc) (d'.rescale c' hc') hs hs' ?_ ?_
  · funext i j
    change (c i)⁻¹ * d.A i j = (c' i)⁻¹ * d'.A i j
    rw [hA, hA', inv_mul_cancel_left₀ (hc i), inv_mul_cancel_left₀ (hc' i)]
  · change d.p = d'.p
    rw [hp, hp']

end Rescale

end CartanDatum

end LieSuperalgebraB
