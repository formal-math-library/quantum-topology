/-
The two inclusions and the two-sided collar of a manifold glued along collars.
-/
import Canon.Published2.CollarGluing

/-!
# Maps to a manifold glued along collars

For gluing data `c : Published2.CollarGluing I J X X' Y` this file gives the maps from `X`, `X'`
and `ℝ × Y` to the glued manifold `c.Space` and their properties.

## Main definitions

* `Published2.CollarGluing.inl`, `Published2.CollarGluing.inr`: the inclusions of `X` and `X'`.
* `Published2.CollarGluing.bicollar`: the two-sided collar of `Y`.

## Main results

* The glued space is Hausdorff, second countable and compact when `X` and `X'` are.
* `Published2.CollarGluing.isLocalDiffeomorphAt_inl`, `isLocalDiffeomorphAt_inr`,
  `isLocalDiffeomorph_bicollar`: the inclusions are local diffeomorphisms away from `Y`, and the
  two-sided collar is a local diffeomorphism.
* `Published2.CollarGluing.contMDiff_iff`, `Published2.CollarGluing.isLocalDiffeomorph_iff`: smooth
  maps and local diffeomorphisms out of the glued manifold.
-/

open Set Function Topology Manifold
open scoped ContDiff

noncomputable section

namespace Published2.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

/-- The inclusion of the first manifold `X` into the glued space. -/
def inl (c : CollarGluing I J X X' Y) (x : X) : c.Space :=
  GluedSpace.inl _ _ x

/-- The inclusion of the second manifold `X'` into the glued space. -/
def inr (c : CollarGluing I J X X' Y) (x : X') : c.Space :=
  GluedSpace.inr _ _ x

/-- The two-sided collar of `Y` in the glued space: the point `(s, y)` of `ℝ × Y` goes to the
point `left (-s, y)` of `X` for `s ≤ 0` and to the point `right (s, y)` of `X'` for `0 ≤ s`. -/
def bicollar (c : CollarGluing I J X X' Y) (p : ℝ × Y) : c.Space :=
  if p.1 ≤ 0 then c.inl (c.left (halfLineMk (-p.1), p.2))
  else c.inr (c.right (halfLineMk p.1, p.2))

variable (c : CollarGluing I J X X' Y)

/-- The copy of `Y` in `X` is embedded as a closed subset. -/
theorem isClosedEmbedding_left : IsClosedEmbedding fun y => c.left (0, y) :=
  CollarPieces.isClosedEmbedding_end c.isLocalDiffeomorph_left c.injective_left c.isClosed_left

/-- The copy of `Y` in `X'` is embedded as a closed subset. -/
theorem isClosedEmbedding_right : IsClosedEmbedding fun y => c.right (0, y) :=
  CollarPieces.isClosedEmbedding_end c.isLocalDiffeomorph_right c.injective_right
    c.isClosed_right

/-- The two copies of `Y` are identified. -/
theorem inl_left_zero (y : Y) : c.inl (c.left (0, y)) = c.inr (c.right (0, y)) :=
  GluedSpace.inl_seam (a := fun y => c.left (0, y)) (b := fun y => c.right (0, y)) y

/-- The first manifold is included injectively. -/
theorem injective_inl : Injective c.inl :=
  GluedSpace.inl_injective c.isClosedEmbedding_left.injective c.isClosedEmbedding_right.injective

/-- The second manifold is included injectively. -/
theorem injective_inr : Injective c.inr :=
  GluedSpace.inr_injective c.isClosedEmbedding_left.injective c.isClosedEmbedding_right.injective

/-- A point of `X` and a point of `X'` are identified exactly when they are the two copies of one
point of `Y`. -/
theorem inl_eq_inr_iff {x : X} {x' : X'} :
    c.inl x = c.inr x' ↔ ∃ y, x = c.left (0, y) ∧ x' = c.right (0, y) :=
  GluedSpace.inl_eq_inr_iff c.isClosedEmbedding_left.injective c.isClosedEmbedding_right.injective

/-- Every point of the glued space comes from `X` or from `X'`. -/
theorem exists_inl_or_inr (p : c.Space) : (∃ x, p = c.inl x) ∨ ∃ x, p = c.inr x :=
  GluedSpace.exists_inl_or_inr p

/-- The first manifold is a closed subspace of the glued space. -/
theorem isClosedEmbedding_inl : IsClosedEmbedding c.inl :=
  GluedSpace.isClosedEmbedding_inl c.isClosedEmbedding_left c.isClosedEmbedding_right

/-- The second manifold is a closed subspace of the glued space. -/
theorem isClosedEmbedding_inr : IsClosedEmbedding c.inr :=
  GluedSpace.isClosedEmbedding_inr c.isClosedEmbedding_left c.isClosedEmbedding_right

/-- A subset of the glued space is open exactly when its parts in `X` and `X'` are. -/
theorem isOpen_iff {s : Set c.Space} :
    IsOpen s ↔ IsOpen (c.inl ⁻¹' s) ∧ IsOpen (c.inr ⁻¹' s) :=
  GluedSpace.isOpen_iff

/-- A map out of the glued space is continuous exactly when its restrictions to `X` and `X'`
are. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : c.Space → Z} :
    Continuous f ↔ Continuous (f ∘ c.inl) ∧ Continuous (f ∘ c.inr) :=
  GluedSpace.continuous_iff

/-- On the non-positive side the two-sided collar is the collar of `X`, run backwards. -/
theorem bicollar_of_nonpos {s : ℝ} (hs : s ≤ 0) (y : Y) :
    c.bicollar (s, y) = c.inl (c.left (halfLineMk (-s), y)) := by
  simp [bicollar, hs]

/-- On the non-negative side the two-sided collar is the collar of `X'`. -/
theorem bicollar_of_nonneg {s : ℝ} (hs : 0 ≤ s) (y : Y) :
    c.bicollar (s, y) = c.inr (c.right (halfLineMk s, y)) := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [c.bicollar_of_nonpos le_rfl, neg_zero, CollarPieces.halfLineMk_zero, inl_left_zero]
  · simp [bicollar, not_le.2 hs]

/-- The two-sided collar embeds `ℝ × Y` as an open subset. -/
theorem isOpenEmbedding_bicollar : IsOpenEmbedding c.bicollar :=
  CollarPieces.isOpenEmbedding_glueBicollar c.isClosedEmbedding_left.injective
    c.isClosedEmbedding_right.injective
    (c.isLocalDiffeomorph_left.isLocalHomeomorph.isOpenEmbedding_of_injective c.injective_left)
    (c.isLocalDiffeomorph_right.isLocalHomeomorph.isOpenEmbedding_of_injective c.injective_right)
    (fun _ => by rw [CollarPieces.halfLineMk_zero]) (fun _ => by rw [CollarPieces.halfLineMk_zero])

instance [CompactSpace X] [CompactSpace X'] : CompactSpace c.Space :=
  inferInstanceAs (CompactSpace (GluedSpace _ _))

/-- The end of the collar of `X`, with the end point of the half line written by its
coordinate. -/
theorem left_halfLineMk_zero (y : Y) : c.left (halfLineMk 0, y) = c.left (0, y) := by
  rw [CollarPieces.halfLineMk_zero]

/-- The end of the collar of `X'`, with the end point of the half line written by its
coordinate. -/
theorem right_halfLineMk_zero (y : Y) : c.right (halfLineMk 0, y) = c.right (0, y) := by
  rw [CollarPieces.halfLineMk_zero]

/-- The map onto the glued space from the three open pieces that carry its charts: `X` and `X'`
away from `Y`, and the open collar of `X` pushed across `Y`. -/
def pieceMap : (CollarPieces.offSeam (fun y => c.left (0, y)) c.isClosed_left ⊕
    CollarPieces.offSeam (fun y => c.right (0, y)) c.isClosed_right) ⊕
      CollarPieces.openCollar c.left c.isLocalDiffeomorph_left.isOpenMap → c.Space :=
  CollarPieces.gluePieceMap c.left c.right c.isClosed_left c.isClosed_right
    c.isLocalDiffeomorph_left.isOpenMap

/-- The three pieces cover the glued space. -/
theorem surjective_pieceMap : Surjective c.pieceMap :=
  CollarPieces.surjective_gluePieceMap c.injective_left _ _ _ c.left_halfLineMk_zero

/-- The three pieces are openly embedded in the glued space. -/
theorem isLocalHomeomorph_pieceMap : IsLocalHomeomorph c.pieceMap :=
  CollarPieces.isLocalHomeomorph_gluePieceMap c.isClosedEmbedding_left c.isClosedEmbedding_right
    c.isLocalDiffeomorph_left c.injective_left c.isLocalDiffeomorph_right c.injective_right
    c.left_halfLineMk_zero c.right_halfLineMk_zero

instance [SecondCountableTopology X] [SecondCountableTopology X'] :
    SecondCountableTopology c.Space :=
  (c.isLocalHomeomorph_pieceMap.isOpenMap.isQuotientMap c.isLocalHomeomorph_pieceMap.continuous
    c.surjective_pieceMap).secondCountableTopology c.isLocalHomeomorph_pieceMap.isOpenMap

/-- A point of `X` lies on the two-sided collar exactly through the collar of `X`. -/
theorem inl_eq_bicollar_iff {x : X} {s : ℝ} {y : Y} :
    c.inl x = c.bicollar (s, y) ↔ s ≤ 0 ∧ x = c.left (halfLineMk (-s), y) :=
  CollarPieces.inl_eq_glueBicollar_iff c.isClosedEmbedding_left.injective
    c.isClosedEmbedding_right.injective c.injective_right c.right_halfLineMk_zero

/-- A point of `X'` lies on the two-sided collar exactly through the collar of `X'`. -/
theorem inr_eq_bicollar_iff {x : X'} {s : ℝ} {y : Y} :
    c.inr x = c.bicollar (s, y) ↔ 0 ≤ s ∧ x = c.right (halfLineMk s, y) :=
  CollarPieces.inr_eq_glueBicollar_iff c.isClosedEmbedding_left.injective
    c.isClosedEmbedding_right.injective c.injective_left c.left_halfLineMk_zero
    c.right_halfLineMk_zero

/-- The part of `X` away from `Y` is an open subspace of the glued space. -/
theorem isOpen_image_inl {V : Set X} (hV : IsOpen V) (h : ∀ y, c.left (0, y) ∉ V) :
    IsOpen (c.inl '' V) := by
  rw [isOpen_iff, preimage_image_eq _ c.injective_inl]
  refine ⟨hV, ?_⟩
  convert isOpen_empty
  refine eq_empty_of_forall_notMem fun x ⟨v, hv, hx⟩ => ?_
  obtain ⟨y, rfl, -⟩ := c.inl_eq_inr_iff.1 hx
  exact h y hv

/-- The part of `X'` away from `Y` is an open subspace of the glued space. -/
theorem isOpen_image_inr {V : Set X'} (hV : IsOpen V) (h : ∀ y, c.right (0, y) ∉ V) :
    IsOpen (c.inr '' V) := by
  rw [isOpen_iff, preimage_image_eq _ c.injective_inr]
  refine ⟨?_, hV⟩
  convert isOpen_empty
  refine eq_empty_of_forall_notMem fun x ⟨v, hv, hx⟩ => ?_
  obtain ⟨y, -, rfl⟩ := c.inl_eq_inr_iff.1 hx.symm
  exact h y hv

/-- The seam lies on the two-sided collar, at height `0`. -/
theorem bicollar_zero (y : Y) : c.bicollar (0, y) = c.inl (c.left (0, y)) := by
  rw [c.bicollar_of_nonpos le_rfl, neg_zero, CollarPieces.halfLineMk_zero]

/-- A point of the glued space lies in `X` away from `Y`, in `X'` away from `Y`, or on `Y`. -/
theorem exists_inl_or_inr_or_seam (p : c.Space) :
    (∃ x, (x ∉ range fun y => c.left (0, y)) ∧ p = c.inl x) ∨
      (∃ x, (x ∉ range fun y => c.right (0, y)) ∧ p = c.inr x) ∨
        ∃ y, p = c.bicollar (0, y) := by
  rcases c.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · by_cases hx : x ∈ range fun y => c.left (0, y)
    · obtain ⟨y, rfl⟩ := hx
      exact Or.inr (Or.inr ⟨y, (c.bicollar_zero y).symm⟩)
    · exact Or.inl ⟨x, hx, rfl⟩
  · by_cases hx : x ∈ range fun y => c.right (0, y)
    · obtain ⟨y, rfl⟩ := hx
      exact Or.inr (Or.inr ⟨y, by rw [c.bicollar_zero, c.inl_left_zero]⟩)
    · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)

instance instT2Space [T2Space X] [T2Space X'] : T2Space c.Space := by
  have hY : T2Space Y := c.isClosedEmbedding_left.isEmbedding.t2Space
  have h1 : ∀ x ∉ range fun y => c.left (0, y), ∀ x₂, c.inl x ≠ c.inl x₂ →
      SeparatedNhds {c.inl x} {c.inl x₂} := by
    intro x hx x₂ hne
    obtain ⟨V, W, hV, hW, hxV, hxW, hVW⟩ := t2_separation fun h => hne (congrArg c.inl h)
    obtain ⟨O, hO, rfl⟩ := c.isClosedEmbedding_inl.isInducing.isOpen_iff.1 hW
    refine ⟨_, O, c.isOpen_image_inl (hV.sdiff c.isClosed_left) fun y hy => hy.2 ⟨y, rfl⟩, hO,
      singleton_subset_iff.2 ⟨x, ⟨hxV, hx⟩, rfl⟩, singleton_subset_iff.2 hxW, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hvO
    exact Set.disjoint_left.1 hVW hv.1 hvO
  have h2 : ∀ x ∉ range fun y => c.right (0, y), ∀ x₂, c.inr x ≠ c.inr x₂ →
      SeparatedNhds {c.inr x} {c.inr x₂} := by
    intro x hx x₂ hne
    obtain ⟨V, W, hV, hW, hxV, hxW, hVW⟩ := t2_separation fun h => hne (congrArg c.inr h)
    obtain ⟨O, hO, rfl⟩ := c.isClosedEmbedding_inr.isInducing.isOpen_iff.1 hW
    refine ⟨_, O, c.isOpen_image_inr (hV.sdiff c.isClosed_right) fun y hy => hy.2 ⟨y, rfl⟩, hO,
      singleton_subset_iff.2 ⟨x, ⟨hxV, hx⟩, rfl⟩, singleton_subset_iff.2 hxW, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hvO
    exact Set.disjoint_left.1 hVW hv.1 hvO
  have h3 : ∀ x ∉ range fun y => c.left (0, y), ∀ x' ∉ range fun y => c.right (0, y),
      SeparatedNhds {c.inl x} {c.inr x'} := by
    intro x hx x' hx'
    refine ⟨_, _, c.isOpen_image_inl c.isClosed_left.isOpen_compl fun y hy => hy ⟨y, rfl⟩,
      c.isOpen_image_inr c.isClosed_right.isOpen_compl fun y hy => hy ⟨y, rfl⟩,
      singleton_subset_iff.2 ⟨x, hx, rfl⟩, singleton_subset_iff.2 ⟨x', hx', rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, -, hvw⟩
    obtain ⟨y, rfl, -⟩ := c.inl_eq_inr_iff.1 hvw.symm
    exact hv ⟨y, rfl⟩
  have h4 : ∀ p q : c.Space, p ≠ q → SeparatedNhds {p} {q} := by
    intro p q hpq
    rcases c.exists_inl_or_inr_or_seam p with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
    · rcases c.exists_inl_or_inr_or_seam q with ⟨x₂, hx₂, rfl⟩ | ⟨x₂, hx₂, rfl⟩ | ⟨y₂, rfl⟩
      · exact h1 x hx x₂ hpq
      · exact h3 x hx x₂ hx₂
      · rw [bicollar_zero] at hpq ⊢
        exact h1 x hx _ hpq
    · rcases c.exists_inl_or_inr_or_seam q with ⟨x₂, hx₂, rfl⟩ | ⟨x₂, hx₂, rfl⟩ | ⟨y₂, rfl⟩
      · exact (h3 x₂ hx₂ x hx).symm
      · exact h2 x hx x₂ hpq
      · rw [bicollar_zero, inl_left_zero] at hpq ⊢
        exact h2 x hx _ hpq
    · rcases c.exists_inl_or_inr_or_seam q with ⟨x₂, hx₂, rfl⟩ | ⟨x₂, hx₂, rfl⟩ | ⟨y₂, rfl⟩
      · rw [bicollar_zero] at hpq ⊢
        exact (h1 x₂ hx₂ _ hpq.symm).symm
      · rw [bicollar_zero, inl_left_zero] at hpq ⊢
        exact (h2 x₂ hx₂ _ hpq.symm).symm
      · obtain ⟨U, V, hU, hV, hy, hy₂, hUV⟩ := t2_separation fun h => hpq (congrArg c.bicollar h)
        exact ⟨_, _, c.isOpenEmbedding_bicollar.isOpenMap U hU,
          c.isOpenEmbedding_bicollar.isOpenMap V hV,
          singleton_subset_iff.2 (mem_image_of_mem _ hy),
          singleton_subset_iff.2 (mem_image_of_mem _ hy₂),
          disjoint_image_of_injective c.isOpenEmbedding_bicollar.injective hUV⟩
  exact t2Space_iff_disjoint_nhds.2 fun p q hpq => by
    simpa using separatedNhds_iff_disjoint.1 (h4 p q hpq)

section Smooth

/-- The map from the three pieces that carry the charts onto the glued space is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_pieceMap : IsLocalDiffeomorph I I ∞ c.pieceMap :=
  CollarPieces.isLocalDiffeomorph_gluePieceMap c.isClosedEmbedding_left c.isClosedEmbedding_right
    c.isLocalDiffeomorph_left c.injective_left c.isLocalDiffeomorph_right c.injective_right
    c.left_halfLineMk_zero c.right_halfLineMk_zero

/-- The inclusion of `X` is a local diffeomorphism away from `Y`. -/
theorem isLocalDiffeomorphAt_inl {x : X} (hx : x ∉ range fun y => c.left (0, y)) :
    IsLocalDiffeomorphAt I I ∞ c.inl x :=
  CollarPieces.isLocalDiffeomorphAt_inl_of_gluePieceMap (cs := c.instChartedSpace)
    c.isLocalDiffeomorph_pieceMap hx

/-- The inclusion of `X'` is a local diffeomorphism away from `Y`. -/
theorem isLocalDiffeomorphAt_inr {x : X'} (hx : x ∉ range fun y => c.right (0, y)) :
    IsLocalDiffeomorphAt I I ∞ c.inr x :=
  CollarPieces.isLocalDiffeomorphAt_inr_of_gluePieceMap (cs := c.instChartedSpace)
    c.isLocalDiffeomorph_pieceMap hx

/-- The two-sided collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_bicollar : IsLocalDiffeomorph (𝓘(ℝ).prod J) I ∞ c.bicollar :=
  CollarPieces.isLocalDiffeomorphAt_glueBicollar_of_gluePieceMap (cs := c.instChartedSpace)
    c.isClosedEmbedding_left c.isClosedEmbedding_right c.isLocalDiffeomorph_left c.injective_left
    c.isLocalDiffeomorph_right c.injective_right c.left_halfLineMk_zero c.right_halfLineMk_zero
    c.isLocalDiffeomorph_pieceMap

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace H'' Z] {f : c.Space → Z}

/-- **The smooth structure of the glued space.**  A map out of the glued manifold is smooth
exactly when it is smooth on `X` and on `X'` away from `Y` and smooth along the two-sided collar
of `Y`. -/
theorem contMDiff_iff :
    ContMDiff I K ∞ f ↔
      (∀ x ∉ range fun y => c.left (0, y), ContMDiffAt I K ∞ (f ∘ c.inl) x) ∧
        (∀ x ∉ range fun y => c.right (0, y), ContMDiffAt I K ∞ (f ∘ c.inr) x) ∧
          ∀ y, ContMDiffAt (𝓘(ℝ).prod J) K ∞ (f ∘ c.bicollar) (0, y) := by
  refine ⟨fun h => ⟨fun x hx => (h _).comp x (c.isLocalDiffeomorphAt_inl hx).contMDiffAt,
    fun x hx => (h _).comp x (c.isLocalDiffeomorphAt_inr hx).contMDiffAt,
    fun y => (h _).comp (0, y) (c.isLocalDiffeomorph_bicollar (0, y)).contMDiffAt⟩,
    fun ⟨h1, h2, h3⟩ p => ?_⟩
  rcases c.exists_inl_or_inr_or_seam p with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
  · exact CollarPieces.contMDiffAt_of_comp (c.isLocalDiffeomorphAt_inl hx) (h1 x hx)
  · exact CollarPieces.contMDiffAt_of_comp (c.isLocalDiffeomorphAt_inr hx) (h2 x hx)
  · exact CollarPieces.contMDiffAt_of_comp (c.isLocalDiffeomorph_bicollar (0, y)) (h3 y)

/-- A map out of the glued manifold is a local diffeomorphism exactly when it is one on `X` and on
`X'` away from `Y` and along the two-sided collar of `Y`. -/
theorem isLocalDiffeomorph_iff :
    IsLocalDiffeomorph I K ∞ f ↔
      (∀ x ∉ range fun y => c.left (0, y), IsLocalDiffeomorphAt I K ∞ (f ∘ c.inl) x) ∧
        (∀ x ∉ range fun y => c.right (0, y), IsLocalDiffeomorphAt I K ∞ (f ∘ c.inr) x) ∧
          ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ).prod J) K ∞ (f ∘ c.bicollar) (0, y) := by
  refine ⟨fun h => ⟨fun x hx => (c.isLocalDiffeomorphAt_inl hx).comp K Z (h _),
    fun x hx => (c.isLocalDiffeomorphAt_inr hx).comp K Z (h _),
    fun y => (c.isLocalDiffeomorph_bicollar (0, y)).comp K Z (h _)⟩, fun ⟨h1, h2, h3⟩ p => ?_⟩
  rcases c.exists_inl_or_inr_or_seam p with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
  · exact isLocalDiffeomorphAt_of_comp_right (c.isLocalDiffeomorphAt_inl hx) (h1 x hx)
  · exact isLocalDiffeomorphAt_of_comp_right (c.isLocalDiffeomorphAt_inr hx) (h2 x hx)
  · exact isLocalDiffeomorphAt_of_comp_right (c.isLocalDiffeomorph_bicollar (0, y)) (h3 y)

end Smooth

end Published2.CollarGluing
