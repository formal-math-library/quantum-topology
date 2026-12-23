/-
Two manifolds glued along collared boundary pieces, in any universes.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.CircleExp

/-!
# The pieces of two manifolds glued along collars

Let `A` and `B` be smooth manifolds over the same model `I`, let `N` be a manifold over `J` and
let `c₁ : [0, ∞) × N → A` and `c₂ : [0, ∞) × N → B` be collars: injective local diffeomorphisms,
with closed ends `a y = c₁ (0, y)` and `b y = c₂ (0, y)`.  The space `GluedSpace a b` obtained
from `A ⊔ B` by identifying `a y` with `b y` is covered by three openly embedded manifolds over
`I`: the pieces `A` and `B` away from the seam, and the open collar of the seam in `A`, pushed
across the seam by one unit of time.  This file shows that the transitions between them are
smooth.  The library has the same for compact `N` and types in the lowest universe
(`Canon.Lemmas.Manifold.GluedManifold`).

## Main definitions

* `Published2.CollarPieces.glueBicollar`: the two-sided collar of the seam.
* `Published2.CollarPieces.gluePieceMap`: the map from the three pieces onto the glued space.
* `Published2.CollarPieces.gluedChartedSpace`: the charted space structure of the glued space.

## Main results

* `Published2.CollarPieces.isLocalHomeomorph_gluePieceMap`, `surjective_gluePieceMap` and
  `exists_transition_gluePieceMap`: the pieces are openly embedded, cover the space and have
  smooth transitions.
* `Published2.CollarPieces.isManifold_gluedChartedSpace`: the glued space is a smooth manifold.
* `Published2.CollarPieces.isLocalDiffeomorph_gluePieceMap`: the piece map is a local
  diffeomorphism onto it.
-/

open Set Function Filter Topology Manifold
open scoped ContDiff NNReal

noncomputable section

namespace Published2.CollarPieces

/-- A map whose composite with a local diffeomorphism `q` is `C^n` at `x` is `C^n` at `q x`. -/
theorem contMDiffAt_of_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} {E'' : Type*}
    [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
    {K : ModelWithCorners 𝕜 E'' H''} {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
    {n : WithTop ℕ∞} {q : M → N} {x : M} {f : N → P} (hq : IsLocalDiffeomorphAt I J n q x)
    (hf : ContMDiffAt I K n (f ∘ q) x) : ContMDiffAt J K n f (q x) := by
  have h2 : hq.localInverse (q x) = x := hq.localInverse_left_inv hq.localInverse_mem_target
  have h3 : ContMDiffAt J K n ((f ∘ q) ∘ hq.localInverse) (q x) :=
    ContMDiffAt.comp (q x) (by rw [h2]; exact hf) hq.localInverse_contMDiffAt
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hq.localInverse_eventuallyEq_right] with y hy
  have hy' : q (hq.localInverse y) = y := hy
  rw [comp_apply, comp_apply, hy']

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The coordinates of a point of a collar `c`, after applying the real function `φ` to the
time coordinate: the point `c (t, y)` goes to `(φ t, y)`.  Off the range of `c` the value is
arbitrary. -/
def collarCoord [Nonempty N] (c : EuclideanHalfSpace 1 × N → A) (φ : ℝ → ℝ) (w : A) : ℝ × N :=
  (φ (halfLineCoord (Function.invFun c w).1), (Function.invFun c w).2)

omit [TopologicalSpace A] [TopologicalSpace N] in
/-- The coordinates of the point `c p` of a collar. -/
theorem collarCoord_apply [Nonempty N] {c : EuclideanHalfSpace 1 × N → A} (hi : Injective c)
    (φ : ℝ → ℝ) (p : EuclideanHalfSpace 1 × N) :
    collarCoord c φ (c p) = (φ (halfLineCoord p.1), p.2) := by
  simp [collarCoord, Function.leftInverse_invFun hi p]

/-- The inverse of a collar is a local diffeomorphism at every point of the collar. -/
theorem isLocalDiffeomorphAt_invFun [Nonempty N] {c : EuclideanHalfSpace 1 × N → A}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hi : Injective c)
    (p : EuclideanHalfSpace 1 × N) :
    IsLocalDiffeomorphAt I ((𝓡∂ 1).prod J) ∞ (Function.invFun c) (c p) := by
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hc p).localInverse_isLocalDiffeomorphAt ?_
  filter_upwards [(hc p).localInverse_eventuallyEq_right] with w hw
  have hw' : c ((hc p).localInverse w) = w := hw
  conv_rhs => rw [← hw']
  exact (Function.leftInverse_invFun hi _).symm

/-- The coordinate of the half line, followed by a diffeomorphism `φ` of the line, is a local
diffeomorphism at every point other than the end point. -/
theorem isLocalDiffeomorphAt_comp_halfLineCoord {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψφ : ∀ t, ψ (φ t) = t) (hφψ : ∀ s, φ (ψ s) = s)
    {p : EuclideanHalfSpace 1} (hp : 0 < halfLineCoord p) :
    IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) ∞ (fun q => φ (halfLineCoord q)) p := by
  refine ⟨{ toFun := fun q => φ (halfLineCoord q)
            invFun := fun s => halfLineMk (ψ s)
            source := {q | 0 < halfLineCoord q}
            target := ψ ⁻¹' Ioi 0
            map_source' := fun q hq => by simpa [hψφ] using hq
            map_target' := fun s hs => by simpa using hs
            left_inv' := fun q _ => by simp [hψφ]
            right_inv' := fun s hs => by
              have hs' : 0 < ψ s := hs
              simp [max_eq_left hs'.le, hφψ]
            open_source := isOpen_lt continuous_const continuous_halfLineCoord
            open_target := isOpen_Ioi.preimage hψ.continuous
            contMDiffOn_toFun := (hφ.contMDiff.comp contMDiff_halfLineCoord).contMDiffOn
            contMDiffOn_invFun := contMDiffOn_iff_halfLineCoord_comp.2
              (hψ.contMDiff.contMDiffOn.congr fun s hs => ?_) }, hp, fun _ _ => rfl⟩
  have hs' : 0 < ψ s := hs
  simp [max_eq_left hs'.le]

/-- The coordinate map of a collar, reparametrised by a diffeomorphism `φ` of the line, is a
local diffeomorphism onto its image in `ℝ × N` at every point of the collar that is not at
time `0`. -/
theorem isLocalDiffeomorphAt_collarCoord [Nonempty N] {c : EuclideanHalfSpace 1 × N → A}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hi : Injective c) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hψφ : ∀ t, ψ (φ t) = t)
    (hφψ : ∀ s, φ (ψ s) = s) {p : EuclideanHalfSpace 1 × N} (hp : 0 < halfLineCoord p.1) :
    IsLocalDiffeomorphAt I (𝓘(ℝ).prod J) ∞ (collarCoord c φ) (c p) := by
  have h1 := isLocalDiffeomorphAt_invFun hc hi p
  have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) (𝓘(ℝ).prod J) ∞
      (Prod.map (fun q => φ (halfLineCoord q)) id) p :=
    (isLocalDiffeomorphAt_comp_halfLineCoord hφ hψ hψφ hφψ hp).prodMap
      ((Diffeomorph.refl J N ∞).isLocalDiffeomorph p.2)
  have h3 : Function.invFun c (c p) = p := Function.leftInverse_invFun hi p
  exact IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × N) h1 (by rw [h3]; exact h2)

end Collar


section Glue

variable {A B N : Type*} {a : N → A} {b : N → B}
  {c₁ : EuclideanHalfSpace 1 × N → A} {c₂ : EuclideanHalfSpace 1 × N → B}

variable (a b c₁ c₂) in
/-- The two-sided collar of the seam in the space glued from `A` and `B` along the ends of the
collars `c₁` and `c₂`: the point `(s, y)` of `ℝ × N` goes to `c₁ (-s, y)` in `A` when `s ≤ 0` and
to `c₂ (s, y)` in `B` when `0 < s`. -/
def glueBicollar (p : ℝ × N) : GluedSpace a b :=
  if p.1 ≤ 0 then GluedSpace.inl a b (c₁ (halfLineMk (-p.1), p.2))
  else GluedSpace.inr a b (c₂ (halfLineMk p.1, p.2))

/-- The two-sided collar written with collars parametrised by the nonnegative reals. -/
theorem glueBicollar_eq_bicollar :
    glueBicollar a b c₁ c₂ = GluedSpace.bicollar a b (fun p : ℝ≥0 × N => c₁ (halfLineMk p.1, p.2))
      (fun p : ℝ≥0 × N => c₂ (halfLineMk p.1, p.2)) := by
  funext p
  simp [glueBicollar, GluedSpace.bicollar, Real.coe_toNNReal', halfLineMk_max_zero]

/-- On the non-positive side the two-sided collar is the first collar, run backwards. -/
theorem glueBicollar_of_nonpos {s : ℝ} (hs : s ≤ 0) (y : N) :
    glueBicollar a b c₁ c₂ (s, y) = GluedSpace.inl a b (c₁ (halfLineMk (-s), y)) := by
  simp [glueBicollar, hs]

/-- On the non-negative side the two-sided collar is the second collar. -/
theorem glueBicollar_of_nonneg (h₁ : ∀ y, c₁ (halfLineMk 0, y) = a y)
    (h₂ : ∀ y, c₂ (halfLineMk 0, y) = b y) {s : ℝ} (hs : 0 ≤ s) (y : N) :
    glueBicollar a b c₁ c₂ (s, y) = GluedSpace.inr a b (c₂ (halfLineMk s, y)) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [glueBicollar, h₁, h₂, GluedSpace.inl_seam]
  · simp [glueBicollar, not_le.2 hs]

/-- A point of the first piece lies on the two-sided collar exactly through the first collar. -/
theorem inl_eq_glueBicollar_iff (ha : Injective a) (hb : Injective b) (hi₂ : Injective c₂)
    (h₂ : ∀ y, c₂ (halfLineMk 0, y) = b y) {x : A} {s : ℝ} {y : N} :
    GluedSpace.inl a b x = glueBicollar a b c₁ c₂ (s, y) ↔
      s ≤ 0 ∧ x = c₁ (halfLineMk (-s), y) := by
  by_cases hs : s ≤ 0
  · rw [glueBicollar_of_nonpos hs, (GluedSpace.inl_injective ha hb).eq_iff]
    simp [hs]
  · simp only [glueBicollar, hs, if_false, false_and, iff_false]
    intro h
    obtain ⟨y', -, hy'⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 h
    rw [← h₂ y'] at hy'
    have h3 := congrArg (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) (hi₂ hy')
    simp only [halfLineCoord_mk, max_self] at h3
    exact hs (by rcases max_cases s 0 with ⟨h4, _⟩ | ⟨h4, h5⟩ <;> linarith)

/-- A point of the second piece lies on the two-sided collar exactly through the second
collar. -/
theorem inr_eq_glueBicollar_iff (ha : Injective a) (hb : Injective b) (hi₁ : Injective c₁)
    (h₁ : ∀ y, c₁ (halfLineMk 0, y) = a y) (h₂ : ∀ y, c₂ (halfLineMk 0, y) = b y) {z : B}
    {s : ℝ} {y : N} :
    GluedSpace.inr a b z = glueBicollar a b c₁ c₂ (s, y) ↔
      0 ≤ s ∧ z = c₂ (halfLineMk s, y) := by
  by_cases hs : 0 ≤ s
  · rw [glueBicollar_of_nonneg h₁ h₂ hs, (GluedSpace.inr_injective ha hb).eq_iff]
    simp [hs]
  · have hs' : s ≤ 0 := (not_le.1 hs).le
    simp only [glueBicollar_of_nonpos hs', hs, false_and, iff_false]
    intro h
    obtain ⟨y', hy', -⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 h.symm
    rw [← h₁ y'] at hy'
    have h3 := congrArg (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) (hi₁ hy')
    simp only [halfLineCoord_mk, max_self] at h3
    exact hs (by rcases max_cases (-s) 0 with ⟨h4, _⟩ | ⟨h4, h5⟩ <;> linarith)

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N]

/-- The two-sided collar built from two open collars is an open embedding of `ℝ × N` into the
glued space. -/
theorem isOpenEmbedding_glueBicollar (ha : Injective a) (hb : Injective b)
    (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂)
    (h₁ : ∀ y, c₁ (halfLineMk 0, y) = a y) (h₂ : ∀ y, c₂ (halfLineMk 0, y) = b y) :
    IsOpenEmbedding (glueBicollar a b c₁ c₂) := by
  rw [glueBicollar_eq_bicollar]
  have he : IsOpenEmbedding (Prod.map halfLineHomeomorph (id : N → N)) :=
    halfLineHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id
  exact GluedSpace.isOpenEmbedding_bicollar ha hb (hc₁.comp he) (hc₂.comp he)
    (fun y => by simpa using h₁ y) (fun y => by simpa using h₂ y)


end Glue

/-- The end point of the half line is the point with coordinate `0`. -/
theorem halfLineMk_zero : halfLineMk 0 = 0 :=
  halfLine_ext (by rw [halfLineCoord_mk, max_self]; rfl)

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {a : N → A} {b : N → B}
  {c₁ : EuclideanHalfSpace 1 × N → A} {c₂ : EuclideanHalfSpace 1 × N → B}

/-- The end of a collar is a closed embedding as soon as its range is closed. -/
theorem isClosedEmbedding_end (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁)
    (hi₁ : Injective c₁) (h : IsClosed (range fun y => c₁ (0, y))) :
    IsClosedEmbedding fun y => c₁ (0, y) :=
  ⟨(hc₁.isLocalHomeomorph.isOpenEmbedding_of_injective hi₁).isEmbedding.comp
    (isEmbedding_prodMkRight 0), h⟩

/-- The complement of the seam `range a`, as an open subset of the piece `A`. -/
def offSeam (a : N → A) (ha : IsClosed (range a)) : TopologicalSpace.Opens A :=
  ⟨(range a)ᶜ, ha.isOpen_compl⟩

/-- The open collar: the image under the collar `c` of the points at positive time, as an open
subset. -/
def openCollar (c : EuclideanHalfSpace 1 × N → A) (hc : IsOpenMap c) :
    TopologicalSpace.Opens A :=
  ⟨c '' {p | 0 < halfLineCoord p.1},
    hc _ (isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_fst))⟩

variable (c₁ c₂) in
/-- The map onto the glued space from the disjoint union of three open pieces: the two pieces
`A` and `B` away from the seam, with their inclusions, and the open collar of the seam in `A`,
pushed across the seam by one unit of time: its point `c₁ (t, y)` goes to the point `(1 - t, y)`
of the two-sided collar. -/
def gluePieceMap (ha : IsClosed (range a)) (hb : IsClosed (range b)) (hc : IsOpenMap c₁) :
    (offSeam a ha ⊕ offSeam b hb) ⊕ openCollar c₁ hc → GluedSpace a b :=
  Sum.elim (Sum.elim (fun x => GluedSpace.inl a b x.1) (fun z => GluedSpace.inr a b z.1))
    (fun w => glueBicollar a b c₁ c₂
      (1 - halfLineCoord (Classical.choose w.2).1, (Classical.choose w.2).2))

/-- The piece map on the point `c₁ p` of the open collar. -/
theorem gluePieceMap_inr_mk (hi₁ : Injective c₁) (ha : IsClosed (range a))
    (hb : IsClosed (range b)) (hc : IsOpenMap c₁) (p : EuclideanHalfSpace 1 × N)
    (hp : 0 < halfLineCoord p.1) :
    gluePieceMap c₁ c₂ ha hb hc (Sum.inr ⟨c₁ p, mem_image_of_mem c₁ hp⟩) =
      glueBicollar a b c₁ c₂ (1 - halfLineCoord p.1, p.2) := by
  have h : Classical.choose (⟨c₁ p, mem_image_of_mem c₁ hp⟩ : openCollar c₁ hc).2 = p :=
    hi₁ (Classical.choose_spec (⟨c₁ p, mem_image_of_mem c₁ hp⟩ : openCollar c₁ hc).2).2
  simp only [gluePieceMap, Sum.elim_inr]
  rw [h]

/-- The piece map on the open collar, through the coordinates of the collar. -/
theorem gluePieceMap_inr [Nonempty N] (hi₁ : Injective c₁) (ha : IsClosed (range a))
    (hb : IsClosed (range b)) (hc : IsOpenMap c₁) (w : openCollar c₁ hc) :
    gluePieceMap c₁ c₂ ha hb hc (Sum.inr w) =
      glueBicollar a b c₁ c₂ (collarCoord c₁ (fun t => 1 - t) w.1) := by
  have hw := Classical.choose_spec w.2
  have h : collarCoord c₁ (fun t => 1 - t) w.1 =
      (1 - halfLineCoord (Classical.choose w.2).1, (Classical.choose w.2).2) := by
    conv_lhs => rw [← hw.2]
    exact collarCoord_apply hi₁ _ _
  rw [h]
  rfl

/-- The piece map is onto the glued space. -/
theorem surjective_gluePieceMap (hi₁ : Injective c₁) (ha : IsClosed (range a))
    (hb : IsClosed (range b)) (hc : IsOpenMap c₁) (h₁ : ∀ y, c₁ (halfLineMk 0, y) = a y) :
    Surjective (gluePieceMap c₁ c₂ ha hb hc) := by
  intro x
  have key : ∀ y, ∃ p, gluePieceMap c₁ c₂ ha hb hc p = GluedSpace.inl a b (a y) := by
    intro y
    have h0 : 0 < halfLineCoord ((halfLineMk 1, y) : EuclideanHalfSpace 1 × N).1 := by simp
    refine ⟨Sum.inr ⟨c₁ (halfLineMk 1, y), mem_image_of_mem c₁ h0⟩, ?_⟩
    rw [gluePieceMap_inr_mk hi₁ ha hb hc _ h0]
    simp [glueBicollar, h₁]
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · by_cases hp : p ∈ range a
    · obtain ⟨y, rfl⟩ := hp
      exact key y
    · exact ⟨Sum.inl (Sum.inl ⟨p, hp⟩), rfl⟩
  · by_cases hq : q ∈ range b
    · obtain ⟨y, rfl⟩ := hq
      obtain ⟨p, hp⟩ := key y
      exact ⟨p, hp.trans (GluedSpace.inl_seam y)⟩
    · exact ⟨Sum.inl (Sum.inr ⟨q, hq⟩), rfl⟩

/-- The piece map is a local homeomorphism: each of the three pieces is embedded as an open
subset of the glued space. -/
theorem isLocalHomeomorph_gluePieceMap (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b)
    (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁) (hi₁ : Injective c₁)
    (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₂) (hi₂ : Injective c₂)
    (h₁ : ∀ y, c₁ (halfLineMk 0, y) = a y) (h₂ : ∀ y, c₂ (halfLineMk 0, y) = b y) :
    IsLocalHomeomorph (gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap) := by
  refine isLocalHomeomorph_sumElim (isLocalHomeomorph_sumElim ?_ ?_) ?_
  · exact (GluedSpace.isOpenEmbedding_inl_compl ha hb).isLocalHomeomorph
  · exact (GluedSpace.isOpenEmbedding_inr_compl ha hb).isLocalHomeomorph
  · intro w
    have : Nonempty N := ⟨(Classical.choose w.2).2⟩
    have hκ : IsLocalDiffeomorph I (𝓘(ℝ).prod J) ∞
        (fun w : openCollar c₁ hc₁.isOpenMap => collarCoord c₁ (fun t => 1 - t) w.1) := by
      intro w'
      obtain ⟨p, hp, hpw⟩ := w'.2
      have h := isLocalDiffeomorphAt_collarCoord hc₁ hi₁ (φ := fun t => 1 - t)
        (ψ := fun t => 1 - t) (by fun_prop) (by fun_prop) (fun t => by ring) (fun t => by ring) hp
      rw [hpw] at h
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × N)
        (isLocalDiffeomorph_subtype_val _ w') h
    have hβ : IsOpenEmbedding (glueBicollar a b c₁ c₂) :=
      isOpenEmbedding_glueBicollar ha.injective hb.injective
        (hc₁.isLocalHomeomorph.isOpenEmbedding_of_injective hi₁)
        (hc₂.isLocalHomeomorph.isOpenEmbedding_of_injective hi₂) h₁ h₂
    have hcomp := hβ.isLocalHomeomorph.comp hκ.isLocalHomeomorph
    have heq : (fun w : openCollar c₁ hc₁.isOpenMap => glueBicollar a b c₁ c₂
        (1 - halfLineCoord (Classical.choose w.2).1, (Classical.choose w.2).2)) =
        glueBicollar a b c₁ c₂ ∘ fun w : openCollar c₁ hc₁.isOpenMap =>
          collarCoord c₁ (fun t => 1 - t) w.1 :=
      funext fun w' => gluePieceMap_inr hi₁ ha.isClosed_range hb.isClosed_range _ w'
    rw [heq]
    exact hcomp w

/-- The coordinate map of the three pieces near the seam, with values in `ℝ × N`: a point
`c₁ (t, y)` of `A` off the seam goes to `(-t, y)`, a point `c₂ (t, y)` of `B` off the seam to
`(t, y)`, and the point `c₁ (t, y)` of the open collar to `(1 - t, y)`.  Where it is a local
diffeomorphism, the piece map is this coordinate followed by the two-sided collar. -/
def glueCoord [Nonempty N] (c₁ : EuclideanHalfSpace 1 × N → A)
    (c₂ : EuclideanHalfSpace 1 × N → B) (ha : IsClosed (range a)) (hb : IsClosed (range b))
    (hc : IsOpenMap c₁) : (offSeam a ha ⊕ offSeam b hb) ⊕ openCollar c₁ hc → ℝ × N :=
  Sum.elim (Sum.elim (fun u => collarCoord c₁ (fun t => -t) u.1)
    (fun v => collarCoord c₂ (fun t => t) v.1)) (fun w => collarCoord c₁ (fun t => 1 - t) w.1)

/-- At every point of the three pieces that the piece map sends into the two-sided collar, the
coordinate map is a local diffeomorphism to `ℝ × N`, and near that point the piece map is the
coordinate map followed by the two-sided collar. -/
theorem isLocalDiffeomorphAt_glueCoord [Nonempty N] (ha : IsClosedEmbedding a)
    (hb : IsClosedEmbedding b) (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁)
    (hi₁ : Injective c₁) (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₂) (hi₂ : Injective c₂)
    (h₁ : ∀ y, c₁ (halfLineMk 0, y) = a y) (h₂ : ∀ y, c₂ (halfLineMk 0, y) = b y)
    {p : (offSeam a ha.isClosed_range ⊕ offSeam b hb.isClosed_range) ⊕
      openCollar c₁ hc₁.isOpenMap}
    (hp : gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap p ∈
      range (glueBicollar a b c₁ c₂)) :
    IsLocalDiffeomorphAt I (𝓘(ℝ).prod J) ∞
        (glueCoord c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap) p ∧
      ∀ᶠ z in 𝓝 p, gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap z =
        glueBicollar a b c₁ c₂
          (glueCoord c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap z) := by
  rcases p with (u | v) | w
  · obtain ⟨⟨s, y⟩, hs⟩ := hp
    have hs' : GluedSpace.inl a b u.1 = glueBicollar a b c₁ c₂ (s, y) := hs.symm
    obtain ⟨hs0, hu⟩ := (inl_eq_glueBicollar_iff ha.injective hb.injective hi₂ h₂).1 hs'
    have hs1 : s < 0 := by
      rcases hs0.eq_or_lt with rfl | h
      · exact absurd ⟨y, by rw [hu, neg_zero]; exact (h₁ y).symm⟩ u.2
      · exact h
    have hpos : 0 < halfLineCoord ((halfLineMk (-s), y) : EuclideanHalfSpace 1 × N).1 := by
      simp [hs1]
    constructor
    · refine isLocalDiffeomorphAt_comp_inl_iff.1 (isLocalDiffeomorphAt_comp_inl_iff.1 ?_)
      have h := isLocalDiffeomorphAt_collarCoord hc₁ hi₁ (φ := fun t => -t)
        (ψ := fun t => -t) (by fun_prop) (by fun_prop) (fun t => by ring) (fun t => by ring) hpos
      rw [← hu] at h
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × N)
        (isLocalDiffeomorph_subtype_val _ u) h
    · rw [← IsOpenEmbedding.inl.map_nhds_eq, eventually_map, ← IsOpenEmbedding.inl.map_nhds_eq,
        eventually_map]
      have hopen : ∀ᶠ u' : offSeam a ha.isClosed_range in 𝓝 u, u'.1 ∈ range c₁ :=
        continuous_subtype_val.continuousAt.eventually
          (hc₁.isOpen_range.mem_nhds ⟨_, hu.symm⟩)
      filter_upwards [hopen] with u' hu'
      obtain ⟨p', hp'⟩ := hu'
      show GluedSpace.inl a b u'.1 = glueBicollar a b c₁ c₂ (collarCoord c₁ (fun t => -t) u'.1)
      rw [← hp', collarCoord_apply hi₁, glueBicollar_of_nonpos (by simp [halfLineCoord_nonneg]),
        neg_neg, halfLineMk_coord]
  · obtain ⟨⟨s, y⟩, hs⟩ := hp
    have hs' : GluedSpace.inr a b v.1 = glueBicollar a b c₁ c₂ (s, y) := hs.symm
    obtain ⟨hs0, hv⟩ := (inr_eq_glueBicollar_iff ha.injective hb.injective hi₁ h₁ h₂).1 hs'
    have hs1 : 0 < s := by
      rcases hs0.eq_or_lt with rfl | h
      · exact absurd ⟨y, by rw [hv]; exact (h₂ y).symm⟩ v.2
      · exact h
    have hpos : 0 < halfLineCoord ((halfLineMk s, y) : EuclideanHalfSpace 1 × N).1 := by
      simp [hs1]
    constructor
    · refine isLocalDiffeomorphAt_comp_inl_iff.1 (isLocalDiffeomorphAt_comp_inr_iff.1 ?_)
      have h := isLocalDiffeomorphAt_collarCoord hc₂ hi₂ (φ := fun t => t)
        (ψ := fun t => t) (by fun_prop) (by fun_prop) (fun t => rfl) (fun t => rfl) hpos
      rw [← hv] at h
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × N)
        (isLocalDiffeomorph_subtype_val _ v) h
    · rw [← IsOpenEmbedding.inl.map_nhds_eq, eventually_map, ← IsOpenEmbedding.inr.map_nhds_eq,
        eventually_map]
      have hopen : ∀ᶠ v' : offSeam b hb.isClosed_range in 𝓝 v, v'.1 ∈ range c₂ :=
        continuous_subtype_val.continuousAt.eventually
          (hc₂.isOpen_range.mem_nhds ⟨_, hv.symm⟩)
      filter_upwards [hopen] with v' hv'
      obtain ⟨p', hp'⟩ := hv'
      show GluedSpace.inr a b v'.1 = glueBicollar a b c₁ c₂ (collarCoord c₂ (fun t => t) v'.1)
      rw [← hp', collarCoord_apply hi₂, glueBicollar_of_nonneg h₁ h₂ (halfLineCoord_nonneg _),
        halfLineMk_coord]
  · obtain ⟨p₀, hp₀, hw⟩ := w.2
    constructor
    · refine isLocalDiffeomorphAt_comp_inr_iff.1 ?_
      have h := isLocalDiffeomorphAt_collarCoord hc₁ hi₁ (φ := fun t => 1 - t)
        (ψ := fun t => 1 - t) (by fun_prop) (by fun_prop) (fun t => by ring) (fun t => by ring)
        hp₀
      rw [hw] at h
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × N)
        (isLocalDiffeomorph_subtype_val _ w) h
    · rw [← IsOpenEmbedding.inr.map_nhds_eq, eventually_map]
      exact Eventually.of_forall fun w' =>
        gluePieceMap_inr hi₁ ha.isClosed_range hb.isClosed_range _ w'

/-- The identifications made by the piece map are smooth. -/
theorem exists_transition_gluePieceMap (ha : IsClosedEmbedding a)
    (hb : IsClosedEmbedding b) (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁)
    (hi₁ : Injective c₁) (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₂) (hi₂ : Injective c₂)
    (h₁ : ∀ y, c₁ (halfLineMk 0, y) = a y) (h₂ : ∀ y, c₂ (halfLineMk 0, y) = b y)
    {x y : (offSeam a ha.isClosed_range ⊕ offSeam b hb.isClosed_range) ⊕
      openCollar c₁ hc₁.isOpenMap}
    (hxy : gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap x =
      gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap y) :
    ∃ φ, ContMDiffAt I I ∞ φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x,
      gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap (φ z) =
        gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap z := by
  by_cases hx : gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap x ∈
      range (glueBicollar a b c₁ c₂)
  · obtain ⟨⟨s, y₀⟩, -⟩ := id hx
    have : Nonempty N := ⟨y₀⟩
    have hy : gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap y ∈
        range (glueBicollar a b c₁ c₂) := hxy ▸ hx
    obtain ⟨hGx, hqx⟩ := isLocalDiffeomorphAt_glueCoord ha hb hc₁ hi₁ hc₂ hi₂ h₁ h₂ hx
    obtain ⟨hGy, hqy⟩ := isLocalDiffeomorphAt_glueCoord ha hb hc₁ hi₁ hc₂ hi₂ h₁ h₂ hy
    have hinj : Injective (glueBicollar a b c₁ c₂) :=
      (isOpenEmbedding_glueBicollar ha.injective hb.injective
        (hc₁.isLocalHomeomorph.isOpenEmbedding_of_injective hi₁)
        (hc₂.isLocalHomeomorph.isOpenEmbedding_of_injective hi₂) h₁ h₂).injective
    have hG : glueCoord c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap x =
        glueCoord c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap y :=
      hinj (by rw [← hqx.self_of_nhds, ← hqy.self_of_nhds, hxy])
    exact exists_contMDiffAt_of_eventuallyEq_comp hGx hGy hG hqx hqy
  · have hy : gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap y ∉
        range (glueBicollar a b c₁ c₂) := hxy ▸ hx
    refine ⟨id, contMDiffAt_id, ?_, Eventually.of_forall fun _ => rfl⟩
    rcases x with (u | v) | w
    · rcases y with (u' | v') | w'
      · have h : u.1 = u'.1 := GluedSpace.inl_injective ha.injective hb.injective hxy
        rw [id, Subtype.ext h]
      · obtain ⟨y, hy', -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 hxy
        exact absurd ⟨y, hy'.symm⟩ u.2
      · exact absurd ⟨_, rfl⟩ hy
    · rcases y with (u' | v') | w'
      · obtain ⟨y, hy', -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 hxy.symm
        exact absurd ⟨y, hy'.symm⟩ u'.2
      · have h : v.1 = v'.1 := GluedSpace.inr_injective ha.injective hb.injective hxy
        rw [id, Subtype.ext h]
      · exact absurd ⟨_, rfl⟩ hy
    · exact absurd ⟨_, rfl⟩ hx

/-! ### Structures for which the piece map is a local diffeomorphism -/

section Structure

variable [cs : ChartedSpace H (GluedSpace a b)]

/-- For a manifold structure on the glued space for which the piece map is a local
diffeomorphism, the inclusion of the first piece is a local diffeomorphism away from the
seam. -/
theorem isLocalDiffeomorphAt_inl_of_gluePieceMap {ha : IsClosed (range a)}
    {hb : IsClosed (range b)} {hc : IsOpenMap c₁}
    (hq : IsLocalDiffeomorph I I ∞ (gluePieceMap c₁ c₂ ha hb hc)) {w : A} (hw : w ∉ range a) :
    IsLocalDiffeomorphAt I I ∞ (GluedSpace.inl a b) w := by
  have h1 : IsLocalDiffeomorphAt I I ∞ (Subtype.val : offSeam a ha → A) ⟨w, hw⟩ :=
    isLocalDiffeomorph_subtype_val _ _
  have h2 : IsLocalDiffeomorphAt I I ∞ (GluedSpace.inl a b ∘ Subtype.val)
      (⟨w, hw⟩ : offSeam a ha) :=
    isLocalDiffeomorphAt_comp_inl_iff.2
      (isLocalDiffeomorphAt_comp_inl_iff.2 (hq (Sum.inl (Sum.inl ⟨w, hw⟩))))
  exact isLocalDiffeomorphAt_of_comp_right h1 h2

/-- For a manifold structure on the glued space for which the piece map is a local
diffeomorphism, the inclusion of the second piece is a local diffeomorphism away from the
seam. -/
theorem isLocalDiffeomorphAt_inr_of_gluePieceMap {ha : IsClosed (range a)}
    {hb : IsClosed (range b)} {hc : IsOpenMap c₁}
    (hq : IsLocalDiffeomorph I I ∞ (gluePieceMap c₁ c₂ ha hb hc)) {w : B} (hw : w ∉ range b) :
    IsLocalDiffeomorphAt I I ∞ (GluedSpace.inr a b) w := by
  have h1 : IsLocalDiffeomorphAt I I ∞ (Subtype.val : offSeam b hb → B) ⟨w, hw⟩ :=
    isLocalDiffeomorph_subtype_val _ _
  have h2 : IsLocalDiffeomorphAt I I ∞ (GluedSpace.inr a b ∘ Subtype.val)
      (⟨w, hw⟩ : offSeam b hb) :=
    isLocalDiffeomorphAt_comp_inr_iff.2
      (isLocalDiffeomorphAt_comp_inl_iff.2 (hq (Sum.inl (Sum.inr ⟨w, hw⟩))))
  exact isLocalDiffeomorphAt_of_comp_right h1 h2

/-- For a manifold structure on the glued space for which the piece map is a local
diffeomorphism, the two-sided collar is a local diffeomorphism from `ℝ × N` at every point. -/
theorem isLocalDiffeomorphAt_glueBicollar_of_gluePieceMap (ha : IsClosedEmbedding a)
    (hb : IsClosedEmbedding b) (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁)
    (hi₁ : Injective c₁) (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₂) (hi₂ : Injective c₂)
    (h₁ : ∀ y, c₁ (halfLineMk 0, y) = a y) (h₂ : ∀ y, c₂ (halfLineMk 0, y) = b y)
    (hq : IsLocalDiffeomorph I I ∞
      (gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap))
    (p : ℝ × N) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod J) I ∞ (glueBicollar a b c₁ c₂) p := by
  obtain ⟨s, y⟩ := p
  have : Nonempty N := ⟨y⟩
  have key : ∀ x : (offSeam a ha.isClosed_range ⊕ offSeam b hb.isClosed_range) ⊕
      openCollar c₁ hc₁.isOpenMap,
      gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap x ∈
        range (glueBicollar a b c₁ c₂) →
      glueCoord c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap x = (s, y) →
      IsLocalDiffeomorphAt (𝓘(ℝ).prod J) I ∞ (glueBicollar a b c₁ c₂) (s, y) := by
    intro x hx hxs
    obtain ⟨hG, hqG⟩ := isLocalDiffeomorphAt_glueCoord ha hb hc₁ hi₁ hc₂ hi₂ h₁ h₂ hx
    rw [← hxs]
    exact isLocalDiffeomorphAt_of_eventually_comp_eq hG (hq x)
      (hqG.mono fun u hu => hu.symm)
  by_cases hs : s < 1
  · have h0 : 0 < halfLineCoord ((halfLineMk (1 - s), y) : EuclideanHalfSpace 1 × N).1 := by
      simp [hs]
    refine key (Sum.inr ⟨c₁ (halfLineMk (1 - s), y), mem_image_of_mem c₁ h0⟩) ⟨_, rfl⟩ ?_
    show collarCoord c₁ (fun t => 1 - t) (c₁ (halfLineMk (1 - s), y)) = (s, y)
    rw [collarCoord_apply hi₁]
    simp [max_eq_left (sub_nonneg.2 (le_of_lt hs))]
  · have hs0 : 0 < s := by linarith
    have hmem : c₂ (halfLineMk s, y) ∉ range b := by
      rintro ⟨y', hy'⟩
      rw [← h₂ y'] at hy'
      have h3 := congrArg (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) (hi₂ hy')
      simp only [halfLineCoord_mk, max_self, max_eq_left hs0.le] at h3
      linarith
    refine key (Sum.inl (Sum.inr ⟨c₂ (halfLineMk s, y), hmem⟩))
      ⟨(s, y), glueBicollar_of_nonneg h₁ h₂ hs0.le y⟩ ?_
    show collarCoord c₂ (fun t => t) (c₂ (halfLineMk s, y)) = (s, y)
    rw [collarCoord_apply hi₂]
    simp [max_eq_left hs0.le]

end Structure

/-- The charted space structure on the space glued from two manifolds `A` and `B` along the ends
`a` and `b` of the collars `c₁` and `c₂`: the charts of the three open pieces (`A` and `B` away
from the seam, and the open collar of the seam in `A` pushed across the seam), carried over by
the piece map. -/
@[instance_reducible]
def gluedChartedSpace (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b)
    (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁) (hi₁ : Injective c₁)
    (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₂) (hi₂ : Injective c₂)
    (h₁ : ∀ y, c₁ (halfLineMk 0, y) = a y) (h₂ : ∀ y, c₂ (halfLineMk 0, y) = b y) :
    ChartedSpace H (GluedSpace a b) :=
  (isLocalHomeomorph_gluePieceMap ha hb hc₁ hi₁ hc₂ hi₂ h₁ h₂).chartedSpace
    (surjective_gluePieceMap hi₁ _ _ _ h₁)

section Glued

variable [IsManifold I ∞ A] [IsManifold I ∞ B] (ha : IsClosedEmbedding a)
  (hb : IsClosedEmbedding b) (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁)
  (hi₁ : Injective c₁) (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₂) (hi₂ : Injective c₂)
  (h₁ : ∀ y, c₁ (halfLineMk 0, y) = a y) (h₂ : ∀ y, c₂ (halfLineMk 0, y) = b y)

/-- The space glued from two smooth manifolds along the ends of two collars is a smooth
manifold. -/
theorem isManifold_gluedChartedSpace :
    @IsManifold ℝ _ E _ _ H _ I ∞ (GluedSpace a b) _
      (gluedChartedSpace ha hb hc₁ hi₁ hc₂ hi₂ h₁ h₂) :=
  (isLocalHomeomorph_gluePieceMap ha hb hc₁ hi₁ hc₂ hi₂ h₁
    h₂).isManifold_chartedSpaceOfRightInverse
      (surjective_gluePieceMap hi₁ _ _ _ h₁).hasRightInverse.choose_spec
      fun _ _ hxy => exists_transition_gluePieceMap ha hb hc₁ hi₁ hc₂ hi₂ h₁ h₂ hxy

/-- The piece map is a local diffeomorphism onto the glued manifold. -/
theorem isLocalDiffeomorph_gluePieceMap :
    @IsLocalDiffeomorph ℝ _ E _ _ E _ _ H _ H _ I I _ _ _ (GluedSpace a b) _
      (gluedChartedSpace ha hb hc₁ hi₁ hc₂ hi₂ h₁ h₂) ∞
      (gluePieceMap c₁ c₂ ha.isClosed_range hb.isClosed_range hc₁.isOpenMap) :=
  @IsLocalHomeomorph.isLocalDiffeomorph_of_chartedSpaceOfRightInverse ℝ _ E _ _ H _ I ∞ _ _ _ _
    (GluedSpace a b) _ (gluedChartedSpace ha hb hc₁ hi₁ hc₂ hi₂ h₁ h₂) _
    (isLocalHomeomorph_gluePieceMap ha hb hc₁ hi₁ hc₂ hi₂ h₁ h₂) _
    (surjective_gluePieceMap hi₁ _ _ _ h₁).hasRightInverse.choose_spec rfl
    fun _ _ hxy => exists_transition_gluePieceMap ha hb hc₁ hi₁ hc₂ hi₂ h₁ h₂ hxy

end Glued

end Pieces

end Published2.CollarPieces
