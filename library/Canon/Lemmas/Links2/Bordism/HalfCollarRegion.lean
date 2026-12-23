/-
A compact region of a manifold with a collared frontier, as a bordism.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.Unbend
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ElimCollar

/-!
# Compact regions with a collared frontier

Let `X` be an oriented manifold, possibly with boundary, and `g` a continuous function on `X`.  Let
`η : [0, ∞) × L → X` be a collar of the level set `g = 0` in the region `0 ≤ g`: for `t < δ` it is
smooth and injective with bijective differentials, `g (η (t, y)) = t`, and it covers the points with
`0 ≤ g < δ`.  Suppose that the region `0 ≤ g` is compact and that `X` has no boundary points where
`0 < g`.  This file makes the region into a bordism with the end `L`.

Only the side `0 ≤ g` of the collar matters, so the level set `g = 0` may be a part of the boundary
of `X`.  For a collar that extends to both sides this is `BordismB.exists_incoming_of_bicollar`,
whose construction is followed here: the region is the union of the open subset `0 < g` of `X` and
of the collar, squeezed by a profile `κ`, and its charts are pushed forward from these two pieces.

## Main definitions

* `Published2.HalfCollarRegion o L`: the data `g`, `η`, `δ` and the profile `κ`.
* `Published2.HalfCollarRegion.bordism`: the region `0 ≤ g` as a bordism.

## Main results

* `Published2.exists_bordism_of_collars`: the statement without the auxiliary profile, for a
  frontier with an incoming and an outgoing part.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology

noncomputable section

namespace Published2

open BordismB Manifold

variable {m : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {L : ClosedOrientedManifold m}

/-- Data for making the region `0 ≤ g` of an oriented manifold `X` into a bordism: a height
function `g` on `X` whose region `0 ≤ g` is compact and has no boundary point of `X` off the
level set `g = 0`, a collar `η : [0, ∞) × L → X` of that level set in the region, defined and
injective for `t < δ`, on which `g` is the first coordinate, and a profile `κ`, the identity near
`0` and with values less than `δ`, which reparametrises the collar. -/
structure HalfCollarRegion (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    (L : ClosedOrientedManifold m) where
  /-- The collar of the level set. -/
  η : EuclideanHalfSpace 1 × L.carrier → X
  /-- The height function. -/
  g : X → ℝ
  /-- The width of the collar. -/
  δ : ℝ
  /-- The profile of the collar of the region. -/
  κ : ℝ → ℝ
  /-- The profile is the identity up to this time. -/
  a : ℝ
  continuous_g : Continuous g
  isCompact : IsCompact {x | 0 ≤ g x}
  isInteriorPoint : ∀ x, 0 < g x → (𝓡∂ (m + 1)).IsInteriorPoint x
  contMDiffAt_η : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ η p
  bijective_mfderiv_η : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) η p)
  injOn_η : Set.InjOn η {p | p.1.1 0 < δ}
  preservesAt_η : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
    (halfLine.prod L.orientation).PreservesAt o η p
  g_η : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ → g (η p) = p.1.1 0
  cover : ∀ x, 0 ≤ g x → g x < δ → x ∈ η '' {p | p.1.1 0 < δ}
  contDiff_κ : ContDiff ℝ ∞ κ
  deriv_κ_pos : ∀ t, 0 < deriv κ t
  a_pos : 0 < a
  κ_of_le : ∀ t, t ≤ a → κ t = t
  κ_lt : ∀ t, κ t < δ

namespace HalfCollarRegion

open BicollarCut (Collar collarDiffeo)

variable (D : HalfCollarRegion o L)

/-- The profile is strictly increasing. -/
theorem strictMono_κ : StrictMono D.κ := strictMono_of_deriv_pos D.deriv_κ_pos

/-- The profile vanishes at `0`. -/
theorem κ_zero : D.κ 0 = 0 := D.κ_of_le 0 D.a_pos.le

/-- The profile is nonnegative on `[0, ∞)`. -/
theorem κ_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D.κ t := by
  rw [← D.κ_zero]
  exact D.strictMono_κ.monotone ht

/-- The profile is positive exactly at positive times. -/
theorem κ_pos_iff {t : ℝ} : 0 < D.κ t ↔ 0 < t := by
  have h := D.strictMono_κ.lt_iff_lt (a := 0) (b := t)
  rw [D.κ_zero] at h
  exact h

/-- The underlying space of the region: the points of `X` with `0 ≤ g`. -/
def Carrier : Type := {x : X // 0 ≤ D.g x}

/-- The region carries the topology induced from the manifold. -/
instance : TopologicalSpace D.Carrier := instTopologicalSpaceSubtype

/-- The region is a Hausdorff space when the manifold is. -/
instance [T2Space X] : T2Space D.Carrier := inferInstanceAs (T2Space {x : X // 0 ≤ D.g x})

/-- The region is compact. -/
instance : CompactSpace D.Carrier := isCompact_iff_compactSpace.1 D.isCompact

/-- The inclusion of the region into the manifold. -/
def incl (x : D.Carrier) : X := Subtype.val x

/-- The point of the region given by a point of the manifold with `0 ≤ g`. -/
def point (w : X) (h : 0 ≤ D.g w) : D.Carrier := ⟨w, h⟩

/-- The height function is nonnegative on the region. -/
theorem g_incl_nonneg (x : D.Carrier) : 0 ≤ D.g (D.incl x) := Subtype.property x

/-- The inclusion of the region is injective. -/
theorem injective_incl : Injective D.incl := Subtype.val_injective

/-- The inclusion of the region is continuous. -/
theorem continuous_incl : Continuous D.incl := continuous_subtype_val

/-- The image of the region is the set where the height function is nonnegative. -/
theorem range_incl : range D.incl = {x | 0 ≤ D.g x} := Subtype.range_coe

/-- A map into the region is continuous when its composite with the inclusion is. -/
theorem continuous_of_incl {A : Type*} [TopologicalSpace A] {f : A → D.Carrier}
    (h : Continuous fun a => D.incl (f a)) : Continuous f :=
  IsEmbedding.subtypeVal.continuous_iff.2 h

/-- The squeeze `(t, y) ↦ (κ t, y)` of `[0, ∞) × L`. -/
def squeeze : EuclideanHalfSpace 1 × L.carrier → EuclideanHalfSpace 1 × L.carrier :=
  Prod.map (halfLineMap D.κ) id

/-- The first coordinate of the squeeze. -/
theorem coord_squeeze (p : EuclideanHalfSpace 1 × L.carrier) :
    (D.squeeze p).1.1 0 = D.κ (p.1.1 0) :=
  halfLineCoord_mk_of_nonneg (D.κ_nonneg (halfLineCoord_nonneg p.1))

/-- The squeeze is the identity near the end. -/
theorem squeeze_of_le {p : EuclideanHalfSpace 1 × L.carrier} (h : p.1.1 0 ≤ D.a) :
    D.squeeze p = p := by
  refine Prod.ext (halfLine_ext ?_) rfl
  exact (D.coord_squeeze p).trans (D.κ_of_le _ h)

/-- The squeeze is a local diffeomorphism. -/
theorem isLocalDiffeomorph_squeeze :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ D.squeeze :=
  isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos D.contDiff_κ D.deriv_κ_pos D.κ_zero

/-- The collar, reparametrised by the profile: `(t, y) ↦ η (κ t, y)`. -/
def halfCollar : EuclideanHalfSpace 1 × L.carrier → X := D.η ∘ D.squeeze

/-- The squeeze has values in the domain of the collar. -/
theorem squeeze_lt (p : EuclideanHalfSpace 1 × L.carrier) : (D.squeeze p).1.1 0 < D.δ := by
  rw [coord_squeeze]
  exact D.κ_lt _

/-- The height of a point of the reparametrised collar. -/
theorem g_halfCollar (p : EuclideanHalfSpace 1 × L.carrier) :
    D.g (D.halfCollar p) = D.κ (p.1.1 0) :=
  (D.g_η _ (D.squeeze_lt p)).trans (D.coord_squeeze p)

/-- The reparametrised collar is injective. -/
theorem injective_halfCollar : Injective D.halfCollar := by
  intro p q h
  have h1 := D.injOn_η (D.squeeze_lt p) (D.squeeze_lt q) h
  have h2 := congrArg (fun p : EuclideanHalfSpace 1 × L.carrier => p.1.1 0) h1
  simp only [coord_squeeze] at h2
  exact Prod.ext (halfLine_ext (D.strictMono_κ.injective h2)) (Prod.mk.inj h1).2

/-- Near the boundary the reparametrised collar is the given one. -/
theorem halfCollar_of_le {p : EuclideanHalfSpace 1 × L.carrier} (h : p.1.1 0 ≤ D.a) :
    D.halfCollar p = D.η p := by
  rw [halfCollar, comp_apply, D.squeeze_of_le h]

/-- The reparametrised collar is smooth. -/
theorem contMDiff_halfCollar :
    ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ D.halfCollar := fun p =>
  (D.contMDiffAt_η _ (D.squeeze_lt p)).comp p (D.isLocalDiffeomorph_squeeze.contMDiff p)

/-- The differential of the reparametrised collar is bijective. -/
theorem bijective_mfderiv_halfCollar (p : EuclideanHalfSpace 1 × L.carrier) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) D.halfCollar p) := by
  rw [halfCollar, mfderiv_comp p ((D.contMDiffAt_η _ (D.squeeze_lt p)).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_squeeze.contMDiff p).mdifferentiableAt (by simp))]
  exact (D.bijective_mfderiv_η _ (D.squeeze_lt p)).comp
    ((D.isLocalDiffeomorph_squeeze p).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- Away from the end the reparametrised collar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_halfCollar {p : EuclideanHalfSpace 1 × L.carrier}
    (hp : 0 < p.1.1 0) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ D.halfCollar p := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
    (Eventually.of_forall D.contMDiff_halfCollar) (D.bijective_mfderiv_halfCollar p)
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have h1 : p ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary (EuclideanHalfSpace 1 × L.carrier) := hb
  rw [ModelWithCorners.boundary_of_boundaryless_right] at h1
  exact hp.ne' ((mem_boundary_euclideanHalfSpace_iff _).1 h1.1)

/-- The reparametrised collar preserves orientation. -/
theorem preserves_halfCollar : (halfLine.prod L.orientation).Preserves o D.halfCollar := fun p =>
  Orientation.PreservesAt.comp (D.preservesAt_η _ (D.squeeze_lt p))
    (Orientation.preserves_prodMap_halfLineMap L.orientation D.contDiff_κ D.deriv_κ_pos
      D.a_pos D.κ_of_le p)
    ((D.contMDiffAt_η _ (D.squeeze_lt p)).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_squeeze.contMDiff p).mdifferentiableAt (by simp))

/-- The open part of the manifold where the height function is positive. -/
def upper : TopologicalSpace.Opens X :=
  ⟨{x | 0 < D.g x}, isOpen_lt continuous_const D.continuous_g⟩

/-- The inclusion of the open part `0 < g` into the region. -/
def upperMap (u : D.upper) : D.Carrier := D.point u.1 (le_of_lt u.2)

/-- The collar of the end of the region, on the space charted over the half space. -/
def collarMap (c : Collar L) : D.Carrier :=
  D.point (D.halfCollar ((collarDiffeo L).symm c)) (by
    rw [D.g_halfCollar]
    exact D.κ_nonneg (halfLineCoord_nonneg _))

/-- The collar of the end, followed by the inclusion into the manifold. -/
theorem incl_collarMap (c : Collar L) :
    D.incl (D.collarMap c) = D.halfCollar ((collarDiffeo L).symm c) := rfl

/-- The collar of the end is injective. -/
theorem injective_collarMap : Injective D.collarMap := fun _ _ h =>
  (collarDiffeo L).symm.injective (D.injective_halfCollar (congrArg D.incl h))

/-- The collar of the end is continuous. -/
theorem continuous_collarMap : Continuous D.collarMap :=
  D.continuous_of_incl
    (D.contMDiff_halfCollar.continuous.comp (collarDiffeo L).symm.continuous)

/-- The inclusion of the open part `0 < g` into the region is an open embedding. -/
theorem isOpenEmbedding_upperMap : IsOpenEmbedding D.upperMap := by
  have h1 : IsOpenEmbedding (D.incl ∘ D.upperMap) := D.upper.isOpen.isOpenEmbedding_subtypeVal
  refine (isOpenEmbedding_iff _).2 ⟨IsEmbedding.of_comp
    (D.continuous_of_incl continuous_subtype_val) D.continuous_incl h1.isEmbedding, ?_⟩
  have hr : range D.upperMap = {x | 0 < D.g (D.incl x)} := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact u.2
    · intro hx
      exact ⟨⟨D.incl x, hx⟩, D.injective_incl rfl⟩
  rw [hr]
  exact isOpen_lt continuous_const (D.continuous_g.comp D.continuous_incl)

/-- The points of the region that are lower than some value of the profile are on the collar. -/
theorem exists_collarMap_eq {x : D.Carrier} {T : ℝ} (hx : D.g (D.incl x) < D.κ T) :
    ∃ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < T ∧ D.κ (p.1.1 0) = D.g (D.incl x) ∧
      D.collarMap (collarDiffeo L p) = x := by
  obtain ⟨q, hq, hqx⟩ := D.cover _ (D.g_incl_nonneg x) (hx.trans (D.κ_lt T))
  have hT : 0 ≤ T := by
    by_contra hT
    have h1 := D.strictMono_κ (not_le.1 hT)
    rw [D.κ_zero] at h1
    exact absurd ((D.g_incl_nonneg x).trans_lt hx) h1.not_gt
  obtain ⟨t, ht, hκt⟩ : D.g (D.incl x) ∈ D.κ '' Icc 0 T :=
    intermediate_value_Icc hT D.contDiff_κ.continuous.continuousOn
      ⟨D.κ_zero.le.trans (D.g_incl_nonneg x), hx.le⟩
  have h0 : (halfLineMk t).1 0 = t := halfLineCoord_mk_of_nonneg ht.1
  have hq1 : q.1.1 0 = D.κ t := by
    rw [hκt, ← hqx, D.g_η q hq]
  refine ⟨(halfLineMk t, q.2), ?_, ?_, D.injective_incl ?_⟩
  · rw [← D.strictMono_κ.lt_iff_lt, h0, hκt]
    exact hx
  · rw [h0, hκt]
  · rw [incl_collarMap, Diffeomorph.symm_apply_apply, ← hqx]
    refine congrArg D.η (Prod.ext (halfLine_ext ?_) rfl)
    change (D.squeeze (halfLineMk t, q.2)).1.1 0 = q.1.1 0
    rw [coord_squeeze, hq1, h0]

variable [T2Space X]

/-- The collar of the end is an open map. -/
theorem isOpenMap_collarMap : IsOpenMap D.collarMap := by
  intro U hU
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨c, hc, rfl⟩
  set T := ((collarDiffeo L).symm c).1.1 0 + 1 with hT
  have hcont : Continuous fun c : Collar L => ((collarDiffeo L).symm c).1.1 0 :=
    continuous_halfLineCoord.comp (continuous_fst.comp (collarDiffeo L).symm.continuous)
  have hK : IsCompact {c : Collar L | ((collarDiffeo L).symm c).1.1 0 ≤ T} := by
    have h1 : IsCompact {p : EuclideanHalfSpace 1 × L.carrier | p.1.1 0 ≤ T} := by
      have h2 : {p : EuclideanHalfSpace 1 × L.carrier | p.1.1 0 ≤ T} ⊆
          (fun q : ℝ × L.carrier => (halfLineMk q.1, q.2)) '' (Icc 0 T ×ˢ univ) := fun p hp =>
        ⟨(p.1.1 0, p.2), ⟨⟨halfLineCoord_nonneg p.1, hp⟩, mem_univ _⟩,
          Prod.ext (halfLineMk_coord p.1) rfl⟩
      refine ((isCompact_Icc.prod isCompact_univ).image ((continuous_halfLineMk.comp
        continuous_fst).prodMk continuous_snd)).of_isClosed_subset ?_ h2
      exact isClosed_le (continuous_halfLineCoord.comp continuous_fst) continuous_const
    have h2 := h1.image (collarDiffeo L).continuous
    refine h2.of_isClosed_subset (isClosed_le hcont continuous_const) fun c hc =>
      ⟨(collarDiffeo L).symm c, hc, (collarDiffeo L).apply_symm_apply c⟩
  have hcl : IsClosed (D.collarMap '' ({c | ((collarDiffeo L).symm c).1.1 0 ≤ T} \ U)) :=
    ((hK.diff hU).image D.continuous_collarMap).isClosed
  have hopen : IsOpen {x : D.Carrier | D.g (D.incl x) < D.κ T} :=
    isOpen_lt (D.continuous_g.comp D.continuous_incl) continuous_const
  refine mem_of_superset ((hopen.inter hcl.isOpen_compl).mem_nhds ⟨?_, ?_⟩) ?_
  · change D.g (D.halfCollar ((collarDiffeo L).symm c)) < D.κ T
    rw [D.g_halfCollar]
    exact D.strictMono_κ (by rw [hT]; exact lt_add_one _)
  · rintro ⟨c', hc', he⟩
    exact hc'.2 (D.injective_collarMap he ▸ hc)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨p, hp, -, rfl⟩ := D.exists_collarMap_eq hx
    by_contra hcon
    refine hx' ⟨collarDiffeo L p, ⟨?_, fun hU => hcon ⟨_, hU, rfl⟩⟩, rfl⟩
    change ((collarDiffeo L).symm (collarDiffeo L p)).1.1 0 ≤ T
    rw [Diffeomorph.symm_apply_apply]
    exact hp.le

/-- The map from the disjoint union of the open part `0 < g` and of the collar of the end onto the
region. -/
def pieceMap : D.upper ⊕ Collar L → D.Carrier := Sum.elim D.upperMap D.collarMap

omit [T2Space X] in
/-- The pieces cover the region. -/
theorem surjective_pieceMap : Surjective D.pieceMap := by
  intro x
  rcases (D.g_incl_nonneg x).lt_or_eq with hx | hx
  · exact ⟨Sum.inl ⟨D.incl x, hx⟩, D.injective_incl rfl⟩
  · obtain ⟨p, -, -, hp⟩ := D.exists_collarMap_eq (x := x) (T := 1) (by
      rw [← hx]
      exact D.κ_pos_iff.2 one_pos)
    exact ⟨Sum.inr _, hp⟩

/-- The map from the pieces onto the region is a local homeomorphism. -/
theorem isLocalHomeomorph_pieceMap : IsLocalHomeomorph D.pieceMap :=
  isLocalHomeomorph_sumElim D.isOpenEmbedding_upperMap.isLocalHomeomorph
    (IsOpenEmbedding.of_continuous_injective_isOpenMap D.continuous_collarMap
      D.injective_collarMap D.isOpenMap_collarMap).isLocalHomeomorph

omit [T2Space X] in
/-- The map from the pieces onto the region, followed by the inclusion into the manifold, is
smooth. -/
theorem contMDiff_incl_pieceMap :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) := by
  have h : D.incl ∘ D.pieceMap = Sum.elim (Subtype.val : D.upper → X)
      (D.halfCollar ∘ (collarDiffeo L).symm) := by
    funext z
    cases z <;> rfl
  rw [h]
  exact ContMDiff.sumElim contMDiff_subtype_val
    (D.contMDiff_halfCollar.comp (collarDiffeo L).symm.contMDiff)

omit [T2Space X] in
/-- On the open part `0 < g`, the map from the pieces into the manifold is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl_pieceMap_inl (u : D.upper) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) (Sum.inl u) :=
  (isLocalDiffeomorphAt_comp_inl_iff (f := D.incl ∘ D.pieceMap) (x := u)).1
    (isLocalDiffeomorph_subtype_val D.upper u)

omit [T2Space X] in
/-- At two distinct points of the pieces with the same image, the map from the pieces into the
manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl_pieceMap_of_ne {x y : D.upper ⊕ Collar L}
    (h : D.pieceMap x = D.pieceMap y) (hne : x ≠ y) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) x := by
  rcases x with u | c
  · exact D.isLocalDiffeomorphAt_incl_pieceMap_inl u
  · rcases y with u | c'
    · have h1 : 0 < D.κ (((collarDiffeo L).symm c).1.1 0) := by
        rw [← D.g_halfCollar]
        have h2 : 0 < D.g (D.incl (D.pieceMap (Sum.inl u))) := u.2
        rwa [← h] at h2
      exact (isLocalDiffeomorphAt_comp_inr_iff (f := D.incl ∘ D.pieceMap) (x := c)).1
        (IsLocalDiffeomorphAt.comp _ _ ((collarDiffeo L).symm.isLocalDiffeomorph c)
          (D.isLocalDiffeomorphAt_halfCollar (D.κ_pos_iff.1 h1)))
    · exact absurd (congrArg Sum.inr (D.injective_collarMap h)) hne

/-- The orientation of the pieces: the orientation of the manifold on the open part `0 < g`, and
the product orientation on the collar of the end. -/
def pieceOrientation : Orientation (𝓡∂ (m + 1)) (D.upper ⊕ Collar L) :=
  (o.restrictOpens D.upper).sum
    (ProdOverHalfSpace.orientation m (halfLine.prod L.orientation))

omit [T2Space X] in
/-- The map from the pieces into the manifold preserves orientation. -/
theorem preserves_incl_pieceMap :
    D.pieceOrientation.Preserves o (D.incl ∘ D.pieceMap) := by
  refine (Orientation.preserves_sum_iff _ _ _ _).2 ⟨o.restrictOpens_preserves D.upper, fun c => ?_⟩
  exact Orientation.PreservesAt.comp (g := D.halfCollar) (f := (collarDiffeo L).symm)
    (D.preserves_halfCollar _) (ModelChange.preserves_equiv_symm _ _ _ c)
    ((D.contMDiff_halfCollar _).mdifferentiableAt (by simp))
    (((collarDiffeo L).symm.contMDiff c).mdifferentiableAt (by simp))

omit [T2Space X] in
/-- The identifications made by the map from the pieces onto the region are smooth and preserve
orientation. -/
theorem exists_transition_pieceMap {x y : D.upper ⊕ Collar L} (h : D.pieceMap x = D.pieceMap y) :
    ∃ φ : D.upper ⊕ Collar L → D.upper ⊕ Collar L,
      ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ x ∧ φ x = y ∧
        (∀ᶠ z in 𝓝 x, D.pieceMap (φ z) = D.pieceMap z) ∧
          D.pieceOrientation.PreservesAt D.pieceOrientation φ x := by
  classical
  by_cases hne : x = y
  · subst hne
    exact ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl,
      Orientation.preservesAt_id _ _⟩
  · let ι : X → D.Carrier := fun w =>
      if hw : 0 ≤ D.g w then D.point w hw else D.pieceMap x
    have hι : ∀ z, D.pieceMap z = ι ((D.incl ∘ D.pieceMap) z) := fun z => by
      simp only [ι, comp_apply, dif_pos (D.g_incl_nonneg _)]
      rfl
    exact exists_preservesAt_transition (by simp)
      (D.isLocalDiffeomorphAt_incl_pieceMap_of_ne h hne)
      (D.isLocalDiffeomorphAt_incl_pieceMap_of_ne h.symm (Ne.symm hne))
      (congrArg D.incl h) hι (D.preserves_incl_pieceMap x) (D.preserves_incl_pieceMap y)

omit [T2Space X] in
/-- The identifications made by the map from the pieces onto the region are smooth. -/
theorem hasContMDiffTransitions_pieceMap :
    HasContMDiffTransitions (𝓡∂ (m + 1)) ∞ D.pieceMap := fun _ _ h => by
  obtain ⟨φ, h1, h2, h3, -⟩ := D.exists_transition_pieceMap h
  exact ⟨φ, h1, h2, h3⟩

/-- The charts of the region: those of the open part `0 < g` of the manifold and those of the
collar of the end. -/
instance : ChartedSpace (EuclideanHalfSpace (m + 1)) D.Carrier :=
  D.isLocalHomeomorph_pieceMap.chartedSpace D.surjective_pieceMap

/-- The region is a smooth manifold with boundary. -/
instance : IsManifold (𝓡∂ (m + 1)) ∞ D.Carrier :=
  isManifold_chartedSpace _ _ D.hasContMDiffTransitions_pieceMap

/-- The map from the pieces onto the region is a local diffeomorphism. -/
theorem isLocalDiffeomorph_pieceMap :
    IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.pieceMap :=
  isLocalDiffeomorph_chartedSpace _ _ D.hasContMDiffTransitions_pieceMap

/-- There is an orientation of the region which restricts to the orientation of the manifold on the
open part `0 < g` and to the product orientation on the collar of the end. -/
theorem exists_orientation : ∃ o' : Orientation (𝓡∂ (m + 1)) D.Carrier,
    D.pieceOrientation.Preserves o' D.pieceMap :=
  (Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    D.pieceOrientation D.isLocalDiffeomorph_pieceMap D.surjective_pieceMap fun x y h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := D.exists_transition_pieceMap h
      exact ⟨φ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩).exists

/-- The orientation of the region. -/
def orientation : Orientation (𝓡∂ (m + 1)) D.Carrier := D.exists_orientation.choose

/-- The map from the pieces onto the region preserves orientation. -/
theorem preserves_pieceMap : D.pieceOrientation.Preserves D.orientation D.pieceMap :=
  D.exists_orientation.choose_spec

/-- The inclusion of the region into the manifold is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.incl :=
  (D.isLocalDiffeomorph_pieceMap.contMDiff_comp_iff D.surjective_pieceMap).1
    D.contMDiff_incl_pieceMap

/-- The inclusion of the region into the manifold preserves orientation. -/
theorem preserves_incl : D.orientation.Preserves o D.incl := by
  intro x
  obtain ⟨w, rfl⟩ := D.surjective_pieceMap x
  exact Orientation.PreservesAt.of_comp_right (j := D.pieceMap) (ψ := D.incl)
    (D.preserves_pieceMap w) (D.preserves_incl_pieceMap w)
    ((D.contMDiff_incl _).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_pieceMap.contMDiff _).mdifferentiableAt (by simp))

/-- The collar of the end of the region: `(t, y) ↦ η (κ t, y)`. -/
def inCollar (p : EuclideanHalfSpace 1 × L.carrier) : D.Carrier := D.collarMap (collarDiffeo L p)

omit [T2Space X] in
/-- The collar of the end, seen in the manifold. -/
theorem incl_inCollar (p : EuclideanHalfSpace 1 × L.carrier) :
    D.incl (D.inCollar p) = D.halfCollar p := by
  rw [inCollar, incl_collarMap, Diffeomorph.symm_apply_apply]

/-- The collar of the end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ D.inCollar := fun p =>
  IsLocalDiffeomorphAt.comp _ _ ((collarDiffeo L).isLocalDiffeomorph p)
    ((isLocalDiffeomorphAt_comp_inr_iff (f := D.pieceMap) (x := collarDiffeo L p)).2
      (D.isLocalDiffeomorph_pieceMap _))

/-- The collar of the end preserves orientation. -/
theorem preserves_inCollar : (halfLine.prod L.orientation).Preserves D.orientation D.inCollar := by
  intro p
  have h2 : (ProdOverHalfSpace.orientation m (halfLine.prod L.orientation)).PreservesAt
      D.orientation D.collarMap (collarDiffeo L p) :=
    ((Orientation.preserves_sum_iff _ _ _ _).1 D.preserves_pieceMap).2 (collarDiffeo L p)
  have h3 : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.collarMap (collarDiffeo L p) :=
    (isLocalDiffeomorphAt_comp_inr_iff (f := D.pieceMap) (x := collarDiffeo L p)).2
      (D.isLocalDiffeomorph_pieceMap _)
  exact Orientation.PreservesAt.comp (g := D.collarMap) (f := collarDiffeo L) h2
    (ModelChange.preserves_equiv _ _ _ p) (h3.mdifferentiableAt (by simp))
    (((collarDiffeo L).contMDiff p).mdifferentiableAt (by simp))

/-- The differential of the inclusion of the region into the manifold is bijective. -/
theorem bijective_mfderiv_incl (x : D.Carrier) :
    Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) D.incl x) := by
  obtain ⟨u | c, rfl⟩ := D.surjective_pieceMap x
  · exact ((isLocalDiffeomorphAt_of_comp_right (D.isLocalDiffeomorph_pieceMap (Sum.inl u))
      (D.isLocalDiffeomorphAt_incl_pieceMap_inl u)).mfderivToContinuousLinearEquiv
        (by simp)).bijective
  · obtain ⟨p, rfl⟩ := (collarDiffeo L).surjective c
    change Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) D.incl (D.inCollar p))
    refine bijective_mfderiv_of_comp_isLocalDiffeomorphAt (D.isLocalDiffeomorph_inCollar p)
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) ((D.contMDiff_incl _).mdifferentiableAt (by simp)) ?_
    rw [show D.incl ∘ D.inCollar = D.halfCollar from funext D.incl_inCollar]
    exact D.bijective_mfderiv_halfCollar p

/-- The boundary of the region is its end. -/
theorem boundary_eq :
    (𝓡∂ (m + 1)).boundary D.Carrier = D.inCollar '' {p | p.1.1 0 = 0} := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  ext x
  constructor
  · intro hx
    rcases (D.g_incl_nonneg x).lt_or_eq with h0 | h0
    · have h1 := ((isLocalDiffeomorphAt_of_comp_right (j := D.pieceMap) (ψ := D.incl)
        (w := Sum.inl ⟨D.incl x, h0⟩) (D.isLocalDiffeomorph_pieceMap _)
        (D.isLocalDiffeomorphAt_incl_pieceMap_inl _)).isBoundaryPoint_iff hn).1 hx
      exact absurd h1 (((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (D.isInteriorPoint _ h0))
    · obtain ⟨p, -, hp, rfl⟩ := D.exists_collarMap_eq (x := x) (T := 1) (by
        rw [← h0]
        exact D.κ_pos_iff.2 one_pos)
      exact ⟨p, D.strictMono_κ.injective (hp.trans (h0.symm.trans D.κ_zero.symm)), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ((D.isLocalDiffeomorph_inCollar p).isBoundaryPoint_iff hn).1
      (isBoundaryPoint_halfLine_prod hp)

/-- The region `0 ≤ g`, as a bordism from its end `L` to an empty manifold `N`. -/
def bordism (N : ClosedOrientedManifold m) [IsEmpty N.carrier] : BordismB L N where
  carrier := D.Carrier
  orientation := D.orientation
  inCollar := D.inCollar
  outCollar p := isEmptyElim p.2
  isLocalDiffeomorph_inCollar := D.isLocalDiffeomorph_inCollar
  injective_inCollar := D.injective_collarMap.comp (collarDiffeo L).injective
  preserves_inCollar := D.preserves_inCollar
  isLocalDiffeomorph_outCollar p := isEmptyElim p.2
  injective_outCollar p := isEmptyElim p.2
  reverses_outCollar p := isEmptyElim p.2
  disjoint_range := by
    rw [Set.disjoint_right]
    rintro _ ⟨p, -⟩
    exact isEmptyElim p.2
  boundary_eq := by
    rw [D.boundary_eq]
    refine (union_eq_left.2 ?_).symm
    rintro _ ⟨p, -⟩
    exact isEmptyElim p.2

end HalfCollarRegion

/-- **A compact region with a collared frontier is a bordism.**  Let `X` be an oriented manifold and
`g` a continuous function on `X` whose region `0 ≤ g` is compact and contains no boundary point of
`X` with `0 < g`.  Let `η₁ : [0, ∞) × L₁ → X` and `η₂ : [0, ∞) × L₂ → X` be collars of the level set
`g = 0` in this region: for `t < δ` they are smooth and injective with bijective differentials and
with disjoint images, `g (η₁ (t, y)) = t` and `g (η₂ (t, y)) = t`, and together they cover the
points with `0 ≤ g < δ`.  If `η₁` preserves orientation and `η₂` reverses it, the region is a
bordism from `L₁` to `L₂`, embedded in `X`, whose collars are `η₁` and `η₂` near the ends. -/
theorem exists_bordism_of_collars [T2Space X] (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    {L₁ L₂ : ClosedOrientedManifold m} {η₁ : EuclideanHalfSpace 1 × L₁.carrier → X}
    {η₂ : EuclideanHalfSpace 1 × L₂.carrier → X} {g : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : Continuous g) (hK : IsCompact {x | 0 ≤ g x})
    (hint : ∀ x, 0 < g x → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hη₁ : ∀ p : EuclideanHalfSpace 1 × L₁.carrier, p.1.1 0 < δ →
      ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ η₁ p ∧
      Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) η₁ p) ∧
      (halfLine.prod L₁.orientation).PreservesAt o η₁ p ∧ g (η₁ p) = p.1.1 0)
    (hη₂ : ∀ p : EuclideanHalfSpace 1 × L₂.carrier, p.1.1 0 < δ →
      ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ η₂ p ∧
      Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) η₂ p) ∧
      (halfLine.prod L₂.orientation).PreservesAt (-o) η₂ p ∧ g (η₂ p) = p.1.1 0)
    (hinj₁ : Set.InjOn η₁ {p | p.1.1 0 < δ}) (hinj₂ : Set.InjOn η₂ {p | p.1.1 0 < δ})
    (hdisj : Disjoint (η₁ '' {p | p.1.1 0 < δ}) (η₂ '' {p | p.1.1 0 < δ}))
    (hcover : ∀ x, 0 ≤ g x → g x < δ → x ∈ η₁ '' {p | p.1.1 0 < δ} ∪ η₂ '' {p | p.1.1 0 < δ}) :
    ∃ (P : BordismB L₁ L₂) (j : P.carrier → X),
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j ∧ Injective j ∧ range j = {x | 0 ≤ g x} ∧
      (∀ x, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j x)) ∧ P.orientation.Preserves o j ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × L₁.carrier, p.1.1 0 < ε → j (P.inCollar p) = η₁ p) ∧
        ∀ p : EuclideanHalfSpace 1 × L₂.carrier, p.1.1 0 < ε → j (P.outCollar p) = η₂ p := by
  have hl : ∀ (t : EuclideanHalfSpace 1) (y : L₂.carrier), IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m))
      ((𝓡∂ 1).prod (𝓡 m)) ∞ (Prod.map id Sum.inl :
        EuclideanHalfSpace 1 × L₂.carrier → _ × (L₂.reverse.sum L₁).carrier) (t, y) := fun t y =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph t)
      (isLocalDiffeomorphAt_inl y)
  have hr : ∀ (t : EuclideanHalfSpace 1) (y : L₁.carrier), IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m))
      ((𝓡∂ 1).prod (𝓡 m)) ∞ (Prod.map id Sum.inr :
        EuclideanHalfSpace 1 × L₁.carrier → _ × (L₂.reverse.sum L₁).carrier) (t, y) := fun t y =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph t)
      (isLocalDiffeomorphAt_inr y)
  let η : EuclideanHalfSpace 1 × (L₂.reverse.sum L₁).carrier → X := elimCollar η₂ η₁
  have hη : ∀ p : EuclideanHalfSpace 1 × (L₂.reverse.sum L₁).carrier, p.1.1 0 < δ →
      ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ η p := by
    rintro ⟨t, y | y⟩ h
    · exact ((hl t y).contMDiffAt_comp_iff (f := η)).1 (hη₂ (t, y) h).1
    · exact ((hr t y).contMDiffAt_comp_iff (f := η)).1 (hη₁ (t, y) h).1
  have hηd : ∀ p : EuclideanHalfSpace 1 × (L₂.reverse.sum L₁).carrier, p.1.1 0 < δ →
      Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) η p) := by
    rintro ⟨t, y | y⟩ h
    · exact bijective_mfderiv_of_comp_isLocalDiffeomorphAt (x := (t, y)) (g := η) (n := ∞)
        (hl t y) (by simp) ((hη (t, Sum.inl y) h).mdifferentiableAt (by simp)) (hη₂ (t, y) h).2.1
    · exact bijective_mfderiv_of_comp_isLocalDiffeomorphAt (x := (t, y)) (g := η) (n := ∞)
        (hr t y) (by simp) ((hη (t, Sum.inr y) h).mdifferentiableAt (by simp)) (hη₁ (t, y) h).2.1
  obtain ⟨κ, hκ, hd, hκ0, hκlt⟩ := Manifold.exists_contDiff_squeeze hδ
  let D : HalfCollarRegion o (L₂.reverse.sum L₁) :=
    { η := η
      g := g
      δ := δ
      κ := κ
      a := δ / 4
      continuous_g := hg
      isCompact := hK
      isInteriorPoint := hint
      contMDiffAt_η := hη
      bijective_mfderiv_η := hηd
      injOn_η := by
        rintro ⟨s, y | y⟩ hp ⟨s', y' | y'⟩ hq h
        · have h1 : ((s, y) : EuclideanHalfSpace 1 × L₂.carrier) = (s', y') := hinj₂ hp hq h
          rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
        · exact absurd ⟨(s', y'), hq, h.symm⟩ (Set.disjoint_right.1 hdisj ⟨(s, y), hp, rfl⟩)
        · exact absurd ⟨(s', y'), hq, h.symm⟩ (Set.disjoint_left.1 hdisj ⟨(s, y), hp, rfl⟩)
        · have h1 : ((s, y) : EuclideanHalfSpace 1 × L₁.carrier) = (s', y') := hinj₁ hp hq h
          rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
      preservesAt_η := by
        rintro ⟨t, y | y⟩ h
        · refine (Manifold.Orientation.preservesAt_prod_sum_inl_iff halfLine (-L₂.orientation)
            L₁.orientation o _ t y).2 ?_
          rw [Manifold.Orientation.prod_neg]
          exact Manifold.Orientation.preservesAt_neg_left_iff.2 (hη₂ (t, y) h).2.2.1
        · exact (Manifold.Orientation.preservesAt_prod_sum_inr_iff halfLine (-L₂.orientation)
            L₁.orientation o _ t y).2 (hη₁ (t, y) h).2.2.1
      g_η := by
        rintro ⟨t, y | y⟩ h
        · exact (hη₂ (t, y) h).2.2.2
        · exact (hη₁ (t, y) h).2.2.2
      cover := fun x h0 h1 => by
        rcases hcover x h0 h1 with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · exact ⟨(q.1, Sum.inr q.2), hq, rfl⟩
        · exact ⟨(q.1, Sum.inl q.2), hq, rfl⟩
      contDiff_κ := hκ
      deriv_κ_pos := hd
      a_pos := by positivity
      κ_of_le := hκ0
      κ_lt := hκlt }
  refine ⟨(D.bordism (ClosedOrientedManifold.empty m)).unbendOut, D.incl, D.contMDiff_incl,
    D.injective_incl, D.range_incl, D.bijective_mfderiv_incl, D.preserves_incl, D.a, D.a_pos,
    fun p hp => ?_, fun p hp => ?_⟩
  · exact (D.incl_inCollar (p.1, Sum.inr p.2)).trans (D.halfCollar_of_le hp.le)
  · exact (D.incl_inCollar (p.1, Sum.inl p.2)).trans (D.halfCollar_of_le hp.le)

end Published2
