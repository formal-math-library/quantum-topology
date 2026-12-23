/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillCharts
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillWall
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionPlaced
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallPort

/-!
# Pictures over the faces of an ideal triangulation

Pictures of webs over the open faces of a triangulated surface fit together across the edges if they
are near the edges straight strands through the ports, with the same directions on both sides of
every interior edge.

## Main definitions

* `FurtherTheorems.SLnInjective.IsFacePicture`: a picture over a face.
* `FurtherTheorems.SLnInjective.gluedFrames`: the pictures over all faces.

## Main results

* `FurtherTheorems.SLnInjective.gluedFrames_inter_face`, `gluedFrames_inter_port`,
  `gluedFrames_inter_wall`: the glued picture over the faces and at the ports.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The pairs `P` of tangent vectors and the vertices `V` are a picture of an `n`-web over an open
face, which consists near the edges of the strands through the ports, with the directions `w`. -/
structure IsFacePicture (n : ℕ) (w : Fin 3 → List Bool) (P : Set (TangentPair (𝓡 3) Space))
    (V : Set Space) : Prop where
  /-- The picture is a web. -/
  web : ∀ x ∈ P, 0 < x.1 0 → IsInnerWebAt P n V x.1
  /-- The strands at the ports. -/
  port : ∀ k, ∀ x : TangentPair (𝓡 3) Space, 0 < x.1 0 →
    !₂[x.1 0, x.1 1] ∈ portWindow k (3 / 16) → (x ∈ P ↔ x ∈ portPicture k (w k))
  /-- Near the edges the picture is at the ports. -/
  low : ∀ x ∈ P, 0 < x.1 0 → x.1 0 < 1 / 16 → ∃ k, !₂[x.1 0, x.1 1] ∈ portWindow k (3 / 16)
  /-- The picture is compact off the edges. -/
  isCompact : IsCompact (Sigma.fst '' P ∩ {p | 1 / 32 ≤ p 0})
  /-- The vertices are points of the picture off the edges. -/
  subset : V ⊆ Sigma.fst '' P ∩ {p | 1 / 32 ≤ p 0}
  /-- There are no vertices at the ports. -/
  notMem : ∀ p ∈ V, ∀ k, !₂[p 0, p 1] ∉ portWindow k (3 / 16)
  /-- There are finitely many vertices. -/
  finite : V.Finite

/-- A set of pairs of tangent vectors which is in coordinates a given picture. -/
theorem inter_pairsOver_eq {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
    [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H₁ M] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
    [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H₂ N] {φ : M → N} {B : Set M} {P : Set (TangentPair J₁ M)}
    {A : Set (TangentPair J₂ N)}
    (h : ∀ x ∈ A, ∀ p ∈ B, φ p = x.1 → ∃ y ∈ P, y.1 = p ∧ tangentPairMap φ y = x)
    (h' : ∀ y ∈ P, y.1 ∈ B → tangentPairMap φ y ∈ A) :
    A ∩ pairsOver (φ '' B) = tangentPairMap φ '' (P ∩ pairsOver B) := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, p, hp, hpx⟩
    obtain ⟨y, hy, rfl, rfl⟩ := h x hx p hp hpx
    exact ⟨y, ⟨hy, hp⟩, rfl⟩
  · rintro _ ⟨y, ⟨hy, hB⟩, rfl⟩
    exact ⟨h' y hy hB, y.1, hB, rfl⟩

/-- The strands through a port are near it. -/
theorem abs_sub_lt_of_mem_portPicture {k : Fin 3} {w : List Bool} {x : TangentPair (𝓡 3) Space}
    (hx : x ∈ portPicture k w) : |x.1 1 - portPlace k| < 3 / 8 := by
  obtain ⟨j, hj⟩ := mem_portPicture_iff_graph.1 hx
  have h1 : x.1 1 = strandPlace k w.length j :=
    congrArg (fun v : Space => v 1) (fst_of_mem_graphRay hj)
  rw [h1]
  exact (abs_strandPlace_sub k j).trans (by norm_num)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {P : F → Set (TangentPair (𝓡 3) Space)}
  {V : F → Set Space}

variable (lam κ ε w P) in
/-- The pairs of tangent vectors of the thickened surface which are given by the pictures `P f` over
the open faces and by the strands with the directions `w f k` at the ports. -/
def gluedFrames : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  {x | (∃ f, ∃ y ∈ P f, 0 < y.1 0 ∧ tangentPairMap (thickChart (κ f) (ε f)) y = x) ∨
    (∃ f k, ¬ lam.IsBoundaryEdge (lam.side f k) ∧ ∃ y ∈ portPicture k (w f k),
      y.1 0 = 0 ∧ tangentPairMap (thickChart (κ f) (ε f)) y = x) ∨
    ∃ f k, lam.IsBoundaryEdge (lam.side f k) ∧ ∃ y ∈ halfPortPicture k (w f k),
      y.1.1.1 0 = 0 ∧ tangentPairMap (halfThickChart (κ f) (ε f)) y = x}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Near the edges the strands on the half-plane are those of the space. -/
theorem tangentPairMap_halfThickChart {c : EuclideanSpace ℝ (Fin 2) → S} {η : Fin 3 → ℝ}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (h : MDifferentiableAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart c η) (toSpace x.1)) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart c η) x =
      tangentPairMap (thickChart c η) (tangentPairMap (J' := 𝓡 3) toSpace x) := by
  have h1 : halfThickChart c η = thickChart c η ∘ toSpace :=
    funext fun p => Prod.ext (congrArg c (by ext i; fin_cases i <;> rfl)) rfl
  rw [h1]
  exact tangentPairMap_comp_apply h (hasMFDerivAt_toSpace x.1).mdifferentiableAt

/-- The pairs over an edge. -/
theorem exists_port_of_mem_edgeSet (hk : IsFaceCharts o lam κ)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ gluedFrames lam κ ε w P) {e : E}
    (he : x.1.1 ∈ lam.edgeSet e) : ∃ f k, lam.side f k = e ∧
      ((¬ lam.IsBoundaryEdge e ∧ ∃ y ∈ portPicture k (w f k),
        y.1 0 = 0 ∧ tangentPairMap (thickChart (κ f) (ε f)) y = x) ∨
      lam.IsBoundaryEdge e ∧ ∃ y ∈ halfPortPicture k (w f k),
        y.1.1.1 0 = 0 ∧ tangentPairMap (halfThickChart (κ f) (ε f)) y = x) := by
  have key : ∀ f k (p : EuclideanSpace ℝ (Fin 2)), p 0 = 0 → |p 1 - portPlace k| < 3 / 8 →
      κ f p ∈ lam.edgeSet e → lam.side f k = e := fun f k p h0 h1 h => by
    by_contra hne
    exact disjoint_left.1 (lam.edgeSet_disjoint hne)
      (hk.apply_mem_edgeSet_of_eq_zero f h0 (h1.trans (by norm_num))) h
  rcases hx with ⟨f, y, -, h0, rfl⟩ | ⟨f, k, hb, y, hy, h0, rfl⟩ | ⟨f, k, hb, y, hy, h0, rfl⟩
  · exact absurd he (hk.apply_notMem_edgeSet f e h0)
  · obtain rfl := key f k _ h0 (abs_sub_lt_of_mem_portPicture hy) he
    exact ⟨f, k, rfl, Or.inl ⟨hb, y, hy, h0, rfl⟩⟩
  · obtain rfl := key f k _ h0 (abs_sub_lt_of_mem_portPicture (mem_halfPortPicture_iff.1 hy)) he
    exact ⟨f, k, rfl, Or.inr ⟨hb, y, hy, h0, rfl⟩⟩

/-- **The glued picture over a face.** -/
theorem gluedFrames_inter_face (hk : IsFaceCharts o lam κ) (f : F) :
    gluedFrames lam κ ε w P ∩ pairsOver (thickChart (κ f) (ε f) '' {p | 0 < p 0}) =
      tangentPairMap (thickChart (κ f) (ε f)) '' (P f ∩ pairsOver {p | 0 < p 0}) := by
  refine inter_pairsOver_eq (fun x hx p hp hpx => ?_) fun y hy h0 => Or.inl ⟨f, y, hy, h0, rfl⟩
  have hne : ∀ e, x.1.1 ∉ lam.edgeSet e := fun e =>
    hpx ▸ hk.apply_notMem_edgeSet f e (p := !₂[p 0, p 1]) hp
  rcases hx with ⟨g, y, hy, h0, rfl⟩ | ⟨g, k, hb, y, hy, h0, rfl⟩ | ⟨g, k, hb, y, hy, h0, rfl⟩
  · obtain ⟨rfl, -⟩ := hk.eq_of_pos (p := !₂[p 0, p 1]) (q := !₂[y.1 0, y.1 1]) hp h0
      (congrArg Prod.fst hpx)
    exact ⟨y, hy, hk.injOn_thickChart _ _ h0 hp hpx.symm, rfl⟩
  · exact absurd (hk.apply_mem_edgeSet_of_eq_zero g (p := !₂[y.1 0, y.1 1]) h0
      ((abs_sub_lt_of_mem_portPicture hy).trans (by norm_num))) (hne _)
  · exact absurd (hk.apply_mem_edgeSet_of_eq_zero g h0 ((abs_sub_lt_of_mem_portPicture
      (mem_halfPortPicture_iff.1 hy)).trans (by norm_num))) (hne _)

section Ports

variable (hk : IsFaceCharts o lam κ)
  (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
  (hw : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
    w g l = ((w f k).map not).reverse)
  (hP : ∀ f, IsFacePicture n (w f) (P f) (V f)) {f : F} {k : Fin 3}
include hP

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The strands at a port of a face on the side of the face. -/
theorem mem_gluedFrames_of_port {y : TangentPair (𝓡 3) Space} (hy : y ∈ portPicture k (w f k))
    (h0 : 0 < y.1 0) (h : !₂[y.1 0, y.1 1] ∈ portWindow k (3 / 16)) :
    tangentPairMap (thickChart (κ f) (ε f)) y ∈ gluedFrames lam κ ε w P :=
  Or.inl ⟨f, y, ((hP f).port k y h0 h).2 hy, h0, rfl⟩

include hk

/-- The glued picture at a port of a face on the side of the face. -/
theorem exists_of_mem_gluedFrames {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : x ∈ gluedFrames lam κ ε w P) {p : Space} (h0 : 0 < p 0)
    (hp : !₂[p 0, p 1] ∈ portWindow k (3 / 16)) (hpx : thickChart (κ f) (ε f) p = x.1) :
    ∃ y ∈ portPicture k (w f k), y.1 = p ∧ tangentPairMap (thickChart (κ f) (ε f)) y = x := by
  obtain ⟨y, ⟨hy, hy0⟩, rfl⟩ := (gluedFrames_inter_face hk f).subset ⟨hx, p, h0, hpx⟩
  obtain rfl := hk.injOn_thickChart f _ h0 hy0 hpx
  exact ⟨y, ((hP f).port k y h0 hp).1 hy, rfl, rfl⟩

/-- **The glued picture at the port of a boundary edge.** -/
theorem gluedFrames_inter_wall (hb : lam.IsBoundaryEdge (lam.side f k)) :
    gluedFrames lam κ ε w P ∩
      pairsOver (halfThickChart (κ f) (ε f) '' {p | p.1.1 ∈ portWindow k (3 / 16)}) =
        tangentPairMap (halfThickChart (κ f) (ε f)) ''
          (halfPortPicture k (w f k) ∩ pairsOver {p | p.1.1 ∈ portWindow k (3 / 16)}) := by
  have hwin : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p ∈ portWindow k (3 / 16) → p ∈ openWindow k :=
    fun hp => ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
  have hmap : ∀ y : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ), 0 < y.1.1.1 0 →
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart (κ f) (ε f)) y =
        tangentPairMap (thickChart (κ f) (ε f)) (tangentPairMap (J' := 𝓡 3) toSpace y) :=
    fun y h0 => tangentPairMap_halfThickChart ((hk.isOpenChart_face f (ε f)).mdifferentiableAt h0)
  have hval : ∀ p : EuclideanHalfSpace 2 × ℝ, !₂[toSpace p 0, toSpace p 1] = p.1.1 := fun p => by
    ext i
    fin_cases i <;> rfl
  refine inter_pairsOver_eq (fun x hx p hp hpx => ?_) fun y hy hB => ?_
  · rcases p.1.2.lt_or_eq with h0 | h0
    · have hp' : thickChart (κ f) (ε f) (toSpace p) = halfThickChart (κ f) (ε f) p :=
        Prod.ext (congrArg (κ f) (hval p)) rfl
      obtain ⟨y, hy, hyp, rfl⟩ := exists_of_mem_gluedFrames hk hP hx h0
        (by rw [hval]; exact hp) (hp'.trans hpx)
      obtain ⟨z, ⟨hz, -⟩, rfl⟩ := (image_halfPortPicture k (w f k) univ).superset
        ⟨hy, p, mem_univ _, hyp.symm⟩
      obtain rfl := injective_toSpace hyp
      exact ⟨z, hz, rfl, hmap z h0⟩
    · obtain ⟨g, l, hgl, ⟨hb', -⟩ | ⟨-, y, hy, hy0, rfl⟩⟩ := exists_port_of_mem_edgeSet hk hx
        (hpx ▸ hk.apply_mem_edgeSet_of_eq_zero f h0.symm (hwin hp).2 :
          x.1.1 ∈ lam.edgeSet (lam.side f k))
      · exact absurd hb hb'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hb.unique (y₁ := (g, l)) hgl (y₂ := (f, k)) rfl)
        refine ⟨y, hy, (hk.isOpenChart_wall hb (ε g)).injOn ?_ (hwin hp) hpx.symm, rfl⟩
        exact ⟨by rw [hy0]; norm_num, (abs_sub_lt_of_mem_portPicture
          (mem_halfPortPicture_iff.1 hy)).trans (by norm_num)⟩
  · rcases y.1.1.2.lt_or_eq with h0 | h0
    · rw [hmap y h0]
      exact mem_gluedFrames_of_port hP (mem_halfPortPicture_iff.1 hy) h0 ((hval y.1).symm ▸ hB)
    · exact Or.inr (Or.inr ⟨f, k, hb, y, hy, h0.symm, rfl⟩)

include hε hw

omit hP in
/-- The strands at the port of an interior edge, from the other side. -/
theorem exists_turned {g : F} {l : Fin 3} (hne : (f, k) ≠ (g, l)) (hs : lam.side f k = lam.side g l)
    {y : TangentPair (𝓡 3) Space} (hy : y ∈ portPicture k (w f k)) (h0 : |y.1 0| < 1 / 2) :
    ∃ z ∈ portPicture l (w g l), z.1 = portTurn (portPlace k + portPlace l) y.1 ∧
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ g) (ε g)) z =
        tangentPairMap (thickChart (κ f) (ε f)) y := by
  have h1 := abs_sub_lt_of_mem_portPicture hy
  have h2 := ((portTurn_image_portPicture k l (w f k) univ).subset ⟨y, ⟨hy, mem_univ _⟩, rfl⟩).1
  refine ⟨_, hw f k g l hne hs ▸ h2, rfl, ?_⟩
  have hb : ¬ lam.IsBoundaryEdge (lam.side g l) := fun hb =>
    hne (hb.unique (y₁ := (f, k)) hs (y₂ := (g, l)) rfl)
  have h3 : !₂[portTurn (portPlace k + portPlace l) y.1 0,
      portTurn (portPlace k + portPlace l) y.1 1] ∈ openWindow l := by
    rw [portTurn_apply]
    refine ⟨(abs_neg (y.1 0)).trans_lt h0, ?_⟩
    show |portPlace k + portPlace l - y.1 1 - portPlace l| < 1 / 2
    rw [show portPlace k + portPlace l - y.1 1 - portPlace l = -(y.1 1 - portPlace k) by ring,
      abs_neg]
    exact h1.trans (by norm_num)
  rw [tangentPairMap_congr (thickChart_eventuallyEq hk hne hs (hε f k g l hne hs) h0
    (h1.trans (by norm_num)))]
  exact (tangentPairMap_comp_apply ((hk.isOpenChart_port hb (ε g)).mdifferentiableAt h3)
    ((contDiff_portTurn _).differentiable (by simp)).differentiableAt.mdifferentiableAt).symm

omit hk hε hw hP in
/-- The half-turn carries the window at one port to that at the other one. -/
theorem portTurn_mem_portWindow (k l : Fin 3) {δ : ℝ} {p : Space}
    (hp : !₂[p 0, p 1] ∈ portWindow k δ) : !₂[portTurn (portPlace k + portPlace l) p 0,
      portTurn (portPlace k + portPlace l) p 1] ∈ portWindow l δ := by
  rw [portTurn_apply]
  refine ⟨(abs_neg (p 0)).trans_lt hp.1, ?_⟩
  have h1 : |p 1 - portPlace k| < 3 / 8 := hp.2
  show |portPlace k + portPlace l - p 1 - portPlace l| < 3 / 8
  rwa [show portPlace k + portPlace l - p 1 - portPlace l = -(p 1 - portPlace k) by ring, abs_neg]

/-- **The glued picture at the port of an interior edge.** -/
theorem gluedFrames_inter_port (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) :
    gluedFrames lam κ ε w P ∩
      pairsOver (thickChart (κ f) (ε f) '' {p | !₂[p 0, p 1] ∈ portWindow k (3 / 16)}) =
        tangentPairMap (thickChart (κ f) (ε f)) ''
          (portPicture k (w f k) ∩ pairsOver {p | !₂[p 0, p 1] ∈ portWindow k (3 / 16)}) := by
  obtain ⟨g, l, hne, hs⟩ := exists_second_side hb
  have hwin : ∀ {k : Fin 3} {p : Space}, !₂[p 0, p 1] ∈ portWindow k (3 / 16) →
      !₂[p 0, p 1] ∈ openWindow k := fun hp => ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
  refine inter_pairsOver_eq (fun x hx p hp hpx => ?_) fun y hy hB => ?_
  · rcases lt_trichotomy 0 (p 0) with h0 | h0 | h0
    · exact exists_of_mem_gluedFrames hk hP hx h0 hp hpx
    · obtain ⟨g', l', hgl, ⟨-, y, hy, hy0, rfl⟩ | ⟨hb', -⟩⟩ := exists_port_of_mem_edgeSet hk hx
        (hpx ▸ hk.apply_mem_edgeSet_of_eq_zero f (p := !₂[p 0, p 1]) h0.symm (hwin hp).2 :
          x.1.1 ∈ lam.edgeSet (lam.side f k))
      · obtain ⟨z, hz, hz0, he⟩ : ∃ z ∈ portPicture k (w f k), z.1 0 = 0 ∧
            tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) (ε f)) z =
              tangentPairMap (thickChart (κ g') (ε g')) y := by
          by_cases heq : (g', l') = (f, k)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨y, hy, hy0, rfl⟩
          · obtain ⟨z, hz, hz1, he⟩ := exists_turned hk hε hw heq hgl hy (by rw [hy0]; norm_num)
            exact ⟨z, hz, by rw [hz1, portTurn_apply]; exact neg_eq_zero.2 hy0, he⟩
        rw [← he] at hpx ⊢
        refine ⟨z, hz, (hk.isOpenChart_port hb (ε f)).injOn ?_ (hwin hp) hpx.symm, rfl⟩
        exact ⟨by show |z.1 0| < 1 / 2; rw [hz0]; norm_num,
          (abs_sub_lt_of_mem_portPicture hz).trans (by norm_num)⟩
      · exact absurd hb' hb
    · rw [(thickChart_eventuallyEq hk hne hs (hε f k g l hne hs) (hwin hp).1
        (hwin hp).2).eq_of_nhds] at hpx
      have h1 := portTurn_mem_portWindow k l hp
      obtain ⟨y, hy, hyp, rfl⟩ := exists_of_mem_gluedFrames hk hP hx
        (by rw [portTurn_apply]; exact neg_pos.2 h0) h1 hpx
      obtain ⟨z, hz, hz1, he⟩ := exists_turned hk hε hw hne.symm hs.symm hy (hyp ▸ (hwin h1).1)
      refine ⟨z, hz, ?_, he⟩
      rw [hz1, hyp, add_comm (portPlace l), portTurn_apply, portTurn_apply]
      ext i
      fin_cases i <;> simp
  · rcases lt_trichotomy 0 (y.1 0) with h0 | h0 | h0
    · exact mem_gluedFrames_of_port hP hy h0 hB
    · exact Or.inr (Or.inl ⟨f, k, hb, y, hy, h0.symm, rfl⟩)
    · obtain ⟨z, hz, hz1, he⟩ := exists_turned hk hε hw hne hs hy (hwin hB).1
      rw [← he]
      exact mem_gluedFrames_of_port hP hz (by rw [hz1, portTurn_apply]; exact neg_pos.2 h0)
        (hz1 ▸ portTurn_mem_portWindow k l hB)

end Ports

end FurtherTheorems.SLnInjective
