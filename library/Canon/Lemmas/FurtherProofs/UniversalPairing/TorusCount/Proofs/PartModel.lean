/-
The parts of a union of three-manifolds describe the vertices of the tree of its surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamGlue
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTree

/-!
# The parts of a union

Let a closed three-manifold be the union of `A` and of the reverse of `B` along an incompressible
surface.  A path from the base point to a point of `A` gives a vertex of the tree of the surface.
Its stabiliser is the fundamental group of `A`, and its neighbours are the pieces of the universal
cover of `A` over the boundary.  The same holds for `B`.

## Main definitions

* `UniversalPairing.pieceMap`: pieces over a part of a space, seen in another space.
* `UniversalPairing.edgeLeft`, `UniversalPairing.edgeRight`: the neighbours of a part of a union.

## Main results

* `UniversalPairing.exists_path_seam`: homotopic paths in the two parts come from the surface.
* `UniversalPairing.isVertexModel_left`, `UniversalPairing.isVertexModel_right`: the two parts.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval Topology
open Set Function MulAction BordismB Topology FieldTheoryResults.UniversalPairing
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut quotient_map_trans quotient_map_symm)
open RelSimplyConnectedCover (symm_trans_trans trans_symm_trans)

namespace UniversalPairing

section Pieces

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M] (f : C(N, M)) {y₀ : N} {x₀ : M}
  (γ : Path x₀ (f y₀)) {A : Set N} {B : Set M}

/-- The path class of the image of a loop. -/
theorem toPath_peripheral (g : FundamentalGroup N y₀) :
    (peripheral f γ g).toPath = (qmk γ).trans ((g.toPath.map f).trans (qmk γ).symm) :=
  rfl

/-- **Pieces over a part of one space** are mapped to pieces over a part of another one. -/
def pieceMap (h : MapsTo f A B) : Piece y₀ A → Piece x₀ B :=
  Piece.lift (act := fun g v => peripheral f γ g • v)
    { toFun := fun _ hx q => Piece.of (h hx) ((qmk γ).trans (q.map f))
      map_loop := fun x hx g q => by
        rw [map_inv, Piece.smul_of, inv_inv, toPath_peripheral, quotient_map_trans]
        simp only [Path.Homotopic.Quotient.trans_assoc, symm_trans_trans]
      map_path := fun x y hx hy q η hη => by
        rw [quotient_map_trans, ← Path.Homotopic.Quotient.trans_assoc]
        exact Piece.of_trans _ _ _ (η.map f.continuous) fun t => h (hη t) }

theorem pieceMap_of (h : MapsTo f A B) {x : N} (hx : x ∈ A) (q : Quotient y₀ x) :
    pieceMap f γ h (Piece.of hx q) = Piece.of (h hx) ((qmk γ).trans (q.map f)) :=
  rfl

theorem pieceMap_smul (h : MapsTo f A B) (g : FundamentalGroup N y₀) (v : Piece y₀ A) :
    pieceMap f γ h (g • v) = peripheral f γ g • pieceMap f γ h v := by
  obtain ⟨x, hx, q, rfl⟩ := v.exists_of
  rw [Piece.smul_of, pieceMap_of, pieceMap_of, Piece.smul_of, ← map_inv, toPath_peripheral,
    quotient_map_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc, symm_trans_trans]

variable {f}

/-- Paths in the image of an embedding come from paths. -/
theorem exists_map_path_eq (hf : IsEmbedding f) {a b : N} (η : Path (f a) (f b))
    (hη : ∀ t, η t ∈ range f) : ∃ η' : Path a b, η'.map f.continuous = η := by
  have h : ∀ {t a}, η t = f a → hf.toHomeomorph.symm ⟨η t, hη t⟩ = a := fun h => by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext h
  refine ⟨⟨⟨fun t => hf.toHomeomorph.symm ⟨η t, hη t⟩, by fun_prop⟩, h η.source, h η.target⟩, ?_⟩
  ext t
  exact congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨η t, hη t⟩)

/-- A map that is injective on fundamental groups is injective on classes of paths. -/
theorem eq_of_map_eq_map {a b : N} (hinj : Injective (FundamentalGroup.map f a))
    {p q : Quotient a b} (h : p.map f = q.map f) : p = q := by
  have h1 : FundamentalGroup.fromPath (p.trans q.symm) = 1 := hinj (by
    rw [map_one]
    change (p.trans q.symm).map f = Path.Homotopic.Quotient.refl _
    rw [quotient_map_trans, quotient_map_symm, h, Path.Homotopic.Quotient.trans_symm])
  have h2 : p.trans q.symm = Path.Homotopic.Quotient.refl a := h1
  have h3 := congrArg (fun r => r.trans q) h2
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using h3

/-- **Pieces over the boundary of a part** are known by the pieces beyond it. -/
theorem pieceMap_injective (hf : IsEmbedding f) (hinj : ∀ a, Injective (FundamentalGroup.map f a))
    (h : MapsTo f A B) (hA : ∀ a, f a ∈ B → a ∈ A)
    (hB : ∀ {x y : M} {η ζ : Path x y}, x ∈ B → y ∈ B → (∀ t, η t ∈ range f) →
      (∀ t, ζ t ∈ B) → η.Homotopic ζ →
        ∃ θ : Path x y, (∀ t, θ t ∈ range f ∩ B) ∧ θ.Homotopic η) :
    Injective (pieceMap f γ h) := fun v w e => by
  obtain ⟨x, hx, q, rfl⟩ := v.exists_of
  obtain ⟨y, hy, r, rfl⟩ := w.exists_of
  rw [pieceMap_of, pieceMap_of, Piece.of_eq_of_iff] at e
  obtain ⟨ζ, hζ, e⟩ := e
  obtain ⟨η, hη⟩ := Path.Homotopic.Quotient.mk_surjective (q.symm.trans r)
  have h1 : (qmk η).map f = qmk ζ := by
    rw [hη, quotient_map_trans, quotient_map_symm]
    rw [Path.Homotopic.Quotient.trans_assoc] at e
    have e' := congrArg (fun s => (qmk γ).symm.trans s) e
    simp only [symm_trans_trans] at e'
    rw [e', symm_trans_trans]
  obtain ⟨θ, hθ, hθη⟩ := hB (h hx) (h hy) (fun t => ⟨η t, rfl⟩) hζ
    (Path.Homotopic.Quotient.eq.1 (Path.Homotopic.Quotient.mk_map η f |>.trans h1))
  obtain ⟨θ, rfl⟩ := exists_map_path_eq hf θ fun t => (hθ t).1
  refine Piece.of_eq_of_iff.2 ⟨θ, fun t => hA _ (hθ t).2, ?_⟩
  have h2 : qmk θ = qmk η := eq_of_map_eq_map (hinj x) (Path.Homotopic.Quotient.eq.2 hθη)
  rw [h2, hη, trans_symm_trans]

/-- **The model of a vertex** given by an embedding. -/
theorem isVertexModel_of_isEmbedding {N M : Type} [TopologicalSpace N] [TopologicalSpace M]
    {f : C(N, M)} {y₀ : N} {x₀ : M} (γ : Path x₀ (f y₀)) {W : Set N} {L : Set M} {V : Type*}
    [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V} (hf : IsEmbedding f)
    (hinj : ∀ a, Injective (FundamentalGroup.map f a)) (h : MapsTo f W L)
    (hW : ∀ a, f a ∈ L → a ∈ W) {u : Piece x₀ (range f) → V} {w : Piece x₀ L → V}
    (hu : Injective u) (hw : Injective w)
    (hu' : ∀ (g : FundamentalGroup M x₀) P, u (g • P) = g • u P)
    (hw' : ∀ (g : FundamentalGroup M x₀) P, w (g • P) = g • w P)
    (hadj : ∀ {P a}, T.Adj (u P) a ↔ ∃ x, ∃ (hK : x ∈ range f) (hL : x ∈ L) (r : Quotient x₀ x),
      Piece.of hK r = P ∧ w (Piece.of hL r) = a)
    (hB : ∀ {x y : M} {η ζ : Path x y}, x ∈ range f ∩ L → y ∈ range f ∩ L →
      (∀ t, η t ∈ range f) → (∀ t, ζ t ∈ L) → η.Homotopic ζ →
        ∃ θ : Path x y, (∀ t, θ t ∈ range f ∩ L) ∧ θ.Homotopic η) :
    IsVertexModel T (u (Piece.of (mem_range_self y₀) (qmk γ))) (peripheral f γ)
      (w ∘ pieceMap f γ h) where
  injective := (peripheral_injective_iff f γ).2 (hinj y₀)
  range_eq := (stabilizer_of_range hf y₀ γ).symm.trans (Subgroup.ext fun g => by
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hu', hu.eq_iff])
  injective_edge := hw.comp (pieceMap_injective γ hf hinj h hW
    fun hx hy hη => hB ⟨by simpa using hη 0, hx⟩ ⟨by simpa using hη 1, hy⟩ hη)
  adj_iff {a} := by
    rw [hadj]
    constructor
    · rintro ⟨x, hK, hL, r, hr, rfl⟩
      obtain ⟨η, hη, rfl⟩ := Piece.of_eq_of_iff.1 hr.symm
      obtain ⟨x, rfl⟩ := hK
      obtain ⟨η, rfl⟩ := exists_map_path_eq hf η hη
      exact ⟨Piece.of (hW _ hL) (qmk η), rfl⟩
    · rintro ⟨e, rfl⟩
      obtain ⟨x, hx, q, rfl⟩ := e.exists_of
      obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      exact ⟨f x, mem_range_self x, h hx, _, Piece.of_trans _ _ _
        (η.map f.continuous) fun t => mem_range_self _, rfl⟩
  smul_edge g e := (congrArg w (pieceMap_smul f γ h g e)).trans (hw' _ _)

end Pieces

section Adj

variable {M : Type*} [TopologicalSpace M] {K L : Set M} {x₀ : M}

/-- The neighbours of a piece over the first set. -/
theorem seamGraph_adj_inl {P : Piece x₀ K} {a : Piece x₀ K ⊕ Piece x₀ L} :
    (seamGraph K L x₀).Adj (.inl P) a ↔ ∃ x, ∃ (hK : x ∈ K) (hL : x ∈ L) (r : Quotient x₀ x),
      Piece.of hK r = P ∧ .inr (Piece.of hL r) = a := by
  rcases a with Q | Q
  · simp
  · rw [seamGraph_adj_inl_inr]
    constructor
    · rintro ⟨e, rfl, rfl⟩
      obtain ⟨x, hx, r, rfl⟩ := e.exists_of
      exact ⟨x, hx.1, hx.2, r, rfl, rfl⟩
    · rintro ⟨x, hK, hL, r, rfl, h⟩
      exact ⟨Piece.of ⟨hK, hL⟩ r, rfl, Sum.inr_injective h⟩

/-- The neighbours of a piece over the second set. -/
theorem seamGraph_adj_inr {Q : Piece x₀ L} {a : Piece x₀ K ⊕ Piece x₀ L} :
    (seamGraph K L x₀).Adj (.inr Q) a ↔ ∃ x, ∃ (hL : x ∈ L) (hK : x ∈ K) (r : Quotient x₀ x),
      Piece.of hL r = Q ∧ .inl (Piece.of hK r) = a := by
  rcases a with P | P
  · rw [SimpleGraph.adj_comm, seamGraph_adj_inl]
    constructor
    · rintro ⟨x, hK, hL, r, rfl, h⟩
      exact ⟨x, hL, hK, r, Sum.inr_injective h, rfl⟩
    · rintro ⟨x, hL, hK, r, rfl, h⟩
      exact ⟨x, hK, hL, r, Sum.inl_injective h, rfl⟩
  · simp

end Adj

section Seam

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {K L : Set M}

/-- **A path in each of two sets** with the same class: then there is one in the intersection. -/
theorem exists_path_seam (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a)) (C : TwoSidedCut M) (hC : C.surface = K ∩ L)
    (hK : ∀ s t, C.collar (s, t) ∈ K ↔ 0 ≤ t) (hL : ∀ s t, C.collar (s, t) ∈ L ↔ t ≤ 0)
    {x y : M} (hx : x ∈ C.surface) (hy : y ∈ C.surface) {η ζ : Path x y} (hη : ∀ t, η t ∈ K)
    (hζ : ∀ t, ζ t ∈ L) (h : η.Homotopic ζ) :
    ∃ θ : Path x y, (∀ t, θ t ∈ K ∩ L) ∧ θ.Homotopic η := by
  let C' : TwoSidedCut M :=
    { surface := C.surface
      collar := fun p => C.collar (p.1, -p.2)
      isCompact := C.isCompact
      isOpenEmbedding := C.isOpenEmbedding.comp
        ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
      collar_zero := fun s => by rw [neg_zero, C.collar_zero] }
  have key : ∀ {a : ℝ} (ha : a ≠ 0) {W : Set M}, (∀ s t, 0 ≤ a * t → C.collar (s, t) ∈ W) →
      (∀ {x y : M}, x ∈ C.surfaceᶜ → y ∈ C.surfaceᶜ → ∀ η : Path x y, (∀ t, η t ∈ W) →
        ∃ η' : Path x y, (∀ t, η' t ∈ C.surfaceᶜ) ∧ η'.Homotopic η) → ∀ η : Path x y,
      (∀ t, η t ∈ W) → C.side ha (Piece.of hx (.refl x)) = C.side ha (Piece.of hy (qmk η)) :=
    fun {a} ha W hW hpush η hη => by
      let P : ∀ {x} (hx : x ∈ C.surface), Path x (C.collar (⟨x, hx⟩, a)) := fun {x} hx =>
        (C.fibrePath ⟨x, hx⟩ 0 a).cast (C.collar_zero ⟨x, hx⟩).symm rfl
      have hP : ∀ {x} (hx : x ∈ C.surface) t, P hx t ∈ W := fun hx t => hW _ _ (by
        rw [Path.segment_apply, AffineMap.lineMap_apply_ring', sub_zero, add_zero, mul_left_comm]
        exact mul_nonneg t.2.1 (mul_self_nonneg a))
      have hmem : ∀ {x} (hx : x ∈ C.surface), C.collar (⟨x, hx⟩, a) ∈ C.surfaceᶜ := fun hx h =>
        ha (C.collar_mem_surface_iff.1 h)
      obtain ⟨ξ, hξ, h⟩ := hpush (hmem hx) (hmem hy) ((P hx).symm.trans (η.trans (P hy)))
        fun t => by
          have := mem_range_self (f := ⇑((P hx).symm.trans (η.trans (P hy)))) t
          rw [Path.trans_range, Path.trans_range, Path.symm_range] at this
          rcases this with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ <;> rw [← hu]
          exacts [hP hx u, hη u, hP hy u]
      rw [C.side_of, C.side_of, C.out_eq, C.out_eq, Piece.of_eq_of_iff]
      refine ⟨ξ, hξ, ?_⟩
      rw [Path.Homotopic.Quotient.eq.2 h, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have h1 := key one_ne_zero (W := K) (fun s t ht => (hK s t).2 (by linarith))
    (fun hx hy => exists_path_push C hK hx hy) η hη
  have h2 := key (neg_ne_zero.2 one_ne_zero) (W := L) (fun s t ht => (hL s t).2 (by linarith))
    (fun hx hy => exists_path_push C' (fun s t => (hL s (-t)).trans neg_nonpos) hx hy) ζ hζ
  rw [← Path.Homotopic.Quotient.eq.2 h] at h2
  obtain ⟨θ, hθ, e⟩ := Piece.of_eq_of_iff.1 (C.ends_injective hloc h2 h1)
  rw [Path.Homotopic.Quotient.refl_trans] at e
  exact ⟨θ, fun t => hC ▸ hθ t, (Path.Homotopic.Quotient.eq.1 e).symm⟩

end Seam

section Union

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  {x₀ : X.carrier}

/-- The boundary of the first part consists of its points in the second part. -/
theorem unionLeft_mem_range {p : A.carrier} :
    unionLeft h p ∈ range j ↔ p ∈ range (boundaryInclusion A) := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨s, hs, -⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hq.symm
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ((h.2.2.2.2.2.2.2.1 _ _).2 ⟨s, rfl, rfl⟩).symm⟩

/-- The boundary of the second part consists of its points in the first part. -/
theorem unionRight_mem_range {q : B.carrier} :
    unionRight h q ∈ range i ↔ q ∈ range (boundaryInclusion B) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨s, -, hs⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hp
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, (h.2.2.2.2.2.2.2.1 _ _).2 ⟨s, rfl, rfl⟩⟩

/-- The edges at the vertex of the first part. -/
def edgeLeft {p : A.carrier} (γ : Path x₀ (unionLeft h p))
    (e : Piece p (range (boundaryInclusion A))) : Piece x₀ (range i) ⊕ Piece x₀ (range j) :=
  .inr (pieceMap (unionLeft h) γ (fun _ hx => (unionLeft_mem_range h).2 hx) e)

/-- The edges at the vertex of the second part. -/
def edgeRight {q : B.carrier} (γ : Path x₀ (unionRight h q))
    (e : Piece q (range (boundaryInclusion B))) : Piece x₀ (range i) ⊕ Piece x₀ (range j) :=
  .inl (pieceMap (unionRight h) γ (fun _ hx => (unionRight_mem_range h).2 hx) e)

variable [ConnectedSpace X.carrier]
  (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
  (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
include hSA hSB

/-- **The first part of a union** is the model of a vertex. -/
theorem isVertexModel_left {p : A.carrier} (γ : Path x₀ (unionLeft h p)) :
    IsVertexModel (seamGraph (range i) (range j) x₀)
      (.inl (Piece.of (mem_range_self (f := i) p) (qmk γ))) (peripheral (unionLeft h) γ)
      (edgeLeft h γ) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine isVertexModel_of_isEmbedding (f := unionLeft h) (L := range j) γ
    (h.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding
    (injective_map_union h hSA hSB).1 _ (fun p => (unionLeft_mem_range h).1) Sum.inl_injective
    Sum.inr_injective (fun _ _ => rfl) (fun _ _ => rfl) seamGraph_adj_inl
    fun hx hy hη hζ => exists_path_seam
      (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier)) (seamCut h) rfl
      (fun s t => (unionBicollar_mem_range_left h).trans neg_nonpos)
      (fun s t => (unionBicollar_mem_range_right h).trans neg_nonneg) hx hy hη hζ

/-- **The second part of a union** is the model of a vertex. -/
theorem isVertexModel_right {q : B.carrier} (γ : Path x₀ (unionRight h q)) :
    IsVertexModel (seamGraph (range i) (range j) x₀)
      (.inr (Piece.of (mem_range_self (f := j) q) (qmk γ))) (peripheral (unionRight h) γ)
      (edgeRight h γ) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine isVertexModel_of_isEmbedding (f := unionRight h) (L := range i) γ
    (h.2.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.2.1).isEmbedding
    (injective_map_union h hSA hSB).2 _ (fun p => (unionRight_mem_range h).1) Sum.inr_injective
    Sum.inl_injective (fun _ _ => rfl) (fun _ _ => rfl) seamGraph_adj_inr
    fun hx hy hη hζ H => ?_
  obtain ⟨θ, hθ, hθ'⟩ := exists_path_seam
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier)) (seamCut h) rfl
    (fun s t => (unionBicollar_mem_range_left h).trans neg_nonpos)
    (fun s t => (unionBicollar_mem_range_right h).trans neg_nonneg) ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩
    hζ hη H.symm
  exact ⟨θ, fun t => ⟨(hθ t).2, (hθ t).1⟩, hθ'.trans H.symm⟩

end Union

end UniversalPairing
