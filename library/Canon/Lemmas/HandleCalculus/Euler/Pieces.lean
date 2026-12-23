/-
The Euler characteristic of a space cut into three one-handlebodies.
-/
import Canon.Lemmas.HandleCalculus.Euler.Models
import Canon.Lemmas.Surface.StandardSmooth

/-!
# The Euler characteristic of a space cut into three pieces

Three sets cover a space.  Each of them is the model with `k c` one-handles, its boundary being its
common part with the other two, and two of them meet in a handlebody of genus `g` bounded by the
common part of all three.  The pieces have Euler characteristics `1 - k c`, the handlebodies
`1 - g` and the surface `2 - 2 g`, so the space has `2 + g - k 0 - k 1 - k 2`.

## Main definitions

* `HandleCalculus.IsCutInThree`: the topological part of a trisection.

## Main results

* `HandleCalculus.IsCutInThree.hasFiniteEuler`.
-/

open Set Topology AlgebraicTopology Manifold3
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus

/-- Three sets cover the space, the set `c` is the model with `k c` one-handles, and two of the
sets meet in a handlebody of genus `g` bounded by the common part of all three. -/
structure IsCutInThree {X : Type} [TopologicalSpace X] (g : ℕ) (k : Fin 3 → ℕ)
    (P : Fin 3 → Set X) : Prop where
  iUnion_eq : ⋃ c, P c = univ
  piece : ∀ c, ∃ e : Trisection.model (k c) ≃ₜ P c, ∀ q : Trisection.model (k c),
    (e q : X) ∈ P (c + 1) ∪ P (c + 2) ↔
      (q : EuclideanSpace ℝ (Fin 4)) ∈ frontier (Trisection.model (k c))
  face : ∀ c, ∃ e : ↥(P (c + 2) ∩ P c) ≃ₜ handlebody g, ∀ x : ↥(P (c + 2) ∩ P c),
    (x : X) ∈ P (c + 1) ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g)

/-- The frontier part of one of three sets is two of the common parts. -/
theorem inter_union_eq_faces {α : Type*} (P : Fin 3 → Set α) (c : Fin 3) :
    P c ∩ (P (c + 1) ∪ P (c + 2)) = P (c + 2) ∩ P c ∪ P (c + 1 + 2) ∩ P (c + 1) := by
  fin_cases c <;> ext x <;> simp only [mem_inter_iff, mem_union] <;> norm_num <;> tauto

namespace IsCutInThree

variable {X : Type} [TopologicalSpace X] [T2Space X] {g : ℕ} {k : Fin 3 → ℕ} {P : Fin 3 → Set X}

/-- The pieces are closed. -/
theorem isClosed_piece (h : IsCutInThree g k P) (c : Fin 3) : IsClosed (P c) := by
  obtain ⟨e, -⟩ := h.piece c
  have : CompactSpace (Trisection.model (k c)) :=
    isCompact_iff_compactSpace.1 (Model.isCompact_model _)
  exact (isCompact_iff_compactSpace.2 e.compactSpace).isClosed

omit [TopologicalSpace X] [T2Space X] in
/-- A face meets the third piece in the common part of all three. -/
theorem face_inter_piece (P : Fin 3 → Set X) (c : Fin 3) :
    P (c + 2) ∩ P c ∩ P (c + 1) = P 0 ∩ P 1 ∩ P 2 := by
  fin_cases c <;> ext x <;> simp only [mem_inter_iff] <;> norm_num <;> tauto

omit [TopologicalSpace X] [T2Space X] in
/-- The two faces of a piece meet in the common part of all three. -/
theorem faces_inter (P : Fin 3 → Set X) (c : Fin 3) :
    (P (c + 2) ∩ P c) ∩ (P (c + 1 + 2) ∩ P (c + 1)) = P 0 ∩ P 1 ∩ P 2 := by
  fin_cases c <;> ext x <;> simp only [mem_inter_iff] <;> norm_num <;> tauto

/-- The boundary of the standard handlebody has Euler characteristic `2 - 2 g`. -/
theorem hasFiniteEuler_frontier_handlebody (g : ℕ) :
    HasFiniteEuler (frontier (handlebody g)) (2 - 2 * g) := by
  obtain ⟨e, he⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  have hS : frontier (smoothHandlebody g) ⊆ smoothHandlebody g :=
    (isClosed_smoothHandlebody g).frontier_subset
  have hF : frontier (handlebody g) ⊆ handlebody g :=
    (isCompact_handlebody g).isClosed.frontier_subset
  let u : frontier (smoothHandlebody g) ≃ₜ frontier (handlebody g) :=
    (SingularHomology.subspaceHomeomorph
      {x : smoothHandlebody g | (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (smoothHandlebody g)}
      hS fun _ => Iff.rfl).symm.trans ((e.subtype he).trans
        (SingularHomology.subspaceHomeomorph
          {x : handlebody g | (x : ℂ × ℝ) ∈ frontier (handlebody g)} hF fun _ => Iff.rfl))
  let v : Surface.standard g ≃ₜ frontier (handlebody g) :=
    (Homeomorph.setCongr (frontier_smoothHandlebody g).symm).trans u
  have : CompactSpace (Surface.standard g) := by
    have : CompactSpace (frontier (handlebody g)) :=
      isCompact_iff_compactSpace.1
        ((isCompact_handlebody g).of_isClosed_subset isClosed_frontier hF)
    exact v.symm.compactSpace
  exact (hasFiniteEuler_of_homeomorph_frontier_handlebody v).of_homeomorph v.symm

omit [T2Space X] in
/-- The common part of the three pieces has Euler characteristic `2 - 2 g`. -/
theorem hasFiniteEuler_surface (h : IsCutInThree g k P) :
    HasFiniteEuler ↥(P 0 ∩ P 1 ∩ P 2) (2 - 2 * g) := by
  obtain ⟨e, he⟩ := h.face 0
  have hF : frontier (handlebody g) ⊆ handlebody g :=
    (isCompact_handlebody g).isClosed.frontier_subset
  have hS := face_inter_piece P 0
  refine (hasFiniteEuler_frontier_handlebody g).of_homeomorph
    ((SingularHomology.subspaceHomeomorph {x : ↥(P (0 + 2) ∩ P 0) | (x : X) ∈ P (0 + 1)}
      (W := P 0 ∩ P 1 ∩ P 2) (hS ▸ inter_subset_left) fun x => ?_).symm.trans
      ((e.subtype he).trans (SingularHomology.subspaceHomeomorph
        {x : handlebody g | (x : ℂ × ℝ) ∈ frontier (handlebody g)} hF fun _ => Iff.rfl)))
  rw [← hS]
  exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩

/-- Each face has Euler characteristic `1 - g` and a neighbourhood of the surface in it deforms
to the surface. -/
theorem face_euler (h : IsCutInThree g k P) (c : Fin 3) :
    HasFiniteEuler ↥(P (c + 2) ∩ P c) (1 - g) ∧
      ∃ W : Set X, IsOpen W ∧ DeformsTo (P (c + 2) ∩ P c ∩ W) (P 0 ∩ P 1 ∩ P 2) := by
  obtain ⟨e, he⟩ := h.face c
  have hS := face_inter_piece P c
  refine ⟨hasFiniteEuler_of_homeomorph_handlebody e,
    exists_deformsTo_handlebody_boundary (hS ▸ inter_subset_left) e fun x => ?_⟩
  rw [← hS, mem_inter_iff, and_iff_right x.2]
  exact he x

/-- The boundary of a piece has Euler characteristic zero. -/
theorem hasFiniteEuler_rim (h : IsCutInThree g k P) (c : Fin 3) :
    HasFiniteEuler ↥(P c ∩ (P (c + 1) ∪ P (c + 2))) 0 := by
  obtain ⟨f₁, W₁, hW₁, d₁⟩ := h.face_euler c
  obtain ⟨f₂, W₂, hW₂, d₂⟩ := h.face_euler (c + 1)
  have hS := faces_inter P c
  rw [← hS] at d₁ d₂
  have hu := hasFiniteEuler_union ((h.isClosed_piece _).inter (h.isClosed_piece _))
    ((h.isClosed_piece _).inter (h.isClosed_piece _)) hW₁ hW₂ d₁ d₂ f₁ f₂
    (hS.symm ▸ h.hasFiniteEuler_surface)
  rw [← inter_union_eq_faces P c] at hu
  convert hu using 1
  ring

omit [T2Space X] in
/-- A piece has the homotopy type of a handlebody. -/
theorem nonempty_homotopyEquiv_piece (h : IsCutInThree g k P) (c : Fin 3) :
    Nonempty (ContinuousMap.HomotopyEquiv (P c) (handlebody (k c))) := by
  obtain ⟨e, -⟩ := h.piece c
  exact (nonempty_homotopyEquiv_model (k c)).map e.symm.toHomotopyEquiv.trans

omit [T2Space X] in
/-- The collar of the boundary of a piece, and the homotopy type of the rest. -/
theorem exists_piece_collar (h : IsCutInThree g k P) (c : Fin 3) :
    ∃ (θ : TopManifold.boundary 4 (Trisection.model (k c)) × Ico (0 : ℝ) 1 → X) (W : Set X),
      IsEmbedding θ ∧ IsOpen W ∧ range θ = P c ∩ W ∧
      (∀ p, θ p ∈ P (c + 1) ∪ P (c + 2) ↔ (p.2 : ℝ) = 0) ∧
      range (fun y => θ (y, ⟨0, le_rfl, zero_lt_one⟩)) = P c ∩ (P (c + 1) ∪ P (c + 2)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥(P c \ (P (c + 1) ∪ P (c + 2)))
        (handlebody (k c))) := by
  obtain ⟨e, he⟩ := h.piece c
  let K := Trisection.model (k c)
  let := OneHandlebody.chartedSpace (k c)
  have : CompactSpace K := isCompact_iff_compactSpace.1 (Model.isCompact_model _)
  have hmfd : TopManifold.IsTopologicalManifold 4 K :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 4) x, mem_chart_source _ x⟩
  have hb : ∀ q : K, q ∈ TopManifold.boundary 4 K ↔
      (q : EuclideanSpace ℝ (Fin 4)) ∈ frontier K := fun q => by
    rw [TopManifold.boundary_eq_modelBoundary, OneHandlebody.boundary_eq]
    rfl
  obtain ⟨κ, hκ, hκ0, hκb, hκo⟩ := TopManifold.exists_boundaryCollar hmfd
  let ι : TopManifold.boundary 4 K × Ico (0 : ℝ) 1 → TopManifold.boundary 4 K × I :=
    fun p => (p.1, ⟨p.2, p.2.2.1, p.2.2.2.le⟩)
  have hι : IsEmbedding ι := IsEmbedding.id.prodMap
    (IsEmbedding.inclusion (show Ico (0 : ℝ) 1 ⊆ Icc 0 1 from Ico_subset_Icc_self))
  let θ : TopManifold.boundary 4 K × Ico (0 : ℝ) 1 → X := fun p => e (κ (ι p))
  have hθ : IsEmbedding θ :=
    IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (hκ.isEmbedding.comp hι))
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1 (e.isOpenMap _ hκo)
  have hr : range θ = P c ∩ W := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨(e (κ (ι p))).2, ?_⟩
      have : e (κ (ι p)) ∈ Subtype.val ⁻¹' W := hWeq.symm ▸ ⟨_, ⟨ι p, p.2.2.2, rfl⟩, rfl⟩
      exact this
    · rintro ⟨hx, hxW⟩
      obtain ⟨_, ⟨⟨y, t⟩, ht, rfl⟩, hyt⟩ :=
        hWeq.subset (show (⟨x, hx⟩ : P c) ∈ Subtype.val ⁻¹' W from hxW)
      exact ⟨(y, ⟨t, t.2.1, ht⟩), congrArg Subtype.val hyt⟩
  have hzero : ∀ p, θ p ∈ P (c + 1) ∪ P (c + 2) ↔ (p.2 : ℝ) = 0 := fun p => by
    rw [he, ← hb]
    refine ⟨fun hp => congrArg Subtype.val (hκb _ _ hp), fun hp => ?_⟩
    have : ι p = (p.1, 0) := Prod.ext rfl (Subtype.ext hp)
    rw [this, hκ0]
    exact p.1.2
  refine ⟨θ, W, hθ, hW, hr, hzero, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(e _).2, (hzero _).2 rfl⟩
    · rintro ⟨hx, hxr⟩
      obtain ⟨q, hq⟩ := e.surjective ⟨x, hx⟩
      have hqx : (e q : X) = x := congrArg Subtype.val hq
      have hqb : q ∈ TopManifold.boundary 4 K := (hb q).2 ((he q).1 (hqx ▸ hxr))
      refine ⟨⟨q, hqb⟩, ?_⟩
      rw [← hqx]
      exact congrArg (fun z => (e z : X)) (hκ0 ⟨q, hqb⟩)
  · let j : interior K → K := fun q => ⟨q, interior_subset q.2⟩
    have hj : IsEmbedding j := IsEmbedding.inclusion interior_subset
    refine (nonempty_homotopyEquiv_interior_model (k c)).map
      ((IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hj)).toHomeomorph.trans
        (Homeomorph.setCongr ?_)).symm.toHomotopyEquiv.trans
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(e (j q)).2, fun hn => ((he (j q)).1 hn).2 q.2⟩
    · rintro ⟨hx, hxr⟩
      obtain ⟨q, hq⟩ := e.surjective ⟨x, hx⟩
      have hqx : (e q : X) = x := congrArg Subtype.val hq
      refine ⟨⟨q, ?_⟩, hqx⟩
      by_contra hn
      exact hxr (hqx ▸ (he q).2 ⟨subset_closure q.2, hn⟩)

omit [T2Space X] in
/-- Either face of a piece has a neighbourhood in the piece that deforms to it. -/
theorem exists_deformsTo_face (h : IsCutInThree g k P) (c : Fin 3) {G G' : Set X}
    (hG : IsClosed G) (hG' : IsClosed G')
    (hu : G ∪ G' = P c ∩ (P (c + 1) ∪ P (c + 2))) (hs : G ∩ G' = P 0 ∩ P 1 ∩ P 2)
    {W₀ : Set X} (hW₀ : IsOpen W₀) (hd : DeformsTo (G' ∩ W₀) (P 0 ∩ P 1 ∩ P 2)) :
    ∃ W : Set X, IsOpen W ∧ DeformsTo (P c ∩ W) G := by
  obtain ⟨θ, W, hθ, hW, hr, -, hrim, -⟩ := h.exists_piece_collar c
  have hSW : P 0 ∩ P 1 ∩ P 2 ⊆ W₀ := fun x hx => (hd.1 hx).2
  have hSG : P 0 ∩ P 1 ∩ P 2 ⊆ G := hs ▸ inter_subset_left
  have hm : DeformsTo (G ∪ G' ∩ W₀) G := by
    have h' := DeformsTo.union hG hG' (DeformsTo.refl G) hd subset_rfl inter_subset_left
      (fun x hx => hx.2) (fun x hx => ⟨hx.2, hSW (hs ▸ hx)⟩)
      fun x hx => ⟨hx.1, hs ▸ ⟨hx.1, hx.2.1⟩⟩
    rwa [union_eq_left.2 hSG] at h'
  have hemb : IsEmbedding fun y => θ (y, ⟨0, le_rfl, zero_lt_one⟩) :=
    hθ.comp (isEmbedding_prodMkLeft _)
  have hsub : G ∪ G' ∩ W₀ ⊆ range fun y => θ (y, ⟨0, le_rfl, zero_lt_one⟩) := by
    rw [hrim, ← hu]; exact union_subset_union_right _ inter_subset_left
  have hopen : IsOpen ((fun y => θ (y, ⟨0, le_rfl, zero_lt_one⟩)) ⁻¹' (G ∪ G' ∩ W₀)) := by
    have hpre : (fun y => θ (y, ⟨0, le_rfl, zero_lt_one⟩)) ⁻¹' (G ∪ G' ∩ W₀) =
        (fun y => θ (y, ⟨0, le_rfl, zero_lt_one⟩)) ⁻¹' (W₀ ∪ G'ᶜ) := by
      ext y
      have hy := hu.ge (hrim.subset (mem_range_self y))
      have hxs := fun hx => hSW (hs.subset hx) (a := θ (y, ⟨0, le_rfl, zero_lt_one⟩))
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff] at *
      tauto
    rw [hpre]
    exact (hW₀.union hG'.isOpen_compl).preimage hemb.continuous
  obtain ⟨W', hW', -, hd'⟩ := exists_deformsTo_of_collar (convex_Ico 0 1) ⟨le_rfl, zero_lt_one⟩
    hθ hW hr hopen (hm.preimage hemb hsub)
  refine ⟨W', hW', ?_⟩
  rwa [image_preimage_eq_of_subset ((subset_union_left : G ⊆ G ∪ G' ∩ W₀).trans hsub)] at hd'

/-- Neighbourhoods of the second and the third piece in their union, of the homotopy types of the
pieces, with common part of the homotopy type of their face. -/
theorem exists_cover_pieces (h : IsCutInThree g k P) :
    ∃ U V : Set ↥(P 1 ∪ P 2), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Nonempty (ContinuousMap.HomotopyEquiv U (P 1)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv V (P 2)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥(U ∩ V) ↥(P 1 ∩ P 2)) := by
  obtain ⟨-, V₁, hV₁, e₁⟩ := h.face_euler 1
  obtain ⟨-, V₀, hV₀, e₀⟩ := h.face_euler 0
  have hc := fun a b => (h.isClosed_piece a).inter (h.isClosed_piece b)
  obtain ⟨W₁, hW₁, d₁⟩ := h.exists_deformsTo_face 1 (hc 1 2) (hc (1 + 2) 1)
    (by ext x; simp only [mem_inter_iff, mem_union]; tauto)
    (by ext x; simp only [mem_inter_iff]; tauto) hV₁ e₁
  obtain ⟨W₂, hW₂, d₂⟩ := h.exists_deformsTo_face 2 (hc 1 2) (hc (0 + 2) 0)
    (by ext x; simp only [mem_inter_iff, mem_union]; norm_num; tauto)
    (by ext x; simp only [mem_inter_iff]; norm_num; tauto) hV₀ e₀
  exact exists_cover_union (h.isClosed_piece 1) (h.isClosed_piece 2) hW₁ hW₂ d₁ d₂

/-- The interior of the first piece and a neighbourhood of the two others cover the space.  Their
common part is a pushed copy of the boundary of the first piece. -/
theorem exists_cover (h : IsCutInThree g k P) :
    ∃ U : Set X, IsOpen U ∧ U ∪ (P 1 ∪ P 2)ᶜ = univ ∧
      Nonempty (ContinuousMap.HomotopyEquiv U ↥(P 1 ∪ P 2)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥(P 1 ∪ P 2)ᶜ (handlebody (k 0))) ∧
      ∃ (e : ContinuousMap.HomotopyEquiv ↥(P 0 ∩ (P 1 ∪ P 2)) ↥(U ∩ (P 1 ∪ P 2)ᶜ))
        (j : C(↥(P 1 ∪ P 2)ᶜ, P 0)),
        (j.comp (⟨inclusion inter_subset_right, continuous_inclusion _⟩ :
          C(↥(U ∩ (P 1 ∪ P 2)ᶜ), _)) |>.comp e.toFun).Homotopic
            ⟨inclusion inter_subset_left, continuous_inclusion _⟩ := by
  obtain ⟨θ, W, hθ, hW, hr, hzero, hrim, ⟨hint⟩⟩ := h.exists_piece_collar 0
  obtain ⟨W', hW', hW'eq, hd⟩ := exists_deformsTo_of_collar (convex_Ico 0 1)
    ⟨le_rfl, zero_lt_one⟩ hθ hW hr isOpen_univ (DeformsTo.refl univ)
  rw [univ_prod_univ, image_univ] at hW'eq
  rw [image_univ, hrim] at hd
  have hcov : P 0 ∪ (P 1 ∪ P 2) = univ := eq_univ_of_forall fun x => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 (h.iUnion_eq.ge (mem_univ x))
    fin_cases d
    exacts [Or.inl hd, Or.inr (Or.inl hd), Or.inr (Or.inr hd)]
  have hV : (P 1 ∪ P 2)ᶜ = P 0 \ (P 1 ∪ P 2) := by
    ext x
    have := hcov.symm.subset (mem_univ x)
    simp only [mem_compl_iff, mem_union, Set.mem_sdiff] at *
    tauto
  obtain ⟨U, hU, hUV, hUe, hI⟩ := exists_cover_side (h.isClosed_piece 0)
    ((h.isClosed_piece 1).union (h.isClosed_piece 2)) hcov hW' hd
  let Y := TopManifold.boundary 4 (Trisection.model (k 0))
  let ι : Y × Ioo (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1 := Prod.map id (inclusion Ioo_subset_Ico_self)
  have hι : IsEmbedding ι := IsEmbedding.id.prodMap (IsEmbedding.inclusion _)
  have hNB : range (θ ∘ ι) = U ∩ (P 1 ∪ P 2)ᶜ := by
    rw [hI, hW'eq]
    ext x
    constructor
    · rintro ⟨⟨y, t, ht⟩, rfl⟩
      exact ⟨mem_range_self _, fun hn => ht.1.ne' ((hzero _).1 hn)⟩
    · rintro ⟨⟨⟨y, t⟩, rfl⟩, hn⟩
      exact ⟨(y, ⟨t, lt_of_le_of_ne t.2.1 fun h0 => hn ((hzero _).2 h0.symm), t.2.2⟩), rfl⟩
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 zero_lt_one)
  obtain ⟨c⟩ := ContractibleSpace.hequiv (Ioo (0 : ℝ) 1) PUnit.{1}
  have hemb : IsEmbedding fun y => θ (y, ⟨0, le_rfl, zero_lt_one⟩) :=
    hθ.comp (isEmbedding_prodMkLeft _)
  let a : Y ≃ₜ ↥(P 0 ∩ (P 1 ∪ P 2)) := hemb.toHomeomorph.trans (Homeomorph.setCongr hrim)
  let b : Y × Ioo (0 : ℝ) 1 ≃ₜ ↥(U ∩ (P 1 ∪ P 2)ᶜ) :=
    (hθ.comp hι).toHomeomorph.trans (Homeomorph.setCongr hNB)
  have hP : ∀ p, θ p ∈ P 0 := fun p => (hr.subset (mem_range_self p)).1
  set t₀ : Ioo (0 : ℝ) 1 := c.symm.toFun ⟨⟩
  have ht : ∀ s : I, (1 - (s : ℝ)) * t₀ ∈ Ico (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg (sub_nonneg.2 s.2.2) t₀.2.1.le,
      (mul_le_of_le_one_left t₀.2.1.le (sub_le_self _ s.2.1)).trans_lt t₀.2.2⟩
  refine ⟨U, hU, hUV, hUe, ⟨(Homeomorph.setCongr hV).toHomotopyEquiv.trans hint⟩,
    a.symm.toHomotopyEquiv.trans ((Homeomorph.prodPUnit Y).symm.toHomotopyEquiv.trans
      (((ContinuousMap.HomotopyEquiv.refl Y).prodCongr c.symm).trans b.toHomotopyEquiv)),
    ⟨inclusion (hV.subset.trans sdiff_subset), continuous_inclusion _⟩, ⟨{
      toFun := fun p => ⟨θ (a.symm p.2, ⟨(1 - (p.1 : ℝ)) * t₀, ht p.1⟩), hP _⟩
      continuous_toFun := (hθ.continuous.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (congrArg θ (Prod.ext rfl (Subtype.ext ?_)))
      map_one_left := fun x => Subtype.ext ?_ }⟩⟩
  · show (1 - ((0 : I) : ℝ)) * t₀ = t₀
    simp
  · have h1 : (⟨(1 - ((1 : I) : ℝ)) * t₀, ht 1⟩ : Ico (0 : ℝ) 1) = ⟨0, le_rfl, zero_lt_one⟩ :=
      Subtype.ext (by simp)
    exact (congrArg (fun t => θ (a.symm x, t)) h1).trans
      (congrArg Subtype.val (a.apply_symm_apply x))

/-- **The Euler characteristic of a space cut into three pieces.** -/
theorem hasFiniteEuler (h : IsCutInThree g k P) :
    HasFiniteEuler X (2 + g - k 0 - k 1 - k 2) := by
  have hH : ∀ {S : Type} [TopologicalSpace S] {n : ℕ},
      ContinuousMap.HomotopyEquiv S (handlebody n) → HasFiniteEuler S (1 - n) := fun e =>
    (hasFiniteEuler_of_homeomorph_handlebody (Homeomorph.refl _)).of_homotopyEquiv e
  obtain ⟨U₁, U₂, hU₁, hU₂, hU₁₂, ⟨e₁⟩, ⟨e₂⟩, ⟨e₁₂⟩⟩ := h.exists_cover_pieces
  obtain ⟨p₁⟩ := h.nonempty_homotopyEquiv_piece 1
  obtain ⟨p₂⟩ := h.nonempty_homotopyEquiv_piece 2
  have hP := HasFiniteEuler.of_cover hU₁ hU₂ hU₁₂ (hH (e₁.trans p₁)) (hH (e₂.trans p₂))
    ((h.face_euler 2).1.of_homotopyEquiv e₁₂)
  obtain ⟨U, hU, hUV, ⟨eU⟩, ⟨eV⟩, eI, -⟩ := h.exists_cover
  have := HasFiniteEuler.of_cover hU
    ((h.isClosed_piece 1).union (h.isClosed_piece 2)).isOpen_compl hUV (hP.of_homotopyEquiv eU)
    (hH eV) ((h.hasFiniteEuler_rim 0).of_homotopyEquiv eI.symm)
  convert this using 1
  ring

end IsCutInThree

end HandleCalculus

end
