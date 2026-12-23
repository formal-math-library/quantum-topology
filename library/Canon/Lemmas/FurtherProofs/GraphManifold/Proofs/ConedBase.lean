/-
The space of fibres of a Seifert fibred piece of a manifold, closed by a point for each end.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CollarTree
import Canon.Lemmas.FurtherProofs.GraphManifold.ConedSurface
import Canon.Lemmas.Topology.PermuteComponents
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Base

/-!
# The coned base of a piece

A closed manifold is cut along tori.  If one of the pieces is Seifert fibred, then the manifold is
mapped to a closed surface: the fibres of the piece and all that lies behind each of its tori are
collapsed to points.

## Main definition and results

* `GraphManifold.HasEnds.mem_boundary_iff`: the boundary of the closed piece.
* `GraphManifold.IsConedBase`: the map to the surface.
* `GraphManifold.HasEnds.exists_isConedBase`
-/

open Topology Manifold3 Metric Set Function
open scoped Manifold unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

variable {Y : Type} [TopologicalSpace Y] {J : Type} {P : Set Y}
  {c : J → (Circle × Circle) × ℝ → Y} {W : J → Set Y}

/-- The closed piece consists of the open one and the tori. -/
theorem HasEnds.mem_piece_iff (h : HasEnds P c W) {y : Y} :
    y ∈ (⋃ j, interior (W j))ᶜ ↔ y ∈ P ∨ ∃ j k, c j (k, 0) = y := by
  rw [mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun hy => ?_, ?_⟩
  · by_cases hP : y ∈ P
    · exact .inl hP
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h.compl_eq ▸ hP : y ∈ ⋃ j, W j)
    have := hy j
    rw [h.interior_eq, mem_sdiff, not_and, not_not] at this
    exact .inr ⟨j, this hj⟩
  · rintro (hy | ⟨i, k, rfl⟩) j hj
    · exact (h.compl_eq.symm ▸ mem_iUnion.2 ⟨j, interior_subset hj⟩ : y ∈ Pᶜ) hy
    · obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (h.pairwise_disjoint hij) ((h.mem_iff i _).2 le_rfl)
          (interior_subset hj)
      rw [h.interior_eq] at hj
      exact hj.2 ⟨k, rfl⟩

/-- The boundary of the closed piece consists of the tori. -/
theorem HasEnds.mem_boundary_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [Finite J]
    (h : HasEnds P c W) (y : ↥(⋃ j, interior (W j))ᶜ) :
    y ∈ TopManifold.boundary 3 ↥(⋃ j, interior (W j))ᶜ ↔ ∃ j k, c j (k, 0) = y := by
  rcases h.mem_piece_iff.1 y.2 with hy | ⟨j, k, hk⟩
  · have hP : IsOpen P := by
      rw [← isClosed_compl_iff, h.compl_eq]
      exact isClosed_iUnion_of_finite h.isClosed
    have hPK : P ⊆ (⋃ j, interior (W j))ᶜ := fun z hz => h.mem_piece_iff.2 (.inl hz)
    have hi : IsOpenEmbedding (inclusion hPK) :=
      IsOpenEmbedding.inclusion hPK (hP.preimage continuous_subtype_val)
    refine iff_of_false (fun hb => ?_) ?_
    · have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding hi ⟨y, hy⟩).1 hb
      rw [TopManifold.boundary_subtype_of_isOpen hP,
        TopManifold.boundary_eq_empty_of_chartedSpace] at this
      exact this
    · rintro ⟨j, k, hk⟩
      exact (h.compl_eq.symm ▸ mem_iUnion.2 ⟨j, hk ▸ (h.mem_iff j (k, 0)).2 le_rfl⟩ : (y : Y) ∈ Pᶜ)
        hy
  · refine iff_of_true ?_ ⟨j, k, hk⟩
    let U : Set ((Circle × Circle) × I) := {p | (p.2 : ℝ) < 1}
    have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hmem : ∀ p : (Circle × Circle) × ℝ, c j p ∈ (⋃ j, interior (W j))ᶜ ↔ p.2 ≤ 0 := fun p => by
      rw [h.mem_piece_iff]
      refine ⟨?_, fun hp => (h.mem_or j p).imp_right fun hW => ⟨j, p.1, ?_⟩⟩
      · rintro (hp | ⟨i, k, hk⟩)
        · exact not_lt.1 fun h0 => (h.compl_eq.symm ▸ mem_iUnion.2
            ⟨j, (h.mem_iff j p).2 h0.le⟩ : c j p ∈ Pᶜ) hp
        · have hi : c j p ∈ W i := hk ▸ (h.mem_iff i (k, 0)).2 le_rfl
          have hj : c j p ∈ W j := (h.mem_or j p).resolve_left
            (h.compl_eq.symm ▸ mem_iUnion.2 ⟨i, hi⟩ : c j p ∈ Pᶜ)
          obtain rfl : i = j := by
            by_contra hij
            exact disjoint_left.1 (h.pairwise_disjoint hij) hi hj
          rw [← (h.isOpenEmbedding i).injective hk]
      · rw [← hp.antisymm ((h.mem_iff j p).1 hW)]
    let f : U → ↥(⋃ j, interior (W j))ᶜ := fun p =>
      ⟨c j (p.1.1, -(p.1.2 : ℝ)), (hmem _).2 (neg_nonpos.2 p.1.2.2.1)⟩
    have hg : IsEmbedding fun p : U => (p.1.1, -(p.1.2 : ℝ)) :=
      (IsEmbedding.id.prodMap ((Homeomorph.neg ℝ).isEmbedding.comp .subtypeVal)).comp .subtypeVal
    have hf : IsOpenEmbedding f := by
      refine ⟨((h.isOpenEmbedding j).isEmbedding.comp hg).codRestrict _ _, ?_⟩
      convert ((h.isOpenEmbedding j).isOpenMap _ (isOpen_lt (continuous_const (y := -1))
        continuous_snd)).preimage continuous_subtype_val using 1
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨p, rfl⟩
        exact ⟨_, neg_lt_neg (show (p.1.2 : ℝ) < 1 from p.2), rfl⟩
      · rintro ⟨p, hp, hz⟩
        have h1 : p.2 ≤ 0 := (hmem p).1 (hz ▸ z.2)
        exact ⟨⟨(p.1, ⟨-p.2, by linarith, by linarith [mem_ofPred_eq ▸ hp]⟩), by
          show -p.2 < 1; linarith [show -1 < p.2 from hp]⟩, Subtype.ext (by simp [f, hz])⟩
    have h0 : f ⟨(k, 0), by simp [U]⟩ = y := Subtype.ext (by simp [f, hk])
    rw [← h0, TopManifold.mem_boundary_iff_of_isOpenEmbedding hf,
      TopManifold.boundary_subtype_of_isOpen hU, TopManifold.boundary_torus_prod_unitInterval]
    exact .inl rfl

/-- The boundary circles of the space of fibres of the closed piece lie under the tori. -/
theorem HasEnds.exists_fibreSpace_collar [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [Finite J] (h : HasEnds P c W)
    (S : SeifertFibration ↥(⋃ j, interior (W j))ᶜ) :
    ∃ (r : ℕ) (κ : (Fin r × Circle) × I → Quotient S.fibres) (i : J → Fin r), IsClosedEmbedding κ ∧
      IsOpen (κ '' {a | (a.2 : ℝ) < 1}) ∧ Bijective i ∧
      (∀ j y, (∃ u, κ ((i j, u), 0) = S.fibreMk y) ↔ ∃ k, c j (k, 0) = y) ∧
      ∀ a t y, S.fibreMk y = κ (a, t) → y ∈ TopManifold.boundary 3 ↥(⋃ j, interior (W j))ᶜ →
        t = 0 := by
  have : CompactSpace ↥(⋃ j, interior (W j))ᶜ := isCompact_iff_compactSpace.1
    (isOpen_iUnion fun j => isOpen_interior).isClosed_compl.isCompact
  have := S.t2Space_fibreSpace
  obtain ⟨r, κ, hκ, hκ0, hκt, hκo⟩ := S.exists_fibreSpace_collar
  let T : J → Set ↥(⋃ j, interior (W j))ᶜ := fun j => {y | ∃ k, c j (k, 0) = y}
  let τ : ∀ j, Circle × Circle → ↥(⋃ j, interior (W j))ᶜ := fun j k =>
    ⟨c j (k, 0), h.mem_piece_iff.2 (.inr ⟨j, k, rfl⟩)⟩
  have hτ : ∀ j, Continuous (τ j) := fun j =>
    ((h.isOpenEmbedding j).continuous.comp (by fun_prop)).subtype_mk _
  have hT : ∀ j, T j = range (τ j) := fun j => by
    ext y
    exact exists_congr fun k => ⟨fun hk => Subtype.ext hk, fun hk => congrArg Subtype.val hk⟩
  have hTc : ∀ j, IsClosed (T j) := fun j => hT j ▸ (isCompact_range (hτ j)).isClosed
  have hTd : Pairwise (Disjoint on T) := fun i j hij => disjoint_left.2 fun y ⟨k, hk⟩ ⟨k', hk'⟩ =>
    disjoint_left.1 (h.pairwise_disjoint hij) (hk ▸ (h.mem_iff i (k, 0)).2 le_rfl)
      (hk' ▸ (h.mem_iff j (k', 0)).2 le_rfl)
  have hB : TopManifold.boundary 3 ↥(⋃ j, interior (W j))ᶜ = ⋃ j, T j := by
    ext y
    rw [h.mem_boundary_iff, mem_iUnion]
    rfl
  -- the tori are unions of fibres
  have hsat : ∀ j, ∀ y ∈ T j, ∀ z, S.fibreMk z = S.fibreMk y → z ∈ T j := fun j y hy z hz => by
    refine (S.isConnected_fibre y).isPreconnected.subset_of_subset_iUnion_of_isClosed hTc hTd
      (fun x hx => ?_) ⟨y, S.fibres.refl y, hy⟩ (S.fibreMk_eq_iff.1 hz)
    rw [← hB]
    exact S.mem_boundary_of_rel (hB.symm ▸ mem_iUnion.2 ⟨j, hy⟩) hx
  let A : J → Set (Quotient S.fibres) := fun j => S.fibreMk '' T j
  let C : Fin r → Set (Quotient S.fibres) := fun i => range fun u => κ ((i, u), 0)
  have hA : ∀ j, IsClosed (A j) := fun j => ((hTc j).isCompact.image S.continuous_fibreMk).isClosed
  have hC : ∀ i, IsClosed (C i) := fun i =>
    (isCompact_range (hκ.continuous.comp (by fun_prop))).isClosed
  have hAd : Pairwise (Disjoint on A) := fun i j hij => disjoint_left.2 (by
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    exact disjoint_left.1 (hTd hij) hy (hsat j z hz y hzy.symm))
  have hCd : Pairwise (Disjoint on C) := fun i j hij => disjoint_left.2 (by
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact hij (congrArg (fun a => a.1.1) (hκ.injective hv)).symm)
  have hU : ⋃ j, A j = ⋃ i, C i := by
    rw [← image_iUnion, ← hB, ← hκ0]
    ext b
    simp [C, Prod.exists]
  have hAp : ∀ j, IsPreconnected (A j) := fun j => by
    refine IsPreconnected.image ?_ _ S.continuous_fibreMk.continuousOn
    exact hT j ▸ isPreconnected_range (hτ j)
  have hCp : ∀ i, IsPreconnected (C i) := fun i =>
    isPreconnected_range (hκ.continuous.comp (by fun_prop))
  have hAn : ∀ j, ∃ b, b ∈ A j := fun j =>
    ⟨S.fibreMk (τ j (1, 1)), mem_image_of_mem _ (hT j ▸ mem_range_self _)⟩
  have hAC : ∀ j, ∃ i, A j = C i := fun j => by
    obtain ⟨b, hb⟩ := hAn j
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.subset (mem_iUnion.2 ⟨j, hb⟩))
    exact ⟨i, ((hAp j).subset_of_subset_iUnion_of_isClosed hC hCd
      ((subset_iUnion A j).trans hU.subset) ⟨b, hb, hi⟩).antisymm
      ((hCp i).subset_of_subset_iUnion_of_isClosed hA hAd
        ((subset_iUnion C i).trans hU.symm.subset) ⟨b, hi, hb⟩)⟩
  choose i hi using hAC
  refine ⟨r, κ, i, hκ, hκo, ⟨fun j j' hj => ?_, fun k => ?_⟩, fun j y => ?_, fun a t y hy hb =>
    hκt a t (hy ▸ mem_image_of_mem _ hb)⟩
  · by_contra hne
    obtain ⟨b, hb⟩ := hAn j
    exact disjoint_left.1 (hAd hne) hb (by rwa [hi j', ← hj, ← hi j])
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.symm.subset (mem_iUnion.2 ⟨k, (1 : Circle), rfl⟩))
    refine ⟨j, ?_⟩
    by_contra hne
    exact disjoint_left.1 (hCd hne) (hi j ▸ hj) ⟨1, rfl⟩
  · have : S.fibreMk y ∈ C (i j) ↔ y ∈ T j := by
      rw [← hi]
      exact ⟨fun ⟨z, hz, hzy⟩ => hsat j z hz y hzy.symm, mem_image_of_mem _⟩
    exact this

/-- The map `q` to the surface `X` collapses each set `W j` to the point `x j` and the fibres of the
closed piece between them; `π` is the induced map of the space of fibres. -/
structure IsConedBase (W : J → Set Y) (S : SeifertFibration ↥(⋃ j, interior (W j))ᶜ) {X : Type}
    [TopologicalSpace X] (π : Quotient S.fibres → X) (q : Y → X) (x : J → X) : Prop where
  continuous_base : Continuous π
  surjective_base : Surjective π
  eq_of_base_eq {a b : Quotient S.fibres} : π a = π b → (∀ j, x j ≠ π a) → a = b
  continuous : Continuous q
  apply_coe (y : ↥(⋃ j, interior (W j))ᶜ) : q y = π (S.fibreMk y)
  eq_iff {y : Y} {j : J} : q y = x j ↔ y ∈ W j

/-- The space of fibres of the closed piece, with its boundary circles collapsed to points, is a
closed surface. -/
theorem HasEnds.exists_isConedBase [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [Finite J] (h : HasEnds P c W)
    (S : SeifertFibration ↥(⋃ j, interior (W j))ᶜ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (π : Quotient S.fibres → X) (q : Y → X) (x : J → X),
      T2Space X ∧ CompactSpace X ∧ Nonempty (ChartedSpace ℂ X) ∧ IsConedBase W S π q x ∧
      ∀ j, ∃ (φ : closedBall (0 : ℂ) 1 → X) (w : Circle × I → Quotient S.fibres),
        IsClosedEmbedding φ ∧ Continuous w ∧ Injective w ∧
        (∀ (u : Circle) (t : I) (z : closedBall (0 : ℂ) 1), ((t : ℝ) : ℂ) * u = z →
          π (w (u, t)) = φ z) ∧
        (∀ y, (∃ u, w (u, 0) = S.fibreMk y) ↔ ∃ k, c j (k, 0) = y) ∧
        ∀ a y, S.fibreMk y = w a → y ∈ TopManifold.boundary 3 ↥(⋃ j, interior (W j))ᶜ →
          a.2 = 0 := by
  classical
  have : CompactSpace ↥(⋃ j, interior (W j))ᶜ := isCompact_iff_compactSpace.1
    (isOpen_iUnion fun j => isOpen_interior).isClosed_compl.isCompact
  have := S.t2Space_fibreSpace
  have : CompactSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.compactSpace S.continuous_fibreMk
  obtain ⟨r, κ, i, hκ, hκo, hi, hκT, hκt⟩ := h.exists_fibreSpace_collar S
  have hT : ∀ a : Fin r × Circle, ∃ j y k, i j = a.1 ∧ S.fibreMk y = κ (a, 0) ∧ c j (k, 0) = y :=
    fun a => by
      obtain ⟨j, hj⟩ := hi.2 a.1
      obtain ⟨y, hy⟩ := S.fibreMk_surjective (κ (a, 0))
      obtain ⟨k, hk⟩ := (hκT j y).1 ⟨a.2, by rw [hj, hy]⟩
      exact ⟨j, y, k, hj, hy, hk⟩
  obtain ⟨X, _, π, φ, hX2, hXc, hX, hπ, hπs, hπe, hφ, hπφ⟩ :=
    exists_coned hκ hκo fun b hb => by
      have hb' : b ∉ TopManifold.boundary 2 (Quotient S.fibres) := fun hb' => by
        rw [S.boundary_fibreSpace] at hb'
        obtain ⟨y, hy, rfl⟩ := hb'
        obtain ⟨j, k, hk⟩ := (h.mem_boundary_iff y).1 hy
        obtain ⟨u, hu⟩ := (hκT j y).2 ⟨k, hk⟩
        exact hb ⟨_, hu⟩
      rw [S.isTopologicalManifold_fibreSpace.mem_boundary_iff, not_not] at hb'
      obtain ⟨Ψ, hΨ⟩ := hb'
      exact ⟨Ψ.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
        hΨ, trivial⟩
  let x : J → X := fun j => π (κ ((i j, 1), 0))
  have hπ0 : ∀ l u v, π (κ ((l, u), 0)) = π (κ ((l, v), 0)) := fun l u v =>
    (hπφ l u 0 ⟨0, mem_closedBall_self zero_le_one⟩ (by simp)).trans
      (hπφ l v 0 _ (by simp)).symm
  have hx : ∀ j b, π b = x j ↔ ∃ u, κ ((i j, u), 0) = b := fun j b => by
    refine ⟨fun hb => ?_, ?_⟩
    · rcases hπe _ _ hb with rfl | ⟨l, u, v, rfl, h2⟩
      · exact ⟨1, rfl⟩
      · obtain rfl : l = i j := congrArg (fun a => a.1.1) (hκ.injective h2)
        exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact hπ0 _ _ _
  have hxi : Injective x := fun j j' hj => by
    obtain ⟨u, hu⟩ := (hx j' _).1 hj
    exact hi.1 (congrArg (fun a => a.1.1) (hκ.injective hu)).symm
  have hxT : ∀ j y, π (S.fibreMk y) = x j ↔ (y : Y) ∈ W j := fun j y => by
    rw [hx, hκT]
    refine ⟨fun ⟨k, hk⟩ => hk ▸ (h.mem_iff j (k, 0)).2 le_rfl, fun hy => ?_⟩
    rcases h.mem_piece_iff.1 y.2 with hP | ⟨j', k, hk⟩
    · exact absurd hP (h.compl_eq.symm ▸ mem_iUnion.2 ⟨j, hy⟩ : (y : Y) ∈ Pᶜ)
    · obtain rfl : j' = j := by
        by_contra hne
        exact disjoint_left.1 (h.pairwise_disjoint hne) (hk ▸ (h.mem_iff j' (k, 0)).2 le_rfl) hy
      exact ⟨k, hk⟩
  have hex : ∀ y, y ∉ (⋃ j, interior (W j))ᶜ → ∃ j, y ∈ W j := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (not_notMem.1 hy)
    exact ⟨j, interior_subset hj⟩
  let q : Y → X := fun y => if hy : y ∈ (⋃ j, interior (W j))ᶜ then π (S.fibreMk ⟨y, hy⟩)
    else x (hex y hy).choose
  have hq : ∀ y : ↥(⋃ j, interior (W j))ᶜ, q y = π (S.fibreMk y) := fun y => dif_pos y.2
  have hqW : ∀ y j, q y = x j ↔ y ∈ W j := fun y j => by
    by_cases hy : y ∈ (⋃ j, interior (W j))ᶜ
    · rw [show q y = _ from hq ⟨y, hy⟩, hxT]
    · have h1 := (hex y hy).choose_spec
      rw [show q y = _ from dif_neg hy, hxi.eq_iff]
      refine ⟨fun hj => hj ▸ h1, fun hj => ?_⟩
      by_contra hne
      exact disjoint_left.1 (h.pairwise_disjoint hne) h1 hj
  refine ⟨X, _, π, q, x, hX2, hXc, hX, ⟨hπ, hπs, fun {a b} hab ha => ?_, ?_, hq, hqW _ _⟩, fun j =>
    ⟨φ (i j), fun a => κ ((i j, a.1), a.2), hφ _, hκ.continuous.comp (by fun_prop),
      fun a b hab => ?_, fun u t z hz => hπφ _ _ _ _ hz, hκT j, fun a y hy hb => hκt _ _ y hy hb⟩⟩
  · refine (hπe a b hab).resolve_right ?_
    rintro ⟨l, u, v, rfl, -⟩
    obtain ⟨j, rfl⟩ := hi.2 l
    exact ha j (hπ0 _ _ _)
  · have hcov : (⋃ o : Option J, o.elim (⋃ j, interior (W j))ᶜ W) = univ :=
      eq_univ_of_forall fun y => by
        by_cases hy : y ∈ (⋃ j, interior (W j))ᶜ
        · exact mem_iUnion.2 ⟨none, hy⟩
        · obtain ⟨j, hj⟩ := hex y hy
          exact mem_iUnion.2 ⟨some j, hj⟩
    refine (locallyFinite_of_finite _).continuous hcov ?_ ?_
    · rintro (_ | j)
      exacts [(isOpen_iUnion fun j => isOpen_interior).isClosed_compl, h.isClosed j]
    · rintro (_ | j)
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (hπ.comp S.continuous_fibreMk).congr fun y => (hq y).symm
      · exact continuousOn_const.congr fun y hy => (hqW y j).2 hy
  · have := hκ.injective hab
    simp only [Prod.mk.injEq, true_and] at this
    exact Prod.ext this.1 this.2

end FurtherProofs.GraphManifold
