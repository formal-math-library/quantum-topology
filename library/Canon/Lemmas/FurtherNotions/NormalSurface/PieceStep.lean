/-
Pieces with common points on the sides of a face are matched in the face.
-/
import Canon.Lemmas.Checks.NormalSurface.SimplexIsotopy
import Canon.Lemmas.NormalSurface.Skeleton.FaceIsotopy
import Canon.Lemmas.NormalSurface.Skeleton.PieceLayout
import Canon.Lemmas.NormalSurface.Skeleton.TraceComponents

/-!
# Matching pieces in one face

Two families of disjoint pieces of a tetrahedron with the same numbers of pieces of each type, which
have the same points on all proper faces of a face, are carried onto one another in this face by a
homeomorphism that fixes the proper faces.  The face may be a vertex, an edge, a triangle or the
tetrahedron.

## Main results

* `NormalSurface.exists_bijOn_pieces`: the homeomorphism.
-/

open AbstractSimplicialComplex Set

namespace NormalSurface

variable {τ : Type*} {x : τ × Fin 10 → ℕ} {t : τ}
  {D D' : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4))}

/-- A point of the simplex lies in a closed face when its other coordinates vanish. -/
theorem mem_preimage_closedFace {ι : Type*} [Fintype ι] {u : Finset ι} {y : stdSimplex ℝ ι} :
    y ∈ (Subtype.val ⁻¹' closedFace u : Set (stdSimplex ℝ ι)) ↔ ∀ i ∉ u, y.1 i = 0 :=
  ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩

/-- An edge as a closed face. -/
theorem preimage_closedFace_pair (b c : Fin 4) :
    (Subtype.val ⁻¹' closedFace {b, c} : Set (stdSimplex ℝ (Fin 4))) = edgeOf b c := by
  ext y
  simp only [mem_preimage_closedFace, Finset.mem_insert, Finset.mem_singleton, not_or, and_imp]
  rfl

/-- A triangle as a closed face. -/
theorem preimage_closedFace_erase (a : Fin 4) :
    (Subtype.val ⁻¹' closedFace (Finset.univ.erase a) : Set (stdSimplex ℝ (Fin 4))) =
      faceSet a := by
  ext y
  simp only [mem_preimage_closedFace, Finset.mem_erase, Finset.mem_univ, and_true, not_not,
    forall_eq]
  rfl

/-- A homeomorphism that keeps the closed faces preserves the faces. -/
theorem isFacePreserving_of_closedFace {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (h : ∀ y G, (φ y).1 ∈ closedFace G ↔ y.1 ∈ closedFace G) : IsFacePreserving φ := fun y a => by
  have ha := fun z => Set.ext_iff.1 (preimage_closedFace_erase a) z
  exact (ha (φ y)).symm.trans ((h y _).trans (ha y))

/-- **Matching in an edge.** -/
theorem exists_bijOn_pieces_edge (hD : ∀ p, IsPieceOfType p.1 (D p))
    (hD' : ∀ p, IsPieceOfType p.1 (D' p)) (hd : Pairwise fun p q => Disjoint (D p) (D q))
    (hd' : Pairwise fun p q => Disjoint (D' p) (D' q)) {b c : Fin 4} (hbc : b ≠ c) :
    ∃ ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4), ContinuousOn ψ (edgeOf b c) ∧
      BijOn ψ (edgeOf b c) (edgeOf b c) ∧ ψ (cornerPoint b) = cornerPoint b ∧
        ψ (cornerPoint c) = cornerPoint c ∧
          ψ '' ((⋃ p, D p) ∩ edgeOf b c) = (⋃ p, D' p) ∩ edgeOf b c := by
  obtain ⟨a, hba, hca⟩ := (by decide : ∀ b c : Fin 4, ∃ a, b ≠ a ∧ c ≠ a) b c
  obtain ⟨L, hL, hu⟩ := exists_isArcLayout_pieces hD hd a
  obtain ⟨L', hL', hu'⟩ := exists_isArcLayout_pieces hD' hd' a
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfix : ∀ v, cornerPoint v ∈ edgeOf b c →
      skeletonMap (⋃ p, D p) (⋃ p, D' p) 1 (cornerPoint v) = cornerPoint v := fun v hv => by
    rw [eq_cornerPoint_iff]
    intro i hi
    rw [skeletonMap_eq_zero_iff _ _ hbc hone hv, cornerPoint_apply, Pi.single_eq_of_ne hi]
  have hmem : cornerPoint b ∈ edgeOf b c ∧ cornerPoint c ∈ edgeOf b c :=
    ⟨fun i hi _ => by rw [cornerPoint_apply, Pi.single_eq_of_ne hi],
      fun i _ hi => by rw [cornerPoint_apply, Pi.single_eq_of_ne hi]⟩
  refine ⟨skeletonMap (⋃ p, D p) (⋃ p, D' p) 1, ?_, bijOn_skeletonMap_edgeOf _ _ hbc hone,
    hfix b hmem.1, hfix c hmem.2, ?_⟩
  · exact (continuousOn_skeletonMap _ _ a).comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨hone, edgeOf_subset_faceBoundary hba hca hy⟩
  · have h := image_skeletonMap_layout hL hL' hu hu' (cornerPoint_notMem_iUnion hD)
      (cornerPoint_notMem_iUnion hD') hba hca hbc.symm
    rwa [hu, hu', inter_assoc, inter_assoc,
      inter_eq_self_of_subset_right (edgeOf_subset_faceSet hba hca)] at h

/-- **Matching in a triangle.** -/
theorem exists_bijOn_pieces_triangle (hD : ∀ p, IsPieceOfType p.1 (D p))
    (hD' : ∀ p, IsPieceOfType p.1 (D' p)) (hd : Pairwise fun p q => Disjoint (D p) (D q))
    (hd' : Pairwise fun p q => Disjoint (D' p) (D' q)) {a : Fin 4}
    (h : ∀ b c, b ≠ a → c ≠ a → b ≠ c → (⋃ p, D p) ∩ edgeOf b c = (⋃ p, D' p) ∩ edgeOf b c) :
    ∃ ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4), ContinuousOn ψ (faceSet a) ∧
      BijOn ψ (faceSet a) (faceSet a) ∧ (∀ y ∈ faceBoundary a, ψ y = y) ∧
        ψ '' ((⋃ p, D p) ∩ faceSet a) = (⋃ p, D' p) ∩ faceSet a := by
  obtain ⟨L, hL, hu⟩ := exists_isArcLayout_pieces hD hd a
  obtain ⟨L', hL', hu'⟩ := exists_isArcLayout_pieces hD' hd' a
  obtain ⟨ψ, hψ, hψb, hψL⟩ := hL.exists_isFaceMap hL' (e := id) continuousOn_id (bijOn_id _)
    (fun _ _ _ => Iff.rfl) fun b i hi => hL.image_eq_of_boundary hL' (fun b c hba hca hcb => by
      rw [image_id', hu, hu', inter_assoc, inter_assoc,
        inter_eq_self_of_subset_right (edgeOf_subset_faceSet hba hca), h b c hba hca hcb.symm])
      (fun _ _ _ _ _ _ _ _ _ h => h) hi
  refine ⟨ψ, hψ.continuousOn, hψ.bijOn, fun y hy => hψb hy, ?_⟩
  rw [← hu, ← hu', layoutUnion, layoutUnion]
  simp only [image_iUnion]
  exact iUnion_congr fun b => iUnion_congr fun i => iUnion_congr fun hi => hψL b i hi

/-- **Matching in the tetrahedron.** -/
theorem exists_homeomorph_pieces (hD : ∀ p, IsPieceOfType p.1 (D p))
    (hD' : ∀ p, IsPieceOfType p.1 (D' p)) (hd : Pairwise fun p q => Disjoint (D p) (D q))
    (hd' : Pairwise fun p q => Disjoint (D' p) (D' q))
    (h : (⋃ p, D p) ∩ simplexBoundary = (⋃ p, D' p) ∩ simplexBoundary) :
    ∃ ψ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4),
      (∀ y ∈ simplexBoundary, ψ y = y) ∧ ψ '' (⋃ p, D p) = ⋃ p, D' p := by
  have hcl : IsClosed simplexBoundary := by
    rw [show simplexBoundary = ⋃ a, faceSet a by ext y; simp [simplexBoundary, faceSet]]
    exact isClosed_iUnion_of_finite fun a =>
      isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const
  have hcomp : ∀ {k : Fin 10} {P : Set (stdSimplex ℝ (Fin 4))}, IsPieceOfType k P →
      IsCompact (P ∩ simplexBoundary) := fun {k P} hP => by
    obtain ⟨A, B, hcut, -, -⟩ := isGoodCut_of_disc_or_octagon (isNormalDisc_or_isOctagon hP)
    exact hcut.disc.isCompact.inter_right hcl
  have hcon : ∀ {k : Fin 10} {P : Set (stdSimplex ℝ (Fin 4))}, IsPieceOfType k P →
      IsConnected (P ∩ simplexBoundary) := fun hP =>
    isConnected_inter_simplexBoundary (isNormalDisc_or_isOctagon hP)
  obtain ⟨σ, hσ⟩ := exists_equiv_image_eq (f := id) (fun p => hcomp (hD p)) (fun p => hcon (hD p))
    (fun p => hcomp (hD' p)) (fun p => hcon (hD' p))
    (fun p q hpq => (hd hpq).mono inter_subset_left inter_subset_left)
    (fun p q hpq => (hd' hpq).mono inter_subset_left inter_subset_left) continuousOn_id
    (injOn_id _) (by rw [image_id, ← iUnion_inter, ← iUnion_inter, h])
  obtain ⟨ψ, hψ, hψD⟩ := exists_homeomorph_extend (D := D) (D' := fun p => D' (σ p)) hd
    (fun p q hpq => hd' (σ.injective.ne hpq)) (fun p => isNormalDisc_or_isOctagon (hD p))
    (fun p => isNormalDisc_or_isOctagon (hD' (σ p))) continuousOn_id (bijOn_id _) hσ
  refine ⟨ψ, fun y hy => hψ hy, ?_⟩
  rw [image_iUnion]
  simp only [hψD]
  exact σ.surjective.iUnion_comp fun p => D' p

/-- **Matching in one face.** -/
theorem exists_bijOn_pieces (hD : ∀ p, IsPieceOfType p.1 (D p))
    (hD' : ∀ p, IsPieceOfType p.1 (D' p)) (hd : Pairwise fun p q => Disjoint (D p) (D q))
    (hd' : Pairwise fun p q => Disjoint (D' p) (D' q)) (G : Finset (Fin 4))
    (h : ∀ u ⊂ G, (⋃ p, D p) ∩ Subtype.val ⁻¹' closedFace u =
      (⋃ p, D' p) ∩ Subtype.val ⁻¹' closedFace u) :
    ∃ ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4),
      ContinuousOn ψ (Subtype.val ⁻¹' closedFace G) ∧
        BijOn ψ (Subtype.val ⁻¹' closedFace G) (Subtype.val ⁻¹' closedFace G) ∧
          (∀ u ⊂ G, ∀ y : stdSimplex ℝ (Fin 4), y.1 ∈ closedFace u → ψ y = y) ∧
            ψ '' ((⋃ p, D p) ∩ Subtype.val ⁻¹' closedFace G) =
              (⋃ p, D' p) ∩ Subtype.val ⁻¹' closedFace G := by
  have hcard : G.card ≤ 4 := Finset.card_le_univ G
  obtain h1 | h2 | h3 | h4 : G.card ≤ 1 ∨ G.card = 2 ∨ G.card = 3 ∨ G.card = 4 := by omega
  · have hempty : ∀ {E : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4))},
        (∀ p, IsPieceOfType p.1 (E p)) → (⋃ p, E p) ∩ Subtype.val ⁻¹' closedFace G = ∅ :=
      fun {E} hE => eq_empty_of_forall_notMem fun y hy => by
        obtain ⟨i, hi⟩ : ∃ i, i ∈ G := by
          by_contra hn
          push Not at hn
          exact one_ne_zero ((coord_sum y).symm.trans
            (Finset.sum_eq_zero fun i _ => hy.2.2 i (hn i)))
        refine cornerPoint_notMem_iUnion hE i ?_
        rw [← (eq_cornerPoint_iff i y).2 fun j hj => hy.2.2 j fun hjG =>
          hj (Finset.card_le_one.1 h1 j hjG i hi)]
        exact hy.1
    exact ⟨id, continuousOn_id, bijOn_id _, fun _ _ _ _ => rfl, by
      rw [hempty hD, hempty hD', image_empty]⟩
  · obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.1 h2
    rw [preimage_closedFace_pair]
    obtain ⟨ψ, hψ, hψb, hb, hc, hψD⟩ := exists_bijOn_pieces_edge hD hD' hd hd' hbc
    refine ⟨ψ, hψ, hψb, fun u hu y hy => ?_, hψD⟩
    obtain ⟨i, hi, hiu⟩ := Finset.exists_of_ssubset hu
    have hy' : ∀ j, j ≠ b → j ≠ c → (y : Fin 4 → ℝ) j = 0 := fun j hjb hjc => hy.2 j fun hj => by
      have := hu.1 hj
      simp [hjb, hjc] at this
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [(eq_cornerPoint_iff c y).2 fun j hj => ?_, hc]
      by_cases hji : j = i
      · exact hji ▸ hy.2 i hiu
      · exact hy' j hji hj
    · rw [(eq_cornerPoint_iff b y).2 fun j hj => ?_, hb]
      by_cases hji : j = i
      · exact hji ▸ hy.2 i hiu
      · exact hy' j hj (Finset.mem_singleton.1 hi ▸ hji)
  · obtain ⟨a, rfl⟩ : ∃ a, G = Finset.univ.erase a := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show Gᶜ.card = 1 by
        rw [Finset.card_compl, h3, Fintype.card_fin])
      exact ⟨a, by rw [← compl_compl G, ha]; ext; simp⟩
    rw [preimage_closedFace_erase]
    obtain ⟨ψ, hψ, hψb, hfix, hψD⟩ := exists_bijOn_pieces_triangle hD hD' hd hd' (a := a)
      fun b c hba hca hbc => by
        rw [← preimage_closedFace_pair]
        refine h _ ⟨fun i hi => ?_, fun hle => ?_⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · exact Finset.mem_erase.2 ⟨hba, Finset.mem_univ _⟩
          · exact Finset.mem_erase.2 ⟨Finset.mem_singleton.1 hi ▸ hca, Finset.mem_univ _⟩
        · have := Finset.card_le_card hle
          rw [h3, Finset.card_pair hbc] at this
          omega
    refine ⟨ψ, hψ, hψb, fun u hu y hy => hfix y ?_, hψD⟩
    obtain ⟨i, hi, hiu⟩ := Finset.exists_of_ssubset hu
    exact ⟨hy.2 a fun ha => absurd (hu.1 ha) (Finset.notMem_erase a _), i,
      (Finset.mem_erase.1 hi).1, hy.2 i hiu⟩
  · obtain rfl : G = Finset.univ := Finset.eq_univ_of_card G h4
    have huniv : (Subtype.val ⁻¹' closedFace Finset.univ : Set (stdSimplex ℝ (Fin 4))) = univ :=
      eq_univ_of_forall fun y => ⟨y.2, fun i hi => (hi (Finset.mem_univ i)).elim⟩
    rw [huniv, inter_univ, inter_univ]
    obtain ⟨ψ, hψ, hψD⟩ := exists_homeomorph_pieces hD hD' hd hd' (by
      rw [show simplexBoundary = ⋃ a : Fin 4, Subtype.val ⁻¹' closedFace (Finset.univ.erase a) by
        simp only [preimage_closedFace_erase]
        ext y
        simp [simplexBoundary, faceSet], inter_iUnion, inter_iUnion]
      exact iUnion_congr fun a => h _ (Finset.erase_ssubset (Finset.mem_univ a)))
    refine ⟨ψ, ψ.continuous.continuousOn, bijOn_univ.2 ψ.bijective, fun u hu y hy => hψ y ?_, hψD⟩
    obtain ⟨i, -, hiu⟩ := Finset.exists_of_ssubset hu
    exact ⟨i, hy.2 i hiu⟩

end NormalSurface
