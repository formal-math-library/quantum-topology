/-
A bicollar of the open common part of two compact manifolds.
-/
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.StableMappingClass.BirmanCraggs.Bicollar
import Canon.Lemmas.TopManifold.TwoPieceChart

/-!
# Bicollars of open common parts

Two compact three-manifolds cover a space, and in an open set their boundaries are their common
part; the points of either outside the open set are on its boundary.  Then the common part in the
open set, which need not be compact, has a bicollar there: the collars of the two boundaries,
restricted to it, are put together.

## Main results

* `FloerTheory.BorderedUniqueness.exists_openBicollar`: the bicollar.
-/

open Set Topology
open scoped NNReal unitInterval

noncomputable section

namespace FloerTheory.BorderedUniqueness

open StableMappingClass.BirmanCraggs

/-- The height in a collar is an open embedding of the half-line in the interval. -/
private theorem isOpenEmbedding_halfHeight :
    IsOpenEmbedding fun r : ℝ≥0 => collarHeight r := by
  let P : Set I := {s | (s : ℝ) < 1}
  have hP : IsOpen P := isOpen_Iio.preimage continuous_subtype_val
  let e : ℝ≥0 ≃ₜ P :=
    { toFun := fun r => ⟨collarHeight r, collarHeight_lt_one _⟩
      invFun := fun s => ⟨(s.1 : ℝ) / (1 - s.1),
        div_nonneg s.1.2.1 (sub_nonneg.2 (le_of_lt s.2))⟩
      left_inv := fun r => Subtype.ext ((abs_eq_of_collarHeight r).trans (abs_of_nonneg r.2))
      right_inv := fun s => Subtype.ext (collarHeight_div s.2)
      continuous_toFun :=
        (continuous_collarHeight.comp NNReal.continuous_coe).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun s => ?_) _
        have : ((s.1 : I) : ℝ) < 1 := s.2
        linarith }
  exact hP.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

variable {T : Type*} [TopologicalSpace T] {A B O : Set T}

/-- One side: an open collar in `A` of the common part. -/
private theorem exists_halfCollar [CompactSpace A] (hA : TopManifold.IsTopologicalManifold 3 A)
    (hO : IsOpen O)
    (hbd : ∀ x : A, x ∈ TopManifold.boundary 3 A ↔ (x : T) ∈ B ∨ (x : T) ∉ O) :
    ∃ F : ℝ≥0 × ↥(A ∩ B ∩ O) → A, IsOpenEmbedding F ∧ (∀ w, (F (0, w) : T) = w) ∧
      (∀ q, (F q : T) ∈ B → q.1 = 0) ∧ ∀ q, (F q : T) ∈ O := by
  obtain ⟨k, hk, hk0, hkb, hko⟩ := TopManifold.exists_boundaryCollar hA
  let Q : Set ↥(TopManifold.boundary 3 A) := {y | (y.1 : T) ∈ O}
  have hQ : IsOpen Q := hO.preimage (continuous_subtype_val.comp continuous_subtype_val)
  let η : ↥(A ∩ B ∩ O) ≃ₜ Q :=
    { toFun := fun w => ⟨⟨⟨w, w.2.1.1⟩, (hbd _).2 (Or.inl w.2.1.2)⟩, w.2.2⟩
      invFun := fun y => ⟨y.1.1.1, ⟨y.1.1.2, ((hbd _).1 y.1.2).resolve_right (not_not.2 y.2)⟩, y.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let G : ℝ≥0 × ↥(A ∩ B ∩ O) → ↥(TopManifold.boundary 3 A) × I :=
    fun q => (η q.2, collarHeight q.1)
  have hG : IsOpenEmbedding G :=
    ((hQ.isOpenEmbedding_subtypeVal.comp η.isOpenEmbedding).prodMap
      isOpenEmbedding_halfHeight).comp (Homeomorph.prodComm _ _).isOpenEmbedding
  have hG1 : range G ⊆ {p | (p.2 : ℝ) < 1} := by
    rintro _ ⟨q, rfl⟩
    exact collarHeight_lt_one _
  have hopen : IsOpen (k '' range G) := by
    obtain ⟨V, hV, hVG⟩ := hk.isInducing.isOpen_iff.1 hG.isOpen_range
    have e : k '' range G = V ∩ k '' {p | (p.2 : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hVG.symm.subset hy, y, hG1 hy, rfl⟩
      · rintro ⟨hx, y, -, rfl⟩
        exact ⟨y, hVG.subset hx, rfl⟩
    rw [e]
    exact hV.inter hko
  refine ⟨k ∘ G, ⟨hk.isEmbedding.comp hG.isEmbedding, by rwa [range_comp]⟩, fun w => ?_,
    fun q hq => ?_, fun q => ?_⟩
  · show (k ((η w).1, collarHeight ((0 : ℝ≥0) : ℝ)) : T) = w
    rw [NNReal.coe_zero, collarHeight_zero, hk0]
    rfl
  · exact NNReal.coe_eq_zero.1
      (eq_zero_of_collarHeight_eq_zero (hkb _ _ ((hbd _).2 (Or.inl hq))))
  · by_contra hq
    have h0 : collarHeight (q.1 : ℝ) = 0 := hkb _ _ ((hbd _).2 (Or.inr hq))
    refine hq ?_
    show (k ((η q.2).1, collarHeight (q.1 : ℝ)) : T) ∈ O
    rw [h0, hk0]
    exact (η q.2).2

/-- **The bicollar of an open common part.**  Two compact manifolds cover the space, and a point
of either is on its boundary exactly if it is in the other or off the open set `O`.  Then the
common part in `O` has a bicollar in `O`, the negative heights in the first piece. -/
theorem exists_openBicollar [T2Space T] [CompactSpace A] [CompactSpace B]
    (hA : TopManifold.IsTopologicalManifold 3 A) (hB : TopManifold.IsTopologicalManifold 3 B)
    (hcov : A ∪ B = univ) (hO : IsOpen O)
    (hbA : ∀ x : A, x ∈ TopManifold.boundary 3 A ↔ (x : T) ∈ B ∨ (x : T) ∉ O)
    (hbB : ∀ x : B, x ∈ TopManifold.boundary 3 B ↔ (x : T) ∈ A ∨ (x : T) ∉ O) :
    ∃ c : ↥(A ∩ B ∩ O) × ℝ → T, IsOpenEmbedding c ∧ range c ⊆ O ∧ (∀ w, c (w, 0) = w) ∧
      (∀ w t, c (w, t) ∈ A ↔ t ≤ 0) ∧ ∀ w t, c (w, t) ∈ B ↔ 0 ≤ t := by
  have hAc : IsClosed A := (isCompact_iff_compactSpace.2 inferInstance).isClosed
  have hBc : IsClosed B := (isCompact_iff_compactSpace.2 inferInstance).isClosed
  obtain ⟨F₁, hF₁, hF₁0, hF₁B, hF₁O⟩ := exists_halfCollar hA hO hbA
  obtain ⟨F₂, hF₂, hF₂0, hF₂A, hF₂O⟩ := exists_halfCollar (B := A) hB hO hbB
  let swp : ↥(A ∩ B ∩ O) ≃ₜ ↥(B ∩ A ∩ O) := Homeomorph.setCongr (by rw [inter_comm A B])
  let F₂' : ℝ≥0 × ↥(A ∩ B ∩ O) → B := fun q => F₂ (q.1, swp q.2)
  have hF₂' : IsOpenEmbedding F₂' :=
    hF₂.comp (IsOpenEmbedding.id.prodMap swp.isOpenEmbedding)
  obtain ⟨c, hc, hcneg, hcpos⟩ := TopManifold.exists_bicollar_of_two_pieces
    hAc.isClosedEmbedding_subtypeVal hBc.isClosedEmbedding_subtypeVal
    (by rwa [Subtype.range_coe, Subtype.range_coe]) hF₁ hF₂'
    (fun w => (hF₁0 w).trans (hF₂0 (swp w)).symm)
    (fun q hq => hF₁B q (Subtype.range_coe.subset hq))
    (fun q hq => hF₂A _ (Subtype.range_coe.subset hq))
  have hneg : ∀ w {t : ℝ}, t ≤ 0 → c (w, t) = F₁ ((-t).toNNReal, w) := fun w t ht => by
    rw [← hcneg, Real.coe_toNNReal _ (neg_nonneg.2 ht), neg_neg]
  have hpos : ∀ w {t : ℝ}, 0 ≤ t → c (w, t) = F₂' (t.toNNReal, w) := fun w t ht => by
    rw [← hcpos, Real.coe_toNNReal _ ht]
  refine ⟨c, hc, ?_, fun w => ?_, fun w t => ⟨fun h => ?_, fun ht => ?_⟩,
    fun w t => ⟨fun h => ?_, fun ht => ?_⟩⟩
  · rintro _ ⟨⟨w, t⟩, rfl⟩
    rcases le_total t 0 with ht | ht
    · rw [hneg w ht]; exact hF₁O _
    · rw [hpos w ht]; exact hF₂O _
  · rw [hpos w le_rfl, Real.toNNReal_zero]
    exact hF₂0 (swp w)
  · by_contra ht
    rw [hpos w (not_le.1 ht).le] at h
    exact ht (Real.toNNReal_eq_zero.1 (hF₂A _ h))
  · rw [hneg w ht]; exact Subtype.prop _
  · by_contra ht
    rw [hneg w (not_le.1 ht).le] at h
    exact ht (neg_nonpos.1 (Real.toNNReal_eq_zero.1 (hF₁B _ h)))
  · rw [hpos w ht]; exact Subtype.prop _

end FloerTheory.BorderedUniqueness

end
