import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.TwoPieceChart

/-!
# Balls that a Heegaard surface splits

A chart of the Heegaard surface extends to a chart of the three-manifold in which the two
handlebodies are the two half-spaces: each handlebody has a collar of its boundary, and the two
collars over the chart are glued along it.

## Main results

* `FurtherTheory.LagrangianFloer.exists_splitBall`: the extended chart.
-/

open Set Topology TopManifold
open scoped NNReal unitInterval

namespace FurtherTheory.LagrangianFloer

universe u

/-- The half-line as the unit interval without its end. -/
noncomputable def halfLineToUnit (r : ℝ≥0) : I :=
  ⟨(r : ℝ) / (1 + r), by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩

/-- The half-line fills the interval up to its end. -/
theorem range_halfLineToUnit : range halfLineToUnit = {t : I | (t : ℝ) < 1} := by
  ext t
  constructor
  · rintro ⟨r, rfl⟩
    exact (div_lt_one (by positivity : (0 : ℝ) < 1 + r)).2 (lt_one_add _)
  · intro ht
    have h : 0 < 1 - (t : ℝ) := sub_pos.2 ht
    refine ⟨⟨t / (1 - t), div_nonneg t.2.1 h.le⟩, Subtype.ext ?_⟩
    change t / (1 - t : ℝ) / (1 + t / (1 - t)) = t
    field_simp
    ring

/-- The half-line is an open part of the interval. -/
theorem isOpenEmbedding_halfLineToUnit : IsOpenEmbedding halfLineToUnit := by
  have hm : StrictMono halfLineToUnit := fun r s h => by
    change (r : ℝ) / (1 + r) < s / (1 + s)
    have h' : (r : ℝ) < s := h
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨hm.isEmbedding_of_ordConnected ?_, ?_⟩ <;> rw [range_halfLineToUnit]
  · exact ⟨fun _ _ t ht z hz => (show (z : ℝ) ≤ t from hz.2).trans_lt ht⟩
  · exact isOpen_lt continuous_subtype_val continuous_const

/-- Over an open part of the boundary of a compact manifold there is a collar without end. -/
theorem exists_openCollar {X P : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace P]
    {n : ℕ} [NeZero n] (hX : IsTopologicalManifold n X) {f : P → boundary n X}
    (hf : IsOpenEmbedding f) :
    ∃ F : ℝ≥0 × P → X, IsOpenEmbedding F ∧ (∀ p, F (0, p) = f p) ∧
      ∀ q, F q ∈ boundary n X → q.1 = 0 := by
  obtain ⟨k, hk, hk₀, hk₁, ho⟩ := exists_boundaryCollar hX
  have hg : IsOpenEmbedding fun q : ℝ≥0 × P => (f q.2, halfLineToUnit q.1) :=
    (hf.prodMap isOpenEmbedding_halfLineToUnit).comp (Homeomorph.prodComm _ _).isOpenEmbedding
  have hz : halfLineToUnit 0 = 0 := Subtype.ext (zero_div _)
  refine ⟨_, ⟨hk.isEmbedding.comp hg.isEmbedding, ?_⟩, fun p => ?_, fun q hq => ?_⟩
  · obtain ⟨V, hV, hVg⟩ := hk.isInducing.isOpen_iff.1 hg.isOpen_range
    have : range (k ∘ fun q : ℝ≥0 × P => (f q.2, halfLineToUnit q.1)) =
        V ∩ k '' {p | (p.2 : ℝ) < 1} := by
      rw [range_comp, ← hVg]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨hp, p, ?_, rfl⟩
        obtain ⟨q, rfl⟩ := hVg ▸ hp
        exact range_halfLineToUnit.subset (mem_range_self q.1)
      · rintro _ ⟨hV, p, -, rfl⟩
        exact ⟨p, hV, rfl⟩
    rw [this]
    exact hV.inter ho
  · exact (congrArg (fun t => k (f p, t)) hz).trans (hk₀ _)
  · exact isOpenEmbedding_halfLineToUnit.injective ((hk₁ _ _ hq).trans hz.symm)

/-- Over a chart of the surface of a Heegaard splitting the first handlebody has a collar. -/
theorem exists_handlebodyCollar {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ}
    {U₀ U₁ : Set Y} (h : Manifold3.IsHeegaardSplitting g U₀ U₁) {P : Type*} [TopologicalSpace P]
    {f : P → ↥(U₀ ∩ U₁)} (hf : IsOpenEmbedding f) :
    ∃ F : ℝ≥0 × P → U₀, IsOpenEmbedding F ∧ (∀ p, (F (0, p) : Y) = f p) ∧
      ∀ q, (F q : Y) ∈ U₁ → q.1 = 0 := by
  obtain ⟨e, -⟩ := h.exists_homeomorph_fst
  have := h.compactSpace
  have : CompactSpace U₀ := isCompact_iff_compactSpace.1 h.isClosed_fst.isCompact
  have hmem (x : U₀) : x ∈ boundary 3 U₀ ↔ (x : Y) ∈ U₁ := by
    rw [h.boundary_fst]
    rfl
  let E : ↥(U₀ ∩ U₁) ≃ₜ boundary 3 U₀ :=
    { toFun := fun x => ⟨⟨x, x.2.1⟩, (hmem _).2 x.2.2⟩
      invFun := fun x => ⟨x.1, x.1.2, (hmem _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨F, hF, hF₀, hF₁⟩ := exists_openCollar
    (isTopologicalManifold_of_compactSpace
      (Manifold3.exists_halfSpaceChart_of_homeomorph_handlebody e)) (E.isOpenEmbedding.comp hf)
  exact ⟨F, hF, fun p => congrArg Subtype.val (hF₀ p), fun q hq => hF₁ q ((hmem _).2 hq)⟩

/-- A chart of the surface of a Heegaard splitting extends to a chart of the three-manifold in which
the two handlebodies are the two half-spaces. -/
theorem exists_splitBall {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
    (h : Manifold3.IsHeegaardSplitting g U₀ U₁) {f : ℂ → ↥(U₀ ∩ U₁)} (hf : IsOpenEmbedding f) :
    ∃ b : ℂ × ℝ → Y, IsOpenEmbedding b ∧ (∀ p, b (p, 0) = f p) ∧
      ∀ x, (b x ∈ U₀ ↔ x.2 ≤ 0) ∧ (b x ∈ U₁ ↔ 0 ≤ x.2) := by
  obtain ⟨F₀, hF₀, h₀, m₀⟩ := exists_handlebodyCollar h hf
  obtain ⟨F₁, hF₁, h₁, m₁⟩ := exists_handlebodyCollar h.symm
    ((Homeomorph.setCongr (inter_comm U₀ U₁)).isOpenEmbedding.comp hf)
  obtain ⟨b, hb, hn, hp⟩ := exists_bicollar_of_two_pieces
    h.isClosed_fst.isClosedEmbedding_subtypeVal h.isClosed_snd.isClosedEmbedding_subtypeVal
    (by rw [Subtype.range_coe, Subtype.range_coe, h.union_eq_univ]) hF₀ hF₁
    (fun x => (h₀ x).trans (h₁ x).symm) (fun q hq => m₀ q (Subtype.range_coe.subset hq))
    (fun q hq => m₁ q (Subtype.range_coe.subset hq))
  have hneg (x : ℂ × ℝ) (hx : x.2 ≤ 0) : b x = F₀ (.mk (-x.2) (neg_nonneg.2 hx), x.1) := by
    have e : x = (x.1, -(NNReal.mk (-x.2) (neg_nonneg.2 hx) : ℝ)) := Prod.ext rfl (neg_neg x.2).symm
    exact (congrArg b e).trans (hn _ x.1)
  have hpos (x : ℂ × ℝ) (hx : 0 ≤ x.2) : b x = F₁ (.mk x.2 hx, x.1) := hp (.mk x.2 hx) x.1
  refine ⟨b, hb, fun p => ?_, fun x => ⟨⟨fun hx => ?_, fun hx => ?_⟩, fun hx => ?_, fun hx => ?_⟩⟩
  · exact (hp 0 p).trans (h₁ p)
  · by_contra hx'
    have hx' : 0 < x.2 := not_le.1 hx'
    rw [hpos x hx'.le] at hx
    exact hx'.ne' (congrArg NNReal.toReal (m₁ _ hx))
  · exact hneg x hx ▸ Subtype.coe_prop _
  · by_contra hx'
    have hx' : x.2 < 0 := not_le.1 hx'
    rw [hneg x hx'.le] at hx
    exact (neg_pos.2 hx').ne' (congrArg NNReal.toReal (m₀ _ hx))
  · exact hpos x hx ▸ Subtype.coe_prop _

end FurtherTheory.LagrangianFloer
