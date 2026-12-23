/-
The bodies inside the collar as images of the family of boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Model.BodyFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarBody

/-!
# The bodies inside the collar and the family of boxes

Between the levels `5 / 8` and `11 / 16` the bodies of `CollarBody` are those of `BodyFamily`, the
images of fixed boxes under coordinates that are continuous in the level.

## Main results

* `LatticeConjectures.Skein.ThickGraph.bodyAt_eq`: the open bodies.
* `LatticeConjectures.Skein.ThickGraph.closedBodyAt_eq`: the closed ones.
-/

open CombinatorialMapB Set Real

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- Being below the rounded side at one's height, in the two forms. -/
theorem exists_side_iff {h y z : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    ((∃ a ∈ Ioo (-1 : ℝ) 1, z = sideHeight h a ∧ y < sideReach h a) ↔
        |z| < h ∧ y < bodyTop h z) ∧
      ((∃ a ∈ Icc (-1 : ℝ) 1, z = sideHeight h a ∧ y ≤ sideReach h a) ↔
        |z| ≤ h ∧ y ≤ bodyTop h z) := by
  obtain ⟨i₁, i₂⟩ := image_bodyHeight hh
  have hside : ∀ a, bodyHeight h (-a) = sideHeight h a ∧ bodyRise h (-a) = sideReach h a :=
    fun a => by simp only [bodyHeight, bodyRise, sideHeight, sideReach, neg_neg, and_self]
  have htop : ∀ {a : ℝ}, a ∈ Icc (-1 : ℝ) 1 → bodyTop h (sideHeight h a) = sideReach h a :=
    fun {a} ha => by
      rw [← (hside a).1, bodyTop_bodyHeight hh ⟨by linarith [ha.2], by linarith [ha.1]⟩,
        (hside a).2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, rfl, hy⟩
    exact ⟨abs_sideHeight_lt hh ha, by rwa [htop (Ioo_subset_Icc_self ha)]⟩
  · rintro ⟨hz, hy⟩
    obtain ⟨a, ha, hae⟩ := exists_sideHeight_eq hh (abs_lt.1 hz)
    exact ⟨a, ha, hae.symm, by rwa [← hae, htop (Ioo_subset_Icc_self ha)] at hy⟩
  · rintro ⟨a, ha, rfl, hy⟩
    exact ⟨abs_sideHeight_le hh a, by rwa [htop ha]⟩
  · rintro ⟨hz, hy⟩
    obtain ⟨ζ, hζ, hζe⟩ := i₁.symm.subset (abs_le.1 hz)
    have ha : -ζ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
    have hae : sideHeight h (-ζ) = z := by rw [← (hside _).1, neg_neg, hζe]
    exact ⟨-ζ, ha, hae.symm, by rwa [← hae, htop ha] at hy⟩

/-- The part of a body in a vertex chart is the open body of the family. -/
theorem bodyVertexDom_eq_bodySetOpen {h : ℝ} (hh : h ∈ bodyLevels) :
    bodyVertexDom h = bodySetOpen h := by
  ext ⟨x, y, z⟩
  simp only [bodyVertexDom, bodySetOpen, mem_ofPred_eq, mem_Ioo, bodyWidth, bodyBottom, bodyMargin,
    bodySpread_eq hh, abs_lt (a := x), ← (exists_side_iff (bodyLevels_subset hh)).1, mem_Ioo]

/-- The part of a body in an edge chart is the slab of the family. -/
theorem bodyBandDom_eq_bandSlab {h : ℝ} (hh : h ∈ bodyLevels) : bodyBandDom h = bandSlab h := by
  rw [bodyBandDom, bandSlab, bodyBreadth, bodySpread_eq hh, bodyMargin]

/-- The closed part of a body in a vertex chart is the body of the family. -/
theorem closedVertexDom_eq_bodySet {h : ℝ} (hh : h ∈ bodyLevels) :
    closedVertexDom h = bodySet h := by
  have hh' := bodyLevels_subset hh
  ext ⟨x, y, z⟩
  simp only [bodySet, mem_ofPred_eq]
  rw [← (exists_side_iff hh').2]
  simp only [bodyMargin, ← bodySpread_eq hh, abs_le]
  have hlow : ∀ {a : ℝ}, a ∈ Icc (-1 : ℝ) 1 → bodyBottom h < sideReach h a := fun ha => by
    have := five_quarters_lt_sideReach hh' ha
    simp only [bodyBottom]; linarith [(bodySpread_mem hh').1]
  constructor
  · rintro ⟨⟨x', a, s⟩, ⟨hx, ha, hs₀, hs₁⟩, he⟩
    simp only [bodyParam, Prod.mk.injEq] at he hs₀ hs₁ hx
    obtain ⟨rfl, rfl, rfl⟩ := he
    have := hlow ha
    refine ⟨hx, ?_, a, ha, rfl, by nlinarith⟩
    simp only [bodyBottom] at this ⊢
    nlinarith
  · rintro ⟨hx, hy, a, ha, rfl, hya⟩
    have hb := hlow ha
    refine ⟨(x, a, (y - bodyBottom h) / (sideReach h a - bodyBottom h)), ⟨hx, ha,
      div_nonneg (by simp only [bodyBottom]; linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [bodyParam]
    field_simp [(sub_pos.2 hb).ne']
    ring

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ)

/-- The open body of a level is built of the open bodies and slabs of the family. -/
theorem bodyAt_eq {h : ℝ} (hh : h ∈ bodyLevels) :
    G.bodyAt h = (⋃ v, G.vertexMap v '' bodySetOpen h) ∪ ⋃ e, G.bandMap e '' bandSlab h := by
  rw [bodyAt, bodyVertexDom_eq_bodySetOpen hh, bodyBandDom_eq_bandSlab hh]

/-- The closed body of a level is built of the bodies of vertices and of edges of the family. -/
theorem closedBodyAt_eq {h : ℝ} (hh : h ∈ bodyLevels) :
    G.closedBodyAt h = (⋃ v, G.vertexMap v '' bodySet h) ∪ ⋃ e, G.bandMap e '' bandSet h := by
  have hh' := bodyLevels_subset hh
  have hm := bodyMargin_mem hh
  rw [closedBodyAt, closedVertexDom_eq_bodySet hh]
  have hpos : ∀ d : D, legPosition Γ G.base d ∈ Icc (-1 : ℝ) 1 := fun d => by
    unfold legPosition; split_ifs <;> norm_num
  refine Subset.antisymm (union_subset subset_union_left (iUnion_subset fun e => ?_))
    (union_subset subset_union_left (iUnion_subset fun e => ?_))
  · rintro _ ⟨q, ⟨ht, hu, hz⟩, rfl⟩
    have hu' : |q.2.1| ≤ 7 / 8 + bodyMargin h := by
      simp only [bodyBreadth, bodySpread_eq hh] at hu
      exact abs_le.2 (by simpa only [bodyMargin, mem_Icc] using hu)
    have hq : q ∈ bandDom := by
      obtain ⟨u₀, u₁⟩ := abs_le.1 hu'
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [hm.2], by linarith [hm.2]⟩,
        ⟨by linarith [hz.1, hh'.2], by linarith [hz.2, hh'.2]⟩⟩
    have hz' : |q.2.2| ≤ h := abs_le.2 hz
    have hT := bodyTop_mem hh' hz
    obtain ⟨u₀, u₁⟩ := abs_le.1 hu'
    rcases lt_or_ge q.1 ((bodyTop h q.2.2 - 1) / 4) with c₁ | c₁
    · refine Or.inl (mem_iUnion.2 ⟨Γ.vert (G.tail e), ?_⟩)
      rw [G.bandMap_start e q hq (by linarith [hT.2])]
      refine mem_image_of_mem _ ⟨abs_le.2 ⟨?_, ?_⟩, ?_, hz', ?_⟩ <;> dsimp only <;>
        linarith [(hpos (G.tail e)).1, (hpos (G.tail e)).2, hm.1, hm.2, ht.1]
    rcases lt_or_ge (1 - (bodyTop h q.2.2 - 1) / 4) q.1 with c₂ | c₂
    · refine Or.inl (mem_iUnion.2 ⟨Γ.vert (Γ.flip (G.tail e)), ?_⟩)
      rw [G.bandMap_end e q hq (by linarith [hT.2])]
      refine mem_image_of_mem _ ⟨abs_le.2 ⟨?_, ?_⟩, ?_, hz', ?_⟩ <;> dsimp only <;>
        linarith [(hpos (Γ.flip (G.tail e))).1, (hpos (Γ.flip (G.tail e))).2, hm.1, hm.2, ht.2]
    exact Or.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ⟨hu', hz', c₁, c₂⟩⟩)
  · rintro _ ⟨q, hq, rfl⟩
    have hqb := bandSet_subset_bandDom hh hq
    obtain ⟨hu, hz, c₁, c₂⟩ := hq
    have hT := bodyTop_mem hh' (abs_le.1 hz)
    obtain ⟨u₀, u₁⟩ := abs_le.1 hu
    have hfive : (5 : ℝ) / 4 ≤ bodyTop h q.2.2 := by
      obtain ⟨a, ha, hza, -⟩ := (exists_side_iff hh').2.2 ⟨hz, le_refl (bodyTop h q.2.2)⟩
      have := (exists_side_iff hh').2.1 ⟨a, ha, hza, le_refl (sideReach h a)⟩
      linarith [five_quarters_lt_sideReach hh' ha, this.2]
    refine Or.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ⟨⟨by linarith, by linarith⟩, ?_,
      abs_le.1 hz⟩⟩)
    simp only [bodyBreadth, bodySpread_eq hh]
    simp only [bodyMargin] at u₀ u₁
    exact ⟨u₀, u₁⟩

end ThickGraph

end LatticeConjectures.Skein
