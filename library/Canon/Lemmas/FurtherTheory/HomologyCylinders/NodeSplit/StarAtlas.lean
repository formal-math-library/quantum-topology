/-
Graph claspers from star charts of leaves and nodes indexed by finite types.
-/
import Canon.Lemmas.Clasper.AtlasConnected
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.SurgeryTube

/-!
# Graph claspers from star charts

The leaves, nodes and edges of a graph clasper are numbered.  To build a clasper it is more
convenient to index them by finite types: star charts of leaves and nodes which fit together along
edges give a graph clasper without disk-leaves, its solid tori and, when the constituents are joined
by edges, its connectedness.

## Main definitions and results

* `FurtherTheory.HomologyCylinders.IsStarAtlas`: the charts fit together.
* `FurtherTheory.HomologyCylinders.IsStarAtlas.isAtlas`: with leaves, nodes and edges numbered, the
  charts form an atlas of a surface.
* `FurtherTheory.HomologyCylinders.IsStarAtlas.exists_graphClasper`: the clasper.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.HomologyCylinders

open Clasper

variable {L N F : Type*}

/-- The slot of a place for an end of an edge: slot `0` at a leaf, any slot at a node. -/
def placeSlot : L ⊕ N × Fin 3 → Fin 3 := Sum.elim (fun _ => 0) Prod.snd

/-- The leaf or node at a place. -/
def placeStar : L ⊕ N × Fin 3 → L ⊕ N := Sum.map id Prod.fst

/-- The domain of the star chart of a leaf or node. -/
def starDomain : L ⊕ N → Set (ℝ × ℂ) := Sum.elim (fun _ => leafDomain) fun _ => nodeDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The star charts `χ` of leaves `L` and nodes `N` fit together along edges `F`: they are
positive, and agree exactly in the boxes around the bands of the edges. -/
structure IsStarAtlas (o : Manifold.Orientation I M) (ends : L ⊕ N × Fin 3 ≃ F × Bool)
    (twist : F → Bool) (χ : L ⊕ N → ℝ × ℂ → M) : Prop where
  /-- The charts are smooth. -/
  contMDiffOn : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c) (starDomain c)
  /-- The charts map into the interior and preserve the orientation. -/
  mem_preservesAt : ∀ c, ∀ p ∈ starDomain c, χ c p ∈ I.interior M ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (χ c) p
  /-- The charts are injective, and two of them meet only in the boxes around the bands. -/
  eq_iff : ∀ c c' p p', p ∈ starDomain c → p' ∈ starDomain c' →
    (χ c p = χ c' p' ↔ (c = c' ∧ p = p') ∨
      ∃ x y, x ≠ y ∧ (ends x).1 = (ends y).1 ∧ placeStar x = c ∧ placeStar y = c' ∧
        ∃ q ∈ stdOverlap, p = slotRot (placeSlot x) q ∧
          p' = slotRot (placeSlot y) (stdFlip (twist (ends x).1) q))

variable {o : Manifold.Orientation I M} {ends : L ⊕ N × Fin 3 ≃ F × Bool} {twist : F → Bool}
  {χ : L ⊕ N → ℝ × ℂ → M}

/-- The box around the band at a place lies in the domain of the star chart at that place. -/
theorem slotRot_mem_starDomain (x : L ⊕ N × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    slotRot (placeSlot x) q ∈ starDomain (placeStar x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hs : q ∈ stdStrip := ⟨h1, by linarith, h3, h4⟩
  rcases x with l | ⟨v, k⟩
  · show slotRot 0 q ∈ leafDomain
    rw [slotRot_zero]
    exact ⟨Or.inr hs, by linarith [Complex.re_le_norm q.2]⟩
  · exact Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ hs⟩)

/-- The band of an edge is the same seen from its two ends. -/
theorem IsStarAtlas.image_band_eq (h : IsStarAtlas o ends twist χ) {x y : L ⊕ N × Fin 3}
    (hxy : (ends x).1 = (ends y).1) :
    χ (placeStar x) '' (slotRot (placeSlot x) '' stdBand) =
      χ (placeStar y) '' (slotRot (placeSlot y) '' stdBand) := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  have hsub : stdBand ⊆ stdOverlap := fun p ⟨h1, h2, h3, h4⟩ =>
    ⟨by rw [h1]; norm_num, by linarith, by linarith, h4.trans_lt (by norm_num)⟩
  rw [← stdFlip_image_stdBand (twist (ends x).1)]
  conv_lhs => rw [stdFlip_image_stdBand]
  simp only [image_image]
  refine image_congr fun q hq => ?_
  exact (h.eq_iff _ _ _ _ (slotRot_mem_starDomain x (hsub hq)) (slotRot_mem_starDomain y
    (stdOverlap_stdFlip_mem _ (hsub hq)))).2 (.inr ⟨x, y, hne, hxy, rfl, rfl, q, hsub hq, rfl, rfl⟩)

section Numbering

variable {nl nn ne : ℕ} (eL : L ≃ Fin nl) (eN : N ≃ Fin nn)

/-- The leaves and nodes, numbered. -/
def numberedStar : Fin nl ⊕ Fin 0 ⊕ Fin nn ≃ L ⊕ N :=
  eL.symm.sumCongr ((Equiv.emptySum (Fin 0) (Fin nn)).trans eN.symm)

/-- The places for ends of edges, at numbered leaves and nodes. -/
def numberedPlace : Fin nl ⊕ Fin 0 ⊕ Fin nn × Fin 3 ≃ L ⊕ N × Fin 3 :=
  eL.symm.sumCongr ((Equiv.emptySum (Fin 0) (Fin nn × Fin 3)).trans
    (eN.symm.prodCongr (Equiv.refl _)))

theorem numberedStar_endConstituent (x : Fin nl ⊕ Fin 0 ⊕ Fin nn × Fin 3) :
    numberedStar eL eN (endConstituent x) = placeStar (numberedPlace eL eN x) := by
  rcases x with l | d | ⟨v, k⟩ <;> [rfl; exact d.elim0; rfl]

theorem endSlot_eq_placeSlot (x : Fin nl ⊕ Fin 0 ⊕ Fin nn × Fin 3) :
    endSlot x = placeSlot (numberedPlace eL eN x) := by
  rcases x with l | d | ⟨v, k⟩ <;> [rfl; exact d.elim0; rfl]

theorem chartDomain_eq_starDomain (c : Fin nl ⊕ Fin 0 ⊕ Fin nn) :
    chartDomain c = starDomain (numberedStar eL eN c) := by
  rcases c with l | d | v <;> [rfl; exact d.elim0; rfl]

/-- Star charts which fit together, with leaves, nodes and edges numbered, form an atlas of a
surface without disk-leaves. -/
theorem IsStarAtlas.isAtlas (h : IsStarAtlas o ends twist χ) (eF : F ≃ Fin ne) :
    IsAtlas o ∅ (fun l => χ (.inl (eL.symm l)) '' stdAnnulus) (fun d : Fin 0 => d.elim0)
      (fun v => χ (.inr (eN.symm v)) '' stdDisc)
      (fun e => χ (placeStar (ends.symm (eF.symm e, false))) ''
        (slotRot (placeSlot (ends.symm (eF.symm e, false))) '' stdBand))
      ((numberedPlace eL eN).trans (ends.trans (eF.prodCongr (Equiv.refl _))))
      (twist ∘ eF.symm) (χ ∘ numberedStar eL eN) := by
  have hs := numberedStar_endConstituent eL eN
  have hp := endSlot_eq_placeSlot eL eN
  have hc := chartDomain_eq_starDomain eL eN
  refine ⟨fun c => hc c ▸ h.contMDiffOn _, fun c q hq => h.mem_preservesAt _ q (hc c ▸ hq),
    fun _ => rfl, fun d => d.elim0, fun _ => rfl, fun x => ?_, fun c c' q q' hq hq' => ?_,
    fun _ _ _ => notMem_empty _, fun _ _ _ => notMem_empty _, fun d => d.elim0⟩
  · show _ = χ (numberedStar eL eN (endConstituent x)) '' _
    rw [hs, hp]
    refine h.image_band_eq ?_
    rw [Equiv.apply_symm_apply]
    exact eF.symm_apply_apply _
  · refine (h.eq_iff _ _ _ _ (hc c ▸ hq) (hc c' ▸ hq')).trans ?_
    rw [(numberedStar eL eN).injective.eq_iff]
    have htw : ∀ x, twist (eF.symm (eF x)) = twist x := fun x => by rw [eF.symm_apply_apply]
    refine or_congr_right ?_
    constructor
    · rintro ⟨x, y, hxy, he, hx, hy, r, hr, rfl, rfl⟩
      obtain ⟨x, rfl⟩ := (numberedPlace eL eN).surjective x
      obtain ⟨y, rfl⟩ := (numberedPlace eL eN).surjective y
      rw [← hs, (numberedStar eL eN).injective.eq_iff] at hx hy
      exact ⟨x, y, fun e => hxy (congrArg _ e), congrArg eF he, hx, hy, r, hr, by rw [hp],
        by rw [hp]; exact congrArg (fun b => slotRot _ (stdFlip b r)) (htw _).symm⟩
    · rintro ⟨x, y, hxy, he, rfl, rfl, r, hr, rfl, rfl⟩
      refine ⟨_, _, (numberedPlace eL eN).injective.ne hxy, eF.injective he, (hs x).symm,
        (hs y).symm, r, hr, by rw [hp],
        by rw [hp]; exact congrArg (fun b => slotRot _ (stdFlip b r)) (htw _)⟩

end Numbering

/-- **The clasper of a star atlas.**  Star charts which fit together are those of a graph clasper
without disk-leaves, whose solid tori are the standard ones in the charts; it is connected when
every leaf and node is reached from one of them along edges. -/
theorem IsStarAtlas.exists_graphClasper [Finite L] [Finite N] [Finite F]
    (h : IsStarAtlas o ends twist χ) :
    ∃ (G : GraphClasper o (∅ : Set M)) (e : F ≃ Fin G.numEdges),
      G.numDiskLeaves = 0 ∧ G.numNodes = Nat.card N ∧
      (∀ κ : F × Bool → ℝ × ℂ → M, (∀ x t w, ‖w‖ ≤ 1 →
        κ (ends x) (t, w) = χ (placeStar x) (slotRot (placeSlot x) (stdTube (t, w)))) →
        G.IsSurgeryTube (⋃ c, χ c '' starDomain c) fun z => κ (e.symm z.1, z.2)) ∧
      ∀ c₀, (∀ c, Relation.ReflTransGen (fun a b => ∃ x y, (ends x).1 = (ends y).1 ∧
        placeStar x = a ∧ placeStar y = b) c₀ c) → IsConnected G.carrier := by
  let eL := Finite.equivFin L
  let eN := Finite.equivFin N
  let eF := Finite.equivFin F
  have hs := numberedStar_endConstituent eL eN
  have hA := h.isAtlas eL eN eF
  let G : GraphClasper o (∅ : Set M) := ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, hA⟩⟩
  refine ⟨G, eF, rfl, rfl, fun κ hκ => ⟨_, _, _, hA, ?_, fun x t w hw => ?_⟩, fun c₀ hc₀ => ?_⟩
  · rw [← (numberedStar eL eN).surjective.iUnion_comp]
    exact iUnion_congr fun c => by rw [chartDomain_eq_starDomain eL eN]; rfl
  · show κ (eF.symm (eF (ends (numberedPlace eL eN x)).1), (ends (numberedPlace eL eN x)).2) _ =
      χ (numberedStar eL eN (endConstituent x)) _
    rw [eF.symm_apply_apply, hs, endSlot_eq_placeSlot eL eN, ← hκ _ t w hw]
  · refine ⟨?_, hA.isPreconnected_carrier ((numberedStar eL eN).symm c₀) fun c => ?_⟩
    · rcases c₀ with l | v
      · exact ⟨_, .inl (.inl (.inl (mem_iUnion.2 ⟨eL l, _, zero_one_mem_stdAnnulus, rfl⟩)))⟩
      · exact ⟨_, .inl (.inr (mem_iUnion.2 ⟨eN v, _, zero_one_mem_stdDisc, rfl⟩))⟩
    · obtain ⟨c, rfl⟩ := (numberedStar eL eN).symm.surjective c
      refine (hc₀ c).lift (numberedStar eL eN).symm ?_
      rintro a b ⟨x, y, he, rfl, rfl⟩
      obtain ⟨x, rfl⟩ := (numberedPlace eL eN).surjective x
      obtain ⟨y, rfl⟩ := (numberedPlace eL eN).surjective y
      exact ⟨x, y, congrArg eF he, by rw [← hs, Equiv.symm_apply_apply],
        by rw [← hs, Equiv.symm_apply_apply]⟩

end FurtherTheory.HomologyCylinders

end
