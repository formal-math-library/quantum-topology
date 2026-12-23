/-
Heegaard diagrams of a closed 3-manifold glued along a level surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LevelGluing
import Canon.Manifold3.HeegaardDiagram

/-!
# Heegaard diagrams of a glued manifold

Let the closed 3-manifold `N` be glued from the two sides of the level surface `h = 0` of `Y` by a
diffeomorphism `Ψ` of a slab.  A Heegaard diagram of `Y` on this surface gives a Heegaard diagram of
`N`: the lower circles are carried by the inclusion of the first side, the upper circles by that of
the second side.

## Main results

* `FurtherProofs.KuperbergHennings.IsLevelGluing.isHeegaardDiagram`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {Y N : BordismB.ClosedOrientedManifold 3} {h : Y.carrier → ℝ} {d : ℝ}
  {Ψ Ψ' : Y.carrier → Y.carrier} {j₁ j₂ : Y.carrier → N.carrier} {k : N.carrier → ℝ}

namespace IsLevelGluing

/-- The lower side of the level surface is the same in both manifolds. -/
theorem exists_homeomorph_fst (H : IsLevelGluing Y N h d Ψ j₁ j₂ k) (hh : Continuous h)
    (hd : 0 < d) : ∃ e : {y | h y ≤ 0} ≃ₜ {q | k q ≤ 0}, ∀ y, (e y : N.carrier) = j₁ y := by
  have hlt : ∀ y : {y | h y ≤ 0}, h y < d := fun y => lt_of_le_of_lt y.2 hd
  have : CompactSpace {y | h y ≤ 0} :=
    isCompact_iff_compactSpace.1 (isClosed_le hh continuous_const).isCompact
  let f : {y | h y ≤ 0} → {q | k q ≤ 0} := fun y => ⟨j₁ y, by
    rw [mem_ofPred_eq, H.apply_fst y (hlt y)]; exact y.2⟩
  have hf : Continuous f := by
    have hj : Continuous fun y : {y | h y ≤ 0} => j₁ y := continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (f := Subtype.val)
        (H.isLocalDiffeomorphAt_fst y (hlt y)).contMDiffAt.continuousAt
        continuous_subtype_val.continuousAt
    exact hj.subtype_mk _
  have hb : Function.Bijective f := ⟨fun y y' hy => Subtype.ext
    (H.injOn_fst (hlt y) (hlt y') (congrArg Subtype.val hy)), fun q => by
      obtain ⟨y, hy, hyq⟩ := H.exists_fst q (lt_of_le_of_lt q.2 hd)
      exact ⟨⟨y, by rw [mem_ofPred_eq, ← H.apply_fst y hy, hyq]; exact q.2⟩, Subtype.ext hyq⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf, fun y => rfl⟩

/-- The upper side of the level surface is the same in both manifolds. -/
theorem exists_homeomorph_snd (H : IsLevelGluing Y N h d Ψ j₁ j₂ k) (hh : Continuous h)
    (hd : 0 < d) : ∃ e : {y | 0 ≤ h y} ≃ₜ {q | 0 ≤ k q}, ∀ y, (e y : N.carrier) = j₂ y := by
  have hlt : ∀ y : {y | 0 ≤ h y}, -d < h y := fun y => (neg_neg_of_pos hd).trans_le y.2
  have : CompactSpace {y | 0 ≤ h y} :=
    isCompact_iff_compactSpace.1 (isClosed_le continuous_const hh).isCompact
  let f : {y | 0 ≤ h y} → {q | 0 ≤ k q} := fun y => ⟨j₂ y, by
    rw [mem_ofPred_eq, H.apply_snd y (hlt y)]; exact y.2⟩
  have hf : Continuous f := by
    have hj : Continuous fun y : {y | 0 ≤ h y} => j₂ y := continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (f := Subtype.val)
        (H.isLocalDiffeomorphAt_snd y (hlt y)).contMDiffAt.continuousAt
        continuous_subtype_val.continuousAt
    exact hj.subtype_mk _
  have hb : Function.Bijective f := ⟨fun y y' hy => Subtype.ext
    (H.injOn_snd (hlt y) (hlt y') (congrArg Subtype.val hy)), fun q => by
      obtain ⟨y, hy, hyq⟩ := H.exists_snd q ((neg_neg_of_pos hd).trans_le q.2)
      exact ⟨⟨y, by rw [mem_ofPred_eq, ← H.apply_snd y hy, hyq]; exact q.2⟩, Subtype.ext hyq⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf, fun y => rfl⟩

end IsLevelGluing

/-! ### One side of a splitting -/

section Side

variable {Y N : Type*} [TopologicalSpace Y] [TopologicalSpace N] {B S : Set Y} {B' S' : Set N}
  {e : B ≃ₜ B'} {j : Y → N} {g : ℕ}

/-- A homeomorphism onto the standard handlebody, carried by a homeomorphism of one side. -/
theorem exists_homeomorph_handlebody (he : ∀ y : B, (e y : N) = j y)
    (hS : ∀ y ∈ B, j y ∈ S' ↔ y ∈ S)
    (hB : ∃ f : B ≃ₜ Manifold3.handlebody g,
      ∀ y : B, (y : Y) ∈ S ↔ (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) :
    ∃ f : B' ≃ₜ Manifold3.handlebody g,
      ∀ q : B', (q : N) ∈ S' ↔ (f q : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) := by
  obtain ⟨f, hf⟩ := hB
  refine ⟨e.symm.trans f, fun q => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective q
  rw [he, hS y y.2, Homeomorph.trans_apply, e.symm_apply_apply]
  exact hf y

/-- A curve in one side, carried by a homeomorphism. -/
theorem isEmbedding_comp_side {Z : Type*} [TopologicalSpace Z] (he : ∀ y : B, (e y : N) = j y)
    {c : Z → Y} (hc : IsEmbedding c) (hcB : ∀ z, c z ∈ B) : IsEmbedding (j ∘ c) := by
  have h1 : j ∘ c = Subtype.val ∘ e ∘ fun z => (⟨c z, hcB z⟩ : B) := funext fun z =>
    (he ⟨c z, hcB z⟩).symm
  rw [h1]
  exact IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (hc.codRestrict B hcB))

/-- A system of circles which bound discs in one side, carried by a homeomorphism of this side. -/
theorem circles_side (he : ∀ y : B, (e y : N) = j y) (hS : ∀ y ∈ B, j y ∈ S' ↔ y ∈ S)
    {γ : Fin g → Circle → Y} (h₁ : ∀ i, IsEmbedding (γ i)) (h₂ : ∀ i, range (γ i) ⊆ B ∩ S)
    (h₃ : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i')))
    (h₄ : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → Y, IsEmbedding F ∧ range F ⊆ B ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ S ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ i u)
    (h₅ : IsConnected ((B ∩ S) \ ⋃ i, range (γ i))) :
    (∀ i, IsEmbedding (j ∘ γ i)) ∧ (∀ i, range (j ∘ γ i) ⊆ B' ∩ S') ∧
      (Pairwise fun i i' => Disjoint (range (j ∘ γ i)) (range (j ∘ γ i'))) ∧
      (∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → N, IsEmbedding F ∧ range F ⊆ B' ∧
        (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ S' ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = (j ∘ γ i) u) ∧
      IsConnected ((B' ∩ S') \ ⋃ i, range (j ∘ γ i)) := by
  have hinj : InjOn j B := fun y hy z hz hyz =>
    congrArg Subtype.val (e.injective (a₁ := ⟨y, hy⟩) (a₂ := ⟨z, hz⟩) (Subtype.ext (by
      rw [he, he]; exact hyz)))
  have hmem : ∀ y ∈ B, j y ∈ B' := fun y hy => by rw [← he ⟨y, hy⟩]; exact (e ⟨y, hy⟩).2
  have hsurj : ∀ q ∈ B', ∃ y ∈ B, j y = q := fun q hq =>
    ⟨e.symm ⟨q, hq⟩, (e.symm ⟨q, hq⟩).2, by rw [← he, e.apply_symm_apply]⟩
  have hcont : ContinuousOn j B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : B.domRestrict j = Subtype.val ∘ e := funext fun y => (he y).symm
    rw [h1]
    exact continuous_subtype_val.comp e.continuous
  refine ⟨fun i => isEmbedding_comp_side he (h₁ i) fun z => (h₂ i (mem_range_self z)).1, ?_, ?_, ?_,
    ?_⟩
  · rintro i _ ⟨z, rfl⟩
    have h := h₂ i (mem_range_self z)
    exact ⟨hmem _ h.1, (hS _ h.1).2 h.2⟩
  · intro i i' hi
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
    exact Set.disjoint_left.1 (h₃ hi) (mem_range_self z) ⟨z', hinj (h₂ i' (mem_range_self z')).1
      (h₂ i (mem_range_self z)).1 hz⟩
  · intro i
    obtain ⟨F, hF, hFB, hFS, hFγ⟩ := h₄ i
    refine ⟨j ∘ F, isEmbedding_comp_side he hF fun z => hFB (mem_range_self z), ?_, fun z => ?_,
      fun z u hu => congrArg j (hFγ z u hu)⟩
    · rintro _ ⟨z, rfl⟩
      exact hmem _ (hFB (mem_range_self z))
    · rw [← hFS z]
      exact hS _ (hFB (mem_range_self z))
  · have h6 : (B' ∩ S') \ ⋃ i, range (j ∘ γ i) = j '' ((B ∩ S) \ ⋃ i, range (γ i)) := by
      ext q
      constructor
      · rintro ⟨⟨hq, hqS⟩, hq'⟩
        obtain ⟨y, hy, rfl⟩ := hsurj q hq
        refine ⟨y, ⟨⟨hy, (hS y hy).1 hqS⟩, fun hy' => hq' ?_⟩, rfl⟩
        obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy'
        exact mem_iUnion.2 ⟨i, z, rfl⟩
      · rintro ⟨y, ⟨⟨hy, hyS⟩, hy'⟩, rfl⟩
        refine ⟨⟨hmem y hy, (hS y hy).2 hyS⟩, fun hq => hy' ?_⟩
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 hq
        exact mem_iUnion.2 ⟨i, z, hinj (h₂ i (mem_range_self z)).1 hy hz⟩
    rw [h6]
    exact h₅.image j (hcont.mono fun y hy => hy.1.1)

end Side

/-- **A Heegaard diagram on the level surface gives a Heegaard diagram of the glued manifold.** -/
theorem IsLevelGluing.isHeegaardDiagram (H : IsLevelGluing Y N h d Ψ j₁ j₂ k) (hh : Continuous h)
    (hd : 0 < d) {g : ℕ} {α β : Fin g → Circle → Y.carrier}
    (D : Manifold3.IsHeegaardDiagram g {y | h y ≤ 0} {y | 0 ≤ h y} α β) :
    Manifold3.IsHeegaardDiagram g {q | k q ≤ 0} {q | 0 ≤ k q} (fun i => j₁ ∘ α i)
      fun i => j₂ ∘ β i := by
  obtain ⟨e₁, he₁⟩ := H.exists_homeomorph_fst hh hd
  obtain ⟨e₂, he₂⟩ := H.exists_homeomorph_snd hh hd
  have hS₁ : ∀ y ∈ {y | h y ≤ 0}, j₁ y ∈ {q | 0 ≤ k q} ↔ y ∈ {y | 0 ≤ h y} := fun y hy => by
    rw [mem_ofPred_eq, mem_ofPred_eq, H.apply_fst y (lt_of_le_of_lt hy hd)]
  have hS₂ : ∀ y ∈ {y | 0 ≤ h y}, j₂ y ∈ {q | k q ≤ 0} ↔ y ∈ {y | h y ≤ 0} := fun y hy => by
    rw [mem_ofPred_eq, mem_ofPred_eq, H.apply_snd y ((neg_neg_of_pos hd).trans_le hy)]
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := circles_side he₁ hS₁ D.lower_isEmbedding D.lower_subset
    D.lower_disjoint D.lower_bounds D.lower_connected
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := circles_side he₂ hS₂ D.upper_isEmbedding
    (fun i => (D.upper_subset i).trans_eq (inter_comm _ _)) D.upper_disjoint D.upper_bounds
    (by rw [inter_comm]; exact D.upper_connected)
  exact
    { isHeegaardSplitting :=
        { union_eq_univ := eq_univ_of_forall fun q => le_total (k q) 0
          exists_homeomorph_fst :=
            exists_homeomorph_handlebody he₁ hS₁ D.isHeegaardSplitting.exists_homeomorph_fst
          exists_homeomorph_snd :=
            exists_homeomorph_handlebody he₂ hS₂ D.isHeegaardSplitting.exists_homeomorph_snd }
      lower_isEmbedding := a₁
      upper_isEmbedding := b₁
      lower_subset := a₂
      upper_subset := fun i => (b₂ i).trans_eq (inter_comm _ _)
      lower_disjoint := a₃
      upper_disjoint := b₃
      lower_bounds := a₄
      upper_bounds := b₄
      lower_connected := a₅
      upper_connected := by rw [inter_comm]; exact b₅ }

end FurtherProofs.KuperbergHennings
