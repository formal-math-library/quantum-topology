/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.SplitExists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Corner

/-!
# The choices for the matrix of a graph between surfaces

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.nonempty_choice`: the choices can be made.
-/

open Set CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FieldTheoryResults.CutExterior FieldTheoryResults.SurgeryHQFT
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A corner of the sheets is on the boundary of the manifold only at the end of a cut strand. -/
theorem CutGraph.exists_of_corner_mem_boundary {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)
    {v : Γ.Corner} (hv : Γ.corner v ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    ∃ r b, v = .inr (r, b) ∧ r.1.1 ∈ Γ.cut := by
  rcases v with ⟨c, b⟩ | ⟨r, b⟩
  · obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon c
    obtain ⟨e, he, -⟩ := (H _ ⟨hU (poleBox_mem b), fun h => h.elim, fun h => h.elim⟩).2.1.1 hv
    exact he.elim
  · refine ⟨r, b, rfl, ?_⟩
    obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r.1.1 r.1.2
    obtain ⟨e, he, -⟩ := (H _ ⟨hU (Γ.endPlace_mem r b), fun _ => (Γ.endPlace_mem r b).2.1.1,
      fun _ => (Γ.endPlace_mem r b).2.1.2⟩).2.1.1 hv
    exact he.1

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} (B : CutBordism M N) (f : Frame M R)
  (g : Frame N R)

namespace CutBordism

/-- The paths on the boundary follow the tracks of the colouring at the corners of the sheets. -/
theorem exists_path [PathConnectedSpace X] (q : ↥B.graph.supportᶜ) : ∃ p : Path (B.map q) x,
    (∀ m (h : B.place (.inl m.1) = q), p.Homotopic ((f.path m).cast (B.map_eq_inl h) rfl)) ∧
    (∀ m (h : B.place (.inr m.1) = q), p.Homotopic ((g.path m).cast (B.map_eq_inr h) rfl)) ∧
    ∀ v (h : B.graph.corner v = q), p.Homotopic ((B.colouring.cornerPath v).cast
      (congrArg B.map (Subtype.ext h.symm)) rfl) := by
  have aux : ∀ {y y' z : X} (h : y = y') (h' : y' = z) {ξ : Path z x} {c : Path y' x},
      (ξ.cast h' rfl).Homotopic c → (ξ.cast (h.trans h') rfl).Homotopic (c.cast h rfl) := by
    rintro y _ _ rfl rfl ξ c h
    exact h
  have corner : ∀ {v} (_ : B.graph.corner v ∈ (𝓡∂ (2 + 1)).boundary B.space.W), ∃ r b,
      v = .inr (r, b) ∧ ∃ hr : r.1.1 ∈ B.graph.cut, B.place (markTile (B.mark (⟨r.1.1, hr⟩, r.1.2))
        (TiledSurface.slitEnd b)) = B.graph.corner v := fun hv => by
    obtain ⟨r, b, rfl, hr⟩ := B.graph.exists_of_corner_mem_boundary hv
    refine ⟨r, b, rfl, hr, (B.tile_eq (⟨r.1.1, hr⟩, r.1.2) (TiledSurface.slitEnd b)
      ⟨(endBox_mem b).1, (endBox_mem b).2.2⟩).trans ?_⟩
    exact congrArg (B.graph.thick r) (Prod.ext rfl (Prod.ext (if_pos hr).symm rfl))
  obtain ⟨q, hq⟩ := q
  by_cases h : q ∈ (𝓡∂ (2 + 1)).boundary B.space.W
  · obtain ⟨m | m, rfl⟩ := B.range_place.ge h
    · have hm : ∀ a, M.tile a (1 / 2, 0) ≠ m := fun a ha =>
        hq (ha ▸ B.place_markTile_mem (.inl a))
      refine ⟨(f.path ⟨m, hm⟩).cast (B.map_eq_inl rfl) rfl, ?_,
        fun m' hm' => (B.place_ne _ _ hm'.symm).elim, fun v hv => ?_⟩
      · rintro ⟨m', hm'⟩ (e : B.place (.inl m') = B.place (.inl m))
        obtain rfl := Sum.inl.inj (B.injective_place e)
        rfl
      · change B.graph.corner v = B.place (.inl m) at hv
        obtain ⟨r, b, rfl, hr, e⟩ := corner (hv ▸ h)
        obtain ⟨p, hp, hT⟩ := B.track_eq r hr
        have ht := B.tile_eq (⟨r.1.1, hr⟩, r.1.2)
        generalize B.mark (⟨r.1.1, hr⟩, r.1.2) = i at p hp hT ht e
        rcases i with a | a
        · obtain rfl := Sum.inl.inj (B.injective_place (e.trans hv))
          exact aux _ (B.map_eq_inl hv.symm) (B.colouring.homotopic_cornerPath hr
            (i := B.place ∘ .inl) ht B.map_inl hp hT (f.path_corner a b) _)
        · exact (B.place_ne _ _ (e.trans hv).symm).elim
    · have hm : ∀ a, N.tile a (1 / 2, 0) ≠ m := fun a ha =>
        hq (ha ▸ B.place_markTile_mem (.inr a))
      refine ⟨(g.path ⟨m, hm⟩).cast (B.map_eq_inr rfl) rfl,
        fun m' hm' => (B.place_ne _ _ hm').elim, ?_, fun v hv => ?_⟩
      · rintro ⟨m', hm'⟩ (e : B.place (.inr m') = B.place (.inr m))
        obtain rfl := Sum.inr.inj (B.injective_place e)
        rfl
      · change B.graph.corner v = B.place (.inr m) at hv
        obtain ⟨r, b, rfl, hr, e⟩ := corner (hv ▸ h)
        obtain ⟨p, hp, hT⟩ := B.track_eq r hr
        have ht := B.tile_eq (⟨r.1.1, hr⟩, r.1.2)
        generalize B.mark (⟨r.1.1, hr⟩, r.1.2) = i at p hp hT ht e
        rcases i with a | a
        · exact (B.place_ne _ _ (e.trans hv)).elim
        · obtain rfl := Sum.inr.inj (B.injective_place (e.trans hv))
          exact aux _ (B.map_eq_inr hv.symm) (B.colouring.homotopic_cornerPath hr
            (i := B.place ∘ .inr) ht B.map_inr hp hT (g.path_corner a b) _)
  · have hb : ∀ i, B.place i ≠ q := fun i hi => h (hi ▸ B.range_place.le (mem_range_self i))
    refine ⟨B.colouring.adapted (fun q => PathConnectedSpace.somePath _ _) ⟨q, hq⟩,
      fun m hm => (hb _ hm).elim, fun m hm => (hb _ hm).elim, ?_⟩
    rintro v (hv : _ = q)
    subst hv
    rw [B.colouring.adapted_corner]
    rfl

/-- **The choices for a matrix can be made.** -/
theorem nonempty_choice [IsAlgClosed k] [PathConnectedSpace X]
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) : Nonempty (B.Choice f g) := by
  have hs : ∀ r : {r : B.graph.Strand // r.1.1 ∉ B.graph.cut}, Nonempty
      (ColourSplit R (B.colouring.degree r.1) (B.colouring.colour r.1)) := fun r =>
    nonempty_colourSplit _ hγ hdim _ _ (B.colouring.colour_mem r.1)
  choose η h₀ h₁ h₂ using B.exists_path f g
  exact ⟨⟨fun r => (hs r).some, η, fun m h => h₀ _ m rfl, fun m h => h₁ _ m rfl,
    fun v => h₂ _ v rfl⟩⟩

end CutBordism

end FurtherTheorems.GraphHQFT

end
