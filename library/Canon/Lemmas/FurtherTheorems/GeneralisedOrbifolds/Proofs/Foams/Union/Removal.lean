/-
Ribbonisations of two foams side by side.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Union.Along
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DisjointUnion

/-!
# Ribbonisations of two foams side by side

Ribbonisations of two foams, drawn side by side, form a ribbonisation of their union.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isRibbonisation_juxtapose`.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR Function MonoidalCategory
  RibbonGraphB Set
open FieldTheoryResults.Orbifold (IsPart)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Figure

variable {V : Type u} [Category.{v} V] {M M' M₁ M₂ : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M'] [TopologicalSpace M₁]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M₂]

/-- The part of the image of a figure in a set. -/
private theorem part_map (j : M → M') (F : BordismFigure V M) (K : Set M') :
    ManifoldFigure.part (F.map j) K = BordismFigure.map j (ManifoldFigure.part F (j ⁻¹' K)) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨z, hz, rfl⟩, hK⟩
    exact ⟨z, ⟨hz, hK⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hK⟩
  · rintro ⟨⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, hK⟩
    exact ⟨w, ⟨hw, _, ⟨q, rfl⟩, hK⟩, rfl⟩
  · rintro ⟨w, ⟨hw, _, ⟨q, rfl⟩, hK⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, hK⟩

/-- The part of a figure of a disjoint union in a set. -/
private theorem part_sum (F₁ : BordismFigure V M₁) (F₂ : BordismFigure V M₂) (K : Set (M₁ ⊕ M₂)) :
    ManifoldFigure.part (F₁.map Sum.inl ⊔ F₂.map Sum.inr) K =
      BordismFigure.map Sum.inl (ManifoldFigure.part F₁ (Sum.inl ⁻¹' K)) ⊔
        BordismFigure.map Sum.inr (ManifoldFigure.part F₂ (Sum.inr ⁻¹' K)) := by
  rw [← part_map, ← part_map]
  exact Prod.ext (Set.union_inter_distrib_right _ _ _) (Set.union_inter_distrib_right _ _ _)

/-- No part of a figure lies in the empty set. -/
private theorem map_part_empty (j : M → M') (F : BordismFigure V M) :
    BordismFigure.map j (ManifoldFigure.part F ∅) = ⊥ :=
  Prod.ext (Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h.2)
    (Set.eq_empty_of_forall_notMem fun _ ⟨_, ⟨_, _, _, h⟩, _⟩ => h)

/-- The part of a figure of a disjoint union in a subset of the first part. -/
private theorem part_image_inl (F₁ : BordismFigure V M₁) (F₂ : BordismFigure V M₂) (K : Set M₁) :
    ManifoldFigure.part (F₁.map Sum.inl ⊔ F₂.map Sum.inr) (Sum.inl '' K : Set (M₁ ⊕ M₂)) =
      BordismFigure.map Sum.inl (ManifoldFigure.part F₁ K) := by
  rw [part_sum, preimage_image_eq _ Sum.inl_injective, preimage_inr_image_inl, map_part_empty,
    sup_bot_eq]

/-- The part of a figure of a disjoint union in a subset of the second part. -/
private theorem part_image_inr (F₁ : BordismFigure V M₁) (F₂ : BordismFigure V M₂) (K : Set M₂) :
    ManifoldFigure.part (F₁.map Sum.inl ⊔ F₂.map Sum.inr) (Sum.inr '' K : Set (M₁ ⊕ M₂)) =
      BordismFigure.map Sum.inr (ManifoldFigure.part F₂ K) := by
  rw [part_sum, preimage_image_eq _ Sum.inr_injective, preimage_inl_image_inr, map_part_empty,
    bot_sup_eq]

/-- The part of a figure of a disjoint union outside of a set. -/
private theorem part_compl_union (F₁ : BordismFigure V M₁) (F₂ : BordismFigure V M₂) (K₁ : Set M₁)
    (K₂ : Set M₂) :
    ManifoldFigure.part (F₁.map Sum.inl ⊔ F₂.map Sum.inr)
        (Sum.inl '' K₁ ∪ Sum.inr '' K₂ : Set (M₁ ⊕ M₂))ᶜ =
      BordismFigure.map Sum.inl (ManifoldFigure.part F₁ K₁ᶜ) ⊔
        BordismFigure.map Sum.inr (ManifoldFigure.part F₂ K₂ᶜ) := by
  rw [part_sum, preimage_compl, preimage_compl, preimage_union, preimage_union,
    preimage_image_eq _ Sum.inl_injective, preimage_image_eq _ Sum.inr_injective,
    preimage_inl_image_inr, preimage_inr_image_inl, union_empty, empty_union]

end Figure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {R₁ R₁' R₂ R₂' : DecoratedSurface C} {W₁ : BordismB R₁.surface R₁'.surface}
  {W₂ : BordismB R₂.surface R₂'.surface}
  {τ₁ : OrderedTriangulation R₁.surface} {τ₁' : OrderedTriangulation R₁'.surface}
  {τ₂ : OrderedTriangulation R₂.surface} {τ₂' : OrderedTriangulation R₂'.surface}
  {t₁ : BordismTriangulation W₁ τ₁ τ₁'} {t₂ : BordismTriangulation W₂ τ₂ τ₂'}
  {m₁ : t₁.toTriangulation.Simplex 2 → D.LineLabel}
  {m₂ : t₂.toTriangulation.Simplex 2 → D.LineLabel}
  {γ₁ : t₁.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
  {γ₂ : t₂.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
  {a₁ : t₁.toTriangulation.Simplex 3 → Arrow C} {a₂ : t₂.toTriangulation.Simplex 3 → Arrow C}

section Part

variable {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'} {m : t.toTriangulation.Simplex 2 → D.LineLabel}
  {N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
    (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
  {N₁ : t₁.toTriangulation.Simplex 1 → RibbonDiagramB C
    (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {j : W₁.carrier → W.carrier} {H₀ H : CobordismGraph (S := R₁) (S' := R₁') W₁}
  {G₀ G : CobordismGraph (S := R) (S' := R') W} {b : Block}
  {ι : Fin H₀.diagram.graph.ribbons → Fin G₀.diagram.graph.ribbons}
  {κ : Fin H₀.diagram.graph.coupons → Fin G₀.diagram.graph.coupons}
  {line₁ : Fin H₀.diagram.graph.ribbons ≃ t₁.toTriangulation.Simplex 2}
  {line : Fin G₀.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {f₁ : t₁.toTriangulation.Simplex 1 → t₁.toTriangulation.Simplex 2}
  {f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2}
  {β₁ : ℝ × ℝ × ℝ → W₁.carrier} {β : ℝ × ℝ × ℝ → W.carrier}

/-- What the discs of a foam become in the ball `β` about a point of the line dual to `F`. -/
private def IsBall (D : SpecialOrbifoldDatum k θ) (m : t.toTriangulation.Simplex 2 → D.LineLabel)
    (N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true)))
    (f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2)
    (G₀ G : CobordismGraph (S := R) (S' := R') W)
    (line : Fin G₀.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (β : ℝ × ℝ × ℝ → W.carrier) (F : t.toTriangulation.Simplex 2) : Prop :=
  IsOrientedCube W.orientation β ∧
    (∃ h, ∃ u ∈ Icc (0 : ℝ) 1, G₀.diagram.strand (line.symm F) u ∈ openCube ∧
      G₀.chart h (G₀.diagram.strand (line.symm F) u) ∈ β '' Icc 0 1) ∧
    ManifoldFigure.part G₀.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β
      (RibbonDiagramB.id (FreeMonoidalCategory.of ((m F).1, true))).figure ∧
    ManifoldFigure.part G.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β
      (D.lineWithNetworks t f N (m F) F).figure

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A ball of a part of a foam. -/
private theorem isBall_mapSimplex (hP : IsPart t₁ t α j) (hD : IsDrawnPart H₀ G₀ j b ι κ)
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hi : Injective j)
    (ho : W₁.orientation.Preserves W.orientation j)
    (h₀ : ∀ K, ManifoldFigure.part G₀.figure (j '' K) =
      BordismFigure.map j (ManifoldFigure.part H₀.figure K))
    (h₁ : ∀ K, ManifoldFigure.part G.figure (j '' K) =
      BordismFigure.map j (ManifoldFigure.part H.figure K))
    (hm : ∀ F, m (hP.mapSimplex F) = m₁ F) (hN : ∀ e, N (hP.mapSimplex e) = N₁ e)
    (hf : ∀ e, f (hP.mapSimplex e) = hP.mapSimplex (f₁ e))
    (hl : ∀ ρ, line (ι ρ) = hP.mapSimplex (line₁ ρ)) (hβ : β = j ∘ β₁)
    {F : t₁.toTriangulation.Simplex 2} (h : IsBall D m₁ N₁ f₁ H₀ H line₁ β₁ F) :
    IsBall D m N f G₀ G line β (hP.mapSimplex F) := by
  subst hβ
  obtain ⟨⟨q₁, q₂, q₃⟩, ⟨h, u, hu, hc, hK⟩, q₄, q₅⟩ := h
  have hi' (X : RibbonGraphB.Figure C) : Figure.image (𝓡∂ (2 + 1)) (j ∘ β₁) X =
      BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) β₁ X) :=
    Figure.image_comp β₁ j X (fun _ _ => (q₁ _).mdifferentiableAt (by simp))
      fun _ _ => (hj _).mdifferentiableAt (by simp)
  have hρ : line.symm (hP.mapSimplex F) = ι (line₁.symm F) := by
    rw [line.symm_apply_eq, hl, line₁.apply_symm_apply]
  refine ⟨⟨hj.comp q₁, fun p => (ho _).comp (q₂ p) ((hj _).mdifferentiableAt (by simp))
    ((q₁ p).mdifferentiableAt (by simp)), hi.comp_injOn q₃⟩, ?_, ?_, ?_⟩
  · have hw := H₀.support_subset_nhd ⟨H₀.diagram.strand_mem_support _ hu, hc⟩
    obtain ⟨k₁, k₂⟩ := hD.chart _ hw hc.1
    rw [hρ, hD.strand, image_comp]
    exact ⟨⟨_, k₁⟩, u, hu, Block.tube_const_mem_openCube hD.app_mem hc, (k₂ _ h).symm ▸
      mem_image_of_mem j hK⟩
  · rw [image_comp, h₀, q₄, hi', hm]
  · rw [image_comp, h₁, q₅, hi', hm]
    simp only [lineWithNetworks, hP.face_mapSimplex, hf, hN, hP.mapSimplex_injective.eq_iff]

end Part

variable {τ : OrderedTriangulation (R₁.sum R₂).surface}
  {τ' : OrderedTriangulation (R₁'.sum R₂').surface} {t : BordismTriangulation (W₁.sum W₂) τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  (hP₁ : IsPart t₁ t α Sum.inl) (hP₂ : IsPart t₂ t β Sum.inr) (hv : Bijective (Sum.elim α β))
  {m : t.toTriangulation.Simplex 2 → D.LineLabel} {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
  {a : t.toTriangulation.Simplex 3 → Arrow C} {Γ₁ : CobordismGraph (S := R₁) (S' := R₁') W₁}
  {Γ₂ : CobordismGraph (S := R₂) (S' := R₂') W₂}

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The figure of a juxtaposition. -/
private theorem figure_juxtapose : (Γ₁.juxtapose Γ₂ gap_mem).figure =
    Γ₁.figure.map (Sum.inl : W₁.carrier → (W₁.sum W₂).carrier) ⊔
      Γ₂.figure.map (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier) :=
  Prod.ext (Γ₁.figure_juxtapose_fst Γ₂ gap_mem) (Γ₁.figure_juxtapose_snd Γ₂ gap_mem)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hv in
/-- **Ribbonisations of two foams side by side** form a ribbonisation of their union. -/
theorem isRibbonisation_juxtapose (hm₁ : ∀ F, m (hP₁.mapSimplex F) = m₁ F)
    (hm₂ : ∀ F, m (hP₂.mapSimplex F) = m₂ F) (hγ₁ : ∀ e, γ (hP₁.mapSimplex e) = γ₁ e)
    (hγ₂ : ∀ e, γ (hP₂.mapSimplex e) = γ₂ e) (ha₁ : ∀ s, a (hP₁.mapSimplex s) = a₁ s)
    (ha₂ : ∀ s, a (hP₂.mapSimplex s) = a₂ s) (h₁ : D.IsRibbonisation t₁ m₁ γ₁ a₁ Γ₁)
    (h₂ : D.IsRibbonisation t₂ m₂ γ₂ a₂ Γ₂) :
    D.IsRibbonisation (R := R₁.sum R₂) (R' := R₁'.sum R₂') t m γ a
      (Γ₁.juxtapose Γ₂ gap_mem) := by
  obtain ⟨G₁, line₁, point₁, f₁, N₁, β₁, d₁, r₁, c₁, e₁, b₁, p₁, o₁⟩ := h₁
  obtain ⟨G₂, line₂, point₂, f₂, N₂, β₂, d₂, r₂, c₂, e₂, b₂, p₂, o₂⟩ := h₂
  let S (d : ℕ) := Equiv.ofBijective _ (bijective_mapSimplex hP₁ hP₂ hv d)
  let line := finSumFinEquiv.symm.trans ((line₁.sumCongr line₂).trans (S 2))
  let point := finSumFinEquiv.symm.trans ((point₁.sumCongr point₂).trans (S 3))
  let f (e : t.toTriangulation.Simplex 1) : t.toTriangulation.Simplex 2 :=
    S 2 (((S 1).symm e).map f₁ f₂)
  let N (e : t.toTriangulation.Simplex 1) := Sum.elim N₁ N₂ ((S 1).symm e)
  let B (F : t.toTriangulation.Simplex 2) : ℝ × ℝ × ℝ → (W₁.sum W₂).carrier :=
    Sum.elim (fun F => Sum.inl ∘ β₁ F) (fun F => Sum.inr ∘ β₂ F) ((S 2).symm F)
  have hS₁ (d) (s : t₁.toTriangulation.Simplex d) : (S d).symm (hP₁.mapSimplex s) = .inl s :=
    (S d).symm_apply_eq.2 rfl
  have hS₂ (d) (s : t₂.toTriangulation.Simplex d) : (S d).symm (hP₂.mapSimplex s) = .inr s :=
    (S d).symm_apply_eq.2 rfl
  have hB₁ (F) : B (hP₁.mapSimplex F) = Sum.inl ∘ β₁ F := by simp only [B, hS₁]; rfl
  have hB₂ (F) : B (hP₂.mapSimplex F) = Sum.inr ∘ β₂ F := by simp only [B, hS₂]; rfl
  have hf₁ (e) : f (hP₁.mapSimplex e) = hP₁.mapSimplex (f₁ e) := by simp only [f, hS₁]; rfl
  have hf₂ (e) : f (hP₂.mapSimplex e) = hP₂.mapSimplex (f₂ e) := by simp only [f, hS₂]; rfl
  have hN₁ (e) : N (hP₁.mapSimplex e) = N₁ e := by simp only [N, hS₁]; rfl
  have hN₂ (e) : N (hP₂.mapSimplex e) = N₂ e := by simp only [N, hS₂]; rfl
  have hl₁ (ρ) : line (Fin.castAdd _ ρ) = hP₁.mapSimplex (line₁ ρ) := by
    simp only [line, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  have hl₂ (ρ) : line (Fin.natAdd _ ρ) = hP₂.mapSimplex (line₂ ρ) := by
    simp only [line, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl
  have hp₁ (c) : point (Fin.castAdd _ c) = hP₁.mapSimplex (point₁ c) := by
    simp only [point, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  have hp₂ (c) : point (Fin.natAdd _ c) = hP₂.mapSimplex (point₂ c) := by
    simp only [point, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl
  have hI₁ (F) : B (hP₁.mapSimplex F) '' Icc 0 1 = Sum.inl '' (β₁ F '' Icc 0 1) :=
    (congrArg (· '' Icc 0 1) (hB₁ F)).trans (image_comp _ _ _)
  have hI₂ (F) : B (hP₂.mapSimplex F) '' Icc 0 1 = Sum.inr '' (β₂ F '' Icc 0 1) :=
    (congrArg (· '' Icc 0 1) (hB₂ F)).trans (image_comp _ _ _)
  have hD₁ := isDrawnPart_juxtapose_left G₁ G₂
  have hD₂ := isDrawnPart_juxtapose_right G₁ G₂
  refine ⟨G₁.juxtapose G₂ gap_mem, line, point, f, N, B,
    isAlongDual_juxtapose hP₁ hP₂ hv hl₁ hl₂ hp₁ hp₂ d₁ d₂, fun ρ => ?_, fun c => ?_, fun e => ?_,
    fun F => ?_, fun F F' hF => ?_, ?_⟩
  · induction ρ using Fin.addCases with
    | left ρ => exact (hD₁.ribbon ρ).trans ((r₁ ρ).trans
        (congrArg Sigma.fst ((congrArg m (hl₁ ρ)).trans (hm₁ _)).symm))
    | right ρ => exact (hD₂.ribbon ρ).trans ((r₂ ρ).trans
        (congrArg Sigma.fst ((congrArg m (hl₂ ρ)).trans (hm₂ _)).symm))
  · induction c using Fin.addCases with
    | left c => exact (hD₁.coupon c).trans ((c₁ c).trans ((congrArg a (hp₁ c)).trans (ha₁ _)).symm)
    | right c => exact (hD₂.coupon c).trans ((c₂ c).trans ((congrArg a (hp₂ c)).trans (ha₂ _)).symm)
  · obtain ⟨e | e, rfl⟩ := (S 1).surjective e
    · exact ⟨hf₁ e ▸ Finset.image_subset_image (e₁ e).1,
        (congrArg₂ (IsNetwork · · 1) (hγ₁ e) (hN₁ e)).mpr (e₁ e).2⟩
    · exact ⟨hf₂ e ▸ Finset.image_subset_image (e₂ e).1,
        (congrArg₂ (IsNetwork · · 1) (hγ₂ e) (hN₂ e)).mpr (e₂ e).2⟩
  · obtain ⟨F | F, rfl⟩ := (S 2).surjective F
    · exact isBall_mapSimplex hP₁ hD₁ ContMDiff.inl Sum.inl_injective
        (Manifold.Orientation.preserves_inl _ _)
        (fun K => (congrArg (ManifoldFigure.part · _) figure_juxtapose).trans
          (part_image_inl _ _ K))
        (fun K => (congrArg (ManifoldFigure.part · _) figure_juxtapose).trans
          (part_image_inl _ _ K)) hm₁ hN₁ hf₁ hl₁ (hB₁ F) (b₁ F)
    · exact isBall_mapSimplex hP₂ hD₂ ContMDiff.inr Sum.inr_injective
        (Manifold.Orientation.preserves_inr _ _)
        (fun K => (congrArg (ManifoldFigure.part · _) figure_juxtapose).trans
          (part_image_inr _ _ K))
        (fun K => (congrArg (ManifoldFigure.part · _) figure_juxtapose).trans
          (part_image_inr _ _ K)) hm₂ hN₂ hf₂ hl₂ (hB₂ F) (b₂ F)
  · obtain ⟨F | F, rfl⟩ := (S 2).surjective F <;> obtain ⟨F' | F', rfl⟩ := (S 2).surjective F'
    · exact (congrArg₂ Disjoint (hI₁ F) (hI₁ F')).mpr ((disjoint_image_iff Sum.inl_injective).2
        (p₁ fun h => hF (h ▸ rfl)))
    · exact (congrArg₂ Disjoint (hI₁ F) (hI₂ F')).mpr disjoint_image_inl_image_inr
    · exact (congrArg₂ Disjoint (hI₂ F) (hI₁ F')).mpr disjoint_image_inl_image_inr.symm
    · exact (congrArg₂ Disjoint (hI₂ F) (hI₂ F')).mpr ((disjoint_image_iff Sum.inr_injective).2
        (p₂ fun h => hF (h ▸ rfl)))
  · have hU : ⋃ F, B F '' Icc 0 1 = Sum.inl '' (⋃ F, β₁ F '' Icc 0 1) ∪
        Sum.inr '' (⋃ F, β₂ F '' Icc 0 1) := by
      rw [← (S 2).surjective.iUnion_comp, iUnion_sum, image_iUnion, image_iUnion]
      exact congrArg₂ _ (iUnion_congr hI₁) (iUnion_congr hI₂)
    have h (H₁ : CobordismGraph (S := R₁) (S' := R₁') W₁)
        (H₂ : CobordismGraph (S := R₂) (S' := R₂') W₂) :=
      (congrArg₂ ManifoldFigure.part (figure_juxtapose (Γ₁ := H₁) (Γ₂ := H₂))
        (congrArg compl hU)).trans (part_compl_union _ _ _ _)
    exact (h Γ₁ Γ₂).trans ((congrArg₂ (BordismFigure.map Sum.inl · ⊔ BordismFigure.map Sum.inr ·)
      o₁ o₂).trans (h G₁ G₂).symm)

end FurtherTheorems.GeneralisedOrbifolds

end
