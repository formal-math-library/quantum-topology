/-
A closed ribbon diagram in a ball of a closed 3-manifold multiplies its number.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.CGP.Keychain.Value
import Canon.Lemmas.FurtherTheory.FRSCorrelator.CubeDisc
import Canon.Lemmas.FurtherTheory.FRSCorrelator.FreePlace

/-!
# Islands

Let a connected closed 3-manifold be given by surgery on a framed link of the 3-sphere.  A small
cube misses the annuli over the link, and by the disc theorem it corresponds to any other cube of
the manifold.  So a closed diagram drawn in a cube of the manifold is presented by the link with a
small copy of the diagram beside it, and the surgery formula gains the value of the diagram as a
factor.

## Main results

* `FurtherTheory.FRSCorrelator.isGraphInvariant_island`: the invariant.
* `FurtherTheory.FRSCorrelator.closedValue_island`: the number in a theory.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT RibbonGraphB ReshetikhinTuraev Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The image of a moved figure is the image under the composite map. -/
theorem image_map_of_mdifferentiableAt {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {C : Type*} [Category* C] {β : ℝ × ℝ × ℝ → M} {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Figure C}
    (hβ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I β (σ z.1)) (hσ : Differentiable ℝ σ) :
    Figure.image I β (F.map σ) = Figure.image I (β ∘ σ) F := by
  refine Prod.ext ((image_image _ _ _).trans (image_congr fun z hz => ?_)) (Set.ext fun w => ?_)
  · have h := fun v => (RibbonGraphB.mfderiv_comp_apply_of_eq rfl (hβ z hz) (hσ z.1) v).symm
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (h _) (Prod.ext (h _) rfl)))
  · constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, h⟩
      exact ⟨w₀, hw₀, h⟩
    · rintro ⟨w₀, hw₀, h⟩
      exact ⟨_, ⟨w₀, hw₀, rfl⟩, h⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **An island.**  A closed diagram drawn in a cube of a connected closed manifold without other
graph multiplies the invariant by the value of the diagram. -/
theorem isGraphInvariant_island [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [ConnectedSpace M]
    {o : Manifold.Orientation I M}
    {T₀ T : InManifold C o} (hT₀ : T₀.figure = (∅, ∅)) {n : ℤ} {z : k}
    (h : IsGraphInvariant k θ D T₀ n z) {χ : ℝ × ℝ × ℝ → M}
    (hχ : ∀ p ∈ openCube, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ χ p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o χ p)
    (hinj : InjOn χ openCube) {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hT : T.figure = Figure.image I χ Λ.figure)
    {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : Λ.IsPresentedBy G) {a : k} (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) :
    IsGraphInvariant k θ D T n (a * z) := by
  obtain ⟨hθ, hD, hfin, m, L, Tb, φ, Λ₀, κ, F, ⟨hφ, hκ, hann, hfig⟩, hF, rfl⟩ := h
  rw [hT₀] at hfig
  have hr : {z ∈ Λ₀.figure.1 | ∀ i s, z.1 ≠ Λ₀.strand (κ i) s} = ∅ :=
    image_eq_empty.1 (congrArg Prod.fst hfig).symm
  have hc : Λ₀.figure.2 = ∅ := eq_empty_of_forall_notMem fun w hw =>
    notMem_empty (φ ∘ CGP.sphereChart ∘ w.1, w.2)
      ((congrArg Prod.snd hfig).ge ⟨w, hw, rfl, IsSameCoupon.refl _⟩)
  have hc₀ : Λ₀.graph.coupons = 0 := by
    by_contra hne
    exact notMem_empty _ (hc.le ⟨⟨0, Nat.pos_of_ne_zero hne⟩, rfl⟩)
  obtain ⟨b, hdet, hb, hoff⟩ := exists_block_forall_ne Λ₀ hc₀
  have hb' : ∀ p ∈ openSquare, b.app p ∈ openSquare := fun p hp =>
    hb p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)
  have hoff' : ∀ p ∈ openCube, ∀ i s, Block.tube (fun _ => b) p ≠ Λ₀.strand (κ i) s := by
    intro p hp i s e
    have hm : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have hs : Λ₀.strand (κ i) (Int.fract s) = Λ₀.strand (κ i) s := by
      have h := (Λ₀.annular_periodic (κ i) (hann i).1).1.sub_int_mul_eq (x := s) ⌊s⌋
      rwa [mul_one] at h
    exact hoff _ (hs ▸ Λ₀.strand_mem_support (κ i) hm) (p.1, p.2.1)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp.1)
      (e ▸ rfl : ((Λ₀.strand (κ i) s).1, (Λ₀.strand (κ i) s).2.1) = b.app (p.1, p.2.1))
  have hcompl : ∀ p ∈ openCube, CGP.sphereChart (Block.tube (fun _ => b) p) ∈ L.complement :=
    fun p hp => CGP.sphereChart_mem_complement_of_forall_ne (fun i => (hann i).2.2) (hoff' p hp)
  have hbs := Block.contDiff_tube_const b
  have hf : ∀ p ∈ openCube, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      ((φ ∘ CGP.sphereChart) ∘ Block.tube fun _ => b) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
        ((φ ∘ CGP.sphereChart) ∘ Block.tube fun _ => b) p := by
    intro p hp
    obtain ⟨h1, h2⟩ := CGP.contMDiffAt_comp_sphereChart hφ (hcompl p hp)
    refine ⟨h1.comp p hbs.contMDiff.contMDiffAt, h2.comp (preservesAt_space_of_det3_pos ?_)
      (h1.mdifferentiableAt (by simp)) (hbs.contMDiff.mdifferentiableAt (by simp))⟩
    rw [Block.fderiv_tube_const, Block.fderiv_tube_const, Block.fderiv_tube_const,
      Block.det3_linTube]
    exact mul_pos hdet (by simp [det3])
  have hfi : InjOn ((φ ∘ CGP.sphereChart) ∘ Block.tube fun _ => b) openCube := fun p hp q hq e =>
    Block.tube_const_injective hdet.ne' (CGP.sphereChart_injective
      (hφ.injOn (hcompl p hp) (hcompl q hq) e))
  have hΛ := support_subset_openCube_of_pts_eq_empty Λ rfl rfl
  obtain ⟨ψ, hψ, he⟩ := exists_diffeomorph_eventuallyEq o hf hfi hχ hinj Λ.isCompact_support hΛ
  -- the union with the moved diagram
  set Λm := Λ.moveBy b hdet hb' with hΛm
  have hdisj : ∀ P : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      P.support ⊆ Λ₀.support → Disjoint P.support Λm.support := by
    refine fun P hP => disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨q, hq, rfl⟩ := Λ.exists_of_mem_support_moveBy b hdet hb' hp'
    exact hoff _ (hP hp) (q.1, q.2.1) (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      (Λ.fst_mem_openSquare_of_mem_support hq)) rfl
  have hX : (Boundary.empty : Boundary C).pts =
      (Boundary.empty : Boundary C).pts ∪ (Boundary.empty.moveBy b hdet hb').pts := by
    simp [Boundary.moveBy, Boundary.empty]
  let R := fun (P : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hP : P.support ⊆ Λ₀.support) =>
      (P.union Λm (hdisj P hP) hX hX : Diagram (Boundary.empty : Boundary C) Boundary.empty)
  have hR : ∀ P hP, (R P hP).figure = P.figure ⊔ Λ.figure.map (Block.tube fun _ => b) :=
    fun P hP => (Diagram.figure_union P Λm (hdisj P hP) hX hX).trans
      (congrArg (P.figure ⊔ ·) (Λ.figure_moveBy b hdet hb'))
  refine ⟨hθ, hD, hfin, m, L, Tb, fun y => ψ (φ y), R Λ₀ subset_rfl, fun i => Fin.castAdd _ (κ i),
    fun col => a * F col, ⟨hφ.comp_diffeomorph ψ hψ, fun i j e => hκ (Fin.castAdd_injective _ _ e),
      fun i => ?_, ?_⟩, fun col => ?_, ?_⟩
  · obtain ⟨h1, h2, ε, hε, h3⟩ := hann i
    refine ⟨by simpa [R, Diagram.union] using h1, by simpa [R, Diagram.union] using h2, ε, hε,
      fun s c hc => ?_⟩
    simpa [R, Diagram.union] using h3 s c hc
  · have hfig₁ : (({z ∈ (R Λ₀ subset_rfl).figure.1 |
        ∀ i s, z.1 ≠ (R Λ₀ subset_rfl).strand (Fin.castAdd _ (κ i)) s},
        (R Λ₀ subset_rfl).figure.2) : Figure C) = Λ.figure.map (Block.tube fun _ => b) := by
      have hs : ∀ i, (R Λ₀ subset_rfl).strand (Fin.castAdd _ (κ i)) = Λ₀.strand (κ i) := fun i =>
        Fin.addCases_left (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (κ i)
      simp only [hs]
      rw [hR Λ₀ subset_rfl]
      refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ⟨Or.inr hz, ?_⟩⟩) ?_
      · rintro ⟨hz | hz, hz'⟩
        exacts [absurd (hr.le ⟨hz, hz'⟩) (notMem_empty z), hz]
      · obtain ⟨z, hz, rfl⟩ := hz
        exact hoff' _ (hΛ (Λ.fst_mem_support_of_mem_figure hz))
      · exact (congrArg (· ∪ _) hc).trans (empty_union _)
    rw [hfig₁, hT, image_map_of_mdifferentiableAt (fun z hz => ?_) (hbs.differentiable (by simp))]
    · exact image_congr_of_eventuallyEq
        (fun z hz => (he _ (Λ.fst_mem_support_of_mem_figure hz)).symm)
        fun w hw q => (he _ (Λ.apply_mem_support_of_mem_figure hw q)).self_of_nhds.symm
    · exact (ψ.mdifferentiable (by simp) _).comp _ ((CGP.contMDiffAt_comp_sphereChart hφ
        (hcompl _ (hΛ (Λ.fst_mem_support_of_mem_figure hz)))).1.mdifferentiableAt (by simp))
  · obtain ⟨Λ', G', h1, h2, h3⟩ := hF col
    have hs := support_subset_of_isRecolouring h1
    obtain ⟨G₁, D₁, hD₁, hdef⟩ := Diagram.exists_isDeformableTo_drawn
      (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) (R Λ' hs)
    obtain ⟨N, hN⟩ := RibbonDiagramB.isDrawn_id (C := C) FreeMonoidalCategory.unit
    exact ⟨R Λ' hs, G₁, isRecolouring_union h1 _ _ hX hX, ⟨D₁, hD₁, hdef.symm⟩,
      eval_eq_of_union hθ.1 hdet hb (fun p hp => hoff p (hs hp)) (hN.trans figure_id_unit)
        (hR Λ' hs) h2 hG ⟨D₁, hD₁, hdef.symm⟩ ha h3⟩
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Invariant

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **A closed diagram in a ball** of a connected closed manifold without other graph multiplies its
number by the value of the diagram, in every theory. -/
theorem closedValue_island (Z : RTTheory k θ D)
    {W : BordismB (DecoratedSurface.empty (C := C)).surface
      (DecoratedSurface.empty (C := C)).surface}
    [ConnectedSpace W.carrier] (n : ℤ) {χ : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hcube : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (ho : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation χ p)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : Λ.IsPresentedBy G) {a : k} (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C))
    (T T₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) W)
    (hT : T.figure = Figure.image (𝓡∂ (2 + 1)) χ Λ.figure) (hT₀ : T₀.figure = (∅, ∅)) :
    closedValue Z.map Z.unit ⟨W, T, n⟩ = a * closedValue Z.map Z.unit ⟨W, T₀, n⟩ := by
  obtain ⟨T₁, h₁, -, hall⟩ := Z.isGraphTQFT.2.2 ⟨W, T, n⟩ inferInstance
  obtain ⟨T₂, h₂, ⟨z, hz⟩, hall'⟩ := Z.isGraphTQFT.2.2 ⟨W, T₀, n⟩ inferInstance
  have hsub : openCube ⊆ U := fun p hp => hcube ⟨Ioo_subset_Icc_self hp.1.1,
    Ioo_subset_Icc_self hp.1.2, Ioo_subset_Icc_self hp.2⟩
  have h := hall _ (isGraphInvariant_island (h₂.trans hT₀) hz
    (fun p hp => ⟨hχ.contMDiffAt (hU.mem_nhds (hsub hp)), ho p (hsub hp)⟩) (hinj.mono hsub)
    (h₁.trans hT) hG ha)
  have e : ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) (c : k), Z.unit.hom ≫ Z.map X ≫ Z.unit.inv = c • 𝟙 _ →
      closedValue Z.map Z.unit X = c := fun X c h =>
    (congrArg (fun f => f.hom (1 : k)) h).trans (mul_one _)
  rw [e _ _ h, e _ _ (hall' z hz)]

end FurtherTheory.FRSCorrelator

end
