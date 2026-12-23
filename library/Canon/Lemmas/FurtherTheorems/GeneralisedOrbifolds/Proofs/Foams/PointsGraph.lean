/-
The points dual to a triangulation without any line.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.TwoPointDatum
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.FoamGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.PartGraph
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Exists
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.FreeCubes
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# The points dual to a triangulation

The points dual to the tetrahedra of a triangulated bordism, without any line, are a ribbon graph of
coupons without legs.  Such coupons lie in disjoint cubes, and when they are identities a
Reshetikhin–Turaev theory does not see them.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_couponCubes`: disjoint cubes round the coupons of a
  graph.
* `FurtherTheorems.GeneralisedOrbifolds.exists_pointsGraph`: the points have the map of the empty
  graph.
-/

open CategoryTheory DefectTQFT DGGPR DGGPR.Spanning MonoidalCategory RibbonGraphB Set
open SkeinStructure.GraphBasis
open scoped ContDiff Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- The coupons of a graph lie in disjoint cubes, each as the standard square. -/
theorem exists_couponCubes (G : CobordismGraph (S := S) (S' := S') W) :
    ∃ β : Fin G.diagram.graph.coupons → ℝ × ℝ × ℝ → W.carrier,
      (∀ c, IsOrientedCube W.orientation (β c)) ∧
      Pairwise (Function.onFun Disjoint fun c => β c '' Icc 0 1) ∧
      ∀ c h, ∀ q ∈ unitSquare, β c (RibbonDiagramB.square q) =
        G.chart h (G.diagram.plaque c q) := by
  have hin : ∀ c, ∀ q ∈ unitSquare, G.diagram.plaque c q ∈ G.nhd ∩ openCube := fun c q hq =>
    ⟨G.support_subset_nhd ⟨G.diagram.plaque_mem_support c hq,
      G.diagram.plaque_mem_openCube c q hq⟩, G.diagram.plaque_mem_openCube c q hq⟩
  by_cases hne : G.nhd.Nonempty
  swap
  · have h : IsEmpty (Fin G.diagram.graph.coupons) :=
      ⟨fun c => hne ⟨_, (hin c (0, 0) ⟨by simp, by simp⟩).1⟩⟩
    exact ⟨isEmptyElim, isEmptyElim, fun c => h.elim c, isEmptyElim⟩
  obtain ⟨K⟩ := nonempty_couponColumns (G.isOpen_nhd.inter isOpen_openCube) inter_subset_right hin
  have hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ column := fun p hp =>
    ⟨⟨⟨hp.1.1, hp.2.1⟩, hp.1.2.1, hp.2.2.1⟩, (by norm_num : (-1 : ℝ) ≤ 0).trans hp.1.2.2,
      hp.2.2.2.trans (by norm_num)⟩
  choose σ hσ hσd hσid hσU using fun c => LatticeConjectures.Skein.exists_cubeSquash
    (K.region_chart c).1 (hcube.trans (K.region_chart c).2.1)
  have hσ₁ : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, σ c p = p := fun c p hp =>
    (hσid c p hp).self_of_nhds
  have hN : ∀ c p, K.region c (σ c p) ∈ G.nhd := fun c p =>
    ((K.region_chart c).2.2.2.2.1 (hσU c p)).1
  refine ⟨fun c => G.chart hne ∘ K.region c ∘ σ c, fun c => ?_, fun c c' hc => ?_,
    fun c h q hq => ?_⟩
  · obtain ⟨hU, -, hs, hinj, -, hdet⟩ := K.region_chart c
    have hd := fun p => (hs.contDiffAt (hU.mem_nhds (hσU c p))).differentiableAt (by simp)
    have hσ' := fun p => ((hσ c).differentiable (by simp) p).mdifferentiableAt
    have hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (K.region c ∘ σ c) :=
      (hs.comp_contDiff (hσ c) (hσU c)).contMDiff
    refine ⟨(G.contMDiffOn_chart hne).comp_contMDiff hχ (hN c), fun p =>
      Manifold.Orientation.PreservesAt.comp (f := K.region c ∘ σ c)
        (G.preservesAt_chart hne _ (hN c p)) ((preservesAt_space_of_det3_pos
          (hdet _ (hσU c p))).comp (preservesAt_space_of_det3_pos (hσd c p))
            (hd p).mdifferentiableAt (hσ' p))
        (((G.contMDiffOn_chart hne).contMDiffAt (G.isOpen_nhd.mem_nhds (hN c p))).mdifferentiableAt
          (by simp)) ((hχ p).mdifferentiableAt (by simp)), fun p hp q hq e => ?_⟩
    have := hinj (hσU c p) (hσU c q) (G.injOn_chart hne (hN c p) (hN c q) e)
    rwa [hσ₁ c p hp, hσ₁ c q hq] at this
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have := G.injOn_chart hne (hN c' q) (hN c p) e
    rw [hσ₁ c p hp, hσ₁ c' q hq] at this
    exact disjoint_left.1 (K.region_disjoint hc) ⟨p, hcube hp, rfl⟩ ⟨q, hcube hq, this⟩
  · have hs : RibbonDiagramB.square q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hq
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [RibbonDiagramB.square, Prod.fst_zero,
        Prod.snd_zero, Prod.fst_one, Prod.snd_one] <;> linarith
    simp only [Function.comp_apply, hσ₁ c _ hs, K.plaque_eq c q hq]

/-- A graph without ribbons, all whose coupons have one colour, is the empty graph with one coupon
in every cube. -/
theorem figure_eq_of_isEmpty {G G₀ : CobordismGraph (S := S) (S' := S') W}
    [IsEmpty (Fin G.diagram.graph.ribbons)] [IsEmpty (Fin G₀.diagram.graph.ribbons)]
    [IsEmpty (Fin G₀.diagram.graph.coupons)] {f : 𝟙_ C ⟶ 𝟙_ C}
    (hf : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk f)
    {β : Fin G.diagram.graph.coupons → ℝ × ℝ × ℝ → W.carrier}
    (hβ : ∀ c h, ∀ q ∈ unitSquare, β c (RibbonDiagramB.square q) =
      G.chart h (G.diagram.plaque c q)) :
    G.figure = G₀.figure ⊔ ⨆ c ∈ Finset.univ, Figure.image (𝓡∂ (2 + 1)) (β c)
      (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit f).figure := by
  have hr₀ : ∀ (R : CobordismGraph (S := S) (S' := S') W) [IsEmpty (Fin R.diagram.graph.ribbons)],
      R.figure.1 = ∅ := fun R _ => by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    simp only [CobordismGraph.figure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨-, z, ⟨⟨ρ, -⟩, -⟩, -⟩ := hz
    exact isEmptyElim ρ
  rw [figure_coupon_unit]
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · rw [hr₀ G, Prod.fst_sup, hr₀ G₀]
    simp [Figure.image, Prod.fst_iSup]
  · have hc : ∀ c h, β c ∘ unitSquare.domRestrict Diagram.midPlaque =
        G.chart h ∘ unitSquare.domRestrict (G.diagram.plaque c) := fun c h => funext fun q => by
      simpa [square_eq_midPlaque] using hβ c h q q.2
    simp only [CobordismGraph.figure, Prod.snd_iSup, Prod.snd_sup, iSup_eq_iUnion, mem_iUnion,
      sup_eq_union, mem_union, Figure.image, mem_ofPred_eq]
    constructor
    · rintro ⟨h, _, ⟨c, rfl⟩, hw, hs⟩
      exact Or.inr ⟨c, Finset.mem_univ c, _, rfl, hw.trans (hf c), hc c h ▸ hs⟩
    · rintro (⟨-, _, ⟨c, rfl⟩, -⟩ | ⟨c, -, _, rfl, hw, hs⟩)
      · exact isEmptyElim c
      · have h : G.nhd.Nonempty := ⟨_, G.support_subset_nhd ⟨G.diagram.plaque_mem_support c
          (q := (0, 0)) ⟨by simp, by simp⟩, G.diagram.plaque_mem_openCube c _ ⟨by simp, by simp⟩⟩⟩
        exact ⟨h, _, ⟨c, rfl⟩, hw.trans (hf c).symm, hc c h ▸ hs⟩

end

variable {k : Type v} [Field k] [IsAlgClosed k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [BraidedCategory V] [RigidCategory V] [Preadditive V] [Linear k V] [MonoidalPreadditive V]
  [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V} {r : k}

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- **Coupons without legs that are identities do nothing.**  The points dual to the tetrahedra of
a triangulation, without any line, form a graph with the map of the empty graph. -/
theorem exists_pointsGraph (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) {S S' : DecoratedSurface V}
    (hS : S.marks = ∅) (hS' : S'.marks = ∅) {W : BordismB S.surface S'.surface}
    {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
    (t : BordismTriangulation W τ τ') :
    ∃ (G : CobordismGraph (S := S) (S' := S') W)
      (line : Fin G.diagram.graph.ribbons ↪ t.toTriangulation.Simplex 2)
      (point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      IsAlongDual t G line point ∧ IsEmpty (Fin G.diagram.graph.ribbons) ∧
      (∀ c, Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk (𝟙 (𝟙_ V))) ∧
      ∀ (G₀ : CobordismGraph (S := S) (S' := S') W), IsEmpty (Fin G₀.diagram.graph.ribbons) →
        IsEmpty (Fin G₀.diagram.graph.coupons) → ∀ n : ℤ,
          Z.map (⟨W, G, n⟩ : DecoratedCobordism S S') =
            Z.map (⟨W, G₀, n⟩ : DecoratedCobordism S S') := by
  obtain ⟨R₀, line, point, h, -, -⟩ := FurtherNotions.DualGraph.exists_isAlongDual
    RelationModel.pointDatum (S := S.toExtendedSurface) (S' := S'.toExtendedSurface) t
  obtain ⟨K, hK⟩ := exists_restriction R₀.diagram ∅
  have hK' : IsEmpty (Fin K.num) := ⟨fun i => by simpa [hK] using mem_range_self (f := K.ι) i⟩
  let X : Fin K.num → V := isEmptyElim
  have hbase : ∀ c top, K.graph.baseColour X c top = 𝟙_ V := fun c top =>
    congrArg RibbonGraphB.tensorList (List.map_eq_nil_iff.2
      (List.eq_nil_iff_forall_not_mem.2 fun b _ => hK'.elim b.1))
  let G : CobordismGraph (S := S) (S' := S') W := partGraph R₀ K X
    (fun c => eqToHom ((hbase c false).trans (hbase c true).symm)) (by simp [hS]) (by simp [hS'])
  have hcol : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk (𝟙 (𝟙_ V)) := by
    have key : ∀ {A B : V} (h : A = 𝟙_ V) (h' : B = 𝟙_ V),
        Arrow.mk (eqToHom (h.trans h'.symm)) = Arrow.mk (𝟙 (𝟙_ V)) := by
      rintro _ _ rfl rfl
      rfl
    exact fun c => key (hbase c false) (hbase c true)
  obtain ⟨β, hβ, hd, hsq⟩ := exists_couponCubes G
  refine ⟨G, ⟨line ∘ K.ι, line.injective.comp K.ι_injective⟩, point,
    isAlongDual_of_isPart (G := G) line.bijective h rfl (fun _ _ => rfl) (r := K.ι)
      (q := Equiv.refl _) ⟨K.ι_injective, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        map_legs_eq_filter K⟩, hK', hcol, fun G₀ h₁ h₂ n => ?_⟩
  have : IsEmpty (Fin G.diagram.graph.ribbons) := hK'
  have hG₀ : G₀.support = ∅ := by
    simp [CobordismGraph.support, Diagram.support, hS, hS']
  have := FurtherNotions.FreeCubes.map_eq_prod_smul_map Finset.univ Z hθ hr hβ hd (x := fun _ => 1)
    (fun _ => (one_smul k _).symm) (G := G₀) (fun i => hG₀ ▸ empty_disjoint _)
    (figure_eq_of_isEmpty hcol hsq) n
  simpa using this

end FurtherTheorems.GeneralisedOrbifolds

end
