import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs
import Canon.Lemmas.InfinityCat.SectionKan.LowCellsInstances
import Canon.Lemmas.InfinityCat.SectionKan.LowCospan

/-!
# Sections detect inert arrows at the corolla

A section of a symmetric monoidal infinity-category, or of a monoidal one, that sends the inert
arrows into the corolla to coCartesian edges sends all inert arrows to coCartesian edges: this
is the Segal condition.  The same holds for sections over the subcategory of semi-inert,
respectively cellular, arrows, which contains the cells.

## Main results

* `InfinityCat.SectionKan.mem_cartesianCondition_of_cells`: the criterion, for cells with jointly
  invertible associated functors.
* `InfinityCat.SectionKan.finPtd_mem_cartesianCondition`,
  `InfinityCat.SectionKan.finPtd_sub_mem_cartesianCondition`
* `InfinityCat.SectionKan.cuts_mem_cartesianCondition`,
  `InfinityCat.SectionKan.cuts_sub_mem_cartesianCondition`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat.SectionKan

variable {B J : Type u} [Category.{0} B] [Category.{0} J] {X : SSet.{u}}

/-- The edge of a map on a nerve at an arrow. -/
abbrev sectionEdge (t : nerve J ⟶ X) {a b : J} (f : a ⟶ b) :
    Edge (t.app (op ⦋0⦌) (nerveEquiv.symm a)) (t.app (op ⦋0⦌) (nerveEquiv.symm b)) :=
  (nerve.edgeMk f).map t

/-- Composable arrows give composable edges of a map on a nerve. -/
theorem nonempty_compStruct_sectionEdge (t : nerve J ⟶ X) {a b c : J} (f : a ⟶ b) (g : b ⟶ c) :
    Nonempty (Edge.CompStruct (sectionEdge t f) (sectionEdge t g) (sectionEdge t (f ≫ g))) :=
  let ⟨σ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  ⟨σ.map t⟩

/-- An inert composite in the simplex category. -/
theorem cuts_inertMaps_comp {a b c : (DeltaN.{u} 1)ᵒᵖ} {f : a ⟶ b} {g : b ⟶ c}
    (hf : Cuts.inertMaps f) (hg : Cuts.inertMaps g) : Cuts.inertMaps (f ≫ g) := fun k i ↦ by
  change ((f.unop k).toOrderHom ((g.unop k).toOrderHom i) : ℕ) =
    ((f.unop k).toOrderHom ((g.unop k).toOrderHom 0) : ℕ) + i
  rw [hf k, hf k ((g.unop k).toOrderHom 0), hg k i]
  omega

/-- **Detection at cells.**  Let every object of `J` have cells in a class `I` with jointly
invertible associated functors.  A map on the nerve of `J` that sends the arrows in `I` into the
targets of the cells to coCartesian edges sends all arrows in `I` to coCartesian edges. -/
theorem mem_cartesianCondition_of_cells {p : X ⟶ nerve B} [SSet.Quasicategory X]
    (hp : IsCoCartesianFibration p) (G : J ⥤ B) (t : nerve J ⟶ X) (ht : t ≫ p = nerveMap G)
    (I : MorphismProperty B)
    (hI : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), I f → I g → I (f ≫ g))
    {ι : J → Type} (c : ∀ b, ι b → J) (ρ : ∀ b i, b ⟶ c b i) (hρ : ∀ b i, I (G.map (ρ b i)))
    (hseg : ∀ b, ∃ F : ∀ i, (fibre p (nerveEquiv.symm (G.obj b)) : SSet.{u}) ⟶
        fibre p (nerveEquiv.symm (G.obj (c b i))),
      (∀ i, IsAssociatedFunctor p (nerve.edgeMk (G.map (ρ b i))) (F i)) ∧
        IsEquivalence (Pi.lift F))
    (h : ∀ (a b : J) (i : ι b) (f : a ⟶ c b i), I (G.map f) →
      IsCoCartesianEdge p (t.app _ (ComposableArrows.mk₁ f))) :
    homVertexEquiv _ X t ∈ cartesianCondition p (nerveMap G) I := by
  intro e he
  rw [Equiv.symm_apply_apply]
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨F, hF, heq⟩ := hseg b
  have htp : ∀ {m} (x : (nerve J).obj m), p.app m (t.app m x) = (nerveMap G).app m x :=
    fun x ↦ congrArg (fun φ ↦ φ.app _ x) ht
  have hedge : ∀ i, p.app _ (sectionEdge t (ρ b i)).edge = (nerve.edgeMk (G.map (ρ b i))).edge :=
    fun i ↦ (htp _).trans (nerveMap_app_mk₁ G (ρ b i))
  have key : ∀ {s : (nerve B) _⦋0⦌},
      p.app _ (t.app (op ⦋0⦌) (nerveEquiv.symm b)) = s →
      ∀ {r : ι b → (nerve B) _⦋0⦌} {φ : ∀ i, Edge s (r i)}
        {F : ∀ i, (fibre p s : SSet.{u}) ⟶ fibre p (r i)},
      (∀ i, IsAssociatedFunctor p (φ i) (F i)) → IsEquivalence (Pi.lift F) →
      (∀ i, (φ i).edge = (nerve.edgeMk (G.map (ρ b i))).edge) →
      IsCoCartesianEdge p (sectionEdge t f).edge := by
    rintro s rfl r φ F hF heq hφ
    exact IsCoCartesianEdge.of_pi_lift hp (sectionEdge t f) hF heq fun i ↦
      ⟨_, sectionEdge t (ρ b i), sectionEdge t (f ≫ ρ b i), h _ _ _ _ (hρ b i),
        (hedge i).trans (hφ i).symm, nonempty_compStruct_sectionEdge t f _,
        h _ _ _ _ (by rw [G.map_comp]; exact hI _ _ he (hρ b i))⟩
  exact key ((htp _).trans (nerveMap_app_mk₀ G b)) hF heq fun i ↦ rfl

variable {p : X ⟶ nerve FinPtd.{u}} [SSet.Quasicategory X]

/-- **A section of a symmetric monoidal infinity-category detects inert arrows at the corolla.** -/
theorem finPtd_mem_cartesianCondition (hp : IsSymmetricMonoidal (C := X) p)
    (t : nerve FinPtd.{u} ⟶ X) (ht : t ≫ p = 𝟙 _)
    (h : ∀ (b : FinPtd.{u}) (f : b ⟶ FinPtd.of 1), FinPtd.inertMaps f →
      IsCoCartesianEdge p (t.app _ (ComposableArrows.mk₁ f))) :
    homVertexEquiv _ X t ∈ cartesianCondition p (𝟙 (nerve FinPtd.{u})) FinPtd.inertMaps :=
  mem_cartesianCondition_of_cells hp.isCoCartesianFibration (𝟭 _) t ht FinPtd.inertMaps
    (fun _ _ ↦ FinPtd.IsInert.comp) (ι := fun b ↦ Fin b.card) (fun _ _ ↦ FinPtd.of 1)
    (fun b i ↦ FinPtd.rho.{u} b.card i) (fun b i ↦ FinPtd.inertMaps_rho b.card i)
    (FinPtd.exists_isAssociatedFunctor_rho hp) fun a _ _ f hf ↦ h a f hf

/-- A section over the semi-inert arrows detects inert arrows at the corolla. -/
theorem finPtd_sub_mem_cartesianCondition (hp : IsSymmetricMonoidal (C := X) p)
    (t : nerve (Sub FinPtd.semiInert.{u}) ⟶ X)
    (ht : t ≫ p = nerveMap (subIncl FinPtd.semiInert.{u}))
    (h : ∀ (b : Sub FinPtd.semiInert.{u}) (f : b ⟶ toSub _ (FinPtd.of 1)),
      FinPtd.inertMaps ((subIncl FinPtd.semiInert).map f) →
        IsCoCartesianEdge p (t.app _ (ComposableArrows.mk₁ f))) :
    homVertexEquiv _ X t ∈
      cartesianCondition p (nerveMap (subIncl FinPtd.semiInert.{u})) FinPtd.inertMaps :=
  mem_cartesianCondition_of_cells hp.isCoCartesianFibration (subIncl _) t ht FinPtd.inertMaps
    (fun _ _ ↦ FinPtd.IsInert.comp) (ι := fun b ↦ Fin b.obj.obj.card)
    (fun _ _ ↦ toSub _ (FinPtd.of 1))
    (fun b i ↦ ObjectProperty.homMk ⟨FinPtd.rho b.obj.obj.card i, le_of_eq b.property,
      fun _ ↦ FinPtd.inertMaps_le_semiInert _ (FinPtd.inertMaps_rho _ i)⟩)
    (fun b i ↦ FinPtd.inertMaps_rho b.obj.obj.card i)
    (fun b ↦ FinPtd.exists_isAssociatedFunctor_rho hp b.obj.obj) fun a _ _ f hf ↦ h a f hf

variable {q : X ⟶ nerve (DeltaN.{u} 1)ᵒᵖ}

/-- **A section of a monoidal infinity-category detects inert arrows at the corolla.** -/
theorem cuts_mem_cartesianCondition (hq : IsDeltaMonoidal 1 (C := X) q)
    (t : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ X) (ht : t ≫ q = 𝟙 _)
    (h : ∀ (b : (DeltaN.{u} 1)ᵒᵖ) (f : b ⟶ op (DeltaN.corolla 1)), Cuts.inertMaps f →
      IsCoCartesianEdge q (t.app _ (ComposableArrows.mk₁ f))) :
    homVertexEquiv _ X t ∈ cartesianCondition q (𝟙 (nerve (DeltaN.{u} 1)ᵒᵖ)) Cuts.inertMaps :=
  mem_cartesianCondition_of_cells hq.isCoCartesianFibration (𝟭 _) t ht Cuts.inertMaps
    (fun _ _ ↦ cuts_inertMaps_comp) (ι := fun b ↦ Fin (Cuts.len b)) (fun _ _ ↦ Cuts.obj 1)
    Cuts.cell Cuts.inertMaps_cell (Cuts.exists_isAssociatedFunctor_cell hq) fun a _ _ f hf ↦
      h a f hf

/-- A section over the cellular arrows detects inert arrows at the corolla. -/
theorem cuts_sub_mem_cartesianCondition (hq : IsDeltaMonoidal 1 (C := X) q)
    (t : nerve (Sub Cuts.cellular.{u}) ⟶ X) (ht : t ≫ q = nerveMap (subIncl Cuts.cellular.{u}))
    (h : ∀ (b : Sub Cuts.cellular.{u}) (f : b ⟶ toSub _ (Cuts.obj 1)),
      Cuts.inertMaps ((subIncl Cuts.cellular).map f) →
        IsCoCartesianEdge q (t.app _ (ComposableArrows.mk₁ f))) :
    homVertexEquiv _ X t ∈
      cartesianCondition q (nerveMap (subIncl Cuts.cellular.{u})) Cuts.inertMaps :=
  mem_cartesianCondition_of_cells hq.isCoCartesianFibration (subIncl _) t ht Cuts.inertMaps
    (fun _ _ ↦ cuts_inertMaps_comp) (ι := fun b ↦ Fin (Cuts.len b.obj.obj))
    (fun _ _ ↦ toSub _ (Cuts.obj 1))
    (fun b i ↦ ObjectProperty.homMk ⟨Cuts.cell b.obj.obj i, le_of_eq b.property,
      fun _ ↦ Cuts.inertMaps_le_cellular _ (Cuts.inertMaps_cell _ i)⟩)
    (fun b i ↦ Cuts.inertMaps_cell b.obj.obj i)
    (fun b ↦ Cuts.exists_isAssociatedFunctor_cell hq b.obj.obj) fun a _ _ f hf ↦ h a f hf

end InfinityCat.SectionKan
