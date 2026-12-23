import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare
import Canon.Lemmas.InfinityCat.CoCartesianAlongRho
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.KanExtension.LeftUnique

/-!
# Left Kan extensions into symmetric monoidal infinity-categories

Let `q : V ⟶ N(Fin_*)` be symmetric monoidal.  A transformation of maps to `V` is coCartesian at an
object, if it is so at its points and the maps send the arrows to the points to coCartesian edges.
So a left Kan extension from a class of objects that contains the points is equivalent to every map
with an equivalent restriction, if both send the arrows to the points to coCartesian edges.

## Main results

* `InfinityCat.IsSymmetricMonoidal.isCoCartesianEdge_component`
* `InfinityCat.KanExtension.areNaturallyEquivalentOver_of_points`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **A component of a transformation is coCartesian if those at the points are so.** -/
theorem IsSymmetricMonoidal.isCoCartesianEdge_component (hq : IsSymmetricMonoidal q) {K : SSet.{u}}
    (H : K ⊗ Δ[1] ⟶ V) {k : K _⦋0⦌} {n : ℕ} (hk : q.app _ ((ι₁ ≫ H).app _ k) = NFin.pt n)
    (h : ∀ i : Fin n, ∃ (l : K _⦋0⦌) (a : Edge k l),
      q.app _ ((ι₁ ≫ H).app _ a.edge) = (NFin.rho n i).edge ∧
      IsCoCartesianEdge q ((ι₀ ≫ H).app _ a.edge) ∧ IsCoCartesianEdge q ((ι₁ ≫ H).app _ a.edge) ∧
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ H))) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) := by
  have hi : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine hq.isCoCartesianEdge_of_rho (MapEdge.component H rfl rfl k) hk fun i ↦ ?_
  obtain ⟨l, a, hρ, h₀, h₁, hl⟩ := h i
  obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_of_homotopy H rfl rfl a
  refine ⟨_, a.map (ι₁ ≫ H), d, h₁, hρ, ⟨t⟩, ?_⟩
  have := IsCoCartesianEdge.long_of_triangle hi s.simplex (by rw [s.d₂]; exact h₀)
    (by rw [s.d₀]; exact hl)
  rwa [s.d₁] at this

namespace KanExtension

open NerveCone

variable {Q B : Type u} [Category.{0} Q] [Category.{0} B] {Y : ObjectProperty Q}
  {g : B ⥤ FinPtd.{u}} {X : SSet.{u}} {top : X ⟶ V} {p : X ⟶ nerve B}

/-- **A left Kan extension is equivalent to every map with an equivalent restriction** if both send
the arrows to the points of an object to coCartesian edges. -/
theorem areNaturallyEquivalentOver_of_points (hq : IsSymmetricMonoidal q)
    (sq : IsPullback top p q (nerveMap g : nerve B ⟶ NFin.{u})) {F F' : nerve Q ⟶ X}
    (hFF' : F' ≫ p = F ≫ p)
    (hF : ∀ b, ¬ Y b → IsColimitOver p (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ F))
    (hpt : ∀ b, ¬ Y b → ∃ n, q.app _ ((F' ≫ top).app (op ⦋0⦌) (nerveEquiv.symm b)) = NFin.pt n ∧
      ∀ j : Fin n, ∃ (c : Q) (f : b ⟶ c), Y c ∧
        q.app _ ((F' ≫ top).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = (NFin.rho n j).edge ∧
        IsCoCartesianEdge q ((F ≫ top).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ∧
        IsCoCartesianEdge q ((F' ≫ top).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (h : AreNaturallyEquivalentOver q (nerveMap Y.ι ≫ F ≫ top) (nerveMap Y.ι ≫ F' ≫ top)) :
    AreNaturallyEquivalentOver q (F ≫ top) (F' ≫ top) := by
  have hp : IsCoCartesianFibration p := hq.isCoCartesianFibration.of_isPullback sq
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have h' : AreNaturallyEquivalentOver p (nerveMap Y.ι ≫ F) (nerveMap Y.ι ≫ F') :=
    .of_isPullback sq (by rw [Category.assoc, Category.assoc, hFF']) (by simpa using h)
  obtain ⟨η, h₀, h₁, hηp, hη⟩ := areNaturallyEquivalentOver_iff.1 h'
  obtain ⟨G, hG₀, hG₁, hGp, hGη⟩ := exists_transformation_of_isColimitOver hFF' hF h₀ h₁ hηp
  have hG₀' : ι₀ ≫ G ≫ top = F ≫ top := by rw [← hG₀, Category.assoc]
  have hG₁' : ι₁ ≫ G ≫ top = F' ≫ top := by rw [← hG₁, Category.assoc]
  have hGq : (G ≫ top) ≫ q = fst _ _ ≫ (F ≫ top) ≫ q := by
    rw [Category.assoc, Category.assoc, sq.w]
    exact congrArg (· ≫ nerveMap g) hGp
  -- the components in `Y`
  have hGY (b : Q) (hb : Y b) : IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (const (nerveEquiv.symm b)) (𝟙 Δ[1]) ≫ G ≫ top)) := by
    have hb' : (nerveMap Y.ι).app (op ⦋0⦌) (nerveEquiv.symm (⟨b, hb⟩ : Y.FullSubcategory)) =
      nerveEquiv.symm b := ComposableArrows.ext₀ rfl
    rw [← component_whiskerRight _ (G ≫ top) hb', reassoc_of% hGη, ← Category.assoc,
      SSet.yonedaEquiv_comp]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.isCoCartesianFibration.1 _
      ((isInvertibleEdge_iff_edge _).1 (IsInvertibleEdge.map (hη _) top))
  refine areNaturallyEquivalentOver_iff.2 ⟨G ≫ top, hG₀', hG₁', hGq, fun v ↦
    (isInvertibleEdge_iff_edge _).2
      (isInvertibleEdge_of_vertical hq.isCoCartesianFibration hGq v ?_)⟩
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
  by_cases hb : Y b
  · exact hGY b hb
  obtain ⟨n, hn, hpt⟩ := hpt b hb
  refine hq.isCoCartesianEdge_component (G ≫ top) (hG₁'.symm ▸ hn) fun j ↦ ?_
  obtain ⟨c, f, hc, hρ, hf, hf'⟩ := hpt j
  exact ⟨_, nerve.edgeMk f, hG₁'.symm ▸ hρ, hG₀'.symm ▸ hf, hG₁'.symm ▸ hf', hGY c hc⟩

end KanExtension

end InfinityCat
