import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ZeroLift

/-!
# The two families of arrows of left modules in a module

A left module in a module has a value and two coCartesian arrows at every interval.  A map into
the left modules is given by these with its set and its object of the algebra, and determined by
them.

## Main results

* `InfinityCat.leftModuleFamily.objectArrows_sides`, `leftModuleFamily.algebraArrows_sides`
* `InfinityCat.leftModuleFamily.exists_lift_arrows`, `leftModuleFamily.hom_ext_arrows`
* `InfinityCat.leftModuleFamily.isCoCartesianEdge_value_lastVertex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- The sides of the arrows to the algebra. -/
theorem algebraArrows_sides :
    algebraArrows q s r A ≫ arrowEnd V 0 = value q s r A ≫ r ∧
      algebraArrows q s r A ≫ arrowEnd V 1 = fst _ _ ≫ algebraFamily q A ∧
      algebraArrows q s r A ≫ (ihom (Δ[1] : SSet.{u})).map q =
        (NDelta.{u} 1 ◁ toBase q s r A) ≫ nervePairArrow (MarkedFin.keepSteps ()) := by
  refine ⟨SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      (evaluation_edges_app A z).1.1,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => (evaluation_edges_app A z).1.2.2,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => (evaluation_edges_app A z).1.2.1⟩

/-- The sides of the arrows to the objects of `V`. -/
theorem objectArrows_sides :
    objectArrows q s r A ≫ arrowEnd V 0 = value q s r A ≫ r ∧
      objectArrows q s r A ≫ arrowEnd V 1 = snd _ _ ≫ toAlgebra q s r A ∧
      objectArrows q s r A ≫ (ihom (Δ[1] : SSet.{u})).map q =
        (NDelta.{u} 1 ◁ toBase q s r A) ≫ nervePairArrow (MarkedFin.forgetSteps ()) := by
  refine ⟨SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      (evaluation_edges_app A z).2.1,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => (evaluation_edges_app A z).2.2,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  have h := congrArg (fun φ : NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ _ => φ.app d z)
    (evaluation_edges (q := q) (s := s) (r := r) (A := A))
  exact (congrArg (fun y => y.2.2.1) h :)

/-- The arrows to the algebra are coCartesian. -/
theorem range_algebraArrows_le :
    Subcomplex.range (algebraArrows q s r A) ≤ coCartesianArrows q := by
  rintro d _ ⟨z, rfl⟩
  exact ((uncurry (leftModuleData.edges q s r A)).app d (z.1, z.2.1)).1.2

/-- The arrows to the objects of `V` are coCartesian. -/
theorem range_objectArrows_le :
    Subcomplex.range (objectArrows q s r A) ≤ coCartesianArrows q := by
  rintro d _ ⟨z, rfl⟩
  exact ((uncurry (leftModuleData.edges q s r A)).app d (z.1, z.2.1)).2.2

variable (q s r) in
/-- The arrows to the algebra, as coCartesian arrows. -/
noncomputable abbrev algebraEdges :
    NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ (coCartesianArrows q : SSet.{u}) :=
  Subcomplex.lift (algebraArrows q s r A) (range_algebraArrows_le A)

variable (q s r) in
/-- The arrows to the objects of `V`, as coCartesian arrows. -/
noncomputable abbrev objectEdges :
    NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ (coCartesianArrows q : SSet.{u}) :=
  Subcomplex.lift (objectArrows q s r A) (range_objectArrows_le A)

variable {K : SSet.{u}}

/-- A map into the left modules from its values and its two families of arrows. -/
theorem exists_lift_arrows (hM : IsCommutativeModule q s r) (g : K ⟶ NMarked.{u} Unit) (c : K ⟶ V)
    (G : NDelta.{u} 1 ⊗ K ⟶ M) (e₁ e₂ : NDelta.{u} 1 ⊗ K ⟶ (coCartesianArrows q : SSet.{u}))
    (hc : c ≫ q = g ≫ NMarked.collapse)
    (hG : G ≫ s = (NDelta.{u} 1 ◁ g) ≫ uncurry (NMarked.addSteps ()))
    (h₀ : e₁ ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 = G ≫ r)
    (h₁ : e₁ ≫ (coCartesianArrows q).ι ≫ arrowEnd V 1 = fst _ _ ≫ algebraFamily q A)
    (hq₁ : e₁ ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
      (NDelta.{u} 1 ◁ g) ≫ nervePairArrow (MarkedFin.keepSteps ()))
    (h₀' : e₂ ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 = G ≫ r)
    (h₁' : e₂ ≫ (coCartesianArrows q).ι ≫ arrowEnd V 1 = snd _ _ ≫ c)
    (hq₂ : e₂ ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
      (NDelta.{u} 1 ◁ g) ≫ nervePairArrow (MarkedFin.forgetSteps ()))
    (hcart : ∀ (k : K _⦋0⦌) e, NDelta.IsLastVertexEdge e →
      IsCoCartesianEdge s (G.app _ (e, K.σ 0 k))) :
    ∃ h : K ⟶ leftModuleFamily q s r A, h ≫ toBase q s r A = g ∧ h ≫ toAlgebra q s r A = c ∧
      (NDelta.{u} 1 ◁ h) ≫ value q s r A = G ∧
      (NDelta.{u} 1 ◁ h) ≫ algebraEdges q s r A = e₁ ∧
      (NDelta.{u} 1 ◁ h) ≫ objectEdges q s r A = e₂ := by
  obtain ⟨h, hb, ha, he⟩ := exists_lift (A := A) hM.isWeakEnrichment g c G e₁ e₂ hc hG
    (by rw [edgeSides, comp_lift, comp_lift, comp_lift, comp_lift, h₀, h₁, hq₁]; rfl)
    (by rw [edgeSides, comp_lift, comp_lift, comp_lift, comp_lift, h₀', h₁', hq₂]; rfl) hcart
  refine ⟨h, hb, ha, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) he).trans (lift_fst _ _))
  · rw [← cancel_mono (coCartesianArrows q).ι, Category.assoc, Subcomplex.lift_ι,
      reassoc_of% he, lift_snd_assoc, Category.assoc, tensorHom_fst, lift_fst_assoc]
  · rw [← cancel_mono (coCartesianArrows q).ι, Category.assoc, Subcomplex.lift_ι,
      reassoc_of% he, lift_snd_assoc, Category.assoc, tensorHom_snd]
    simp

/-- Maps into the left modules with the same set, object of `V`, values and arrows are equal. -/
theorem hom_ext_arrows {h h' : K ⟶ leftModuleFamily q s r A}
    (hb : h ≫ toBase q s r A = h' ≫ toBase q s r A)
    (ha : h ≫ toAlgebra q s r A = h' ≫ toAlgebra q s r A)
    (hv : (NDelta.{u} 1 ◁ h) ≫ value q s r A = (NDelta.{u} 1 ◁ h') ≫ value q s r A)
    (h₁ : (NDelta.{u} 1 ◁ h) ≫ algebraEdges q s r A = (NDelta.{u} 1 ◁ h') ≫ algebraEdges q s r A)
    (h₂ : (NDelta.{u} 1 ◁ h) ≫ objectEdges q s r A = (NDelta.{u} 1 ◁ h') ≫ objectEdges q s r A) :
    h = h' := by
  have h₁' := h₁ =≫ (coCartesianArrows q).ι
  have h₂' := h₂ =≫ (coCartesianArrows q).ι
  simp only [Category.assoc, Subcomplex.lift_ι] at h₁' h₂'
  refine hom_ext hb ha (CartesianMonoidalCategory.hom_ext _ _ ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))
  · simpa only [Category.assoc] using hv
  · simpa only [Category.assoc] using h₁'
  · simpa only [Category.assoc] using h₂'

/-- The values of a left module send the inclusions of intervals that keep the last vertex to
coCartesian edges. -/
theorem isCoCartesianEdge_value_lastVertex (x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌)
    (e : (NDelta.{u} 1) _⦋1⦌) (he : NDelta.IsLastVertexEdge e) :
    IsCoCartesianEdge s
      ((value q s r A).app _ (e, (leftModuleFamily q s r A : SSet.{u}).σ 0 x)) := by
  refine (congrArg (IsCoCartesianEdge s) ?_).mp (((mem_leftModuleVertices_iff A x.1).1 x.2).2 e he)
  rw [← σ_naturality_apply]
  rfl

end leftModuleFamily

end InfinityCat
