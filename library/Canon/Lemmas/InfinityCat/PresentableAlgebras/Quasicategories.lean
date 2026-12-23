import Canon.InfinityCat.LeftModules
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Algebras and modules form quasicategories

Algebras, commutative algebras and left modules over a fixed algebra are full simplicial subsets
of quasicategories of lifts, hence quasicategories.

## Main results

* `InfinityCat.quasicategory_of_full_mono`: a full simplicial subset is a quasicategory.
* `InfinityCat.quasicategory_algebraObjects`, `InfinityCat.quasicategory_commutativeAlgebras`.
* `InfinityCat.exists_full_mono_leftModulesOver`, `InfinityCat.quasicategory_leftModulesOver`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A simplicial set included as a full simplicial subset of a quasicategory is a
quasicategory. -/
theorem quasicategory_of_full_mono {X Y : SSet.{u}} [Quasicategory X] (i : Y ⟶ X) [Mono i]
    (hfull : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d),
      (∀ v : ⦋0⦌ ⟶ d.unop, ∃ y, i.app _ y = X.map v.op x) → ∃ y, i.app d y = x) :
    Quasicategory Y := by
  have h : fullSubcomplex X {x | ∃ y, i.app _ y = x} = Subcomplex.range i := by
    refine le_antisymm (fun d x hx => hfull d x hx) ?_
    rintro d _ ⟨y, rfl⟩ v
    exact ⟨Y.map v.op y, NatTrans.naturality_apply i v.op y⟩
  have : Quasicategory (Subcomplex.range i : SSet.{u}) := h ▸ quasicategory_fullSubcomplex _
  exact quasicategory_of_iso (asIso (Subcomplex.toRange i)).symm

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}

/-- Algebras in an inner fibration over `N(Δᵒᵖ)` form a quasicategory. -/
theorem quasicategory_algebraObjects [InnerFibration p] :
    Quasicategory (algebraObjects p : SSet.{u}) :=
  have : Quasicategory (fibre ((ihom (NDelta.{u} 1)).map p)
      (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _)) : SSet.{u}) := inferInstance
  quasicategory_inf_fullSubcomplex _ _

/-- Commutative algebras in an inner fibration over pointed finite sets form a quasicategory. -/
theorem quasicategory_commutativeAlgebras {V : SSet.{u}} {q : V ⟶ NFin.{u}} [InnerFibration q] :
    Quasicategory (commutativeAlgebras q : SSet.{u}) :=
  have : Quasicategory (fibre ((ihom NFin.{u}).map q)
      (homVertexEquiv NFin.{u} NFin.{u} (𝟙 _)) : SSet.{u}) := inferInstance
  quasicategory_inf_fullSubcomplex _ _

/-- The left modules over an algebra are a full simplicial subset of the lifts of the algebra. -/
theorem exists_full_mono_leftModulesOver {M : SSet.{u}} (r : M ⟶ A)
    (a : (algebraObjects p) _⦋0⦌) :
    ∃ i : leftModulesOver p r a ⟶ (fibre ((ihom (NDelta.{u} 1)).map r) a.1 : SSet.{u}),
      Mono i ∧ ∀ (d : SimplexCategoryᵒᵖ)
        (x : (fibre ((ihom (NDelta.{u} 1)).map r) a.1 : SSet.{u}).obj d),
        (∀ v : ⦋0⦌ ⟶ d.unop, ∃ y, i.app _ y =
          (fibre ((ihom (NDelta.{u} 1)).map r) a.1 : SSet.{u}).map v.op x) →
          ∃ y, i.app d y = x := by
  have hrange : Subcomplex.range ((fibre (leftModulesToAlgebras p r) a).ι ≫ (leftModules p r).ι) ≤
      fibre ((ihom (NDelta.{u} 1)).map r) a.1 := range_le_fibre _ _ _ <| by
    rw [Category.assoc]
    refine ((congrArg ((fibre (leftModulesToAlgebras p r) a).ι ≫ ·)
      (Subcomplex.lift_ι _ (range_leftModules_le p r))).symm.trans ?_)
    rw [← leftModulesToAlgebras, ← Category.assoc, fibre_ι_comp]
    ext e x
    rfl
  let i := Subcomplex.lift _ hrange
  refine ⟨i, mono_of_mono_fac (Subcomplex.lift_ι _ _), fun d b hv => ?_⟩
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff a.1 _).1 b.2
  have hm : b.1 ∈ (leftModules p r).obj d := by
    refine ⟨(Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, ?_⟩, fun v => ?_⟩
    · refine Eq.trans ?_ (congrArg (fun φ => φ.app _ b.1)
        ((ihom (NDelta.{u} 1)).map_comp r p)).symm
      refine Eq.trans ?_ (congrArg (((ihom (NDelta.{u} 1)).map p).app _) hf)
      refine Eq.trans ?_ (NatTrans.naturality_apply ((ihom (NDelta.{u} 1)).map p) _ a.1).symm
      refine congrArg _ ?_
      obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.2.1
      exact ((congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => ((ihom (NDelta.{u} 1)).obj (NDelta.{u} 1)).map g.op
        (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _))) (Subsingleton.elim g (𝟙 _))).trans
          (Functor.map_id_apply _ _ _)).symm.trans hg
    · obtain ⟨y, hy⟩ := hv v
      exact Eq.mp (congrArg (· ∈ _) (congrArg Subtype.val hy))
        ((vertex_mem_fullSubcomplex_iff _).1 y.1.2.2)
  exact ⟨⟨⟨b.1, hm⟩, (Subcomplex.mem_ofSimplex_obj_iff a _).2 ⟨f, Subtype.ext hf⟩⟩, rfl⟩

/-- Left modules over an algebra form a quasicategory. -/
theorem quasicategory_leftModulesOver {M : SSet.{u}} (r : M ⟶ A) [InnerFibration r]
    (a : (algebraObjects p) _⦋0⦌) : Quasicategory (leftModulesOver p r a) := by
  obtain ⟨i, _, hi⟩ := exists_full_mono_leftModulesOver r a
  exact quasicategory_of_full_mono i hi

end InfinityCat
