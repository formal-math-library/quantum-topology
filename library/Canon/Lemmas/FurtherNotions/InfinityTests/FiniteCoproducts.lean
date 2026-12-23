import Canon.InfinityCat.FiniteCoproducts
import Canon.Lemmas.InfinityCat.FiniteColimitsNerve
import Canon.Lemmas.SSet.ColimitCoconeNerveCat

/-!
# Finite coproducts in the nerve of a category

The nerve of a category has finite coproducts exactly when the category has them, and the nerve
of a functor preserves finite coproducts exactly when the functor does.  The edges of a discrete
simplicial set are degenerate, so a cocone under a diagram indexed by it is a family of morphisms
from the images of its vertices, without further conditions.

* `InfinityCat.hasFiniteCoproducts_nerve_iff_limits`
* `InfinityCat.preservesFiniteCoproducts_nerveMap_iff_limits`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D'] {K : SSet.{max u v}}

/-- A map of nerves of categories carries the colimit cocones of the diagrams indexed by `K` to
colimit cocones exactly when it preserves the colimits indexed by `K`. -/
theorem forall_mapsToColimit_nerve_iff_preservesColimitsOfShape (F : nerve D ⟶ nerve D') :
    (∀ (p : K ⟶ nerve D) (c : (coconeSpace p) _⦋0⦌),
        SSet.IsColimitCocone c → MapsToColimit F c) ↔ PreservesColimitsOfShape K F := by
  constructor
  · intro H h x hh
    obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    have h1 := (mapsToColimit_iff F c).1
      (H _ c ((isColimitCocone_nerve_iff_infinityCat c).2 (by rwa [hc, hx])))
    rw [isColimitCocone_nerve_iff_infinityCat, coconeCylinder_coconeSpaceMap,
      coconeApex_coconeSpaceMap, hc, hx] at h1
    exact h1
  · intro H p c hc
    rw [mapsToColimit_iff, isColimitCocone_nerve_iff_infinityCat, coconeCylinder_coconeSpaceMap,
      coconeApex_coconeSpaceMap]
    exact H _ _ ((isColimitCocone_nerve_iff_infinityCat c).1 hc)

/-- Every edge of a simplicial set of dimension less than one is degenerate: a family of morphisms
from the images of its vertices to one object is compatible with its edges. -/
theorem homEquiv_map_comp_eq_of_hasDimensionLT_one [K.HasDimensionLT 1] (p : K ⟶ nerve D)
    {a : D} (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a) {k k' : K _⦋0⦌} (e : Edge k k') :
    nerve.homEquiv (e.map p) ≫ α k' = α k := by
  have he : e.edge ∈ K.degenerate 1 := K.degenerate_eq_univ_of_hasDimensionLT 1 1 le_rfl ▸
    Set.mem_univ e.edge
  simp only [degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at he
  obtain ⟨i, v, hv⟩ := he
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : v = k := by
    rw [← e.src_eq, ← hv]
    exact (δ_comp_σ_succ_apply (i := (0 : Fin 1)) v).symm
  obtain rfl : v = k' := by
    rw [← e.tgt_eq, ← hv]
    exact (δ_comp_σ_self_apply (i := (0 : Fin 1)) v).symm
  obtain rfl : e = Edge.id v := Edge.ext hv.symm
  rw [Edge.map_id]
  exact (congrArg (· ≫ α v) (nerve.homEquiv_id _)).trans (Category.id_comp _)

section Shape

variable (n : ℕ)

/-- The nerve of the copy of a finite discrete category is a discrete simplicial set. -/
theorem hasDimensionLT_one_nerve_shapeCopy_discrete :
    (nerve (shapeCopy.{v, max u v} (Discrete (Fin n)))).HasDimensionLT 1 := ⟨fun m hm ↦ by
  have := isThin_shapeCopy.{v, max u v} (Discrete (Fin n))
  refine Set.eq_univ_of_forall fun s ↦ ?_
  have : Epi ((⦋m⦌ : SimplexCategory).const ⦋0⦌ 0) := by
    rw [SimplexCategory.epi_iff_surjective]
    exact fun y ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
  rw [mem_degenerate_iff]
  refine ⟨0, hm, (⦋m⦌ : SimplexCategory).const ⦋0⦌ 0, inferInstance,
    nerveEquiv.symm (ComposableArrows.left s), nerve.ext_of_isThin (funext fun i ↦ ?_)⟩
  have f := (shapeCopyEquiv.{v, max u v} (Discrete (Fin n))).functor.map
    (s.map (homOfLE (Fin.zero_le i)))
  exact ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom f))⟩

/-- The nerve of the copy of a finite discrete category is a finite simplicial set. -/
theorem finite_nerve_shapeCopy_discrete :
    (nerve (shapeCopy.{v, max u v} (Discrete (Fin n)))).Finite := by
  have := isThin_shapeCopy.{v, max u v} (Discrete (Fin n))
  refine finite_nerve_of_rank (N := n) (fun x ↦ x.down.as.castSucc) ?_ ?_
  · exact fun x y h ↦ ULift.ext _ _ (Discrete.ext (Fin.castSucc_injective n h))
  · exact fun {x y} f ↦ (congrArg Fin.castSucc (Discrete.eq_of_hom
      ((shapeCopyEquiv.{v, max u v} (Discrete (Fin n))).functor.map f))).le

end Shape

/-- A coproduct in a category is the apex of a colimit cocone of the diagram of its summands in the
nerve. -/
theorem exists_isColimitCocone_of_isColimit_cofan [K.HasDimensionLT 1] (p : K ⟶ nerve D) {a : D}
    {α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a} (hα : IsColimit (Cofan.mk a α)) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c ∧ coconeApex c = nerveEquiv.symm a := by
  obtain ⟨h, hp, hx, hl⟩ :=
    exists_cocone_of_legs p a α (homEquiv_map_comp_eq_of_hasDimensionLT_one p α)
  obtain ⟨c, rfl, hc⟩ := exists_coconeCylinder_eq h (nerveEquiv.symm a) hp hx
  refine ⟨c, ?_, hc⟩
  rw [isColimitCocone_nerve_iff_infinityCat, hc]
  refine (isColimitCocone_nerve_iff_of_legs _ hp hx hl).2 fun b β _ ↦ ?_
  exact ⟨Cofan.IsColimit.desc hα β, fun k ↦ Cofan.IsColimit.fac hα β k, fun g hg ↦
    Cofan.IsColimit.hom_ext hα _ _ fun k ↦ (hg k).trans (Cofan.IsColimit.fac hα β k).symm⟩

/-- The nerve of a category has finite coproducts exactly when the category has them. -/
theorem hasFiniteCoproducts_nerve_iff_limits :
    HasFiniteCoproducts (nerve D) ↔ Limits.HasFiniteCoproducts D := by
  constructor
  · intro H
    refine ⟨fun n ↦ ?_⟩
    have := hasDimensionLT_one_nerve_shapeCopy_discrete.{v, u} n
    have := finite_nerve_shapeCopy_discrete.{v, u} n
    have h : HasColimitsOfShape (nerve (shapeCopy.{v, max u v} (Discrete (Fin n)))) (nerve D) :=
      fun p ↦ (exists_isColimitCocone_nerve_iff_exists_infinityCat p).1 (H _ p)
    have := hasColimitsOfShape_nerve_nerve_iff.1 h
    exact Limits.hasColimitsOfShape_of_equivalence
      (shapeCopyEquiv.{v, max u v} (Discrete (Fin n)))
  · intro _ K _ _ p
    have : _root_.Finite (K _⦋0⦌) := inferInstance
    obtain ⟨c, hc, -⟩ := exists_isColimitCocone_of_isColimit_cofan p
      (coproductIsCoproduct fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k))
    exact ⟨c, hc⟩

/-- The nerve of a functor preserves finite coproducts exactly when the functor does: the legs of
a coproduct are carried to the legs of a coproduct. -/
theorem preservesFiniteCoproducts_nerveMap_iff_limits (G : D ⥤ D') :
    PreservesFiniteCoproducts (nerveMap G) ↔ Limits.PreservesFiniteCoproducts G := by
  constructor
  · intro H
    refine ⟨fun n ↦ ?_⟩
    have := hasDimensionLT_one_nerve_shapeCopy_discrete.{v, u} n
    have := finite_nerve_shapeCopy_discrete.{v, u} n
    have := (preservesColimitsOfShape_nerve_nerveMap_iff G).1
      ((forall_mapsToColimit_nerve_iff_preservesColimitsOfShape (nerveMap G)).1
        (H (nerve (shapeCopy.{v, max u v} (Discrete (Fin n))))))
    exact preservesColimitsOfShape_of_equiv
      (shapeCopyEquiv.{v, max u v} (Discrete (Fin n))) G
  · intro _ K _ _
    have : _root_.Finite (K _⦋0⦌) := inferInstance
    refine (forall_mapsToColimit_nerve_iff_preservesColimitsOfShape (nerveMap G)).2
      (preservesColimitsOfShape_nerveMap_of_legs G fun p a α hα hu b β hβ ↦ ?_)
    let c : Cofan fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k) := Cofan.mk a α
    have hu' (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b) :
        ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k :=
      hu b β (homEquiv_map_comp_eq_of_hasDimensionLT_one p β)
    have hc : IsColimit c := Cofan.IsColimit.mk c (fun s ↦ (hu' s.pt s.inj).choose)
      (fun s k ↦ (hu' s.pt s.inj).choose_spec.1 k)
      (fun s m hm ↦ (hu' s.pt s.inj).choose_spec.2 m hm)
    have hc' := isColimitCofanMkObjOfIsColimit G _ α hc
    exact ⟨Cofan.IsColimit.desc hc' β, fun k ↦ Cofan.IsColimit.fac hc' β k, fun g hg ↦
      Cofan.IsColimit.hom_ext hc' _ _ fun k ↦
        (hg k).trans (Cofan.IsColimit.fac hc' β k).symm⟩

end InfinityCat
