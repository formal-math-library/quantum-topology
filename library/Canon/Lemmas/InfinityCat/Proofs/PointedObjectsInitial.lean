import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Under
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.FurtherNotions.ModuleUnit.Unique
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration

/-!
# Pointed objects seen on an initial object

The pointed objects of a symmetric monoidal infinity-category are the cones under an empty tensor
product.  A left fibration is determined by an initial object, so every left fibration with an
initial object over an empty tensor product gives the pointed objects.

## Main results

* `InfinityCat.exists_isStronglyInitial_conesFrom`
* `InfinityCat.isPointedObjects_of_isStronglyInitial`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- The degenerate edge is an initial object of the cones under a vertex. -/
theorem exists_isStronglyInitial_conesFrom [Quasicategory X] (z : X _⦋0⦌) :
    ∃ a : (conesFrom z : SSet.{u}) _⦋0⦌, (conesTail z).app _ a = z ∧ IsStronglyInitial a := by
  let D : Type u := ULift.{u} (Discrete PUnit.{1})
  let : Category.{0} D := uliftCategory _
  have (n : ℕ) : Subsingleton (ComposableArrows D n) :=
    ⟨fun F G => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
      fun _ _ _ => Subsingleton.elim (α := _ ⟶ (_ : Discrete PUnit.{1})) _ _⟩
  let s : (nerve D) _⦋0⦌ := ComposableArrows.mk₀ (ULift.up ⟨⟨⟩⟩ : D)
  have ht : IsTerminal (nerve D) := IsTerminal.ofUniqueHom (fun _ => const s) fun A f => by
    ext ⟨n⟩ a
    exact Subsingleton.elim (α := ComposableArrows D n.len) _ _
  let q : X ⟶ nerve D := const s
  have hq : InnerFibration q := (quasicategory_iff_of_isTerminal q ht).1 inferInstance
  let w : (decalage X) _⦋0⦌ := X.σ 0 z
  have hz : w ∈ (conesFrom z).obj _ := by
    refine (map_map_op_apply X (apexHom 0) (SimplexCategory.σ 0) (χ := 𝟙 _) ?_ z).trans ?_
    · exact Subsingleton.elim _ _
    · exact Functor.map_id_apply X _ z
  have hs : fibre (conesTail z ≫ q) s = ⊤ := top_le_iff.1 fun d x _ =>
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const d.unop ⦋0⦌ 0,
      (SSet.yonedaEquiv (n := d.unop)).symm.injective (ht.hom_ext _ _)⟩
  have : IsIso (fibre (conesTail z ≫ q) s).ι := by rw [hs]; infer_instance
  let a : (fibre (conesTail z ≫ q) s : SSet.{u}) _⦋0⦌ := ⟨⟨w, hz⟩, hs.ge _ trivial⟩
  have h := isStronglyInitial_fibre_conesTail (q := q) (z := z) (s := s)
    (fun _ => inferInstanceAs (Subsingleton (_ ⟶ (_ : Discrete PUnit.{1})))) a
    (isCoCartesianEdge_of_isEquivalenceEdge hq (isEquivalenceEdge_σ z))
  refine ⟨_, ?_, (isStronglyInitial_app_iff_of_isIso (fibre (conesTail z ≫ q) s).ι a).2 h⟩
  exact δ_comp_σ_self_apply (i := (0 : Fin 1)) z

/-- A left fibration keeps coCartesian edges, seen over a coCartesian fibration to a nerve. -/
theorem isCoCartesianEdge_app_of_leftFibrations {D : Type u} [Category.{0} D] {q : X ⟶ nerve D}
    (hq : IsCoCartesianFibration q) {U : Y ⟶ X} (hU : leftFibrations U) (e : Y _⦋1⦌)
    (he : IsCoCartesianEdge (U ≫ q) e) : IsCoCartesianEdge q (U.app _ e) := by
  obtain ⟨g, hg₁, hg, hgc⟩ := hq.2 (U.app _ (Y.δ 1 e)) ((U ≫ q).app _ e)
    (δ_naturality_apply (U ≫ q) 1 e).symm
  obtain ⟨e', he'₁, he', he'c⟩ := hU.isCoCartesianFibration.2 _ g hg₁
  exact isCoCartesianEdge_app_of_exists U (hU.isCoCartesianFibration.comp hq).1 hq.1 he he'₁
    ((congrArg (fun y => q.app _ y) he').trans hg) (he'c.comp (he' ▸ hgc)) (he'.symm ▸ hgc)

/-- **Pointed objects seen on an initial object.**  A left fibration to a symmetric monoidal
infinity-category with an initial object over an empty tensor product is the symmetric monoidal
infinity-category of pointed objects. -/
theorem isPointedObjects_of_isStronglyInitial {q : X ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q]
    {U : Y ⟶ X} (hU : leftFibrations U) {i : Y _⦋0⦌} (hi : IsStronglyInitial i)
    (h : q.app _ (U.app _ i) = NFin.pt 0) : IsPointedObjects q (U ≫ q) U := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : InnerFibration q := hq.1.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  let z := U.app _ i
  obtain ⟨hs, hc, hl, hlc, e, x, hqe, hec, hex, hx⟩ := isPointedObjects_conesTail (q := q) h
  have hp : leftFibrations (conesTail z) := by
    rintro _ _ _ ⟨i, hi⟩
    exact ⟨fun {a b} sq => have ⟨l, h₁, h₂⟩ := exists_lift_conesFrom z _ i hi a b sq.w
      ⟨⟨⟨l, h₁, h₂⟩⟩⟩⟩
  obtain ⟨a, ha, hai⟩ := exists_isStronglyInitial_conesFrom z
  obtain ⟨f, hf⟩ := (SatakeTheory.ClassifiedFibration.exists_isEquivalenceOver_iff hp hU hai).2
    ⟨i, ha.symm, hi⟩
  have hUq := hU.isCoCartesianFibration.comp hq.1
  have := hUq.1
  have := hs.1.1
  have hf' : IsEquivalenceOver (conesTail z ≫ q) (U ≫ q) f := hf.comp_base
  refine ⟨hs.of_isEquivalenceOver hUq hf', ⟨rfl, isCoCartesianEdge_app_of_leftFibrations hq.1 hU⟩,
    hU.isCoCartesianFibration, hU.isCoCartesianEdge, f.app _ e, (fibreMap f hf'.1 _).app _ x,
    (congrArg (fun φ => φ.app _ e) hf'.1).trans hqe, (hU.isCoCartesianEdge _).comp ?_,
    (δ_naturality_apply f 0 e).symm.trans (congrArg (fun y => f.app _ y) hex),
    (hf'.isEquivalence_fibreMap _).isStronglyInitial_app hx⟩
  exact (congrArg (fun φ => φ.app _ e) hf.1).symm ▸ hc.2 e hec

end InfinityCat
