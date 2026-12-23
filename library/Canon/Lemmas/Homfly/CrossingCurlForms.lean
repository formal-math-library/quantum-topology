/-
Linear forms on the skein of the crossing and curl relations.
-/
import Canon.Homfly.CrossingCurlSkein
import Canon.Lemmas.Homfly.EmptyPart

/-!
# Maps out of the skein of the crossing and curl relations

## Main results

* `Homfly.CrossingCurlSkein.induction_mk`: the classes of links span.
* `Homfly.CrossingCurlSkein.toClosedSkein`: the map onto `Homfly.ClosedSkein`, and its kernel.
* `Homfly.CrossingCurlSkein.emptyCoefficient`: the coefficient of the empty link.
-/

noncomputable section

namespace Homfly.CrossingCurlSkein

open Set

variable {R : Type*} [CommRing R] {F : Set ℂ} {x v : Rˣ} {z : R}

variable (F x v z) in
/-- The projection of the formal combinations of isotopy classes onto the skein. -/
def proj : (Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) →₀ R) →ₗ[R]
    CrossingCurlSkein F x v z :=
  Submodule.mkQ _

/-- Every element is the image of a formal combination. -/
theorem proj_surjective : Function.Surjective (proj F x v z) :=
  Submodule.mkQ_surjective _

/-- A combination goes to zero exactly when it lies in the span of the relators. -/
theorem proj_eq_zero_iff {w : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) →₀ R} :
    proj F x v z w = 0 ↔
      w ∈ Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z) :=
  Submodule.Quotient.mk_eq_zero _

/-- The image of one class with a coefficient. -/
theorem proj_single (L : ClosedLink F) (c : R) :
    proj F x v z (Finsupp.single (Quot.mk _ L) c) = c • mk x v z L := by
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one]
  rfl

/-- The classes of framed links span. -/
theorem induction_mk {p : CrossingCurlSkein F x v z → Prop}
    (a : CrossingCurlSkein F x v z) (zero : p 0) (add : ∀ a b, p a → p b → p (a + b))
    (smul : ∀ (r : R) D, p (r • mk x v z D)) : p a := by
  obtain ⟨u, rfl⟩ := proj_surjective a
  induction u using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | single q c =>
    induction q using Quot.ind with
    | mk D => rw [proj_single]; exact smul c D

/-- Two links in one isotopy class have one class in the skein. -/
theorem mk_congr {D E : ClosedLink F}
    (h : Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) D = Quot.mk _ E) :
    mk x v z D = mk x v z E := by
  rw [mk, mk, h]

variable (F x v z)

/-- The map onto the skein in which the relations of the circles are imposed as well. -/
def toClosedSkein : CrossingCurlSkein F x v z →ₗ[R] ClosedSkein F x v z :=
  Submodule.mapQ _ _ LinearMap.id (Submodule.span_mono subset_union_left)

/-- A class goes to the class of the same link. -/
theorem toClosedSkein_mk (L : ClosedLink F) :
    toClosedSkein F x v z (mk x v z L) = ClosedSkein.mk x v z L :=
  rfl

/-- The map onto the closed skein is surjective. -/
theorem toClosedSkein_surjective : Function.Surjective (toClosedSkein F x v z) := fun a => by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ a
  exact ⟨Submodule.Quotient.mk u, rfl⟩

/-- Its kernel is spanned by the relations of the circles. -/
theorem ker_toClosedSkein : LinearMap.ker (toClosedSkein F x v z) = Submodule.span R
    {a | ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T T' : ClosedLink F),
      IsChartIn (thickening F) φ ∧ ShowsPicture φ ∅ T ∧ ShowsPicture φ trivialCircle T' ∧
      AgreeOff φ T T' ∧ a = ((↑v⁻¹ : R) - v) • mk x v z T - z • mk x v z T'} := by
  refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨u, rfl⟩ := proj_surjective a
    have hu : u ∈ Submodule.span R
        (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪ circleRelators F v z) :=
      (Submodule.Quotient.mk_eq_zero _).1 ha
    refine Submodule.mem_comap.1
      ((Submodule.span_le (p := Submodule.comap (proj F x v z) (Submodule.span R _))).2 ?_ hu)
    rintro w (hw | ⟨φ, T, T', h₁, h₂, h₃, h₄, rfl⟩)
    · rw [SetLike.mem_coe, Submodule.mem_comap,
        proj_eq_zero_iff.2 (Submodule.subset_span hw)]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span
        ⟨φ, T, T', h₁, h₂, h₃, h₄, by rw [map_sub, proj_single, proj_single]⟩
  · rintro _ ⟨φ, T, T', h₁, h₂, h₃, h₄, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← proj_single, ← proj_single, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span (Or.inr ⟨φ, T, T', h₁, h₂, h₃, h₄, rfl⟩))

/-- The coefficient of the link without points, well defined as each picture of the two relations
has points. -/
def emptyCoefficient : CrossingCurlSkein F x v z →ₗ[R] R :=
  Submodule.liftQ _ (Finsupp.linearCombination R (emptyIndicator R _))
    (Submodule.span_le.2 fun _ hw =>
      LinearMap.mem_ker.2 (linearCombination_emptyIndicator_skeinRelators hw))

open Classical in
/-- The coefficient is `1` on the empty link and `0` on the others. -/
theorem emptyCoefficient_mk (L : ClosedLink F) :
    emptyCoefficient F x v z (mk x v z L) = if L.1.points = ∅ then 1 else 0 :=
  (Finsupp.linearCombination_single R 1 _).trans (one_smul R _)

end Homfly.CrossingCurlSkein
