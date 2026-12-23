import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The fundamental groupoid of a disjoint union

A path in a disjoint union of spaces stays in one of them. So the fundamental groupoid of the
disjoint union is the disjoint union of the fundamental groupoids.

* `FundamentalGroupoid.ofSigma`: the functor from the disjoint union of the fundamental groupoids,
  which is full and faithful.
* `FundamentalGroupoid.toSigma`: its inverse.
-/

open CategoryTheory

namespace FundamentalGroupoid

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- The map that is the identity on one space of a disjoint union and constant on the others. -/
private noncomputable def retract (i : ι) (x : X i) : C(Σ j, X j, X i) := by
  classical
  exact {
    toFun := fun p => if h : p.1 = i then h ▸ p.2 else x
    continuous_toFun := by
      refine continuous_sigma fun j => ?_
      by_cases h : j = i
      · subst h
        simpa using continuous_id'
      · simpa [h] using continuous_const }

private theorem retract_mk (i : ι) (x y : X i) : retract i x ⟨i, y⟩ = y := by
  simp [retract]

private theorem mk_retract (i : ι) (x : X i) {p : Σ j, X j} (h : p.1 = i) :
    (⟨i, retract i x p⟩ : Σ j, X j) = p := by
  obtain ⟨j, y⟩ := p
  obtain rfl : j = i := h
  rw [retract_mk]

/-- A path in a disjoint union stays in one of the spaces. -/
private theorem fst_path {p q : Σ j, X j} (γ : Path p q) (t : unitInterval) : (γ t).1 = p.1 := by
  have h : IsLocallyConstant fun p : Σ j, X j => p.1 := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun i => ?_
    have : (fun p : Σ j, X j => p.1) ⁻¹' {i} = Set.range (Sigma.mk i) := by
      ext ⟨j, x⟩
      constructor
      · rintro rfl
        exact ⟨x, rfl⟩
      · rintro ⟨y, hy⟩
        exact (congrArg Sigma.fst hy).symm
    exact this ▸ isOpen_range_sigmaMk
  have h' := (h.comp_continuous γ.continuous).apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ t) (Set.mem_univ 0)
  simpa using h'

/-- The inclusion of one space in a disjoint union. -/
private def inclusion (i : ι) : C(X i, Σ j, X j) :=
  ⟨Sigma.mk i, continuous_sigmaMk⟩

private theorem faithful_inclusion (i : ι) : (map (inclusion (X := X) i)).Faithful := by
  refine ⟨fun {x y} f g h => ?_⟩
  have hr : (retract i x.as).comp (inclusion i) = .id (X i) :=
    ContinuousMap.ext fun y => retract_mk i x.as y
  have : (map (inclusion (X := X) i) ⋙ map (retract i x.as)).Faithful := by
    rw [← FundamentalGroupoid.map_comp, hr, FundamentalGroupoid.map_id]
    infer_instance
  exact this.map_injective (congrArg (map (retract i x.as)).map h)

private theorem full_inclusion (i : ι) : (map (inclusion (X := X) i)).Full := by
  refine ⟨fun {x y} f => ?_⟩
  obtain ⟨γ⟩ := f
  exact ⟨Path.Homotopic.Quotient.mk ((γ.map (retract i x.as).continuous).cast
    (retract_mk i x.as x.as).symm (retract_mk i x.as y.as).symm),
    congrArg (Quotient.mk _) (Path.ext (funext fun t => mk_retract i x.as (fst_path γ t)))⟩

/-- The functor from the disjoint union of the fundamental groupoids to the fundamental groupoid of
the disjoint union. -/
noncomputable def ofSigma : (Σ i, FundamentalGroupoid (X i)) ⥤ FundamentalGroupoid (Σ i, X i) :=
  Sigma.desc fun i => map ⟨Sigma.mk i, continuous_sigmaMk⟩

instance : (ofSigma (X := X)).Faithful where
  map_injective {p q} f g h := by
    cases f with
    | mk f =>
      cases g with
      | mk g => exact congrArg _ ((faithful_inclusion _).map_injective h)

instance : (ofSigma (X := X)).Full where
  map_surjective {p q} f := by
    obtain ⟨i, x⟩ := p
    obtain ⟨j, y⟩ := q
    obtain rfl : j = i := by
      obtain ⟨γ⟩ := f
      have h := fst_path γ 1
      rw [γ.target] at h
      exact h
    obtain ⟨f, rfl⟩ := (full_inclusion j).map_surjective f
    exact ⟨Sigma.SigmaHom.mk f, rfl⟩

/-- The space that contains a point of a disjoint union, and the point in it. -/
private abbrev split (p : FundamentalGroupoid (Σ i, X i)) : Σ i, FundamentalGroupoid (X i) :=
  ⟨p.as.1, ⟨p.as.2⟩⟩

/-- A path in a disjoint union as a path in the space in which it runs. -/
private noncomputable def lift {p q : FundamentalGroupoid (Σ i, X i)} (f : p ⟶ q) :
    split p ⟶ split q :=
  Functor.preimage (X := split p) (Y := split q) ofSigma f

private theorem ofSigma_map_lift {p q : FundamentalGroupoid (Σ i, X i)} (f : p ⟶ q) :
    ofSigma.map (lift f) = f :=
  Functor.map_preimage (X := split p) (Y := split q) ofSigma f

/-- The functor from the fundamental groupoid of a disjoint union to the disjoint union of the
fundamental groupoids: a path is seen as a path in the space in which it runs. -/
noncomputable def toSigma : FundamentalGroupoid (Σ i, X i) ⥤ Σ i, FundamentalGroupoid (X i) where
  obj p := ⟨p.as.1, ⟨p.as.2⟩⟩
  map f := lift f
  map_id p := ofSigma.map_injective ((ofSigma_map_lift (𝟙 p)).trans (ofSigma.map_id (split p)).symm)
  map_comp f g := ofSigma.map_injective ((ofSigma_map_lift (f ≫ g)).trans
    ((ofSigma.map_comp (lift f) (lift g)).trans
      (congrArg₂ (· ≫ ·) (ofSigma_map_lift f) (ofSigma_map_lift g))).symm)

/-- A path in one of the spaces, seen as a path in the disjoint union, is sent back to itself. -/
theorem toSigma_map_mk {i : ι} {x y : FundamentalGroupoid (X i)} (f : x ⟶ y) :
    toSigma.map (X := ⟨⟨i, x.as⟩⟩) (Y := ⟨⟨i, y.as⟩⟩)
      ((map ⟨Sigma.mk i, continuous_sigmaMk⟩).map f) = Sigma.SigmaHom.mk f :=
  ofSigma.map_injective (ofSigma_map_lift _)

/-- A functor on the fundamental groupoid of a disjoint union that is given by functors `G i` on the
fundamental groupoids of the spaces has the value of `G i` on a path in the space `i`. -/
theorem toSigma_comp_desc_map {D : Type*} [Category* D] (G : ∀ i, FundamentalGroupoid (X i) ⥤ D)
    {i : ι} {x y : FundamentalGroupoid (X i)} (f : x ⟶ y) :
    (toSigma ⋙ Sigma.desc G).map (X := ⟨⟨i, x.as⟩⟩) (Y := ⟨⟨i, y.as⟩⟩)
      ((map ⟨Sigma.mk i, continuous_sigmaMk⟩).map f) = (G i).map f :=
  congrArg (Sigma.desc G).map (toSigma_map_mk f)

end FundamentalGroupoid
