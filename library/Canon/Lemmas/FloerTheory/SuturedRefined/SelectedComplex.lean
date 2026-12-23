/-
Complexes cut down to sets of basis vectors that the differential does not leave.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangular.Matching
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology

/-!
# Selected parts of triangular chain maps

An endomorphism of a free module has a part on a set of basis vectors, and so has a map between
two such modules.  When the sets are closed for the entries of the differentials, the part of a
chain map is again a chain map.  If the map is triangular along a correspondence of the bases
that respects the sets, then so is its part, and the parts of the two complexes have the same
homology, whatever the entries of the map between the chosen vectors and the others.

## Main definitions

* `FarFloer.Sutured.IsClosedUnder d S`: no entry of `d` leaves or enters `S`.
* `FarFloer.Sutured.restrictMap S S' f`: the part of a map on the two sets.

## Main results

* `FarFloer.Sutured.nonempty_equiv_restrict_of_triangular`: units along a bijection.
-/

open Finsupp

noncomputable section

namespace FarFloer.Sutured

variable {R : Type*} [CommRing R] {X Y Z : Type*}

/-- No entry of the endomorphism joins a basis vector in the set to one outside. -/
def IsClosedUnder (d : (X →₀ R) →ₗ[R] (X →₀ R)) (S : Set X) : Prop :=
  ∀ x y, d (single x 1) y ≠ 0 → (x ∈ S ↔ y ∈ S)

/-- The part of a map between the vectors of the two sets. -/
def restrictMap (S : Set X) (S' : Set Y) (f : (X →₀ R) →ₗ[R] (Y →₀ R)) :
    (↥S →₀ R) →ₗ[R] (↥S' →₀ R) :=
  lcomapDomain Subtype.val Subtype.val_injective ∘ₗ f ∘ₗ lmapDomain R R Subtype.val

/-- The entries of the part are those of the map. -/
theorem restrictMap_single {S : Set X} {S' : Set Y} (f : (X →₀ R) →ₗ[R] (Y →₀ R)) (x : ↥S)
    (a : R) (y : ↥S') : restrictMap S S' f (single x a) y = f (single x.1 a) y.1 := by
  simp [restrictMap]

/-- A coefficient of an image is the sum of the entries weighted by the coefficients. -/
theorem map_apply_eq_sum (g : (Y →₀ R) →ₗ[R] (Z →₀ R)) (v : Y →₀ R) (z : Z) :
    g v z = v.sum fun y a => a * g (single y 1) z := by
  conv_lhs => rw [← v.sum_single]
  simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The part of a composite is that of the parts when no path of non-zero entries between chosen
vectors passes through one that is not chosen. -/
theorem restrictMap_comp {S : Set X} {S' : Set Y} {S'' : Set Z} (f : (X →₀ R) →ₗ[R] (Y →₀ R))
    (g : (Y →₀ R) →ₗ[R] (Z →₀ R))
    (h : ∀ x ∈ S, ∀ y, ∀ z ∈ S'', f (single x 1) y ≠ 0 → g (single y 1) z ≠ 0 → y ∈ S') :
    restrictMap S S'' (g ∘ₗ f) = restrictMap S' S'' g ∘ₗ restrictMap S S' f := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply, restrictMap_single]
  rw [map_apply_eq_sum g, map_apply_eq_sum (restrictMap S' S'' g)]
  simp only [restrictMap_single, Finsupp.sum]
  set v := f (single x.1 1) with hv
  refine Finset.sum_bij_ne_zero (fun y _ hy => (⟨y, h x.1 x.2 y z.1 z.2
    (fun h0 => hy (by rw [hv, h0, zero_mul])) fun h0 => hy (by rw [h0, mul_zero])⟩ : ↥S'))
    (fun y hy _ => by simpa [restrictMap_single, hv] using hy)
    (fun _ _ _ _ _ _ hab => congrArg Subtype.val hab) (fun y hy hne => ?_) fun y _ _ => ?_
  · refine ⟨y.1, by simpa [restrictMap_single, hv] using hy, ?_, rfl⟩
    simpa [restrictMap_single, hv] using hne
  · simp [hv]

variable {d : (X →₀ R) →ₗ[R] (X →₀ R)} {d' : (Y →₀ R) →ₗ[R] (Y →₀ R)}
  {f : (X →₀ R) →ₗ[R] (Y →₀ R)} {S : Set X} {S' : Set Y}

/-- The part of a chain map on sets closed under the differentials is a chain map. -/
theorem restrictMap_comm (hS : IsClosedUnder d S) (hS' : IsClosedUnder d' S')
    (hf : f ∘ₗ d = d' ∘ₗ f) :
    restrictMap S S' f ∘ₗ restrictMap S S d = restrictMap S' S' d' ∘ₗ restrictMap S S' f := by
  rw [← restrictMap_comp d f fun x hx y _ _ hy _ => (hS x y hy).1 hx,
    ← restrictMap_comp f d' fun _ _ y z hz _ hy => (hS' y z hy).2 hz, hf]

/-- **A triangular chain map on selected parts.**  A chain map with units along a bijection of
the bases and no cycle among the other entries gives the homology of the parts on closed sets
that correspond under the bijection. -/
theorem nonempty_equiv_restrict_of_triangular [Finite X] (hf : f ∘ₗ d = d' ∘ₗ f) (e : X ≃ Y)
    (unit : ∀ x, IsUnit (f (single x 1) (e x)))
    (acyclic : ∀ x, ¬ Relation.TransGen (fun x y => x ≠ y ∧ f (single x 1) (e y) ≠ 0) x x)
    (hS : IsClosedUnder d S) (hS' : IsClosedUnder d' S') (he : ∀ x, x ∈ S ↔ e x ∈ S') :
    Nonempty (CyclesModBoundaries (restrictMap S S d) ≃ₗ[R]
      CyclesModBoundaries (restrictMap S' S' d')) := by
  have hbij : Function.Bijective (restrictMap S S' f) := by
    refine Signs.bijective_of_isUnit_acyclic (e.subtypeEquiv he) _ (fun x => ?_) fun x hx =>
      acyclic x.1 (hx.lift Subtype.val fun a b h =>
        ⟨fun hab => h.1 (Subtype.ext hab), by simpa [restrictMap_single] using h.2⟩)
    simpa [restrictMap_single] using unit x.1
  have hcomm := restrictMap_comm hS hS' hf
  refine Signs.nonempty_linearEquiv_of_bijective_homology hcomm (fun a _ ⟨b, hb⟩ => ?_)
    fun b hb => ?_
  · obtain ⟨c, rfl⟩ := hbij.2 b
    exact ⟨c, hbij.1 ((LinearMap.congr_fun hcomm c).trans hb)⟩
  · obtain ⟨a, rfl⟩ := hbij.2 b
    refine ⟨a, hbij.1 ?_, by rw [sub_self]; exact zero_mem _⟩
    rw [map_zero]
    exact (LinearMap.congr_fun hcomm a).trans hb

end FarFloer.Sutured

end
