/-
A sphere as a foam between empty webs.
-/
import Canon.LinkPoly.FoamEvaluation.Colouring
import Canon.LinkPoly.FoamEvaluation.Slab
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkTransport
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# A sphere in the slab

The boundary of a tetrahedron in the interior of the slab, with one facet of thickness `a` and any
decoration, is a foam from the empty web to itself.

* `GlFoam.Witness.slabTetra`: the places of its corners.
* `GlFoam.Witness.sphereBetween`: this foam.
-/

namespace GlFoam.Witness

open Triangulation

/-- The corners of a tetrahedron in the interior of the slab. -/
noncomputable def slabTetra : Fin 4 → (ℝ × ℝ) × ℝ :=
  ![((0, 0), 1 / 4), ((1, 0), 1 / 4), ((0, 1), 1 / 4), ((0, 0), 1 / 2)]

/-- The corners are affinely independent. -/
theorem affineIndependent_slabTetra : AffineIndependent ℝ slabTetra := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs i
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_four] at hs
  rw [Fin.sum_univ_four] at hw
  fin_cases i <;> simp [slabTetra, Prod.ext_iff] at hs ⊢ <;> linarith

/-- The triangles of the sphere in the slab. -/
noncomputable def slabSphereVertex : Fin 4 → Fin 3 → (ℝ × ℝ) × ℝ :=
  fun t k => slabTetra (sphereVertex t k)

/-- The sphere in the slab is the image of the boundary of the tetrahedron. -/
theorem isTransport_slabSphere : IsTransport sphereVertex id slabSphereVertex id id slabTetra :=
  ⟨Function.injective_id, affineIndependent_slabTetra.injective, fun _ _ => rfl, fun _ => rfl⟩

/-- Every side of the sphere in the slab lies along a regular edge. -/
theorem isRegular_slabSphere (s : Fin 4 × Fin 3) : Triangulation.IsRegular slabSphereVertex s := by
  have h := isTransport_slabSphere.card_sidesAlong_map (s := s)
    (w := tail sphereVertex s) (Sym2.mem_mk_left _ _) fun t _ => ⟨t, rfl⟩
  exact h.trans ((by decide +kernel : ∀ s, (sidesAlong sphereVertex s).card = 2) s)

/-- No side of the sphere in the slab is a binding. -/
theorem not_isBinding_slabSphere (s : Fin 4 × Fin 3) : ¬ IsBinding slabSphereVertex s := fun h => by
  have h2 := isRegular_slabSphere s
  rw [Triangulation.IsRegular] at h2
  rw [IsBinding, h2] at h
  exact absurd h (by decide)

/-- The sphere of thickness `a` in the slab. -/
noncomputable def slabSphere (a : ℕ) (ha : 0 < a) : Foam ((ℝ × ℝ) × ℝ) where
  numTriangles := 4
  vertex := slabSphereVertex
  prev := id
  vertex_injective t :=
    affineIndependent_slabTetra.injective.comp ((sphere a ha).vertex_injective t)
  triangle_injective t t' h := (sphere a ha).triangle_injective <| by
    refine Finset.image_injective affineIndependent_slabTetra.injective ?_
    simp only [Finset.image_image]
    exact h
  sides_le s := (isRegular_slabSphere s).le.trans (by decide)
  regular_opposite s s' hne he _ := by
    have he' := (isTransport_slabSphere.edge_map_eq_iff s' s).1 he
    have hr : Triangulation.IsRegular sphereVertex s :=
      (by decide +kernel : ∀ s, Triangulation.IsRegular sphereVertex s) s
    exact congrArg slabTetra ((sphere a ha).regular_opposite s s' hne he' hr)
  prev_of_not_binding _ _ := rfl
  prev_of_binding s h := absurd h (not_isBinding_slabSphere s)
  exists_thick s h := absurd h (not_isBinding_slabSphere s)
  thickness _ := a
  thickness_pos _ := ha
  flow s h := absurd h.1 (not_isBinding_slabSphere s)
  link := by
    intro v hv
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact isTransport_slabSphere.link_map (v := sphereVertex t k) (fun t _ => ⟨t, rfl⟩)
      ((sphere a ha).link _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩))
  compatible := by
    intro v hv
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact isTransport_slabSphere.compatible_map (v := sphereVertex t k) (fun t _ => ⟨t, rfl⟩)
      ((sphere a ha).compatible _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩))

/-- The corners lie strictly inside the slab. -/
theorem slabTetra_height (i : Fin 4) : (slabTetra i).2 ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [slabTetra]

/-- The sphere of thickness `a` with a decoration, as a foam from the empty web to itself. -/
noncomputable def sphereBetween (a : ℕ) (ha : 0 < a)
    (p : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) :
    FoamBetween PlaneWeb.empty PlaneWeb.empty where
  toDecoratedFoam := { slabSphere a ha with decoration := fun _ => p }
  embedded := by
    have hp := affineIndependent_slabTetra
    refine ⟨Function.injective_id.injOn,
      fun t => hp.comp_embedding ⟨_, (sphere a ha).vertex_injective t⟩, fun t t' => ?_,
      fun s hs => absurd hs.1 (not_isBinding_slabSphere s)⟩
    classical
    have hS : AffineIndependent ℝ ((↑) : {x // x ∈ Finset.univ.image slabTetra} → (ℝ × ℝ) × ℝ) :=
      hp.range.mono (s := ↑(Finset.univ.image slabTetra)) (by simp)
    have hc := hS.convexHull_inter
      (t₁ := Finset.univ.image (slabTetra ∘ sphereVertex t))
      (t₂ := Finset.univ.image (slabTetra ∘ sphereVertex t'))
      (by intro x; simp; exact fun i e => ⟨_, e⟩) (by intro x; simp; exact fun i e => ⟨_, e⟩)
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hc
    show convexHull ℝ (Set.range (slabTetra ∘ sphereVertex t)) ∩
        convexHull ℝ (Set.range (slabTetra ∘ sphereVertex t')) ⊆
      convexHull ℝ (id '' (Set.range (slabTetra ∘ sphereVertex t) ∩
        Set.range (slabTetra ∘ sphereVertex t')))
    rw [Set.image_id, hc]
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact Set.Ioo_subset_Icc_self (slabTetra_height _)
  lower_collar := ⟨1 / 4, by norm_num, fun x => x.1.elim0, fun e => e.elim0,
    fun t k h => absurd h (slabTetra_height _).1.ne'⟩
  upper_collar := ⟨1 / 4, by norm_num, fun x => x.1.elim0, fun e => e.elim0,
    fun t k h => absurd h (slabTetra_height _).2.ne⟩
  boundary_mem_planes s h := by
    have h2 : (sidesAlong slabSphereVertex s).card = 2 := isRegular_slabSphere s
    exact absurd (h.symm.trans h2) (show ¬ (1 : ℕ) = 2 by decide)

/-- Without pigments the sphere has no colouring. -/
theorem isEmpty_colouring_sphereBetween (a : ℕ) (ha : 0 < a)
    (p : MvPolynomial.symmetricSubalgebra (Fin a) ℤ) :
    IsEmpty (Colouring 0 (sphereBetween a ha p).toFoam) :=
  ⟨fun c => by
    have h := c.2.1 (facetOf slabSphereVertex 0)
    rw [Finset.eq_empty_of_isEmpty (c.1 (facetOf slabSphereVertex 0)), Finset.card_empty] at h
    exact ha.ne h⟩

end GlFoam.Witness
