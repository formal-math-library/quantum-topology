import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Sites.CoversTop.Basic

/-!
# Open covers in the pro-étale site

An open subscheme of an object of the small pro-étale site of a scheme is an object of the site, and
the members of an open cover generate a covering sieve.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X : Scheme.{u}}

/-- The scheme itself covers the final object of its pro-étale site. -/
theorem coversTop_id :
    (Scheme.ProEt.topology X).CoversTop fun _ : PUnit.{u + 2} ↦ Scheme.ProEt.mk (𝟙 X) := by
  intro V
  have h : Sieve.ofObjects (fun _ : PUnit.{u + 2} ↦ Scheme.ProEt.mk (𝟙 X)) V = ⊤ :=
    top_unique fun W f _ ↦ ⟨⟨⟩, ⟨MorphismProperty.Over.homMk W.hom (Category.comp_id _) trivial⟩⟩
  rw [h]
  exact GrothendieckTopology.top_mem _ _

/-- An open subscheme of an object of the pro-étale site, as an object of the site. -/
noncomputable def proEtOpen (V : X.ProEt) (W : V.left.Opens) : X.ProEt :=
  Scheme.ProEt.mk (W.ι ≫ V.hom)

/-- The inclusion of an open subscheme of an object of the pro-étale site. -/
noncomputable def proEtOpenι (V : X.ProEt) (W : V.left.Opens) : proEtOpen V W ⟶ V :=
  MorphismProperty.Over.homMk W.ι rfl trivial

/-- The inverse image of an open subset of `X` in an object of the pro-étale site maps to it. -/
noncomputable def proEtOpenPreimageHom (V : X.ProEt) (U : X.Opens) :
    proEtOpen V (V.hom ⁻¹ᵁ U) ⟶ Scheme.ProEt.mk U.ι :=
  MorphismProperty.Over.homMk (V.hom ∣_ U) (morphismRestrict_ι _ _) trivial

set_option backward.isDefEq.respectTransparency false in
/-- A sieve that contains the members of an open cover is a covering sieve. -/
theorem mem_topology_of_opens {V : X.ProEt} {ι : Type*} (W : ι → V.left.Opens)
    (hW : ∀ v, ∃ i, v ∈ W i) (S : Sieve V) (hS : ∀ i, S (proEtOpenι V (W i))) :
    S ∈ Scheme.ProEt.topology X V := by
  have h : Presieve.ofArrows (fun i ↦ proEtOpen V (W i)) (fun i ↦ proEtOpenι V (W i)) ∈
      Scheme.ProEt.precoverage X V := by
    unfold Scheme.ProEt.precoverage
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    refine Scheme.etalePrecoverage_le_proetalePrecoverage _ ?_
    unfold Scheme.etalePrecoverage
    refine (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun v ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hW v
      exact ⟨i, ⟨v, hi⟩, rfl⟩
    · exact (inferInstance : Etale (W i).ι)
  refine GrothendieckTopology.superset_covering _ ?_ (Precoverage.generate_mem_toGrothendieck h)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact hS i

end ComparisonTheorems.GeometricCanonicalBasis
