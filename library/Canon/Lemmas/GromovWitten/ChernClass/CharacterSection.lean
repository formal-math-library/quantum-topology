/-
Fibres and sections of the line bundle of a character.
-/
import Canon.Lemmas.StableMappingClass.Recon.Gysin.CharacterBundle

/-!
# Fibres and sections of the line bundle of a character

The Thom class of the line bundle of a character is the only class that pulls back to the class of
the origin on the line over every point.  A function that changes by the character is a section; the
absolute class of the Thom class pulls back along it to the Euler class.

## Main definitions

* `GromovWitten.characterFibre`: the line over a point.
* `GromovWitten.characterSection`: the section of a function.

## Main results

* `GromovWitten.map_characterFibre_thomClass`, `GromovWitten.eq_thomClass_of_characterFibre`.
* `GromovWitten.map_characterSection_absoluteClass`.
-/

open Set Topology AlgebraicTopology OpenCochains StableMappingClass.Recon

noncomputable section

namespace GromovWitten

variable {G : Type} [Group G] {Q : Type} [TopologicalSpace Q] [MulAction G Q] {K : Subgroup G}
  {χ : K →* ℂˣ}

section Section

variable {f : C(Q, ℂ)} (hf : ∀ (k : K) x, f (k • x) = (χ k : ℂ) * f x)

/-- The section of the line bundle of a character given by a function that changes by it. -/
def characterSection : C(OrbitSpace K Q, CharacterLine K χ Q) :=
  ⟨Quotient.lift (fun x => characterLineMk (x, f x)) fun a b hab => by
    obtain ⟨k, rfl⟩ := hab
    exact characterLineMk_eq_iff.2 ⟨k, rfl, (hf k b).symm⟩,
    (characterLineMk.continuous.comp (continuous_id.prodMk f.continuous)).quotient_lift _⟩

/-- It is a section. -/
theorem characterLineProj_comp_characterSection :
    characterLineProj.comp (characterSection hf) = ContinuousMap.id (OrbitSpace K Q) := by
  ext u
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
  rfl

end Section

variable (K χ) in
/-- The line over a point. -/
def characterFibre (x : Q) : C(ℂ, CharacterLine K χ Q) :=
  ⟨fun z => characterLineMk (x, z), by fun_prop⟩

variable (K χ) in
/-- The line over a point respects the points off the zero section. -/
theorem mapsTo_characterFibre (x : Q) :
    MapsTo (characterFibre K χ x) ({0}ᶜ : Set ℂ) (offZero Q K χ) :=
  fun _ hz => mem_offZero_iff.2 hz

variable [ContinuousConstSMul G Q] (F : CharacterFrame Q K χ) {R : Type} [CommRing R]

/-- A class with given values on the lines over the points has them on the fibres of the atlas. -/
theorem map_fibre_eq {u : relativeCohomology R (CharacterLine K χ Q) R (offZero Q K χ) 2} {i : ℕ}
    {x : Q} (hx : toOrbitSpace K x ∈ F.base i) :
    relativeCohomology.map R R 2 (F.lineAtlas.fibre i ⟨_, hx⟩) (F.lineAtlas.mapsTo_fibre i _) u =
      relativeCohomology.map R R 2 (scalarMap (F.toFun i x))
        (mapsTo_scalarMap (F.ne_zero i x (F.mem_base_iff.1 hx)))
        (relativeCohomology.map R R 2 (characterFibre K χ x) (mapsTo_characterFibre K χ x) u) := by
  have h : F.lineAtlas.fibre i ⟨_, hx⟩ = (characterFibre K χ x).comp (scalarMap (F.toFun i x)) :=
    ContinuousMap.ext fun z => (F.chartFun_toOrbitSpace hx z).trans
      (congrArg (fun t => characterLineMk (x, t)) (mul_comm _ _))
  have hm : MapsTo ((characterFibre K χ x).comp (scalarMap (F.toFun i x))) ({0}ᶜ : Set ℂ)
      (offZero Q K χ) := h ▸ F.lineAtlas.mapsTo_fibre i _
  rw [relativeCohomology.map_map R R 2 _ _ _ _ _ hm]
  exact LinearMap.congr_fun (relativeCohomology.map_congr R R 2 _ hm h) u

/-- **The Thom class is the class of the origin on every line.** -/
theorem map_characterFibre_thomClass (x : Q) :
    relativeCohomology.map R R 2 (characterFibre K χ x) (mapsTo_characterFibre K χ x)
      (F.lineAtlas.thomClass R) = complexClass R := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (F.cover.symm ▸ mem_univ x : x ∈ ⋃ i, F.domain i)
  have hx := F.ne_zero i x hi
  have h := (map_fibre_eq F (F.mem_base_iff.2 hi)).symm.trans
    (F.lineAtlas.map_fibre_thomClass (R := R) i _)
  have h2 := congrArg (relativeCohomology.map R R 2 (scalarMap (F.toFun i x)⁻¹)
    (mapsTo_scalarMap (inv_ne_zero hx))) h
  rw [map_mul_complexClass R (inv_ne_zero hx), relativeCohomology.map_map_of_comp_eq_id] at h2
  · exact h2
  · exact ContinuousMap.ext fun z => mul_inv_cancel_left₀ hx z

/-- The Thom class is the only class with this property. -/
theorem eq_thomClass_of_characterFibre
    {u : relativeCohomology R (CharacterLine K χ Q) R (offZero Q K χ) 2}
    (h : ∀ x, relativeCohomology.map R R 2 (characterFibre K χ x) (mapsTo_characterFibre K χ x) u =
      complexClass R) : u = F.lineAtlas.thomClass R := by
  refine F.lineAtlas.eq_thomClass fun i ⟨b, hb⟩ => ?_
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective b
  refine (map_fibre_eq F hb).trans ?_
  rw [h, map_mul_complexClass R (F.ne_zero i x (F.mem_base_iff.1 hb))]

/-- **The Thom class pulls back to the Euler class** along every section. -/
theorem map_characterSection_absoluteClass {f : C(Q, ℂ)}
    (hf : ∀ (k : K) x, f (k • x) = (χ k : ℂ) * f x)
    {η : relativeCocycles R (CharacterLine K χ Q) R (offZero Q K χ) 2}
    (hη : (Submodule.Quotient.mk η : relativeCohomology R _ R (offZero Q K χ) 2) =
      F.lineAtlas.thomClass R) :
    singularCohomologyB.map R R 2 (characterSection hf) (absoluteClass η) = F.euler R := by
  rw [← map_map_section F.lineAtlas.zeroSection_comp_homotopic (absoluteClass η),
    singularCohomologyB.map_map, characterLineProj_comp_characterSection,
    singularCohomologyB.map_id]
  exact F.lineAtlas.eulerClass_zeroSection η hη

end GromovWitten
