/-
The graded foam 2-categories are made of foams in space.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Presentation

/-!
# The graded foam 2-categories are made of foams in space

The 2-morphisms of `FoamCat.NFoamDiagrams` and `FoamCat.NFoamBulletDiagrams` are the combinations of
foams modulo isotopy in space and the local relations (`FoamCat.SpaceFoam.spaceRel`).  Those of the
2-categories `FoamCat.NFoam` and `FoamCat.NFoamBullet` are the matrices of such combinations, of
degree `t - t'` from a summand `W{t}` to a summand `W'{t'}`.

## Main results

* `FoamCat.NFoamDiagrams.exists_linearMap_space`,
  `FoamCat.NFoamBulletDiagrams.exists_linearMap_space`: the 2-morphisms between two webs.
* `FoamCat.NFoam.exists_linearMap_space`, `FoamCat.NFoamBullet.exists_linearMap_space`: the
  2-morphisms between two sums of shifted webs.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

noncomputable section

namespace FoamCat

open FoamTwoCategory

variable {k : Type u} [CommRing k] {n : ℕ} {v : Bool}

section Foams

variable {a b : FoamTwoCategory k n v} (f g : a ⟶ b)

/-- The combinations of foams between two webs that vanish by isotopy in space and the local
relations. -/
abbrev SpaceFoam.relations : Submodule k (FoamCell k) :=
  ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (SpaceFoam.spaceRel k n v)
    (eraseObject (label a)) (word f) (word g)

/-- The combinations of foams of degree `d` between two webs. -/
abbrev FoamTwoCategory.homogeneousCells (d : ℤ) : Submodule k (FoamCell k) :=
  cellsBetween f g ⊓ PreCell.homogeneousPart k FoamGen.degree d

variable {f g}

/-- The class of a combination of foams is zero exactly when the combination vanishes by isotopy in
space and the local relations. -/
theorem SpaceFoam.foam_eq_zero_iff {ρ : FoamCell k} (hρ : ρ ∈ cellsBetween f g) :
    foam f g ρ = 0 ↔ ρ ∈ SpaceFoam.relations f g := by
  rw [← foam_zero f g, SpaceFoam.foam_eq_iff hρ (zero_mem _), sub_zero]

variable (f g)

/-- The 2-morphisms from a web to another are the combinations of foams modulo isotopy in space and
the local relations. -/
theorem SpaceFoam.exists_linearMap : ∃ q : cellsBetween f g →ₗ[k] (f ⟶ g),
    Function.Surjective q ∧ (∀ ρ, q ρ = foam f g ρ) ∧
      ∀ ρ, q ρ = 0 ↔ (ρ : FoamCell k) ∈ SpaceFoam.relations f g := by
  refine ⟨⟨⟨fun ρ => foam f g ρ, fun ρ σ => foam_add ρ.2 σ.2⟩, fun r ρ => foam_smul r ρ.2⟩,
    fun η => ?_, fun _ => rfl, fun ρ => SpaceFoam.foam_eq_zero_iff ρ.2⟩
  obtain ⟨ρ, hρ, rfl⟩ := exists_foam η
  exact ⟨⟨ρ, hρ⟩, rfl⟩

end Foams

/-- The 2-morphisms from a sum of shifted webs to another are the matrices of homogeneous
combinations of foams modulo isotopy in space and the local relations. -/
theorem SpaceFoam.exists_linearMap_sums (k : Type u) [CommRing k] (n : ℕ) (v : Bool) :
    letI : Grading (FoamTwoCategory k n v) := FoamTwoCategory.gradingOf k n v
    letI : ∀ a b : FormalSums (Shifted (FoamTwoCategory k n v)), Linear k (a ⟶ b) :=
      Shifted.formalSumsHomLinear k (FoamTwoCategory k n v) fun r _ hx =>
        Submodule.smul_mem (Hom₂.degree (k := k) _ _ _ _ _ _) r hx
    ∀ {a b : FormalSums (Shifted (FoamTwoCategory k n v))} (F G : a ⟶ b),
      ∃ q : (∀ i j, homogeneousCells (F.X i).hom (G.X j).hom
          ((F.X i).shift - (G.X j).shift)) →ₗ[k] (F ⟶ G),
        Function.Surjective q ∧
        (∀ ρ i j, (q ρ i j).1 = foam (F.X i).hom (G.X j).hom (ρ i j)) ∧
        ∀ ρ, q ρ = 0 ↔ ∀ i j, (ρ i j : FoamCell k) ∈
          SpaceFoam.relations (F.X i).hom (G.X j).hom := by
  let _ : Grading (FoamTwoCategory k n v) := FoamTwoCategory.gradingOf k n v
  let _ : ∀ a b : FormalSums (Shifted (FoamTwoCategory k n v)), Linear k (a ⟶ b) :=
    Shifted.formalSumsHomLinear k (FoamTwoCategory k n v) fun r _ hx =>
      Submodule.smul_mem (Hom₂.degree (k := k) _ _ _ _ _ _) r hx
  intro a b F G
  refine ⟨⟨⟨fun ρ i j => ⟨foam _ _ (ρ i j), ?_⟩, fun ρ σ => ?_⟩, fun r ρ => ?_⟩, fun φ => ?_,
    fun _ _ _ => rfl, fun ρ => ?_⟩
  · exact foam_eq_mk (ρ i j).2.1 ▸ Hom₂.mk_mem_degree (ρ i j).2.1 (ρ i j).2.2
  · exact Mat_.hom_ext _ _ fun i j => Subtype.ext (foam_add (ρ i j).2.1 (σ i j).2.1)
  · exact Mat_.hom_ext _ _ fun i j => Subtype.ext (foam_smul r (ρ i j).2.1)
  · have h : ∀ i j, ∃ ρ : homogeneousCells (F.X i).hom (G.X j).hom
        ((F.X i).shift - (G.X j).shift), (φ i j).1 = foam (F.X i).hom (G.X j).hom ρ := fun i j => by
      obtain ⟨ρ, hρ, hd, h⟩ := Hom₂.mem_degree_iff.1 (φ i j).2
      exact ⟨⟨ρ, hρ, hd⟩, h.symm.trans (foam_eq_mk hρ).symm⟩
    choose ρ hρ using h
    exact ⟨ρ, Mat_.hom_ext _ _ fun i j => Subtype.ext (hρ i j).symm⟩
  · refine ⟨fun h i j => ?_, fun h => Mat_.hom_ext _ _ fun i j => Subtype.ext ?_⟩
    · exact (SpaceFoam.foam_eq_zero_iff (ρ i j).2.1).1
        (congrArg Subtype.val (congrFun (congrFun h i) j))
    · exact (SpaceFoam.foam_eq_zero_iff (ρ i j).2.1).2 (h i j)

/-- **The 2-morphisms of `NFoamDiagrams`** from a web to another are the combinations of foams
modulo isotopy in space and the local relations. -/
theorem NFoamDiagrams.exists_linearMap_space {a b : NFoamDiagrams k n} (f g : a ⟶ b) :
    ∃ q : cellsBetween f g →ₗ[k] (f ⟶ g), Function.Surjective q ∧ (∀ ρ, q ρ = foam f g ρ) ∧
      ∀ ρ, q ρ = 0 ↔ (ρ : FoamCell k) ∈ SpaceFoam.relations f g :=
  SpaceFoam.exists_linearMap f g

/-- **The 2-morphisms of `NFoamBulletDiagrams`** from a web to another are the combinations of foams
modulo isotopy in space and the local relations, one of which is that a `1`-facet with `n` dots is
zero. -/
theorem NFoamBulletDiagrams.exists_linearMap_space {a b : NFoamBulletDiagrams k n} (f g : a ⟶ b) :
    ∃ q : cellsBetween f g →ₗ[k] (f ⟶ g), Function.Surjective q ∧ (∀ ρ, q ρ = foam f g ρ) ∧
      ∀ ρ, q ρ = 0 ↔ (ρ : FoamCell k) ∈ SpaceFoam.relations f g :=
  SpaceFoam.exists_linearMap f g

local instance NFoam.instLinearHom (a b : NFoam k n) : Linear k (a ⟶ b) :=
  (NFoam k n).str.linear a b

local instance NFoamBullet.instLinearHom (a b : NFoamBullet k n) : Linear k (a ⟶ b) :=
  (NFoamBullet k n).str.linear a b

/-- **The 2-morphisms of `NFoam`** from a sum of shifted webs to another are the matrices of
combinations of foams, of degree `t - t'` from a summand `W{t}` to a summand `W'{t'}`, modulo
isotopy in space and the local relations. -/
theorem NFoam.exists_linearMap_space {a b : NFoam k n} (F G : a ⟶ b) :
    ∃ q : (∀ i j, homogeneousCells (F.X i).hom (G.X j).hom ((F.X i).shift - (G.X j).shift)) →ₗ[k]
        (F ⟶ G), Function.Surjective q ∧
      (∀ ρ i j, (q ρ i j).1 = foam (F.X i).hom (G.X j).hom (ρ i j)) ∧
      ∀ ρ, q ρ = 0 ↔ ∀ i j, (ρ i j : FoamCell k) ∈
        SpaceFoam.relations (F.X i).hom (G.X j).hom :=
  SpaceFoam.exists_linearMap_sums k n false F G

/-- **The 2-morphisms of `NFoamBullet`** from a sum of shifted webs to another are the matrices of
combinations of foams, of degree `t - t'` from a summand `W{t}` to a summand `W'{t'}`, modulo
isotopy in space and the local relations, one of which is that a `1`-facet with `n` dots is zero. -/
theorem NFoamBullet.exists_linearMap_space {a b : NFoamBullet k n} (F G : a ⟶ b) :
    ∃ q : (∀ i j, homogeneousCells (F.X i).hom (G.X j).hom ((F.X i).shift - (G.X j).shift)) →ₗ[k]
        (F ⟶ G), Function.Surjective q ∧
      (∀ ρ i j, (q ρ i j).1 = foam (F.X i).hom (G.X j).hom (ρ i j)) ∧
      ∀ ρ, q ρ = 0 ↔ ∀ i j, (ρ i j : FoamCell k) ∈
        SpaceFoam.relations (F.X i).hom (G.X j).hom :=
  SpaceFoam.exists_linearMap_sums k n true F G

end FoamCat
