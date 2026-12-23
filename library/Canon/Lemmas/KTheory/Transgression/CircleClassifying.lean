/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.Transgression.CircleLevel
import Canon.Lemmas.Topology.GSpace.MapsToContractible

/-!
# The cohomology of the classifying space of the circle

The classifying space `BG` of a topological group is the space of orbits of a universal free space
`EG`.  Its cohomology does not depend on the choice of `EG`.  For the circle, the second cohomology
is infinite cyclic, and the square of a generator generates the fourth: this is the Gysin sequence
of the line bundle of the standard character, whose complement of the zero section maps to `EG`.

## Main results

* `Supplements.CircleClassifying.bijective_map`: the change of the model.
* `Supplements.CircleClassifying.exists_generators`: generators in degrees two and four.
* `Supplements.CircleClassifying.existsUnique_zsmul_cup`: the square of any generator.
-/

noncomputable section

open AlgebraicTopology CategoryTheory OpenCochains StableMappingClass.Recon TopGSpace unitInterval

namespace Supplements.CircleClassifying

/-! ### Independence of the model -/

section Models

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {E E' : TopGSpace G}

/-- Two equivariant maps from a free cell complex to a contractible space give homotopic maps of the
spaces of orbits. -/
theorem homotopic_orbitSpace_map (hE : IsFreeCellComplex G E) [ContractibleSpace E'.obj.V]
    (f₀ f₁ : E ⟶ E') : ContinuousMap.Homotopic (Action.orbitSpace.map f₀.hom).hom
      (Action.orbitSpace.map f₁.hom).hom := by
  obtain ⟨H, h₀, h₁, hH⟩ := hE.exists_homotopy f₀ f₁
  let K (p : I × Action.orbitSpace.obj E.obj) : Action.orbitSpace.obj E'.obj :=
    Quot.lift (fun x : E.obj.V => Action.orbitProjection E'.obj (H (p.1, x)))
      (fun x y ⟨g, hg⟩ => Quot.sound ⟨g, by rw [← hH, hg]⟩) p.2
  refine ⟨⟨⟨K, ?_⟩, ?_, ?_⟩⟩
  · refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    exact (Action.orbitProjection E'.obj).hom.continuous.comp H.continuous
  · rintro ⟨x⟩
    exact congrArg (Action.orbitProjection E'.obj) (h₀ x)
  · rintro ⟨x⟩
    exact congrArg (Action.orbitProjection E'.obj) (h₁ x)

/-- **The cohomology of the classifying space does not depend on the model**: an equivariant map
between two universal free spaces induces a bijection on the cohomology of the spaces of orbits. -/
theorem bijective_map (hE : IsUniversalFree G E) (hE' : IsUniversalFree G E')
    {f : C(E.obj.V, E'.obj.V)} (hf : ∀ z x, f ((E.obj.ρ z).hom x) = (E'.obj.ρ z).hom (f x))
    {g : C(Action.orbitSpace.obj E.obj, Action.orbitSpace.obj E'.obj)}
    (hg : ∀ x, g (Action.orbitProjection E.obj x) = Action.orbitProjection E'.obj (f x)) (n : ℕ) :
    Function.Bijective (singularCohomologyB.map ℤ ℤ n g) := by
  have := hE.2
  have := hE'.2
  let F : E ⟶ E' := ObjectProperty.homMk ⟨TopCat.ofHom f, fun z => TopCat.ext fun x => hf z x⟩
  obtain ⟨F'⟩ := hE'.1.nonempty_hom E
  have h := homotopic_orbitSpace_map hE.1 (F ≫ F') (𝟙 E)
  have h' := homotopic_orbitSpace_map hE'.1 (F' ≫ F) (𝟙 E')
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h h'
  exact singularCohomologyB.bijective_map_of_homotopyEquiv ⟨(Action.orbitSpace.map F.hom).hom,
    (Action.orbitSpace.map F'.hom).hom, h, h'⟩ g
      (ContinuousMap.ext (Quot.ind fun x => (hg x).symm)) n

end Models

/-- Multiples come out of the first factor of a cup product. -/
theorem zsmul_cup {X : Type} [TopologicalSpace X] {p q : ℕ} (m : ℤ)
    (a : singularCohomologyB ℤ X ℤ p) (b : singularCohomologyB ℤ X ℤ q) :
    cupProductB (LinearMap.mul ℤ ℤ) (m • a) b = m • cupProductB (LinearMap.mul ℤ ℤ) a b :=
  map_zsmul (AddMonoidHom.mk' (cupProductB (LinearMap.mul ℤ ℤ) · b) fun x y =>
    DFunLike.congr_fun (map_add (cupProductB (LinearMap.mul ℤ ℤ)) x y) b) m a

/-! ### The infinite sphere -/

section Sphere

open CircleUniversalSphere

/-- The space of orbits of the circle on the infinite sphere. -/
abbrev SphereOrbits : Type :=
  OrbitSpace (⊤ : Subgroup Circle) CircleUniversalSphere.Point

/-- Each class of degree two or more is a multiple of the Euler class. -/
theorem exists_cup_euler {n : ℕ} (b : singularCohomologyB ℤ SphereOrbits ℤ (n + 2)) :
    ∃ a : singularCohomologyB ℤ SphereOrbits ℤ n,
      cupProductB (LinearMap.mul ℤ ℤ) a (frame.euler ℤ) = b := by
  obtain ⟨η, hη, he⟩ := frame.lineAtlas.exists_gysinData ℤ
  rw [CharacterFrame.euler, ← he]
  refine ((hasThomIso_of_thomHom hη).pullToComplement_eq_zero_iff frame.lineAtlas.comp_zeroSection
    frame.lineAtlas.zeroSection_comp_homotopic b).1 ?_
  obtain ⟨g, hg⟩ := exists_section_offZero
  have : ContractibleSpace Point := isUniversalFree.2
  have hs := subsingleton_singularCohomology_of_contractibleSpace ℤ Point ℤ (n := n + 2) (by omega)
  rw [pullToComplement, hg, ← singularCohomologyB.map_map,
    @Subsingleton.elim _ hs (singularCohomologyB.map ℤ ℤ _ (toOrbitSpace ⊤) b) 0, map_zero]

/-- The Euler class generates the classes of degree two. -/
theorem exists_eq_zsmul_euler (b : singularCohomologyB ℤ SphereOrbits ℤ 2) :
    ∃ m : ℤ, b = m • frame.euler ℤ := by
  obtain ⟨a, ha⟩ := exists_cup_euler (n := 0) b
  have : ContractibleSpace Point := isUniversalFree.2
  have : PathConnectedSpace SphereOrbits :=
    Quotient.mk_surjective.pathConnectedSpace (toOrbitSpace ⊤).continuous
  let r := singularCohomologyZeroEquivOfPathConnected ℤ SphereOrbits ℤ a
  have hr : r • GradedMonoid.GOne.one = a :=
    (singularCohomologyZeroEquivOfPathConnected ℤ SphereOrbits ℤ).injective (by
      rw [map_smul]
      exact (congrArg (r • ·) (singularCohomologyZeroEquivOfPathConnected_mk _
        (Classical.arbitrary SphereOrbits))).trans (mul_one r))
  refine ⟨r, DirectSum.of_injective (β := fun k => singularCohomologyB ℤ SphereOrbits ℤ k) 2 ?_⟩
  rw [← ha]
  refine (of_cupProductB (p := 0) (q := 2) a (frame.euler ℤ)).trans ?_
  rw [← hr, map_zsmul, map_zsmul, smul_mul_assoc]
  exact congrArg (r • ·) (one_mul _)

/-- The Euler class has infinite order. -/
theorem eq_zero_of_zsmul_euler {m : ℤ} (h : m • frame.euler ℤ = 0) : m = 0 := by
  rw [← zsmul_chern_eq_zero_iff, chern, ← map_zsmul, h, map_zero]

/-- The square of the Euler class has infinite order. -/
theorem eq_zero_of_zsmul_cup_euler {m : ℤ}
    (h : m • cupProductB (LinearMap.mul ℤ ℤ) (frame.euler ℤ) (frame.euler ℤ) = 0) : m = 0 := by
  have h₁ : m • cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) chern chern = 0 := by
    rw [chern, ← singularCohomologyB.map_cupProductB, ← map_zsmul, h, map_zero]
  have h₂ := congrArg (fun a => slantCircle (Action.orbitSpace.obj space.obj) 2
    (singularCohomologyB.map ℤ ℤ 3 productMap (transgression space isUniversalFree 3 a))) h₁
  simp only [map_zsmul, map_zero, slantCircle_transgression_chern_sq, smul_smul,
    zsmul_chern_eq_zero_iff] at h₂
  omega

/-- The cohomology of the two forms of the space of orbits is the same. -/
theorem bijective_map_orbitMap (n : ℕ) :
    Function.Bijective (singularCohomologyB.map ℤ ℤ n orbitMap) := by
  let f : C(SphereOrbits, Action.orbitSpace.obj space.obj) :=
    ⟨Quotient.lift (fun x : Point => Action.orbitProjection space.obj x) fun x y ⟨g, hg⟩ =>
      (Quot.sound ⟨g.1, hg⟩).symm,
      (Action.orbitProjection space.obj).hom.continuous.quotient_lift _⟩
  let e : Action.orbitSpace.obj space.obj ≃ₜ SphereOrbits :=
    { toFun := orbitMap
      invFun := f
      left_inv := Quot.ind fun _ => rfl
      right_inv := Quot.ind fun _ => rfl
      continuous_toFun := orbitMap.continuous
      continuous_invFun := f.continuous }
  exact singularCohomologyB.bijective_map_of_homotopyEquiv e.toHomotopyEquiv _ rfl n

end Sphere

/-! ### Any model -/

variable {E : TopGSpace Circle}

/-- The classifying space of the circle has a class `e` of degree two that generates the cohomology
of degree two, such that `e²` generates that of degree four, both freely. -/
theorem exists_generators (hE : IsUniversalFree Circle E) :
    ∃ e : singularCohomologyB ℤ (Action.orbitSpace.obj E.obj) ℤ 2,
      (∀ a, ∃ m : ℤ, a = m • e) ∧ (∀ m : ℤ, m • e = 0 → m = 0) ∧
      (∀ x, ∃ m : ℤ, x = m • cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) e e) ∧
      ∀ m : ℤ, m • cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) e e = 0 → m = 0 := by
  have : ContractibleSpace CircleUniversalSphere.space.obj.V :=
    CircleUniversalSphere.isUniversalFree.2
  obtain ⟨f⟩ := hE.1.nonempty_hom CircleUniversalSphere.space
  let g := CircleUniversalSphere.orbitMap.comp (Action.orbitSpace.map f.hom).hom
  have hg (n : ℕ) : Function.Bijective (singularCohomologyB.map ℤ ℤ n g) := by
    have h := (bijective_map hE CircleUniversalSphere.isUniversalFree (f := f.hom.hom.hom)
      (g := (Action.orbitSpace.map f.hom).hom) (fun z x => Action.hom_apply_smul f z x)
        (fun x => rfl) n).comp (bijective_map_orbitMap n)
    convert! h using 1
    exact funext fun a => (singularCohomologyB.map_map n _ _ a).symm
  refine ⟨singularCohomologyB.map ℤ ℤ 2 g (CircleUniversalSphere.frame.euler ℤ), fun a => ?_,
    fun m hm => ?_, fun x => ?_, fun m hm => ?_⟩
  · obtain ⟨b, rfl⟩ := (hg 2).2 a
    obtain ⟨m, rfl⟩ := exists_eq_zsmul_euler b
    exact ⟨m, map_zsmul _ _ _⟩
  · refine eq_zero_of_zsmul_euler ((hg 2).1 ?_)
    rw [map_zsmul, hm, map_zero]
  · obtain ⟨b, rfl⟩ := (hg (2 + 2)).2 x
    obtain ⟨a, rfl⟩ := exists_cup_euler (n := 2) b
    obtain ⟨m, rfl⟩ := exists_eq_zsmul_euler a
    refine ⟨m, (singularCohomologyB.map_cupProductB g _ _).trans ?_⟩
    rw [map_zsmul]
    exact zsmul_cup m _ _
  · refine eq_zero_of_zsmul_cup_euler ((hg (2 + 2)).1 ?_)
    rw [map_zsmul, map_zero, ← hm]
    exact congrArg (m • ·) (singularCohomologyB.map_cupProductB g _ _)

/-- The classes that generate the cohomology of degree two have the same square. -/
theorem cup_self_eq (hE : IsUniversalFree Circle E)
    {b c : singularCohomologyB ℤ (Action.orbitSpace.obj E.obj) ℤ 2}
    (hb : ∀ a, ∃ m : ℤ, a = m • b) (hc : ∀ a, ∃ m : ℤ, a = m • c) :
    cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) b b =
      cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) c c := by
  obtain ⟨e, -, he, -⟩ := exists_generators hE
  obtain ⟨k, rfl⟩ := hb c
  obtain ⟨l, hl⟩ := hc b
  obtain ⟨j, rfl⟩ := hb e
  have hk : k * k = 1 := by
    refine Int.isUnit_mul_self (IsUnit.of_mul_eq_one_right l (sub_eq_zero.1 (he _ ?_)))
    rw [smul_comm, sub_zsmul, mul_zsmul, ← hl, one_zsmul, add_neg_cancel, zsmul_zero]
  rw [zsmul_cup, map_zsmul, ← mul_zsmul', hk, one_zsmul]

/-- The square of a class that generates the cohomology of degree two generates that of degree
four. -/
theorem existsUnique_zsmul_cup (hE : IsUniversalFree Circle E)
    {c : singularCohomologyB ℤ (Action.orbitSpace.obj E.obj) ℤ 2} (hc : ∀ a, ∃ m : ℤ, a = m • c)
    (x : singularCohomologyB ℤ (Action.orbitSpace.obj E.obj) ℤ 4) :
    ∃! m : ℤ, x = m • cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) c c := by
  obtain ⟨e, h₁, -, h₃, h₄⟩ := exists_generators hE
  rw [cup_self_eq hE hc h₁]
  obtain ⟨m, hm⟩ := h₃ x
  refine ⟨m, hm, fun n hn => sub_eq_zero.1 (h₄ _ ?_)⟩
  rw [sub_zsmul, ← hm, ← hn, add_neg_cancel]

end Supplements.CircleClassifying
