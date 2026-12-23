import Canon.Lemmas.LanglandsStatement.Hecke.DiscFunctions

/-!
# Change of parameters for the functions on the disc

Along a map of parameters `g : R → A` that carries a tuple `x` to `y` the functions on the disc
and on the punctured disc map compatibly with the inclusions in the product and in the complement
of the graphs, and modulo the powers of the ideal of the graphs this is extension of scalars.

## Main definitions

* `ClassicalLanglands.discHom`, `ClassicalLanglands.puncturedHom`: the maps of algebras.

## Main results

* `ClassicalLanglands.discHom_comp`, `ClassicalLanglands.puncturedHom_comp`
* `ClassicalLanglands.exists_quotient_change_discHom`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped TensorProduct

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
  {z : I → ((Spec (.of B)).asOver (Spec (.of k)) ⟶ X)}
  {g : R →ₐ[k] A} (hy : ∀ j, y j = algHomEquivSpec g ≫ x j)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The change of test scheme, renamed along `hy`, gives a map of the functions on the discs. -/
theorem exists_discRingHom : ∃ f : discRing x →+* discRing y,
    f = (discRingMap (algHomEquivSpec g) x ≫ eqToHom (congrArg discRing (funext hy).symm)).hom :=
  ⟨_, rfl⟩

/-- The map of the functions on the discs, kept opaque: `discRingHom_def` gives it. -/
def discRingHom : discRing x →+* discRing y :=
  (exists_discRingHom hy).choose

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The map of the functions on the discs is the renamed change of test scheme. -/
theorem discRingHom_def : discRingHom hy =
    (discRingMap (algHomEquivSpec g) x ≫ eqToHom (congrArg discRing (funext hy).symm)).hom :=
  (exists_discRingHom hy).choose_spec

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Without renaming the tuple it is the change of test scheme. -/
theorem discRingHom_eq (hy : ∀ j, algHomEquivSpec g ≫ x j = algHomEquivSpec g ≫ x j) :
    discRingHom hy = (discRingMap (algHomEquivSpec g) x).hom := by
  rw [discRingHom_def, eqToHom_refl, Category.comp_id]

/-- The change of parameters respects the parameters. -/
theorem discRingMap_algebraMap [Algebra R A] [IsScalarTower k R A] (r : R) :
    (discRingMap (algHomEquivSpec (IsScalarTower.toAlgHom k R A)) x).hom
        (algebraMap R (discRing x) r) =
      algebraMap A (discRing fun j => algHomEquivSpec (IsScalarTower.toAlgHom k R A) ≫ x j)
        (algebraMap R A r) :=
  DFunLike.congr_fun ((isDiscInclusion_discInclusion x).discRingMap_comp_discParamMap
    (isDiscInclusion_discInclusion _)) r

/-- The map of the discs respects the parameters. -/
theorem discRingHom_algebraMap (r : R) :
    discRingHom hy (algebraMap R (discRing x) r) = algebraMap A (discRing y) (g r) := by
  obtain rfl : y = fun j => algHomEquivSpec g ≫ x j := funext hy
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun c => (g.commutes c).symm
  have key := discRingMap_algebraMap (A := A) (x := x) r
  rw [show IsScalarTower.toAlgHom k R A = g from AlgHom.ext fun _ => rfl] at key
  rw [discRingHom_eq]
  exact key

/-- The map of the discs respects the ground field. -/
theorem discRingHom_algebraMap_ground (c : k) :
    discRingHom hy (algebraMap k (discRing x) c) = algebraMap k (discRing y) c := by
  rw [IsScalarTower.algebraMap_apply k R (discRing x), discRingHom_algebraMap, g.commutes,
    ← IsScalarTower.algebraMap_apply k A (discRing y)]

/-- The map of the functions on the discs, over the ground field. -/
def discHom : discRing x →ₐ[k] discRing y where
  toRingHom := discRingHom hy
  commutes' := discRingHom_algebraMap_ground hy

/-- The map of discs is the map of rings. -/
theorem toRingHom_discHom : (discHom hy).toRingHom = discRingHom hy :=
  rfl

/-- The map of the discs respects the parameters. -/
theorem discHom_algebraMap (r : R) :
    discHom hy (algebraMap R (discRing x) r) = algebraMap A (discRing y) (g r) :=
  discRingHom_algebraMap hy r

/-- The ideal of the graphs generates that over the new parameters. -/
theorem map_discKer_discHom : (discKer x 0).map (discHom hy) = discKer y 0 := by
  obtain rfl : y = fun j => algHomEquivSpec g ≫ x j := funext hy
  show (discKer x 0).map (discHom hy).toRingHom = _
  rw [toRingHom_discHom, discRingHom_eq]
  exact map_ker_discRing x (algHomEquivSpec g)

/-- The map of the discs lies over the map of the products. -/
@[reassoc]
theorem discHom_comp_discι :
    algHomEquivSpec (discHom hy) ≫ discι x = discι y ≫ X ◁ algHomEquivSpec g := by
  obtain rfl : y = fun j => algHomEquivSpec g ≫ x j := funext hy
  refine Over.OverMorphism.ext ?_
  show Spec.map (CommRingCat.ofHom (discHom hy).toRingHom) ≫ discInclusion x = _
  rw [toRingHom_discHom, discRingHom_eq]
  refine ((isDiscInclusion_discInclusion x).affineDiscMap_comp (algHomEquivSpec g)
    (isDiscInclusion_discInclusion _)).trans (congrArg (_ ≫ ·) ?_)
  apply pullback.hom_ext
  · exact ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).trans
      (Over.whiskerLeft_left_fst _).symm
  · exact (pullback.lift_snd _ _ _).trans (Over.whiskerLeft_left_snd _).symm

/-- On each neighbourhood the map of the discs is the map of the neighbourhoods. -/
theorem exists_discRestrict_discHom (n : ℕ) :
    ∃ m : (graphsNeighbourhood y).obj n ⟶ (graphsNeighbourhood x).obj n,
      m ≫ (graphsIdeal x ^ (n + 1)).subschemeι =
        (graphsIdeal y ^ (n + 1)).subschemeι ≫ testMap (algHomEquivSpec g) ∧
      ∀ r, discRestrict y n (discHom hy r) = m.appTop (discRestrict x n r) := by
  obtain rfl : y = fun j => algHomEquivSpec g ≫ x j := funext hy
  exact ⟨(graphsNeighbourhoodMap (algHomEquivSpec g) x).app n,
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _
      (graphsIdeal_pow_le_map (algHomEquivSpec g) x (n + 1)),
    fun r => by
      show discRestrict _ n ((discHom hy).toRingHom r) = _
      rw [toRingHom_discHom, discRingHom_eq]
      exact discRestrict_discRingMap x (algHomEquivSpec g) n r⟩

variable {g' : A →ₐ[k] B} (hz : ∀ j, z j = algHomEquivSpec g' ≫ y j) {g'' : R →ₐ[k] B}
  (hxz : ∀ j, z j = algHomEquivSpec g'' ≫ x j)

include hy hz hxz in
/-- The maps of discs compose. -/
theorem discHom_comp (h : g'.comp g = g'') : (discHom hz).comp (discHom hy) = discHom hxz := by
  subst h
  refine AlgHom.ext fun r => sub_eq_zero.1 (eq_zero_of_forall_mem_discKer z _ fun n => ?_)
  obtain ⟨m₁, h₁, e₁⟩ := exists_discRestrict_discHom hy n
  obtain ⟨m₂, h₂, e₂⟩ := exists_discRestrict_discHom hz n
  obtain ⟨m₃, h₃, e₃⟩ := exists_discRestrict_discHom hxz n
  have hm : m₂ ≫ m₁ = m₃ := by
    refine (cancel_mono (graphsIdeal x ^ (n + 1)).subschemeι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (m₂ ≫ ·) h₁).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) h₃.symm)
    rw [algHomEquivSpec_comp]
    apply pullback.hom_ext <;> simp only [testMap, pullback.map, Category.assoc, Category.comp_id]
    · exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
    · refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
      exact (Category.assoc _ _ _).trans (pullback.lift_snd _ _ _).symm
  rw [mem_discKer, map_sub, sub_eq_zero, AlgHom.comp_apply, e₂, e₁, e₃, ← hm,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The preimage of the punctured disc is the punctured disc. -/
theorem preimage_puncturedDisc_discHom :
    Spec.map (CommRingCat.ofHom (discHom hy).toRingHom) ⁻¹ᵁ
        (show (Spec (discRing x)).Opens from puncturedDisc x) =
      (show (Spec (discRing y)).Opens from puncturedDisc y) := by
  obtain rfl : y = fun j => algHomEquivSpec g ≫ x j := funext hy
  rw [toRingHom_discHom, discRingHom_eq]
  exact preimage_puncturedDisc x (algHomEquivSpec g)

/-- The map of discs gives a map of the functions on the punctured discs. -/
theorem exists_puncturedRingHom : ∃ f : puncturedRing x →+* puncturedRing y,
    f = ((Spec.map (CommRingCat.ofHom (discHom hy).toRingHom)).appLE _ _
      (preimage_puncturedDisc_discHom hy).ge).hom :=
  ⟨_, rfl⟩

/-- The map of the functions on the punctured discs, as a map of rings, kept opaque:
`puncturedRingHom_def` gives it. -/
def puncturedRingHom : puncturedRing x →+* puncturedRing y :=
  (exists_puncturedRingHom hy).choose

/-- The map of the functions on the punctured discs is that induced by the map of discs. -/
theorem puncturedRingHom_def : puncturedRingHom hy =
    ((Spec.map (CommRingCat.ofHom (discHom hy).toRingHom)).appLE _ _
      (preimage_puncturedDisc_discHom hy).ge).hom :=
  (exists_puncturedRingHom hy).choose_spec

/-- The map of the punctured discs extends that of the discs. -/
theorem puncturedRingHom_algebraMap (s : discRing x) :
    puncturedRingHom hy (algebraMap (discRing x) (puncturedRing x) s) =
      algebraMap (discRing y) (puncturedRing y) (discHom hy s) := by
  rw [puncturedRingHom_def, IsAffineOpen.algebraMap_Spec_obj, IsAffineOpen.algebraMap_Spec_obj]
  have h : ((Scheme.ΓSpecIso (discRing x)).inv ≫ (Spec (discRing x)).presheaf.map
        (homOfLE le_top).op) ≫
      (Spec.map (CommRingCat.ofHom (discHom hy).toRingHom)).appLE _ _
        (preimage_puncturedDisc_discHom hy).ge =
      CommRingCat.ofHom (discHom hy).toRingHom ≫ (Scheme.ΓSpecIso (discRing y)).inv ≫
        (Spec (discRing y)).presheaf.map (homOfLE le_top).op := by
    rw [Category.assoc, Scheme.Hom.map_appLE]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (discHom hy).toRingHom))).symm
    exact (Category.assoc _ _ _).symm
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) s

/-- The map of the punctured discs respects the ground field. -/
theorem puncturedRingHom_algebraMap_ground (c : k) :
    puncturedRingHom hy (algebraMap k (puncturedRing x) c) = algebraMap k (puncturedRing y) c := by
  rw [IsScalarTower.algebraMap_apply k (discRing x) (puncturedRing x), puncturedRingHom_algebraMap,
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply k (discRing y) (puncturedRing y)]

/-- The map of the functions on the punctured discs. -/
def puncturedHom : puncturedRing x →ₐ[k] puncturedRing y where
  toRingHom := puncturedRingHom hy
  commutes' := puncturedRingHom_algebraMap_ground hy

/-- The map of the punctured discs extends that of the discs. -/
theorem puncturedHom_algebraMap (s : discRing x) :
    puncturedHom hy (algebraMap (discRing x) (puncturedRing x) s) =
      algebraMap (discRing y) (puncturedRing y) (discHom hy s) :=
  puncturedRingHom_algebraMap hy s

/-- The map of the punctured discs lies over that of the discs. -/
@[reassoc]
theorem puncturedHom_comp_puncturedι :
    algHomEquivSpec (puncturedHom hy) ≫ puncturedι x =
      puncturedι y ≫ algHomEquivSpec (discHom hy) := by
  rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
  exact congrArg algHomEquivSpec (AlgHom.ext fun s => puncturedHom_algebraMap hy s)

/-- The map of the punctured discs lies over that of the complements of the graphs. -/
@[reassoc]
theorem puncturedHom_comp_puncturedToComplement :
    algHomEquivSpec (puncturedHom hy) ≫ puncturedToComplement x =
      puncturedToComplement y ≫ graphsComplementMap (algHomEquivSpec g) x y hy :=
  graphsComplement.hom_ext (by
    rw [Category.assoc, Category.assoc, puncturedToComplement_ι, graphsComplementMap_ι,
      puncturedHom_comp_puncturedι_assoc, discHom_comp_discι, puncturedToComplement_ι_assoc])

include hy hz hxz in
/-- The maps of punctured discs compose. -/
theorem puncturedHom_comp (h : g'.comp g = g'') :
    (puncturedHom hz).comp (puncturedHom hy) = puncturedHom hxz := by
  apply algHomEquivSpec.injective
  have : Mono (puncturedι x) := Over.mono_of_mono_left _
  refine (cancel_mono (puncturedι x)).1 ?_
  rw [algHomEquivSpec_comp, Category.assoc, puncturedHom_comp_puncturedι,
    puncturedHom_comp_puncturedι_assoc, puncturedHom_comp_puncturedι, ← algHomEquivSpec_comp,
    discHom_comp hy hz hxz h]

/-- **Modulo the powers of the ideal of the graphs the functions on the disc change with the
parameters by extension of scalars.** -/
theorem exists_quotient_change_discHom (e : ℕ) :
    letI := g.toRingHom.toAlgebra
    ∃ θ : A ⊗[R] (discRing x ⧸ discKer x 0 ^ e) →+ discRing y ⧸ discKer y 0 ^ e,
      Function.Bijective θ ∧ ∀ b s, θ (b ⊗ₜ Ideal.Quotient.mk _ s) =
        Ideal.Quotient.mk _ (algebraMap A (discRing y) b * discHom hy s) := by
  obtain rfl : y = fun j => algHomEquivSpec g ≫ x j := funext hy
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun c => (g.commutes c).symm
  have key := fun i' hi' => (isDiscInclusion_discInclusion x).exists_quotient_change
    (R' := A) (i' := i') hi' e
  rw [show IsScalarTower.toAlgHom k R A = g from AlgHom.ext fun _ => rfl] at key
  obtain ⟨θ, hθ, hθe⟩ := key _ (isDiscInclusion_discInclusion _)
  refine ⟨θ, hθ, fun b s => (hθe b s).trans ?_⟩
  show _ = Ideal.Quotient.mk _ (algebraMap A _ b * (discHom hy).toRingHom s)
  rw [toRingHom_discHom, discRingHom_eq]
  rfl

/-- Along the identity of the parameters the map of discs is the identity. -/
theorem discHom_id (hxx : ∀ j, x j = algHomEquivSpec (AlgHom.id k R) ≫ x j) :
    discHom hxx = AlgHom.id k (discRing x) := by
  refine AlgHom.ext fun r => sub_eq_zero.1 (eq_zero_of_forall_mem_discKer x _ fun n => ?_)
  obtain ⟨m, h, e⟩ := exists_discRestrict_discHom hxx n
  have hm : m = 𝟙 _ := by
    refine (cancel_mono (graphsIdeal x ^ (n + 1)).subschemeι).1 ?_
    refine h.trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.comp_id _)
    rw [algHomEquivSpec_id]
    apply pullback.hom_ext <;> simp only [testMap, pullback.map, Category.id_comp]
    · exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  rw [mem_discKer, map_sub, sub_eq_zero, AlgHom.id_apply, e, hm, Scheme.Hom.id_appTop,
    CommRingCat.id_apply]

/-- Along the identity of the parameters the map of punctured discs is the identity. -/
theorem puncturedHom_id (hxx : ∀ j, x j = algHomEquivSpec (AlgHom.id k R) ≫ x j) :
    puncturedHom hxx = AlgHom.id k (puncturedRing x) := by
  apply algHomEquivSpec.injective
  have : Mono (puncturedι x) := Over.mono_of_mono_left _
  refine (cancel_mono (puncturedι x)).1 ?_
  rw [puncturedHom_comp_puncturedι, discHom_id hxx, algHomEquivSpec_id, algHomEquivSpec_id,
    Category.comp_id, Category.id_comp]

end ClassicalLanglands
