import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartBaseChange
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site

/-!
# Fibre products of smooth schemes

Let `r : A → C` be a map of algebras. A smooth scheme over the spectrum of `A` has a fibre product
with the spectrum of `C`. It is smooth over the spectrum of `C`. If `r` is smooth, then this functor
is right adjoint to the composition with the map of spectra, so it is continuous.

## Main definitions

* `RefinedNotions.FibreProduct f r`: the functions on a fibre product.
* `RefinedNotions.baseChange F r`: the functor.
* `RefinedNotions.baseChangeAdjunction`: the adjunction.
-/

open CategoryTheory Functor WebsterWilliamson QuotientStack LisseEtale TensorProduct
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

section Pushout

variable {k A R C D : Type} [CommRing k] [CommRing A] [CommRing R] [CommRing C] [CommRing D]
  [Algebra k A] [Algebra k R] [Algebra k C] [Algebra k D] (f : A →ₐ[k] R) (r : A →ₐ[k] C)

/-- The relations between functions on a fibre product of two schemes over the spectrum of `A`. -/
def fibreRelations : Ideal (R ⊗[k] C) :=
  Ideal.span (Set.range fun x ↦ f x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] r x)

/-- The functions on a fibre product over the spectrum of `A`. -/
abbrev FibreProduct : Type := (R ⊗[k] C) ⧸ fibreRelations f r

namespace FibreProduct

/-- The functions on the first factor. -/
def inl : R →ₐ[k] FibreProduct f r :=
  (Ideal.Quotient.mkₐ k _).comp Algebra.TensorProduct.includeLeft

/-- The functions on the second factor. -/
def inr : C →ₐ[k] FibreProduct f r :=
  (Ideal.Quotient.mkₐ k _).comp Algebra.TensorProduct.includeRight

theorem inl_comp : (inl f r).comp f = (inr f r).comp r :=
  AlgHom.ext fun x ↦ Ideal.Quotient.eq.2 (Ideal.subset_span ⟨x, rfl⟩)

theorem finiteType_inl [Algebra.FiniteType k C] : (inl f r).toRingHom.FiniteType :=
  .comp (.of_surjective _ Ideal.Quotient.mk_surjective)
    (RingHom.finiteType_algebraMap.2 (inferInstanceAs (Algebra.FiniteType R (R ⊗[k] C))))

variable {f r}

/-- Two maps from the functions on the factors that agree on the spectrum of `A`. -/
def desc (u : R →ₐ[k] D) (v : C →ₐ[k] D) (h : u.comp f = v.comp r) : FibreProduct f r →ₐ[k] D :=
  Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.productMap u v) fun a ha ↦ by
    refine (Ideal.span_le (I := RingHom.ker (Algebra.TensorProduct.productMap u v))).2 ?_ ha
    rintro _ ⟨x, rfl⟩
    have h' : u (f x) = v (r x) := congr($h x)
    simp [h']

variable {u : R →ₐ[k] D} {v : C →ₐ[k] D} (h : u.comp f = v.comp r)

theorem desc_comp_inl : (desc u v h).comp (inl f r) = u :=
  Algebra.TensorProduct.productMap_left u v

theorem desc_comp_inl_comp {E : Type} [CommRing E] [Algebra k E] (s : E →ₐ[k] R) :
    (desc u v h).comp ((inl f r).comp s) = u.comp s := by
  rw [← AlgHom.comp_assoc, desc_comp_inl]

theorem desc_comp_inr : (desc u v h).comp (inr f r) = v :=
  Algebra.TensorProduct.productMap_right u v

theorem hom_ext {u v : FibreProduct f r →ₐ[k] D} (h : u.comp (inl f r) = v.comp (inl f r))
    (h' : u.comp (inr f r) = v.comp (inr f r)) : u = v :=
  Ideal.Quotient.algHom_ext _ (Algebra.TensorProduct.ext' fun a b ↦ by
    have e : a ⊗ₜ[k] b = a ⊗ₜ 1 * 1 ⊗ₜ b := by simp
    rw [e, map_mul, map_mul]
    exact congr_arg₂ _ congr($h a) congr($h' b))

section Graph

variable {v : C →ₐ[k] R} (h : v.comp r = f)

/-- The graph of a map from the first factor to the second one. -/
def graph : FibreProduct f r →ₐ[k] R :=
  desc (.id k R) v ((AlgHom.id_comp f).trans h.symm)

theorem graph_comp_inl : (graph h).comp (inl f r) = .id k R :=
  desc_comp_inl _

theorem graph_comp_inr : (graph h).comp (inr f r) = v :=
  desc_comp_inr _

theorem graph_comp_inl_comp {E : Type} [CommRing E] [Algebra k E] (s : E →ₐ[k] R) :
    (graph h).comp ((inl f r).comp s) = s := by
  rw [← AlgHom.comp_assoc, graph_comp_inl, AlgHom.id_comp]

end Graph

variable {R' R'' : Type} [CommRing R'] [CommRing R''] [Algebra k R'] [Algebra k R'']
  {f' : A →ₐ[k] R'} {f'' : A →ₐ[k] R''} {g : R →ₐ[k] R'} (hg : g.comp f = f')

include hg in
theorem map_fibreRelations :
    (fibreRelations f r).map (Algebra.TensorProduct.map g (.id k C)) = fibreRelations f' r := by
  have h (x : A) : Algebra.TensorProduct.map g (.id k C) (f x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] r x) =
      f' x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] r x := by
    simp [← hg]
  rw [fibreRelations, Ideal.map_span, ← Set.range_comp]
  exact congrArg (Ideal.span <| Set.range ·) (funext h)

variable (r) in
/-- The map of functions on fibre products for a map of first factors. -/
def map : FibreProduct f r →ₐ[k] FibreProduct f' r :=
  Ideal.quotientMapₐ _ (Algebra.TensorProduct.map g (.id k C))
    (Ideal.map_le_iff_le_comap.1 (map_fibreRelations hg).le)

theorem map_comp_inl : (map r hg).comp (inl f r) = (inl f' r).comp g :=
  AlgHom.ext fun x ↦ congrArg (Ideal.Quotient.mk _) (by simp)

theorem map_comp_inl_comp {E : Type} [CommRing E] [Algebra k E] {s : E →ₐ[k] R} {s' : E →ₐ[k] R'}
    (hs : g.comp s = s') : (map r hg).comp ((inl f r).comp s) = (inl f' r).comp s' := by
  rw [← AlgHom.comp_assoc, map_comp_inl, AlgHom.comp_assoc, hs]

theorem map_comp_inr : (map r hg).comp (inr f r) = inr f' r :=
  AlgHom.ext fun x ↦ congrArg (Ideal.Quotient.mk _) (by simp)

/-- An étale map of first factors gives an étale map of fibre products. -/
theorem etale_map (h : g.toRingHom.Etale) : (map r hg).toRingHom.Etale := by
  refine etale_quotientMap (f := (Algebra.TensorProduct.map g (.id k C)).toRingHom) ?_
    (map_fibreRelations hg)
  let : Algebra R R' := g.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
  let : Algebra (R ⊗[k] C) (R' ⊗[k] C) :=
    (Algebra.TensorProduct.map g (.id k C)).toRingHom.toAlgebra
  have : IsScalarTower R (R ⊗[k] C) (R' ⊗[k] C) := .of_algebraMap_eq fun x ↦
    ((Algebra.TensorProduct.map_tmul g (.id k C) x 1).trans (congrArg _ (map_one _))).symm
  have := @Algebra.IsPushout.tensorProduct_tensorProduct k C R R' _ _ _ _ _ _ _ _ _ _ this
    (RingHom.ext fun c ↦ (Algebra.TensorProduct.map_tmul g (.id k C) 1 c).trans
      (congrArg (· ⊗ₜ[k] c) (map_one g)))
  exact RingHom.Etale.isStableUnderBaseChange R R' (R ⊗[k] C) (R' ⊗[k] C) h

theorem map_eq_id {g : R →ₐ[k] R} (hg : g.comp f = f) (h : g = .id k R) :
    map r hg = .id k _ := by
  subst h
  exact hom_ext (map_comp_inl _) (map_comp_inr _)

theorem graph_comp_map {v : C →ₐ[k] R} {v' : C →ₐ[k] R'} (h : v.comp r = f) (h' : v'.comp r = f')
    (hv : g.comp v = v') : (graph h').comp (map r hg) = g.comp (graph h) := by
  refine hom_ext ?_ ?_
  · rw [AlgHom.comp_assoc, map_comp_inl, ← AlgHom.comp_assoc, graph_comp_inl, AlgHom.comp_assoc,
      graph_comp_inl, AlgHom.id_comp, AlgHom.comp_id]
  · rw [AlgHom.comp_assoc, map_comp_inr, AlgHom.comp_assoc, graph_comp_inr, graph_comp_inr, hv]

theorem map_comp {g' : R' →ₐ[k] R''} (hg' : g'.comp f' = f'') :
    map r (g := g'.comp g) (by rw [AlgHom.comp_assoc, hg, hg']) = (map r hg').comp (map r hg) := by
  refine hom_ext ?_ ?_
  · rw [map_comp_inl, AlgHom.comp_assoc, map_comp_inl, ← AlgHom.comp_assoc (map r hg'),
      map_comp_inl, AlgHom.comp_assoc]
  · rw [map_comp_inr, AlgHom.comp_assoc, map_comp_inr, map_comp_inr]

end FibreProduct

end Pushout

open FibreProduct

variable {k : Type} [Field k] (F : Type) [Field F] [Algebra k F] [Algebra.IsSeparable k F]
  {A C : Type} [CommRing A] [CommRing C] [Algebra k A] [Algebra k C] (r : A →ₐ[k] C)

/-- A fibre product of smooth schemes is smooth. -/
theorem isSmooth_inr {R : Type} [CommRing R] [Algebra k R] {f : A →ₐ[k] R}
    (hf : IsSmooth (S := affineStack k A) f) : IsSmooth (S := affineStack k C) (inr f r) := by
  intro D _ _ N hN (y : C →ₐ[k] D) g _ (h : g.comp (inr f r) = (Ideal.Quotient.mkₐ k N).comp y)
  obtain ⟨g₀, -, h₁, -, (h₂ : g₀.comp f = y.comp r)⟩ := hf D N hN (y.comp r) (g.comp (inl f r)) ⟨⟩
    ((AlgHom.comp_assoc ..).trans ((congrArg g.comp (inl_comp f r)).trans
      ((AlgHom.comp_assoc ..).symm.trans (congrArg (AlgHom.comp · r) h))))
  refine ⟨desc g₀ y h₂, ⟨⟩, hom_ext ?_ ?_, rfl, desc_comp_inr h₂⟩
  · rw [AlgHom.comp_assoc, desc_comp_inl, h₁]
  · rw [AlgHom.comp_assoc, desc_comp_inr, h]

variable [Algebra.FiniteType k C]

/-- The fibre product of a smooth scheme over the spectrum of `A` with the spectrum of `C`. -/
def baseChangeObj (p : LisseEtale (affineStack k A) F) : LisseEtale (affineStack k C) F :=
  ⟨⟨.of k (FibreProduct p.ofAffine r), (inl p.ofAffine r).comp p.structureMap, inr p.ofAffine r⟩,
    .comp (finiteType_inl _ r) p.finiteType, isSmooth_inr r p.isSmooth⟩

variable {F} in
/-- The map of fibre products for a map of schemes. -/
def baseChangeHom {p q : LisseEtale (affineStack k A) F} (f : p ⟶ q) :
    baseChangeObj F r p ⟶ baseChangeObj F r q :=
  .mk (p := baseChangeObj F r p) (q := baseChangeObj F r q)
    (FibreProduct.map r (algHom_comp_ofAffine f)) (map_comp_inl_comp _ f.comp_structureMap) 1
      (map_comp_inr (algHom_comp_ofAffine f)).symm

/-- Fibre products with the spectrum of `C`. -/
def baseChange : LisseEtale (affineStack k A) F ⥤ LisseEtale (affineStack k C) F where
  obj := baseChangeObj F r
  map := baseChangeHom r
  map_id p := Hom.ext (map_eq_id (algHom_comp_ofAffine (𝟙 p)) rfl) rfl
  map_comp f g := Hom.ext (FibreProduct.map_comp (algHom_comp_ofAffine g)
    (algHom_comp_ofAffine f)) ((mul_one _).trans (map_one (mapGroup (S := affineStack k C) _))).symm

/-- Fibre products commute with the conjugation by an automorphism of the field. -/
def baseChangeConj (σ : F ≃ₐ[k] F) :
    baseChange F r ⋙ LisseEtale.conj σ ≅ LisseEtale.conj σ ⋙ baseChange F r :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

section Adjunction

variable {r} (hr : r.toRingHom.FormallySmooth)

/-- The projection of a fibre product to the first factor. -/
def fibreProj (p : LisseEtale (affineStack k A) F) :
    (lisseMap F (isSmooth_affineMap hr)).obj ((baseChange F r).obj p) ⟶ p :=
  .mk (p := (lisseMap F (isSmooth_affineMap hr)).obj ((baseChange F r).obj p))
    (inl p.ofAffine r) rfl 1 (inl_comp p.ofAffine r).symm

variable {F}

/-- The map to a fibre product for a map to the first factor. -/
def homOfProj {q : LisseEtale (affineStack k C) F} {p : LisseEtale (affineStack k A) F}
    (f : (lisseMap F (isSmooth_affineMap hr)).obj q ⟶ p) : q ⟶ baseChangeObj F r p :=
  have h : f.algHom.comp p.ofAffine = q.ofAffine.comp r := algHom_comp_ofAffine f
  .mk (q := baseChangeObj F r p) (desc f.algHom q.ofAffine h)
    ((desc_comp_inl_comp h p.structureMap).trans f.comp_structureMap) 1 (desc_comp_inr h).symm

theorem algHom_homOfProj_comp_inl {q : LisseEtale (affineStack k C) F}
    {p : LisseEtale (affineStack k A) F} (f : (lisseMap F (isSmooth_affineMap hr)).obj q ⟶ p) :
    (homOfProj hr f).algHom.comp (inl p.ofAffine r) = f.algHom :=
  have h : f.algHom.comp p.ofAffine = q.ofAffine.comp r := algHom_comp_ofAffine f
  desc_comp_inl h

/-- A map to a fibre product is given by the map to the first factor. -/
theorem hom_ext_baseChange {q : LisseEtale (affineStack k C) F} {p : LisseEtale (affineStack k A) F}
    {f g : q ⟶ (baseChange F r).obj p}
    (h : f.algHom.comp (inl p.ofAffine r) = g.algHom.comp (inl p.ofAffine r)) : f = g :=
  Hom.ext (hom_ext h ((algHom_comp_ofAffine f).trans (algHom_comp_ofAffine g).symm)) rfl

/-- Maps to a fibre product over the spectrum of `C`. -/
def baseChangeHomEquiv (q : LisseEtale (affineStack k C) F) (p : LisseEtale (affineStack k A) F) :
    ((lisseMap F (isSmooth_affineMap hr)).obj q ⟶ p) ≃ (q ⟶ (baseChange F r).obj p) where
  toFun := homOfProj hr
  invFun g := (lisseMap F (isSmooth_affineMap hr)).map g ≫ fibreProj F hr p
  left_inv f := Hom.ext (algHom_homOfProj_comp_inl hr f) rfl
  right_inv _ := hom_ext_baseChange (algHom_homOfProj_comp_inl hr _)

/-- The fibre product is right adjoint to the composite with the map to the spectrum of `A`. -/
def baseChangeAdjunction : lisseMap F (isSmooth_affineMap hr) ⊣ baseChange F r :=
  .mkOfHomEquiv
    { homEquiv := baseChangeHomEquiv hr
      homEquiv_naturality_left_symm _ _ := Hom.ext rfl rfl
      homEquiv_naturality_right f g := hom_ext_baseChange (by
        refine (algHom_homOfProj_comp_inl hr (f ≫ g)).trans (Eq.symm ?_)
        exact (congrArg (homOfProj hr f).algHom.comp (map_comp_inl (algHom_comp_ofAffine g))).trans
          (congrArg (AlgHom.comp · g.algHom) (algHom_homOfProj_comp_inl hr f))) }

include hr in
theorem isContinuous_baseChange : (baseChange F r).IsContinuous
    (lisseEtaleTopology (affineStack k A) F) (lisseEtaleTopology (affineStack k C) F) :=
  (baseChangeAdjunction hr).isContinuous_of_isCocontinuous _ _

/-- The projections of the fibre products to the first factors. -/
def baseChangeProj : baseChange F r ⋙ lisseMap F (isSmooth_affineMap hr) ⟶ 𝟭 _ where
  app := fibreProj F hr
  naturality _ _ f := Hom.ext (map_comp_inl (algHom_comp_ofAffine f)) rfl

end Adjunction

end RefinedNotions
