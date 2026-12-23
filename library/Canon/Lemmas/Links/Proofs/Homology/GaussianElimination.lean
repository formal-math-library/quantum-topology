import Canon.Lemmas.Homology.MatchingSplitting
import Canon.Published.Homology.EliminationEquiv
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Gaussian elimination for modules with a differential

`Published.Homology.GaussianElimination` is the data of a Gaussian elimination on a complex in an
additive category: a splitting of every object into three summands such that the component of the
differential from the first summand to the second is an isomorphism.
`MatchingSplitting.IsCancellation` states the hypotheses of the elimination for a single module with
an endomorphism `d` such that `d ∘ d = 0`. There the splitting is given by two orthogonal
projections, and the inverse of the isomorphism by an endomorphism of the module.

A module with such an endomorphism is a complex with a single object, and for these complexes the
two notions agree: projections and an inverse satisfy the hypotheses exactly when they belong to an
elimination, and an elimination is determined by its projections up to isomorphism of the summands.

## Main definitions

* `Published.Links.GaussianElimination.toComplex`: a module with an endomorphism `d`, `d ∘ d = 0`,
  as a complex.
* `Published.Links.GaussianElimination.ofCancellation`: the elimination given by two projections and
  an inverse.

## Main results

* `Published.Links.GaussianElimination.isCancellation_iff`: the two notions agree.
* `Published.Links.GaussianElimination.exists_split_eq`: an elimination is determined by its
  projections.
-/

open CategoryTheory Limits
open MatchingSplitting (pW)

noncomputable section

namespace Published.Links.GaussianElimination

universe v u w

section General

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex V c}
  (S : Published.Homology.GaussianElimination K)

/-- The projection of an object of the complex onto the summand `source i`. -/
def idemSource (i : ι) : K.X i ⟶ K.X i := S.projSource i ≫ S.inclSource i

/-- The projection of an object of the complex onto the summand `target i`. -/
def idemTarget (i : ι) : K.X i ⟶ K.X i := S.projTarget i ≫ S.inclTarget i

/-- The inverse of the cancelled isomorphism, as a morphism between the objects of the complex. -/
def inverse (i j : ι) : K.X j ⟶ K.X i := S.projTarget j ≫ S.phiInv i j ≫ S.inclSource i

/-- The inverse, followed by the differential, is the identity on the summand `target`. -/
theorem inverse_d_idemTarget {i j : ι} (h : c.Rel i j) :
    inverse S i j ≫ K.d i j ≫ idemTarget S j = idemTarget S j := by
  have h1 := S.phiInv_phi j
  rw [c.prev_eq' h, S.phi_eq] at h1
  simp only [inverse, idemTarget, Category.assoc]
  rw [reassoc_of% h1]

/-- The differential, followed by the inverse, is the identity on the summand `source`. -/
theorem idemSource_d_inverse {i j : ι} (h : c.Rel i j) :
    idemSource S i ≫ K.d i j ≫ inverse S i j = idemSource S i := by
  have h1 := S.phi_phiInv i
  rw [c.next_eq' h, S.phi_eq] at h1
  simp only [Category.assoc] at h1
  simp only [inverse, idemSource, Category.assoc]
  rw [reassoc_of% h1]

/-- An object of the complex is split by the projections onto its three summands. -/
theorem projRest_inclRest (i : ι) :
    S.projRest i ≫ S.inclRest i = 𝟙 _ - idemSource S i - idemTarget S i := by
  rw [← S.total i, idemSource, idemTarget]
  abel

variable {S} {S' : Published.Homology.GaussianElimination K}

/-- **An elimination is determined by its projections.** If two eliminations on a complex have the
same projections onto the summands that are cancelled, there are isomorphisms of their summands that
carry one splitting to the other. -/
theorem exists_split_eq (hs : ∀ i, idemSource S i = idemSource S' i)
    (ht : ∀ i, idemTarget S i = idemTarget S' i) (i : ι) :
    ∃ (a : S.source i ≅ S'.source i) (b : S.target i ≅ S'.target i) (e : S.rest i ≅ S'.rest i),
      S'.split i = S.split i ≪≫ biprod.mapIso a (biprod.mapIso b e) := by
  have hr : S.projRest i ≫ S.inclRest i = S'.projRest i ≫ S'.inclRest i := by
    rw [projRest_inclRest, projRest_inclRest, hs, ht]
  have hs' := hs i
  have ht' := ht i
  rw [idemSource, idemSource] at hs'
  rw [idemTarget, idemTarget] at ht'
  refine ⟨⟨S.inclSource i ≫ S'.projSource i, S'.inclSource i ≫ S.projSource i, ?_, ?_⟩,
    ⟨S.inclTarget i ≫ S'.projTarget i, S'.inclTarget i ≫ S.projTarget i, ?_, ?_⟩,
    ⟨S.inclRest i ≫ S'.projRest i, S'.inclRest i ≫ S.projRest i, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← Category.assoc (S'.projSource i), ← hs']
    simp
  · rw [Category.assoc, ← Category.assoc (S.projSource i), hs']
    simp
  · rw [Category.assoc, ← Category.assoc (S'.projTarget i), ← ht']
    simp
  · rw [Category.assoc, ← Category.assoc (S.projTarget i), ht']
    simp
  · rw [Category.assoc, ← Category.assoc (S'.projRest i), ← hr]
    simp
  · rw [Category.assoc, ← Category.assoc (S.projRest i), hr]
    simp
  · have h1 : S'.projSource i = S.projSource i ≫ S.inclSource i ≫ S'.projSource i := by
      rw [← Category.assoc, hs']
      simp
    have h2 : S'.projTarget i = S.projTarget i ≫ S.inclTarget i ≫ S'.projTarget i := by
      rw [← Category.assoc, ht']
      simp
    have h3 : S'.projRest i = S.projRest i ≫ S.inclRest i ≫ S'.projRest i := by
      rw [← Category.assoc, hr]
      simp
    refine Iso.ext (biprod.hom_ext _ _ ?_ (biprod.hom_ext _ _ ?_ ?_))
    · refine h1.trans ?_
      simp [Published.Homology.GaussianElimination.projSource]
    · refine ((Category.assoc _ _ _).trans h2).trans ?_
      simp [Published.Homology.GaussianElimination.projTarget]
    · refine ((Category.assoc _ _ _).trans h3).trans ?_
      simp [Published.Homology.GaussianElimination.projRest]

end General

section Module

variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C]

/-- A module with an endomorphism `d` such that `d ∘ d = 0`, as a complex with a single object. -/
def toComplex (d : C →ₗ[R] C) (hd : ∀ x, d (d x) = 0) :
    HomologicalComplex (ModuleCat.{v} R) (ComplexShape.refl Unit) where
  X _ := ModuleCat.of R C
  d _ _ := ModuleCat.ofHom d
  shape i j h := absurd (Subsingleton.elim i j) h
  d_comp_d' _ _ _ _ _ := ModuleCat.hom_ext (LinearMap.ext hd)

variable {d pU pV ψ : C →ₗ[R] C}

/-- The projections and the inverse of an elimination on a complex with a single object satisfy
`MatchingSplitting.IsCancellation`. -/
theorem isCancellation (hd : ∀ x, d (d x) = 0)
    (S : Published.Homology.GaussianElimination (toComplex d hd)) :
    MatchingSplitting.IsCancellation d (idemSource S ()).hom (idemTarget S ()).hom
      (inverse S () ()).hom where
  sq := hd
  idemU x := by
    have h : idemSource S () ≫ idemSource S () = idemSource S () := by simp [idemSource]
    exact congrArg (fun f => f.hom x) h
  idemV x := by
    have h : idemTarget S () ≫ idemTarget S () = idemTarget S () := by simp [idemTarget]
    exact congrArg (fun f => f.hom x) h
  pU_pV x := by
    have h : idemTarget S () ≫ idemSource S () = 0 := by simp [idemTarget, idemSource]
    exact congrArg (fun f => f.hom x) h
  pV_pU x := by
    have h : idemSource S () ≫ idemTarget S () = 0 := by simp [idemTarget, idemSource]
    exact congrArg (fun f => f.hom x) h
  ψ_mem x := by
    have h : inverse S () () ≫ idemSource S () = inverse S () () := by simp [inverse, idemSource]
    exact congrArg (fun f => f.hom x) h
  ψ_pV x := by
    have h : idemTarget S () ≫ inverse S () () = inverse S () () := by simp [inverse, idemTarget]
    exact congrArg (fun f => f.hom x) h
  d_ψ x := congrArg (fun f => f.hom x) (inverse_d_idemTarget S (i := ()) (j := ()) rfl)
  ψ_d x := congrArg (fun f => f.hom x) (idemSource_d_inverse S (i := ()) (j := ()) rfl)

/-- The composite of two maps vanishes if the second one vanishes on the range of the first. -/
theorem subtype_comp_rangeRestrict_eq_zero {f g : C →ₗ[R] C} (h : ∀ x, f (g x) = 0) :
    ModuleCat.ofHom (LinearMap.range g).subtype ≫ ModuleCat.ofHom f.rangeRestrict = 0 := by
  ext ⟨_, x, rfl⟩
  exact h x

/-- An idempotent is the identity on its range. -/
theorem subtype_comp_rangeRestrict_eq_id {f : C →ₗ[R] C} (h : ∀ x, f (f x) = f x) :
    ModuleCat.ofHom (LinearMap.range f).subtype ≫ ModuleCat.ofHom f.rangeRestrict = 𝟙 _ := by
  ext ⟨_, x, rfl⟩
  exact h x

/-- The splitting of a module into the three parts of a cancellation. -/
def split (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    ModuleCat.of R C ≅ ModuleCat.of R (LinearMap.range pU) ⊞ ModuleCat.of R (LinearMap.range pV) ⊞
      ModuleCat.of R (LinearMap.range (pW pU pV)) where
  hom := biprod.lift (ModuleCat.ofHom pU.rangeRestrict)
    (biprod.lift (ModuleCat.ofHom pV.rangeRestrict) (ModuleCat.ofHom (pW pU pV).rangeRestrict))
  inv := biprod.desc (ModuleCat.ofHom (LinearMap.range pU).subtype)
    (biprod.desc (ModuleCat.ofHom (LinearMap.range pV).subtype)
      (ModuleCat.ofHom (LinearMap.range (pW pU pV)).subtype))
  hom_inv_id := by
    rw [biprod.lift_desc, biprod.lift_desc]
    ext x
    change pU x + (pV x + (x - pU x - pV x)) = x
    abel
  inv_hom_id := by
    have h1 : ∀ x, pW pU pV (pV x) = 0 := fun x => by
      rw [MatchingSplitting.pW_apply, h.pU_pV, h.idemV, sub_zero, sub_self]
    refine biprod.hom_ext' _ _ ?_ (biprod.hom_ext' _ _ ?_ ?_) <;>
      refine biprod.hom_ext _ _ ?_ (biprod.hom_ext _ _ ?_ ?_) <;>
      simp [subtype_comp_rangeRestrict_eq_zero, subtype_comp_rangeRestrict_eq_id, h.idemU, h.idemV,
        h.pU_pV, h.pV_pU, h.pU_pW, h.pV_pW, h.pW_pU, h.pW_pW, h1]

/-- The inverse of the cancelled isomorphism, as a map between the two parts that are cancelled. -/
def restrictInverse (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    LinearMap.range pV →ₗ[R] LinearMap.range pU :=
  (ψ ∘ₗ (LinearMap.range pV).subtype).codRestrict _ fun x => ⟨ψ x, h.ψ_mem x⟩

/-- The component of the splitting in the first part. -/
theorem split_hom_fst (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    (split h).hom ≫ biprod.fst = ModuleCat.ofHom pU.rangeRestrict := by
  simp [split]

/-- The component of the splitting in the second part. -/
theorem split_hom_snd_fst (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    (split h).hom ≫ biprod.snd ≫ biprod.fst = ModuleCat.ofHom pV.rangeRestrict := by
  simp [split]

/-- The inclusion of the first part. -/
theorem inl_split_inv (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    biprod.inl ≫ (split h).inv = ModuleCat.ofHom (LinearMap.range pU).subtype := by
  simp [split]

/-- The inclusion of the second part. -/
theorem inl_inr_split_inv (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    biprod.inl ≫ biprod.inr ≫ (split h).inv = ModuleCat.ofHom (LinearMap.range pV).subtype := by
  simp [split]

/-- The component of the differential between the two parts that are cancelled. -/
theorem phi_split (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    biprod.inl ≫ (split h).inv ≫ ModuleCat.ofHom d ≫ (split h).hom ≫ biprod.snd ≫ biprod.fst =
      ModuleCat.ofHom (pV.rangeRestrict ∘ₗ d ∘ₗ (LinearMap.range pU).subtype) := by
  rw [split_hom_snd_fst, ← Category.assoc, inl_split_inv]
  rfl

/-- The component of the differential, followed by `restrictInverse`, is the identity. -/
theorem phi_split_comp (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    ModuleCat.ofHom (pV.rangeRestrict ∘ₗ d ∘ₗ (LinearMap.range pU).subtype) ≫
      ModuleCat.ofHom (restrictInverse h) = 𝟙 _ := by
  ext ⟨_, x, rfl⟩
  change ψ (pV (d (pU x))) = pU x
  rw [h.ψ_pV, h.ψ_d]

/-- The map `restrictInverse`, followed by the component of the differential, is the identity. -/
theorem comp_phi_split (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    ModuleCat.ofHom (restrictInverse h) ≫
      ModuleCat.ofHom (pV.rangeRestrict ∘ₗ d ∘ₗ (LinearMap.range pU).subtype) = 𝟙 _ := by
  ext ⟨_, x, rfl⟩
  change pV (d (ψ (pV x))) = pV x
  rw [h.d_ψ, h.idemV]

/-- The elimination on a module with a differential that is given by two projections and an inverse
with the property `MatchingSplitting.IsCancellation`. -/
def ofCancellation (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    Published.Homology.GaussianElimination (toComplex d h.sq) where
  source _ := ModuleCat.of R (LinearMap.range pU)
  target _ := ModuleCat.of R (LinearMap.range pV)
  rest _ := ModuleCat.of R (LinearMap.range (pW pU pV))
  split _ := split h
  isIso _ _ _ := by
    refine ⟨ModuleCat.ofHom (restrictInverse h), ?_, ?_⟩
    · exact (congrArg (· ≫ _) (phi_split h)).trans (phi_split_comp h)
    · exact (congrArg (_ ≫ ·) (phi_split h)).trans (comp_phi_split h)
  isZero_source _ h := absurd rfl (h ())
  isZero_target _ h := absurd rfl (h ())

/-- The inverse of the cancelled isomorphism of `ofCancellation`. -/
theorem phiInv_ofCancellation (h : MatchingSplitting.IsCancellation d pU pV ψ) :
    (ofCancellation h).phiInv () () = ModuleCat.ofHom (restrictInverse h) := by
  have : IsIso ((ofCancellation h).phi () ()) := (ofCancellation h).isIso () () rfl
  rw [Published.Homology.GaussianElimination.phiInv, dif_pos this]
  exact IsIso.inv_eq_of_hom_inv_id ((congrArg (· ≫ _) (phi_split h)).trans (phi_split_comp h))

/-- **The two notions of Gaussian elimination agree for modules with a differential.** The maps `d`,
`pU`, `pV` and `ψ` satisfy `MatchingSplitting.IsCancellation` exactly when `d ∘ d = 0` and the
complex with the differential `d` has an elimination `Published.Homology.GaussianElimination` for
which `pU` and `pV` are the projections onto the two summands that are cancelled and `ψ` is the
inverse of the cancelled isomorphism. By `exists_split_eq` the elimination is unique up to
isomorphism. -/
theorem isCancellation_iff :
    MatchingSplitting.IsCancellation d pU pV ψ ↔
      ∃ (hd : ∀ x, d (d x) = 0) (S : Published.Homology.GaussianElimination (toComplex d hd)),
        (idemSource S ()).hom = pU ∧ (idemTarget S ()).hom = pV ∧ (inverse S () ()).hom = ψ := by
  constructor
  · intro h
    refine ⟨h.sq, ofCancellation h, ?_, ?_, ?_⟩
    · exact congrArg ModuleCat.Hom.hom
        (congrArg₂ (· ≫ ·) (split_hom_fst h) (inl_split_inv h))
    · exact congrArg ModuleCat.Hom.hom
        (congrArg₂ (· ≫ ·) (split_hom_snd_fst h) (inl_inr_split_inv h))
    · refine (congrArg ModuleCat.Hom.hom (congrArg₂ (· ≫ ·) (split_hom_snd_fst h)
        (congrArg₂ (· ≫ ·) (phiInv_ofCancellation h) (inl_split_inv h)))).trans ?_
      exact LinearMap.ext h.ψ_pV
  · rintro ⟨hd, S, rfl, rfl, rfl⟩
    exact isCancellation hd S

end Module

end Published.Links.GaussianElimination
