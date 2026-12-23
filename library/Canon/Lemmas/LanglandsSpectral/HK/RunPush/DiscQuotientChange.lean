import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscRepeated
import Canon.Lemmas.LanglandsStatement.Hecke.DiscBaseChange

/-!
# Functions on discs without punctures along maps onto all their points

For a map of discs without punctures that takes every point to a point of the smaller disc, the
image of the ideal of the graphs contains a power of the ideal of the graphs there and is
contained in it, and modulo its powers the functions change by extension of scalars along the
map of algebras.

## Main results

* `LanglandsSpectral.map_graphsFunctionsIdeal_le`
* `LanglandsSpectral.exists_pow_graphsFunctionsIdeal_le`
* `LanglandsSpectral.exists_quotient_change_functions`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
open ClassicalLanglands LanglandsStatement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D D' : PuncturedDiscData X} (f : D ⟶ D')

/-- Restriction of functions on discs, read on the rings of the discs. -/
theorem functionsMap_toPuncturedAt (r : discRing D.tuple) :
    (PuncturedDiscData.functionsFunctor.map f).hom
        ((toPuncturedAt D.tuple D.puncturedLabels).hom r) =
      (toPuncturedAt D'.tuple D'.puncturedLabels).hom
        ((PuncturedDiscData.isSubtuple f).discMap.hom r) := by
  have h : toPuncturedAt D.tuple D.puncturedLabels ≫ PuncturedDiscData.functionsMap f =
      (PuncturedDiscData.isSubtuple f).discMap ≫
        toPuncturedAt D'.tuple D'.puncturedLabels :=
    ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap
      (PuncturedDiscData.puncturedAt_le f)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r

/-- The image of the ideal of the graphs is that of the rings of the discs. -/
theorem map_graphsFunctionsIdeal_eq :
    (graphsFunctionsIdeal D).map (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom =
      ((discKer D.tuple 0).map (PuncturedDiscData.isSubtuple f).discMap.hom).map
        (toPuncturedAt D'.tuple D'.puncturedLabels).hom := by
  rw [Ideal.map_map, Ideal.map_map]
  exact congrArg (fun φ => Ideal.map φ (discKer D.tuple 0))
    (RingHom.ext (functionsMap_toPuncturedAt f))

/-- The ideal of the graphs goes into that of the smaller disc. -/
theorem map_graphsFunctionsIdeal_le :
    (graphsFunctionsIdeal D).map (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom ≤
      graphsFunctionsIdeal D' := by
  rw [map_graphsFunctionsIdeal_eq]
  refine Ideal.map_mono (Ideal.map_le_iff_le_comap.2 fun r hr => ?_)
  rw [Ideal.mem_comap, RingHom.mem_ker, (PuncturedDiscData.isSubtuple f).discRestrict_discMap,
    (mem_discKer D.tuple).1 hr, map_zero]

/-- **A power of the ideal of the graphs lies in the image of that upstairs** when every point
goes to a point. -/
theorem exists_pow_graphsFunctionsIdeal_le
    (hcov : ∀ p ∈ D.points, testHom f.map ≫ p ∈ D'.points) :
    ∃ c, graphsFunctionsIdeal D' ^ c ≤
      (graphsFunctionsIdeal D).map (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom := by
  classical
  let h := PuncturedDiscData.isSubtuple f
  let σ : {p // p ∈ D.points} → {q // q ∈ D'.points} := fun p =>
    ⟨testHom f.map ≫ p.1, hcov p.1 p.2⟩
  refine ⟨Fintype.card {p // p ∈ D.points}, ?_⟩
  rw [map_graphsFunctionsIdeal_eq, graphsFunctionsIdeal, ← Ideal.map_pow]
  refine Ideal.map_mono (le_trans ?_ (Ideal.map_mono (prod_pointDiscIdeal_le D.tuple)))
  rw [show Ideal.map h.discMap.hom (∏ p, pointDiscIdeal D.tuple p) =
    ∏ p, Ideal.map h.discMap.hom (pointDiscIdeal D.tuple p) from
      map_prod (Ideal.mapHom h.discMap.hom) _ _, Finset.prod_congr rfl fun p _ =>
    h.map_pointDiscIdeal (i := p) (j := σ p) rfl, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun p _ r hr => ?_
  rw [pointDiscIdeal, Ideal.mem_comap, RingHom.mem_ker.1 hr]
  exact zero_mem _

section Rings

variable {R : Type u} [CommRing R] [Algebra k R] {R' : Type u} [CommRing R'] [Algebra k R']
  [Algebra R R'] [IsScalarTower k R R'] {I J : Type u} [Fintype I] [Fintype J]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {x' : J → ((Spec (.of R')).asOver (Spec (.of k)) ⟶ X)}
  {i : Spec (discRing x) ⟶ pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom}
  {i' : Spec (discRing x') ⟶ pullback X.hom ((Spec (.of R')).asOver (Spec (.of k))).hom}

/-- The quotient change on the rings of the discs of a tuple and a subtuple of all its points. -/
theorem exists_quotient_change_discMap (hi : IsDiscInclusion x i) (hi' : IsDiscInclusion x' i')
    (h : IsSubtuple (algHomEquivSpec (IsScalarTower.toAlgHom k R R')) x x')
    (hcov : ∀ p, ∃ q, algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x p = x' q) (e : ℕ) :
    letI := (discParamMap i).toAlgebra
    ∃ θ : R' ⊗[R] (discRing x ⧸ discKer x 0 ^ e) →+
        discRing x' ⧸ (discKer x 0).map h.discMap.hom ^ e,
      Function.Bijective θ ∧ ∀ b s, θ (b ⊗ₜ Ideal.Quotient.mk _ s) =
        Ideal.Quotient.mk _ (discParamMap i' b * h.discMap.hom s) := by
  let a := algHomEquivSpec (IsScalarTower.toAlgHom k R R')
  obtain ⟨h', hiso, hcomp⟩ := exists_discMap_eq_comp (a := a) hcov h
  obtain ⟨j, hj⟩ := exists_isDiscInclusion_of_curve (X := X)
    (S := (Spec (.of R')).asOver (Spec (.of k))) fun p => a ≫ x p
  let _ := (discParamMap i).toAlgebra
  let _ := (discParamMap j).toAlgebra
  obtain ⟨θ, hθ, hθe⟩ := hi.exists_quotient_change hj e
  have hparam : ∀ b, h'.discMap.hom (discParamMap j b) = discParamMap i' b := fun b => by
    have e₂ : CommRingCat.ofHom (discParamMap j) ≫ h'.discMap =
        CommRingCat.ofHom (discParamMap i') := by
      apply Spec.map_injective
      rw [Spec.map_comp, SpecMap_discParamMap, SpecMap_discParamMap]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd X.hom _)
        (hj.discMap_comp h' hi')).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg (i' ≫ ·) ?_)
      exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e₂) b
  let ε : discRing (fun p => a ≫ x p) ≃+* discRing x' :=
    RingEquiv.ofBijective h'.discMap.hom (ConcreteCategory.bijective_of_isIso h'.discMap)
  have hI : (discKer x 0).map h.discMap.hom ^ e =
      (discKer (fun p => a ≫ x p) 0 ^ e).map (ε : discRing (fun p => a ≫ x p) →+* _) := by
    rw [Ideal.map_pow, ← map_ker_discRing x a, Ideal.map_map, hcomp]
    rfl
  let Q := Ideal.quotientEquiv _ _ ε hI
  refine ⟨Q.toAddEquiv.toAddMonoidHom.comp θ, Q.bijective.comp hθ, fun b s => ?_⟩
  change Q (θ _) = _
  rw [hθe]
  refine congrArg (Ideal.Quotient.mk _) ((map_mul ε _ _).trans ?_)
  rw [hcomp]
  exact congrArg₂ (· * ·) (hparam b) rfl

end Rings

/-- Transport of a quotient change along isomorphisms of the algebras. -/
theorem exists_quotient_change_of_ringEquiv {R R' S S' T T' : Type u} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [CommRing T] [CommRing T'] [Algebra R R'] [Algebra R S]
    [Algebra R T] {I : Ideal S} {I' : Ideal S'} (ε : S ≃ₐ[R] T) (ε' : S' ≃+* T') {p : R' → S'}
    {φ : S → S'} {p' : R' → T'} {ψ : T → T'} (hp : ∀ b, ε' (p b) = p' b)
    (hψ : ∀ s, ψ (ε s) = ε' (φ s)) {J : Ideal T} {J' : Ideal T'} {e : ℕ}
    (hJ : J = I.map (ε : S →+* T)) (hJ' : J' = I'.map (ε' : S' →+* T'))
    (θ : R' ⊗[R] (S ⧸ I ^ e) →+ S' ⧸ I' ^ e) (hθ : Function.Bijective θ)
    (hθe : ∀ b s, θ (b ⊗ₜ Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (p b * φ s)) :
    ∃ θ' : R' ⊗[R] (T ⧸ J ^ e) →+ T' ⧸ J' ^ e, Function.Bijective θ' ∧
      ∀ b t, θ' (b ⊗ₜ Ideal.Quotient.mk _ t) = Ideal.Quotient.mk _ (p' b * ψ t) := by
  subst hJ hJ'
  let q : R' ⊗[R] (S ⧸ I ^ e) ≃+ R' ⊗[R] (T ⧸ I.map (ε : S →+* T) ^ e) :=
    (LinearEquiv.lTensor R' (Ideal.quotientEquivAlg (I ^ e) (I.map (ε : S →+* T) ^ e) ε
      (Ideal.map_pow _ _ _).symm).toLinearEquiv).toAddEquiv
  let Q := Ideal.quotientEquiv (I' ^ e) (I'.map (ε' : S' →+* T') ^ e) ε'
    (Ideal.map_pow _ _ _).symm
  refine ⟨(Q.toAddEquiv.toAddMonoidHom.comp θ).comp q.symm.toAddMonoidHom,
    (Q.bijective.comp hθ).comp q.symm.bijective, fun b t => ?_⟩
  obtain ⟨s, rfl⟩ := ε.surjective t
  show Q (θ (q.symm _)) = _
  rw [show q.symm (b ⊗ₜ Ideal.Quotient.mk _ (ε s)) = b ⊗ₜ Ideal.Quotient.mk _ s from
    q.symm_apply_eq.2 rfl, hθe, hψ, ← hp]
  exact congrArg (Ideal.Quotient.mk _) (map_mul ε' _ _)

/-- **Modulo the powers of the image of the ideal of the graphs the functions change by extension
of scalars.** -/
theorem exists_quotient_change_functions (hD : D.punctured = ∅) (hD' : D'.punctured = ∅)
    (hcov : ∀ p ∈ D.points, testHom f.map ≫ p ∈ D'.points) (e : ℕ) :
    letI := f.map.hom.toRingHom.toAlgebra
    ∃ θ : D'.algebra ⊗[D.algebra]
          ((PuncturedDiscData.functionsFunctor.obj D : Type u) ⧸ graphsFunctionsIdeal D ^ e) →+
        (PuncturedDiscData.functionsFunctor.obj D' : Type u) ⧸
          ((graphsFunctionsIdeal D).map
            (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom) ^ e,
      Function.Bijective θ ∧ ∀ b s, θ (b ⊗ₜ Ideal.Quotient.mk _ s) =
        Ideal.Quotient.mk _ (D'.baseHom b * (PuncturedDiscData.functionsFunctor.map f).hom s) := by
  let _ := f.map.hom.toRingHom.toAlgebra
  have : IsScalarTower k D.algebra D'.algebra := .of_algebraMap_eq fun c =>
    (f.map.hom.commutes c).symm
  let a := algHomEquivSpec (IsScalarTower.toAlgHom k D.algebra D'.algebra)
  have ha : a = testHom f.map := Over.OverMorphism.ext rfl
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (X := X) (S := testScheme D.algebra) D.tuple
  obtain ⟨i', hi'⟩ := exists_isDiscInclusion_of_curve (X := X) (S := testScheme D'.algebra)
    D'.tuple
  have hsub : IsSubtuple a D.tuple D'.tuple := by
    rw [ha]
    exact PuncturedDiscData.isSubtuple f
  have hdisc : hsub.discMap = (PuncturedDiscData.isSubtuple f).discMap := by congr 1
  let _ := (discParamMap (R := D.algebra) i).toAlgebra
  obtain ⟨θ, hθ, hθe⟩ := exists_quotient_change_discMap hi hi' hsub
    (fun p => ⟨⟨_, hcov p.1 p.2⟩, congrArg (· ≫ p.1) ha⟩) e
  let ε : discRing D.tuple ≃ₐ[D.algebra] (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
    AlgEquiv.ofBijective
      { (toPuncturedAt D.tuple D.puncturedLabels).hom with
        commutes' := fun r => (DFunLike.congr_fun (baseHom_eq hi) r).symm }
      (bijective_toPuncturedAt hD)
  let ε' : discRing D'.tuple ≃+* (PuncturedDiscData.functionsFunctor.obj D' : Type u) :=
    RingEquiv.ofBijective (toPuncturedAt D'.tuple D'.puncturedLabels).hom
      (bijective_toPuncturedAt hD')
  exact exists_quotient_change_of_ringEquiv ε ε' (p := discParamMap (R := D'.algebra) i')
    (φ := hsub.discMap.hom) (fun b => (DFunLike.congr_fun (baseHom_eq hi') b).symm)
    (fun s => (functionsMap_toPuncturedAt f s).trans (congrArg
      (fun g => (toPuncturedAt D'.tuple D'.puncturedLabels).hom (g.hom s)) hdisc.symm)) rfl
    ((map_graphsFunctionsIdeal_eq f).trans (by rw [hdisc]; rfl)) θ hθ hθe

end LanglandsSpectral
