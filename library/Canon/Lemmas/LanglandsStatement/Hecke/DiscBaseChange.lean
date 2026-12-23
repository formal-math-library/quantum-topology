import Canon.Lemmas.LanglandsStatement.Hecke.DiscBand

/-!
# Change of parameters for discs

Over a change of parameters `R → R'` the neighbourhoods of the graphs are base changes, so the
quotients of the functions on the disc by the powers of the ideal of the graphs are extensions of
scalars.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_subschemeMap`
* `ClassicalLanglands.isPullback_neighbourhoodToParams`
* `ClassicalLanglands.IsDiscInclusion.discRingMap_comp_discParamMap`
* `ClassicalLanglands.IsDiscInclusion.exists_quotient_change`
-/

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The subscheme of an inverse image of an ideal is the fibre product. -/
theorem isPullback_subschemeMap {X Y : Scheme.{u}} {f : X ⟶ Y} {I : Y.IdealSheafData}
    {J : X.IdealSheafData} (hJ : J = I.comap f) (H : I ≤ J.map f) :
    IsPullback (subschemeMap J I f H) J.subschemeι I.subschemeι f := by
  subst hJ
  refine IsPullback.of_iso_pullback ⟨subschemeMap_subschemeι _ _ _ _⟩
    (I.comapIso f ≪≫ pullbackSymmetry _ _) ?_ ?_
  · rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst, comapIso_hom_snd]
  · rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, comapIso_hom_fst]

end AlgebraicGeometry.Scheme.IdealSheafData

namespace CommRingCat

/-- A pushout of rings is an extension of scalars. -/
theorem exists_addMonoidHom_of_isPushout {R R' Q Q' : Type u} [CommRing R] [CommRing R']
    [CommRing Q] [CommRing Q'] [Algebra R R'] [Algebra R Q] {r : R →+* Q} {r' : R' →+* Q'}
    {q : Q →+* Q'}
    (h : IsPushout (ofHom (algebraMap R R')) (ofHom r) (ofHom r') (ofHom q))
    (hr : ∀ c, algebraMap R Q c = r c) :
    ∃ θ : R' ⊗[R] Q →+ Q', Function.Bijective θ ∧ ∀ b c, θ (b ⊗ₜ c) = r' b * q c := by
  obtain rfl : algebraMap R Q = r := RingHom.ext hr
  let _ := r'.toAlgebra
  let _ := q.toAlgebra
  let _ : Algebra R Q' := (r'.comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' Q' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R Q Q' := IsScalarTower.of_algebraMap_eq fun c =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w) c
  have hb := (CommRingCat.isPushout_iff_isPushout.1 h).out
  refine ⟨hb.equiv.toAddMonoidHom, hb.equiv.bijective, fun b c => ?_⟩
  show hb.equiv (b ⊗ₜ c) = _
  rw [IsBaseChange.equiv_tmul, Algebra.smul_def]
  rfl

end CommRingCat

namespace ClassicalLanglands

/-- The neighbourhoods over a changed test scheme are the base changes. -/
theorem isPullback_neighbourhoodToParams {B : Scheme.{u}} {X S S' : Over B} {ι : Type v}
    [Fintype ι] [IsSeparated X.hom] (a : S' ⟶ S) [IsAffineHom a.left] (x : ι → (S ⟶ X)) (n : ℕ) :
    IsPullback ((graphsNeighbourhoodMap a x).app n)
      ((graphsIdeal (fun i ↦ a ≫ x i) ^ (n + 1)).subschemeι ≫ pullback.snd X.hom S'.hom)
      ((graphsIdeal x ^ (n + 1)).subschemeι ≫ pullback.snd X.hom S.hom) a.left := by
  have h : IsPullback (testMap (X := X) a) (pullback.snd X.hom S'.hom) (pullback.snd X.hom S.hom)
      a.left := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback X.hom S.hom)
    rw [testMap, pullback.map, pullback.lift_fst, Category.comp_id, Over.w a]
    exact IsPullback.of_hasPullback X.hom S'.hom
  refine (Scheme.IdealSheafData.isPullback_subschemeMap ?_
    (graphsIdeal_pow_le_map a x (n + 1))).paste_vert h
  rw [Scheme.IdealSheafData.comap_pow, comap_graphsIdeal]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u}
  [Fintype I] {R : Type u} [CommRing R] [Algebra k R] {R' : Type u} [CommRing R'] [Algebra k R']
  [Algebra R R'] [IsScalarTower k R R']
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {i : Spec (discRing x) ⟶ pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom}
  {i' : Spec (discRing fun j => algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x j) ⟶
    pullback X.hom ((Spec (.of R')).asOver (Spec (.of k))).hom}
  [IsSmoothProjectiveCurve X.hom]
  (hi : IsDiscInclusion x i)
  (hi' : IsDiscInclusion (fun j => algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x j) i')

include hi hi' in
/-- The maps of the discs respect the parameters. -/
theorem IsDiscInclusion.discRingMap_comp_discParamMap :
    (discRingMap (algHomEquivSpec (IsScalarTower.toAlgHom k R R')) x).hom.comp (discParamMap i) =
      (discParamMap i').comp (algebraMap R R') := by
  let a := algHomEquivSpec (IsScalarTower.toAlgHom k R R')
  have h : CommRingCat.ofHom (discParamMap i) ≫ discRingMap a x =
      CommRingCat.ofHom (algebraMap R R') ≫ CommRingCat.ofHom (discParamMap i') := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, SpecMap_discParamMap, SpecMap_discParamMap]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd X.hom _)
      (hi.affineDiscMap_comp a hi')).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (i' ≫ ·) (?_ :
      testMap a ≫ pullback.snd X.hom _ = pullback.snd X.hom _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R')))).trans (Category.assoc _ _ _).symm)
    rw [testMap, pullback.map, pullback.lift_snd, algHomEquivSpec_left]
    rfl
  exact congrArg CommRingCat.Hom.hom h

omit [IsSmoothProjectiveCurve X.hom] in
include hi in
/-- The parameters on a neighbourhood. -/
theorem IsDiscInclusion.appTop_neighbourhoodToParams (n : ℕ) :
    (Scheme.ΓSpecIso (.of R)).inv ≫ ((graphsIdeal x ^ (n + 1)).subschemeι ≫
        pullback.snd X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom).appTop =
      CommRingCat.ofHom ((discRestrict x n).comp (discParamMap i)) := by
  have h : (graphsIdeal x ^ (n + 1)).subschemeι ≫
      pullback.snd X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom =
        neighbourhoodToDisc x n ≫ Spec.map (CommRingCat.ofHom (discParamMap i)) :=
    (congrArg (· ≫ pullback.snd X.hom _) (hi n)).symm.trans
      ((Category.assoc _ _ _).trans
        (congrArg (neighbourhoodToDisc x n ≫ ·) (SpecMap_discParamMap i).symm))
  refine (congrArg (fun φ => _ ≫ Scheme.Hom.appTop φ) h).trans ?_
  refine (congrArg (_ ≫ ·) ((Scheme.Hom.comp_appTop _ _).trans (congrArg (_ ≫ ·)
    (appTop_neighbourhoodToDisc x n)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (discParamMap i))).symm).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))

include hi hi' in
/-- Over a change of parameters the quotients by the powers of the ideal form a pushout. -/
theorem IsDiscInclusion.isPushout_quotient (n : ℕ) :
    IsPushout (CommRingCat.ofHom (algebraMap R R'))
      (CommRingCat.ofHom ((Ideal.Quotient.mk (discKer x 0 ^ (n + 1))).comp (discParamMap i)))
      (CommRingCat.ofHom ((Ideal.Quotient.mk (discKer (fun j =>
        algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x j) 0 ^ (n + 1))).comp
          (discParamMap i')))
      (CommRingCat.ofHom (Ideal.quotientMap _
        (discRingMap (algHomEquivSpec (IsScalarTower.toAlgHom k R R')) x).hom
        (Ideal.map_le_iff_le_comap.1
          ((Ideal.map_pow _ _ _).trans_le (Ideal.pow_right_mono (map_ker_discRing x _).le _)) :
            discKer x 0 ^ (n + 1) ≤ _))) := by
  let a := algHomEquivSpec (IsScalarTower.toAlgHom k R R')
  let x' := fun j => a ≫ x j
  -- the functions on the neighbourhoods
  let ε : (discRing x ⧸ discKer x 0 ^ (n + 1)) ≃+* Γ((graphsNeighbourhood x).obj n, ⊤) :=
    (Ideal.quotEquivOfEq (discKer_eq_pow x n).symm).trans
      (RingHom.quotientKerEquivOfSurjective (surjective_discRestrict x n))
  let ε' : (discRing x' ⧸ discKer x' 0 ^ (n + 1)) ≃+* Γ((graphsNeighbourhood x').obj n, ⊤) :=
    (Ideal.quotEquivOfEq (discKer_eq_pow x' n).symm).trans
      (RingHom.quotientKerEquivOfSurjective (surjective_discRestrict x' n))
  have hpb := isPullback_neighbourhoodToParams a x n
  have : IsAffine ((graphsIdeal x ^ (n + 1)).subscheme) :=
    inferInstanceAs (IsAffine ((graphsNeighbourhood x).obj n))
  refine (isPushout_appTop_of_isPullback hpb).flip.of_iso (Scheme.ΓSpecIso (.of R))
    (Scheme.ΓSpecIso (.of R')) ε.symm.toCommRingCatIso ε'.symm.toCommRingCatIso ?_ ?_ ?_ ?_
  · rw [algHomEquivSpec_left]
    exact Scheme.ΓSpecIso_naturality _
  · refine (cancel_epi (Scheme.ΓSpecIso (.of R)).inv).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (hi.appTop_neighbourhoodToParams n)).trans ?_)
    refine Eq.trans ?_ (Iso.inv_hom_id_assoc _ _).symm
    ext r
    exact ε.symm_apply_eq.2 rfl
  · refine (cancel_epi (Scheme.ΓSpecIso (.of R')).inv).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (hi'.appTop_neighbourhoodToParams n)).trans ?_)
    refine Eq.trans ?_ (Iso.inv_hom_id_assoc _ _).symm
    ext r
    exact ε'.symm_apply_eq.2 rfl
  · ext y
    obtain ⟨s, rfl⟩ := surjective_discRestrict x n y
    have hle : discKer x 0 ^ (n + 1) ≤ (discKer x' 0 ^ (n + 1)).comap (discRingMap a x).hom :=
      Ideal.map_le_iff_le_comap.1
        ((Ideal.map_pow _ _ _).trans_le (Ideal.pow_right_mono (map_ker_discRing x a).le _))
    have h1 : ε.symm (discRestrict x n s) = Ideal.Quotient.mk _ s := ε.symm_apply_eq.2 rfl
    exact ((ε'.symm_apply_eq.2 (discRestrict_discRingMap x a n s).symm).trans
      (congrArg (Ideal.quotientMap (discKer x' 0 ^ (n + 1)) (discRingMap a x).hom hle) h1).symm)

include hi hi' in
/-- **The quotients of the disc change with the parameters by extension of scalars.** -/
theorem IsDiscInclusion.exists_quotient_change (e : ℕ) :
    letI := (discParamMap i).toAlgebra
    letI := (discParamMap i').toAlgebra
    ∃ θ : R' ⊗[R] (discRing x ⧸ discKer x 0 ^ e) →+
        discRing (fun j => algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x j) ⧸
          discKer (fun j => algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x j) 0 ^ e,
      Function.Bijective θ ∧ ∀ b s, θ (b ⊗ₜ Ideal.Quotient.mk _ s) =
        Ideal.Quotient.mk _ (discParamMap i' b *
          (discRingMap (algHomEquivSpec (IsScalarTower.toAlgHom k R R')) x).hom s) := by
  let _ := (discParamMap i).toAlgebra
  let _ := (discParamMap i').toAlgebra
  cases e with
  | zero =>
    have : Subsingleton (discRing x ⧸ discKer x 0 ^ 0) :=
      Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.one_eq_top])
    have : Subsingleton (discRing (fun j => algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x j) ⧸
        discKer (fun j => algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x j) 0 ^ 0) :=
      Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.one_eq_top])
    exact ⟨0, ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  | succ n =>
    obtain ⟨θ, hθ, hθe⟩ := CommRingCat.exists_addMonoidHom_of_isPushout
      (hi.isPushout_quotient hi' n) fun _ => rfl
    refine ⟨θ, hθ, fun b s => (hθe _ _).trans ?_⟩
    exact (map_mul (Ideal.Quotient.mk _) _ _).symm

end ClassicalLanglands
