import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Canon.Lemmas.LanglandsSatake.Exact.CostalkSupport
import Canon.Lemmas.LanglandsSatake.Exact.DirectImageBound
import Canon.Lemmas.LanglandsSatake.Exact.DualityInvariance
import Canon.Lemmas.LanglandsSatake.Exact.SupportedClosed

/-!
# No submodule and no quotient supported off an open

Let `K` be a holonomic complex and `U` an open of the variety.  Suppose that every complex with the
costalks of `K` outside `U` and none inside lies in degrees `≥ m`; this follows from bounds on
those costalks and on the dimension of the complement.  Then there is no non-zero map to `K` from a
complex in degrees `< m` which vanishes on `U`.  For a holonomic module with `m = 1` there is no
non-zero submodule vanishing on `U`, and when its dual has the property, no non-zero quotient.

## Main results

* `LanglandsSatake.eq_zero_of_vanishesOn`: the statement for complexes.
* `LanglandsSatake.eq_zero_of_isGE_pull`: the same from the inverse image to a closed complement.
* `LanglandsSatake.isZero_of_mono_of_eq_zero`: no submodule.
* `LanglandsSatake.isZero_of_epi_of_eq_zero_dual`: no quotient, from the dual.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry Opposite
  ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}
  {X : SmoothVariety k} {U : X.obj.left.Opens}

/-- The bound that costalks impose off `U`: every complex with no costalk in `U` and the costalks
of `K` outside lies in degrees `≥ m`. -/
def CostalkBoundOff (P : HolonomicPreservation.{w} k) (U : X.obj.left.Opens) (K : Hol.{w} X)
    (m : ℤ) : Prop :=
  ∀ F : Hol.{w} X, (∀ x : point ⟶ X, pointImage x ∈ U → IsZero ((P.holPull x).obj F)) →
    (∀ x : point ⟶ X, pointImage x ∉ U →
      Nonempty ((P.holPull x).obj F ≅ (P.holPull x).obj K)) → F.obj.IsGE m

variable [IsAlgClosed k] (I : HolonomicInputs P)

include I in
/-- **No map from the complement.** A map to `K` from a complex in degrees `≤ n` vanishing on `U`
is zero if the costalks of `K` off `U` give the bound `m > n`. -/
theorem eq_zero_of_vanishesOn {K : Hol.{w} X} {m n : ℤ} (hnm : n < m)
    (hK : CostalkBoundOff P U K m) {S : Hol.{w} X} (hS : S.obj.IsLE n)
    (hSU : IsZero ((P.holPull (openInclusion X U)).obj S)) (f : S ⟶ K) : f = 0 := by
  let O := I.operations
  let j := openInclusion X U
  let adj := O.openAdj j
  have hu : IsIso ((O.pull j).map (adj.unit.app K)) := by
    have := O.isIso_openAdj_counit j
    have : IsIso ((O.pull j).map (adj.unit.app K) ≫ adj.counit.app ((O.pull j).obj K)) := by
      rw [adj.left_triangle_components K]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ (adj.counit.app ((O.pull j).obj K))
  obtain ⟨F, g, d, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app K)
  have hF : F.obj.IsGE m := hK F
    (fun x hx => by
      obtain ⟨x', rfl⟩ := exists_lift_openInclusion x hx
      exact ((O.pull x').map_isZero (Triangle.isZero₁_of_isIso₂ _
        ((O.pull j).map_distinguished _ hT) hu)).of_iso ((O.pullComp x' j).some.app F).symm)
    fun x hx => ⟨@asIso _ _ _ _ ((O.pull x).map g) ((Triangle.isZero₃_iff_isIso₁ _
      ((O.pull x).map_distinguished _ hT)).1 (O.isZero_pull_push_openInclusion x hx _))⟩
  obtain ⟨c, rfl⟩ : ∃ c : S ⟶ F, f = c ≫ g := Triangle.coyoneda_exact₂ _ hT f
    ((adj.homEquiv S ((O.pull j).obj K)).symm.injective (IsZero.eq_of_src hSU _ _))
  have hc : c = 0 := (holonomicComplexes X.obj).ι.map_injective
    ((DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ n m hnm hS hF).trans
      ((holonomicComplexes X.obj).ι.map_zero _ _).symm)
  rw [hc, zero_comp]

include I in
/-- **No map from a closed complement.** If a closed immersion covers what is outside `U` and the
extraordinary inverse image of `K` along it is in degrees `≥ m`, a map to `K` from a complex in
degrees `≤ n < m` vanishing on `U` is zero. -/
theorem eq_zero_of_isGE_pull {Z : SmoothVariety k} (i : Z ⟶ X)
    [IsClosedImmersion (toSchemeHom i)] (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i))
    {K : Hol.{w} X} {m n : ℤ} (hnm : n < m) (hK : ((P.holPull i).obj K).obj.IsGE m)
    {S : Hol.{w} X} (hS : S.obj.IsLE n) (hSU : I.operations.vanishesOn X U S) (f : S ⟶ K) :
    f = 0 := by
  have := Z.property.1
  have := X.property.1
  obtain ⟨adj, _⟩ := I.closedAdj i ‹_›
  obtain ⟨e⟩ := nonempty_push_pull_iso_of_vanishesOn P I i U hU hSU
  have hp : ((P.holPush i).obj ((P.holPull i).obj K)).obj.IsGE m :=
    isGE_directImage_of_isImmersion i.hom ((P.holPull i).obj K).property hK
  obtain ⟨g, hg⟩ := (adj.homEquiv ((P.holPull i).obj S) K).symm.surjective (e.hom ≫ f)
  rw [Adjunction.homEquiv_counit] at hg
  have h0 : e.inv ≫ (P.holPush i).map g = 0 := (holonomicComplexes X.obj).ι.map_injective
    ((DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ n m hnm hS hp).trans
      ((holonomicComplexes X.obj).ι.map_zero S ((P.holPush i).obj ((P.holPull i).obj K))).symm)
  rw [← cancel_epi e.hom, ← hg, ← Category.id_comp ((P.holPush i).map g), ← e.hom_inv_id,
    Category.assoc e.hom, h0, comp_zero, zero_comp, comp_zero]

omit [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] [IsAlgClosed k] in
/-- A module whose restriction to `U` is zero has no sections on the opens inside `U`. -/
theorem isZeroOn_of_isZero_over {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (h : IsZero (M.over U)) : IsZeroOn M U := fun V hV =>
  (SheafOfModules.isZero_over_iff M).1 h V hV

omit [IsAlgClosed k] in
/-- A holonomic module zero on `U` is, in degree zero, killed by restriction to `U`. -/
theorem isZero_holPull_openInclusion {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (K : Hol.{w} X) (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M) (h : IsZeroOn M U) :
    IsZero ((P.holPull (openInclusion X U)).obj K) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj)))
  exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
    ((isZero_shriekPullback_openInclusion_iff X U K.property).2
      ((supportOutside U _).prop_of_iso e.symm (supportOutside_single_of_isZeroOn h)))

omit [IsAlgClosed k] in
/-- **No submodule off `U`.** If a holonomic module receives no map from a complex in degrees
`≤ 0` vanishing on `U`, a quasi-coherent submodule zero on `U` is zero. -/
theorem isZero_of_mono_of_eq_zero {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hM : IsHolonomicDModule M) (K : Hol.{w} X)
    (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M)
    (hK : ∀ S : Hol.{w} X, S.obj.IsLE 0 → IsZero ((P.holPull (openInclusion X U)).obj S) →
      ∀ f : S ⟶ K, f = 0)
    (N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) (i : N ⟶ M) [Mono i]
    (hN : isQuasicoherentDModule X.obj N) (hU : IsZero (N.over U)) : IsZero N := by
  have := X.property.1
  let S : Hol.{w} X := ⟨(DerivedCategory.singleFunctor _ 0).obj N,
    holonomicComplexes_of_module (hM.of_mono i hN)⟩
  have h0 : ((DerivedCategory.singleFunctor _ 0).map i ≫ e.inv : S.obj ⟶ K.obj) = 0 :=
    congrArg (holonomicComplexes X.obj).ι.map (hK S
      (inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor _ 0).obj N) 0))
      (isZero_holPull_openInclusion S (Iso.refl _) (isZeroOn_of_isZero_over hU))
      (ObjectProperty.homMk ((DerivedCategory.singleFunctor _ 0).map i ≫ e.inv)))
  have hi : i = 0 := (DerivedCategory.singleFunctor _ 0).map_injective
    (((cancel_mono e.inv).1 (h0.trans zero_comp.symm)).trans
      ((DerivedCategory.singleFunctor _ 0).map_zero N M).symm)
  exact IsZero.of_mono_eq_zero i hi

omit [IsAlgClosed k] in
/-- **No quotient off `U`.** If the dual of a holonomic module receives no map from a complex in
degrees `≤ 0` vanishing on `U`, a quasi-coherent quotient zero on `U` is zero. -/
theorem isZero_of_epi_of_eq_zero_dual {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hM : IsHolonomicDModule M) (K : Hol.{w} X)
    (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M)
    (hK : ∀ S : Hol.{w} X, S.obj.IsLE 0 → IsZero ((P.holPull (openInclusion X U)).obj S) →
      ∀ f : S ⟶ (P.holDual X).obj (op K), f = 0)
    (Q : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) (p : M ⟶ Q) [Epi p]
    (hQ : isQuasicoherentDModule X.obj Q) (hU : IsZero (Q.over U)) : IsZero Q := by
  have := X.property.1
  have hQh := hM.of_epi p hQ
  let T : Hol.{w} X :=
    ⟨(DerivedCategory.singleFunctor _ 0).obj Q, holonomicComplexes_of_module hQh⟩
  let q : K ⟶ T := ObjectProperty.homMk (e.hom ≫ (DerivedCategory.singleFunctor _ 0).map p)
  obtain ⟨Q', hQ', ⟨e'⟩⟩ := exists_isHolonomicDModule_iso_duality hQh
  have hd : (P.holDual X).map q.op = 0 := hK _
    (DerivedCategory.TStructure.t.isLE_of_iso e'.symm 0)
    (isZero_holPull_openInclusion ((P.holDual X).obj (op T)) e'
      (isZeroOn_of_iso_duality hQh e' (isZeroOn_of_isZero_over hU))) _
  have hq : q = 0 := by
    have h := (P.holBiduality X).hom.naturality q
    have h0 : ((P.holDual X).rightOp ⋙ P.holDual X).map q = 0 := by
      change (P.holDual X).map ((P.holDual X).map q.op).op = 0
      rw [hd, op_zero]
      exact Functor.map_zero _ _ _
    rw [h0, comp_zero] at h
    exact (cancel_mono ((P.holBiduality X).hom.app T)).1 (h.trans zero_comp.symm)
  have hp : p = 0 := by
    refine (DerivedCategory.singleFunctor _ 0).map_injective ?_
    have h' : e.hom ≫ (DerivedCategory.singleFunctor _ 0).map p = 0 :=
      congrArg (holonomicComplexes X.obj).ι.map hq
    exact ((cancel_epi e.hom).1 (h'.trans comp_zero.symm)).trans
      ((DerivedCategory.singleFunctor _ 0).map_zero M Q).symm
  exact IsZero.of_epi_eq_zero p hp

end LanglandsSatake

end
