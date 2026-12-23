/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLiftFibre
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedSlice
import Canon.Lemmas.LanglandsSatake.Fibre.TwistedSlice
import Canon.Lemmas.LanglandsSatake.Graph.RightActionSmooth

/-!
# The fibre of the lift where the roots are apart

At a rational point where `h = tᴺ` and `f = (t - c)ᵃ` with `c ≠ 0` the graphs of the torsor are
the lattices of level `N` at the origin beside the jets at `c`. The fibre of the lift in a family
is there the direct image of the pullback of the module along the projection to the lattices, in
the degree of the parameters.

## Main results

* `LanglandsSatake.nonempty_shriekPullback_lift_slice_iso`: the general form.
* `LanglandsSatake.rootSlice_lattice`: the lattices of the torsor at coprime roots.
* `LanglandsSatake.nonempty_shriekPullback_familyLift_rootSlice_iso`: the fibre of `L_S`.
* `LanglandsSatake.nonempty_shriekPullback_familyLift_familyTorsor_iso`: for the torsor.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement Polynomial

namespace LanglandsSatake

section Slice

variable {k : Type u} [Field k]

/-- A map over the parameters restricts to a slice. -/
theorem rationalSlice_comp_eq {R : Type u} [CommRing R] [Algebra k R] (φ : R →ₐ[k] k)
    {X Y : Over (Spec (CommRingCat.of k))} (e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R)
    (he : e ≫ prod.snd = prod.snd) :
    rationalSlice φ X ≫ e = (rationalSlice φ X ≫ e ≫ prod.fst) ≫ rationalSlice φ Y := by
  refine Limits.prod.hom_ext ?_ ?_
  · simp only [Category.assoc, rationalSlice, prod.lift_fst, Category.comp_id]
  · simp only [Category.assoc, he]
    rw [rationalSlice, prod.lift_snd]
    simp only [rationalSlice, prod.lift_snd, ← Category.assoc, comp_toBaseOver]

end Slice

section General

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {Z Z₀ B B₀ W' V Y : SmoothVariety k} (i : Z₀ ⟶ Z) (iB : B₀ ⟶ B) (iW : V ⟶ W') (q : Z ⟶ B)
  (q₀ : Z₀ ⟶ B₀) (hq : i ≫ q = q₀ ≫ iB) (e : W' ⟶ B) (e₀ : V ⟶ B₀)
  [IsClosedImmersion (toSchemeHom e)] [IsClosedImmersion (toSchemeHom e₀)]
  (he : IsPullback (toSchemeHom iW) (toSchemeHom e₀) (toSchemeHom e) (toSchemeHom iB))
  (p : W' ⟶ V) (hp : iW ≫ p = 𝟙 V) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom p)]
  (E : Closeds Z.obj.left.toTopCat) (γ : Y ⟶ Z₀) [IsClosedImmersion (toSchemeHom γ)]
  (pr : Y ⟶ V) (dJ : ℕ) [SmoothOfRelativeDimension dJ (toSchemeHom pr)]
  (sq : γ ≫ q₀ = pr ≫ e₀)
  (hE : ∀ x, toSchemeHom i x ∈ E → x ∈ Set.range (toSchemeHom γ))
  (W : Opens V.obj.left.toTopCat)
  (hover : ∀ y, toSchemeHom i (toSchemeHom γ y) ∉ E → toSchemeHom pr y ∈ W)
  {M : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  (hM : haveI := V.property.1; IsHolonomicDModule M)
  (hW : IsZero ((restrictModules W (differentialOperatorSheaf V.obj)).obj M))

include P I hq he hp sq hE hover hM hW in
/-- **The slice of a lift with a smooth torsor.** -/
theorem nonempty_shriekPullback_lift_slice_iso
    (hC : ∀ m, m ≠ -(dJ : ℤ) → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj
          ((pushforwardDModule e.hom).obj ((modulePullback p.hom).obj M))))))) :
    Nonempty ((shriekPullback i.hom).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ (-(dJ : ℤ))).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj
          ((pushforwardDModule e.hom).obj ((modulePullback p.hom).obj M))))))) ≅
      (singleFunctor _ (d : ℤ)).obj
        ((pushforwardDModule γ.hom).obj ((modulePullback pr.hom).obj M))) := by
  have := V.property.1
  let E₀ : Closeds Z₀.obj.left.toTopCat := E.preimage (toSchemeHom i).continuous
  obtain ⟨σ⟩ := nonempty_shriekPullback_slice_sections I i iB iW q q₀ hq e e₀ he p hp d E E₀
    (fun _ => Iff.rfl) hM
  obtain ⟨x₀⟩ := nonempty_supportedSections_pull_push_iso P I γ q₀ e₀ pr dJ sq E₀ hE W hover
    (holonomicComplexes_of_module hM) hW
  let x₁ := x₀ ≪≫ ((singleFunctors _).shiftIso (dJ : ℤ) (-(dJ : ℤ)) 0 (by omega)).app _
  obtain ⟨y⟩ := DerivedCategory.nonempty_map_single_homology_iso (shriekPullback i.hom) hC
    (fun m hm => by
      rcases lt_or_gt_of_ne hm with hm | hm
      · exact (isZero_of_isGE _ _ m hm).of_iso ((homologyFunctor _ m).mapIso x₁)
      · exact (isZero_of_isLE _ _ m hm).of_iso ((homologyFunctor _ m).mapIso x₁)) d σ
  exact ⟨y ≪≫ (singleFunctor _ (d : ℤ)).mapIso
    ((homologyFunctor _ (-(dJ : ℤ))).mapIso x₁ ≪≫
      (singleFunctorCompHomologyFunctorIso _ _).app _)⟩

omit hM hW in
include P I in
/-- The slice of a lift with a smooth torsor: the spaces and maps given as ones over the field. -/
theorem nonempty_shriekPullback_lift_slice_iso_of_eq
    {Xq Xq₀ Xb Xw Xv Xy : Over (Spec (CommRingCat.of k))} [Smooth Xq.hom] [Smooth Xq₀.hom]
    [Smooth Xb.hom] [Smooth Xw.hom] [Smooth Xv.hom] [Smooth Xy.hom] [QuasiCompact Xq.hom]
    [QuasiCompact Xq₀.hom] (h₁ : Z.obj = Xq) (h₂ : Z₀.obj = Xq₀) (h₃ : B.obj = Xb)
    (h₅ : W'.obj = Xw) (h₆ : V.obj = Xv) (h₇ : Y.obj = Xy) {iq : Xq₀ ⟶ Xq} {f : Xq ⟶ Xb}
    {g : Xw ⟶ Xb} {r : Xw ⟶ Xv} {γ' : Xy ⟶ Xq₀} {pr' : Xy ⟶ Xv} (ei : i.hom ≍ iq)
    (eq' : q.hom ≍ f) (ee : e.hom ≍ g) (ep : p.hom ≍ r) (eγ : γ.hom ≍ γ') (epr : pr.hom ≍ pr')
    (hq : i ≫ q = q₀ ≫ iB)
    (he : IsPullback (toSchemeHom iW) (toSchemeHom e₀) (toSchemeHom e) (toSchemeHom iB))
    (hp : iW ≫ p = 𝟙 V) (sq : γ ≫ q₀ = pr ≫ e₀) (E' : Closeds Xq.left.toTopCat) (hEE : E ≍ E')
    (hE : ∀ x, toSchemeHom i x ∈ E → x ∈ Set.range (toSchemeHom γ))
    (hover : ∀ y, toSchemeHom i (toSchemeHom γ y) ∉ E → toSchemeHom pr y ∈ W)
    (W₀ : Opens Xv.left.toTopCat) (hWW : W ≍ W₀)
    {M₀ : SheafOfModules.{u} (differentialOperatorSheaf Xv)} (hM₀ : IsHolonomicDModule M₀)
    (hW₀ : IsZero ((restrictModules W₀ (differentialOperatorSheaf Xv)).obj M₀))
    (hC : ∀ m, m ≠ -(dJ : ℤ) → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections E' (differentialOperatorSheaf Xq)).obj ((shriekPullback f).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule g).obj ((modulePullback r).obj M₀))))))) :
    Nonempty ((shriekPullback iq).obj ((singleFunctor _ 0).obj ((homologyFunctor _ (-(dJ : ℤ))).obj
      ((derivedSupportedSections E' (differentialOperatorSheaf Xq)).obj ((shriekPullback f).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule g).obj ((modulePullback r).obj M₀))))))) ≅
      (singleFunctor _ (d : ℤ)).obj
        ((pushforwardDModule γ').obj ((modulePullback pr').obj M₀))) := by
  subst h₁ h₂ h₃ h₅ h₆ h₇
  cases ei
  cases eq'
  cases ee
  cases ep
  cases eγ
  cases epr
  cases hEE
  cases hWW
  exact nonempty_shriekPullback_lift_slice_iso P I i iB iW q q₀ hq e e₀ he p hp d E γ pr dJ sq hE
    W hover hM₀ hW₀ hC

end General

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N a : ℕ} {R' : Type u} [CommRing R'] [Algebra k R'] {s' : R'} {r q : R'[X]} (hs : IsUnit s')
  (hq : IsRootMultiplier N a s' r q) (ψ : R' →ₐ[k] k)
  {R : Type u} [CommRing R] [Algebra k R] {h f : R[X]} (hh : h.Monic)
  (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a) (φ : R →ₐ[k] k)
  (eh : h.map φ.toRingHom = X ^ N) (ef : f.map φ.toRingHom = (X - C (ψ s')) ^ a)

include eh ef in
/-- **The lattices of the torsor**: on the slice of the family they are the included lattices. -/
theorem rootSlice_lattice :
    rootSlice ρ hs hq ψ ≫ rationalSlice φ _ ≫ familyLattice ρ (N + a) f hf hfa ≫ prod.fst =
      prod.fst ≫ rationalSlice φ _ ≫ familyInclusion ρ rfl h f hh hhN hf hfa ≫ prod.fst := by
  have : Nontrivial R' := ψ.toRingHom.domain_nontrivial
  have hs' : ∀ {Z X : Over (Spec (CommRingCat.of k))} (g : Z ⟶ X),
      g ≫ rationalSlice ψ X = rationalSlice ψ Z ≫ prod.map g (𝟙 _) := fun g => by
    refine Limits.prod.hom_ext ?_ ?_
    · simp only [Category.assoc, rationalSlice, prod.lift_fst, prod.map_fst, Category.comp_id,
        prod.lift_fst_assoc, Category.id_comp]
    · simp only [Category.assoc, rationalSlice, prod.lift_snd, prod.map_snd, Category.comp_id]
      rw [← Category.assoc, comp_toBaseOver]
  have hf₁ : ((X - C s') ^ a : R'[X]).Monic := (monic_X_sub_C s').pow a
  have hf' : ((X - C (ψ s')) ^ a : k[X]).Monic := (monic_X_sub_C _).pow a
  have ef₁ : ((X - C s') ^ a : R'[X]).map ψ.toRingHom = (X - C (ψ s')) ^ a := by simp
  have eh₁ : (X ^ N : R'[X]).map ψ.toRingHom = X ^ N := by simp
  have hl : rationalSlice φ _ ≫ familyLattice ρ (N + a) f hf hfa ≫ prod.fst =
      rationalSlice ψ _ ≫ familyLattice ρ (N + a) ((X - C s') ^ a : R'[X]) hf₁
        (natDegree_rootPow s' a) ≫ prod.fst := by
    rw [reassoc_of% rationalSlice_familyLattice ρ φ hf hfa hf' (natDegree_rootPow _ a) ef,
      reassoc_of% rationalSlice_familyLattice ρ ψ hf₁ (natDegree_rootPow s' a) hf'
        (natDegree_rootPow _ a) ef₁]
    simp only [rationalSlice, prod.lift_fst]
  have hi : rationalSlice φ _ ≫ familyInclusion ρ rfl h f hh hhN hf hfa ≫ prod.fst =
      rationalSlice ψ _ ≫ familyInclusion ρ rfl (X ^ N : R'[X]) ((X - C s') ^ a)
        (monic_X_pow N) (natDegree_X_pow N) hf₁ (natDegree_rootPow s' a) ≫ prod.fst := by
    rw [reassoc_of% rationalSlice_familyInclusion ρ φ rfl hh hhN hf hfa (monic_X_pow N)
        (natDegree_X_pow N) hf' (natDegree_rootPow _ a) eh ef,
      reassoc_of% rationalSlice_familyInclusion ρ ψ rfl (monic_X_pow N)
        (natDegree_X_pow N) hf₁ (natDegree_rootPow s' a) (monic_X_pow N) (natDegree_X_pow N) hf'
        (natDegree_rootPow _ a) eh₁ ef₁]
    simp only [rationalSlice, prod.lift_fst]
  have h1 : rootSlice ρ hs hq ψ ≫ rationalSlice ψ _ =
      rationalSlice ψ _ ≫ rootGraph ρ (rfl : N + a = N + a) hs hq :=
    (rationalSlice_comp_eq ψ _ (rootGraph_snd ρ rfl hs hq)).symm
  rw [hl, hi, reassoc_of% h1, reassoc_of% rootGraph_familyLattice ρ rfl hs hq,
    reassoc_of% hs' prod.fst]

section Lift

variable [IsAlgClosed k] [CharZero k] [Algebra.Smooth k R]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]

/-- The jets as a smooth variety. -/
def jetsVariety : SmoothVariety k :=
  ⟨affineJetScheme k H (2 * a), SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * a)) _,
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩

omit [IsAlgClosed k] [CharZero k] in
/-- Lattices times jets are smooth. -/
theorem smooth_latticeAmbient_jets :
    Smooth (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)).hom :=
  (prodVariety (ambientVariety ρ N) (jetsVariety (k := k) (H := H) (a := a))).property.1

attribute [local instance] smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  quasiCompact_graphAmbient_baseOver MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient
  smooth_latticeAmbient_jets

variable {d : ℕ} (hd : SmoothOfRelativeDimension d (baseOver k R).hom)
  (E : Closeds (graphAmbient ρ a (N + a) ⨯ baseOver k R).left)
  (hE : ∀ x, (rationalSlice φ _).left x ∈ E → x ∈ Set.range (rootSlice ρ hs hq ψ).left)
  (W : Opens (ρ.latticeAmbient N k).left.toTopCat)
  (hover : ∀ y, (rationalSlice φ _).left ((rootSlice ρ hs hq ψ).left y) ∉ E →
    (prod.fst : ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _).left y ∈ W)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : IsHolonomicDModule A)
  (hW : IsZero ((restrictModules W (differentialOperatorSheaf (ρ.latticeAmbient N k))).obj A))
  (hC : letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ m, m ≠ -(jetsDimension k H (2 * a) : ℤ) → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections E _).obj ((shriekPullback (familyLattice ρ (N + a) f hf hfa)).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule (familyInclusion ρ rfl h f hh hhN hf hfa)).obj
          ((modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _)).obj A)))))))

include eh ef hd hE hover hA hW hC in
/-- **The fibre of the lift where the roots are apart**: the direct image along the torsor of the
pullback to lattices and jets, in the degree of the parameters. -/
theorem nonempty_shriekPullback_familyLift_rootSlice_iso :
    letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((shriekPullback (rationalSlice φ (graphAmbient ρ a (N + a)))).obj
        ((singleFunctor _ 0).obj ((familyLift ρ h f hh hhN hf hfa rfl E).obj A)) ≅
      (singleFunctor _ (d : ℤ)).obj ((pushforwardDModule (rootSlice ρ hs hq ψ)).obj
        ((modulePullback (prod.fst :
          ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _)).obj A))) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  let P := holonomicPreservation.{u + 1} (k := k)
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  let S := parameterVariety k R
  let V := ambientVariety ρ N
  let J := jetsVariety (k := k) (H := H) (a := a)
  let B₀ := ambientVariety ρ (N + a)
  let Z₀ := graphVariety ρ a (N + a)
  let iV : V ⟶ prodVariety V S := ObjectProperty.homMk (rationalSlice φ _)
  let iB : B₀ ⟶ prodVariety B₀ S := ObjectProperty.homMk (rationalSlice φ _)
  let iZ : Z₀ ⟶ prodVariety Z₀ S := ObjectProperty.homMk (rationalSlice φ _)
  let qS : prodVariety Z₀ S ⟶ prodVariety B₀ S :=
    ObjectProperty.homMk (familyLattice ρ (N + a) f hf hfa)
  let q₀ : Z₀ ⟶ B₀ :=
    ObjectProperty.homMk (rationalSlice φ _ ≫ familyLattice ρ (N + a) f hf hfa ≫ prod.fst)
  let e := familyInclusionMap ρ hf hfa rfl h hh hhN
  let e₀ : V ⟶ B₀ :=
    ObjectProperty.homMk (rationalSlice φ _ ≫ familyInclusion ρ rfl h f hh hhN hf hfa ≫ prod.fst)
  let γ : prodVariety V J ⟶ Z₀ := ObjectProperty.homMk (rootSlice ρ hs hq ψ)
  have : IsClosedImmersion (toSchemeHom γ) := isClosedImmersion_rootSlice ρ hs hq ψ
  have hpb : IsPullback (toSchemeHom iV) (toSchemeHom e₀) (toSchemeHom e) (toSchemeHom iB) :=
    isPullback_rationalSlice φ _ (familyActHom_snd ρ _ _) _
      (rationalSlice_comp_eq φ _ (familyActHom_snd ρ _ _))
  have : IsClosedImmersion (toSchemeHom e₀) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb inferInstance
  have : SmoothOfRelativeDimension d (toSchemeHom (prodVarietyFst V S)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
      (isPullback_prodVariety V S).flip hd
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      (toSchemeHom (prodVarietyFst V J)) :=
    smoothOfRelativeDimension_prod_fst (H := H) a (jetsDimension k H (2 * a))
      (ρ.latticeAmbient N k)
  rw [familyLift_obj_eq_homology]
  exact nonempty_shriekPullback_lift_slice_iso_of_eq P I iZ iB iV qS q₀ e e₀ (prodVarietyFst V S) d
    E γ (prodVarietyFst V J) (jetsDimension k H (2 * a)) W
    (Xq := graphAmbient ρ a (N + a) ⨯ baseOver k R) (Xq₀ := graphAmbient ρ a (N + a))
    (Xb := ρ.latticeAmbient (N + a) k ⨯ baseOver k R)
    (Xw := ρ.latticeAmbient N k ⨯ baseOver k R) (Xv := ρ.latticeAmbient N k)
    (Xy := ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a))
    rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (ObjectProperty.hom_ext _ (rationalSlice_comp_eq φ _ (prod.lift_snd _ _))) hpb
    (ObjectProperty.hom_ext _ (prod.lift_fst _ _))
    (ObjectProperty.hom_ext _ (rootSlice_lattice ρ hs hq ψ hh hhN hf hfa φ eh ef))
    E HEq.rfl hE hover W HEq.rfl hA hW hC

include eh ef hd hA in
/-- **The fibre of `L_S` on the torsor where the roots are apart**: the module vanishes off the
lattices of loops of level `N`. -/
theorem nonempty_shriekPullback_familyLift_familyTorsor_iso [ConnectedSpace (PrimeSpectrum H)]
    {X₀ : Type u} [AddCommGroup X₀] [Module.Free ℤ X₀] [Module.Finite ℤ X₀]
    (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X₀) {s : R}
    (hφ : φ s = ψ s')
    (hclosed : (familyTorsor ρ a (N + a) N s :
        Set (graphAmbient ρ a (N + a) ⨯ baseOver k R).left) ∩ closedPoints _ ⊆
      twistedPoints ρ a (N + a) N s)
    (hL : IsZero ((restrictModules
      (⟨(closure (ρ.loopClosedPoint N '' {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩ :
        Opens (ρ.latticeAmbient N k).left.toTopCat)
      (differentialOperatorSheaf (ρ.latticeAmbient N k))).obj A))
    (hC : letI : ∀ T : Over (Spec (CommRingCat.of k)),
          HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
        fun _ => HasDerivedCategory.standard _
      ∀ m, m ≠ -(jetsDimension k H (2 * a) : ℤ) → IsZero ((homologyFunctor _ m).obj
        ((derivedSupportedSections (familyTorsor ρ a (N + a) N s) _).obj
          ((shriekPullback (familyLattice ρ (N + a) f hf hfa)).obj ((singleFunctor _ 0).obj
            ((pushforwardDModule (familyInclusion ρ rfl h f hh hhN hf hfa)).obj
              ((modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _)).obj A))))))) :
    letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((shriekPullback (rationalSlice φ (graphAmbient ρ a (N + a)))).obj
        ((singleFunctor _ 0).obj
          ((familyLift ρ h f hh hhN hf hfa rfl (familyTorsor ρ a (N + a) N s)).obj A)) ≅
      (singleFunctor _ (d : ℤ)).obj ((pushforwardDModule (rootSlice ρ hs hq ψ)).obj
        ((modulePullback (prod.fst :
          ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _)).obj A))) := by
  have key := preimage_familyTorsor_root ρ hs hq ψ φ hφ hG P hclosed
  refine nonempty_shriekPullback_familyLift_rootSlice_iso ρ hs hq ψ hh hhN hf hfa φ eh ef hd _
    (fun x hx => ?_) ⟨_, isClosed_closure.isOpen_compl⟩ (fun y hy hyL => hy ?_) hA hL hC
  · obtain ⟨z, -, rfl⟩ := key.subset hx
    exact ⟨z, rfl⟩
  · exact key.superset ⟨y, hyL, rfl⟩

end Lift

end LanglandsSatake

end
