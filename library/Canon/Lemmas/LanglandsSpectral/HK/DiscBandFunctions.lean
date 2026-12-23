import Canon.Lemmas.LanglandsSpectral.HK.DiscMonogenic
import Canon.Lemmas.LanglandsStatement.Hecke.DiscMaps
import Canon.LanglandsStatement.SatakeFunctor.DiscSections

/-!
# The ideal of the graphs in the functions on a disc without punctures

With nothing punctured the functions are those of the disc, over the algebra of the test scheme by
the parameters, and with everything punctured those of the punctured disc.  So the ideal of the
graphs is a band ideal with the functions of the punctured disc off it, monogenic of degree the
number of the points.

## Main definitions

* `LanglandsSpectral.punctureAll D`: the disc with all its points punctured.

## Main results

* `LanglandsSpectral.discTestMap_eq_discParamMap`
* `LanglandsSpectral.isBandIdeal_graphs`
* `LanglandsSpectral.isMonogenicOfDegree_graphs`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement
open BeilinsonDrinfeldGrassmannian (IsBandIdeal)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

section Transport

variable {R S₀ S K₀ K : Type u} [CommRing R] [CommRing S₀] [CommRing S] [CommRing K₀] [CommRing K]
  [Algebra R S₀] [Algebra R S] [Algebra S₀ K₀] [Algebra S K] {I : Ideal S₀}

/-- A band ideal does not depend on the names of the algebras. -/
theorem isBandIdeal_of_ringEquiv (θ : S₀ ≃ₐ[R] S) (η : K₀ ≃+* K)
    (h : ∀ s, η (algebraMap S₀ K₀ s) = algebraMap S K (θ s)) (hI : IsBandIdeal R K₀ I) :
    IsBandIdeal R K (I.map θ.toRingHom) := by
  have hpow : ∀ e : ℕ, (I.map θ.toRingHom) ^ e = (I ^ e).map θ.toRingHom := fun e =>
    (Ideal.map_pow θ.toRingHom I e).symm
  have hmem : ∀ (e : ℕ) (s : S), s ∈ (I.map θ.toRingHom) ^ e ↔ θ.symm s ∈ I ^ e := by
    intro e s
    rw [hpow]
    refine ⟨fun hs => ?_, fun hs => θ.apply_symm_apply s ▸ Ideal.mem_map_of_mem _ hs⟩
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective θ.toRingHom θ.surjective).1 hs
    exact (θ.symm_apply_apply a).symm ▸ ha
  have hK : algebraMap S K = (η.toRingHom.comp (algebraMap S₀ K₀)).comp θ.symm.toRingHom := by
    ext s
    show algebraMap S K s = η (algebraMap S₀ K₀ (θ.symm s))
    rw [h, θ.apply_symm_apply]
  have := RingHomInvPair.of_ringEquiv θ.toRingEquiv
  have := RingHomInvPair.of_ringEquiv θ.toRingEquiv.symm
  have quot : ∀ e : ℕ, Nonempty ((S₀ ⧸ I ^ e) ≃ₗ[R] S ⧸ (I.map θ.toRingHom) ^ e) := fun e =>
    ⟨(Ideal.quotientEquivAlg (I ^ e) ((I.map θ.toRingHom) ^ e) θ (hpow e)).toLinearEquiv⟩
  exact
  { injective := by
      rw [hK]
      exact η.injective.comp (hI.injective.comp θ.symm.injective)
    map_eq_top := by
      rw [hK, Ideal.map_map, RingHom.comp_assoc,
        show θ.symm.toRingHom.comp θ.toRingHom = RingHom.id S₀ from
          RingHom.ext θ.symm_apply_apply, RingHom.comp_id, ← Ideal.map_map, hI.map_eq_top,
        Ideal.map_top]
    exists_pow_mul_mem := fun x => by
      obtain ⟨N, hN⟩ := hI.exists_pow_mul_mem (η.symm x)
      refine ⟨N, fun t ht => ?_⟩
      obtain ⟨a, ha⟩ := hN _ ((hmem N t).1 ht)
      refine ⟨θ a, ?_⟩
      rw [← h, ha, map_mul, h, θ.apply_symm_apply, η.apply_symm_apply]
    fg := hI.fg.map _
    projective_pow := fun e => by
      have := hI.projective_pow e
      let g : ↥(I ^ e) ≃ₛₗ[(θ.toRingEquiv : S₀ →+* S)] ↥((I.map θ.toRingHom) ^ e) :=
        { toFun := fun a => ⟨θ a.1, (hmem e _).2 (by rw [θ.symm_apply_apply]; exact a.2)⟩
          map_add' := fun a b => Subtype.ext (map_add θ a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_mul θ c a.1)
          invFun := fun b => ⟨θ.symm b.1, (hmem e _).1 b.2⟩
          left_inv := fun a => Subtype.ext (θ.symm_apply_apply a.1)
          right_inv := fun b => Subtype.ext (θ.apply_symm_apply b.1) }
      exact Module.Projective.of_equiv g
    finite_quotient := fun e => by
      obtain ⟨q⟩ := quot e
      have := hI.finite_quotient e
      exact Module.Finite.equiv q
    projective_quotient := fun e => by
      obtain ⟨q⟩ := quot e
      have := hI.projective_quotient e
      exact Module.Projective.of_equiv q
    projective_of_projective_quotient := fun n e L hL hproj hfin => by
      let gn : (Fin n → S₀) ≃ₛₗ[(θ.toRingEquiv : S₀ →+* S)] Fin n → S :=
        { toFun := fun v j => θ (v j)
          map_add' := fun v w => funext fun j => map_add θ _ _
          map_smul' := fun c v => funext fun j => map_mul θ _ _
          invFun := fun v j => θ.symm (v j)
          left_inv := fun v => funext fun j => θ.symm_apply_apply _
          right_inv := fun v => funext fun j => θ.apply_symm_apply _ }
      let L₀ : Submodule S₀ (Fin n → S₀) := L.comap gn.toLinearMap
      let q : ((Fin n → S₀) ⧸ L₀) ≃ₗ[R] (Fin n → S) ⧸ L :=
        let φ : (Fin n → S₀) →ₗ[R] (Fin n → S) ⧸ L :=
          L.mkQ.restrictScalars R ∘ₗ LinearMap.pi fun j => θ.toLinearMap ∘ₗ LinearMap.proj j
        have hφ : Function.Surjective φ := L.mkQ_surjective.comp gn.surjective
        have hker : LinearMap.ker φ = L₀.restrictScalars R :=
          Submodule.ext fun v => Submodule.Quotient.mk_eq_zero L
        (Submodule.Quotient.restrictScalarsEquiv R L₀).symm ≪≫ₗ
          Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ φ.quotKerEquivOfSurjective hφ
      obtain ⟨_, _⟩ := hI.projective_of_projective_quotient n e L₀
        (fun t ht v => by
          show gn (t • v) ∈ L
          rw [map_smulₛₗ]
          exact hL _ ((hmem e _).2 (by
            show θ.symm (θ t) ∈ I ^ e
            rw [θ.symm_apply_apply]; exact ht)) _)
        (.of_equiv q.symm) (.equiv q.symm)
      let g : L₀ ≃ₛₗ[(θ.toRingEquiv : S₀ →+* S)] L :=
        { toFun := fun v => ⟨gn v.1, v.2⟩
          map_add' := fun a b => Subtype.ext (map_add gn a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smulₛₗ gn c a.1)
          invFun := fun w => ⟨gn.symm w.1, by
            show gn (gn.symm w.1) ∈ L
            rw [gn.apply_symm_apply]; exact w.2⟩
          left_inv := fun a => Subtype.ext (gn.symm_apply_apply a.1)
          right_inv := fun b => Subtype.ext (gn.apply_symm_apply b.1) }
      exact ⟨Module.Projective.of_equiv g,
        Module.Finite.of_surjective g.toLinearMap g.surjective⟩ }

/-- Being monogenic of a degree does not depend on the name of the algebra. -/
theorem isMonogenicOfDegree_of_algEquiv (θ : S₀ ≃ₐ[R] S) {a : ℕ}
    (hI : IsMonogenicOfDegree R I a) : IsMonogenicOfDegree R (I.map θ.toRingHom) a := by
  have hpow : ∀ e : ℕ, (I.map θ.toRingHom) ^ e = (I ^ e).map θ.toRingHom := fun e =>
    (Ideal.map_pow θ.toRingHom I e).symm
  let q := fun e => (Ideal.quotientEquivAlg (I ^ e) ((I.map θ.toRingHom) ^ e) θ
    (hpow e)).toLinearEquiv
  refine ⟨fun e => ?_, fun e => ?_, fun e p => ?_, fun m hm E => ?_⟩
  · have := hI.finite_quotient e
    exact Module.Finite.equiv (q e)
  · have := hI.projective_quotient e
    exact Module.Projective.of_equiv (q e)
  · rw [← Module.rankAtStalk_eq_of_equiv (q e)]
    exact hI.rankAtStalk_quotient e p
  · obtain ⟨x, hx⟩ := hI.exists_generator m hm E
    refine ⟨θ x, fun s => ?_⟩
    obtain ⟨p, hp⟩ := hx (θ.symm s)
    refine ⟨p, ?_⟩
    rw [hpow, ← show (m.map (algebraMap R S₀)).map θ.toRingHom = m.map (algebraMap R S) by
        rw [Ideal.map_map]
        exact congrArg (Ideal.map · m) (RingHom.ext θ.commutes),
      ← Ideal.map_sup, ← θ.apply_symm_apply s, ← AlgHom.coe_coe θ, Polynomial.aeval_algHom_apply,
      ← map_sub]
    exact Ideal.mem_map_of_mem θ.toRingHom hp

end Transport

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The disc with all its points punctured. -/
abbrev punctureAll (D : PuncturedDiscData X) : PuncturedDiscData X where
  algebra := D.algebra
  points := D.points
  punctured := D.points
  punctured_subset := subset_rfl

section Param

variable [IsProper X.hom] {D : PuncturedDiscData X}
  {i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom}

omit [IsProper X.hom] in
/-- The functions of the test scheme on the disc are the parameters. -/
theorem discTestMap_eq_discParamMap (hi : IsDiscInclusion D.tuple i) :
    (Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv ≫ PuncturedDiscData.discTestMap D.tuple =
      CommRingCat.ofHom (discParamMap (R := D.algebra) i) := by
  apply Spec.map_injective
  rw [SpecMap_discParamMap]
  refine hom_ext_of_tower (Z := fun n => (graphsNeighbourhood D.tuple).obj n)
    (fun n => limit.π ((graphsNeighbourhood D.tuple).op ⋙ Scheme.Γ) (op n))
    (fun r hr => eq_zero_of_forall_mem_discKer D.tuple r fun n =>
      (mem_discKer D.tuple).2 (hr n)) fun n => ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  show neighbourhoodToDisc D.tuple n ≫ _ = neighbourhoodToDisc D.tuple n ≫ _
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.snd _ _) (hi n)))).symm
  have e : Spec.map (limit.π ((graphsNeighbourhood D.tuple).op ⋙ Scheme.Γ) (op n)) ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv ≫
        PuncturedDiscData.discTestMap D.tuple) =
        Spec.map (PuncturedDiscData.neighbourhoodToTest D.tuple n).appTop ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv := by
    refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (PuncturedDiscData.discTestMap_π D.tuple (op n))))).trans ?_)
    exact Spec.map_comp _ _
  refine (Category.assoc _ _ _).trans
    ((congrArg (((graphsNeighbourhood D.tuple).obj n).toSpecΓ ≫ ·) e).trans ?_)
  refine (Scheme.toSpecΓ_naturality_assoc (PuncturedDiscData.neighbourhoodToTest D.tuple n) _).symm
    |>.trans ?_
  refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
  rw [← Scheme.isoSpec_Spec_inv]
  exact (Spec (CommRingCat.of D.algebra)).isoSpec.hom_inv_id

/-- The algebra of the test scheme acts on the functions by the parameters. -/
theorem baseHom_eq (hi : IsDiscInclusion D.tuple i) :
    D.baseHom = (toPuncturedAt D.tuple D.puncturedLabels).hom.comp
      (discParamMap (R := D.algebra) i) := by
  have h : D.baseMap = CommRingCat.ofHom (discParamMap (R := D.algebra) i) ≫
      toPuncturedAt D.tuple D.puncturedLabels :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (discTestMap_eq_discParamMap hi))
  exact congrArg CommRingCat.Hom.hom h

/-- With nothing punctured the functions are those of the disc. -/
theorem bijective_toPuncturedAt (hD : D.punctured = ∅) :
    Function.Bijective (toPuncturedAt D.tuple D.puncturedLabels).hom := by
  have e : puncturedAt D.tuple D.puncturedLabels = ⊤ := by
    refine eq_top_iff.2 fun q _ hq => ?_
    obtain ⟨p, hp, -⟩ := Set.mem_iUnion₂.1 hq
    change p.1 ∈ D.punctured at hp
    rw [hD] at hp
    cases hp
  have hm : IsIso ((Spec (discRing D.tuple)).presheaf.map
      (homOfLE (le_top : puncturedAt D.tuple D.puncturedLabels ≤ ⊤)).op) := by
    refine ⟨(Spec (discRing D.tuple)).presheaf.map (homOfLE e.ge).op, ?_, ?_⟩ <;>
      rw [← Functor.map_comp, ← (Spec (discRing D.tuple)).presheaf.map_id] <;>
      exact congrArg _ (Subsingleton.elim _ _)
  have : IsIso (toPuncturedAt D.tuple D.puncturedLabels) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hm
  exact ConcreteCategory.bijective_of_isIso (toPuncturedAt D.tuple D.puncturedLabels)

end Param

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X}

/-- The ideal of the graphs in the functions. -/
abbrev graphsFunctionsIdeal (D : PuncturedDiscData X) :
    Ideal (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
  (RingHom.ker (discRestrict D.tuple 0)).map (toPuncturedAt D.tuple D.puncturedLabels).hom

/-- **The ideal of the graphs is monogenic of degree the number of the points.** -/
theorem isMonogenicOfDegree_graphs (hD : D.punctured = ∅) :
    IsMonogenicOfDegree D.algebra (graphsFunctionsIdeal D) D.points.card := by
  classical
  have : IsAffine (testScheme D.algebra).left := inferInstance
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (X := X) (S := testScheme D.algebra) D.tuple
  let := (discParamMap (R := D.algebra) i).toAlgebra
  let θ : discRing D.tuple ≃ₐ[D.algebra] (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
    AlgEquiv.ofBijective
      { (toPuncturedAt D.tuple D.puncturedLabels).hom with
        commutes' := fun r => (DFunLike.congr_fun (baseHom_eq hi) r).symm }
      (bijective_toPuncturedAt hD)
  have h := isMonogenicOfDegree_of_algEquiv θ
    (isMonogenicOfDegree_discKer (R := D.algebra) (x := D.tuple) hi)
  rwa [Fintype.card_coe] at h

/-- **The ideal of the graphs is a band ideal, the functions off it being those of the punctured
disc.** -/
theorem isBandIdeal_graphs (hD : D.punctured = ∅) (f : D ⟶ punctureAll D)
    (hf : f.map = 𝟙 D.algebra) :
    letI := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
    IsBandIdeal D.algebra (PuncturedDiscData.functionsFunctor.obj (punctureAll D) : Type u)
      (graphsFunctionsIdeal D) := by
  let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (X := X) (S := testScheme D.algebra) D.tuple
  let := (discParamMap (R := D.algebra) i).toAlgebra
  let θ : discRing D.tuple ≃ₐ[D.algebra] (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
    AlgEquiv.ofBijective
      { (toPuncturedAt D.tuple D.puncturedLabels).hom with
        commutes' := fun r => (DFunLike.congr_fun (baseHom_eq hi) r).symm }
      (bijective_toPuncturedAt hD)
  have hall : puncturedAt D.tuple (punctureAll D).puncturedLabels =
      (show (Spec (discRing D.tuple)).Opens from puncturedDisc D.tuple) := by
    have h : puncturedAt D.tuple (Set.range (id : {p // p ∈ D.points} → _)) =
        puncturedDisc D.tuple :=
      (hi.preimage_graphsComplementOpens id).symm.trans hi.preimage_compl_support
    refine Eq.trans ?_ h
    exact congrArg (puncturedAt D.tuple) (Set.ext fun p => iff_of_true p.2 ⟨p, rfl⟩)
  let ι := (Spec (discRing D.tuple)).presheaf.map (eqToHom hall).op
  let η := (asIso ι).commRingCatIsoToRingEquiv
  refine isBandIdeal_of_ringEquiv θ η (fun s => ?_) (hi.isBandIdeal (R := D.algebra))
  have hd : Spec.map (PuncturedDiscData.isSubtuple f).discMap = 𝟙 _ := by
    rw [(PuncturedDiscData.isSubtuple f).discMap_id
      ((congrArg testHom hf).trans (PuncturedDiscData.testHom_id D.algebra))]
    exact Spec.map_id _
  have hto : toPuncturedAt D.tuple D.puncturedLabels ≫ PuncturedDiscData.functionsMap f =
      (PuncturedDiscData.isSubtuple f).discMap ≫
        toPuncturedAt D.tuple (punctureAll D).puncturedLabels :=
    ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap
      (PuncturedDiscData.puncturedAt_le f)
  refine Eq.trans ?_ (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hto) s).symm
  rw [(PuncturedDiscData.isSubtuple f).discMap_id
      ((congrArg testHom hf).trans (PuncturedDiscData.testHom_id D.algebra))]
  show ι (algebraMap (discRing D.tuple) _ s) =
    toPuncturedAt D.tuple (punctureAll D).puncturedLabels s
  rw [IsAffineOpen.algebraMap_Spec_obj, ← CategoryTheory.comp_apply, Category.assoc,
    ← Functor.map_comp]
  rfl

end LanglandsSpectral

end
