import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.SplitAlgebra
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Basis
import Canon.Lemmas.GeometricCanonicalBasis.Linear
import Canon.Lemmas.GeometricCanonicalBasis.ProEtaleCover
import Canon.Lemmas.GeometricCanonicalBasis.Restriction

/-!
# Direct images along finite étale coverings

Let `f : Y ⟶ X` be a finite étale covering of constant degree. A sheaf of `ℚ̄_ℓ`-modules on `X` is a
direct summand of the direct image of its inverse image on `Y`: the sum over the points of the
fibres is a multiple of a projection.

## Main results

* `exists_unit_comp_eq`: the sum over the points of the fibres.
* `isSplitMono_unit`: sheaves on connected affine schemes are direct summands.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Lift

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [WeaklyEtale f] {U V W : X.ProEt}

set_option backward.isDefEq.respectTransparency false in
/-- A morphism to the base change of a weakly étale scheme, considered as a scheme over `X`. -/
noncomputable def proEtMapLift (a : V ⟶ U) (m : V.left ⟶ Y) (hm : m ≫ f = V.hom) :
    V ⟶ (proEtMap f).obj ((proEtBaseChange f).obj U) :=
  MorphismProperty.Over.homMk (pullback.lift a.left m ((Over.w a.hom).trans hm.symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans hm) trivial

set_option backward.isDefEq.respectTransparency false in
/-- The composition of the lift with the projection to `U` is the given morphism. -/
theorem proEtMapLift_counit (a : V ⟶ U) (m : V.left ⟶ Y) (hm : m ≫ f = V.hom) :
    proEtMapLift f a m hm ≫ (proEtMapAdjunction f).counit.app U = a :=
  proEt_hom_ext (pullback.lift_fst _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The lift is compatible with morphisms to its source. -/
theorem comp_proEtMapLift (h : W ⟶ V) (a : V ⟶ U) (m : V.left ⟶ Y) (hm : m ≫ f = V.hom) :
    h ≫ proEtMapLift f a m hm = proEtMapLift f (h ≫ a) (h.left ≫ m)
      ((Category.assoc _ _ _).trans ((congrArg (h.left ≫ ·) hm).trans (Over.w h.hom))) := by
  refine proEt_hom_ext (pullback.hom_ext ?_ ?_)
  · exact (Category.assoc h.left _ _).trans
      ((congrArg (h.left ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _).symm)
  · exact (Category.assoc h.left _ _).trans
      ((congrArg (h.left ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The lift is compatible with morphisms from `U`. -/
theorem proEtMapLift_map {U' : X.ProEt} (a : V ⟶ U) (m : V.left ⟶ Y) (hm : m ≫ f = V.hom)
    (g : U ⟶ U') : proEtMapLift f a m hm ≫ (proEtMap f).map ((proEtBaseChange f).map g) =
      proEtMapLift f (a ≫ g) m hm := by
  refine proEt_hom_ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

end Lift

section Retraction

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : Y ⟶ X) [WeaklyEtale f] (F : AdicSheaf ℓ X)

variable {B : X.ProEt} {n : ℕ} (s : Fin n → (B.left ⟶ Y)) (hs : ∀ i, s i ≫ f = B.hom)

/-- The sum of the inverse images of a section along `n` sections of a base change. -/
noncomputable def sumLift {U V : X.ProEt} (a : V ⟶ U) (b : V ⟶ B)
    (t : F.val.obj (op ((proEtMap f).obj ((proEtBaseChange f).obj U)))) : F.val.obj (op V) :=
  ∑ i, restrictHom F (proEtMapLift f a (b.left ≫ s i)
    ((Category.assoc _ _ _).trans ((congrArg (b.left ≫ ·) (hs i)).trans (Over.w b.hom)))) t

variable {f F s}

/-- The sum over the sections is compatible with restriction. -/
theorem restrictHom_sumLift {U V W : X.ProEt} (h : W ⟶ V) (a : V ⟶ U) (b : V ⟶ B)
    (t : F.val.obj (op ((proEtMap f).obj ((proEtBaseChange f).obj U)))) :
    restrictHom F h (sumLift f F s hs a b t) = sumLift f F s hs (h ≫ a) (h ≫ b) t := by
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [restrictHom_restrictHom, comp_proEtMapLift]
  congr 2

/-- The sum over the sections is natural in `U`. -/
theorem sumLift_map {U U' V : X.ProEt} (g : U ⟶ U') (a : V ⟶ U) (b : V ⟶ B)
    (t : F.val.obj (op ((proEtMap f).obj ((proEtBaseChange f).obj U')))) :
    sumLift f F s hs a b (restrictHom F ((proEtMap f).map ((proEtBaseChange f).map g)) t) =
      sumLift f F s hs (a ≫ g) b t := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [restrictHom_restrictHom, proEtMapLift_map]

/-- The sum over the `n` sections maps the inverse image of a section `t` over `U` to
`n` times `t`. -/
theorem sumLift_counit {U V : X.ProEt} (a : V ⟶ U) (b : V ⟶ B) (t : F.val.obj (op U)) :
    sumLift f F s hs a b (restrictHom F ((proEtMapAdjunction f).counit.app U) t) =
      n • restrictHom F a t := by
  simp only [sumLift, restrictHom_restrictHom, proEtMapLift_counit]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- The sum over the sections is linear over the coefficients on `U`. -/
theorem sumLift_smul {U V : X.ProEt} (a : V ⟶ U) (b : V ⟶ B)
    (c : (coefficientSheaf ℓ X).obj.obj (op U))
    (t : F.val.obj (op ((proEtMap f).obj ((proEtBaseChange f).obj U)))) :
    sumLift f F s hs a b
        ((coefficientSheaf ℓ X).obj.map ((proEtMapAdjunction f).counit.app U).op c • t) =
      (coefficientSheaf ℓ X).obj.map a.op c • sumLift f F s hs a b t := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) Finset.smul_sum.symm
  rw [restrictHom_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    proEtMapLift_counit]

variable (hP : ∀ ⦃Z : X.ProEt⦄ (a b : Z ⟶ B) (x : Z.left), ∃ (O : Z.left.Opens)
  (π : Equiv.Perm (Fin n)), x ∈ O ∧ ∀ i, O.ι ≫ a.left ≫ s i = O.ι ≫ b.left ≫ s (π i))

include hP in
/-- The sum over the sections does not depend on the morphism to `B`, if two such morphisms differ
locally by a permutation of the sections. -/
theorem sumLift_eq {U V : X.ProEt} (a : V ⟶ U) (b b' : V ⟶ B)
    (t : F.val.obj (op ((proEtMap f).obj ((proEtBaseChange f).obj U)))) :
    sumLift f F s hs a b t = sumLift f F s hs a b' t := by
  choose O π hO h using hP b b'
  refine eq_of_restrictHom_eq F (mem_topology_of_opens O (fun x ↦ ⟨x, hO x⟩)
    (.ofArrows _ fun x ↦ proEtOpenι V (O x)) fun x ↦ Sieve.ofArrows_mk _ _ x) ?_
  rintro W _ ⟨_, g, _, ⟨x⟩, rfl⟩
  rw [← restrictHom_restrictHom, ← restrictHom_restrictHom, restrictHom_sumLift hs _ a b,
    restrictHom_sumLift hs _ a b']
  congr 1
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Equiv.sum_comp (π x) _)
  congr 3
  exact h x i

include hP in
/-- The sum over the points of the fibres of a covering. -/
theorem exists_restrictHom_eq_sumLift (hB : (Scheme.ProEt.topology X).CoversTop fun _ : Unit ↦ B)
    {U : X.ProEt} (t : F.val.obj (op ((proEtMap f).obj ((proEtBaseChange f).obj U)))) :
    ∃ r : F.val.obj (op U), ∀ ⦃V : X.ProEt⦄ (a : V ⟶ U) (b : V ⟶ B),
      restrictHom F a r = sumLift f F s hs a b t := by
  obtain ⟨r, hr⟩ := exists_restrictHom_eq F (hB U)
    (fun V a h ↦ sumLift f F s hs a h.choose_spec.some t)
    fun V W a ha h ↦ (restrictHom_sumLift hs _ _ _ _).trans (sumLift_eq hs hP _ _ _ _)
  exact ⟨r, fun V a b ↦ (hr a ⟨⟨⟩, ⟨b⟩⟩).trans (sumLift_eq hs hP _ _ _ _)⟩

include hs hP in
/-- A sheaf is a direct summand of the direct image of its restriction to a covering of constant
degree. -/
theorem exists_unit_comp_eq (hB : (Scheme.ProEt.topology X).CoversTop fun _ : Unit ↦ B) :
    ∃ r : (AdicSheaf.pushforward ℓ f).obj ((AdicSheaf.restriction ℓ f).obj F) ⟶ F,
      (restrictionPushforwardAdjunction ℓ f).unit.app F ≫ r = n • 𝟙 F := by
  choose r hr using fun U ↦ exists_restrictHom_eq_sumLift (F := F) (U := U) hs hP hB
  have hext {U : X.ProEt} {t t' : F.val.obj (op U)} (h : ∀ ⦃V : X.ProEt⦄ (a : V ⟶ U) (_ : V ⟶ B),
      restrictHom F a t = restrictHom F a t') : t = t' :=
    eq_of_restrictHom_eq F (hB U) fun V a ha ↦ h a ha.choose_spec.some
  have hadd (U : X.ProEt) t t' : r U (t + t') = r U t + r U t' := hext fun V a b ↦ by
    rw [map_add, hr U _ a b, hr U _ a b, hr U _ a b]
    exact (Finset.sum_congr rfl fun i _ ↦ map_add _ _ _).trans Finset.sum_add_distrib
  have hsmul (U : X.ProEt) (c : (coefficientSheaf ℓ X).obj.obj (op U)) t :
      r U ((coefficientSheaf ℓ X).obj.map ((proEtMapAdjunction f).counit.app U).op c • t) =
        c • r U t := hext fun V a b ↦ by
    rw [restrictHom_smul, hr U _ a b, hr U _ a b, sumLift_smul]
  have hmap {U U' : X.ProEt} (g : U ⟶ U') t :
      r U (restrictHom F ((proEtMap f).map ((proEtBaseChange f).map g)) t) =
        restrictHom F g (r U' t) := hext fun V a b ↦ by
    rw [restrictHom_restrictHom, hr U _ a b, hr U' _ _ b, sumLift_map]
  have hcounit (U : X.ProEt) t :
      r U (restrictHom F ((proEtMapAdjunction f).counit.app U) t) = n • t := hext fun V a b ↦ by
    rw [map_nsmul, hr U _ a b, sumLift_counit]
  let G := (AdicSheaf.pushforward ℓ f).obj ((AdicSheaf.restriction ℓ f).obj F)
  let r' (U : X.ProEtᵒᵖ) : G.val.obj U →ₗ[(coefficientSheaf ℓ X).obj.obj U] F.val.obj U :=
    { toFun := r U.unop
      map_add' := hadd U.unop
      map_smul' := hsmul U.unop }
  refine ⟨⟨⟨fun U ↦ ModuleCat.ofHom (X := G.val.obj U) (Y := F.val.obj U) (r' U),
    fun {U U'} g ↦ ?_⟩⟩, ?_⟩
  · ext t
    exact hmap g.unop t
  · ext U t
    let φ : (F ⟶ F) →+ F.val.obj U := ⟨⟨fun g ↦ (g.val.app U).hom t, rfl⟩, fun _ _ ↦ rfl⟩
    exact (hcounit U.unop t).trans (map_nsmul φ n (𝟙 F)).symm

end Retraction

/-- A quasi-compact surjective object of the pro-étale site covers the final object. -/
theorem coversTop_of_surjective {X : Scheme.{u}} (B : X.ProEt) [QuasiCompact B.hom]
    [Surjective B.hom] : (Scheme.ProEt.topology X).CoversTop fun _ : Unit ↦ B := by
  let b : B ⟶ .mk (𝟙 X) := MorphismProperty.Over.homMk B.hom (Category.comp_id _) trivial
  have hT : IsTerminal (Scheme.ProEt.mk (𝟙 X)) := .ofUniqueHom
    (fun U ↦ MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial)
    fun U g ↦ proEt_hom_ext ((Category.comp_id _).symm.trans (Over.w g.hom))
  have : QuasiCompact b.left := ‹QuasiCompact B.hom›
  refine (GrothendieckTopology.coversTop_iff_of_isTerminal _ _ hT _).2
    ((Scheme.ProEt.topology X).superset_covering ?_ (Precoverage.generate_mem_toGrothendieck
      (ofArrows_mem_precoverage_of_finite (fun _ : Unit ↦ B) (fun _ ↦ b)
        fun x ↦ ⟨⟨⟩, B.hom.surjective x⟩)))
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact ⟨⟨⟩, ⟨𝟙 _⟩⟩

open TensorProduct in
/-- A sheaf on a connected affine scheme is a direct summand of the direct image of its inverse
image along a finite étale covering. -/
theorem isSplitMono_unit {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]
    [Etale f] [IsAffine X] [PreconnectedSpace X] [Nonempty Y] (F : AdicSheaf ℓ X) :
    IsSplitMono ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app F) := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  let _ := f.appTop.hom.toAlgebra
  have : Algebra.Etale Γ(X, ⊤) Γ(Y, ⊤) := HasRingHomProperty.appTop @Etale f inferInstance
  have : Module.Finite Γ(X, ⊤) Γ(Y, ⊤) := f.finite_appTop
  have : PreconnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    X.isoSpec.hom.surjective.denseRange.preconnectedSpace X.isoSpec.hom.continuous
  obtain ⟨T, _, _, m, _, _, ⟨e⟩⟩ := exists_tensorProduct_algEquiv_fun Γ(X, ⊤) Γ(Y, ⊤)
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  have : Nontrivial Γ(Y, ⊤) := inferInstance
  have : Nontrivial (T ⊗[Γ(X, ⊤)] Γ(Y, ⊤)) := inferInstance
  have hm : m ≠ 0 := by
    rintro rfl
    exact not_subsingleton _ e.injective.subsingleton
  let q := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) T))
  have : Etale q := HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
  have : Surjective q := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  let B : X.ProEt := .mk (q ≫ X.isoSpec.inv)
  have : QuasiCompact B.hom := inferInstanceAs (QuasiCompact (q ≫ X.isoSpec.inv))
  have : Surjective B.hom := inferInstanceAs (Surjective (q ≫ X.isoSpec.inv))
  let s (i : Fin m) : Spec (.of T) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (splitHom e i).toRingHom) ≫ Y.isoSpec.inv
  have hs i : s i ≫ f = q ≫ X.isoSpec.inv := by
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Spec.map_comp_assoc]
    congr 3
    exact CommRingCat.hom_ext (splitHom e i).comp_algebraMap
  have hP ⦃Z : X.ProEt⦄ (a b : Z ⟶ B) (x : Z.left) : ∃ (O : Z.left.Opens)
      (π : Equiv.Perm (Fin m)), x ∈ O ∧ ∀ i, O.ι ≫ a.left ≫ s i = O.ι ≫ b.left ≫ s (π i) := by
    have hab : (a.left : Z.left ⟶ Spec (.of T)) ≫ q = b.left ≫ q :=
      (cancel_mono X.isoSpec.inv).1 ((Category.assoc _ _ _).trans
        (((Over.w a.hom).trans (Over.w b.hom).symm).trans (Category.assoc _ _ _).symm))
    obtain ⟨O, π, hx, h⟩ := exists_opens_comp_splitHom_eq e hab x
    exact ⟨O, π, hx, fun i ↦ congrArg (· ≫ Y.isoSpec.inv) (h i)⟩
  obtain ⟨r, hr⟩ := exists_unit_comp_eq (F := F) (B := B) hs hP (coversTop_of_surjective B)
  have : IsSplitMono ((restrictionPushforwardAdjunction ℓ f).unit.app F) := by
    refine ⟨⟨⟨(m : PadicAlgCl ℓ)⁻¹ • r, ?_⟩⟩⟩
    rw [Linear.comp_smul, hr, ← Nat.cast_smul_eq_nsmul (PadicAlgCl ℓ), smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm), one_smul]
    rfl
  have h := Adjunction.unit_leftAdjointUniq_hom_app (restrictionPushforwardAdjunction ℓ f)
    (AdicSheaf.pullbackPushforwardAdjunction ℓ f) F
  rw [← h]
  infer_instance

end ComparisonTheorems.GeometricCanonicalBasis
