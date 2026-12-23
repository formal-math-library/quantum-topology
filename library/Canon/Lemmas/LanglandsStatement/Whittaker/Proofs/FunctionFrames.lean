import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.FunctionModules

/-!
# The module of the exponential crystal along a function

The exponential crystal, pulled back to a smooth affine scheme along a function `t`, has a module
over the differential operators. At a point with algebra `A` its fibre has a frame for every element
of `A` that is `t` up to nilpotents, and the frames of two elements differ by the exponential of the
difference. The universal point and its first infinitesimal neighbourhood give a generator `g` over
the functions, with `D g = (D t) g` for all derivations `D`.

## Main results

* `DerivedGeometry.exists_functionFrames`: the frames.
* `DerivedGeometry.exists_generator`: the generator.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat TensorProduct
open AlgebraicGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap pointFunctor pointSpec)
open DerivedGeometry.SmoothCrystals DerivedGeometry.SmoothCrystals.ClassicalPoint

namespace LanglandsStatement

/-- The exponential of an element of square zero. -/
theorem nilpotentExp_eq_one_add {k : Type u} [CommRing k] [Algebra ℚ k] {A : Type u} [CommRing A]
    [Algebra k A] {x : A} (h : x ^ 2 = 0) : nilpotentExp (k := k) x = 1 + x := by
  let : Module ℚ A := Module.compHom A (algebraMap ℚ k)
  refine (IsNilpotent.exp_eq_sum h).trans ?_
  simp [Finset.sum_range_succ]

end LanglandsStatement

namespace DerivedGeometry

attribute [local instance] functionsModule

/-- The lift of the image of a class, from one of the class. -/
abbrev mapLift {k : Type u} [CommRing k] {p q : (semifreeClasses k).Elements} (φ : p ⟶ q)
    (a : ClassLift p) : ClassLift q :=
  ⟨CommDGAlgCat.zeroCyclesMap (underlyingAlgMap φ.val) a.1,
    (congrArg ((CommAlgCat.toReduction k).app _).hom
      (RanContractible.semifreePiZero_map_cycleClass φ.val a.1).symm).trans
        ((congrArg ((semifreeClasses k).map φ.val) a.2).trans φ.2)⟩

variable {k : Type u} [Field k] [CharZero k] {R : Type u} [CommRing R] [Algebra k R]
  [Algebra.Smooth k R] (t : R) {N : ModuleCat.{u} (differentialOperators k R)}
  {z w : (finiteTypePoints k R).FullSubcategory}

/-- The value of a lift of the class of a function. -/
abbrev liftValue (a : ClassLift (functionPoint t N z)) : ((finiteTypePoints k R).ι.obj z).alg :=
  (PointModels.standard k R).homologyAug ((finiteTypePoints k R).ι.obj z)
    (CommDGAlgCat.toZeroHomology (functionPoint t N z).1.1 a.1)

variable (N) in
/-- The elements that are the function up to nilpotents lift. -/
theorem exists_liftValue_eq (z : (finiteTypePoints k R).FullSubcategory)
    {s : ((finiteTypePoints k R).ι.obj z).alg}
    (hs : IsNilpotent (s - ((finiteTypePoints k R).ι.obj z).pt t)) :
    ∃ a : ClassLift (functionPoint t N z), liftValue t a = s := by
  obtain ⟨c, rfl⟩ := (PointModels.bijective_homologyAug (PointModels.isResolved_standard k R)
    ((finiteTypePoints k R).ι.obj z)).2 s
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨⟨a, toReduction_cycleClass_eq_functionClass (z := z) a hs⟩, rfl⟩

/-- The value of a difference of lifts. -/
theorem homologyAug_sub (a b : ClassLift (functionPoint t N z)) :
    (PointModels.standard k R).homologyAug ((finiteTypePoints k R).ι.obj z)
      (CommDGAlgCat.toZeroHomology (functionPoint t N z).1.1 (b.1 - a.1)) =
        liftValue t b - liftValue t a :=
  map_sub ((PointModels.standard k R).homologyAug ((finiteTypePoints k R).ι.obj z))
    (CommDGAlgCat.toZeroHomology (functionPoint t N z).1.1 b.1)
    (CommDGAlgCat.toZeroHomology (functionPoint t N z).1.1 a.1)

/-- Lifts whose values differ by a nilpotent. -/
theorem isNilpotent_toZeroHomology_sub {a b : ClassLift (functionPoint t N z)}
    (h : IsNilpotent (liftValue t b - liftValue t a)) :
    IsNilpotent (CommDGAlgCat.toZeroHomology (functionPoint t N z).1.1 (b.1 - a.1)) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, (PointModels.bijective_homologyAug (PointModels.isResolved_standard k R)
    ((finiteTypePoints k R).ι.obj z)).1 (Eq.trans ?_ (map_zero _).symm)⟩
  refine (map_pow ((PointModels.standard k R).homologyAug ((finiteTypePoints k R).ι.obj z))
    (CommDGAlgCat.toZeroHomology (functionPoint t N z).1.1 (b.1 - a.1)) m).trans ?_
  exact (congrArg (· ^ m) (homologyAug_sub t a b)).trans hm

/-- The value of the image of a lift. -/
theorem liftValue_mapLift (hx : ∀ {z w : (finiteTypePoints k R).FullSubcategory} (f : z ⟶ w),
      (semifreeClasses k).map ((finiteTypeModels k R).map f) (functionClass t z) =
        functionClass t w) (f : z ⟶ w) (a : ClassLift (functionPoint t N z)) :
    liftValue t (N := N) (z := w) (mapLift ((elementsFunctor
      (B := (finiteTypePoints k R).ι ⋙ (PointModels.standard k R).modulePairs N ⋙
        SemifreePair.toAlgebraForms k) (functionClass t) (map_functionClass t N hx)).map f) a) =
      ((finiteTypePoints k R).ι.map f).toAlgHom (liftValue t a) := by
  refine (congrArg (fun φ : ((PointModels.standard k R).alg.obj
    ((finiteTypePoints k R).ι.obj z)).1 ⟶ ((PointModels.standard k R).alg.obj
      ((finiteTypePoints k R).ι.obj w)).1 => ((PointModels.standard k R).aug
        ((finiteTypePoints k R).ι.obj w)).toAlgHom (φ.hom.toAlgHom a.1.1))
    (underlyingAlgMap_algebraMapHom ((PointModels.standard k R).alg.map
      ((finiteTypePoints k R).ι.map f)).hom)).trans ?_
  exact congrArg (fun φ => φ.toAlgHom a.1.1)
    ((PointModels.standard k R).aug_natural ((finiteTypePoints k R).ι.map f))

variable {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (θ : LeftClass.hoObj ((restrictSchemeDeRham (R := R)
        (𝟙 (pointSpec (affineLine.point k (.of k R) t)))).app _
      ((Prestack.underlyingPullback (deRhamMap (pointFunctor (affineLine k)
        (𝟙 (pointSpec _))))).app _ e)) ≅
    LeftClass.hoObj ((restrictFiniteType k R).app _
      ((PointModels.crystalSections (PointModels.isResolved_standard k R)).app _
        (ComposableArrows.mk₀ (PointModels.singleComplex N)))))
  (he : IsExponentialDModule e)

include θ he

/-- **The frames of the module** of the exponential crystal along a function. -/
theorem exists_functionFrames :
    ∃ μ : ∀ z : (finiteTypePoints k R).FullSubcategory, ClassLift (functionPoint t N z) →
        ((finiteTypePoints k R).ι.obj z).alg ⊗[R] N,
      (∀ z, Function.Bijective
          ((PointModels.standard k R).moduleClass N ((finiteTypePoints k R).ι.obj z)) → ∀ a,
        Function.Bijective fun r : ((finiteTypePoints k R).ι.obj z).alg => r • μ z a) ∧
      (∀ z a b, IsNilpotent (liftValue t b - liftValue t a) →
        μ z b = nilpotentExp (k := k) (liftValue t b - liftValue t a) • μ z a) ∧
      ∀ {z w : (finiteTypePoints k R).FullSubcategory} (f : z ⟶ w) a b,
        liftValue t b = ((finiteTypePoints k R).ι.map f).toAlgHom (liftValue t a) →
          fibreHom ((finiteTypePoints k R).ι.map f) (𝟙 N) (μ z a) = μ w b := by
  obtain ⟨hx, T, hT, hTn⟩ := exists_moduleClasses_comparison t θ
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := he.exists_classes
  have hs (z : (finiteTypePoints k R).FullSubcategory) (a : ClassLift (functionPoint t N z))
      (c : (((PointModels.standard k R).modulePairs N).obj
        ((finiteTypePoints k R).ι.obj z)).alg.1.zeroHomology) :
      (PointModels.standard k R).moduleClass N ((finiteTypePoints k R).ι.obj z)
        (T z (c • v (functionPoint t N z) a)) =
        (PointModels.standard k R).homologyAug ((finiteTypePoints k R).ι.obj z) c •
          (PointModels.standard k R).moduleClass N ((finiteTypePoints k R).ι.obj z)
            (T z (v (functionPoint t N z) a)) :=
    (congrArg _ ((T z).map_smul c _)).trans (PointModels.moduleClass_smul c _)
  have hv (z : (finiteTypePoints k R).FullSubcategory) (a b : ClassLift (functionPoint t N z))
      (h : IsNilpotent (liftValue t b - liftValue t a)) :
      (PointModels.standard k R).moduleClass N ((finiteTypePoints k R).ι.obj z)
        (T z (v (functionPoint t N z) b)) =
        nilpotentExp (k := k) (liftValue t b - liftValue t a) •
          (PointModels.standard k R).moduleClass N ((finiteTypePoints k R).ι.obj z)
            (T z (v (functionPoint t N z) a)) := by
    have hn := isNilpotent_toZeroHomology_sub t h
    refine (congrArg (fun x => (PointModels.standard k R).moduleClass N
      ((finiteTypePoints k R).ι.obj z) (T z x)) (hv₂ (functionPoint t N z) a b hn)).trans ?_
    refine (hs z a _).trans (congrArg (· • _) ?_)
    refine (map_nilpotentExp ((PointModels.standard k R).homologyAug
      ((finiteTypePoints k R).ι.obj z)) hn).trans ?_
    exact congrArg (nilpotentExp (k := k)) (homologyAug_sub t a b)
  refine ⟨fun z a => (PointModels.standard k R).moduleClass N ((finiteTypePoints k R).ι.obj z)
    (T z (v (functionPoint t N z) a)), fun z hz a => ?_, hv, fun {z w} f a b h => ?_⟩
  · refine (Function.Bijective.of_comp_iff _ (PointModels.bijective_homologyAug
      (PointModels.isResolved_standard k R) ((finiteTypePoints k R).ι.obj z))).1 ?_
    exact (congrArg Function.Bijective (funext (hs z a))).mp (hz.comp ((hT z).comp (hv₁ _ a)))
  · let φ := (elementsFunctor (B := (finiteTypePoints k R).ι ⋙
      (PointModels.standard k R).modulePairs N ⋙ SemifreePair.toAlgebraForms k) (functionClass t)
        (map_functionClass t N hx)).map f
    have h₀ : liftValue t b - liftValue t (N := N) (z := w) (mapLift φ a) = 0 :=
      sub_eq_zero.2 (h.trans (liftValue_mapLift t hx f a).symm)
    refine (PointModels.moduleClass_map ((finiteTypePoints k R).ι.map f) _).symm.trans ?_
    refine (congrArg ((PointModels.standard k R).moduleClass N ((finiteTypePoints k R).ι.obj w))
      ((hTn f _).symm.trans (congrArg (T w) (hv₃ φ a (mapLift φ a) rfl)))).trans ?_
    refine Eq.trans ?_ (hv w (mapLift φ a) b (h₀ ▸ IsNilpotent.zero)).symm
    refine (one_smul _ _).symm.trans (congrArg (· • _) ?_)
    rw [h₀, nilpotentExp_eq_one_add (zero_pow two_ne_zero), add_zero]

/-- **The module of the exponential crystal along a function** has a generator `g` over the
functions, with `D g = (D t) g` for all derivations `D`. -/
theorem exists_generator :
    ∃ g : N, (∀ x : N, ∃! r : R, mulOperator (k := k) r • g = x) ∧
      ∀ (D : Derivation k R R) (P : differentialOperators k R),
        (∀ r, (P : Module.End k R) r = D r) → P • g = mulOperator (k := k) (D t) • g := by
  obtain ⟨μ, hμ₁, hμ₂, hμ₃⟩ := exists_functionFrames t θ he
  let u₀ : (finiteTypePoints k R).FullSubcategory :=
    ⟨universal k R, show Algebra.FiniteType k R from inferInstance⟩
  let u₁ : (finiteTypePoints k R).FullSubcategory := ⟨tangent k R, finiteType_tangent k R⟩
  obtain ⟨a, ha⟩ := exists_liftValue_eq t N u₀ (s := t) ((sub_self (G := R) t).symm ▸ .zero)
  obtain ⟨g, hg⟩ := (PointModels.bijective_one_tmul N).2 (μ u₀ a)
  refine ⟨g, fun x => ?_, fun D P hP => ?_⟩
  · have h : Function.Bijective fun r : R => (1 : (universal k R).alg) ⊗ₜ[R]
        ((mulOperator r : differentialOperators k R) • g) :=
      (congrArg Function.Bijective (funext fun r => (congrArg (r • ·) hg.symm).trans
        (PointModels.algebraMap_smul_one_tmul (z := universal k R) r g))).mp
          (hμ₁ u₀ PointModels.bijective_moduleClass_universal a)
    exact ((Function.Bijective.of_comp_iff' (PointModels.bijective_one_tmul N) _).1
      h).existsUnique x
  · have key (D' : Derivation k R R) : ∃ b : ClassLift (functionPoint t N u₁),
        liftValue t b = (along D').toAlgHom t :=
      exists_liftValue_eq t N u₁
        ⟨2, (congrArg (· ^ 2) (along_toAlgHom_sub D' t)).trans (smul_epsilon_sq k (D' t))⟩
    have hμ (D' : Derivation k R R) {P' : differentialOperators k R}
        (hP' : ∀ r, (P' : Module.End k R) r = D' r) (b : ClassLift (functionPoint t N u₁))
        (hb : liftValue t b = (along D').toAlgHom t) :
        μ u₁ b = (1 : (tangent k R).alg) ⊗ₜ[R] g + epsilon k R ⊗ₜ[R] (P' • g) :=
      (hμ₃ (ObjectProperty.homMk (along D') : u₀ ⟶ u₁) a b
        (hb.trans (congrArg (along D').toAlgHom ha.symm))).symm.trans
          ((congrArg (fibreHom (along D') (𝟙 N)) hg.symm).trans (fibreHom_along D' hP' g))
    obtain ⟨b, hb⟩ := key D
    obtain ⟨b₀, hb₀⟩ := key 0
    have hb' : liftValue t b - liftValue t b₀ = D t • epsilon k R := by
      refine (congrArg₂ (· - ·) hb (hb₀.trans ?_)).trans (along_toAlgHom_sub D t)
      exact sub_eq_zero.1 ((along_toAlgHom_sub 0 t).trans (zero_smul R _))
    have hsq : (liftValue t b - liftValue t b₀) ^ 2 = 0 :=
      (congrArg (· ^ 2) hb').trans (smul_epsilon_sq k (D t))
    have h := hμ₂ u₁ b₀ b ⟨2, hsq⟩
    rw [nilpotentExp_eq_one_add hsq, add_smul, one_smul, hμ 0 (P' := 0) (fun _ => rfl) b₀ hb₀,
      hμ D hP b hb, zero_smul, tmul_zero, add_zero] at h
    refine eq_of_epsilon_tmul_eq (k := k) (add_left_cancel (h.trans ?_))
    refine congrArg ((1 : (tangent k R).alg) ⊗ₜ[R] g + ·) ?_
    exact (congrArg (fun c : (tangent k R).alg => c • (1 ⊗ₜ[R] g)) hb').trans
      (smul_epsilon_smul_one_tmul (D t) g)

end DerivedGeometry

end
