import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.SmoothChart

/-!
# Smooth quasi-finite charts detect crystals

Let a prestack in groupoids have algebras of isomorphisms of finite type between the pullbacks of
each of its points over domains of finite type, up to algebraic covers of the domains, as
prestacks with diagonal of finite type do.  A crystal supported in a set `Z` of rational points is
then acyclic, after a field extension, at every dg point over a field point that has a model
avoiding `Z`.  By induction on the kernel of
the model: either the model has finite rational fibres on a smooth open, so lies under a chart,
or its generic point is isomorphic, after an extension, to a point of a proper closed subset.
So where such models exist for all field points and reach smooth locally, a crystal with no value
at charts avoiding `Z` is zero.

## Main results

* `LanglandsTheory.exists_extension_forall`: the induction, for any property of dg points;
* `LanglandsTheory.exists_extension_forall_homologyVanishes`: acyclicity after an extension.
* `LanglandsTheory.forall_homologyVanishes_of_isSupportedIn`: the crystal is acyclic.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement ReducedPoints

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k]

/-- Each point over a domain of finite type has a pullback `a` along an algebraic injective map of
domains of finite type for which an algebra of finite type with two maps from the algebra of `a`
detects which pairs of rational points have isomorphic pullbacks of `a`, and whose field points
give such pullbacks after an extension. -/
def HasIsomorphismAlgebras (X : ClassicalPrestack k) : Prop :=
  ∀ a₀ : X.obj, IsDomain (X.p.obj a₀) → Algebra.FiniteType k (X.p.obj a₀) →
    ∃ (a : X.obj) (m : a₀ ⟶ a), IsDomain (X.p.obj a) ∧ Algebra.FiniteType k (X.p.obj a) ∧
      Function.Injective (X.p.map m).hom ∧
      (∀ x : X.p.obj a, x ≠ 0 → ∃ y, y ≠ 0 ∧ x ∣ (X.p.map m).hom y) ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (q₁ q₂ : X.p.obj a →ₐ[k] B),
        Algebra.FiniteType k B ∧
        (∀ (b : X.obj) (φ ψ : a ⟶ b) (e : X.p.obj b ≅ CommAlgCat.of k k),
          ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (r : B →ₐ[k] L),
            r.comp q₁ = (Algebra.ofId k L).comp (X.p.map φ ≫ e.hom).hom ∧
              r.comp q₂ = (Algebra.ofId k L).comp (X.p.map ψ ≫ e.hom).hom) ∧
        ∀ (L : Type u) [Field L] [Algebra k L] (r : B →ₐ[k] L),
          ∃ (L' : Type u) (_ : Field L') (_ : Algebra k L') (g : L →ₐ[k] L') (c : X.obj)
            (φ ψ : a ⟶ c) (h : X.p.obj c = CommAlgCat.of k L'),
            X.p.map φ ≫ eqToHom h = CommAlgCat.ofHom ((g.comp r).comp q₁) ∧
              X.p.map ψ ≫ eqToHom h = CommAlgCat.ofHom ((g.comp r).comp q₂)

variable [CharZero k] [IsAlgClosed k] {X : ClassicalPrestack k}

omit [CharZero k] [IsAlgClosed k] in
/-- A point moves along a map of algebras to a point over an isomorphic algebra. -/
theorem exists_pushforward (a : X.obj) {A : CommAlgCat.{u} k} (f : X.p.obj a ⟶ A) :
    ∃ (a' : X.obj) (m : a ⟶ a') (e : X.p.obj a' ≅ A), X.p.map m ≫ e.hom = f := by
  obtain ⟨a', m, hm⟩ := X.exists_lift a f
  have h := IsHomLift.fac' X.p f m
  exact ⟨a', m, eqToIso (IsHomLift.codomain_eq X.p f m), by simp [h]⟩

omit [CharZero k] [IsAlgClosed k] in
/-- A point whose pairs are finite on `D(g)` has finite rational fibres after a localisation in
which `g` is invertible. -/
theorem hasFiniteRationalFibres_of_pairedPoints {a a' : X.obj} (m : a ⟶ a') [Epi (X.p.map m)]
    {B : Type u} [CommRing B] [Algebra k B] (q₁ q₂ : X.p.obj a →ₐ[k] B)
    (hq : ∀ (b : X.obj) (φ ψ : a ⟶ b) (e : X.p.obj b ≅ CommAlgCat.of k k),
      ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (r : B →ₐ[k] L),
        r.comp q₁ = (Algebra.ofId k L).comp (X.p.map φ ≫ e.hom).hom ∧
          r.comp q₂ = (Algebra.ofId k L).comp (X.p.map ψ ≫ e.hom).hom)
    (g : X.p.obj a) (hg : IsUnit ((X.p.map m).hom g))
    (hfin : ∀ y : X.p.obj a →ₐ[k] k, y g ≠ 0 → (pairedPoints q₁ q₂ y).Finite) :
    HasFiniteRationalFibres X a' := by
  rintro c ⟨e⟩
  by_cases h : Nonempty {f : X.p.obj a' ⟶ X.p.obj c // ∃ ψ : a' ⟶ c, X.p.map ψ = f}
  swap
  · have := not_nonempty_iff.1 h
    infer_instance
  obtain ⟨f₀, ψ₀, hψ₀⟩ := h
  let y := (X.p.map (m ≫ ψ₀) ≫ e.hom).hom
  have hy : y g ≠ 0 := by
    refine IsUnit.ne_zero ?_
    have := (hg.map (f₀ ≫ e.hom).hom)
    simpa [y, hψ₀] using this
  have := (hfin y hy).to_subtype
  refine Finite.of_injective (β := pairedPoints q₁ q₂ y)
    (fun f => ⟨(X.p.map m ≫ f.1 ≫ e.hom).hom, ?_⟩) fun f f' h => Subtype.ext ?_
  · obtain ⟨ψ, hψ⟩ := f.2
    obtain ⟨L, _, _, r, h₁, h₂⟩ := hq c (m ≫ ψ₀) (m ≫ ψ) e
    refine ⟨L, inferInstance, inferInstance, r, h₁, ?_⟩
    rw [h₂, X.p.map_comp, hψ, Category.assoc]
  · exact (cancel_mono e.hom).1 ((cancel_epi (X.p.map m)).1
      (CommAlgCat.hom_ext (congrArg Subtype.val h)))

omit [IsAlgClosed k] in
/-- A property of dg points that holds under the injective field points of smooth charts avoiding
`Z` holds over the generic points of a point avoiding `Z` whose pairs are generically finite. -/
theorem forall_of_finite_pairs {Z : Set X.obj}
    {Q : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌ → Prop}
    (hQ : ∀ (b : X.obj) [Algebra.Smooth k (X.p.obj b)] [IsDomain (X.p.obj b)],
      HasFiniteRationalFibres X b → AvoidsPoints X b Z →
        ∀ (L : Type u) [Field L] [Algebra k L] (γ : X.p.obj b →ₐ[k] L), Function.Injective γ →
          ∀ (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
            (φ : b ⟶ ClassicalPrestack.classicalPointAt y)
            (ι : CommAlgCat.of k L ⟶ X.p.obj (ClassicalPrestack.classicalPointAt y)),
            X.p.map φ = CommAlgCat.ofHom γ ≫ ι → Q y)
    {a : X.obj} [IsDomain (X.p.obj a)]
    [Algebra.FiniteType k (X.p.obj a)] {B : Type u} [CommRing B] [Algebra k B]
    (q₁ q₂ : X.p.obj a →ₐ[k] B)
    (hq : ∀ (b : X.obj) (φ ψ : a ⟶ b) (e : X.p.obj b ≅ CommAlgCat.of k k),
      ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (r : B →ₐ[k] L),
        r.comp q₁ = (Algebra.ofId k L).comp (X.p.map φ ≫ e.hom).hom ∧
          r.comp q₂ = (Algebra.ofId k L).comp (X.p.map ψ ≫ e.hom).hom)
    (g : X.p.obj a) (hg : g ≠ 0)
    (hfin : ∀ y : X.p.obj a →ₐ[k] k, y g ≠ 0 → (pairedPoints q₁ q₂ y).Finite)
    (ha : AvoidsPoints X a Z) {L : Type u} [Field L] [Algebra k L] (γ : X.p.obj a →ₐ[k] L)
    (hγ : Function.Injective γ) (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (φ : a ⟶ ClassicalPrestack.classicalPointAt y)
    (ι : CommAlgCat.of k L ⟶ X.p.obj (ClassicalPrestack.classicalPointAt y))
    (h : X.p.map φ = CommAlgCat.ofHom γ ≫ ι) : Q y := by
  obtain ⟨gs, hgs, hsmooth⟩ := exists_ne_zero_and_smooth_away (k := k) (X.p.obj a)
  have hne : gs * g ≠ 0 := mul_ne_zero hgs hg
  obtain ⟨a', m, e, hm⟩ := exists_pushforward a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) (Localization.Away (gs * g))))
  have hm' : ∀ x, e.hom.hom ((X.p.map m).hom x) = algebraMap _ (Localization.Away (gs * g)) x :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm)
  let ε := CommAlgCat.algEquivOfIso e
  have := hsmooth g
  have : Algebra.Smooth k (X.p.obj a') := Algebra.Smooth.of_equiv ε.symm
  have : IsDomain (Localization.Away (gs * g)) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  have : IsDomain (X.p.obj a') := ε.toMulEquiv.isDomain _
  have : Epi (X.p.map m) := ⟨fun {C} u v h => (cancel_epi e.inv).1 (CommAlgCat.hom_ext
    (IsLocalization.algHom_ext (Submonoid.powers (gs * g)) (AlgHom.ext fun x => by
      show u.hom (e.inv.hom (algebraMap _ _ x)) = v.hom (e.inv.hom (algebraMap _ _ x))
      rw [← hm' x, ← ConcreteCategory.comp_apply e.hom e.inv, e.hom_inv_id]
      exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) x)))⟩
  have hu : IsUnit ((X.p.map m).hom g) := by
    refine (isUnit_map_iff ε ((X.p.map m).hom g)).1 ?_
    show IsUnit (e.hom.hom ((X.p.map m).hom g))
    rw [hm']
    exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left g gs))
      (IsLocalization.Away.algebraMap_isUnit (gs * g))
  have hunit : ∀ t : Submonoid.powers (gs * g), IsUnit (γ t.1) := by
    rintro ⟨_, j, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.2 fun h0 => hne (hγ (h0.trans (map_zero γ).symm))).pow j
  let γL : Localization.Away (gs * g) →ₐ[k] L := IsLocalization.liftAlgHom hunit
  have hγL : ∀ t, γL (algebraMap _ _ t) = γ t := IsLocalization.lift_eq hunit
  obtain ⟨φ', ⟨hφ', -⟩, -⟩ := X.existsUnique_factor m φ (e.hom ≫ CommAlgCat.ofHom γL ≫ ι) (by
    rw [h, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ ι) (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
    exact ((congrArg γL (hm' x)).trans (hγL x)))
  have hγLinj : Function.Injective γL := (IsLocalization.lift_injective_iff hunit).2 fun s t =>
    ⟨fun h => congrArg γ (IsLocalization.injective (Localization.Away (gs * g))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hne) h), fun h => congrArg _ (hγ h)⟩
  exact hQ a' (hasFiniteRationalFibres_of_pairedPoints m q₁ q₂ hq g hu hfin)
    (fun c hc hc' => ⟨fun ψ => (ha c hc hc').false (m ≫ ψ)⟩) L (γL.comp e.hom.hom)
    (hγLinj.comp ε.injective) y φ' ι (hφ'.trans (Category.assoc _ _ _).symm)

/-- **A property of dg points that holds under the injective field points of smooth charts avoiding
`Z` holds after an extension over every field point with a model avoiding `Z`.** -/
theorem exists_extension_forall (hX : HasIsomorphismAlgebras X) {Z : Set X.obj}
    {Q : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌ → Prop}
    (hQ : ∀ (b : X.obj) [Algebra.Smooth k (X.p.obj b)] [IsDomain (X.p.obj b)],
      HasFiniteRationalFibres X b → AvoidsPoints X b Z →
        ∀ (L : Type u) [Field L] [Algebra k L] (γ : X.p.obj b →ₐ[k] L), Function.Injective γ →
          ∀ (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
            (φ : b ⟶ ClassicalPrestack.classicalPointAt y)
            (ι : CommAlgCat.of k L ⟶ X.p.obj (ClassicalPrestack.classicalPointAt y)),
            X.p.map φ = CommAlgCat.ofHom γ ≫ ι → Q y)
    (a : X.obj) [Algebra.FiniteType k (X.p.obj a)]
    (ha : AvoidsPoints X a Z) (L : Type u) [Field L] [Algebra k L]
    (γ : X.p.obj a →ₐ[k] L) :
    ∃ (L' : Type u) (_ : Field L') (_ : Algebra k L') (g : L →ₐ[k] L'),
      ∀ (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
        (φ : a ⟶ ClassicalPrestack.classicalPointAt y)
        (ι : CommAlgCat.of k L' ⟶ X.p.obj (ClassicalPrestack.classicalPointAt y)),
        X.p.map φ = CommAlgCat.ofHom (g.comp γ) ≫ ι → Q y := by
  have : IsNoetherianRing (X.p.obj a) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨I, hI⟩ : ∃ I, RingHom.ker γ = I := ⟨_, rfl⟩
  induction I using WellFoundedGT.induction generalizing L with
  | _ I ih =>
  subst hI
  obtain ⟨a', m, e, hm⟩ := exists_pushforward a
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (RingHom.ker γ)))
  have hm' : e.hom.hom.comp (X.p.map m).hom = Ideal.Quotient.mkₐ k (RingHom.ker γ) :=
    congrArg CommAlgCat.Hom.hom hm
  have hee : Function.Injective e.hom.hom := (CommAlgCat.algEquivOfIso e).injective
  let γ' : X.p.obj a' →ₐ[k] L :=
    (Ideal.Quotient.liftₐ (RingHom.ker γ) γ fun _ h => h).comp e.hom.hom
  have hγ' : Function.Injective γ' :=
    (RingHom.kerLift_injective (γ : X.p.obj a →+* L)).comp hee
  have hsurj : Function.Surjective (X.p.map m).hom := fun t => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e.hom.hom t)
    exact ⟨x, hee ((AlgHom.congr_fun hm' x).trans hx)⟩
  have hγm : γ'.comp (X.p.map m).hom = γ := by
    rw [AlgHom.comp_assoc, hm']
    exact AlgHom.ext fun _ => rfl
  have hmker : ∀ t ∈ RingHom.ker γ, (X.p.map m).hom t = 0 := fun t ht =>
    hee ((AlgHom.congr_fun hm' t).trans
      ((Ideal.Quotient.eq_zero_iff_mem.2 ht).trans (map_zero _).symm))
  have hdom : IsDomain (X.p.obj a') := hγ'.isDomain γ'.toRingHom
  have hft : Algebra.FiniteType k (X.p.obj a') :=
    (inferInstance : Algebra.FiniteType k (X.p.obj a)).of_surjective (X.p.map m).hom hsurj
  obtain ⟨a₁, m₁, _, _, hinj, halg, B, _, _, q₁, q₂, hB, hq, hq'⟩ := hX a' hdom hft
  obtain ⟨L₀, _, _, g₀, h₀, hgh₀⟩ := exists_extension_pair γ'
    ((IsScalarTower.toAlgHom k (X.p.obj a₁) (FractionRing (X.p.obj a₁))).comp (X.p.map m₁).hom)
    hγ' ((IsFractionRing.injective _ _).comp hinj)
  let γ₁ := h₀.comp (IsScalarTower.toAlgHom k (X.p.obj a₁) (FractionRing (X.p.obj a₁)))
  have hγ₁ : Function.Injective γ₁ :=
    h₀.toRingHom.injective.comp (IsFractionRing.injective _ _)
  have hγm₁ : γ₁.comp (X.p.map m₁).hom = g₀.comp γ' := (AlgHom.comp_assoc _ _ _).trans hgh₀.symm
  -- a point over `γ` factors through the cover after any extension of `L₀`
  have hfac : ∀ {N : Type u} [Field N] [Algebra k N] (g : L₀ →ₐ[k] N)
      (y : X.obj) (φ : a ⟶ y) (ι : CommAlgCat.of k N ⟶ X.p.obj y),
      X.p.map φ = CommAlgCat.ofHom ((g.comp g₀).comp γ) ≫ ι →
        ∃ φ' : a₁ ⟶ y, X.p.map φ' = CommAlgCat.ofHom (g.comp γ₁) ≫ ι := by
    intro N _ _ g y φ ι h
    obtain ⟨φ', ⟨hφ', -⟩, -⟩ := X.existsUnique_factor m φ
      (CommAlgCat.ofHom ((g.comp g₀).comp γ') ≫ ι) (by
        rw [h, ← Category.assoc]
        refine congrArg (· ≫ ι) (CommAlgCat.hom_ext ?_)
        show ((g.comp g₀).comp γ').comp (X.p.map m).hom = (g.comp g₀).comp γ
        rw [AlgHom.comp_assoc, hγm])
    obtain ⟨φ'', ⟨hφ'', -⟩, -⟩ := X.existsUnique_factor m₁ φ' (CommAlgCat.ofHom (g.comp γ₁) ≫ ι) (by
      rw [hφ', ← Category.assoc]
      refine congrArg (· ≫ ι) (CommAlgCat.hom_ext ?_)
      show (g.comp γ₁).comp (X.p.map m₁).hom = (g.comp g₀).comp γ'
      rw [AlgHom.comp_assoc, hγm₁, AlgHom.comp_assoc])
    exact ⟨φ'', hφ''⟩
  rcases finite_or_exists_generic_special q₁ q₂ with
    ⟨g, hg, hfin⟩ | ⟨L₁, _, _, r, hr, x, hx, hx'⟩
  · refine ⟨L₀, inferInstance, inferInstance, g₀, fun y φ ι h => ?_⟩
    obtain ⟨φ', hφ'⟩ := hfac (AlgHom.id k L₀) _ φ ι h
    exact forall_of_finite_pairs hQ q₁ q₂ hq g hg hfin
      (fun c hc hc' => ⟨fun ψ => (ha c hc hc').false (m ≫ m₁ ≫ ψ)⟩) γ₁ hγ₁ y φ' ι hφ'
  · obtain ⟨L₂, _, _, g₂, c, φ₁, ψ₁, hc, hφ₁, hψ₁⟩ := hq' L₁ r
    let γ₂ : X.p.obj a →ₐ[k] L₂ :=
      (((g₂.comp r).comp q₂).comp (X.p.map m₁).hom).comp (X.p.map m).hom
    have hlt : RingHom.ker γ < RingHom.ker γ₂ := by
      obtain ⟨y, hy, hxy⟩ := halg x hx
      obtain ⟨x₀, rfl⟩ := hsurj y
      refine SetLike.lt_iff_le_and_exists.2 ⟨fun t ht => ?_, x₀, ?_, fun h => hy ?_⟩
      · show γ₂ t = 0
        simp [γ₂, hmker t ht]
      · obtain ⟨z, hz⟩ := hxy
        show g₂ (r (q₂ ((X.p.map m₁).hom ((X.p.map m).hom x₀)))) = 0
        rw [hz, map_mul, map_mul, hx', zero_mul, map_zero]
      · exact hmker x₀ h
    obtain ⟨L₃, _, _, g₃, hL₃⟩ := ih _ hlt L₂ γ₂ rfl
    obtain ⟨N, _, _, g, h, hgh⟩ := exists_extension_pair γ₁ (g₃.comp ((g₂.comp r).comp q₁))
      hγ₁ (g₃.toRingHom.injective.comp (g₂.toRingHom.injective.comp hr))
    refine ⟨N, inferInstance, inferInstance, g.comp g₀, fun y φ ι hφ => ?_⟩
    obtain ⟨φ', hφ'⟩ := hfac g _ φ ι hφ
    obtain ⟨χ, ⟨hχ, -⟩, -⟩ := X.existsUnique_factor φ₁ φ'
      (eqToHom hc ≫ CommAlgCat.ofHom (h.comp g₃) ≫ ι) (by
        rw [reassoc_of% hφ₁, hφ', hgh, ← Category.assoc]
        rfl)
    refine hL₃ y (m ≫ m₁ ≫ ψ₁ ≫ χ) (CommAlgCat.ofHom h ≫ ι) ?_
    rw [X.p.map_comp, X.p.map_comp, X.p.map_comp, hχ, reassoc_of% hψ₁]
    rfl

/-- **A crystal supported in `Z` is acyclic after an extension over a field point with a model
avoiding `Z`.** -/
theorem exists_extension_forall_homologyVanishes (hX : HasIsomorphismAlgebras X)
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) {Z : Set X.obj}
    (hF : IsSupportedIn X F Z) (a : X.obj) [Algebra.FiniteType k (X.p.obj a)]
    (ha : AvoidsPoints X a Z) (L : Type u) [Field L] [Algebra k L]
    (γ : X.p.obj a →ₐ[k] L) :
    ∃ (L' : Type u) (_ : Field L') (_ : Algebra k L') (g : L →ₐ[k] L'),
      ∀ (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
        (φ : a ⟶ ClassicalPrestack.classicalPointAt y)
        (ι : CommAlgCat.of k L' ⟶ X.p.obj (ClassicalPrestack.classicalPointAt y)),
        X.p.map φ = CommAlgCat.ofHom (g.comp γ) ≫ ι →
          ∀ n i, ((Prestack.valueTuple X.deRham F y).obj i).toDGModule.HomologyVanishes n :=
  exists_extension_forall hX
    (fun _ _ _ hfin havoid _ _ _ _ _ y φ _ _ =>
      forall_homologyVanishes_of_chart F hF hfin havoid y φ) a ha L γ

/-- **Smooth quasi-finite charts detect crystals.**  Let the field points of a functor `G` under
`X` have models avoiding `Z` that reach, smooth locally, every point over them.  Then a crystal
supported in `Z` is acyclic at every dg point; for empty `Z` this says that a crystal with no
values at the charts is zero. -/
theorem forall_homologyVanishes_of_isSupportedIn (hX : HasIsomorphismAlgebras X)
    {G : CommAlgCat.{u} k ⥤ Type u}
    (hG : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (b : G.obj A), ∃ (S : FGSubalgebra A)
      (c : G.obj (CommAlgCat.of k S.1)), G.map (CommAlgCat.ofHom S.1.val) c = b)
    (q : X.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor G).toBasedCategory) (Z : Set X.obj)
    (hmodel : ∀ (L : Type u) [Field L] [Algebra k L] (w : G.obj (CommAlgCat.of k L)),
      ∃ (a : X.obj) (_ : Algebra.FiniteType k (X.p.obj a)) (L₁ : Type u) (_ : Field L₁)
        (_ : Algebra k L₁) (g₁ : L →ₐ[k] L₁) (γ : X.p.obj a →ₐ[k] L₁),
        AvoidsPoints X a Z ∧
        ∀ (L₂ : Type u) [Field L₂] [Algebra k L₂] (g₂ : L₁ →ₐ[k] L₂) (x : X.obj)
          (B : CommAlgCat.{u} k) (ι : CommAlgCat.of k L₂ ⟶ B),
          q.obj x = G.elementsMk B (G.map ι (G.map (CommAlgCat.ofHom (g₂.comp g₁)) w)) →
          IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x), ∃ (b : X.obj) (m : x ⟶ b)
            (φ : a ⟶ b) (hB : B = X.p.obj x),
            (X.p.map m).hom.toRingHom.Smooth ∧
              p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
              X.p.map φ = CommAlgCat.ofHom (g₂.comp γ) ≫ ι ≫ eqToHom hB ≫ X.p.map m)
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) (hF : IsSupportedIn X F Z)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) (i) :
    ((Prestack.valueTuple X.deRham F y).obj i).toDGModule.HomologyVanishes n := by
  refine Prestack.forall_homologyVanishes_of_fieldPoints hG (ClassicalPrestack.deRhamMap q) F
    (fun L _ _ w => ?_) y n i
  obtain ⟨a, _, L₁, _, _, g₁, γ, ha, hreach⟩ := hmodel L w
  obtain ⟨L₂, _, _, g₂, hvanish⟩ :=
    exists_extension_forall_homologyVanishes hX F hF a ha L₁ γ
  refine ⟨L₂, inferInstance, inferInstance, g₂.comp g₁, fun R ι p hp hb n i => ?_⟩
  refine LanglandsSpectral.forall_homologyVanishes_of_smooth_locally (𝟙 _) F p
    (fun x hx hred P => ?_) n i
  obtain ⟨b, m, φ, hB, hm, hP, hφ⟩ := hreach L₂ g₂ x _ ι (by
    rw [hx]
    exact congrArg nerveEquiv hb) hred P
  exact ⟨b, m, hm, hP, fun y' ⟨f⟩ n i => hvanish y' (φ ≫ f) (ι ≫ eqToHom hB ≫ X.p.map (m ≫ f))
    ((X.p.map_comp φ f).trans ((congrArg (· ≫ X.p.map f) hφ).trans (by
      simp only [Category.assoc]
      exact congrArg (CommAlgCat.ofHom (g₂.comp γ) ≫ ι ≫ eqToHom hB ≫ ·)
        (X.p.map_comp m f).symm))) n i⟩

end LanglandsTheory

end
