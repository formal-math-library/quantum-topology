import Canon.Lemmas.LanglandsTheory.PushAmplitude.AwayDimension
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.DetectChart
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Coconnectivity at charts is a bound at field points

Vanishing of a crystal above the degree `s - e` at all smooth quasi-finite charts of dimension
`e`, as in the coconnective half of the perverse t-structure, is the same as vanishing above
`s - e` at every dg point over a field that is reached injectively from a point over a domain of
finite type of dimension `e` with finite rational fibres.  From the charts: restrict the domain to
its smooth open and use flatness.  To the charts: at a prime of height `c` of a chart of
dimension `e` the bound is `s - e + c`, so residue fields give the bound with the codimension.

## Main results

* `LanglandsTheory.forall_homologyVanishes_of_model`: from charts to field points with models;
* `LanglandsTheory.valueVanishes_of_models`: from field points with models to charts.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k]

variable [CharZero k] {X : ClassicalPrestack k}

omit [CharZero k] in
/-- A point moved along an epimorphism of algebras keeps finite rational fibres. -/
theorem hasFiniteRationalFibres_of_epi {a a' : X.obj} (m : a ⟶ a') [Epi (X.p.map m)]
    (hfin : HasFiniteRationalFibres X a) : HasFiniteRationalFibres X a' := fun c hc => by
  have := hfin c hc
  refine Finite.of_injective (β := {f : X.p.obj a ⟶ X.p.obj c // ∃ ψ : a ⟶ c, X.p.map ψ = f})
    (fun f => ⟨X.p.map m ≫ f.1, let ⟨ψ, hψ⟩ := f.2; ⟨m ≫ ψ,
      (X.p.map_comp _ _).trans (congrArg _ hψ)⟩⟩)
    fun f f' e => Subtype.ext ((cancel_epi (X.p.map m)).1 (congrArg Subtype.val e))

/-- **From charts to field points with models.**  If a crystal has no homology above `s - e` at
every smooth quasi-finite chart of dimension `e`, it has none above `s - e` at a dg point over a
field reached injectively from a point over a domain of finite type of dimension `e` with finite
rational fibres. -/
theorem forall_homologyVanishes_of_model [IsAlgClosed k]
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) (s : ℤ)
    (hF : ∀ (d : ℕ) z, IsSmoothQuasiFiniteChart X d z →
      ∀ n, s - d < n → ValueVanishes X F z n)
    {a : X.obj} [IsDomain (X.p.obj a)] [Algebra.FiniteType k (X.p.obj a)]
    (hfin : HasFiniteRationalFibres X a) {e : ℕ} (he : ringKrullDim (X.p.obj a) = e)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R)
    (φ : a ⟶ ClassicalPrestack.classicalPointAt y)
    (hφ : Function.Injective (X.p.map φ).hom) {n : ℤ} (hn : s - e < n) :
    ∀ i, ((Prestack.valueTuple X.deRham F y).obj i).toDGModule.HomologyVanishes n := by
  obtain ⟨g, hg, hsmooth⟩ := exists_ne_zero_and_smooth_away (k := k) (X.p.obj a)
  have hg1 : g * 1 ≠ 0 := by simpa using hg
  have hle : Submonoid.powers (g * 1) ≤ nonZeroDivisors (X.p.obj a) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hg1
  obtain ⟨b, m, ε, hm⟩ := exists_pushforward a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) (Localization.Away (g * 1))))
  have hm' : ∀ x, ε.hom.hom ((X.p.map m).hom x) = algebraMap _ (Localization.Away (g * 1)) x :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm)
  let εa := CommAlgCat.algEquivOfIso ε
  have := hsmooth 1
  have : Algebra.Smooth k (X.p.obj b) := Algebra.Smooth.of_equiv εa.symm
  have : IsDomain (Localization.Away (g * 1)) := IsLocalization.isDomain_localization hle
  have : IsDomain (X.p.obj b) := εa.toMulEquiv.isDomain _
  have : Epi (X.p.map m) := ⟨fun {C} u v h => (cancel_epi ε.inv).1 (CommAlgCat.hom_ext
    (IsLocalization.algHom_ext (Submonoid.powers (g * 1)) (AlgHom.ext fun x => by
      show u.hom (ε.inv.hom (algebraMap _ _ x)) = v.hom (ε.inv.hom (algebraMap _ _ x))
      rw [← hm' x, ← ConcreteCategory.comp_apply ε.hom ε.inv, ε.hom_inv_id]
      exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) x)))⟩
  let _ : Field (X.p.obj (ClassicalPrestack.classicalPointAt y)) :=
    (isField_classicalPointAt hR hy).toField
  have hunit : ∀ t : Submonoid.powers (g * 1), IsUnit ((X.p.map φ).hom t.1) := fun t =>
    isUnit_iff_ne_zero.2 fun h0 =>
      nonZeroDivisors.ne_zero (hle t.2) (hφ (h0.trans (map_zero _).symm))
  let χ : Localization.Away (g * 1) →ₐ[k] X.p.obj (ClassicalPrestack.classicalPointAt y) :=
    IsLocalization.liftAlgHom hunit
  have hχ : ∀ t, χ (algebraMap _ _ t) = (X.p.map φ).hom t := IsLocalization.lift_eq hunit
  obtain ⟨ψ, ⟨hψ, -⟩, -⟩ := X.existsUnique_factor m φ (ε.hom ≫ CommAlgCat.ofHom χ)
    (CommAlgCat.hom_ext (AlgHom.ext fun x => (congrArg χ (hm' x)).trans (hχ x)))
  refine forall_homologyVanishes_of_fieldChart F (Z := ∅) (b := b)
    (fun d z hd hz _ => hF d z hz n ?_) (hasFiniteRationalFibres_of_epi m hfin)
    (fun c hc => hc.elim) hR hy ψ ?_
  · rw [ringKrullDim_eq_of_ringEquiv εa.toRingEquiv, ringKrullDim_away (k := k) (X.p.obj a) hg1,
      he] at hd
    have : e = d := by exact_mod_cast hd
    omega
  · have hχinj : Function.Injective χ := (IsLocalization.lift_injective_iff hunit).2 fun x t =>
      ⟨fun h => congrArg _ (IsLocalization.injective (Localization.Away (g * 1)) hle h),
        fun h => congrArg _ (hφ h)⟩
    rw [hψ]
    exact hχinj.comp εa.injective

omit [CharZero k] in
/-- A morphism of points factors through the point over the image of its map of algebras. -/
theorem exists_image_factor {o c : X.obj} (ψ : o ⟶ c) :
    ∃ (a : X.obj) (m : o ⟶ a) (φ : a ⟶ c), Function.Surjective (X.p.map m).hom ∧
      Function.Injective (X.p.map φ).hom ∧ X.p.map m ≫ X.p.map φ = X.p.map ψ := by
  let ρ : X.p.obj o →ₐ[k] X.p.obj c := (X.p.map ψ).hom
  obtain ⟨a, m, ε, hm⟩ := exists_pushforward o
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (RingHom.ker ρ)))
  have hm' : ε.hom.hom.comp (X.p.map m).hom = Ideal.Quotient.mkₐ k (RingHom.ker ρ) :=
    congrArg CommAlgCat.Hom.hom hm
  let κ : (X.p.obj o ⧸ RingHom.ker ρ) →ₐ[k] X.p.obj c :=
    Ideal.Quotient.liftₐ (RingHom.ker ρ) ρ fun _ h => h
  have heq : X.p.map m ≫ ε.hom ≫ CommAlgCat.ofHom κ = X.p.map ψ := by
    rw [reassoc_of% hm]
    exact CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  obtain ⟨φ, ⟨hφ, -⟩, -⟩ := X.existsUnique_factor m ψ (ε.hom ≫ CommAlgCat.ofHom κ) heq
  refine ⟨a, m, φ, fun t => ?_, ?_, hφ.symm ▸ heq⟩
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (ε.hom.hom t)
    exact ⟨x, (CommAlgCat.algEquivOfIso ε).injective ((AlgHom.congr_fun hm' x).trans hx)⟩
  · have hκ : Function.Injective κ := (injective_iff_map_eq_zero _).2 fun t ht => by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ht)
    have h : (X.p.map φ).hom = κ.comp ε.hom.hom := congrArg CommAlgCat.Hom.hom hφ
    rw [h]
    exact hκ.comp (CommAlgCat.algEquivOfIso ε).injective

/-- Under a map to a field algebra the kernel on reduced components is that on `H₀`. -/
theorem ker_reducedComponents {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hS : IsFieldAlgebra S) (f : R.1 ⟶ S.1) (r : reducedComponents R ⟶ reducedComponents S)
    (hrx : ∀ x, r.hom (toReducedComponents R x) = toReducedComponents S (zeroCyclesMap f x))
    (eR : (R.1.zeroHomology ⧸ nilradical R.1.zeroHomology) ≃ₐ[k] reducedComponents R)
    (heR : ∀ z, eR (Ideal.Quotient.mk _ (R.1.toZeroHomology z)) = toReducedComponents R z) :
    RingHom.ker (r.hom.comp (eR.toAlgHom.comp (Ideal.Quotient.mkₐ k _))) =
      RingHom.ker (zeroHomologyMap f) := by
  ext t
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨eS, heS⟩ := exists_zeroHomology_reducedComponents S
  let _ : Field S.1.zeroHomology := hS.1.toField
  refine RingHom.mem_ker.trans (Iff.trans ?_ RingHom.mem_ker.symm)
  refine (Iff.of_eq (congrArg (· = 0)
    (((congrArg r.hom (heR w)).trans (hrx w)).trans (heS _).symm))).trans ?_
  refine (map_eq_zero_iff eS eS.injective).trans (Ideal.Quotient.eq_zero_iff_mem.trans ?_)
  rw [nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot]
  rfl

/-- **From field points with models to charts.**  If a crystal has no homology above `s - e` at
every dg point over a field reached injectively from a point over a domain of finite type of
dimension `e` with finite rational fibres, it has none above `s - d` at every smooth quasi-finite
chart of dimension `d`. -/
theorem valueVanishes_of_models [IsAlgClosed k] (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (s : ℤ) (h : ∀ (a : X.obj), IsDomain (X.p.obj a) → Algebra.FiniteType k (X.p.obj a) →
      HasFiniteRationalFibres X a → ∀ (e : ℕ), ringKrullDim (X.p.obj a) = e →
        ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
          ∀ (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌),
            (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R →
              ∀ φ : a ⟶ ClassicalPrestack.classicalPointAt y, Function.Injective (X.p.map φ).hom →
                ∀ n, s - e < n →
                  ∀ i, ((Prestack.valueTuple X.deRham F y).obj i).toDGModule.HomologyVanishes n)
    {d : ℕ} {z : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : IsSmoothQuasiFiniteChart X d z) {n : ℤ} (hn : s - d < n) : ValueVanishes X F z n := by
  obtain ⟨R, hRz⟩ : ∃ R, (Prestack.dgPoints.algebra X.deRham).app _ z = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hS := hz.1
  rw [hRz] at hS
  change IsSmoothIntegralOfDimension R.1 d at hS
  have : Algebra.Smooth k R.1.zeroHomology := hS.smooth
  have : IsDomain R.1.zeroHomology := hS.isDomain
  have : IsNoetherianRing R.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have hreg : ∀ Q : PrimeSpectrum R.1.zeroHomology,
      IsRegularLocalRing (Localization.AtPrime Q.asIdeal) := fun Q =>
    Algebra.isRegularLocalRing_of_mem_smoothLocus k Q
      ((Algebra.smoothLocus_eq_univ (R := k) (A := R.1.zeroHomology)).symm ▸ Set.mem_univ Q)
  unfold ValueVanishes
  rw [tupleOf_sectionValue]
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F hRz
  rw [hM]
  refine fun _ => homologyVanishes_of_fieldAlgebras_height R hreg (fun q hq x hx => ?_) M
    (fun S f hSf c hc j hj => ?_) hn
  · have := hS.discrete q hq
    exact (toHomologyModule_eq_zero_iff ⟨x, hx⟩).1 (Subsingleton.elim _ _)
  obtain ⟨r, hr, hrx⟩ := exists_reducedPiZero_algebraEdge (R := R) (S := S) f
  obtain ⟨y, ed, h₁, h₂, hy, hed, hmap⟩ := exists_edge_over_algebraEdge z hRz f r hr
  obtain ⟨a, m, φ, hsurj, hφinj, hmφ⟩ := exists_image_factor (ClassicalPrestack.classicalHom ed)
  have : Epi (X.p.map m) := ⟨fun {C} u v huv => CommAlgCat.hom_ext
    ((AlgHom.cancel_right hsurj).1 (congrArg CommAlgCat.Hom.hom huv))⟩
  obtain ⟨eR, heR⟩ := exists_zeroHomology_reducedComponents R
  let χ := eR.toAlgHom.comp (Ideal.Quotient.mkₐ k (nilradical R.1.zeroHomology))
  let π : R.1.zeroHomology →ₐ[k] X.p.obj a :=
    (eqToHom h₁.symm ≫ X.p.map m).hom.comp χ
  have hπ : Function.Surjective π := hsurj.comp
    ((CommAlgCat.algEquivOfIso (eqToIso h₁.symm)).surjective.comp
      (eR.surjective.comp Ideal.Quotient.mk_surjective))
  have hπker : RingHom.ker π = RingHom.ker (zeroHomologyMap f) := by
    rw [← ker_reducedComponents hSf f r hrx eR heR]
    ext t
    have key : (eqToHom h₁.symm ≫ X.p.map m) ≫ X.p.map φ = r ≫ eqToHom h₂ := by
      rw [Category.assoc, hmφ, hmap, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine RingHom.mem_ker.trans (Iff.trans ?_ RingHom.mem_ker.symm)
    refine (map_eq_zero_iff _ hφinj).symm.trans ((Iff.of_eq
      (congrArg (· = 0) (ConcreteCategory.congr_hom key (χ t)))).trans ?_)
    exact map_eq_zero_iff _ (CommAlgCat.algEquivOfIso (eqToIso h₂)).injective
  let eπ : (R.1.zeroHomology ⧸ RingHom.ker (zeroHomologyMap f)) ≃ₐ[k] X.p.obj a :=
    (Ideal.quotientEquivAlgOfEq k hπker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hπ)
  let _ : Field S.1.zeroHomology := hSf.1.toField
  have hprime : (RingHom.ker (zeroHomologyMap f)).IsPrime := RingHom.ker_isPrime _
  have hdom : IsDomain (X.p.obj a) := eπ.symm.toMulEquiv.isDomain _
  have hft : Algebra.FiniteType k (X.p.obj a) :=
    (inferInstance : Algebra.FiniteType k R.1.zeroHomology).of_surjective π hπ
  obtain ⟨e, he⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := X.p.obj a)
  have hsum : c + e = d := by
    have h := Algebra.FiniteType.height_add_ringKrullDim_quotient k
      (RingHom.ker (zeroHomologyMap f))
    rw [ringKrullDim_eq_of_ringEquiv eπ.toRingEquiv, he, hc, hS.dimension] at h
    exact_mod_cast h
  have hvan := h a hdom hft (hasFiniteRationalFibres_of_epi m hz.2) e he S hSf y hy φ hφinj j
    (by omega)
  exact (Prestack.forall_homologyVanishes_valueTuple_iff F f hed (ed.src_eq.symm ▸ hM) j).1
    (by rwa [ed.tgt_eq])

end LanglandsTheory

end
