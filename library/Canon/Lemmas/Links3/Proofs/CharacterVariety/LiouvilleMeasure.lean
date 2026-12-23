import Canon.Lemmas.Checks.CharacterVariety.LiouvilleMeasure
import Canon.Lemmas.Checks.CharacterVariety.SU2Measure
import Canon.Lemmas.Goldman.Symplectic.InvariantForm
import Canon.Lemmas.Links3.Proofs.CharacterVariety.GoldmanForm
import Canon.Lemmas.Links3.Proofs.CharacterVariety.SUTwoClasses

/-!
# The Liouville measure of the classes of representations in `SU(2)`

Some proofs use a Liouville measure on the classes of irreducible representations of a surface
group in `SU(2)`, given by its densities in smooth parametrisations.  Officially the Liouville
measure is defined for any Lie group, any invariant form and any cycle of the group.  For a Lie
group isomorphic to `SU(2)`, the form `-Re tr (X Y)` and a fundamental cycle of a closed oriented
surface the two agree.

## Main results

* `Published3.Links.LiouvilleMeasure.liouvilleDensity_eq_pairingDensity`: the densities agree.
* `Published3.Links.LiouvilleMeasure.isLiouvilleMeasure_iff`: the measures agree.
* `Published3.Links.LiouvilleMeasure.isLiouvilleMeasure_iff_isSymplecticVolume`: the measure is also
  the official symplectic volume of the irreducible locus.
-/

open Canon.CharacterVariety Checks.SU2Measure Filter Function LieGroup Matrix MeasureTheory
open CharacterVariety (HomConj)
open Published3.Links.SUTwoClasses
open scoped ContDiff ENNReal Manifold Matrix.Norms.L2Operator Topology

noncomputable section

namespace Published3.Links.LiouvilleMeasure

section Density

variable {π : Type*} [Group π] {g n : ℕ}

/-- The velocity of a family of irreducible representations is the official tangent cocycle of the
family. -/
theorem tangentCocycle_eq_velocityCocycle {φ : (Fin n → ℝ) → IrreducibleSUTwoRep π}
    {ρ : EuclideanSpace ℝ (Fin n) → π →* specialUnitaryGroup (Fin 2) ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (h : ∀ᶠ y in 𝓝 x, (φ (WithLp.ofLp y)).1 = ρ y) (k : Fin n) :
    SU2Rep.tangentCocycle ρ x k = velocityCocycle φ (WithLp.ofLp x) k := by
  funext γ
  rw [SU2Rep.tangentCocycle, velocityCocycle, h.self_of_nhds]
  refine congrArg (· * ((ρ x γ)⁻¹).1) (Matrix.ext fun p q => ?_)
  have e : (fun y => (ρ y γ).1 p q) =ᶠ[𝓝 x]
      (fun t => ((φ t).1 γ).1 p q) ∘ EuclideanSpace.equiv (Fin n) ℝ :=
    h.mono fun y hy => congrArg (fun σ => (σ γ).1 p q) hy.symm
  rw [of_apply, of_apply, e.fderiv_eq, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

/-- The density used in the proofs is the official symplectic density of a family of
representations. -/
theorem liouvilleDensity_eq_familyDensity {a b : Fin g → π} (hab : SU2Rep.IsStandardGenerators a b)
    {φ : (Fin n → ℝ) → IrreducibleSUTwoRep π}
    {ρ : EuclideanSpace ℝ (Fin n) → π →* specialUnitaryGroup (Fin 2) ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (h : ∀ᶠ y in 𝓝 x, (φ (WithLp.ofLp y)).1 = ρ y)
    (hρ : ∀ (γ : π) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x) :
    liouvilleDensity a b φ (WithLp.ofLp x) = SU2Rep.familyDensity a b ρ x := by
  rw [liouvilleDensity, SU2Rep.familyDensity, h.self_of_nhds]
  refine congrArg (fun M => √|det M|) (Matrix.ext fun k l => ?_)
  have hc (k) := SU2Rep.tangentCocycle_mem_cocycles ρ hρ k
  rw [of_apply, of_apply, ← tangentCocycle_eq_velocityCocycle h,
    ← tangentCocycle_eq_velocityCocycle h]
  exact goldmanForm_eq_goldmanPairing hab (ρ x) ⟨_, hc k⟩ ⟨_, hc l⟩

end Density

section Volume

variable {π : Type*} [Group π] {g n : ℕ}

/-- A family of representations that are irreducible over a non-empty set of parameters agrees there
with a family of irreducible representations. -/
theorem exists_forall_eq {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V.Nonempty)
    {ρ : EuclideanSpace ℝ (Fin n) → π →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ x ∈ V, SU2Rep.IsIrreducible (ρ x)) :
    ∃ φ : (Fin n → ℝ) → IrreducibleSUTwoRep π, ∀ x ∈ V, (φ (WithLp.ofLp x)).1 = ρ x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hV
  refine ⟨fun t => if h : WithLp.toLp 2 t ∈ V then
      ⟨ρ (WithLp.toLp 2 t), (SUTwoClasses.isIrreducible_iff _).2 (hρ _ h)⟩
    else ⟨ρ x₀, (SUTwoClasses.isIrreducible_iff _).2 (hρ _ hx₀)⟩,
    fun x hx => congrArg Subtype.val (dif_pos hx)⟩

variable {V : Set (EuclideanSpace ℝ (Fin n))}
  {ρ : EuclideanSpace ℝ (Fin n) → π →* specialUnitaryGroup (Fin 2) ℂ}
  {φ : (Fin n → ℝ) → IrreducibleSUTwoRep π} (hφ : ∀ x ∈ V, (φ (WithLp.ofLp x)).1 = ρ x)

include hφ in
/-- The family is a parametrisation of classes when it is smooth and the classes are different. -/
theorem isClassParametrisation_of (hV : IsOpen V)
    (hρ : ∀ (γ : π) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    (hinj : Set.InjOn (fun x => SU2Rep.RepSpace.mk (ρ x)) V) :
    IsClassParametrisation (WithLp.toLp 2 ⁻¹' V) φ where
  isOpen := hV.preimage (PiLp.continuous_toLp 2 _)
  contDiffOn γ p q := ((hρ γ p q).comp (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffOn
    fun _ h => h).congr fun t ht => congrArg (fun σ => (σ γ).1 p q) (hφ _ ht)
  injOn t ht s hs h := by
    have h' := congrArg toRepSpace h
    simp only [toRepSpace_mk] at h'
    rw [show (φ t).1 = _ from hφ _ ht, show (φ s).1 = _ from hφ _ hs] at h'
    exact WithLp.toLp_injective 2 (hinj ht hs h')

variable [MeasurableSpace (SU2Rep.irreducibleLocus π)] [BorelSpace (SU2Rep.irreducibleLocus π)]

include hφ in
/-- The measures of the sets of classes of the two families. -/
theorem map_toIrreducibleLocus_apply (ν : Measure (SUTwoCharacterSpace π))
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : W ⊆ V) :
    ν.map toIrreducibleLocus {c | ∃ x ∈ W, (c : SU2Rep.RepSpace π) = SU2Rep.RepSpace.mk (ρ x)} =
      ν ((fun t => SUTwoCharacterSpace.mk (φ t)) '' (WithLp.toLp 2 ⁻¹' W)) := by
  refine (toIrreducibleLocus.toMeasurableEquiv.map_apply _).trans (congrArg ν (Set.ext fun c => ?_))
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨WithLp.ofLp x, hx, toRepSpace_injective
      ((congrArg SU2Rep.RepSpace.mk (hφ x (hW hx))).trans h.symm)⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨WithLp.toLp 2 t, ht, congrArg SU2Rep.RepSpace.mk (hφ _ (hW ht))⟩

include hφ in
omit [MeasurableSpace (SU2Rep.irreducibleLocus π)] [BorelSpace (SU2Rep.irreducibleLocus π)] in
/-- The integrals of the densities of the two families. -/
theorem setLIntegral_liouvilleDensity {a b : Fin g → π} (hab : SU2Rep.IsStandardGenerators a b)
    (hV : IsOpen V) (hρ : ∀ (γ : π) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWV : W ⊆ V) (hW : MeasurableSet W) :
    ∫⁻ t in WithLp.toLp 2 ⁻¹' W, ENNReal.ofReal (liouvilleDensity a b φ t) =
      ∫⁻ x in W, ENNReal.ofReal (SU2Rep.familyDensity a b ρ x) := by
  refine ((PiLp.volume_preserving_toLp (Fin n)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun x => ENNReal.ofReal (liouvilleDensity a b φ (WithLp.ofLp x))) W).trans
      (setLIntegral_congr_fun hW fun x hx => congrArg ENNReal.ofReal ?_)
  exact liouvilleDensity_eq_familyDensity hab (mem_of_superset (hV.mem_nhds (hWV hx)) hφ)
    fun γ p q => ((hρ γ p q).contDiffAt (hV.mem_nhds (hWV hx))).differentiableAt (by simp)

/-- **The symplectic volume.**  For standard generators of a surface group a measure on the classes
of irreducible representations is the Liouville measure used in the proofs exactly when it is the
official symplectic volume of the irreducible locus. -/
theorem isLiouvilleMeasure_iff_isSymplecticVolume {a b : Fin g → π}
    (hab : IsStandardSurfaceGenerators a b) (ν : Measure (SUTwoCharacterSpace π)) :
    IsLiouvilleMeasure a b ν ↔ SU2Rep.IsSymplecticVolume g (ν.map toIrreducibleLocus) := by
  have hab' := (isStandardSurfaceGenerators_iff a b).1 hab
  rw [SU2Rep.isSymplecticVolume_iff]
  constructor
  · refine fun h => ⟨⟨a, b, hab'⟩, fun a' b' hab'' V ρ hV hρ hirr hinj W hWV hW => ?_⟩
    rcases V.eq_empty_or_nonempty with rfl | hne
    · obtain rfl := Set.subset_empty_iff.1 hWV
      simp
    obtain ⟨φ, hφ⟩ := exists_forall_eq hne hirr
    rw [map_toIrreducibleLocus_apply hφ ν hWV, h.measure_image _ φ
      (isClassParametrisation_of hφ hV hρ hinj) _ (Set.preimage_mono hWV)
      (hW.preimage (PiLp.continuous_toLp 2 _).measurable),
      setLIntegral_liouvilleDensity hφ hab' hV hρ hWV hW]
    exact setLIntegral_congr_fun hW fun x hx => congrArg ENNReal.ofReal (hab''.familyDensity_eq hab'
      ρ fun γ p q => ((hρ γ p q).contDiffAt (hV.mem_nhds (hWV hx))).differentiableAt (by simp))
  · rintro ⟨-, h⟩
    refine ⟨hab, fun U φ hφ V hVU hV => ?_, ?_⟩
    · have hU : IsOpen (WithLp.ofLp (p := 2) ⁻¹' U) := hφ.isOpen.preimage (PiLp.continuous_ofLp 2 _)
      have hs (γ : π) (p q : Fin 2) := (hφ.contDiffOn γ p q).comp
        (EuclideanSpace.equiv (Fin (6 * g - 6)) ℝ).contDiff.contDiffOn fun _ h => h
      have hVm : MeasurableSet (WithLp.ofLp (p := 2) ⁻¹' V) :=
        hV.preimage (PiLp.continuous_ofLp 2 _).measurable
      have hVU' : WithLp.ofLp (p := 2) ⁻¹' V ⊆ WithLp.ofLp ⁻¹' U := Set.preimage_mono hVU
      have hr : ∀ x ∈ WithLp.ofLp (p := 2) ⁻¹' U, (φ (WithLp.ofLp x)).1 = (φ (WithLp.ofLp x)).1 :=
        fun _ _ => rfl
      exact (map_toIrreducibleLocus_apply hr ν hVU').symm.trans ((h a b hab' _ _ hU hs
        (fun x _ => (SUTwoClasses.isIrreducible_iff _).1 (φ _).2)
        (fun x hx y hy e => WithLp.ofLp_injective 2 (hφ.injOn hx hy (toRepSpace_injective e)))
        _ hVU' hVm).trans (setLIntegral_liouvilleDensity hr hab' hU hs hVU' hVm).symm)
    · obtain ⟨c, hc⟩ := hab'.exists_atlas
      choose Φ hΦ using fun m : {m // (c m).V.Nonempty} => exists_forall_eq m.2 (c m).isIrreducible
      have hi (m) : (fun t => SUTwoCharacterSpace.mk (Φ m t)) '' (WithLp.toLp 2 ⁻¹' (c m).V) =
          toRepSpace ⁻¹' (c m).image := by
        ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨WithLp.toLp 2 t, ht, congrArg SU2Rep.RepSpace.mk (hΦ m _ ht)⟩
        · rintro ⟨y, hy, h⟩
          exact ⟨WithLp.ofLp y, hy, toRepSpace_injective
            ((congrArg SU2Rep.RepSpace.mk (hΦ m y hy)).trans h.symm)⟩
      refine ⟨Set.range fun m => (WithLp.toLp 2 ⁻¹' (c m.1).V, Φ m), Set.countable_range _, ?_, ?_⟩
      · rintro _ ⟨m, rfl⟩
        refine ⟨isClassParametrisation_of (hΦ m) (c m).isOpen_V (c m).contDiffOn (c m).injOn_mk, ?_⟩
        rw [hi]
        exact (c m).isOpen_image.preimage isOpenEmbedding_toRepSpace.continuous
      · intro x
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hc.ge (range_toRepSpace.le (Set.mem_range_self x)))
        have hne : (c m).V.Nonempty := hm.imp fun _ hy => hy.1
        exact ⟨_, ⟨⟨m, hne⟩, rfl⟩, (hi ⟨m, hne⟩).ge hm⟩

end Volume

section Scaling

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {π : Type} [Group π] {c : π × π →₀ ℤ}
  {U : Set (π →* G)}

omit [FiniteDimensional ℝ E] in
/-- The pairing of a multiple of the form. -/
theorem cupPairing_smul (k : ℝ) (φ : π →* G) (u v : π → GroupLieAlgebra I G) :
    Goldman.cupPairing I (k • B) φ c u v = k * Goldman.cupPairing I B φ c u v := by
  rw [Goldman.cupPairing, Goldman.cupPairing, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun q _ => (mul_smul_comm _ _ _).symm

omit [FiniteDimensional ℝ E] in
/-- The density of a multiple of the form. -/
theorem pairingDensity_smul {k : ℝ} (hk : 0 < k) {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) → (π →* G)) (x : EuclideanSpace ℝ (Fin n)) :
    Goldman.pairingDensity I (k • B) c ρ x = √k ^ n * Goldman.pairingDensity I B c ρ x := by
  have h : (of fun i j : Fin n => Goldman.cupPairing I (k • B) (ρ x) c
      (Goldman.velocity I fun t : ℝ => ρ (x + t • EuclideanSpace.single i 1))
      (Goldman.velocity I fun t : ℝ => ρ (x + t • EuclideanSpace.single j 1))) =
      k • of fun i j : Fin n => Goldman.cupPairing I B (ρ x) c
      (Goldman.velocity I fun t : ℝ => ρ (x + t • EuclideanSpace.single i 1))
      (Goldman.velocity I fun t : ℝ => ρ (x + t • EuclideanSpace.single j 1)) :=
    Matrix.ext fun i j => cupPairing_smul k _ _ _
  rw [Goldman.pairingDensity, Goldman.pairingDensity, h, det_smul, Fintype.card_fin, abs_mul,
    Real.sqrt_mul (abs_nonneg _), abs_of_pos (pow_pos hk n)]
  congr 1
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg k) n), ← pow_mul, mul_comm n, pow_mul,
    Real.sq_sqrt hk.le]

/-- A positive multiple of the form has a multiple of the Liouville measure as its Liouville
measure. -/
theorem isLiouvilleMeasure_smul {k : ℝ} (hk : 0 < k) {n : ℕ}
    (hn : ∀ φ ∈ U, Module.finrank ℝ
      (groupCohomology.H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ))) = n)
    {ν : letI : TopologicalSpace (HomConj π G) := Goldman.homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G))}
    (h : Goldman.IsLiouvilleMeasure I B c U ν) :
    Goldman.IsLiouvilleMeasure I (k • B) c U (ENNReal.ofReal (√k ^ n) • ν) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun φ hφ u => ?_, ?_, fun m V ρ hV hρ hU A hA hAm hinj => ?_, h4⟩
  · simp only [cupPairing_smul, (h1 φ hφ u).1, mul_zero, mul_eq_zero, hk.ne', false_or, true_and]
    exact (h1 φ hφ u).2
  · exact (congrArg (_ * ·) h2).trans (mul_zero _)
  · refine (congrArg (_ * ·) (h3 m V ρ hV hρ hU A hA hAm hinj)).trans ?_
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    obtain rfl : m = n := (hU x (hA hx)).2.symm.trans (hn _ (hU x (hA hx)).1)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun y => by
      rw [pairingDensity_smul hk, ENNReal.ofReal_mul (by positivity)]

end Scaling

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ) {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  (hB : ∀ X Y : E, B X Y = -((repDeriv (matrixHom ψ) X * repDeriv (matrixHom ψ) Y).trace).re)

section PairingDensity

variable {π : Type} [Group π] {g n : ℕ}

/-- A family of irreducible representations in `SU(2)` as a family of representations in a group
isomorphic to `SU(2)`. -/
def familyIn (φ : (Fin n → ℝ) → IrreducibleSUTwoRep π) (y : EuclideanSpace ℝ (Fin n)) : π →* G :=
  (ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp (φ (WithLp.ofLp y)).1

variable {φ : (Fin n → ℝ) → IrreducibleSUTwoRep π} {x : EuclideanSpace ℝ (Fin n)}
  (hφ : ∀ (γ : π) (p q : Fin 2), ContDiffAt ℝ ∞ (fun t => ((φ t).1 γ).1 p q) (WithLp.ofLp x))

omit [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The matrices of the family are those of the given one. -/
theorem matrixHom_familyIn (φ : (Fin n → ℝ) → IrreducibleSUTwoRep π) (y : EuclideanSpace ℝ (Fin n))
    (γ : π) : matrixHom ψ (familyIn ψ φ y γ) = ((φ (WithLp.ofLp y)).1 γ).1 :=
  congrArg Subtype.val (ψ.apply_symm_apply _)

include hφ in
/-- The velocity of a family in a group isomorphic to `SU(2)`, read in matrices, is the velocity of
the family of matrices. -/
theorem repDeriv_velocity (k : Fin n) (γ : π) :
    repDeriv (matrixHom ψ) (@id E (Goldman.velocity 𝓘(ℝ, E)
      (fun s : ℝ => familyIn ψ φ (x + s • EuclideanSpace.single k 1)) γ)) =
        velocityCocycle φ (WithLp.ofLp x) k γ := by
  have := SU2Rep.compactSpace_su2
  have : CompactSpace G := ψ.toHomeomorph.symm.compactSpace
  have : T2Space G := ψ.toHomeomorph.symm.t2Space
  have hρ (γ : π) (p q : Fin 2) : ContDiffAt ℝ ∞ (fun y => ((φ (WithLp.ofLp y)).1 γ).1 p q) x :=
    (hφ γ p q).comp x (EuclideanSpace.equiv (Fin n) ℝ).contDiff.contDiffAt
  have h : ∀ γ, ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (fun y => familyIn ψ φ y γ) x :=
    contMDiffAt_comp_symm ψ hρ
  have hd := DFunLike.congr_fun
    (WittenVolume.hasFDerivAt_repComp (continuous_matrixHom ψ) (h γ)).fderiv
      (EuclideanSpace.single k 1)
  simp only [matrixHom_familyIn, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply'] at hd
  rw [Checks.LiouvilleMeasure.velocity_line h,
    ← tangentCocycle_eq_velocityCocycle (.of_forall fun _ => rfl), tangentCocycle_eq hρ, hd,
    mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, mul_one]

include hφ hB in
/-- **The density of the Liouville measure.**  The density used in the proofs is the official one
for a group isomorphic to `SU(2)`, the form `-Re tr (X Y)` and the chain of the bar complex used in
the proofs. -/
theorem liouvilleDensity_eq_pairingDensity_fundamentalChain (a b : Fin g → π) :
    liouvilleDensity a b φ (WithLp.ofLp x) =
      Goldman.pairingDensity 𝓘(ℝ, E) B (fundamentalChain a b) (familyIn ψ φ) x := by
  have := SU2Rep.compactSpace_su2
  have : CompactSpace G := ψ.toHomeomorph.symm.compactSpace
  have : T2Space G := ψ.toHomeomorph.symm.t2Space
  rw [liouvilleDensity, Goldman.pairingDensity]
  refine congrArg (fun M => √|det M|) (Matrix.ext fun k l => ?_)
  rw [of_apply, of_apply, goldmanForm, Goldman.cupPairing]
  refine Finsupp.sum_congr fun q _ => ?_
  refine Eq.trans ?_ (congrArg ((fundamentalChain a b) q • ·) (hB _ _)).symm
  have h := WittenVolume.repDeriv_adRepresentation (E := E) (continuous_matrixHom ψ)
    (familyIn ψ φ x q.1) (Goldman.velocity 𝓘(ℝ, E)
      (fun s : ℝ => familyIn ψ φ (x + s • EuclideanSpace.single l 1)) q.2)
  have h1 := repDeriv_velocity (E := E) ψ hφ k q.1
  have h2 := repDeriv_velocity (E := E) ψ hφ l q.2
  simp only [id] at h h1 h2
  rw [h, h1, h2, matrixHom_familyIn, ← map_inv, matrixHom_familyIn, zsmul_eq_mul, map_inv]
  rfl

end PairingDensity

section Surface

/-- The class of an irreducible representation in `SU(2)` as a class of representations in a group
isomorphic to `SU(2)`. -/
def toHomConj {π : Type*} [Group π] (c : SUTwoCharacterSpace π) : HomConj π G :=
  letI := Goldman.homConjTopology π G
  (classHomeomorph π ψ).symm (toRepSpace c)

omit [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The class of a representation goes to the class of its composite with the isomorphism. -/
theorem toHomConj_mk {π : Type*} [Group π] (ρ : IrreducibleSUTwoRep π) :
    toHomConj ψ (SUTwoCharacterSpace.mk ρ) =
      HomConj.mk ((ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp ρ.1) :=
  rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
  (hS : Surface.IsOfType S g 0 0)

/-- The trivial group has no irreducible representation in `SU(2)`. -/
theorem not_isIrreducible_of_subsingleton {π : Type*} [Group π] [Subsingleton π]
    (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) : ¬ SU2Rep.IsIrreducible ρ := fun h => by
  obtain ⟨γ, δ, hne⟩ := (SU2Rep.forall_invariant_iff_exists_not_commute ρ).1 h
  exact hne (by rw [Subsingleton.elim γ δ])

/-- On the trivial group there are no classes of irreducible representations, and the zero measure
is the Liouville measure in both senses. -/
theorem isLiouvilleMeasure_iff_of_subsingleton {π : Type} [Group π] [Subsingleton π] {g : ℕ}
    {a b : Fin g → π} (hab : IsStandardSurfaceGenerators a b) {c : π × π →₀ ℤ}
    (ν : Measure (SUTwoCharacterSpace π)) :
    letI := Goldman.homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    IsLiouvilleMeasure a b ν ↔
      Goldman.IsLiouvilleMeasure 𝓘(ℝ, E) B c (Goldman.centralLocus π G) (ν.map (toHomConj ψ)) := by
  let _ := Goldman.homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have hU (φ : π →* G) : φ ∉ Goldman.centralLocus π G := fun h =>
    not_isIrreducible_of_subsingleton _ ((mem_centralLocus_iff_isIrreducible ψ φ).1 h)
  have : IsEmpty (IrreducibleSUTwoRep π) := ⟨fun ρ =>
    not_isIrreducible_of_subsingleton ρ.1 ((SUTwoClasses.isIrreducible_iff _).1 ρ.2)⟩
  have : IsEmpty (SUTwoCharacterSpace π) := Quotient.mk_surjective.isEmpty
  refine iff_of_true ⟨hab, fun U φ => (IsEmpty.false (φ 0)).elim, ∅, Set.countable_empty, by simp,
    fun c => isEmptyElim c⟩ ⟨fun φ hφ => (hU φ hφ).elim, ?_, fun n V ρ _ _ hV A hA _ _ => ?_, ?_⟩
  · rw [Measure.eq_zero_of_isEmpty ν, Measure.map_zero]
    rfl
  · obtain rfl : A = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hU _ (hV x (hA hx)).1
    simp
  · refine ⟨fun _ => 0, fun _ => ∅, fun _ => ∅, fun _ _ => 1, fun _ => ⟨isOpen_empty, ?_⟩, ?_⟩
    · simp
    · rintro _ ⟨φ, hφ, -⟩
      exact (hU φ hφ).elim

include hS hB in
/-- **The density of the Liouville measure.**  For standard generators of the fundamental group of a
closed oriented surface the density used in the proofs is the official one, for a group isomorphic
to `SU(2)`, the form `-Re tr (X Y)` and any fundamental cycle. -/
theorem liouvilleDensity_eq_pairingDensity {n : ℕ} {a b : Fin g → (FundamentalGroup S x)ᵐᵒᵖ}
    (hab : IsStandardSurfaceGenerators a b)
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : Goldman.IsFundamentalGroupCycle oS x c)
    {φ : (Fin n → ℝ) → IrreducibleSUTwoRep (FundamentalGroup S x)ᵐᵒᵖ} {y : EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ γ p q, ContDiffAt ℝ ∞ (fun t => ((φ t).1 γ).1 p q) (WithLp.ofLp y)) :
    liouvilleDensity a b φ (WithLp.ofLp y) =
      Goldman.pairingDensity 𝓘(ℝ, E) B c (familyIn ψ φ) y := by
  have := SU2Rep.compactSpace_su2
  have : CompactSpace G := ψ.toHomeomorph.symm.compactSpace
  have : T2Space G := ψ.toHomeomorph.symm.t2Space
  have hg : 1 ≤ g := by
    by_contra hg
    obtain rfl : g = 0 := by omega
    have := hab.surjective.subsingleton
    exact not_isIrreducible_of_subsingleton _ ((SUTwoClasses.isIrreducible_iff _).1 (φ 0).2)
  obtain ⟨e⟩ := Goldman.nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨s, hs, hval⟩ := Goldman.exists_sign_linearCombination_eq_handleSum oS hS hg e
  have hρ (γ : (FundamentalGroup S x)ᵐᵒᵖ) (p q : Fin 2) :
      ContDiffAt ℝ ∞ (fun z => ((φ (WithLp.ofLp z)).1 γ).1 p q) y :=
    (hφ γ p q).comp y (EuclideanSpace.equiv (Fin n) ℝ).contDiff.contDiffAt
  have hd := fun γ p q => (hρ γ p q).differentiableAt (by simp)
  have h := pairingDensity_eq_familyDensity ψ hB e ⟨s, hs, hval c hc⟩ 1 hρ
  rw [one_smul, abs_one, Real.sqrt_one, one_pow, one_mul] at h
  rw [liouvilleDensity_eq_familyDensity ((isStandardSurfaceGenerators_iff a b).1 hab)
    (.of_forall fun _ => rfl) hd]
  refine Eq.trans ?_ h.symm
  exact ((isStandardGenerators_surfaceGroup g).map_mulEquiv e.symm).familyDensity_eq
    ((isStandardSurfaceGenerators_iff a b).1 hab) _ hd

include hS hB in
/-- **The Liouville measure.**  For standard generators of the fundamental group of a closed
oriented surface a measure on the classes of irreducible representations in `SU(2)` is the Liouville
measure used in the proofs exactly when its image in the space of classes of representations in a
group isomorphic to `SU(2)` is the official Liouville measure of the representations with central
centraliser, for the form `-Re tr (X Y)` and any fundamental cycle. -/
theorem isLiouvilleMeasure_iff {a b : Fin g → (FundamentalGroup S x)ᵐᵒᵖ}
    (hab : IsStandardSurfaceGenerators a b)
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : Goldman.IsFundamentalGroupCycle oS x c)
    (ν : Measure (SUTwoCharacterSpace (FundamentalGroup S x)ᵐᵒᵖ)) :
    letI := Goldman.homConjTopology (FundamentalGroup S x)ᵐᵒᵖ G
    letI : MeasurableSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := borel _
    IsLiouvilleMeasure a b ν ↔ Goldman.IsLiouvilleMeasure 𝓘(ℝ, E) B c
      (Goldman.centralLocus (FundamentalGroup S x)ᵐᵒᵖ G) (ν.map (toHomConj ψ)) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have := hab.surjective.subsingleton
    exact isLiouvilleMeasure_iff_of_subsingleton ψ hab ν
  let _ := Goldman.homConjTopology (FundamentalGroup S x)ᵐᵒᵖ G
  let _ : MeasurableSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := borel _
  have : BorelSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := ⟨rfl⟩
  let _ : MeasurableSpace (SU2Rep.RepSpace (FundamentalGroup S x)ᵐᵒᵖ) := borel _
  have : BorelSpace (SU2Rep.RepSpace (FundamentalGroup S x)ᵐᵒᵖ) := ⟨rfl⟩
  have := SU2Rep.compactSpace_su2
  have : CompactSpace G := ψ.toHomeomorph.symm.compactSpace
  have : T2Space G := ψ.toHomeomorph.symm.t2Space
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup_two
  have : ConnectedSpace G := ψ.toHomeomorph.symm.surjective.connectedSpace
    ψ.toHomeomorph.symm.continuous
  have : Finite (Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) :=
    Nat.finite_of_card_ne_zero (by rw [SU2Rep.natCard_center_su2]; norm_num)
  have : Finite (Subgroup.center G) :=
    Finite.of_equiv _ (Subgroup.centerCongr ψ.toMulEquiv).symm.toEquiv
  have hab' := (isStandardSurfaceGenerators_iff a b).1 hab
  obtain ⟨e⟩ := Goldman.nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  have hn : ∀ φ ∈ Goldman.centralLocus (FundamentalGroup S x)ᵐᵒᵖ G, Module.finrank ℝ
      (groupCohomology.H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) =
        6 * g - 6 := by
    obtain ⟨f, -⟩ := exists_basis_matrixHom (E := E) ψ
    obtain ⟨B', hB', hsym, hpos⟩ := LieGroup.exists_invariant_posDef E G
    exact (Goldman.exists_isSmoothQuotient_centralLocus e B' hB' hsym (fun a ha => hpos a (ha a))
      (by rw [Module.finrank_eq_card_basis f, Fintype.card_fin]; omega)).2
  set Φ := classHomeomorph (FundamentalGroup S x)ᵐᵒᵖ ψ
  set L := SU2Rep.liouvilleMeasure g (FundamentalGroup S x)ᵐᵒᵖ
  set r := 4 * Real.pi ^ 2
  have hr : 0 < r := by positivity
  set K := ENNReal.ofReal (√r ^ (6 * g - 6))
  set K' := ENNReal.ofReal (√r⁻¹ ^ (6 * g - 6))
  have hK : K = ENNReal.ofReal (r ^ (3 * g - 3)) := by
    simp only [K]
    rw [show 6 * g - 6 = 2 * (3 * g - 3) by omega, pow_mul, Real.sq_sqrt hr.le]
  have hKK' : K * K' = 1 := by
    simp only [K, K']
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← Real.sqrt_mul hr.le,
      mul_inv_cancel₀ hr.ne', Real.sqrt_one, one_pow, ENNReal.ofReal_one]
  have hU : MeasurableSet (SU2Rep.irreducibleLocus (FundamentalGroup S x)ᵐᵒᵖ) :=
    hab'.isOpen_irreducibleLocus.measurableSet
  have hv : MeasurableEmbedding
      (Subtype.val : SU2Rep.irreducibleLocus (FundamentalGroup S x)ᵐᵒᵖ → _) := .subtype_coe hU
  have ht : Measurable (toRepSpace (π := (FundamentalGroup S x)ᵐᵒᵖ)) :=
    isOpenEmbedding_toRepSpace.continuous.measurable
  have hmap : (ν.map (toHomConj ψ)).map Φ = (ν.map toIrreducibleLocus).map Subtype.val := by
    have hm : Measurable (toHomConj ψ (π := (FundamentalGroup S x)ᵐᵒᵖ)) :=
      Φ.symm.continuous.measurable.comp ht
    rw [Measure.map_map Φ.continuous.measurable hm,
      Measure.map_map measurable_subtype_coe toIrreducibleLocus.continuous.measurable]
    exact congrArg ν.map (funext fun c => Φ.apply_symm_apply (toRepSpace c))
  rw [isLiouvilleMeasure_iff_isSymplecticVolume hab, hab'.isSymplecticVolume_iff_eq_comap, ← hK]
  have hG (ν') := isLiouvilleMeasure_iff_map_eq oS hS ψ hg (B := r⁻¹ • B)
    (fun X Y => (congrArg (r⁻¹ * ·) (hB X Y)).trans (inv_mul_eq_div _ _)) hc ν'
  have hL : (L.comap Subtype.val).map
      (Subtype.val : SU2Rep.irreducibleLocus (FundamentalGroup S x)ᵐᵒᵖ → _) = L := by
    rw [hv.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem]
    exact SU2Rep.ae_liouvilleMeasure_mem_irreducibleLocus g _
  constructor
  · intro h
    have h1 : (K' • ν.map (toHomConj ψ)).map Φ = L := by
      rw [Measure.map_smul, hmap, h, Measure.map_smul, hL, smul_smul, mul_comm, hKK', one_smul]
    have h2 := isLiouvilleMeasure_smul hr hn ((hG _).2 h1)
    rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_smul, hKK', one_smul] at h2
  · intro h
    have h1 := (hG _).1 (isLiouvilleMeasure_smul (inv_pos.2 hr) hn h)
    rw [Measure.map_smul, hmap, ← Measure.map_smul] at h1
    rw [← h1, hv.comap_map, smul_smul, hKK', one_smul]

end Surface

end Published3.Links.LiouvilleMeasure
