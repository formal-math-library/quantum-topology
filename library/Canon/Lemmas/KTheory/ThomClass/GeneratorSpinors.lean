/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.TrivialBundle
import Canon.Lemmas.KTheory.Spinors.GradedSymbol
import Canon.Lemmas.KTheory.ThomClass.DeterminantCharacter
import Canon.Lemmas.KTheory.ThomClass.IsometricCoordinates
import Canon.Lemmas.KTheory.ThomClass.OddRank
import Canon.Lemmas.KTheory.ThomClass.PullBack
import Canon.Lemmas.KTheory.ThomClass.SpinorLifts
import Canon.Lemmas.KTheory.ThomClass.UnitsConnected
import Canon.Lemmas.FurtherProofs.PushForward.ThomPower

/-!
# Generators of the `K`-group of a representation and spinors

Let a compact group act linearly on a real vector space `V`.  If an equivariant class with compact
supports on `V` generates the `K`-group of `V` without the group freely over the integers, then `V`
has even dimension, the group keeps its orientation, and `V` has equivariant spinors.  So the
classes that freely generate the equivariant `K`-group over the representation ring, and the
`K`-group without the group over the integers, are the Thom classes of spinors, up to units of the
representation ring.

## Main results

* `KTheory.exists_spinorModule_of_isFreeGenerator`: the spinors.
* `KTheory.isFreeGenerator_and_iff`: the free generators.
-/

noncomputable section

open Matrix Topology

namespace KTheory

open CompactOperatorBundle FurtherProofs.PushForward

section units

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]

/-- The class zero is no free generator. -/
theorem IsFreeGenerator.ne_zero {V : Type*} [TopologicalSpace V] [MulAction T V]
    [ContinuousSMul T V] {u : ScalarK T V} (h : IsFreeGenerator u) : u ≠ 0 := fun h₀ => by
  have h₁ : repOne T = 0 := (h.2 0 (zero_mem _)).unique
    (by rw [h₀, map_zero]) (by rw [map_zero, AddMonoidHom.zero_apply])
  have h₂ := character_repOne (1 : T)
  rw [h₁, map_zero] at h₂
  exact zero_ne_one h₂

/-- The character of the factor that takes the product of a free generator with a character back to
the free generator. -/
theorem IsFreeGenerator.mul_character_eq {V : Type*} [TopologicalSpace V] [MulAction T V]
    [ContinuousSMul T V] {t : ScalarK T V} (ht : IsFreeGenerator t) {ν : T →* ℂ} (hν : Continuous ν)
    {r : equivariantK0 (1 : T →* (ℂ →ₐ[ℂ] ℂ))} (h : repAct r (twistClass hν t) = t) (z : T) :
    ν z * equivariantK0.character z r = 1 := by
  have h₁ : repAct (twistClass hν r) t = t :=
    (repAct_twistClass hν r t).trans ((k0Product_twistClass hν _ r t).symm.trans h)
  rw [← character_twistClass hν, (ht.2 t ht.1).unique h₁ (repAct_repOne t), character_repOne]

end units

namespace SpinorModule

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V]
  {q : V → ℝ} (S : SpinorModule (⊥ : Subgroup K) V q)

omit [CompactSpace K] in
/-- **The group keeps the orientation** if the Thom class is the restriction of an equivariant
class: then all its elements lift to even maps of the spinors. -/
theorem surjective_liftProj (hK : ∀ k : K, ∃ f : V →ₗ[ℝ] V, ∀ v, f v = k • v)
    (hq : ∀ (k : K) v, q (k • v) = q v) {u : ScalarK K V}
    (hu : scalarRestrict ⊥ u = S.thomClass) : Function.Surjective (S.liftProj (K := K)) := by
  have := S.isClosedEmbedding_clifford.isEmbedding.t2Space
  intro k
  have hc : Continuous fun v : V => k • v := continuous_const_smul k
  obtain ⟨w, σ, hw, hcl⟩ := S.exists_lift k (hK k) hc (hq k)
  have hT (t : (⊥ : Subgroup K)) : t = 1 := Subsingleton.elim t 1
  -- the Thom class is invariant
  have hp : IsProperMap fun v : V => k • v := (Homeomorph.smul k).isProperMap
  have hpg (t : (⊥ : Subgroup K)) (v : V) : k • (t • v) = MonoidHom.id _ t • k • v := by
    rw [hT t, one_smul, map_one, one_smul]
  have hinv : scalarPull continuous_id hp hpg S.thomClass = S.thomClass := by
    have h₁ := scalarPull_scalarPull (ψ := (⊥ : Subgroup K).subtype) continuous_subtype_val
      (v := id) isProperMap_id (fun _ _ => rfl) continuous_id hp hpg continuous_subtype_val hp hpg
      (fun _ => rfl) (fun _ => rfl) u
    have h₂ := h₁.trans (scalarPull_smul (ψ := (⊥ : Subgroup K).subtype) continuous_subtype_val
      isProperMap_id (fun _ _ => rfl) hp hpg (g := k) (fun t => by
        rw [hT t]
        exact Commute.one_right k) (fun _ => rfl) u)
    change scalarPull continuous_id hp hpg (scalarRestrict ⊥ u) = scalarRestrict ⊥ u at h₂
    rwa [hu] at h₂
  obtain ⟨hE, hO⟩ := S.evenProj_eq
  generalize hγ : S.evenProj - S.oddProj = γ at hw hE hO
  rcases Int.units_eq_one_or σ with rfl | rfl
  · have hw' : SemiconjBy w.val S.evenProj S.evenProj := by
      rw [Units.val_one, Int.cast_one, one_smul] at hw
      rw [SemiconjBy, hE, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hw, mul_one, one_mul]
    exact ⟨⟨(k, w), hw', hcl⟩, rfl⟩
  · exfalso
    have hγw : γ * w.val = -(w.val * γ) := by
      rw [hw]
      simp
    have hEw : S.evenProj * w.val = w.val * S.oddProj := by
      rw [hE, hO, mul_smul_comm, smul_mul_assoc, add_mul, mul_sub, one_mul, mul_one, hγw,
        sub_eq_add_neg]
    have h₁ := S.scalarPull_thomClass_eq_neg S (ψ := MonoidHom.id (⊥ : Subgroup K))
      continuous_id hp hpg (hq k) (ν := 1) continuous_const (mem_unitaryGroup_iff.1 w.2)
      (mem_unitaryGroup_iff'.1 w.2) (fun t => by
        rw [hT t, map_one, map_one, map_one, one_smul, one_mul, mul_one]) hEw fun v =>
        (hcl v).eq.symm
    rw [hinv, twistClass_one _ fun _ => rfl] at h₁
    have hS := S.isFreeGenerator_thomClass_of_compact
    have h₂ := (hS.2 _ hS.1).unique (repAct_repOne _) (y₂ := -repOne _) (by
      rw [map_neg, AddMonoidHom.neg_apply, repAct_repOne]
      exact h₁.symm)
    have h₃ := congrArg (equivariantK0.character 1) h₂
    rw [map_neg, character_repOne] at h₃
    norm_num at h₃

/-- **The class of representations of the lifts** by which an equivariant class differs from the
Thom class: on the scalars its character is the inverse. -/
theorem exists_character_scalarLift {u : ScalarK K V} (hu₀ : u ∈ (trivialTwisting K V ℂ).twistedK)
    (hu : scalarRestrict ⊥ u = S.thomClass) :
    ∃ r : equivariantK0 (1 : S.lifts K →* (ℂ →ₐ[ℂ] ℂ)), ∀ z : Circle,
      (z : ℂ) * equivariantK0.character (S.scalarLift z) r = 1 := by
  have := S.isClosedEmbedding_clifford.isEmbedding.t2Space
  let p : S.lifts K →ₜ* K := S.liftProj
  let s : Circle →ₜ* S.lifts K := S.scalarLift
  -- the class for the lifts
  let A : ScalarK (S.lifts K) (Along p V) := scalarPull (v := Along.out) (map_continuous p)
    isProperMap_id (fun _ _ => rfl) u
  obtain ⟨r, hr, -⟩ := S.liftSpinors.isFreeGenerator_thomClass_of_compact.2 A
    (scalarPull_mem_twistedK _ _ _ hu₀)
  -- the group of scalars
  let φ : Circle →ₜ* (⊥ : Subgroup K) := 1
  let t := (S.along φ).thomClass
  have ht : IsFreeGenerator t := (S.along φ).isFreeGenerator_thomClass_of_compact
  let v : Along φ V → Along p V := fun w => Along.mk p w.out
  have hvg (z : Circle) (w : Along φ V) : v (z • w) = s.toMonoidHom z • v w := rfl
  let B : ScalarK (S.lifts K) (Along p V) →+ ScalarK Circle (Along φ V) :=
    scalarPull (ψ := s.toMonoidHom) (map_continuous s) (v := v) isProperMap_id hvg
  have hB : B A = t := by
    have hω : Continuous (p.toMonoidHom.comp s.toMonoidHom) :=
      (map_continuous p).comp (map_continuous s)
    have h₁ := scalarPull_scalarPull (ψ := p.toMonoidHom) (map_continuous p) (v := Along.out)
      isProperMap_id (fun _ _ => rfl) (map_continuous s) (w := v) isProperMap_id hvg hω
      (y := Along.out) isProperMap_id (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) u
    have h₂ := scalarPull_scalarPull (ψ := (⊥ : Subgroup K).subtype) continuous_subtype_val
      (v := id) isProperMap_id (fun _ _ => rfl) (map_continuous φ) (w := Along.out) isProperMap_id
      (fun _ _ => rfl) hω (y := (Along.out : Along φ V → V)) isProperMap_id (fun _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) u
    exact h₁.trans (h₂.symm.trans ((congrArg _ hu).trans (S.scalarPull_thomClass φ)))
  have hν : Continuous Circle.coeHom := continuous_subtype_val
  have hB' : B S.liftSpinors.thomClass = twistClass hν t := by
    let I : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ := 1
    refine S.liftSpinors.scalarPull_thomClass_eq_twistClass (S.along φ) (map_continuous s)
      isProperMap_id hvg (fun _ => rfl) hν (U := I) (U' := I) (mul_one I) (mul_one I) (fun z => ?_)
      ((mul_one S.evenProj).trans (one_mul S.evenProj).symm)
      fun v => (mul_one (S.clifford v.out)).trans (one_mul (S.clifford v.out)).symm
    show (z : ℂ) • I * I = I * (z : ℂ) • S.rep 1
    rw [map_one]
    exact (mul_one _).trans (one_mul _).symm
  have hBr : B (repAct r S.liftSpinors.thomClass) =
      repAct (repRestrict (φ := s.toMonoidHom) (map_continuous s) r) (B S.liftSpinors.thomClass) :=
    restrictMap_repAct (φ := s.toMonoidHom) (map_continuous s) _ r _
  refine ⟨r, fun z => ?_⟩
  refine (congrArg ((z : ℂ) * ·) (character_repRestrict (φ := s.toMonoidHom) (map_continuous s) z
    r).symm).trans ?_
  exact ht.mul_character_eq hν ((congrArg _ hB').symm.trans (hBr.symm.trans
    ((congrArg B hr).trans hB))) z

/-- **Equivariant spinors** exist if the Thom class is the restriction of an equivariant class. -/
theorem nonempty_spinorModule_of_restrict (hK : ∀ k : K, ∃ f : V →ₗ[ℝ] V, ∀ v, f v = k • v)
    (hq : ∀ (k : K) v, q (k • v) = q v) {u : ScalarK K V}
    (hu₀ : u ∈ (trivialTwisting K V ℂ).twistedK) (hu : scalarRestrict ⊥ u = S.thomClass) :
    Nonempty (SpinorModule K V q) := by
  obtain ⟨r, hr⟩ := S.exists_character_scalarLift hu₀ hu
  obtain ⟨k, l, ρ, hρ, π, hπ, rfl⟩ := exists_eq_repClass_sub r
  have hz' (z : Circle) (a : ℂ) (h : z * a = 1) : a = (z⁻¹ : Circle) := by
    rw [Circle.coe_inv, eq_inv_of_mul_eq_one_right h]
  have hz (z : Circle) : (ρ (S.scalarLift z)).trace - (π (S.scalarLift z)).trace =
      (z⁻¹ : Circle) := by
    refine hz' z _ (Eq.trans (congrArg _ ?_) (hr z))
    exact ((map_sub (equivariantK0.character (S.scalarLift z)) _ _).trans (congrArg₂ (· - ·)
      (equivariantK0.character_idemClass_one hρ _)
      (equivariantK0.character_idemClass_one hπ _))).symm
  have hc : Continuous (S.scalarLift (K := K)).toMonoidHom := map_continuous S.scalarLift
  obtain ⟨χ, hχ⟩ := exists_character_of_trace hc hρ hπ fun z => sub_eq_iff_eq_add'.1 (hz z)
  exact S.nonempty_spinorModule_of_character (S.surjective_liftProj hK hq hu) χ hχ

end SpinorModule

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] [FiniteDimensional ℝ V] [MulAction K V] [ContinuousSMul K V]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- **Spinors from a generator**: if an equivariant class restricts to a generator, then the
representation has spinors, for every form that the group keeps. -/
theorem nonempty_spinorModule_of_isFreeGenerator
    (hK : ∀ k : K, ∃ f : V →ₗ[ℝ] V, ∀ v, f v = k • v) {n : ℕ} (e : V ≃L[ℝ] (Fin n → ℝ))
    (he : ∀ (k : K) v, e (k • v) ⬝ᵥ e (k • v) = e v ⬝ᵥ e v) {u : ScalarK K V}
    (hu₀ : u ∈ (trivialTwisting K V ℂ).twistedK)
    (hu : IsFreeGenerator (scalarRestrict (⊥ : Subgroup K) u)) :
    Nonempty (SpinorModule K V fun v => e v ⬝ᵥ e v) := by
  have hT (t : (⊥ : Subgroup K)) (v : V) : t • v = v := by
    rw [Subsingleton.elim t 1, one_smul]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · let e' : V ≃L[ℝ] WithTrivialAction (⊥ : Subgroup K) V := ContinuousLinearEquiv.refl ℝ V
    let S := (standardSpinors (⊥ : Subgroup K) e).transport (.id _) e' hT
    obtain ⟨S', hS'⟩ := hu.exists_eq_thomClass S
    exact S'.nonempty_spinorModule_of_restrict hK he hu₀ hS'
  · exact (hu.ne_zero (congrArg Subtype.val (eq_zero_of_odd (odd_two_mul_add_one m)
      (e.toHomeomorph.trans (EuclideanSpace.equiv _ ℝ).symm.toHomeomorph) hT ⟨_, hu.1⟩))).elim

/-- **A representation whose equivariant classes restrict to a generator has spinors.** -/
theorem exists_spinorModule_of_isFreeGenerator (hK : ∀ k : K, ∃ f : V →ₗ[ℝ] V, ∀ v, f v = k • v)
    {u : ScalarK K V} (hu₀ : u ∈ (trivialTwisting K V ℂ).twistedK)
    (hu : IsFreeGenerator (scalarRestrict (⊥ : Subgroup K) u)) :
    ∃ q, Nonempty (SpinorModule K V q) := by
  obtain ⟨e, he⟩ := exists_isometric_coordinates hK
    (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  exact ⟨_, nonempty_spinorModule_of_isFreeGenerator hK e he hu₀ hu⟩

omit [CompactSpace K] [IsTopologicalGroup K] [Module ℝ V] [AddCommGroup V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The restriction to a subgroup is linear over the representation ring. -/
theorem scalarRestrict_repAct (H : Subgroup K) (r : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)))
    (u : ScalarK K V) : scalarRestrict H (repAct r u) =
      repAct (repRestrict (φ := H.subtype) continuous_subtype_val r) (scalarRestrict H u) :=
  restrictMap_repAct (φ := H.subtype) continuous_subtype_val _ r u

omit [Module ℝ V] [AddCommGroup V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  [FiniteDimensional ℝ V] in
/-- **Units times free generators** are free generators. -/
theorem IsFreeGenerator.repAct_unit {u : ScalarK K V} (hu : IsFreeGenerator u)
    {r r' : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} (h : repAct r r' = repOne K) :
    IsFreeGenerator (repAct r u) := by
  have hc (g : K) : equivariantK0.character g r * equivariantK0.character g r' = 1 := by
    rw [← character_repAct, h, character_repOne]
  refine ⟨repAct_mem_twistedK hu.1 r, fun z hz => ?_⟩
  obtain ⟨s, hs, hs'⟩ := hu.2 z hz
  refine ⟨repAct s r', ?_, fun t ht => equivariantK0.eq_of_character_eq fun g => ?_⟩
  · show repAct (repAct s r') (repAct r u) = z
    rw [repAct_repAct, ← hs]
    refine congrArg (repAct · u) (equivariantK0.eq_of_character_eq fun g => ?_)
    rw [character_repAct, character_repAct, mul_assoc, mul_comm (equivariantK0.character g r'), hc,
      mul_one]
  · rw [← hs' _ ((repAct_repAct t r u).symm.trans ht), character_repAct, character_repAct,
      mul_assoc, hc, mul_one]

/-- **Free generators of the `K`-group of a representation.**  An equivariant class with compact
supports freely generates over the representation ring and, without the group, over the integers,
exactly when it is a unit of the representation ring times the Thom class of a module of spinors. -/
theorem isFreeGenerator_and_iff (hK : ∀ k : K, ∃ f : V →ₗ[ℝ] V, ∀ v, f v = k • v)
    {u : ScalarK K V} :
    IsFreeGenerator u ∧ IsFreeGenerator (scalarRestrict (⊥ : Subgroup K) u) ↔
      ∃ (q : V → ℝ) (S : SpinorModule K V q) (r r' : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))),
        repAct r r' = repOne K ∧ u = repAct r S.thomClass := by
  constructor
  · rintro ⟨hu, hu'⟩
    obtain ⟨q, ⟨S⟩⟩ := exists_spinorModule_of_isFreeGenerator hK hu.1 hu'
    have hS := S.isFreeGenerator_thomClass_of_compact
    obtain ⟨r, hr, -⟩ := hS.2 u hu.1
    obtain ⟨r', hr', -⟩ := hu.2 S.thomClass hS.1
    refine ⟨q, S, r, r', (hu.2 u hu.1).unique ?_ (repAct_repOne u), hr.symm⟩
    rw [← repAct_repAct, hr', hr]
  · rintro ⟨q, S, r, r', h, rfl⟩
    refine ⟨S.isFreeGenerator_thomClass_of_compact.repAct_unit h, ?_⟩
    let T := (⊥ : Subgroup K)
    have hT : Continuous T.subtype := continuous_subtype_val
    have h₁ : scalarRestrict T S.thomClass = (S.comap T.subtype hT fun _ _ => rfl).thomClass :=
      S.restrictMap_thomClass T.subtype hT fun _ _ => rfl
    rw [scalarRestrict_repAct, h₁]
    refine IsFreeGenerator.repAct_unit (SpinorModule.isFreeGenerator_thomClass_of_compact _)
      (r' := repRestrict hT r') (equivariantK0.eq_of_character_eq fun g => ?_)
    refine (character_repAct _ _ _).trans ((congrArg₂ (· * ·) (character_repRestrict hT g r)
      (character_repRestrict hT g r')).trans ?_)
    rw [← character_repAct, h, character_repOne, character_repOne]

end KTheory

end
