/-
Every element of a simply connected compact form, and of a centraliser component, is conjugate
into the maximal torus.
-/
import Canon.Lemmas.Lie.CompactStrata.Adjoint
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The conjugates of the torus fill the group

Let `S` be the component of the centraliser of a matrix commuting with the torus directions; the
group itself is the case of the identity matrix.  The set of the conjugates of the torus points by
`S` is closed, as the torus is compact.  Near a torus point `t` the group `S` consists of
conjugates of the products `t exp Y` with `Y` commuting with `t`, by the inverse function theorem,
and such a `Y` is conjugate to a torus direction by an element of `S` commuting with `t`; so the
set is open, and `S` is connected.

## Main results

* `LieStrata.IsCompactFrame.exists_conj_torusPoint_centralizerComponent`
* `LieStrata.IsCompactFrame.exists_conj_torusPoint`
-/

open NormedSpace Module LieAlgebra Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)}
  {τ : L →ₛₗ[starRingEnd ℂ] L}

/-- The conjugates of the torus points. -/
def torusConjugates (b : LieAlgebra.Basis ι H) (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (G : Submonoid (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {g | ∃ k ∈ G, ∃ z : ι → ℝ, k * torusPoint b φ z * k.adjugate = g}

/-- Near a point `a` of a closed group the group consists of the elements
`exp X * a * exp Y * exp (-X)`, `X` in the Lie algebra and `Y` in a subspace `𝔨` of it, when the
Lie algebra is the sum of `𝔨` and of the elements `a⁻¹ R a - R`. -/
theorem _root_.Gauge.eventually_exists_conj_mul_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸} (hcl : IsClosed (G : Set 𝔸))
    (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) {𝔤 𝔨 : Submodule ℝ 𝔸}
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra G) (h𝔨 : 𝔨 ≤ 𝔤) {a a' : 𝔸} (ha : a ∈ G)
    (haa' : a * a' = 1) (hsplit : ∀ X ∈ 𝔤, ∃ R ∈ 𝔤, ∃ K ∈ 𝔨, a' * R * a - R + K = X) :
    ∀ᶠ g in 𝓝[(G : Set 𝔸)] a, ∃ X ∈ 𝔤, ∃ Y ∈ 𝔨, exp X * a * exp Y * exp (-X) = g := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨W, hW⟩ := 𝔤.exists_isCompl
  let p1 : (𝔤 × 𝔨 × W) →L[ℝ] 𝔸 := 𝔤.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔤 _)
  let p2 : (𝔤 × 𝔨 × W) →L[ℝ] 𝔸 := 𝔨.subtypeL.comp
    ((ContinuousLinearMap.fst ℝ 𝔨 W).comp (ContinuousLinearMap.snd ℝ 𝔤 _))
  let p3 : (𝔤 × 𝔨 × W) →L[ℝ] 𝔸 := W.subtypeL.comp
    ((ContinuousLinearMap.snd ℝ 𝔨 W).comp (ContinuousLinearMap.snd ℝ 𝔤 _))
  let F : 𝔤 × 𝔨 × W → 𝔸 := fun p => exp (p1 p) * a * exp (p2 p) * exp (-p1 p) * exp (p3 p)
  have hexp : ∀ q : (𝔤 × 𝔨 × W) →L[ℝ] 𝔸,
      HasStrictFDerivAt (fun p => exp (q p)) q 0 := fun q => by
    have h := (show HasStrictFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (q 0) by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).comp 0 q.hasStrictFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hd := ((((hexp p1).mul' (hasStrictFDerivAt_const a (0 : 𝔤 × 𝔨 × W))).mul' (hexp p2)).mul'
    (hexp (-p1))).mul' (hexp p3)
  let D : (𝔤 × 𝔨 × W) →L[ℝ] 𝔸 := (ContinuousLinearMap.mul ℝ 𝔸 a).comp
    (((((ContinuousLinearMap.mul ℝ 𝔸).flip a).comp
      (ContinuousLinearMap.mul ℝ 𝔸 a')).comp p1 - p1) + p2 + p3)
  have hDd : HasStrictFDerivAt F D 0 := by
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    simp [D, map_zero, ← mul_assoc, haa']
    noncomm_ring
  have hF0 : F 0 = a := by simp [F]
  have hsurj : D.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun Z => ?_
    obtain ⟨X, hX, V, hV, hXV⟩ := Submodule.mem_sup.1
      (show a' * Z ∈ 𝔤 ⊔ W by rw [hW.sup_eq_top]; exact Submodule.mem_top)
    obtain ⟨R, hR, K, hK, hRK⟩ := hsplit X hX
    refine ⟨(⟨R, hR⟩, ⟨K, hK⟩, ⟨V, hV⟩), ?_⟩
    show a * (a' * R * a - R + K + V) = Z
    rw [hRK, hXV, ← mul_assoc, haa', one_mul]
  have hmap := hDd.map_nhds_eq_of_surj hsurj
  rw [hF0] at hmap
  have hWG : ∀ X ∈ W, X ∈ Gauge.lieAlgebra G → X = 0 := fun X hX hXg =>
    (Submodule.disjoint_def.1 hW.disjoint) X ((h𝔤 X).2 hXg) hX
  have hev : ∀ᶠ p in 𝓝 (0 : 𝔤 × 𝔨 × W), exp (p3 p) ∈ G → p3 p = 0 := by
    filter_upwards [(p3.continuous.tendsto' 0 0 (map_zero p3)).eventually
      (Gauge.eventually_eq_zero_of_exp_mem hcl hinv W hWG)] with p hp
    exact hp p.2.2.2
  have himg : F '' {p | exp (p3 p) ∈ G → p3 p = 0} ∈ 𝓝 a := by
    rw [← hmap]
    exact image_mem_map hev
  filter_upwards [mem_nhdsWithin_of_mem_nhds himg, self_mem_nhdsWithin] with g hg hgG
  obtain ⟨p, hp, rfl⟩ := hg
  have hXG : p1 p ∈ Gauge.lieAlgebra G := (h𝔤 _).1 p.1.2
  have hYG : p2 p ∈ Gauge.lieAlgebra G := (h𝔤 _).1 (h𝔨 p.2.1.2)
  have hM : exp (p1 p) * a * exp (p2 p) * exp (-p1 p) ∈ G := by
    have h1 := hXG (-1)
    rw [neg_smul, one_smul] at h1
    exact mul_mem (mul_mem (mul_mem (by simpa using hXG 1) ha) (by simpa using hYG 1)) h1
  obtain ⟨i, hi, hMi⟩ := hinv _ hM
  have hiM : i * (exp (p1 p) * a * exp (p2 p) * exp (-p1 p)) = 1 := by
    obtain ⟨j, -, hij⟩ := hinv i hi
    rwa [left_inv_eq_right_inv hMi hij]
  have hp3 : p3 p = 0 := hp (by
    have h := mul_mem hi hgG
    change i * (exp (p1 p) * a * exp (p2 p) * exp (-p1 p) * exp (p3 p)) ∈ G at h
    rwa [← mul_assoc, hiM, one_mul] at h)
  refine ⟨p1 p, p.1.2, p2 p, p.2.1.2, ?_⟩
  show _ = exp (p1 p) * a * exp (p2 p) * exp (-p1 p) * exp (p3 p)
  rw [hp3, exp_zero, mul_one]

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ) [IsKilling ℂ L] [FiniteDimensional ℂ L]
include hF

/-- Torus points are unchanged by integral shifts. -/
theorem torusPoint_fract (z : ι → ℝ) :
    torusPoint b φ (fun j => Int.fract (z j)) = torusPoint b φ z := by
  have h : z = (fun j => Int.fract (z j)) + fun j => (⌊z j⌋ : ℝ) := by
    funext j
    simp [Int.fract_add_floor]
  conv_rhs => rw [h]
  rw [hF.torusPoint_add, (hF.torusPoint_eq_one_iff _).2 fun j => ⟨⌊z j⌋, rfl⟩, mul_one]

/-- The conjugates of the torus by a compact set form a closed set. -/
theorem isClosed_torusConjugates {S : Submonoid (Matrix n n ℂ)}
    (hS : IsCompact (S : Set (Matrix n n ℂ))) : IsClosed (torusConjugates b φ S) := by
  have h : torusConjugates b φ S =
      (fun p : Matrix n n ℂ × (ι → ℝ) => p.1 * torusPoint b φ p.2 * p.1.adjugate) ''
        ((S : Set (Matrix n n ℂ)) ×ˢ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
    ext g
    constructor
    · rintro ⟨k, hk, z, rfl⟩
      exact ⟨(k, fun j => Int.fract (z j)),
        ⟨hk, fun j _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩,
        by simp only [hF.torusPoint_fract]⟩
    · rintro ⟨⟨k, z⟩, ⟨hk, -⟩, rfl⟩
      exact ⟨k, hk, z, rfl⟩
  rw [h]
  refine ((hS.prod (isCompact_univ_pi fun _ => isCompact_Icc)).image ?_).isClosed
  exact (continuous_fst.mul (continuous_torusPoint.comp continuous_snd)).mul
    continuous_fst.matrix_adjugate

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A product of two conjugates. -/
theorem conj_mul_conj {k : Matrix n n ℂ} (hk : k ∈ G) (X Y : Matrix n n ℂ) :
    k * X * k.adjugate * (k * Y * k.adjugate) = k * (X * Y) * k.adjugate := by
  simp only [mul_assoc, ← mul_assoc k.adjugate k, hF.adjugate_mul hk, one_mul]

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The component of the centraliser of the identity is the group. -/
theorem centralizerComponent_one : centralizerComponent φ τ (1 : Matrix n n ℂ) = G := by
  refine le_antisymm (hF.centralizerComponent_le 1) fun g hg => ?_
  have := hF.isCompactForm.simplyConnectedSpace
  rw [← Gauge.closure_exp_lieAlgebra_eq hF.isCompactForm.isCompact.isClosed
    hF.isCompactForm.exists_inv] at hg
  refine Submonoid.le_topologicalClosure _ (Submonoid.closure_mono ?_ hg)
  rintro _ ⟨X, hX, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (hF.mem_lieAlgebra X).1 hX
  exact ⟨x, hx, Commute.one_left _, rfl⟩

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The Lie algebra of a component consists of the fixed points commuting with the matrix. -/
theorem mem_lieAlgebra_centralizerComponent {a X : Matrix n n ℂ} :
    X ∈ Gauge.lieAlgebra (centralizerComponent φ τ a) ↔
      ∃ y, τ y = y ∧ Commute a (φ y) ∧ φ y = X := by
  constructor
  · intro hX
    obtain ⟨y, hy, rfl⟩ :=
      (hF.mem_lieAlgebra X).1 fun t => hF.centralizerComponent_le a (hX t)
    refine ⟨y, hy, ?_, rfl⟩
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (φ y) 0).const_mul a
    have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (φ y) 0).mul_const a
    have h3 : (fun t : ℝ => a * exp (t • φ y)) = fun t => exp (t • φ y) * a :=
      funext fun t => (commute_of_mem_centralizerComponent (hX t)).eq
    rw [h3] at h1
    show a * φ y = φ y * a
    simpa using h1.unique h2
  · rintro ⟨y, hy, hc, rfl⟩ t
    have h1 : t • φ y = φ ((t : ℂ) • y) := by rw [map_smul, Complex.coe_smul]
    rw [h1]
    refine exp_mem_centralizerComponent (by rw [LinearMap.map_smulₛₗ, hy, Complex.conj_ofReal]) ?_
    rw [← h1]
    exact hc.smul_right t

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A torus point lies in every component whose matrix commutes with the torus directions. -/
theorem torusPoint_mem_of_commute {a : Matrix n n ℂ} (ha : ∀ z, Commute a (torusDir b φ z))
    (z : ι → ℝ) : torusPoint b φ z ∈ centralizerComponent φ τ a := by
  have h := (hF.mem_lieAlgebra_centralizerComponent (a := a) (X := torusDir b φ z)).2
    ⟨_, hF.conj_smul_cartanVec _ z, (by rw [← torusDir_eq]; exact ha z), (torusDir_eq z).symm⟩ 1
  rwa [one_smul] at h

/-- Near a torus point a component consists of conjugates of torus points. -/
theorem torusConjugates_mem_nhdsWithin {c : Matrix n n ℂ} (hc : ∀ z, Commute c (torusDir b φ z))
    (z₀ : ι → ℝ) : torusConjugates b φ (centralizerComponent φ τ c) ∈
      𝓝[(centralizerComponent φ τ c : Set (Matrix n n ℂ))] torusPoint b φ z₀ := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  have hG := hF.isCompactForm
  set S := centralizerComponent φ τ c with hSdef
  have hSG : S ≤ G := hF.centralizerComponent_le c
  have hcl : IsClosed (S : Set (Matrix n n ℂ)) := (hF.isCompact_centralizerComponent c).isClosed
  have hinv : ∀ g ∈ S, ∃ h ∈ S, g * h = 1 := fun g hg =>
    ⟨_, hF.adjugate_mem_centralizerComponent hg, hF.mul_adjugate (hSG hg)⟩
  set a := torusPoint b φ z₀ with hadef
  have haS : a ∈ S := hF.torusPoint_mem_of_commute hc z₀
  have haG : a ∈ G := hSG haS
  have ha' : a.adjugate ∈ S := hF.adjugate_mem_centralizerComponent haS
  have hacomm : ∀ z, Commute a (torusDir b φ z) := fun z =>
    ((hF.commute_torusDir z₀ z)).exp_left
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  obtain ⟨W, hW⟩ := 𝔤.exists_isCompl
  -- the endomorphism `X ↦ a⁻¹ X a - X` of the Lie algebra
  let δc : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    (LinearMap.mulRight ℂ a).comp (LinearMap.mulLeft ℂ a.adjugate) - LinearMap.id
  let δ₀ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ := δc.restrictScalars ℝ
  have hδ₀ : ∀ X, δ₀ X = a.adjugate * X * a - X := fun _ => rfl
  have hδmem : ∀ X ∈ 𝔤, δ₀ X ∈ 𝔤 := fun X hX => by
    refine 𝔤.sub_mem ((h𝔤 _).2 ?_) hX
    exact JonesRep.lieSet_conj_mem (fun _ ha _ hb => mul_mem ha hb) ha' haS
      (hF.adjugate_mul haG) (hF.mul_adjugate haG) ((h𝔤 _).1 hX)
  have hsemi : ∀ X ∈ 𝔤, δ₀ (δ₀ X) = 0 → δ₀ X = 0 := by
    intro X hX h2
    obtain ⟨x, -, -, rfl⟩ := hF.mem_lieAlgebra_centralizerComponent.1 ((h𝔤 X).1 hX)
    obtain ⟨p, hp, hpx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
      (show x ∈ ⨆ β, b.weightSpace β by rw [b.iSup_weightSpace]; exact Submodule.mem_top)
    let c : (ι → ℤ) → ℂ := fun β =>
      (Complex.exp (2 * Real.pi * Complex.I * rootForm b β z₀))⁻¹ - 1
    have hc : ∀ β, δ₀ (φ (p β)) = φ (c β • p β) := fun β => by
      have h1 := hF.torusPoint_mul_map (hp β) z₀
      rw [← hadef] at h1
      have h2 : φ (p β) * a =
          (Complex.exp (2 * Real.pi * Complex.I * rootForm b β z₀))⁻¹ • (a * φ (p β)) := by
        rw [h1, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]
      rw [hδ₀, mul_assoc, h2, mul_smul_comm, ← mul_assoc, hF.adjugate_mul haG, one_mul, map_smul]
      simp only [c, sub_smul, one_smul]
    have hsum : ∀ (q : (ι → ℤ) → L),
        δ₀ (φ (∑ β ∈ p.support, q β)) = ∑ β ∈ p.support, δ₀ (φ (q β)) := fun q => by
      rw [map_sum, map_sum]
    have hx : φ x = φ (∑ β ∈ p.support, p β) := by rw [← hpx]; rfl
    rw [hx, hsum] at h2 ⊢
    simp only [hc] at h2 ⊢
    rw [map_sum] at h2
    have h3 : ∀ β, δ₀ (φ (c β • p β)) = φ ((c β * c β) • p β) := fun β => by
      show δc (φ (c β • p β)) = _
      rw [map_smul φ, map_smul δc, show δc (φ (p β)) = φ (c β • p β) from hc β, ← map_smul φ,
        smul_smul]
    simp only [h3, ← map_sum] at h2
    have h4 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 b.iSupIndep_weightSpace p.support
      (fun β => (c β * c β) • p β) (fun β _ => Submodule.smul_mem _ _ (hp β))
      (hG.injective (h2.trans (map_zero φ).symm))
    refine Finset.sum_eq_zero fun β hβ => ?_
    rcases smul_eq_zero.1 (h4 β hβ) with h | h
    · rw [mul_self_eq_zero.1 h, zero_smul, map_zero]
    · rw [h, smul_zero, map_zero]
  let δ : 𝔤 →ₗ[ℝ] 𝔤 := δ₀.restrict hδmem
  have hdec : LinearMap.range δ ⊔ LinearMap.ker δ = ⊤ := by
    refine Submodule.eq_top_of_disjoint _ _ (LinearMap.finrank_range_add_finrank_ker δ).ge ?_
    rw [Submodule.disjoint_def]
    rintro _ ⟨X, rfl⟩ hX
    exact Subtype.ext (hsemi X X.2 (congrArg Subtype.val (LinearMap.mem_ker.1 hX)))
  let 𝔨 : Submodule ℝ (Matrix n n ℂ) := (LinearMap.ker δ).map 𝔤.subtype
  have h𝔨 : 𝔨 ≤ 𝔤 := by
    rintro _ ⟨X, -, rfl⟩
    exact X.2
  have hsplit : ∀ X ∈ 𝔤, ∃ R ∈ 𝔤, ∃ K ∈ 𝔨, a.adjugate * R * a - R + K = X := fun X hX => by
    obtain ⟨_, ⟨R, rfl⟩, K, hK, hRK⟩ := Submodule.mem_sup.1
      (show (⟨X, hX⟩ : 𝔤) ∈ LinearMap.range δ ⊔ LinearMap.ker δ by rw [hdec]; exact trivial)
    exact ⟨R, R.2, K, ⟨K, hK, rfl⟩, congrArg Subtype.val hRK⟩
  filter_upwards [Gauge.eventually_exists_conj_mul_exp hcl hinv h𝔤 h𝔨 haS
    (hF.mul_adjugate haG) hsplit, self_mem_nhdsWithin] with g hg hgG
  obtain ⟨X, hX, Y, hY, rfl⟩ := hg
  have hXS : X ∈ Gauge.lieAlgebra S := (h𝔤 _).1 hX
  have hYS : Y ∈ Gauge.lieAlgebra S := (h𝔤 _).1 (h𝔨 hY)
  have he1 : exp X ∈ S := by simpa using hXS 1
  have he1' : exp (-X) = (exp X).adjugate :=
    (left_inv_eq_right_inv (hF.adjugate_mul (hSG he1)) (exp_mul_exp_neg X)).symm
  obtain ⟨y, hy, hcY, hyY⟩ := hF.mem_lieAlgebra_centralizerComponent.1 hYS
  have haY : Commute a (φ y) := by
    obtain ⟨Y', hY', hY''⟩ := hY
    have h1 : a.adjugate * (Y' : Matrix n n ℂ) * a - Y' = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.1 hY')
    rw [show (Y' : Matrix n n ℂ) = Y from hY''] at h1
    rw [sub_eq_zero] at h1
    rw [hyY]
    have h2 := congrArg (fun M => a * M) h1
    simp only [← mul_assoc, hF.mul_adjugate haG, one_mul] at h2
    exact h2.symm
  -- the subgroup of `S` commuting with `a`
  obtain ⟨h, hh, z, hz⟩ := hF.exists_conj_torusDir_of_submonoid
    (S := S ⊓ Submonoid.centralizer {a}) (P := {c, a})
    ((hF.isCompact_centralizerComponent c).inter_right (Set.isClosed_centralizer _))
    (inf_le_left.trans hSG)
    (fun g hg => ⟨hF.adjugate_mem_centralizerComponent hg.1, by
      rintro _ rfl
      have h : a * g = g * a := hg.2 a rfl
      have h1 := congrArg (fun M => g.adjugate * M * g.adjugate) h
      simp only [← mul_assoc, hF.adjugate_mul (hSG hg.1), one_mul] at h1
      rw [mul_assoc _ g g.adjugate, hF.mul_adjugate (hSG hg.1), mul_one] at h1
      exact h1.symm⟩)
    (fun g hg p hp => by
      rcases hp with rfl | rfl
      exacts [commute_of_mem_centralizerComponent hg.1, hg.2 _ rfl])
    (fun w hw hcw => ⟨exp_mem_centralizerComponent hw (hcw c (Or.inl rfl)), fun p hp => by
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact (hcw _ (Or.inr rfl)).exp_right.eq⟩)
    (fun p hp w => by rcases hp with rfl | rfl; exacts [hc w, hacomm w]) hy
    (fun p hp => by rcases hp with rfl | rfl; exacts [hcY, haY])
  have hhG : h ∈ G := hSG hh.1
  refine ⟨exp X * h.adjugate, mul_mem he1 (hF.adjugate_mem_centralizerComponent hh.1), z₀ + z, ?_⟩
  have h2 : h.adjugate.adjugate = h :=
    left_inv_eq_right_inv (hF.adjugate_mul (hF.adjugate_mem hhG)) (hF.adjugate_mul hhG)
  have h3 : h.adjugate * torusPoint b φ (z₀ + z) * h = a * exp Y := by
    have hz' : h.adjugate * torusDir b φ z * h = φ y := by
      rw [← hz]
      simp only [mul_assoc, hF.adjugate_mul hhG, mul_one, ← mul_assoc h.adjugate h, one_mul]
    rw [hF.torusPoint_add, ← hadef, ← hyY, ← hz']
    have h4 := hF.exp_conj_adjugate (hF.adjugate_mem hhG) (torusDir b φ z)
    rw [h2] at h4
    rw [← h4, show exp (torusDir b φ z) = torusPoint b φ z from rfl]
    simp only [← mul_assoc]
    have h5 : h.adjugate * a = a * h.adjugate := by
      have h6 := congrArg (fun M => h.adjugate * M * h.adjugate) (show a * h = h * a from hh.2 a rfl)
      simp only [← mul_assoc, hF.adjugate_mul hhG, one_mul] at h6
      rwa [mul_assoc _ h h.adjugate, hF.mul_adjugate hhG, mul_one] at h6
    rw [h5]
  show exp X * h.adjugate * torusPoint b φ (z₀ + z) * (exp X * h.adjugate).adjugate =
    exp X * a * exp Y * exp (-X)
  rw [Matrix.adjugate_mul_distrib, h2, he1', mul_assoc (exp X) a,
    ← h3]
  simp only [mul_assoc]

/-- **The conjugates of the torus fill a component**: an element of the component of the
centraliser is conjugate into the torus by an element of the component. -/
theorem exists_conj_torusPoint_centralizerComponent {c : Matrix n n ℂ}
    (hc : ∀ z, Commute c (torusDir b φ z)) {g : Matrix n n ℂ}
    (hg : g ∈ centralizerComponent φ τ c) :
    ∃ k ∈ centralizerComponent φ τ c, ∃ z : ι → ℝ,
      k * torusPoint b φ z * k.adjugate = g := by
  set K := centralizerComponent φ τ c
  have hKG : ∀ {k}, k ∈ K → k ∈ G := fun h => hF.centralizerComponent_le c h
  have : PreconnectedSpace K :=
    Subtype.preconnectedSpace (isConnected_centralizerComponent (φ := φ) (τ := τ) c).isPreconnected
  let S : Set K := {g | (g : Matrix n n ℂ) ∈ torusConjugates b φ K}
  have hclosed : IsClosed S :=
    (hF.isClosed_torusConjugates (hF.isCompact_centralizerComponent c)).preimage
      continuous_subtype_val
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun g hg => ?_
    obtain ⟨k, hk, z, hkz⟩ := hg
    let f : Matrix n n ℂ → Matrix n n ℂ := fun M => k.adjugate * M * k
    have hf : Tendsto f (𝓝[(K : Set (Matrix n n ℂ))] (g : Matrix n n ℂ))
        (𝓝[(K : Set (Matrix n n ℂ))] torusPoint b φ z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine (((continuous_const.mul continuous_id).mul continuous_const).tendsto' _ _ ?_).mono_left
          nhdsWithin_le_nhds
        simp [← hkz, ← mul_assoc, hF.adjugate_mul (hKG hk), mul_assoc _ k.adjugate k]
      · filter_upwards [self_mem_nhdsWithin] with M hM
        exact mul_mem (mul_mem (hF.adjugate_mem_centralizerComponent hk) hM) hk
    rw [nhds_subtype_eq_comap_nhdsWithin, Filter.mem_comap]
    refine ⟨f ⁻¹' torusConjugates b φ K, hf (hF.torusConjugates_mem_nhdsWithin hc z), fun M hM => ?_⟩
    obtain ⟨k', hk', z', h⟩ := hM
    refine ⟨k * k', mul_mem hk hk', z', ?_⟩
    rw [Matrix.adjugate_mul_distrib]
    calc k * k' * torusPoint b φ z' * (k'.adjugate * k.adjugate)
        = k * (k' * torusPoint b φ z' * k'.adjugate) * k.adjugate := by simp only [mul_assoc]
      _ = k * (k.adjugate * (M : Matrix n n ℂ) * k) * k.adjugate := by rw [h]
      _ = M := by
        simp only [← mul_assoc, hF.mul_adjugate (hKG hk), one_mul]
        rw [mul_assoc, hF.mul_adjugate (hKG hk), mul_one]
  have h1 : (1 : K) ∈ S := ⟨1, one_mem K, 0, by simp⟩
  have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨1, h1⟩
  exact (huniv ▸ Set.mem_univ (⟨g, hg⟩ : K) : (⟨g, hg⟩ : K) ∈ S)

/-- **The conjugates of the torus fill the group.** -/
theorem exists_conj_torusPoint {g : Matrix n n ℂ} (hg : g ∈ G) :
    ∃ k ∈ G, ∃ z : ι → ℝ, k * torusPoint b φ z * k.adjugate = g := by
  obtain ⟨k, hk, h⟩ := hF.exists_conj_torusPoint_centralizerComponent
    (c := 1) (fun _ => Commute.one_left _) (hF.centralizerComponent_one.symm ▸ hg)
  exact ⟨k, hF.centralizerComponent_le 1 hk, h⟩

/-- Every element of the group is an exponential. -/
theorem exists_exp_eq {g : Matrix n n ℂ} (hg : g ∈ G) :
    ∃ x, τ x = x ∧ exp (φ x) = g := by
  obtain ⟨k, hk, z, rfl⟩ := hF.exists_conj_torusPoint hg
  obtain ⟨e, he, heτ⟩ := hF.exists_adjoint hk
  refine ⟨e ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) • cartanVec b z), ?_, ?_⟩
  · rw [heτ, hF.conj_smul_cartanVec]
  · rw [he, ← torusDir_eq, torusPoint, hF.exp_conj_adjugate hk]

end IsCompactFrame

end LieStrata
