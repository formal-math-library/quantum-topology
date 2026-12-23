/-
Representations of the integers by quaternions that are not real.
-/
import Canon.Lemmas.Goldman.Representation.CommutingPairs
import Canon.Lemmas.Goldman.Representation.RealLine
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Non-real quaternions up to conjugation

A representation of `ℤ` in `ℍˣ` whose value at the generator is not real has a two-dimensional
sphere as orbit under conjugation.  Its real part and the square of the norm of its imaginary part
are a complete invariant, and this pair is a submersion onto the upper half plane.

## Main results

* `Goldman.NonrealQuaternion.invariants_eq_iff`: equal invariants mean conjugate.
* `Goldman.NonrealQuaternion.mfderiv_invariants_surjective`: the invariants are submersive in any
  injectively immersed open family.
-/

open TopologicalSpace
open Goldman.RealLine
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace Goldman.NonrealQuaternion

/-- The imaginary part as a continuous linear map. -/
def imCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap (E := ℍ[ℝ])
    { toFun := fun q => q.im
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }

/-- The real part as a continuous linear map. -/
def reCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (E := ℍ[ℝ])
    { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp] theorem imCLM_apply (q : ℍ[ℝ]) : imCLM q = q.im := rfl

@[simp] theorem reCLM_apply (q : ℍ[ℝ]) : reCLM q = q.re := rfl

/-- The real part and the squared norm of the imaginary part. -/
def pair (q : ℍ[ℝ]) : ℝ × ℝ := (q.re, ‖q.im‖ ^ 2)

theorem contDiff_pair : ContDiff ℝ ∞ pair :=
  reCLM.contDiff.prodMk (imCLM.contDiff.norm_sq ℝ)

/-- The differential of the pair is onto at a quaternion that is not real. -/
theorem surjective_fderiv_pair {q : ℍ[ℝ]} (hq : q.im ≠ 0) :
    Function.Surjective (fderiv ℝ pair q) := by
  intro ab
  have hd : HasFDerivAt pair
      (reCLM.prod ((2 • innerSL ℝ (imCLM q)).comp imCLM)) q :=
    reCLM.hasFDerivAt.prodMk imCLM.hasFDerivAt.norm_sq
  have hn : (0 : ℝ) < ‖q.im‖ ^ 2 := pow_pos (norm_pos_iff.2 hq) 2
  refine ⟨(ab.1 : ℍ[ℝ]) + (ab.2 / (2 * ‖q.im‖ ^ 2)) • q.im, ?_⟩
  have him : ((ab.1 : ℍ[ℝ]) + (ab.2 / (2 * ‖q.im‖ ^ 2)) • q.im).im =
      (ab.2 / (2 * ‖q.im‖ ^ 2)) • q.im := by ext <;> simp
  rw [hd.fderiv]
  refine Prod.ext (by simp) ?_
  show (2 • innerSL ℝ q.im) ((ab.1 : ℍ[ℝ]) + (ab.2 / (2 * ‖q.im‖ ^ 2)) • q.im).im = ab.2
  rw [him, smul_apply, innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    nsmul_eq_mul]
  field_simp
  norm_num
  ring

/-- Conjugation keeps the real part and the norm of the imaginary part. -/
theorem pair_conj (g a : ℍ[ℝ]ˣ) : pair ((g * a * g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = pair (a : ℍ[ℝ]) := by
  have hn : Quaternion.normSq ((g * a * g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = Quaternion.normSq (a : ℍ[ℝ]) := by
    have hg : Quaternion.normSq (g : ℍ[ℝ]) ≠ 0 :=
      fun h => g.ne_zero (Quaternion.normSq_eq_zero.1 h)
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    field_simp
  have hr : ((g * a * g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]).re = (a : ℍ[ℝ]).re := by
    have hc : ∀ x y : ℍ[ℝ], (x * y).re = (y * x).re := fun x y => by simp; ring
    rw [Units.val_mul, hc, ← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  have hs : ∀ x : ℍ[ℝ], ‖x.im‖ ^ 2 = Quaternion.normSq x - x.re ^ 2 := fun x => by
    rw [pow_two ‖x.im‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      Quaternion.normSq_def']
    simp
    ring
  exact Prod.ext hr (by simp only [pair, hs, hn, hr])

/-- Quaternions with one real part and one norm of imaginary part are conjugate. -/
theorem exists_conj {a b : ℍ[ℝ]} (h : pair a = pair b) :
    ∃ g : ℍ[ℝ]ˣ, (g : ℍ[ℝ]) * a = b * (g : ℍ[ℝ]) := by
  have hre : a.re = b.re := congrArg Prod.fst h
  have hn : a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2 := by
    have h2 : ‖a.im‖ ^ 2 = ‖b.im‖ ^ 2 := congrArg Prod.snd h
    rw [pow_two ‖a.im‖, pow_two ‖b.im‖, ← Quaternion.normSq_eq_norm_mul_self,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.normSq_def'] at h2
    simpa using h2
  suffices ∃ g : ℍ[ℝ], g ≠ 0 ∧ g * a = b * g by
    obtain ⟨g, hg, hga⟩ := this
    exact ⟨Units.mk0 g hg, hga⟩
  by_cases hs : a.im + b.im = 0
  · obtain ⟨hI, hJ, hK⟩ : b.imI = -a.imI ∧ b.imJ = -a.imJ ∧ b.imK = -a.imK := by
      have h1 := congrArg QuaternionAlgebra.imI hs
      have h2 := congrArg QuaternionAlgebra.imJ hs
      have h3 := congrArg QuaternionAlgebra.imK hs
      simp at h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith⟩
    have key : ∀ g : ℍ[ℝ], g ≠ 0 → g.re = 0 →
        g.imI * a.imI + g.imJ * a.imJ + g.imK * a.imK = 0 → ∃ g : ℍ[ℝ], g ≠ 0 ∧ g * a = b * g :=
      fun g hg h0 h1 => ⟨g, hg, by
        ext <;> simp [hre, hI, hJ, hK, h0] <;> linarith [h1]⟩
    by_cases hc : a.imJ = 0 ∧ a.imK = 0
    · exact key (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) (fun h0 => one_ne_zero (congrArg QuaternionAlgebra.imJ h0))
        rfl (by simp only [hc.1]; show (0 : ℝ) * a.imI + 1 * 0 + 0 * a.imK = 0; ring)
    · exact key (⟨0, 0, a.imK, -a.imJ⟩ : ℍ[ℝ])
        (fun h0 => hc ⟨neg_eq_zero.1 (congrArg QuaternionAlgebra.imK h0),
          congrArg QuaternionAlgebra.imJ h0⟩)
        rfl (show (0 : ℝ) * a.imI + a.imK * a.imJ + -a.imJ * a.imK = 0 by ring)
  · refine ⟨a.im + b.im, hs, ?_⟩
    ext <;> simp [hre] <;> linarith [hn]

/-- The representations of `ℤ` with a value at the generator that is not real. -/
def nonreal : Set (Multiplicative ℤ →* ℍ[ℝ]ˣ) := {φ | ((φ gen : ℍ[ℝ]ˣ) : ℍ[ℝ]).im ≠ 0}

/-- The open upper half plane. -/
def halfPlane : Opens (ℝ × ℝ) := ⟨{z | 0 < z.2}, isOpen_lt continuous_const continuous_snd⟩

/-- The invariants of a representation that is not real. -/
def invariants (φ : nonreal) : halfPlane :=
  ⟨pair (φ.1 gen : ℍ[ℝ]ˣ), pow_pos (norm_pos_iff.2 φ.2) 2⟩

/-- The set of these representations is open for pointwise convergence. -/
theorem isOpen_nonreal : IsOpen[pointwise (Multiplicative ℤ) ℍ[ℝ]ˣ] nonreal := by
  let _ := pointwise (Multiplicative ℤ) ℍ[ℝ]ˣ
  exact isOpen_ne_fun (imCLM.continuous.comp (Units.continuous_val.comp
    ((continuous_apply gen).comp continuous_induced_dom))) continuous_const

/-- The set is invariant under conjugation. -/
theorem conj_mem (g : ℍ[ℝ]ˣ) {φ : Multiplicative ℤ →* ℍ[ℝ]ˣ} (h : φ ∈ nonreal) :
    (MulAut.conj g).toMonoidHom.comp φ ∈ nonreal := by
  intro h0
  have h1 : ‖((g * φ gen * g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]).im‖ ^ 2 = ‖((φ gen : ℍ[ℝ]ˣ) : ℍ[ℝ]).im‖ ^ 2 :=
    congrArg Prod.snd (pair_conj g (φ gen))
  rw [show ((g * φ gen * g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]).im = 0 from h0] at h1
  exact h (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h1.symm.trans (by simp))))

/-- The invariants take every value. -/
theorem surjective_invariants : Function.Surjective invariants := by
  rintro ⟨⟨s, r⟩, hr⟩
  have hr' : (0 : ℝ) < r := hr
  obtain ⟨q, hqr, hqI, hqJ, hqK⟩ : ∃ q : ℍ[ℝ],
      q.re = s ∧ q.imI = Real.sqrt r ∧ q.imJ = 0 ∧ q.imK = 0 :=
    ⟨(⟨s, Real.sqrt r, 0, 0⟩ : ℍ[ℝ]), rfl, rfl, rfl, rfl⟩
  have hpos : q.imI ≠ 0 := hqI ▸ (Real.sqrt_pos.2 hr').ne'
  have hne : q ≠ 0 := fun h => hpos (by rw [h]; rfl)
  refine ⟨⟨ofGen (Units.mk0 q hne), fun h => ?_⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [ofGen_gen, Units.val_mk0] at h
    exact hpos (congrArg QuaternionAlgebra.imI h)
  · simp only [invariants, pair, ofGen_gen, Units.val_mk0, hqr]
  · simp only [invariants, pair, ofGen_gen, Units.val_mk0]
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [hqI, hqJ, hqK, Real.sq_sqrt hr'.le]

/-- The fibres of the invariants are the conjugacy classes. -/
theorem invariants_eq_iff (φ φ' : nonreal) :
    invariants φ = invariants φ' ↔ ∃ g, (MulAut.conj g).toMonoidHom.comp φ.1 = φ'.1 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_conj (congrArg Subtype.val h)
    refine ⟨g, (ofGen_apply_gen _).symm.trans ((congrArg ofGen ?_).trans (ofGen_apply_gen φ'.1))⟩
    show g * φ.1 gen * g⁻¹ = φ'.1 gen
    exact mul_inv_eq_of_eq_mul (Units.ext hg)
  · rintro ⟨g, hg⟩
    refine Subtype.ext ?_
    show pair _ = pair ((φ'.1 gen : ℍ[ℝ]ˣ) : ℍ[ℝ])
    rw [← hg]
    exact (pair_conj g (φ.1 gen)).symm

variable {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))}

/-- The value at the generator in a family, extended by `0`. -/
def value (ψ : V → (Multiplicative ℤ →* ℍ[ℝ]ˣ)) : EuclideanSpace ℝ (Fin n) → ℍ[ℝ] :=
  Function.extend Subtype.val (fun x => ((ψ x gen : ℍ[ℝ]ˣ) : ℍ[ℝ])) 0

theorem value_coe (ψ : V → (Multiplicative ℤ →* ℍ[ℝ]ˣ)) (x : V) :
    value ψ x = ((ψ x gen : ℍ[ℝ]ˣ) : ℍ[ℝ]) :=
  Subtype.val_injective.extend_apply _ _ x

variable {ψ : V → (Multiplicative ℤ →* ℍ[ℝ]ˣ)}
  (hs : ∀ γ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ψ x γ)

include hs in
theorem contDiffAt_value (x : V) : ContDiffAt ℝ ∞ (value ψ) x.1 := by
  refine contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 ?_)
  rw [show (fun y : V => value ψ y.1) = Units.val ∘ fun y : V => ψ y gen from
    funext (value_coe ψ)]
  exact (Units.contMDiff_val.comp (hs gen)).contMDiffAt

include hs in
/-- A vector killed by the differential of the value at the generator is killed by the differential
of every value. -/
theorem mfderiv_eq_zero_of_value (x : V) {v : EuclideanSpace ℝ (Fin n)}
    (hv : fderiv ℝ (value ψ) x.1 v = 0) (γ : Multiplicative ℤ) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℍ[ℝ]) (fun y => ψ y γ) x v = 0 := by
  have hg : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℍ[ℝ]) (fun y => ψ y gen) x v = 0 := by
    have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℍ[ℝ])) x (g := (Units.val : ℍ[ℝ]ˣ → ℍ[ℝ]))
      (f := fun y : V => ψ y gen) (Units.contMDiff_val.mdifferentiable one_ne_zero _)
      ((hs gen).mdifferentiable (by simp) x) v
    have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I'' := 𝓘(ℝ, ℍ[ℝ])) x
      (g := value ψ) (f := (Subtype.val : V → _))
      ((contDiffAt_value hs x).differentiableAt (by simp)).mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv,
      show value ψ ∘ (Subtype.val : V → _) = Units.val ∘ fun y : V => ψ y gen from
        funext (value_coe ψ), h1] at h2
    exact (CommutingPairs.mfderiv_val_apply (R := ℍ[ℝ]) (ψ x gen) _).symm.trans (h2.trans hv)
  have hk : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞ fun a : ℍ[ℝ]ˣ => a ^ γ.toAdd := by
    rcases γ.toAdd with m | m
    · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact contMDiff_pow m
    · simp only [zpow_negSucc]; exact (contMDiff_pow (m + 1)).inv
  rw [show (fun y => ψ y γ) = (fun a : ℍ[ℝ]ˣ => a ^ γ.toAdd) ∘ fun y => ψ y gen from funext fun y =>
    (DFunLike.congr_fun (ofGen_apply_gen (ψ y)) γ).symm.trans (by simp [ofGen])]
  refine (mfderiv_comp_apply x (hk.mdifferentiable (by simp) _)
    ((hs gen).mdifferentiable (by simp) x) v).trans ?_
  rw [hg]
  exact map_zero _

variable (he : @Topology.IsEmbedding _ _ _ (pointwise (Multiplicative ℤ) ℍ[ℝ]ˣ) ψ)
  (ho : IsOpen[pointwise (Multiplicative ℤ) ℍ[ℝ]ˣ] (Set.range ψ))
  (hi : ∀ (x : V) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x),
    (∀ γ, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℍ[ℝ]) (fun y => ψ y γ) x v = 0) → v = 0)

include hs he ho hi in
/-- In an injectively immersed open family the value at the generator moves in every direction. -/
theorem surjective_fderiv_value (x : V) : Function.Surjective (fderiv ℝ (value ψ) x.1) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℍ[ℝ] := fderiv ℝ (value ψ) x.1
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv =>
    hi x v (mfderiv_eq_zero_of_value hs x hv)
  have hn : 4 ≤ n := by
    by_contra hlt
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen x.1 x.2
    have hopen : IsOpen (value ψ '' Metric.ball x.1 ε) := by
      let _ := pointwise (Multiplicative ℤ) ℍ[ℝ]ˣ
      let P : Set (Multiplicative ℤ →* ℍ[ℝ]ˣ) := ψ '' (Subtype.val ⁻¹' Metric.ball x.1 ε)
      have hP : IsOpen P := (he.toIsInducing.isOpenMap ho) _
        (Metric.isOpen_ball.preimage continuous_subtype_val)
      have hev : IsOpenMap fun φ : Multiplicative ℤ →* ℍ[ℝ]ˣ => ((φ gen : ℍ[ℝ]ˣ) : ℍ[ℝ]) := by
        have hc : Continuous fun a : ℍ[ℝ]ˣ => ofGen a :=
          continuous_induced_rng.2 (continuous_pi fun γ => by
            simp only [Function.comp_apply, ofGen, zpowersHom_apply]
            exact continuous_zpow _)
        exact Units.isOpenEmbedding_val.isOpenMap.comp ((Homeomorph.mk
          ⟨fun φ : Multiplicative ℤ →* ℍ[ℝ]ˣ => φ gen, fun a => ofGen a, ofGen_apply_gen,
            ofGen_gen⟩ ((continuous_apply gen).comp continuous_induced_dom) hc).isOpenMap)
      convert hev P hP using 1
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨ψ ⟨z, hball hz⟩, ⟨⟨z, hball hz⟩, hz, rfl⟩, (value_coe ψ ⟨z, hball hz⟩).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z.1, hz, value_coe ψ z⟩
    have hd : Dense (value ψ '' Metric.ball x.1 ε)ᶜ :=
      ContDiffOn.dense_compl_image_of_dimH_lt_finrank
        (fun z hz => ((contDiffAt_value hs ⟨z, hball hz⟩).of_le (by simp)).contDiffWithinAt)
        (convex_ball _ _) subset_rfl (by
          refine lt_of_le_of_lt ((dimH_mono (Set.subset_univ _)).trans
            (Real.dimH_univ_eq_finrank (EuclideanSpace ℝ (Fin n))).le) ?_
          rw [Nat.cast_lt, finrank_euclideanSpace_fin, Quaternion.finrank_eq_four]
          omega)
    obtain ⟨q, hq, hq'⟩ :=
      hd.inter_open_nonempty _ hopen ⟨_, x.1, Metric.mem_ball_self hε, rfl⟩
    exact hq' hq
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_euclideanSpace_fin, Quaternion.finrank_eq_four] at hle
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_euclideanSpace_fin, Quaternion.finrank_eq_four]; omega)).1 hinj

variable (hU : ∀ x, ψ x ∈ nonreal)

include hs hU in
/-- The invariants are smooth in a smooth family. -/
theorem contMDiff_invariants :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun x => invariants ⟨ψ x, hU x⟩ := fun x =>
  (ContMDiffAt.subtypeVal_comp_iff halfPlane (fun x => invariants ⟨ψ x, hU x⟩) x).1
    (contDiff_pair.contMDiff.comp (Units.contMDiff_val.comp (hs gen))).contMDiffAt

include hs he ho hi hU in
/-- The invariants are submersive in an injectively immersed open family. -/
theorem mfderiv_invariants_surjective (x : V) :
    Function.Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × ℝ)
      (fun x => invariants ⟨ψ x, hU x⟩) x) := by
  intro w
  obtain ⟨q, hq⟩ := surjective_fderiv_pair (hU x) (@id (ℝ × ℝ) w)
  obtain ⟨v, hv⟩ := surjective_fderiv_value hs he ho hi x q
  refine ⟨v, ?_⟩
  have hval : DifferentiableAt ℝ (value ψ) x.1 :=
    (contDiffAt_value hs x).differentiableAt (by simp)
  have hpair : DifferentiableAt ℝ pair (value ψ x.1) :=
    (contDiff_pair.differentiable (by simp)) _
  have h1 := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I'' := 𝓘(ℝ, ℝ × ℝ)) x
    (g := pair ∘ value ψ) (f := (Subtype.val : V → _)) (hpair.comp _ hval).mdifferentiableAt
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
  have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, ℝ × ℝ)) x
    (g := (Subtype.val : halfPlane → _)) (f := fun x => invariants ⟨ψ x, hU x⟩)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_invariants hs hU).mdifferentiable (by simp) x) v
  rw [show (Subtype.val : halfPlane → _) ∘ (fun x => invariants ⟨ψ x, hU x⟩) =
      (pair ∘ value ψ) ∘ (Subtype.val : V → _) from
      funext fun y => congrArg pair (value_coe ψ y).symm,
    h1, Manifold.mfderiv_opens_subtype_val, Manifold.mfderiv_opens_subtype_val,
    mfderiv_eq_fderiv, fderiv_comp _ hpair hval] at h2
  refine Eq.trans ?_ hq
  rw [← hv, ← value_coe ψ x]
  exact h2.symm

end Goldman.NonrealQuaternion

end
