/-
The orthogonal projection of forms to the covariant derivatives of imaginary sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LocalJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test

/-!
# Projection to the covariant derivatives

Let each covariant derivative `∇_A φ` of a test section be that of a test section which it bounds in
`L²`.  Then the closure of these derivatives consists of covariant derivatives of square integrable
sections of local class `L²_1`.  So a square integrable form `b` is the sum of a covariant
derivative and a form which is orthogonal to all covariant derivatives.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsCovariantJet F A η ζ`: the covariant derivative
  of `η` is `ζ`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_covariantProjection`: the decomposition.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Let each value of a linear relation between Hilbert spaces be that of an argument which it
bounds.  Then so is each limit of values, for the closure of the relation. -/
private theorem exists_mem_closure {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : Submodule ℝ (X × Y)} {C : ℝ≥0} (hG : ∀ p ∈ G, ∃ x, (x, p.2) ∈ G ∧ ‖x‖ ≤ C * ‖p.2‖) {y : Y}
    (hy : y ∈ closure (Prod.snd '' (G : Set (X × Y)))) :
    ∃ x, (x, y) ∈ closure (G : Set (X × Y)) ∧ ‖x‖ ≤ C * ‖y‖ := by
  have hGc := G.isClosed_topologicalClosure
  let N : Submodule ℝ X := G.topologicalClosure.comap (ContinuousLinearMap.inl ℝ X Y).toLinearMap
  have : CompleteSpace N :=
    (hGc.preimage (ContinuousLinearMap.inl ℝ X Y).continuous).completeSpace_coe
  set P := Nᗮ.starProjection
  have hP {q : X × Y} (hq : q ∈ G.topologicalClosure) : ‖P q.1‖ ≤ C * ‖q.2‖ := by
    refine closure_minimal (t := {q : X × Y | ‖P q.1‖ ≤ C * ‖q.2‖}) (fun p hp => ?_)
      (isClosed_le (by fun_prop) (by fun_prop)) hq
    obtain ⟨x, hx, hxp⟩ := hG p hp
    have h : P p.1 = P x := by
      rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
      refine N.le_orthogonal_orthogonal (G.le_topologicalClosure ?_)
      have h := G.sub_mem hp hx
      rwa [Prod.mk_sub_mk, sub_self] at h
    exact (congrArg norm h).trans_le ((Nᗮ.norm_starProjection_apply_le x).trans hxp)
  let A : Submodule ℝ (X × Y) := G.topologicalClosure ⊓ Nᗮ.comap (LinearMap.fst ℝ X Y)
  have : CompleteSpace A :=
    (hGc.inter (N.isClosed_orthogonal.preimage continuous_fst)).completeSpace_coe
  have hA : ∀ q ∈ A, ‖q.1‖ ≤ C * ‖q.2‖ := fun q hq => by
    have h := hP hq.1
    rwa [Submodule.starProjection_eq_self_iff.2 hq.2] at h
  let f : A →L[ℝ] Y := (ContinuousLinearMap.snd ℝ X Y).comp A.subtypeL
  have hf : AntilipschitzWith (max 1 C) f := f.antilipschitz_of_bound fun q => by
    refine max_le ((hA q q.2).trans ?_) (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hG' : Prod.snd '' (G : Set (X × Y)) ⊆ range f := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨(P p.1, p.2), ?_, Nᗮ.starProjection_apply_mem p.1⟩, rfl⟩
    have h0 : (N.starProjection p.1, (0 : Y)) ∈ G.topologicalClosure := N.starProjection_apply_mem _
    have h := G.topologicalClosure.sub_mem (G.le_topologicalClosure hp) h0
    rwa [← Prod.mk.eta (p := p), Prod.mk_sub_mk, sub_zero, ← N.starProjection_orthogonal_val] at h
  obtain ⟨q, rfl⟩ := closure_minimal hG' (hf.isClosed_range f.uniformContinuous) hy
  exact ⟨_, q.2.1, hA _ q.2⟩

/-- The forms with imaginary values are closed. -/
theorem isClosed_re_eq_zero (n : ℕ) :
    IsClosed {a : PiLp 2 fun _ : Fin n => ℍ[ℝ] | ∀ i, (a i).re = 0} := by
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (Quaternion.continuous_re.comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i).continuous) continuous_const

theorem im_eq_self {p : ℍ[ℝ]} (hp : p.re = 0) : p.im = p := by
  ext <;> simp [hp]

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}

/-- The square integrable imaginary section `η` has the square integrable covariant derivative `ζ`,
and both are limits of test sections and their derivatives. -/
structure IsCovariantJet (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (η : M → ℍ[ℝ]) (ζ : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop where
  re_eq_zero (x : M) : (η x).re = 0
  re_deriv_eq_zero (x : M) (i : Fin n) : (ζ x i).re = 0
  exists_seq : ∃ φ : ℕ → M → ℍ[ℝ], (∀ k, F.IsTest (φ k)) ∧ ConvergesInMean 2 T.volume φ η ∧
    ConvergesInMean 2 T.volume (fun k => F.covForm A (φ k)) ζ

variable {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {η : M → ℍ[ℝ]}
  {ζ b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {C : ℝ≥0}

namespace IsCovariantJet

variable (h : F.IsCovariantJet A η ζ)
include h

theorem memLp : MemLp η 2 T.volume := by
  obtain ⟨φ, -, h1, -⟩ := h.exists_seq
  exact h1.2.1

theorem memLp_deriv : MemLp ζ 2 T.volume := by
  obtain ⟨φ, -, -, h2⟩ := h.exists_seq
  exact h2.2.1

/-- The section is of local class `L²_1`. -/
theorem isLocalJet (hA : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K)) :
    F.IsLocalJet η fun x => WithLp.toLp 2 fun i => ζ x i - ⁅A x i, η x⁆ := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.exists_seq
  refine ⟨φ, fun k => (hφ k).isSmooth, h1.convergesLocally, fun i K hK => ?_⟩
  have h3 := convergesInMean_top_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ] -
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip) ((hA K hK).eval_piLp i) (h1.convergesLocally K hK)
  refine (((h2.convergesLocally K hK).clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i)).add
    (h3.clm (-ContinuousLinearMap.id ℝ ℍ[ℝ]))).congr (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => (sub_eq_add_neg _ _).symm)
  show F.deriv i (φ k) x + ⁅A x i, φ k x⁆ + -⁅A x i, φ k x⁆ = F.deriv i (φ k) x
  rw [add_neg_cancel_right]

end IsCovariantJet

variable [BoundarylessManifold I M] [T2Space M]

/-- **The orthogonal projection to the covariant derivatives.** -/
theorem exists_covariantProjection
    (hA : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K)) (hC : F.HasPrimitives A C)
    (hb : MemLp b 2 T.volume) : ∃ η ζ, F.IsCovariantJet A η ζ ∧
      eLpNorm η 2 T.volume ≤ C * eLpNorm ζ 2 T.volume ∧
      (∀ φ, F.IsTest φ → ∫ x, ⟪b x - ζ x, F.covForm A φ x⟫ ∂T.volume = 0) ∧
      eLpNorm b 2 T.volume ^ 2 =
        eLpNorm (fun x => b x - ζ x) 2 T.volume ^ 2 + eLpNorm ζ 2 T.volume ^ 2 := by
  set μ := T.volume
  -- the test sections with their covariant derivatives
  let G : Submodule ℝ (Lp ℍ[ℝ] 2 μ × Lp (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2 μ) :=
    { carrier := {p | ∃ φ, F.IsTest φ ∧ p.1 =ᵐ[μ] φ ∧ p.2 =ᵐ[μ] F.covForm A φ}
      add_mem' := by
        rintro p q ⟨φ, hφ, h1, h2⟩ ⟨ψ, hψ, h3, h4⟩
        refine ⟨φ + ψ, hφ.add hψ, (Lp.coeFn_add _ _).trans (h1.add h3), ?_⟩
        rw [covForm_add A hφ.isSmooth hψ.isSmooth]
        exact (Lp.coeFn_add _ _).trans (h2.add h4)
      zero_mem' := ⟨0, isTest_zero, Lp.coeFn_zero _ 2 μ, by
        have h := F.covForm_smul (T := T) A isTest_zero.isSmooth 0
        rw [zero_smul, zero_smul] at h
        exact h ▸ Lp.coeFn_zero _ 2 μ⟩
      smul_mem' := by
        rintro c p ⟨φ, hφ, h1, h2⟩
        refine ⟨c • φ, hφ.smul c, (Lp.coeFn_smul c _).trans (h1.const_smul c), ?_⟩
        rw [covForm_smul A hφ.isSmooth c]
        exact (Lp.coeFn_smul c _).trans (h2.const_smul c) }
  have hG {φ : M → ℍ[ℝ]} (hφ : F.IsTest φ) :
      ((hφ.memLp 2).toLp φ, (hφ.memLp_covForm hA 2).toLp (F.covForm A φ)) ∈ G :=
    ⟨φ, hφ, (hφ.memLp 2).coeFn_toLp, (hφ.memLp_covForm hA 2).coeFn_toLp⟩
  let S := G.map (LinearMap.snd ℝ _ _)
  have hZ : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  set z := S.topologicalClosure.starProjection (hb.toLp b)
  have hz : z ∈ S.topologicalClosure := S.topologicalClosure.starProjection_apply_mem _
  obtain ⟨h, hh, hhz⟩ := exists_mem_closure (C := C) (G := G) (fun p ⟨φ, hφ, h1, h2⟩ => by
    obtain ⟨ψ, hψ, h3, h4⟩ := hC φ hφ
    refine ⟨(hψ.memLp 2).toLp ψ, ⟨ψ, hψ, (hψ.memLp 2).coeFn_toLp, h3 ▸ h2⟩, ?_⟩
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_ae h2, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (hφ.memLp_covForm hA 2).eLpNorm_ne_top) h4) hz
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 hh
  choose φ hφ hφ1 hφ2 using hp
  have c1 : ConvergesInMean 2 μ φ h := ⟨fun k => (hφ k).memLp 2, Lp.memLp h,
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim.fst_nhds).congr fun k =>
      eLpNorm_congr_ae ((hφ1 k).sub (ae_eq_refl _))⟩
  have c2 : ConvergesInMean 2 μ (fun k => F.covForm A (φ k)) z :=
    ⟨fun k => (hφ k).memLp_covForm hA 2, Lp.memLp z,
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim.snd_nhds).congr fun k =>
        eLpNorm_congr_ae ((hφ2 k).sub (ae_eq_refl _))⟩
  -- imaginary representatives
  have hη : h =ᵐ[μ] fun x => (h x).im := by
    filter_upwards [ae_mem_of_convergesInMean two_ne_zero c1
      (isClosed_eq Quaternion.continuous_re continuous_const) fun k x => (hφ k).re_eq_zero x]
      with x hx
    exact (im_eq_self hx).symm
  have hζ : z =ᵐ[μ] fun x => WithLp.toLp 2 fun i => (z x i).im := by
    filter_upwards [ae_mem_of_convergesInMean two_ne_zero c2 (isClosed_re_eq_zero n) fun k x i =>
      re_covForm A ((hφ k).isSmooth.isDiffAt x) (hφ k).re_eq_zero i] with x hx
    ext i : 1
    exact (im_eq_self (hx i)).symm
  have hofReal : ∀ {V : Type} [NormedAddCommGroup V] {G : Lp V 2 μ} {G' : M → V}, G =ᵐ[μ] G' →
      eLpNorm G' 2 μ = ENNReal.ofReal ‖G‖ := fun {V _ G G'} hG => by
    rw [← eLpNorm_congr_ae hG, ofReal_norm, Lp.enorm_def]
  refine ⟨_, _, ⟨fun x => Quaternion.re_im _, fun x i => Quaternion.re_im _, φ, hφ,
    c1.congr (fun _ => ae_eq_refl _) hη, c2.congr (fun _ => ae_eq_refl _) hζ⟩, ?_,
    fun ψ hψ => ?_, ?_⟩
  · rw [hofReal hη, hofReal hζ, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hhz
  · have h1 := (Submodule.mem_orthogonal' _ _).1
      (S.topologicalClosure.sub_starProjection_mem_orthogonal (hb.toLp b))
        ((hψ.memLp_covForm hA 2).toLp _)
      (S.le_topologicalClosure ⟨_, hG hψ, rfl⟩)
    rw [← h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hb.toLp b) z, hb.coeFn_toLp, hζ,
      (hψ.memLp_covForm hA 2).coeFn_toLp] with x h2 h3 h4 h5
    rw [h2, Pi.sub_apply, h3, ← h4, h5]
  · have h1 := (Submodule.mem_orthogonal' _ _).1
      (S.topologicalClosure.sub_starProjection_mem_orthogonal (hb.toLp b)) z hz
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
    have h3 : (hb.toLp b - z : Lp (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2 μ) =ᵐ[μ] fun x => b x -
        WithLp.toLp 2 fun i => (z x i).im := by
      filter_upwards [Lp.coeFn_sub (hb.toLp b) z, hb.coeFn_toLp, hζ] with x h4 h5 h6
      rw [h4, Pi.sub_apply, h5, ← h6]
    rw [sub_add_cancel] at h2
    rw [hofReal hb.coeFn_toLp, hofReal h3, hofReal hζ, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), sq, sq, sq, h2]

end QuaternionBundle

end FurtherProofs.InstantonKnot
