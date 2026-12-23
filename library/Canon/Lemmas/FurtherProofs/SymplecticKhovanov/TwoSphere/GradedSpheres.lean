/-
The graded spheres over the two halves of the unit circle.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Braids
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Nested
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.Spheres

/-!
# Graded spheres over half circles

A path of exact Lagrangian submanifolds of one fibre leads from a graded submanifold to one of the
same class.  So the spheres over the two halves of the unit circle have gradings that come from the
nested matching of two points, and these gradings are known at the two diagonal matrices.

## Main results

* `SeidelSmith.exists_carries_one_of_isExactPath`: paths in one fibre.
* `SeidelSmith.exists_carries_lens`: the graded spheres.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SymplecticKhovanov Topology
open FurtherProofs.SeidelSmith SeidelSmith.Transport
open scoped ContDiff Pointwise

noncomputable section

namespace SeidelSmith

/-- **Paths in one fibre** keep the class of a graded submanifold. -/
theorem exists_carries_one_of_isExactPath {n : ℕ} (hn : 1 ≤ n) (A : GradedSubmanifold n)
    {f : ℝ → Slice n → Slice n}
    (hf : IsExactPath (2 * n) (fun _ => fibre n fun k => (symmetricPoints n k : ℂ)) A.carrier f) :
    ∃ (B : GradedSubmanifold n) (θ : Slice n → ℝ → ℝ), Carries 1 A B ∧
      B.carrier = f 1 '' A.carrier ∧
      IsGradedPath (fibreVolume n) (fun _ => fibre n fun k => (symmetricPoints n k : ℂ)) A.carrier f
        θ ∧ (∀ y ∈ A.carrier, θ y 0 = A.grading y) ∧
      ∀ y ∈ A.carrier, B.grading (f 1 y) = θ y 1 := by
  have ht := strictMono_symmetricPoints n
  have hF : ∀ μ, level (fibreEquation n) μ = fibre n μ := level_fibreEquation hn
  obtain ⟨θ, hθ, h0⟩ := IsExactPath.exists_isGradedPath
    (β := fun _ => fun k => (symmetricPoints n k : ℂ)) (isTameFamily_fibreEquation hn)
    (isVolumeFamily_fibreEquation hn) (fun _ _ => Complex.ofReal_injective.comp ht.injective)
    (by simpa only [hF] using hf) A.isGrading
  simp only [hF] at hθ
  obtain ⟨ρ, hρ, h1⟩ := hf.exists_leftInverse (right_mem_Icc.2 zero_le_one)
  have h2 : AreJoined (fibreVolume n) (fun _ => fibre n fun k => (symmetricPoints n k : ℂ))
      A.carrier A.grading (f 1 '' A.carrier) fun z => θ (ρ z) 1 :=
    ⟨f, θ, hθ, h0, rfl, fun y hy => congrArg (θ · 1) (h1 y hy)⟩
  have hγ := isBraidLoop_one ht (sum_symmetricPoints n)
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ.1 (isConfigurationOf_real ht)
  exact ⟨⟨f 1 '' A.carrier, fun z => θ (ρ z) 1, hf.member (right_mem_Icc.2 zero_le_one),
    h2.isGrading_right, isSpherePower_of_areJoined h2 A.isSpherePower⟩, θ,
    ⟨_, _, p, hγ, hp, _, p, hγ.1.1, hp, .refl p, h2⟩, rfl, hθ, h0,
    fun y hy => congrArg (θ · 1) (h1 y hy)⟩

/-- At the diagonal matrices the motion turns the tangent plane. -/
theorem lensFactor_eq_exp {c : ℝ} (hc : c ^ 2 = 1) (r : ℝ) :
    lensFactor r c = Circle.exp (Real.pi * (-(c * Real.arctan r) / Real.pi)) := by
  have h1 : Real.pi * (-(c * Real.arctan r) / Real.pi) = -(c * Real.arctan r) :=
    mul_div_cancel₀ _ Real.pi_ne_zero
  have hs : √(1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs' : ((√(1 + r ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have h2 : Real.cos (c * Real.arctan r) = 1 / √(1 + r ^ 2) ∧
      Real.sin (c * Real.arctan r) = c * (r / √(1 + r ^ 2)) := by
    rcases mul_self_eq_one_iff.1 ((sq c).symm.trans hc) with rfl | rfl
    · simp [Real.cos_arctan, Real.sin_arctan]
    · simp [Real.cos_arctan, Real.sin_arctan]
  rw [h1, Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h2.1, h2.2, lensFactor]
  push_cast
  rw [← inv_div, inv_inj]
  field_simp

/-- An orthonormal basis of a complex tangent space that is real for the tangent space of an exact
Lagrangian submanifold. -/
theorem exists_orthonormal_tangent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} {Y L : Set E} {f : ℝ → E → E} {y : E}
    (hT : ∃ T : Submodule ℂ E, Module.finrank ℂ T = d ∧ T.restrictScalars ℝ = tangent Y y)
    (h : IsExactPath d (fun _ => Y) L f) (hy : y ∈ L) : ∃ e : Fin d → E, Orthonormal ℂ e ∧
      (Submodule.span ℂ (range e)).restrictScalars ℝ = tangent Y y ∧
      Submodule.span ℝ (range e) = tangent L y := by
  obtain ⟨T, hd, hT⟩ := hT
  have h0 : L ⊆ Y := fun z hz => by
    have := h.mapsTo 0 (left_mem_Icc.2 zero_le_one) hz
    rwa [h.zero z hz] at this
  obtain ⟨e, he, h4, h5⟩ := exists_orthonormal_basis_of_isotropic hd
    ((Submodule.span_mono (tangentConeAt_mono h0)).trans hT.ge)
    (finrank_tangent_of_isSubmanifold h.isSubmanifold hy)
    fun v hv w hw => h.symplecticForm_eq_zero hy hv hw
  exact ⟨e, he, h4 ▸ hT, h5⟩

/-- The tangent planes of the spheres over arcs of circles at the diagonal matrices. -/
theorem tangent_image_lens {f : ℝ → Slice 1 → Slice 1} {y : Slice 1} (h : IsExactPath (2 * 1)
    (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ)) hermitianSphere f)
    (hy : y ∈ hermitianSphere) (h0 : entry 0 1 y = 0) (r : ℝ) {e : Fin (2 * 1) → Slice 1}
    (he : Submodule.span ℝ (range e) = tangent hermitianSphere y) :
    tangent (lens r '' hermitianSphere) y = Submodule.span ℝ (range fun j =>
      (Circle.exp (Real.pi * (-((entry 0 0 y).re * Real.arctan r) / Real.pi)) : ℂ) • e j) := by
  have h1 := (isSubmanifold_image h.isCompact h.isSubmanifold (contDiff_lens.comp
    (contDiff_prodMk_right r)) ((injOn_lens r).mono fun z hz => hz.2) fun z hz v hv hv0 =>
    eq_zero_of_fderiv_lens (mirror_eq_of_mem_tangent (fun z hz => hz.2) hz hv) hv0).2 y hy
  have h2 : tangent (lens r '' hermitianSphere) (lens r y) =
    (tangent hermitianSphere y).map (fderiv ℝ (lens r) y : Slice 1 →ₗ[ℝ] Slice 1) := h1
  rw [lens_eq_self hy h0] at h2
  rw [h2, ← he, Submodule.map_span, ← range_comp]
  congr 2
  funext j
  have h3 := fderiv_lens_of_diagonal hy h0 r
    (he.le (Submodule.subset_span (mem_range_self j)))
  rw [← lensFactor_eq_exp (entry_of_diagonal hy h0).2.2]
  exact h3

/-- The tangent space of the fibre at a point is complex. -/
theorem exists_restrictScalars_eq_tangent {n : ℕ} (hn : 1 ≤ n) {y : Slice n}
    (hy : y ∈ fibre n fun k => (symmetricPoints n k : ℂ)) : ∃ T : Submodule ℂ (Slice n),
      Module.finrank ℂ T = 2 * n ∧
        T.restrictScalars ℝ = tangent (fibre n fun k => (symmetricPoints n k : ℂ)) y := by
  obtain ⟨h1, h2⟩ := mem_tangent_fibre_iff hn
    (Complex.ofReal_injective.comp (strictMono_symmetricPoints n).injective) hy
  exact ⟨_, finrank_ker_fderiv_adjointQuotient h1, SetLike.ext fun v => (h2 v).symm⟩

/-- **The gradings at the diagonal matrices.** -/
theorem grading_lens {θ : Slice 1 → ℝ → ℝ} {r : ℝ} {y : Slice 1}
    (h : IsGradedPath (fibreVolume 1) (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ))
      hermitianSphere (fun s => lens (s * r)) θ) (hy : y ∈ hermitianSphere)
    (h0 : entry 0 1 y = 0) :
    θ y 1 = θ y 0 - 2 * ((entry 0 0 y).re * Real.arctan r) / Real.pi := by
  obtain ⟨e, he, -, h2⟩ := exists_orthonormal_tangent
    (exists_restrictScalars_eq_tangent le_rfl hy.1) h.toIsExactPath hy
  have h3 : ∀ s, lens s y = y := lens_eq_self hy h0
  have h4 : ∀ s ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * θ y s) = Circle.exp (2 * Real.pi *
      (θ y 0 - 2 * ((entry 0 0 y).re * Real.arctan (s * r)) / Real.pi)) := fun s hs => by
    have h5 := h.hasSquaredPhase y hy 0 (left_mem_Icc.2 zero_le_one)
    have h6 := h.hasSquaredPhase y hy s hs
    have h7 : lens (0 * r) '' hermitianSphere = hermitianSphere := by
      rw [zero_mul]
      exact (image_congr fun z hz => lens_zero hz.2).trans (image_id' _)
    simp only [h3, h7] at h5 h6
    rw [← h2] at h5
    rw [tangent_image_lens h.toIsExactPath hy h0 (s * r) h2] at h6
    obtain ⟨m, hm⟩ := phase_rotated he.linearIndependent h5 h6
    refine Circle.exp_eq_exp.2 ⟨m, ?_⟩
    rw [← hm]
    simp
    ring
  have h5 : ContinuousOn (fun s => 2 * Real.pi * θ y s) (Icc 0 1) :=
    continuousOn_const.mul (h.continuousOn.comp (f := fun s => (y, s)) (by fun_prop)
      fun s hs => ⟨hy, hs⟩)
  have h6 := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc h5
    (g₂ := fun s => 2 * Real.pi *
      (θ y 0 - 2 * ((entry 0 0 y).re * Real.arctan (s * r)) / Real.pi))
    (by fun_prop) h4 (left_mem_Icc.2 zero_le_one) (by simp) (right_mem_Icc.2 zero_le_one)
  simpa using mul_left_cancel₀ Real.two_pi_pos.ne' h6

/-- **The graded spheres over arcs of circles** have the class of the nested matching. -/
theorem exists_carries_lens {C : GradedSubmanifold 1} (hC : C.carrier = hermitianSphere) (r : ℝ) :
    ∃ A : GradedSubmanifold 1, Carries 1 C A ∧ A.carrier = lens r '' hermitianSphere ∧
      ∀ y ∈ hermitianSphere, entry 0 1 y = 0 →
        A.grading y = C.grading y - 2 * ((entry 0 0 y).re * Real.arctan r) / Real.pi := by
  have h1 := isExactPath_lens C.isExactPath (fun y hy => (hC.le hy).2) r
  obtain ⟨A, θ, hA, h2, h3, h4, h5⟩ := exists_carries_one_of_isExactPath le_rfl C h1
  rw [one_mul, hC] at h2
  rw [hC] at h3 h4 h5
  refine ⟨A, hA, h2, fun y hy h0 => ?_⟩
  have h6 := h5 y hy
  rw [lens_eq_self hy h0, grading_lens h3 hy h0, h4 y hy] at h6
  exact h6

/-- Planes that are turned by opposite angles of an eighth of a turn have all angles one half. -/
theorem hasMaslovDegree_of_turned {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {Y : Set E} {y : E} {e : Fin d → E} (he : Orthonormal ℂ e)
    (hY : (Submodule.span ℂ (range e)).restrictScalars ℝ = tangent Y y) {a b : Circle}
    (hab : (b : ℂ) = Complex.I * a ∨ (b : ℂ) = -(Complex.I * a)) {a₀ a₁ : ℝ} {k : ℤ}
    (hk : (k : ℝ) = a₁ - a₀ + d / 2) :
    HasMaslovDegree Y y (Submodule.span ℝ (range fun j => (a : ℂ) • e j)) a₀
      (Submodule.span ℝ (range fun j => (b : ℂ) • e j)) a₁ k := by
  have h1 : (Circle.exp (Real.pi * (1 / 2)) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  refine ⟨d, fun j => (a : ℂ) • e j, fun _ => 1 / 2, ?_, ?_, fun _ => by norm_num, rfl, ?_, ?_⟩
  · rw [orthonormal_iff_ite] at he ⊢
    intro i j
    rw [inner_smul_left, inner_smul_right, he, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
      Circle.normSq_coe]
    simp
  · rw [← hY]
    congr 1
    have h2 : (range fun j => (a : ℂ) • e j) = (a : ℂ) • range e := (smul_set_range _ e).symm
    rw [h2, Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.2 a.coe_ne_zero)]
  · change _ = Submodule.span ℝ (range fun j =>
      (Circle.exp (Real.pi * (1 / 2)) : ℂ) • (a : ℂ) • e j)
    rw [h1]
    rcases hab with h | h
    · simp only [h, mul_smul]
    · have h2 : (range fun j => (b : ℂ) • e j) =
          (-1 : ℝ) • range fun j => Complex.I • (a : ℂ) • e j := by
        rw [smul_set_range]
        simp [h, mul_smul]
      rw [h2, Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.2 (by norm_num))]
  · rw [hk]
    simp
    ring

end SeidelSmith
