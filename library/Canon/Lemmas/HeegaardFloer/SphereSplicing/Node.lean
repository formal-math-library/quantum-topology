/-
Representatives to which a sphere can be attached.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FoldFamily
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.HeegaardFloer.SphereSplicing.ComplexFrame
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Splice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Representatives with a node

A sphere can be attached to a representative at a point near which its map is constant, its frame
is complex and its operator has no term of order zero.  A representative whose frame has the
orientation of the almost complex structure is deformed into such a one inside a small disc about
the point, through a continuous family of representatives over the same class: the disc is
contracted to the point, and the frame there is turned along a path of invertible maps to one in
which the structures are `i`.  A frame with the other orientation is first composed with the
conjugation of one coordinate.

## Main results

* `HeegaardFloer.SphereSplicing.isContinuousFamily_of_disc`: deformations inside a disc.
* `HeegaardFloer.SphereSplicing.exists_family_isNode`: the deformation.
* `HeegaardFloer.SphereSplicing.exists_isNode`: every class with a representative has one with a
  node at a given point.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ}

/-- An endomorphism of positive determinant is the end of a smooth path of invertible ones that
starts at the identity. -/
theorem exists_path_of_det_pos {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hC : 0 < C.det) :
    ∃ γ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ γ ∧ γ 0 = 1 ∧ γ 1 = C ∧
      ∀ t, IsUnit (γ t) := by
  let b := Module.finBasis ℝ (Fin d → ℂ)
  let e := (Matrix.toLinAlgEquiv b).trans (Module.End.toContinuousLinearMap (𝕜 := ℝ) (Fin d → ℂ))
  have hdet : (LinearMap.toMatrix b b (C : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))).det = C.det :=
    LinearMap.det_toMatrix b _
  obtain ⟨P, hP, hP0, hP1, hPd⟩ := exists_smoothPath_of_det_pos (hdet.symm ▸ hC)
  refine ⟨fun t => e (P t), ?_, ?_, ?_, fun t => ?_⟩
  · have h : (fun t => e (P t)) = fun t => ∑ i, ∑ j, P t i j • e (Matrix.single i j 1) := by
      funext t
      conv_lhs => rw [Matrix.matrix_eq_sum_single (P t)]
      simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h]
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hP i j).smul contDiff_const
  · simp only [hP0, map_one]
  · simp only [hP1]
    refine ContinuousLinearMap.ext fun v => ?_
    exact DFunLike.congr_fun (Matrix.toLin_toMatrix b b (C : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))) v
  · exact ((Matrix.isUnit_iff_isUnit_det _).2 (hPd t).isUnit).map e

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r : StripRep d X}

/-- A representative lies over one class only. -/
theorem eq_of_isOver {φ' : WhitneyClass Tα Tβ x y} (h : r.IsOver φ) (h' : r.IsOver φ') :
    φ = φ' := by
  obtain ⟨u, hu, rfl, hum, -⟩ := exists_disc_of_isOver h
  obtain ⟨v, hv, rfl, hvm, -⟩ := exists_disc_of_isOver h'
  obtain rfl : u = v := GLUB.eq_of_stripForm_eq hu hv fun p hp =>
    (hum p hp).symm.trans (hvm p hp)
  rfl

/-- **Deformations inside a disc.**  A family of representatives that starts at one over a class,
is smooth in all variables and does not change outside a disc in the interior of the strip is
continuous, and all its members lie over the class. -/
theorem isContinuousFamily_of_disc (hr : r.IsOver φ) {R : ℝ → StripRep d X} (h0 : R 0 = r)
    {c : ℝ × ℝ} {ρ : ℝ} (hdisc : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hinv : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip,
      ((R τ).frame q).comp ((R τ).coframe q) = ContinuousLinearMap.id ℝ _ ∧
        ((R τ).coframe q).comp ((R τ).frame q) = ContinuousLinearMap.id ℝ _)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨(R a.1).map a.2.1, (R a.1).frame a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (Icc 0 1 ×ˢ (strip ×ˢ univ)))
    (hpot : ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℝ) => (R a.1).potential a.2) (Icc 0 1 ×ˢ strip))
    (hoff : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip, ρ ≤ StripRep.distFrom c q →
      (R τ).map q = r.map q ∧ (R τ).frame q = r.frame q ∧ (R τ).potential q = r.potential q) :
    StripRep.IsContinuousFamily R x y ∧ ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsOver φ := by
  have hlate : ∀ (σ : ℤˣ), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip,
      |c.2| + |ρ| ≤ ((σ : ℤ) : ℝ) * q.2 → (R τ).map q = r.map q ∧ (R τ).frame q = r.frame q ∧
        (R τ).potential q = r.potential q := by
    intro σ τ hτ q hqs hq
    have h1 := Complex.abs_im_le_norm (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c)
    have h2 : ((σ : ℤ) : ℝ) * q.2 ≤ |q.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    have h3 : |q.2 - c.2| ≤ StripRep.distFrom c q := by simpa [StripRep.distFrom] using h1
    exact hoff τ hτ q hqs (by linarith [abs_sub_abs_le_abs_sub q.2 c.2, le_abs_self ρ])
  have hfam : StripRep.IsContinuousFamily R x y := ⟨hsm.continuousOn, hpot.continuousOn,
    hasUniformEnd_of_eq_late hr hr.2.2.2.2.2.1 (hlate (-1)),
    hasUniformEnd_of_eq_late hr hr.2.2.2.2.2.2 (hlate 1)⟩
  have hxy := mem_inter_of_isOver hr
  have hedge : ∀ (s t : ℝ), (s = 0 ∨ s = 1) → ∀ τ ∈ Icc (0 : ℝ) 1,
      (R τ).map (s, t) = r.map (s, t) ∧ (R τ).frame (s, t) = r.frame (s, t) := by
    intro s t hs τ hτ
    have hst : (s, t) ∈ strip := ⟨by rcases hs with rfl | rfl <;> norm_num, mem_univ _⟩
    have h := hoff τ hτ (s, t) hst (le_of_not_ge fun h => by
      have h1 := (hdisc _ h).1
      rcases hs with rfl | rfl <;> norm_num at h1)
    exact ⟨h.1, h.2.1⟩
  have hsome : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ φ' : WhitneyClass Tα Tβ x y, (R τ).IsOver φ' := by
    intro τ hτ
    refine exists_isOver_of_ends (hinv τ hτ)
      (hsm.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (τ, a))
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun a ha => ⟨hτ, ha⟩)
      (hpot.comp (f := fun a : ℝ × ℝ => (τ, a)) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun a ha => ⟨hτ, ha⟩) (fun t => ?_)
      (hasEnd_of_eq_late hr hr.2.2.2.2.2.1 (hlate (-1) τ hτ))
      (hasEnd_of_eq_late hr hr.2.2.2.2.2.2 (hlate 1 τ hτ)) hxy.1 hxy.2
    rw [(hedge 1 t (Or.inr rfl) τ hτ).1, (hedge 1 t (Or.inr rfl) τ hτ).2,
      (hedge 0 t (Or.inl rfl) τ hτ).1, (hedge 0 t (Or.inl rfl) τ hτ).2]
    exact hr.2.2.2.2.1 t
  obtain ⟨φ', hφ'⟩ := exists_isOver_family hsome hfam
  obtain rfl : φ = φ' := eq_of_isOver hr (h0 ▸ hφ' 0 (left_mem_Icc.2 zero_le_one))
  exact ⟨hfam, hφ'⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The distance from the centre is multiplied by a dilation. -/
theorem distFrom_add_smul (c q : ℝ × ℝ) (t : ℝ) :
    StripRep.distFrom c (c + t • (q - c)) = |t| * StripRep.distFrom c q := by
  have h : Complex.equivRealProdCLM.symm (c + t • (q - c)) - Complex.equivRealProdCLM.symm c =
      t • (Complex.equivRealProdCLM.symm q - Complex.equivRealProdCLM.symm c) := by
    rw [map_add, map_smul, map_sub, add_sub_cancel_left]
  exact (congrArg norm h).trans (norm_smul t _)

/-- The almost complex structures at the point `c`, read in the frame there, are conjugate to `i`
by a smooth field with a given value at `c`. -/
theorem exists_complexFrame_at {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdisc : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    {C₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hC₀ : IsUnit C₀)
    (hJC₀ : ∀ w, r.coframe c (J c.1 (r.map c) (r.frame c (C₀ w))) = C₀ (Complex.I • w)) :
    ∃ C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContDiffOn ℝ ∞ C {q | StripRep.distFrom c q ≤ ρ} ∧ C c = C₀ ∧
      ∀ q, StripRep.distFrom c q ≤ ρ → IsUnit (C q) ∧
        ∀ w, r.coframe c (J q.1 (r.map c) (r.frame c (C q w))) = C q (Complex.I • w) := by
  have hc : StripRep.distFrom c c ≤ ρ := by simpa [StripRep.distFrom] using hρ
  have hs : ∀ q, StripRep.distFrom c q ≤ ρ → q.1 ∈ Icc (0 : ℝ) 1 := fun q hq =>
    Ioo_subset_Icc_self (hdisc q hq).1
  obtain ⟨hfc, hcf⟩ := hr.2.1 c ⟨hs c hc, mem_univ _⟩
  set z := r.map c
  set A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    (r.coframe c * GLUB.flatPath J q.1 z) * r.frame c
  have hA : ContDiffOn ℝ ∞ A {q | StripRep.distFrom c q ≤ ρ} := by
    refine (contDiffOn_const.clm_comp ?_).clm_comp contDiffOn_const
    refine (((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2 z).comp
      (f := fun q : ℝ × ℝ => (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z z))
      (contDiff_fst.prodMk contDiff_const).contDiffOn fun q hq =>
        ⟨hs q hq, mem_extChartAt_target z⟩).congr fun q _ => ?_
    exact (PathCoefficients.coefficients_self J q.1 z).symm
  have hA2 : ∀ q, StripRep.distFrom c q ≤ ρ → A q * A q = -1 := fun q hq => by
    set P := GLUB.flatPath J q.1 z with hP
    have hPP : P * P = -1 := ContinuousLinearMap.ext fun v => hJ.1 q.1 (hs q hq) z v
    have h : A q * A q = r.coframe c * P * (r.frame c * r.coframe c) * P * r.frame c := by
      simp only [A, mul_assoc, hP]
    rw [h, show r.frame c * r.coframe c = 1 from hfc, mul_one, mul_assoc (r.coframe c), hPP]
    refine ContinuousLinearMap.ext fun v => ?_
    show r.coframe c (-r.frame c v) = -v
    rw [map_neg]
    exact congrArg Neg.neg (DFunLike.congr_fun hcf v)
  obtain ⟨C, hC, hCq⟩ := exists_complexFrame hρ hA hA2
  have h0 : A c * C₀ = C₀ * Gauge.mulI d := ContinuousLinearMap.ext fun w => hJC₀ w
  have hcomm : Commute (Ring.inverse (C c) * C₀) (Gauge.mulI d) := by
    have h1 : Ring.inverse (C c) * A c = Gauge.mulI d * Ring.inverse (C c) := by
      obtain ⟨hu, he⟩ := hCq c hc
      calc Ring.inverse (C c) * A c = Ring.inverse (C c) * (A c * C c) * Ring.inverse (C c) := by
            rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
        _ = Gauge.mulI d * Ring.inverse (C c) := by
            rw [he, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    rw [Commute, SemiconjBy, mul_assoc, ← h0, ← mul_assoc, h1, mul_assoc]
  refine ⟨fun q => C q * (Ring.inverse (C c) * C₀), hC.clm_comp contDiffOn_const, ?_,
    fun q hq => ⟨(hCq q hq).1.mul ((hCq c hc).1.ringInverse.mul hC₀), fun w => ?_⟩⟩
  · show C c * (Ring.inverse (C c) * C₀) = C₀
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hCq c hc).1, one_mul]
  · have h : A q * (C q * (Ring.inverse (C c) * C₀)) =
        C q * (Ring.inverse (C c) * C₀) * Gauge.mulI d := by
      rw [← mul_assoc, (hCq q hq).2, mul_assoc (C q), ← hcomm.eq, mul_assoc (C q)]
    exact DFunLike.congr_fun h w

/-- The function `θ` goes continuously from `0` on the disc of radius `ρ / 2` about `c` to `1` off
the disc of radius `ρ`. -/
structure IsCutoff (c : ℝ × ℝ) (ρ : ℝ) (θ : ℝ × ℝ → ℝ) : Prop where
  continuous : Continuous θ
  mem : ∀ q, θ q ∈ Icc (0 : ℝ) 1
  eq_zero : ∀ q, StripRep.distFrom c q ≤ ρ / 2 → θ q = 0
  eq_one : ∀ q, ρ ≤ StripRep.distFrom c q → θ q = 1

/-- **Deformation to a representative with a node.**  If the frame of a representative has at `c`
the orientation of the almost complex structure, the representative is deformed over its class,
inside a disc about `c`, into one to which a sphere can be attached at `c`; its map is squeezed
radially. -/
theorem exists_family_isNode {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hdisc : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    {C₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hC₀ : 0 < C₀.det)
    (hJC₀ : ∀ w, r.coframe c (J c.1 (r.map c) (r.frame c (C₀ w))) = C₀ (Complex.I • w)) :
    ∃ R : ℝ → StripRep d X, R 0 = r ∧ StripRep.IsContinuousFamily R x y ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsOver φ) ∧ IsNode J (R 1) c (ρ / 2) ∧
      ∃ θ, IsCutoff c ρ θ ∧ ∀ q, (R 1).map q = r.map (c + θ q • (q - c)) := by
  obtain ⟨γ, hγ, hγ0, hγ1, hγu⟩ := exists_path_of_det_pos hC₀
  have hu₀ : IsUnit C₀ := hγ1 ▸ hγu 1
  obtain ⟨C, hC, hCc, hCq⟩ := exists_complexFrame_at hJ hr hρ.le hdisc hu₀ hJC₀
  -- the cut-off function
  let f : ContDiffBump (Complex.equivRealProdCLM.symm c) :=
    ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let κ : ℝ × (ℝ × ℝ) → ℝ := fun a => a.1 * f (Complex.equivRealProdCLM.symm a.2)
  let g : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun a => c + (1 - κ a) • (a.2 - c)
  let h : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun a => c + κ a • (a.2 - c)
  let N : ℝ × (ℝ × ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a =>
    C (h a) * Ring.inverse C₀ * γ (κ a)
  let R : ℝ → StripRep d X := fun τ =>
    (fun q => r.map (g (τ, q)), fun q => r.frame (g (τ, q)) * N (τ, q),
      fun q => Ring.inverse (N (τ, q)) * r.coframe (g (τ, q)),
      fun q => (1 - κ (τ, q)) • r.potential q)
  have hκ : ContDiff ℝ ∞ κ := contDiff_fst.mul
    (f.contDiff.comp (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_snd))
  have hg : ContDiff ℝ ∞ g := contDiff_const.add
    ((contDiff_const.sub hκ).smul (contDiff_snd.sub contDiff_const))
  have hh : ContDiff ℝ ∞ h := contDiff_const.add (hκ.smul (contDiff_snd.sub contDiff_const))
  have hκm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q, κ (τ, q) ∈ Icc (0 : ℝ) 1 := fun τ hτ q =>
    ⟨mul_nonneg hτ.1 f.nonneg, mul_le_one₀ hτ.2 f.nonneg f.le_one⟩
  have hfar : ∀ τ q, ρ ≤ StripRep.distFrom c q → κ (τ, q) = 0 := fun τ q hq => by
    have h0 : f (Complex.equivRealProdCLM.symm q) = 0 := f.zero_of_le_dist (by
      rw [dist_eq_norm]; exact hq)
    simp only [κ, h0, mul_zero]
  have hnear : ∀ q, StripRep.distFrom c q ≤ ρ / 2 → κ (1, q) = 1 := fun q hq => by
    have h1 : f (Complex.equivRealProdCLM.symm q) = 1 := f.one_of_mem_closedBall
      (mem_closedBall_iff_norm.2 hq)
    simp only [κ, h1, mul_one]
  have hN0 : ∀ a, κ a = 0 → N a = 1 := fun a ha => by
    simp only [N, h, ha, zero_smul, add_zero, hCc, hγ0, mul_one]
    exact Ring.mul_inverse_cancel _ hu₀
  have hhm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q, StripRep.distFrom c (h (τ, q)) ≤ ρ := fun τ hτ q => by
    simp only [h]
    rw [distFrom_add_smul]
    rcases le_total ρ (StripRep.distFrom c q) with hq | hq
    · rw [hfar τ q hq, abs_zero, zero_mul]
      exact hρ.le
    · rw [abs_of_nonneg (hκm τ hτ q).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hκm τ hτ q).2).trans hq
  have hNu : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q, IsUnit (N (τ, q)) := fun τ hτ q =>
    ((hCq _ (hhm τ hτ q)).1.mul hu₀.ringInverse).mul (hγu _)
  have hNs : ContDiffOn ℝ ∞ N (Icc (0 : ℝ) 1 ×ˢ univ) :=
    ((hC.comp hh.contDiffOn fun a ha => hhm a.1 ha.1 a.2).clm_comp contDiffOn_const).clm_comp
      (hγ.comp hκ).contDiffOn
  have hcc : StripRep.distFrom c c = 0 := by simp [StripRep.distFrom]
  have hcs : c ∈ strip :=
    ⟨Ioo_subset_Icc_self (hdisc c (hcc.le.trans hρ.le)).1, mem_univ _⟩
  have hgm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip, g (τ, q) ∈ strip := fun τ hτ q hq =>
    ((convex_Icc (0 : ℝ) 1).prod convex_univ).add_smul_sub_mem hcs hq
      ⟨sub_nonneg.2 (hκm τ hτ q).2, sub_le_self _ (hκm τ hτ q).1⟩
  have hoff : ∀ τ q, κ (τ, q) = 0 → (R τ).map q = r.map q ∧ (R τ).frame q = r.frame q ∧
      (R τ).coframe q = r.coframe q ∧ (R τ).potential q = r.potential q := fun τ q hq => by
    have hg0 : g (τ, q) = q := by simp only [g, hq, sub_zero, one_smul, add_sub_cancel]
    refine ⟨congrArg r.map hg0, ?_, ?_, ?_⟩
    · show r.frame (g (τ, q)) * N (τ, q) = _
      rw [hg0, hN0 _ hq, mul_one]
    · show Ring.inverse (N (τ, q)) * r.coframe (g (τ, q)) = _
      rw [hg0, hN0 _ hq, Ring.inverse_one, one_mul]
    · show (1 - κ (τ, q)) • r.potential q = _
      rw [hq, sub_zero, one_smul]
  have hR0 : R 0 = r := by
    have h0 : ∀ q, κ (0, q) = 0 := fun q => zero_mul _
    exact Prod.ext (funext fun q => (hoff 0 q (h0 q)).1)
      (Prod.ext (funext fun q => (hoff 0 q (h0 q)).2.1)
        (Prod.ext (funext fun q => (hoff 0 q (h0 q)).2.2.1)
          (funext fun q => (hoff 0 q (h0 q)).2.2.2)))
  have hout : ∀ τ q, ρ ≤ StripRep.distFrom c q → (R τ).map q = r.map q ∧
      (R τ).frame q = r.frame q ∧ (R τ).potential q = r.potential q := fun τ q hq =>
    ⟨(hoff τ q (hfar τ q hq)).1, (hoff τ q (hfar τ q hq)).2.1, (hoff τ q (hfar τ q hq)).2.2.2⟩
  have hinv : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip,
      ((R τ).frame q).comp ((R τ).coframe q) = ContinuousLinearMap.id ℝ _ ∧
        ((R τ).coframe q).comp ((R τ).frame q) = ContinuousLinearMap.id ℝ _ := fun τ hτ q hq => by
    obtain ⟨h1, h2⟩ := hr.2.1 (g (τ, q)) (hgm τ hτ q hq)
    constructor
    · show r.frame (g (τ, q)) * N (τ, q) * (Ring.inverse (N (τ, q)) * r.coframe (g (τ, q))) = 1
      rw [mul_assoc, ← mul_assoc (N _), Ring.mul_inverse_cancel _ (hNu τ hτ q), one_mul]
      exact h1
    · show Ring.inverse (N (τ, q)) * r.coframe (g (τ, q)) * (r.frame (g (τ, q)) * N (τ, q)) = 1
      rw [mul_assoc, ← mul_assoc (r.coframe _), show r.coframe (g (τ, q)) * r.frame (g (τ, q)) = 1
        from h2, one_mul, Ring.inverse_mul_cancel _ (hNu τ hτ q)]
  have hfst : ContDiff ℝ ∞ fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, a.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  obtain ⟨hfam, hover⟩ := isContinuousFamily_of_disc hr hR0 hdisc hinv
    (hr.2.2.1.comp
      (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (g (a.1, a.2.1), N (a.1, a.2.1) a.2.2))
      ((hg.comp hfst).contDiffOn.prodMk ((hNs.comp hfst.contDiffOn
        fun a ha => ⟨ha.1, mem_univ _⟩).clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn)
        |>.contMDiffOn) fun a ha => ⟨hgm a.1 ha.1 a.2.1 ha.2.1, mem_univ _⟩)
    ((contDiff_const.sub hκ).contDiffOn.smul (hr.2.2.2.1.comp contDiffOn_snd fun a ha => ha.2))
    fun τ _ q _ hq => hout τ q hq
  have hgc : ∀ q, StripRep.distFrom c q ≤ ρ / 2 → g (1, q) = c := fun q hq => by
    simp only [g, hnear q hq, sub_self, zero_smul, add_zero]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨R, hR0, hfam, hover, ⟨half_pos hρ, fun q hq => hdisc q (by linarith), fun q hq => ?_,
    fun q hq w => ?_, fun q hq => ?_⟩, fun q => 1 - κ (1, q),
    ⟨continuous_const.sub (hκ.continuous.comp (continuous_const.prodMk continuous_id)),
      fun q => ⟨sub_nonneg.2 (hκm 1 h1 q).2, sub_le_self _ (hκm 1 h1 q).1⟩,
      fun q hq => by rw [hnear q hq, sub_self], fun q hq => by rw [hfar 1 q hq, sub_zero]⟩,
    fun _ => rfl⟩
  · show r.map (g (1, q)) = r.map (g (1, c))
    rw [hgc q hq, hgc c (hcc.le.trans (half_pos hρ).le)]
  · have hq' : StripRep.distFrom c q ≤ ρ := by linarith
    have hN1 : N (1, q) = C q := by
      simp only [N, h, hnear q hq, one_smul, add_sub_cancel, hγ1]
      rw [mul_assoc, Ring.inverse_mul_cancel _ hu₀, mul_one]
    show Ring.inverse (N (1, q)) (r.coframe (g (1, q)) (J q.1 (r.map (g (1, q)))
      (r.frame (g (1, q)) (N (1, q) w)))) = _
    rw [hgc q hq, hN1, (hCq q hq').2]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hCq q hq').1) _
  · show (1 - κ (1, q)) • r.potential q = 0
    rw [hnear q hq, sub_self]
    exact ContinuousLinearMap.ext fun v => zero_smul ℝ (r.potential q v)

/-- The conjugation of one coordinate reverses the orientation of `ℂ^d` and preserves `ℝ^d`. -/
theorem exists_reflection (hd : 0 < d) : ∃ K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
    K * K = 1 ∧ K.det < 0 ∧ K '' realVectors d = realVectors d := by
  let k₀ : Fin d := ⟨0, hd⟩
  let e : Fin d → ℂ →ₗ[ℝ] ℂ := fun k => if k = k₀ then Complex.conjLIE.toLinearEquiv else 1
  let L : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) := LinearMap.pi fun k => (e k).comp (LinearMap.proj k)
  have he : ∀ k z, e k (e k z) = z := fun k z => by
    simp only [e]
    split_ifs <;> simp
  have hL : ∀ v, L (L v) = v := fun v => funext fun k => he k (v k)
  have hdet : LinearMap.det L = -1 := by
    rw [LinearMap.det_pi, Finset.prod_eq_single k₀ (fun k _ hk => by simp [e, hk]) (by simp)]
    simp [e]
  have hreal : ∀ v ∈ realVectors d, L v ∈ realVectors d := fun v hv k => by
    have h := hv k
    show (e k (v k)).im = 0
    simp only [e]
    split_ifs <;> simp [h]
  refine ⟨LinearMap.toContinuousLinearMap L, ContinuousLinearMap.ext hL, ?_, ?_⟩
  · rw [LinearMap.det_toContinuousLinearMap, hdet]
    norm_num
  · exact Subset.antisymm (image_subset_iff.2 hreal) fun v hv => ⟨L v, hreal v hv, hL v⟩

/-- A representative in the frames changed by a constant involution that preserves `ℝ^d` lies over
the same class. -/
theorem isOver_mul_const (hr : r.IsOver φ) {K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hK : K * K = 1)
    (hKr : K '' realVectors d = realVectors d) :
    StripRep.IsOver (r.map, fun q => r.frame q * K, fun q => K * r.coframe q,
      fun q => K * r.potential q * K) φ := by
  let k : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ := ⟨K, K, hK, hK⟩
  have hend : ∀ (z : X) (σ : ℤˣ), r.HasEnd z σ → StripRep.HasEnd (r.map, fun q => r.frame q * K,
      fun q => K * r.coframe q, fun q => K * r.potential q * K) z σ := fun z σ he => by
    obtain ⟨R, l, hR, hl, hm, hf, hp⟩ := exists_rep_end hr he
    refine hasEnd_of_endLimits (l := fun s => l s * K) hR (fun s hs => (hl s hs).mul k.isUnit) hm
      (hf.mul (.const K σ)) ((((EndLimit.const K σ).mul hp).mul (.const K σ)).congr_limit
        fun s hs => ?_)
    have hd := (((hf.contDiffOn_limit.differentiableOn (by simp)) s hs).hasDerivWithinAt.mul_const
      K).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
    obtain ⟨u, hu⟩ := hl s hs
    have hi : Ring.inverse (l s * K) = K * Ring.inverse (l s) := by
      rw [← hu, Ring.inverse_unit]
      exact Ring.inverse_unit (u * k)
    show Ring.inverse (l s * K) * _ = K * (Ring.inverse (l s) * _) * K
    rw [hd, hi]
    simp only [mul_assoc]
  refine ⟨hr.1, fun q hq => ?_, ?_, ?_, fun t => ?_, hend x (-1) hr.2.2.2.2.2.1,
    hend y 1 hr.2.2.2.2.2.2⟩
  · obtain ⟨h1, h2⟩ := hr.2.1 q hq
    constructor
    · show r.frame q * K * (K * r.coframe q) = 1
      rw [mul_assoc, ← mul_assoc K, hK, one_mul]
      exact h1
    · show K * r.coframe q * (r.frame q * K) = 1
      rw [mul_assoc, ← mul_assoc (r.coframe q), show r.coframe q * r.frame q = 1 from h2, one_mul,
        hK]
  · exact hr.2.2.1.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, K a.2))
      (contDiff_fst.prodMk (K.contDiff.comp contDiff_snd)).contMDiff.contMDiffOn
      fun a ha => ⟨ha.1, mem_univ _⟩
  · exact (contDiffOn_const.clm_comp hr.2.2.2.1).clm_comp contDiffOn_const
  · have h := hr.2.2.2.2.1 t
    refine ⟨?_, ?_⟩
    · show (r.frame (1, t) ∘ K) '' realVectors d = _
      rw [image_comp, hKr]
      exact h.1
    · show (r.frame (0, t) ∘ K) '' realVectors d = _
      rw [image_comp, hKr]
      exact h.2

/-- **Representatives with a node.**  Over a class with a representative there is one to which a
sphere can be attached at a given point in the interior of the strip; its map is squeezed radially
near this point. -/
theorem exists_isNode {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hdisc : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∃ (r₁ : StripRep d X) (θ : ℝ × ℝ → ℝ), r₁.IsOver φ ∧ IsNode J r₁ c (ρ / 2) ∧
      IsCutoff c ρ θ ∧ ∀ q, r₁.map q = r.map (c + θ q • (q - c)) := by
  have hcs : c ∈ strip :=
    ⟨Ioo_subset_Icc_self (hdisc c (by simpa [StripRep.distFrom] using hρ.le)).1, mem_univ _⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨C₀, hu, hC₀⟩ := exists_mul_eq_mul_mulI (A := lead r J c)
    (ContinuousLinearMap.ext fun v => lead_lead hr hJ hcs v)
  rcases lt_trichotomy C₀.det 0 with hd | hd | hd
  · obtain ⟨K, hK, hKd, hKr⟩ := exists_reflection (d := d) (Nat.pos_of_ne_zero fun h => by
      subst h
      exact (one_pos.trans_eq (LinearMap.det_eq_one_of_subsingleton _).symm).not_gt hd)
    obtain ⟨R, -, -, hR, hn, θ, hθ⟩ := exists_family_isNode hJ (isOver_mul_const hr hK hKr) hρ hdisc
      (C₀ := K * C₀) ((mul_pos_of_neg_of_neg hKd hd).trans_eq (LinearMap.det_comp _ _).symm)
      fun w => by
        show K (r.coframe c (J c.1 (r.map c) (r.frame c ((K * K) (C₀ w))))) = K (C₀ _)
        rw [hK]
        exact congrArg K (DFunLike.congr_fun hC₀ w)
    exact ⟨R 1, θ, hR 1 h1, hn, hθ⟩
  · exact absurd hd ((hu.map ContinuousLinearMap.toLinearMapRingHom).map
      LinearMap.det).ne_zero
  · obtain ⟨R, -, -, hR, hn, θ, hθ⟩ := exists_family_isNode hJ hr hρ hdisc hd
      fun w => DFunLike.congr_fun hC₀ w
    exact ⟨R 1, θ, hR 1 h1, hn, hθ⟩

end HeegaardFloer.SphereSplicing
