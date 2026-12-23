/-
A complex framing over a sphere of negative Chern number, made into one over the trivial bundle.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Injective
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SphereSum
import Canon.Lemmas.InstantonFloer.ComplexAppend

/-!
# Spheres of negative Chern number

Over the plane the sections of the bundle of Chern number `-n` are those of the trivial bundle whose
first coordinate is a multiple of `P z = ∏ k, (z - a k)`.  A section of the trivial bundle is one
exactly if its first coordinate vanishes at the points `a k` and its derivative is a multiple, since
`P` has simple zeros and is holomorphic.  So the unknowns and equations of a framing over the first
bundle, multiplied by `P`, and the values at the points `a k` frame the operator of the second.

## Main results

* `HeegaardFloer.SphereSplicing.isComplexFraming_append_valueBorder`: the framing of the trivial
  bundle.
* `HeegaardFloer.SphereSplicing.exists_isComplexFraming_of_neg`: a framing over the first bundle.
-/

open scoped ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis.Orientation
open FarFloer.Taubes (part divNat_part modNat_part)

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ}

theorem contDiff_sphereOperator {ξ : ℂ → Fin d → ℂ} (hξ : ContDiff ℝ ∞ ξ) :
    ContDiff ℝ ∞ (sphereOperator ξ) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ ξ) := hξ.fderiv_right (by simp)
  exact (h1.clm_apply contDiff_const).add ((h1.clm_apply contDiff_const).const_smul Complex.I)

/-- A section with compact support and given values at two points. -/
private theorem exists_eq_eq (v : ℂ → Fin d → ℂ) (z₁ z₂ : ℂ) :
    ∃ u ∈ sphereTargets d, u z₁ = v z₁ ∧ u z₂ = v z₂ := by
  by_cases h : z₁ = z₂
  · obtain ⟨χ, -, hs, hχ, -, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) (univ_mem (f := 𝓝 z₁))
    exact ⟨fun z => χ z • v z₁, ⟨hχ.smul contDiff_const, hs.smul_right⟩, by simp [h1],
      by simp [← h, h1]⟩
  · obtain ⟨χ, hsub, hs, hχ, -, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_compl_singleton.mem_nhds h : {z₂}ᶜ ∈ 𝓝 z₁)
    obtain ⟨χ', hsub', hs', hχ', -, h1'⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_compl_singleton.mem_nhds (Ne.symm h) : {z₁}ᶜ ∈ 𝓝 z₂)
    have h0 : χ z₂ = 0 := image_eq_zero_of_notMem_tsupport fun h => hsub h rfl
    have h0' : χ' z₁ = 0 := image_eq_zero_of_notMem_tsupport fun h => hsub' h rfl
    exact ⟨fun z => χ z • v z₁ + χ' z • v z₂, ⟨(hχ.smul contDiff_const).add
      (hχ'.smul contDiff_const), hs.smul_right.add hs'.smul_right⟩, by simp [h1, h0'],
      by simp [h1', h0]⟩

variable [NeZero d] {n : ℕ} {a : Fin n → ℂ}

theorem differentiable_prod (a : Fin n → ℂ) : Differentiable ℂ fun z => ∏ k, (z - a k) := by
  fun_prop

theorem firstScale_inv_apply {z : ℂ} (hz : z ≠ 0) (v : Fin d → ℂ) :
    firstScale d z⁻¹ (firstScale d z v) = v := by
  have h := DFunLike.congr_fun (firstScale_mul (d := d) z⁻¹ z) v
  rwa [inv_mul_cancel₀ hz, firstScale_one] at h

/-- **Division by simple zeros.**  If the first coordinate vanishes at the points and the
derivative is a multiple, the section is a multiple. -/
theorem exists_eq_firstScale (ha : Function.Injective a) {η g : ℂ → Fin d → ℂ}
    (hη : ContDiff ℝ ∞ η) (hg : g ∈ sphereTargets d)
    (h : ∀ z, sphereOperator η z = firstScale d (∏ k, (z - a k)) (g z)) (h0 : ∀ k, η (a k) 0 = 0) :
    ∃ ξ : ℂ → Fin d → ℂ, ContDiff ℝ ∞ ξ ∧ sphereOperator ξ = g ∧
      ∀ z, η z = firstScale d (∏ k, (z - a k)) (ξ z) := by
  obtain ⟨ζ, hζ, hζg, -⟩ := exists_sphereSolution (a := Fin.elim0)
    (Function.injective_of_subsingleton _) hg Fin.elim0
  have hζ' : Differentiable ℝ ζ := hζ.1.differentiable (by simp)
  have hP := differentiable_prod a
  have hPζ : ContDiff ℝ ∞ fun z => firstScale d (∏ k, (z - a k)) (ζ z) :=
    (contDiff_firstScale (hP.contDiff.restrict_scalars ℝ)).clm_apply hζ.1
  -- the holomorphic difference
  let θ (z : ℂ) : Fin d → ℂ := η z - firstScale d (∏ k, (z - a k)) (ζ z)
  have hθ' : Differentiable ℝ θ := (hη.sub hPζ).differentiable (by simp)
  have hθ : Differentiable ℂ θ := fun z => by
    have h1 := congrFun (sphereOperator_add hθ' (hPζ.differentiable (by simp))) z
    rw [show θ + _ = η from funext fun z => sub_add_cancel _ _, Pi.add_apply, h z,
      sphereOperator_firstScale (hζ' z) (hP z), hζg] at h1
    exact (differentiableAt_iff_sphereOperator_eq_zero (hθ' z)).2 (add_eq_right.1 h1.symm)
  have hθi := differentiable_pi.1 hθ
  obtain ⟨H, hH, hθH⟩ := GaugeAnalysis.exists_eq_prod_mul isOpen_univ (hθi 0).differentiableOn a ha
    (fun _ => mem_univ _) fun k => by
      have h1 : ∏ j, (a k - a j) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
      simp [θ, h0, firstScale_apply, h1]
  rw [differentiableOn_univ] at hH
  let κ (z : ℂ) (i : Fin d) : ℂ := if (i : ℕ) = 0 then H z else θ z i
  have hκ : Differentiable ℂ κ := differentiable_pi.2 fun i => by
    simp only [κ]
    split_ifs
    exacts [hH, hθi i]
  have hκ' := hκ.restrictScalars ℝ
  refine ⟨ζ + κ, hζ.1.add (hκ.contDiff.restrict_scalars ℝ), funext fun z => ?_,
    fun z => funext fun i => ?_⟩
  · rw [sphereOperator_add hζ' hκ', Pi.add_apply, hζg,
      (differentiableAt_iff_sphereOperator_eq_zero (hκ' z)).1 (hκ z), add_zero]
  · have h1 : η z i = firstScale d (∏ k, (z - a k)) (ζ z) i + θ z i := by simp [θ]
    rw [h1]
    simp only [firstScale_apply, Pi.add_apply, κ]
    split_ifs with hi
    · rw [Fin.val_eq_zero_iff.1 hi, hθH, mul_add]
    · rfl

/-- Every right-hand side is a multiple up to the image of a section with compact support and
given values at the zeros. -/
private theorem exists_eq_add_firstScale (ha : Function.Injective a) {f : ℂ → Fin d → ℂ}
    (hf : f ∈ sphereTargets d) (y : Fin n → ℂ) :
    ∃ η : ℂ → Fin d → ℂ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ k, η (a k) 0 = y k) ∧
      ∃ g ∈ sphereTargets d,
        ∀ z, f z = sphereOperator η z + firstScale d (∏ k, (z - a k)) (g z) := by
  obtain ⟨ζ, hζ, hζf, hζy⟩ := exists_sphereSolution ha hf y
  -- a cut-off that is one near the zeros
  have hR : 0 < 1 + ∑ k, ‖a k‖ := by positivity
  let χ : ContDiffBump (0 : ℂ) := ⟨1 + ∑ k, ‖a k‖, 2 + ∑ k, ‖a k‖, hR, by linarith⟩
  have ha1 (k : Fin n) : a k ∈ Metric.ball (0 : ℂ) χ.rIn := by
    have h1 := Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ k)
    rw [mem_ball_zero_iff]
    change ‖a k‖ < 1 + ∑ k, ‖a k‖
    linarith
  let η (z : ℂ) : Fin d → ℂ := χ z • ζ z
  have hη : ContDiff ℝ ∞ η := χ.contDiff.smul hζ.1
  have hηs : HasCompactSupport η := χ.hasCompactSupport.smul_right
  have hηζ {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) χ.rIn) : η =ᶠ[𝓝 z] ζ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    simp only [η, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw), one_smul]
  have h0 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) χ.rIn) : f z - sphereOperator η z = 0 := by
    rw [sphereOperator, (hηζ hz).fderiv_eq, ← hζf, sphereOperator, sub_self]
  refine ⟨η, hη, hηs, fun k => ?_, fun z => firstScale d (∏ k, (z - a k))⁻¹
    (f z - sphereOperator η z), ⟨contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩, fun z => ?_⟩
  · rw [(hηζ (ha1 k)).eq_of_nhds, hζy]
  · by_cases hz : z ∈ Metric.ball (0 : ℂ) χ.rIn
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      rw [h0 hw, map_zero]
    · have h1 : ∏ k, (z - a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ h =>
        hz (sub_eq_zero.1 h ▸ ha1 k)
      have h2 : ContDiffAt ℝ ∞ (fun z => (∏ k, (z - a k))⁻¹) z :=
        ((differentiable_prod a).contDiff.restrict_scalars ℝ).contDiffAt.inv h1
      exact ((contDiff_firstScale contDiff_id).contDiffAt.comp z h2).clm_apply
        (hf.1.sub (contDiff_sphereOperator hη)).contDiffAt
  · have h1 : HasCompactSupport (sphereOperator η) :=
      (hηs.fderiv ℝ).mono fun z hz h => hz (by simp [sphereOperator, h])
    refine (hf.2.sub h1).mono fun z hz h => hz ?_
    beta_reduce
    rw [← Pi.sub_apply, h, map_zero]
  · beta_reduce
    by_cases hz : ∏ k, (z - a k) = 0
    · obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 hz
      rw [h0 (sub_eq_zero.1 hk ▸ ha1 k), map_zero, map_zero, add_zero]
      exact sub_eq_zero.1 (h0 (sub_eq_zero.1 hk ▸ ha1 k))
    · have h1 := firstScale_inv_apply (inv_ne_zero hz) (f z - sphereOperator η z)
      rw [inv_inv] at h1
      rw [h1, add_sub_cancel]

/-- Equations without unknowns after a border. -/
private theorem append_equations {U T : Type*} {m k l : ℕ} (ψ : Fin m → T) (Q : U → Fin k → ℝ)
    (M : Matrix (Fin k) (Fin m) ℝ) (ψ' : Fin 0 → T) (Q' : U → Fin l → ℝ)
    (M' : Matrix (Fin l) (Fin 0) ℝ) :
    Border.append ⟨m, k, ψ, Q, M⟩ ⟨0, l, ψ', Q', M'⟩ = (⟨m, k + l, ψ,
      fun u => Fin.append (Q u) (Q' u), Matrix.of fun i j =>
        Fin.addCases (fun i => M i j) (fun _ => 0) i⟩ : Border U T) :=
  Border.mk_eq_mk rfl rfl (fun j => Fin.append_left ψ ψ' j) (fun _ _ => rfl) fun i j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Matrix.of_apply, Fin.addCases_left, Fin.cast_eq_self]
      exact Fin.addCases_left (motive := fun _ => ℝ) (right := 0) (left := M i) j
    · simp only [Matrix.of_apply, Fin.addCases_right, Fin.cast_eq_self]
      exact Fin.addCases_left (motive := fun _ => ℝ) (right := M' i) (left := 0) j

private theorem isFraming_twist (ha : Function.Injective a) {m l : ℕ} {ψ : Fin m → ℂ → Fin d → ℂ}
    {Q : (ℂ → Fin d → ℂ) → Fin l → ℝ} {M : Matrix (Fin l) (Fin m) ℝ}
    (h : Border.IsFraming ⟨m, l, ψ, Q, M⟩ sphereOperator
      (sphereSections d fun z => (∏ k, (z - a k))⁻¹) (sphereTargets d)
      {q | ∃ z ∉ range a, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, q = fun ξ => ℓ (ξ z)}) :
    Border.IsFraming ⟨m, l + n * 2, fun j z => firstScale d (∏ k, (z - a k)) (ψ j z),
        fun ξ => Fin.append (Q fun z => firstScale d (∏ k, (z - a k))⁻¹ (ξ z))
          (realCoordinates n fun k => ξ (a k) 0),
        Matrix.of fun i j => Fin.addCases (fun i => M i j) (fun _ => 0) i⟩
      sphereOperator (sphereSections d fun _ => 1) (sphereTargets d) (sphereForms d) := by
  obtain ⟨hψ, hQ, -, -, hex⟩ := h
  change ∀ j, ψ j ∈ _ at hψ
  change ∀ i : Fin l, _ at hQ
  choose w hw ℓ hℓ using hQ
  replace hℓ (ξ i) : Q ξ i = ℓ i (ξ (w i)) := congrFun (hℓ i) ξ
  have hPw (i : Fin l) : ∏ k, (w i - a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ h =>
    hw i ⟨k, (sub_eq_zero.1 h).symm⟩
  have hP : ContDiff ℝ ∞ fun z => firstScale d (∏ k, (z - a k)) :=
    contDiff_firstScale ((differentiable_prod a).contDiff.restrict_scalars ℝ)
  let Ψ (j : Fin m) (z : ℂ) : Fin d → ℂ := firstScale d (∏ k, (z - a k)) (ψ j z)
  let R (ξ : ℂ → Fin d → ℂ) : Fin (l + n * 2) → ℝ :=
    Fin.append (Q fun z => firstScale d (∏ k, (z - a k))⁻¹ (ξ z))
      (realCoordinates n fun k => ξ (a k) 0)
  let N : Matrix (Fin (l + n * 2)) (Fin m) ℝ :=
    Matrix.of fun i j => Fin.addCases (fun i => M i j) (fun _ => 0) i
  -- the extended equation
  have hext (η : ℂ → Fin d → ℂ) (p : Fin m → ℝ) (f y₁ y₂) :
      Border.extend sphereOperator Ψ R N (η, p) = (f, Fin.append y₁ y₂) ↔
      (∀ z, sphereOperator η z + firstScale d (∏ k, (z - a k)) (∑ j, p j • ψ j z) = f z) ∧
        (∀ i, ℓ i (firstScale d (∏ k, (w i - a k))⁻¹ (η (w i))) + M.mulVec p i = y₁ i) ∧
          realCoordinates n (fun k => η (a k) 0) = y₂ := by
    rw [Border.extend, Prod.mk.injEq, funext_iff, funext_iff, Fin.forall_fin_add]
    refine and_congr (forall_congr' fun z => ?_) (and_congr (forall_congr' fun i => ?_)
      (Iff.trans (forall_congr' fun i => ?_) funext_iff.symm))
    · simp [map_sum, Ψ]
    · simp [hℓ, Matrix.mulVec, dotProduct, R, N]
    · simp [Matrix.mulVec, dotProduct, R, N]
  have hform : ∀ i, (fun ξ => R ξ i) ∈ sphereForms d := by
    refine (Fin.forall_fin_add _).2 ⟨fun i => ⟨w i, (ℓ i).comp (firstScale d (∏ k, (w i - a k))⁻¹),
      funext fun ξ => ?_⟩, fun i => ?_⟩
    · simp [R, hℓ]
    · by_cases hi : (i.modNat : ℕ) = 0
      · exact ⟨a i.divNat, Complex.reCLM.comp (ContinuousLinearMap.proj 0),
          funext fun ξ => (Fin.append_right _ _ i).trans (if_pos hi)⟩
      · exact ⟨a i.divNat, Complex.imCLM.comp (ContinuousLinearMap.proj 0),
          funext fun ξ => (Fin.append_right _ _ i).trans (if_neg hi)⟩
  have hadd (u v) : R (u + v) = R u + R v := funext fun i => by
    obtain ⟨z, L, hL⟩ := hform i
    simpa using (congrFun hL (u + v)).trans ((map_add L _ _).trans
      (congrArg₂ _ (congrFun hL u) (congrFun hL v)).symm)
  have hsmul (c : ℝ) (u) : R (c • u) = c • R u := funext fun i => by
    obtain ⟨z, L, hL⟩ := hform i
    simpa using (congrFun hL (c • u)).trans ((map_smul L _ _).trans
      (congrArg _ (congrFun hL u)).symm)
  have hex' (g) (hg : g ∈ sphereTargets d) (y : Fin l → ℝ) : ∃! x : (ℂ → Fin d → ℂ) × (Fin m → ℝ),
      x.1 ∈ sphereSections d (fun z => (∏ k, (z - a k))⁻¹) ∧
        (∀ z, sphereOperator x.1 z + ∑ j, x.2 j • ψ j z = g z) ∧
          ∀ i, ℓ i (x.1 (w i)) + M.mulVec x.2 i = y i := by
    refine (existsUnique_congr fun x => and_congr_right fun _ => ?_).1 (hex g hg y)
    change (sphereOperator x.1 + ∑ j, x.2 j • ψ j, Q x.1 + M.mulVec x.2) = (g, y) ↔ _
    simp [funext_iff, hℓ]
  refine ⟨fun j => ⟨hP.clm_apply (hψ j).1, (hψ j).2.mono fun z hz h => hz ?_⟩, hform,
    fun u _ v _ => hadd u v, fun c u _ => hsmul c u, fun f hf y => ?_⟩
  · exact (congrArg _ h).trans (map_zero _)
  · obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = Fin.append (m := l) (n := n * 2) y₁ y₂ :=
      ⟨_, _, (Fin.append_castAdd_natAdd (f := y)).symm⟩
    obtain ⟨y', rfl⟩ := (realCoordinates n).surjective y₂
    obtain ⟨η, hη, hηs, hηy, g, hg, hfg⟩ := exists_eq_add_firstScale ha hf y'
    obtain ⟨⟨ξ, p⟩, ⟨hξ, hξg, hξy⟩, -⟩ := hex' g hg
      (fun i => y₁ i - ℓ i (firstScale d (∏ k, (w i - a k))⁻¹ (η (w i))))
    have hPξ : ContDiff ℝ ∞ fun z => firstScale d (∏ k, (z - a k)) (ξ z) := hP.clm_apply hξ.1
    refine existsUnique_of_exists_of_unique
      ⟨(η + fun z => firstScale d (∏ k, (z - a k)) (ξ z), p), ⟨hη.add hPξ, ?_⟩,
        (hext _ _ _ _ _).2 ⟨fun z => ?_, fun i => ?_, ?_⟩⟩ ?_
    · simpa [firstScale_one] using hηs.is_zero_at_infty.add hξ.2
    · rw [sphereOperator_add (hη.differentiable (by simp)) (hPξ.differentiable (by simp)),
        Pi.add_apply, sphereOperator_firstScale (hξ.1.differentiable (by simp) z)
          (differentiable_prod a z),
        add_assoc, ← map_add, hξg, hfg]
    · have h1 := hξy i
      simp only [Pi.add_apply, map_add, firstScale_inv_apply (hPw i)]
      linarith
    · refine congrArg (realCoordinates n) (funext fun k => ?_)
      have h1 : ∏ j, (a k - a j) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
      simp [h1, firstScale_apply, hηy]
    · rintro ⟨η₁, p₁⟩ ⟨η₂, p₂⟩ ⟨hη₁, h₁⟩ ⟨hη₂, h₂⟩
      obtain ⟨h₁, h₁', h₁''⟩ := (hext _ _ _ _ _).1 h₁
      obtain ⟨h₂, h₂', h₂''⟩ := (hext _ _ _ _ _).1 h₂
      have hg0 : (fun z => ∑ j, (p₂ j - p₁ j) • ψ j z) ∈ sphereTargets d :=
        ⟨ContDiff.sum fun j _ => (hψ j).1.const_smul _, .intro (isCompact_iUnion fun j => (hψ j).2)
          fun z hz => Finset.sum_eq_zero fun j _ => by
            rw [image_eq_zero_of_notMem_tsupport fun h => hz (mem_iUnion.2 ⟨j, h⟩), smul_zero]⟩
      have hη₁₂ : ContDiff ℝ ∞ fun z => η₁ z - η₂ z := hη₁.1.sub hη₂.1
      have hδ (z : ℂ) : sphereOperator (fun z => η₁ z - η₂ z) z =
          firstScale d (∏ k, (z - a k)) (∑ j, (p₂ j - p₁ j) • ψ j z) := by
        have h3 := congrFun (sphereOperator_add (hη₁₂.differentiable (by simp))
          (hη₂.1.differentiable (by simp))) z
        have h4 := (h₁ z).trans (h₂ z).symm
        rw [show η₁ = (fun z => η₁ z - η₂ z) + η₂ from funext fun z => (sub_add_cancel _ _).symm,
          h3, Pi.add_apply] at h4
        simp only [sub_smul, Finset.sum_sub_distrib, map_sub]
        linear_combination (norm := module) h4
      obtain ⟨ξ, hξ, hξg, hξη⟩ := exists_eq_firstScale ha hη₁₂ hg0 hδ fun k =>
        sub_eq_zero.2 (congrFun ((realCoordinates n).injective (h₁''.trans h₂''.symm)) k)
      have h3 := (hex' 0 ⟨contDiff_const, HasCompactSupport.zero⟩ 0).unique (y₁ := (ξ, p₁ - p₂))
        (y₂ := 0) ⟨⟨hξ, ?_⟩, fun z => ?_, fun i => ?_⟩
        ⟨⟨contDiff_const, ?_⟩, fun z => ?_, fun i => ?_⟩
      · obtain ⟨rfl, h4⟩ := Prod.mk_eq_zero.1 h3
        refine Prod.ext (funext fun z => ?_) (sub_eq_zero.1 h4)
        simpa [sub_eq_zero] using hξη z
      · simpa [firstScale_one, hξη] using hη₁.2.sub hη₂.2
      · simp [hξg, sub_smul]
      · have h4 := congrArg (fun v => ℓ i (firstScale d (∏ k, (w i - a k))⁻¹ v)) (hξη (w i))
        simp only [map_sub, firstScale_inv_apply (hPw i)] at h4
        simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply]
        linarith [h₁' i, h₂' i]
      · simp
      · simp [sphereOperator]
      · simp

/-- **Spheres of negative Chern number.**  Multiplication by the product of the coordinates at the
points `a k` makes a complex framing over the sphere of Chern number `-n`, with equations at other
points, together with the values at the `a k` a complex framing of the trivial bundle. -/
theorem isComplexFraming_append_valueBorder (ha : Function.Injective a)
    {e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)}
    (he : e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun z => (∏ k, (z - a k))⁻¹) (sphereTargets d)
      {q | ∃ z ∉ range a, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, q = fun ξ => ℓ (ξ z)}) :
    ((e.transport (fun f z => firstScale d (∏ k, (z - a k)) (f z)) fun ξ z =>
      firstScale d (∏ k, (z - a k))⁻¹ (ξ z)).append (valueBorder a)).IsComplexFraming sphereOperator
        (Complex.I • ·) (Complex.I • ·) (sphereSections d fun _ => 1) (sphereTargets d)
        (sphereForms d) := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hf⟩ := he
  have hI (z : ℂ) (v : Fin d → ℂ) : firstScale d z (Complex.I • v) = Complex.I • firstScale d z v :=
    DFunLike.congr_fun (commute_firstScale_mulI z).eq v
  have e1 : (Border.ofComplex (Complex.I • ·) k l ψ Q M).transport
      (fun f z => firstScale d (∏ k, (z - a k)) (f z))
      (fun ξ z => firstScale d (∏ k, (z - a k))⁻¹ (ξ z)) =
        Border.ofComplex (Complex.I • ·) k l (fun j z => firstScale d (∏ k, (z - a k)) (ψ j z))
          (fun ξ => Q fun z => firstScale d (∏ k, (z - a k))⁻¹ (ξ z)) M :=
    Border.mk_eq_mk rfl rfl (fun j => funext fun z => by
      change firstScale d (∏ k, (z - a k)) ((if (j.modNat : ℕ) = 0 then ψ j.divNat else
        Complex.I • ψ j.divNat) z) = (if (j.modNat : ℕ) = 0 then fun z =>
          firstScale d (∏ k, (z - a k)) (ψ j.divNat z) else Complex.I • fun z =>
            firstScale d (∏ k, (z - a k)) (ψ j.divNat z)) z
      split_ifs
      exacts [rfl, hI _ _]) (fun _ _ => rfl) fun _ _ => rfl
  have e2 : valueBorder a = (⟨0, n * 2, Fin.elim0,
      fun ξ => realCoordinates n fun k => ξ (a k) 0, 0⟩ : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)) :=
    Border.mk_eq_mk (zero_mul 2) rfl (fun j => (Fin.cast (zero_mul 2) j).elim0) (fun _ _ => rfl)
      fun _ j => (Fin.cast (zero_mul 2) j).elim0
  refine ⟨k + 0, l + n, _, _, _, by rw [e1, valueBorder, Border.append_ofComplex], fun u hu i => ?_,
    ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · -- the equation reads two values, which are those of a smooth section
      obtain ⟨z₁, hz₁, ℓ₁, h₁⟩ := hf.2.1 (part i 0)
      obtain ⟨z₂, hz₂, ℓ₂, h₂⟩ := hf.2.1 (part i 1)
      replace h₁ (ξ) : (Q ξ i).re = ℓ₁ (ξ z₁) := by
        have h := congrFun h₁ ξ
        change (if ((part i 0).modNat : ℕ) = 0 then (Q ξ (part i 0).divNat).re else _) = _ at h
        rwa [modNat_part, divNat_part] at h
      replace h₂ (ξ) : (Q ξ i).im = ℓ₂ (ξ z₂) := by
        have h := congrFun h₂ ξ
        change (if ((part i 1).modNat : ℕ) = 0 then _ else (Q ξ (part i 1).divNat).im) = _ at h
        rwa [modNat_part, divNat_part] at h
      obtain ⟨v, hv, hv₁, hv₂⟩ :=
        exists_eq_eq (fun z => firstScale d (∏ k, (z - a k))⁻¹ (u z)) z₁ z₂
      have hQv {ξ ξ' : ℂ → Fin d → ℂ} (e₁ : ξ z₁ = ξ' z₁) (e₂ : ξ z₂ = ξ' z₂) : Q ξ i = Q ξ' i :=
        Complex.ext (by rw [h₁, h₁, e₁]) (by rw [h₂, h₂, e₂])
      have hv0 : HasCompactSupport fun z => firstScale d (∏ k, (z - a k))⁻¹⁻¹ (v z) :=
        hv.2.mono fun z hz h => hz ((congrArg _ h).trans (map_zero _))
      have h3 := hQ v ⟨hv.1, hv0.is_zero_at_infty⟩ i
      simp only [Fin.append_left]
      exact (hQv ((hI _ _).trans (congrArg _ hv₁.symm))
        ((hI _ _).trans (congrArg _ hv₂.symm))).trans (h3.trans (congrArg _ (hQv hv₁ hv₂)))
    · simp
  · rw [e2]
    exact (append_equations _ _ _ _ _ _).symm ▸ isFraming_twist ha hf

/-- **Framings over a sphere of negative Chern number.**  The sphere of Chern number `-n` has a
complex framing with `n` complex unknowns and no equation. -/
theorem exists_isComplexFraming_of_neg (ha : Function.Injective a) :
    ∃ e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ), e.IsComplexFraming sphereOperator
      (Complex.I • ·) (Complex.I • ·) (sphereSections d fun z => (∏ k, (z - a k))⁻¹)
      (sphereTargets d) {q | ∃ z ∉ range a, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, q = fun ξ => ℓ (ξ z)} := by
  have h0 : (fun _ => 0 : ℂ → Fin d → ℂ) ∈ sphereTargets d :=
    ⟨contDiff_const, HasCompactSupport.zero⟩
  choose η hη hηs hηa g hg hηg using fun k : Fin n =>
    exists_eq_add_firstScale (d := d) ha h0 (Pi.single k 1)
  have hempty : IsEmpty (Fin (0 * 2)) := by rw [zero_mul]; infer_instance
  have hP : ContDiff ℝ ∞ fun z => firstScale d (∏ k, (z - a k)) :=
    contDiff_firstScale ((differentiable_prod a).contDiff.restrict_scalars ℝ)
  -- the sections `η k` together
  let H (c : Fin n → ℂ) (z : ℂ) : Fin d → ℂ := ∑ k, c k • η k z
  have hHa (c : Fin n → ℂ) (j : Fin n) : H c (a j) 0 = c j := by
    simp [H, Finset.sum_apply, hηa, Pi.single_apply]
  have hH (c : Fin n → ℂ) : ContDiff ℝ ∞ (H c) := ContDiff.sum fun k _ => (hη k).const_smul (c k)
  have hHlim (c : Fin n → ℂ) : Tendsto (H c) (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ =>
      (hηs k).is_zero_at_infty.const_smul (c k)
  have hHD (c : Fin n → ℂ) (z : ℂ) : sphereOperator (H c) z +
      firstScale d (∏ k, (z - a k)) (∑ k, c k • g k z) = 0 := by
    have h1 (k) : DifferentiableAt ℝ (η k) z := (hη k).differentiable (by simp) z
    have h2 : sphereOperator (H c) z = ∑ k, c k • sphereOperator (η k) z := by
      rw [sphereOperator, (HasFDerivAt.fun_sum fun k _ =>
        (h1 k).hasFDerivAt.const_smul (c k) : HasFDerivAt (H c) _ z).fderiv]
      simp [Finset.smul_sum, sphereOperator, smul_add, Finset.sum_add_distrib, smul_comm Complex.I]
    rw [h2, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← smul_zero (c k), hηg k z, smul_add]
    congr 1
    funext i
    simp only [firstScale_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    exacts [mul_left_comm _ _ _, rfl]
  refine ⟨Border.ofComplex (Complex.I • ·) n 0 g (fun _ => Fin.elim0) 0, n, 0, g, _, 0, rfl,
    fun _ _ i => i.elim0, fun j => ?_, hempty.elim, fun _ _ _ _ => funext hempty.elim,
    fun _ _ _ => funext hempty.elim, fun f hf y => ?_⟩
  · change (if (j.modNat : ℕ) = 0 then g j.divNat else Complex.I • g j.divNat) ∈ _
    split_ifs
    exacts [hg _, ⟨(hg j.divNat).1.const_smul Complex.I,
      (hg j.divNat).2.smul_left (f := fun _ => Complex.I)⟩]
  -- the extended equation
  let Ψ (j : Fin (n * 2)) : ℂ → Fin d → ℂ :=
    if (j.modNat : ℕ) = 0 then g j.divNat else Complex.I • g j.divNat
  have hext (ξ : ℂ → Fin d → ℂ) (c : Fin n → ℂ) (q y : Fin (0 * 2) → ℝ) :
      (sphereOperator ξ + ∑ j, realCoordinates n c j • Ψ j, q) = (f, y) ↔
        ∀ z, sphereOperator ξ z + ∑ k, c k • g k z = f z := by
    rw [Prod.mk_inj, and_iff_left (funext hempty.elim), funext_iff]
    refine forall_congr' fun z => Eq.congr_left (congrArg (sphereOperator ξ z + ·) ?_)
    rw [Finset.sum_apply]
    refine (FarFloer.Taubes.sum_part _).trans (Finset.sum_congr rfl fun k _ => ?_)
    have h1 (x : Fin 2) : realCoordinates n c (part k x) =
        if (x : ℕ) = 0 then (c k).re else (c k).im := by
      change (if ((part k x).modNat : ℕ) = 0 then _ else _) = _
      rw [modNat_part, divNat_part]
    simp only [h1, Ψ, modNat_part, divNat_part]
    change (c k).re • g k z + (c k).im • Complex.I • g k z = c k • g k z
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  change ∃! x : (ℂ → Fin d → ℂ) × (Fin (n * 2) → ℝ), x.1 ∈ sphereSections d _ ∧
    (sphereOperator x.1 + ∑ j, x.2 j • Ψ j, _) = (f, y)
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have hPf : (fun z => firstScale d (∏ k, (z - a k)) (f z)) ∈ sphereTargets d :=
      ⟨hP.clm_apply hf.1, hf.2.mono fun z hz h => hz ((congrArg _ h).trans (map_zero _))⟩
    obtain ⟨w, hw, hwf, -⟩ := exists_sphereSolution (a := Fin.elim0)
      (Function.injective_of_subsingleton _) hPf Fin.elim0
    have hw0 : Tendsto w (cocompact ℂ) (𝓝 0) := by simpa [firstScale_one] using hw.2
    let c (k : Fin n) : ℂ := -w (a k) 0
    have hgc : (fun z => f z - ∑ k, c k • g k z) ∈ sphereTargets d := by
      have h := Finset.sum_induction (fun k => c k • g k) (· ∈ sphereTargets d)
        (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩) h0 (s := Finset.univ) fun k _ =>
          ⟨(hg k).1.const_smul (c k), (hg k).2.smul_left (f := fun _ => c k)⟩
      rw [show (fun z => f z - ∑ k, c k • g k z) = f - ∑ k, c k • g k from funext fun z => by simp]
      exact ⟨hf.1.sub h.1, hf.2.sub h.2⟩
    obtain ⟨ξ, hξ, hξg, hξw⟩ := exists_eq_firstScale ha (η := w + H c) (hw.1.add (hH c)) hgc
      (fun z => by
        rw [sphereOperator_add (hw.1.differentiable (by simp)) ((hH c).differentiable (by simp)),
          Pi.add_apply, hwf, eq_neg_of_add_eq_zero_left (hHD c z), map_sub, sub_eq_add_neg])
      fun k => by simp [hHa, c]
    refine ⟨(ξ, realCoordinates n c), ⟨hξ, ?_⟩, (hext _ _ _ _).2 fun z => ?_⟩
    · simpa [← hξw] using hw0.add (hHlim c)
    · rw [hξg, sub_add_cancel]
  · rintro ⟨ξ₁, x₁⟩ ⟨ξ₂, x₂⟩ ⟨hξ₁, h₁⟩ ⟨hξ₂, h₂⟩
    obtain ⟨c₁, rfl⟩ := (realCoordinates n).surjective x₁
    obtain ⟨c₂, rfl⟩ := (realCoordinates n).surjective x₂
    replace h₁ := (hext _ _ _ _).1 h₁
    replace h₂ := (hext _ _ _ _).1 h₂
    have hδ : ContDiff ℝ ∞ fun z => ξ₁ z - ξ₂ z := hξ₁.1.sub hξ₂.1
    have hPδ : ContDiff ℝ ∞ fun z => firstScale d (∏ k, (z - a k)) (ξ₁ z - ξ₂ z) := hP.clm_apply hδ
    have h3 := eq_zero_of_sphereOperator_eq_zero (d := d) (a := Fin.elim0)
      (Function.injective_of_subsingleton _)
      (ξ := (fun z => firstScale d (∏ k, (z - a k)) (ξ₁ z - ξ₂ z)) + H (c₂ - c₁))
      ⟨hPδ.add (hH _), ?_⟩ (funext fun z => ?_) fun k => k.elim0
    · have h4 : c₂ = c₁ := sub_eq_zero.1 (funext fun j => by
        have h5 : ∏ k, (a j - a k) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
        simpa [hHa, firstScale_apply, h5] using congrFun (congrFun h3 (a j)) 0)
      subst h4
      refine congrArg (·, _) (Continuous.ext_on ((finite_range a).countable.dense_compl ℝ)
        hξ₁.1.continuous hξ₂.1.continuous fun z hz => sub_eq_zero.1 ?_)
      have h5 : ∏ k, (z - a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ h =>
        hz ⟨k, (sub_eq_zero.1 h).symm⟩
      have h6 : firstScale d (∏ k, (z - a k)) (ξ₁ z - ξ₂ z) = 0 := by
        simpa [H] using congrFun h3 z
      rw [← firstScale_inv_apply h5 (ξ₁ z - ξ₂ z), h6, map_zero]
    · simpa [firstScale_one] using (hξ₁.2.sub hξ₂.2).add (hHlim (c₂ - c₁))
    · have h4 := congrFun (sphereOperator_add (hδ.differentiable (by simp))
        (hξ₂.1.differentiable (by simp))) z
      rw [show (fun z => ξ₁ z - ξ₂ z) + ξ₂ = ξ₁ from funext fun z => sub_add_cancel _ _] at h4
      rw [sphereOperator_add (hPδ.differentiable (by simp)) ((hH _).differentiable (by simp)),
        Pi.add_apply, sphereOperator_firstScale (hδ.differentiable (by simp) z)
          (differentiable_prod a z), eq_neg_of_add_eq_zero_left (hHD _ z), ← sub_eq_add_neg,
        ← map_sub]
      refine (congrArg _ ?_).trans (map_zero _)
      have h5 := (h₁ z).trans (h₂ z).symm
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [h4, Pi.add_apply] at h5
      linear_combination (norm := module) h5

end HeegaardFloer.SphereSplicing
