/-
A field along the pages of an open book that crosses an arc of a page.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PositiveTriple

/-!
# Fields across an arc of a page

An arc of a page of an open book in an oriented three-manifold has a positive side: that of the
vectors which follow the turning field and the velocity of the arc in a positive triple.

## Main results

* `FurtherProofs.ContactClass.exists_arcField`: a smooth field tangent to the pages that crosses
  the arc to its positive side, given near the ends of the arc.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {B : Set M} {π : M → ℂ}

/-- Two vectors are independent if a linear map kills the second one only. -/
theorem linearIndependent_pair_of_map {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (d : V →ₗ[ℝ] W) {u v : V} (hu : d u ≠ 0) (hv : d v = 0) (hv' : v ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have h1 := congrArg d h
  rw [map_add, map_smul, map_smul, hv, smul_zero, add_zero, map_zero] at h1
  obtain rfl := (smul_eq_zero.1 h1).resolve_right hu
  rw [zero_smul, zero_add] at h
  exact ⟨rfl, (smul_eq_zero.1 h).resolve_right hv'⟩

/-- The velocity of a curve. -/
def arcVelocity (c : ℝ → M) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s (1 : ℝ)

/-- The velocity of a smooth curve is continuous. -/
theorem continuousAt_arcVelocity {c : ℝ → M} {U : Set ℝ} (hU : IsOpen U)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ c U) {s : ℝ} (hs : s ∈ U) :
    ContinuousAt (fun t => (⟨c t, arcVelocity c t⟩ : TangentBundle (𝓡 3) M)) s := by
  have h1 : Continuous fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ => (1 : ℝ)).2
      (contDiff_const (n := ∞))).continuous
  have h2 := ((hc.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).comp
    h1.continuousOn fun t ht => ht).continuousAt (hU.mem_nhds hs)
  refine h2.congr ?_
  filter_upwards [hU.mem_nhds hs] with t ht
  simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hU ht]
  rfl

variable [T2Space M]

/-- Near a point of a page every vector, moved along a field that turns the pages, extends to a
smooth field tangent to the pages. -/
theorem exists_local_pageField (hB : IsClosed B)
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1)
    {τ : (x : M) → TangentSpace (𝓡 3) x}
    (hτ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, τ x⟩ : TangentBundle (𝓡 3) M))
    (hτπ : ∀ x ∉ B, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (τ x)) = Complex.I * π x)
    {x₀ : M} (hx₀ : x₀ ∉ B) (h1 : π x₀ = -1) (w : TangentSpace (𝓡 3) x₀) :
    ∃ U ∈ 𝓝 x₀, ∃ v : (x : M) → TangentSpace (𝓡 3) x, (∃ a : ℝ, v x₀ = w + a • τ x₀) ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) U ∧
      ∀ x ∈ U, x ∉ B → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (v x)) = 0 := by
  have hπc : ContinuousOn π Bᶜ := fun x hx => (hsm x hx).1.continuousAt.continuousWithinAt
  let U : Set M := Bᶜ ∩ {x | (π x).re < 0}
  have hU : IsOpen U := hπc.isOpen_inter_preimage hB.isOpen_compl
    (isOpen_lt Complex.continuous_re continuous_const)
  let φ : M → ℝ := fun x => (π x).im
  have hφ : ∀ x ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ x := fun x hx =>
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x (hsm x hx.1).1
  have hφd : ∀ x ∈ U, ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x v =
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x v).im := fun x hx v => by
    have h := mfderiv_comp_apply (g := Complex.imCLM) (f := π) x Complex.imCLM.mdifferentiableAt
      ((hsm x hx.1).1.mdifferentiableAt (by simp)) v
    rw [Complex.imCLM.mfderiv_eq] at h
    exact h
  obtain ⟨σ, hσ, hσ₀⟩ := exists_contMDiff_vectorField_eq (𝓡 3) w
  let a : M → ℝ := fun x => -((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x (σ x)) * (π x).re⁻¹)
  have ha : ∀ x ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ a x := fun x hx => by
    have h1 := Manifold.contMDiffAt_mfderiv_apply (hφ x hx) (hσ x)
    have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (π y).re⁻¹) x :=
      (contDiffAt_inv ℝ (show (π x).re ≠ 0 from hx.2.ne)).contMDiffAt.comp x
        (Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp x (hsm x hx.1).1)
    exact (h1.mul h2).neg
  refine ⟨U, hU.mem_nhds ⟨hx₀, by simp [h1]⟩, fun x => σ x + a x • τ x,
    ⟨a x₀, congrArg (· + a x₀ • τ x₀) hσ₀⟩,
    fun x hx => ((hσ x).add_section ((ha x hx).smul_section (hτ x))).contMDiffWithinAt,
    fun x hx hxB => ?_⟩
  -- on the half circle the angle is a function of its imaginary part
  let F : ℝ → ℂ := fun y => ((-√(1 - y ^ 2) : ℝ) : ℂ) + y * Complex.I
  have hsq : ∀ y ∈ U, (π y).re ^ 2 = 1 - (π y).im ^ 2 := fun y hy => by
    have h := (hsm y hy.1).2
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at h
    linarith
  have hF : π =ᶠ[𝓝 x] F ∘ φ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h := hy.2
    refine Complex.ext ?_ (by simp [F, φ])
    simp only [F, φ, comp_apply]
    rw [← hsq y hy, Real.sqrt_sq_eq_abs, abs_of_neg hy.2]
    simp
  have hFd : DifferentiableAt ℝ F (φ x) := by
    have h : 1 - φ x ^ 2 ≠ 0 := by
      rw [← hsq x hx]
      exact pow_ne_zero 2 hx.2.ne
    refine DifferentiableAt.add ?_ (Complex.ofRealCLM.differentiableAt.mul_const Complex.I)
    have h' : DifferentiableAt ℝ (fun y : ℝ => 1 - y ^ 2) (φ x) := by fun_prop
    exact Complex.ofRealCLM.differentiableAt.comp (φ x) (h'.sqrt h).neg
  have hz : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x (σ x + a x • τ x)) = 0 := by
    have h2 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x (τ x)) = (π x).re :=
      (hφd x hx (τ x)).trans ((congrArg Complex.im (hτπ x hxB)).trans (by simp))
    have h3 : (π x).re ≠ 0 := LT.lt.ne hx.2
    rw [map_add, map_smul]
    change (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x (σ x)) +
      a x * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x (τ x)) = 0
    rw [h2, neg_mul, mul_assoc, inv_mul_cancel₀ h3, mul_one, add_neg_cancel]
  rw [hF.mfderiv_eq]
  refine (mfderiv_comp_apply x hFd.mdifferentiableAt ((hφ x hx).mdifferentiableAt (by simp))
    (σ x + a x • τ x)).trans ?_
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) F (φ x)) hz).trans (map_zero _)

/-- **A field across an arc of a page.**  A field that is tangent to the pages and crosses the arc
to the positive side near its ends goes on to such a field along the whole arc. -/
theorem exists_arcField [CompactSpace M] (hB : IsClosed B)
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1)
    {τ : (x : M) → TangentSpace (𝓡 3) x}
    (hτ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, τ x⟩ : TangentBundle (𝓡 3) M))
    (hτπ : ∀ x ∉ B, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (τ x)) = Complex.I * π x)
    {c : ℝ → M} (hcc : ContinuousOn c (Icc 0 1)) (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ c (Ioo 0 1))
    (hc' : ∀ s ∈ Ioo (0 : ℝ) 1, arcVelocity c s ≠ 0) (hinj : InjOn c (Icc 0 1))
    (hpage : ∀ s ∈ Ioo (0 : ℝ) 1, π (c s) = -1 ∧ c s ∉ B)
    {O A : Set M} (hO : IsOpen O) (hA : IsClosed A) (hAO : A ⊆ O) (h0 : c 0 ∈ O) (h1 : c 1 ∈ O)
    {W : (x : M) → TangentSpace (𝓡 3) x}
    (hW : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) O)
    (hWπ : ∀ x ∈ O, x ∉ B → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (W x)) = 0)
    (hWc : ∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ O →
      IsPositiveTriple o (c s) (τ (c s)) (arcVelocity c s) (W (c s))) :
    ∃ v : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x ∉ B, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (v x)) = 0) ∧ (∀ x ∈ A, v x = W x) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, IsPositiveTriple o (c s) (τ (c s)) (arcVelocity c s) (v (c s)) := by
  refine (exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
    (fun x => {u | (x ∉ B → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x u) = 0) ∧ (x ∈ A → u = W x) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, c s = x → IsPositiveTriple o x (τ x) (arcVelocity c s) u})
    (fun x => ?_) (fun x₀ => ?_)).elim fun v hv =>
      ⟨v, v.contMDiff, fun x hx => (hv x).1 hx, fun x hx => (hv x).2.1 hx,
        fun s hs => (hv _).2.2 s hs rfl⟩
  · rintro u ⟨hu₁, hu₂, hu₃⟩ u' ⟨hu₁', hu₂', hu₃'⟩ a b ha hb hab
    refine ⟨fun hx => ?_, fun hx => ?_, fun s hs hx => ?_⟩
    · change mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (a • u + b • u') = _
      rw [map_add, map_smul, map_smul]
      change a • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x u) +
        b • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x u') = 0
      rw [hu₁ hx, hu₁' hx, smul_zero, smul_zero, add_zero]
    · rw [hu₂ hx, hu₂' hx]
      exact Convex.combo_self hab (W x)
    · obtain ⟨l, hl, -⟩ := exists_isPositiveTriple_iff o (τ x) (arcVelocity c s)
      exact (hl _).2 (convex_halfSpace_gt l.isLinear 0 ((hl u).1 (hu₃ s hs hx))
        ((hl u').1 (hu₃' s hs hx)) ha hb hab)
  · by_cases hx₀ : x₀ ∈ O
    · refine ⟨O, hO.mem_nhds hx₀, W, hW, fun y hy => ⟨hWπ y hy, fun _ => rfl, ?_⟩⟩
      rintro s hs rfl
      exact hWc s hs hy
    have hcomp : IsCompact (c '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hcc
    by_cases hx₁ : x₀ ∈ c '' Icc 0 1
    · obtain ⟨s₀, hs₀, rfl⟩ := hx₁
      have hs₀' : s₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs₀.1 fun h => hx₀ (h ▸ h0), lt_of_le_of_ne hs₀.2 fun h => hx₀ (h ▸ h1)⟩
      obtain ⟨hπ₀, hB₀⟩ := hpage s₀ hs₀'
      obtain ⟨l, hl, hlτ, -, hl0⟩ :=
        exists_isPositiveTriple_iff o (τ (c s₀)) (arcVelocity c s₀)
      have hli : LinearIndependent ℝ ![τ (c s₀), arcVelocity c s₀] := by
        refine linearIndependent_pair_of_map (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (c s₀)).toLinearMap
          (fun h => ?_) ?_ (hc' s₀ hs₀')
        · have h2 := (hτπ _ hB₀).symm.trans h
          rw [hπ₀] at h2
          exact (mul_ne_zero Complex.I_ne_zero (by simp) : Complex.I * -1 ≠ 0) h2
        · have h3 := mfderiv_comp_apply s₀ ((hsm _ hB₀).1.mdifferentiableAt (by simp))
            ((hc.contMDiffAt (isOpen_Ioo.mem_nhds hs₀')).mdifferentiableAt (by simp)) (1 : ℝ)
          have h4 : π ∘ c =ᶠ[𝓝 s₀] fun _ => -1 := by
            filter_upwards [isOpen_Ioo.mem_nhds hs₀'] with s hs using (hpage s hs).1
          rw [h4.mfderiv_eq, mfderiv_const] at h3
          exact h3.symm
      obtain ⟨w, hw⟩ : ∃ w, 0 < l w := by
        by_contra! h
        refine hl0 hli (LinearMap.ext fun w => le_antisymm (h w) ?_)
        have := h (-w)
        rw [map_neg] at this
        exact neg_nonpos.1 this
      obtain ⟨U, hU, v, ⟨a, hva⟩, hv, hvπ⟩ := exists_local_pageField hB hsm hτ hτπ hB₀ hπ₀ w
      have hpos : IsPositiveTriple o (c s₀) (τ (c s₀)) (arcVelocity c s₀) (v (c s₀)) := by
        rw [hl, hva, map_add, map_smul, hlτ, smul_zero, add_zero]
        exact hw
      have hcs := (hc.contMDiffAt (isOpen_Ioo.mem_nhds hs₀')).continuousAt
      have hev := IsPositiveTriple.eventually
        (hτ.continuous.continuousAt.comp hcs) (continuousAt_arcVelocity isOpen_Ioo hc hs₀')
        ((hv.continuousOn.continuousAt hU).comp hcs) hpos
      obtain ⟨S, hS, hSo, hsS⟩ := mem_nhds_iff.1 hev
      have hK : IsCompact (c '' (Icc 0 1 \ S)) :=
        (isCompact_Icc.diff hSo).image_of_continuousOn (hcc.mono sdiff_subset)
      refine ⟨U ∩ ((c '' (Icc 0 1 \ S))ᶜ ∩ Aᶜ), inter_mem hU
        ((hK.isClosed.isOpen_compl.inter hA.isOpen_compl).mem_nhds
          ⟨?_, fun h => hx₀ (hAO h)⟩), v, hv.mono inter_subset_left, fun y hy =>
        ⟨hvπ y hy.1, fun h => absurd h hy.2.2, ?_⟩⟩
      · rintro ⟨s, ⟨hs, hsS'⟩, he⟩
        exact hsS' (hinj hs hs₀ he ▸ hsS)
      · rintro s hs rfl
        by_contra h
        exact hy.2.1 ⟨s, ⟨Ioo_subset_Icc_self hs, fun hsS' => h (hS hsS')⟩, rfl⟩
    · refine ⟨(c '' Icc 0 1)ᶜ ∩ Aᶜ, (hcomp.isClosed.isOpen_compl.inter hA.isOpen_compl).mem_nhds
        ⟨hx₁, fun h => hx₀ (hAO h)⟩, fun _ => 0, ?_, fun y hy => ⟨fun _ => map_zero _,
          fun h => absurd h hy.2, fun s hs h => absurd ⟨s, Ioo_subset_Icc_self hs, h⟩ hy.1⟩⟩
      exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)).contMDiffOn

end FurtherProofs.ContactClass
