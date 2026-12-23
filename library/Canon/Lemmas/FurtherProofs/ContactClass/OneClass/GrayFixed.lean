/-
Contact isotopies along a path, and Gray stability with a fixed point.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherProofs.ContactClass.CommonGerm.GermIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.ContactFlow
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.FormCoordinates

/-!
# Gray stability with a fixed point

On a closed contact manifold an isotopy that multiplies the contact form by positive functions can
move a point along any given path, without moving anything far from the path: a combination of
contact fields, with coefficients that depend on the time, has the velocity of the path on the path.
The isotopy of Gray's theorem, followed by the inverse of such an isotopy, fixes a given point.

## Main results

* `ContactClass.exists_contactIsotopy_along`: contact isotopies along a path.
* `ContactClass.exists_isotopy_fixing_pullback_eq_smul`: Gray stability with a fixed point.
-/

open Set Filter Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Type*} [Fintype K]

/-- A one-form on a linear combination. -/
theorem apply_sum_smul (a : E [⋀^Fin 1]→L[ℝ] ℝ) (r : K → ℝ) (u : K → E) :
    a ![∑ k, r k • u k] = ∑ k, r k * a ![u k] := by
  simp only [← GrayTrick.toLinear_apply, map_sum, map_smul, smul_eq_mul]

/-- A two-form with a linear combination in its first place. -/
theorem apply_sum_smul_left (D : E [⋀^Fin 2]→L[ℝ] ℝ) (r : K → ℝ) (u : K → E) (v : E) :
    D ![∑ k, r k • u k, v] = ∑ k, r k * D ![u k, v] :=
  (congrArg (fun ζ : E [⋀^Fin 1]→L[ℝ] ℝ => ζ ![v]) (map_sum D.curryLeft _ _)).trans (by
    simp only [map_smul, ContinuousAlternatingMap.sum_apply]
    rfl)

/-- Vectors are told apart by a one-form `a` and a two-form `D` that is non-degenerate on the
kernel of `a`. -/
theorem eq_of_apply_eq {a : E [⋀^Fin 1]→L[ℝ] ℝ} {D : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hD : ∀ u, a ![u] = 0 → (∀ v, a ![v] = 0 → D ![u, v] = 0) → u = 0) {u w : E}
    (h0 : a ![u] = a ![w]) (h1 : ∀ v, a ![v] = 0 → D ![u, v] = D ![w, v]) : u = w := by
  refine sub_eq_zero.1 (hD _ ?_ fun v hv => ?_)
  · simp only [← GrayTrick.toLinear_apply, map_sub] at h0 ⊢
    rw [h0, sub_self]
  · refine (congrArg (fun ζ : E [⋀^Fin 1]→L[ℝ] ℝ => ζ ![v]) (map_sub D.curryLeft u w)).trans ?_
    exact sub_eq_zero.2 (h1 v hv)

end Linear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The Lie derivative of a one-form along a contact field, with the differential of the function
as a form. -/
theorem IsContactField.extDeriv_add_differential {h m : M → ℝ} {e : (x : M) → TangentSpace (𝓡 3) x}
    (he : IsContactField α h m e) (hα : Manifold.IsSmoothForm (𝓡 3) α) (x : M)
    (v : TangentSpace (𝓡 3) x) : Manifold.extDeriv (𝓡 3) α x ![e x, v] +
      Manifold.differential (𝓡 3) h x ![v] = m x * α x ![v] :=
  (congrArg (_ + ·) (Manifold.differential_apply ((he.contMDiff hα).mdifferentiable (by simp) x)
    v)).trans (he.extDeriv_add x v)

/-- A combination of contact fields with constant coefficients is a contact field. -/
theorem IsContactField.sum (hα : Manifold.IsSmoothForm (𝓡 3) α) {K : Type*} [Fintype K]
    {h m : K → M → ℝ} {e : K → (x : M) → TangentSpace (𝓡 3) x}
    (he : ∀ k, IsContactField α (h k) (m k) (e k)) (a : K → ℝ) :
    IsContactField α (fun x => ∑ k, a k * h k x) (fun x => ∑ k, a k * m k x)
      fun x => ∑ k, a k • e k x where
  contMDiff_field := ContMDiff.sum_section fun k _ =>
    contMDiff_const.smul_section (he k).contMDiff_field
  contMDiff_multiplier := contMDiff_finsetSum fun k _ =>
    contMDiff_const.mul (he k).contMDiff_multiplier
  apply_eq x := (apply_sum_smul (E := Space3) (α x) a fun k => e k x).trans
    (Finset.sum_congr rfl fun k _ => congrArg (a k * ·) ((he k).apply_eq x))
  extDeriv_add x v := by
    have h1 : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (h k) := fun k => (he k).contMDiff hα
    refine (congrArg₂ (· + ·) (apply_sum_smul_left (E := Space3) (Manifold.extDeriv (𝓡 3) α x) a
      (fun k => e k x) v) ((Manifold.differential_apply ((contMDiff_finsetSum fun k _ =>
        contMDiff_const.mul (h1 k)).mdifferentiable (by simp) x) v).symm.trans
          (differential_sum_mul h1 a x v))).trans ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← (he k).extDeriv_add_differential hα, mul_add]
    rfl

/-- **A contact field is determined by its function**: its value at a point depends only on the
value and the differential of the function there. -/
theorem IsContactField.eq_of_apply_eq {h m : M → ℝ} {e : (x : M) → TangentSpace (𝓡 3) x}
    (he : IsContactField α h m e) (hα : IsContactForm o α) {x : M} {w : TangentSpace (𝓡 3) x}
    (h0 : α x ![w] = h x) (h1 : ∀ v, Manifold.extDeriv (𝓡 3) α x ![w, v] +
      Manifold.differential (𝓡 3) h x ![v] = 0) : e x = w := by
  refine ContactClass.eq_of_apply_eq (E := Space3) (nondegenerate_of_isContactForm hα x).2
    ((he.apply_eq x).trans h0.symm) fun v hv => ?_
  have h2 := he.extDeriv_add_differential hα.1 x v
  rw [show α x ![v] = 0 from hv, mul_zero] at h2
  exact (eq_neg_of_add_eq_zero_left h2).trans (eq_neg_of_add_eq_zero_left (h1 v)).symm

/-- A combination of vector fields with coefficients that depend on the time is smooth in the time
and the point. -/
theorem contMDiff_sum_smul_field {K : Type*} [Fintype K] {b : K → ℝ → ℝ}
    (hb : ∀ k, ContDiff ℝ ∞ (b k)) {e : K → (x : M) → TangentSpace (𝓡 3) x}
    (he : ∀ k, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle (𝓡 3) M)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞ fun p : ℝ × M =>
      (⟨p.2, ∑ k, b k p.1 • e k p.2⟩ : TangentBundle (𝓡 3) M) := by
  let J := 𝓘(ℝ, ℝ).prod (𝓡 3)
  let W : K → (p : ℝ × M) → TangentSpace J p := fun k p => ((0 : ℝ), e k p.2)
  have hW : ∀ k, ContMDiff J J.tangent ∞ fun p => (⟨p, W k p⟩ : TangentBundle J (ℝ × M)) := by
    intro k
    have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent) ∞
        fun t : ℝ => (⟨t, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact (contMDiff_equivTangentBundleProd_symm.comp
      ((h0.comp contMDiff_fst).prodMk ((he k).comp contMDiff_snd)) :)
  have h1 : ContMDiff J J.tangent ∞ fun p =>
      (⟨p, ∑ k, b k p.1 • W k p⟩ : TangentBundle J (ℝ × M)) :=
    ContMDiff.sum_section fun k _ => ((hb k).contMDiff.comp contMDiff_fst).smul_section (hW k)
  refine ((contMDiff_snd.contMDiff_tangentMap (m := ∞) le_rfl).comp h1).congr fun p => ?_
  refine congrArg (fun v => (⟨p.2, v⟩ : TangentBundle (𝓡 3) M)) ?_
  exact (Prod.snd_sum (f := fun k => b k p.1 • ((0 : ℝ), (e k p.2 : Space3)))).symm.trans
    (congrArg (fun L : ℝ × Space3 →L[ℝ] Space3 => L (∑ k, b k p.1 • (W k p : ℝ × Space3)))
      mfderiv_snd).symm

variable [T2Space M] [CompactSpace M]

/-- **The isotopy of a contact field that depends on the time**: it follows the curves with the
velocity of the field, and multiplies the form by positive numbers. -/
theorem exists_isotopy_of_fields (hα : Manifold.IsSmoothForm (𝓡 3) α) {K : Type*} [Fintype K]
    {h m : K → M → ℝ} {e : K → (x : M) → TangentSpace (𝓡 3) x}
    (he : ∀ k, IsContactField α (h k) (m k) (e k)) {b : K → ℝ → ℝ} (hb : ∀ k, ContDiff ℝ ∞ (b k))
    (hb0 : ∀ k, ∀ t ∉ Icc (0 : ℝ) 1, b k t = 0) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ γ : ℝ → M, (∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ k, b k s • e k (γ s)))) →
          ∀ t, ψ t (γ 0) = γ (Real.smoothTransition t)) ∧
      ∀ t x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
        α (ψ t x) ![mfderiv (𝓡 3) (𝓡 3) (ψ t) x v] = r * α x ![v] := by
  have hV := contMDiff_sum_smul_field hb fun k => (he k).contMDiff_field
  let V : ℝ → M → Space3 := fun s x => ∑ k, b k s • e k x
  obtain ⟨φ, hφ, hφ0, hvel, ψ, hψ, hψe⟩ := GrayTrick.exists_flow (V := V) hV fun t ht x =>
    Finset.sum_eq_zero fun k _ => by rw [hb0 k t ht]; exact zero_smul ℝ _
  have hσ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨ψ, hψ, fun γ hγ t => ?_, fun t x => ?_⟩
  · rw [hψe]
    exact Manifold.eqOn_of_velocity hV (a := -2) (b := 3) (t₀ := 0) (by norm_num)
      (fun s hs => hvel s hs (γ 0)) (fun s _ => hγ s) (hφ0 _)
      ⟨lt_of_lt_of_le (by norm_num) (hσ t).1, (hσ t).2.trans_lt (by norm_num)⟩
  · rw [show ⇑(ψ t) = φ (Real.smoothTransition t) from funext (hψe t)]
    let μ : ℝ → ℝ := fun s => ∑ k, b k s * m k (φ s x)
    have hμ : Continuous μ := continuous_finsetSum _ fun k _ => (hb k).continuous.mul
      ((he k).contMDiff_multiplier.continuous.comp
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
    refine ⟨Real.exp (∫ s in (0 : ℝ)..Real.smoothTransition t, μ s), Real.exp_pos _, fun v => ?_⟩
    let P : ℝ → ℝ := fun s => α (φ s x) ![mfderiv (𝓡 3) (𝓡 3) (φ s) x v]
    let G : ℝ → ℝ := fun s => P s * Real.exp (-∫ u in (0 : ℝ)..s, μ u)
    have hG : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt G 0 s := fun s hs =>
      (((IsContactField.sum hα he fun k => b k s).hasDerivAt_apply_flow hα hφ
        (hvel s ⟨lt_of_lt_of_le (by norm_num) hs.1, hs.2.trans_lt (by norm_num)⟩) x v).mul
        (hμ.integral_hasStrictDerivAt 0 s).hasDerivAt.neg.exp).congr_deriv (by ring)
    have h0 : G (Real.smoothTransition t) = G 0 := constant_of_has_deriv_right_zero
      (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hG s (Ico_subset_Icc_self hs)).hasDerivWithinAt) _ (hσ t)
    have hP0 : P 0 = α x ![v] := by
      have key : ∀ φ : M → M, φ = id →
          α (φ x) ![mfderiv (𝓡 3) (𝓡 3) φ x v] = α x ![v] := by
        rintro _ rfl
        rw [mfderiv_id]
        rfl
      exact key _ (funext hφ0)
    simp only [G, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, hP0] at h0
    rw [← h0, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Contact isotopies along a path**: a path in an open set `O` of a closed contact manifold is
followed, run through a step, by an isotopy that fixes the points off `O` and multiplies the contact
form by positive numbers. -/
theorem exists_contactIsotopy_along (hα : IsContactForm o α) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) {O : Set M} (hO : IsOpen O)
    (hcO : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ O) : ∃ (φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (τ : ℝ → ℝ),
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) φ ∧ ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, ∀ x ∉ O, φ t x = x) ∧ (∀ t, φ t (c 0) = c (τ t)) ∧
      ∀ t x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
        α (φ t x) ![mfderiv (𝓡 3) (𝓡 3) (φ t) x v] = r * α x ![v] := by
  obtain ⟨N, a, h, ha, hh, hah⟩ := exists_path_functions hα.1 hc
  obtain ⟨B, hB, hcB, hBO⟩ := exists_compact_between (isCompact_Icc.image hc.continuous) hO
    (image_subset_iff.2 hcO)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := (⊤ : ℕ∞))
    (isCompact_Icc.image hc.continuous).isClosed hcB
  choose m e he using fun k => exists_isContactField hα (χ.contMDiff.mul (hh k))
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  -- the fields vanish off the open set and have the velocity of the path on the path
  have hoff : ∀ k, ∀ x ∉ O, e k x = 0 := fun k x hx => by
    have h0 : (χ * h k : M → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hB.isClosed.isOpen_compl.mem_nhds fun hx' => hx (hBO hx')] with y hy
      rw [Pi.mul_apply, hχ0 y hy, zero_mul]
    refine (he k).eq_of_apply_eq hα ?_ fun v => ?_
    · exact ((α x).map_coord_zero (0 : Fin 1) rfl).trans h0.self_of_nhds.symm
    · rw [CechDeRham.differential_congr h0, CechDeRham.differential_const]
      exact (add_zero _).trans ((Manifold.extDeriv (𝓡 3) α x).map_coord_zero (0 : Fin 2) rfl)
  have hon : ∀ t ∈ Icc (0 : ℝ) 1,
      ∑ k, a k t • e k (c t) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) := fun t ht => by
    have h1 : (fun x => ∑ k, a k t * (χ * h k : M → ℝ) x) =ᶠ[𝓝 (c t)] fun x =>
        ∑ k, a k t * h k x := by
      filter_upwards [nhds_le_nhdsSet (mem_image_of_mem c ht) hχ1] with y hy
      simp only [Pi.mul_apply, hy, one_mul]
    refine (IsContactField.sum hα.1 he fun k => a k t).eq_of_apply_eq hα ?_ fun v => ?_
    · exact (hah t).1.trans h1.self_of_nhds.symm
    · rw [CechDeRham.differential_congr h1]
      exact (hah t).2 v
  obtain ⟨φ, hφ, hγ, hr⟩ := exists_isotopy_of_fields hα.1 he (b := fun k s => deriv σ s * a k (σ s))
    (fun k => (contDiff_infty_iff_deriv.1 hσ).2.mul ((ha k).comp hσ)) fun k t ht => by
      have h1 : ∀ r, σ =ᶠ[𝓝 t] (fun _ => r) → deriv σ t = 0 := fun r h =>
        h.deriv_eq.trans (deriv_const t r)
      have h2 : deriv σ t = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht
        · exact h1 0 ((eventually_lt_nhds ht).mono fun s hs =>
            Real.smoothTransition.zero_of_nonpos hs.le)
        · exact h1 1 ((eventually_gt_nhds ht).mono fun s hs =>
            Real.smoothTransition.one_of_one_le hs.le)
      rw [h2, zero_mul]
  refine ⟨φ, σ ∘ σ, hφ, hσ.comp hσ, by simp [hσ0], by simp [hσ1], fun t => hσI _,
    fun t x hx => hγ (fun _ => x) (fun s => ?_) t, fun t => ?_, hr⟩
  · refine (hasMFDerivAt_const x s).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    exact ((one_smul ℝ _).trans (Finset.sum_eq_zero fun k _ => by
      rw [hoff k x hx]; exact smul_zero _)).symm
  · have h1 := hγ (c ∘ σ) (fun s => ?_) t
    · simpa [hσ0] using h1
    · refine ((hc.mdifferentiable (by simp) (σ s)).hasMFDerivAt.comp s
        ((hσ.differentiable (by simp) s).hasDerivAt.hasFDerivAt.hasMFDerivAt)).congr_mfderiv
          (ContinuousLinearMap.ext_ring ?_)
      have key : ∀ (L : ℝ →L[ℝ] Space3) (r : ℝ) (q : Fin N × Fin 3 → ℝ)
          (u : Fin N × Fin 3 → Space3), ∑ k, q k • u k = L 1 →
            L ((1 : ℝ) • r) = (1 : ℝ) • ∑ k, (r * q k) • u k := fun L r q u h => by
        simp only [mul_smul, ← Finset.smul_sum, h, ← map_smul, smul_eq_mul, mul_one]
      exact key _ _ _ _ (hon (σ s) (hσI s))

omit [T2Space M] [CompactSpace M] in
/-- **Gray stability with a fixed point**: isotopic contact structures are carried to each other by
an isotopy of the manifold that fixes a given point. -/
theorem exists_isotopy_fixing_pullback_eq_smul
    {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (h : IsContactIsotopic o α α') (w : M) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ψ t w = w) ∧ ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧
        Manifold.pullback (𝓡 3) (𝓡 3) (ψ 1) α' = fun x => f x • α x := by
  obtain ⟨θ, hθ, g, -, hg, hpull⟩ := exists_isotopy_pullback_eq_smul h
  obtain ⟨hc, ht, A, -, hA, rfl, rfl⟩ := h
  obtain ⟨φ, τ, hφ, hτ, hτ0, hτ1, -, -, hφc, hr⟩ := exists_contactIsotopy_along (hA 1)
    (c := fun t => θ t w) (hθ.1.comp (contMDiff_id.prodMk contMDiff_const)) isOpen_univ
    fun _ _ => mem_univ _
  have hθ0 : ∀ x, θ 0 x = x := fun x => by rw [hθ.2.1]; rfl
  let ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun t => (θ (τ t)).trans (φ t).symm
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => ψ p.1 p.2 := fun p =>
    (Manifold.contMDiffAt_symm_family hφ.1 BoundarylessManifold.isInteriorPoint).comp p
      (contMDiff_fst.prodMk
        (hθ.1.comp ((hτ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) p)
  have hφψ : ∀ t x, φ t (ψ t x) = θ (τ t) x := fun t x => (φ t).apply_symm_apply _
  have hψ1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ 1) := (ψ 1).contMDiff
  refine ⟨ψ, ⟨hψ, Diffeomorph.ext fun x => (φ 0).injective ?_, univ, isCompact_univ,
    fun t x hx => absurd (mem_univ x) hx⟩, fun t => (φ t).injective ?_, ?_⟩
  · refine (hφψ 0 x).trans ?_
    rw [hτ0, hθ0, hφ.2.1]
    rfl
  · exact (hφψ t w).trans ((hφc t).symm.trans (congrArg (φ t) (hθ0 w)))
  · have hval : ∀ (F : M → M) (x : M) (v : TangentSpace (𝓡 3) x),
        Manifold.pullback (𝓡 3) (𝓡 3) F (A 1) x ![v] = A 1 (F x) ![mfderiv (𝓡 3) (𝓡 3) F x v] :=
      fun F x v => (Manifold.pullback_apply F (A 1) x ![v]).trans
        (congrArg (A 1 (F x)) (funext fun i => by fin_cases i; rfl))
    have key : ∀ x, ∃ q : ℝ, 0 < q ∧ ∀ v : TangentSpace (𝓡 3) x,
        Manifold.pullback (𝓡 3) (𝓡 3) (ψ 1) (A 1) x ![v] = q * A 0 x ![v] := fun x => by
      obtain ⟨r, hr0, hr⟩ := hr 1 (ψ 1 x)
      refine ⟨r⁻¹ * g x, mul_pos (inv_pos.2 hr0) (hg x), fun v => ?_⟩
      have h1 : (φ 1 ∘ ψ 1 : M → M) = θ 1 := funext fun x => (hφψ 1 x).trans (by rw [hτ1])
      have h2 := hval (φ 1 ∘ ψ 1) x v
      rw [mfderiv_comp_apply x ((φ 1).contMDiff.mdifferentiableAt (by simp))
        (hψ1.mdifferentiableAt (by simp)) v] at h2
      have h3 := h2.trans (hr _)
      rw [h1, hpull] at h3
      rw [hval, mul_assoc, eq_inv_mul_iff_mul_eq₀ hr0.ne', ← h3]
      rfl
    choose q hq0 hq using key
    obtain ⟨m, R, hR⟩ := exists_isContactField (hA 0) (h := fun _ => 1) contMDiff_const
    refine ⟨q, (((hA 1).1.pullback hψ1).contMDiff_apply_vectorField hR.contMDiff_field).congr
      fun x => ?_, hq0, funext fun x => ?_⟩
    · rw [hq, hR.apply_eq, mul_one]
    · ext v
      obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, funext fun i => by fin_cases i; rfl⟩
      exact hq x u

end ContactClass
