/-
Local sections of the prequantum line bundle with the same ratios and connection forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFrame

/-!
# Sections with the same ratios and connection forms

Two vectors of local sections of the prequantum line bundle, without common zeros, with the same
ratios and the same connection form of one coordinate off a nowhere dense set, differ by a locally
constant factor.

## Main definitions

* `FurtherTheory.Faithful.IsSolutionAt`: the vectors of sections.
* `FurtherTheory.Faithful.ExtendsConstants`: functions that are locally constant on the irreducible
  locus are so everywhere.

## Main results

* `FurtherTheory.Faithful.eventually_eq_of_mfderiv_eq_zero`
* `FurtherTheory.Faithful.exists_ratio`: the locally constant factor.
-/

open FlatConnection QuantumRep.SUn Filter Function Set Topology
open scoped ComplexOrder Manifold ContDiff MatrixGroups Matrix

noncomputable section

namespace FurtherTheory.Faithful

/-- A function whose derivative vanishes on a dense set is locally constant. -/
theorem eventually_eq_of_mfderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {f : X → ℂ} {x : X}
    {s : Set X} (hs : Dense s) (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f y)
    (h0 : ∀ᶠ y in 𝓝 x, y ∈ s → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y = 0) : ∀ᶠ y in 𝓝 x, f y = f x := by
  set e := chartAt E x with he
  have hx : x ∈ e.source := mem_chart_source E x
  have h1 := (e.tendsto_symm hx).eventually (hf.and h0)
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1
    ((e.open_target.eventually_mem (e.map_source hx)).and h1)
  have hg : ∀ y ∈ Metric.ball (e x) r, ContDiffAt ℝ ∞ (f ∘ e.symm) y := fun y hy => by
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm y :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
        (e.open_target.mem_nhds (hB y hy).1)
    exact ((hB y hy).2.1.comp y h2).contDiffAt
  have hg0 : ∀ y ∈ Metric.ball (e x) r, fderiv ℝ (f ∘ e.symm) y = 0 := fun y hy => by
    have h2 : ContinuousAt (fderiv ℝ (f ∘ e.symm)) y :=
      ((hg y hy).fderiv_right (m := 0) (by simp)).continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (h2 : Tendsto _ _ _) tendsto_const_nhds ?_
    have h3 : ∃ᶠ y' in 𝓝 y, e.symm y' ∈ s := by
      have h4 := e.map_target (hB y hy).1
      have h5 := e.continuousAt h4
      rw [ContinuousAt, e.right_inv (hB y hy).1] at h5
      refine h5.frequently (((mem_closure_iff_frequently.1 (hs _)).and_eventually
        (e.open_source.mem_nhds h4)).mono fun z hz => ?_)
      rw [e.left_inv hz.2]
      exact hz.1
    refine (h3.and_eventually (Metric.isOpen_ball.mem_nhds hy)).mono fun y' hy' => ?_
    have h4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm y' :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
        (e.open_target.mem_nhds (hB y' hy'.2).1)
    have h5 := mfderiv_comp y' ((hB y' hy'.2).2.1.mdifferentiableAt (by simp))
      (h4.mdifferentiableAt (by simp))
    rw [(hB y' hy'.2).2.2 hy'.1, mfderiv_eq_fderiv] at h5
    exact h5.trans (ContinuousLinearMap.zero_comp _)
  filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).preimage_mem_nhds
    (Metric.ball_mem_nhds _ hr)] with y hy hy'
  have hc := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (e x) r).isPreconnected
    (fun y hy => ((hg y hy).differentiableAt (by simp)).differentiableWithinAt)
    (fun y hy => hg0 y hy) hy' (Metric.mem_ball_self hr)
  simpa only [comp_apply, e.left_inv hy, e.left_inv hx] using hc

variable {g n : ℕ} {d : ZMod n}

/-- The projection of the circle bundle is an open quotient map. -/
theorem isOpenQuotientMap_proj (Q : QuantumModuli g n d) : IsOpenQuotientMap Q.proj := by
  refine ⟨Q.isQuotientMap_proj.surjective, Q.isQuotientMap_proj.continuous, fun O hO => ?_⟩
  rw [← Q.isQuotientMap_proj.isOpen_preimage]
  have e : Q.proj ⁻¹' (Q.proj '' O) = ⋃ c : Circle, (fun p => c • p) ⁻¹' O := by
    ext p
    simp only [mem_preimage, mem_image, mem_iUnion, eq_comm (b := Q.proj p), Q.proj_eq_iff]
    exact ⟨fun ⟨q, hq, c, hc⟩ => ⟨c, hc ▸ hq⟩, fun ⟨c, hc⟩ => ⟨_, hc, c, rfl⟩⟩
  rw [e]
  exact isOpen_iUnion fun c => hO.preimage (continuous_const_smul c)

variable (g n d) in
/-- A continuous function on the moduli space that is locally constant near the irreducible classes
is locally constant. -/
def ExtendsConstants : Prop :=
  ∀ (f : SpecialUnitaryModuli g n d → ℂ) (U : Set (SpecialUnitaryModuli g n d)), IsOpen U →
    ContinuousOn f U → (∀ x ∈ U, x ∈ irreducibleModuli g n d → ∀ᶠ y in 𝓝 x, f y = f x) →
      ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x

variable (Q : QuantumModuli g n d) {m : ℕ}

/-- The vector `f` of sections of the line bundle has no zero at `x`, and off `D`, the zeros of its
coordinate `b`, it is the multiple of `c` by this coordinate, whose connection form is `β`. -/
structure IsSolutionAt (b : Fin m) (D : Set (SpecialUnitaryModuli g n d))
    (c : SpecialUnitaryModuli g n d → Fin m → ℂ)
    (β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ)
    (f : Q.Total → Fin m → ℂ)
    (x : SpecialUnitaryModuli g n d) : Prop where
  continuousAt : ∀ p, Q.proj p = x → ContinuousAt f p
  smul_eq : ∀ (u : Circle) (p : Q.Total), Q.proj p = x → (u : ℂ) • f (u • p) = f p
  ne_zero : ∀ p, Q.proj p = x → f p ≠ 0
  base_eq_zero : ∀ p, Q.proj p = x → x ∈ D → f p b = 0
  eq_smul : ∀ p, Q.proj p = x → x ∉ D → f p = f p b • c x
  cov_eq : ∀ p : IrrTotal Q, Q.proj p.1 = x → x ∉ D → ∀ v,
    Q.cov 1 (fun q => f q.1 b) p v = β (Q.projIrr p) (Q.dproj p v) * f p.1 b

variable {Q} {b : Fin m} {D : Set (SpecialUnitaryModuli g n d)}
  {c : SpecialUnitaryModuli g n d → Fin m → ℂ}
  {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
  {f f' : Q.Total → Fin m → ℂ}

/-- The distinguished coordinate is not zero off `D`. -/
theorem IsSolutionAt.base_ne_zero {x : SpecialUnitaryModuli g n d}
    (h : IsSolutionAt Q b D c β f x) {p : Q.Total} (hp : Q.proj p = x) (hx : x ∉ D) :
    f p b ≠ 0 := fun h0 => h.ne_zero p hp (by rw [h.eq_smul p hp hx, h0, zero_smul])

/-- The factor of proportionality of two vectors. -/
def factor (y : (Fin m → ℂ) × (Fin m → ℂ)) : ℂ :=
  (star y.2 ⬝ᵥ y.1) / (star y.2 ⬝ᵥ y.2)

/-- The factor of proportionality of a multiple. -/
theorem factor_smul {v : Fin m → ℂ} (hv : v ≠ 0) (a : ℂ) : factor (a • v, v) = a := by
  simp only [factor, dotProduct_smul, smul_eq_mul]
  exact mul_div_cancel_right₀ _ (mt dotProduct_star_self_eq_zero.1 hv)

/-- The factor of proportionality is smooth. -/
theorem contDiffAt_factor {y : (Fin m → ℂ) × (Fin m → ℂ)} (hy : y.2 ≠ 0) :
    ContDiffAt ℝ ∞ factor y := by
  have h1 : ContDiff ℝ ∞ fun y : (Fin m → ℂ) × (Fin m → ℂ) => star y.2 ⬝ᵥ y.1 :=
    ContDiff.sum fun i _ => (Complex.conjCLE.contDiff.comp
      ((contDiff_apply ℝ ℂ i).comp contDiff_snd)).mul ((contDiff_apply ℝ ℂ i).comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun y : (Fin m → ℂ) × (Fin m → ℂ) => star y.2 ⬝ᵥ y.2 :=
    h1.comp (contDiff_snd.prodMk contDiff_snd)
  exact h1.contDiffAt.mul (h2.contDiffAt.inv (mt dotProduct_star_self_eq_zero.1 hy))

/-- Two solutions of the same equations differ by a locally constant factor. -/
theorem exists_ratio (hD : Dense Dᶜ) (hext : ExtendsConstants g n d)
    {W : Set (SpecialUnitaryModuli g n d)} (hW : IsOpen W)
    (h : ∀ x ∈ W, IsSolutionAt Q b D c β f x) (h' : ∀ x ∈ W, IsSolutionAt Q b D c β f' x)
    (hs : ∀ p : IrrTotal Q, Q.proj p.1 ∈ W → ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞
      (fun q : IrrTotal Q => f q.1) p)
    (hs' : ∀ p : IrrTotal Q, Q.proj p.1 ∈ W → ContMDiffAt (𝓡 (moduliDim g n + 1))
      𝓘(ℝ, Fin m → ℂ) ∞ (fun q : IrrTotal Q => f' q.1) p) :
    ∃ l : SpecialUnitaryModuli g n d → ℂ, (∀ x ∈ W, l x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, l y = l x) ∧
      ∀ p, Q.proj p ∈ W → f p = l (Q.proj p) • f' p := by
  have ho := isOpenQuotientMap_proj Q
  let r : Q.Total → ℂ := fun p => factor (f p, f' p)
  have hc : ∀ p, Q.proj p ∈ W → ContinuousAt r p := fun p hp =>
    (contDiffAt_factor ((h' _ hp).ne_zero p rfl)).continuousAt.comp
      (((h _ hp).continuousAt p rfl).prodMk ((h' _ hp).continuousAt p rfl))
  have hfr : ∀ p, Q.proj p ∈ W → f p = r p • f' p := fun p hp => by
    refine tendsto_nhds_unique_of_frequently_eq ((h _ hp).continuousAt p rfl)
      ((hc p hp).smul ((h' _ hp).continuousAt p rfl)) ?_
    refine ((mem_closure_iff_frequently.1 ((ho.dense_preimage_iff.2 hD) p)).and_eventually
      (ho.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hp))).mono fun q hq => ?_
    have h1 := (h _ hq.2).eq_smul q rfl hq.1
    have h2 := (h' _ hq.2).eq_smul q rfl hq.1
    have h3 : f q = (f q b / f' q b) • f' q := by
      conv_rhs => arg 2; rw [h2]
      rw [smul_smul, div_mul_cancel₀ _ ((h' _ hq.2).base_ne_zero rfl hq.1), ← h1]
    have h4 : r q = f q b / f' q b := by
      simp only [r]
      conv_lhs => rw [h3]
      exact factor_smul ((h' _ hq.2).ne_zero q rfl) _
    rw [Pi.smul_apply', h4, ← h3]
  have hinv : ∀ p q, Q.proj p ∈ W → Q.proj p = Q.proj q → r q = r p := fun p q hp hpq => by
    obtain ⟨u, rfl⟩ := (Q.proj_eq_iff _ _).1 hpq
    have h1 : f p = r (u • p) • f' p := by
      rw [← (h _ hp).smul_eq u p rfl, hfr _ (hpq ▸ hp), smul_comm, (h' _ hp).smul_eq u p rfl]
    simp only [r]
    conv_rhs => rw [h1]
    exact (factor_smul ((h' _ hp).ne_zero p rfl) _).symm
  let l : SpecialUnitaryModuli g n d → ℂ := fun x => r (surjInv ho.surjective x)
  have hl : ∀ p, Q.proj p ∈ W → l (Q.proj p) = r p := fun p hp =>
    hinv p _ hp (surjInv_eq ho.surjective _).symm
  have hlc : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, l y = l x := by
    refine hext l W hW (fun x hx => ContinuousAt.continuousWithinAt ?_) fun x hx hxi => ?_
    · obtain ⟨p, rfl⟩ := ho.surjective x
      refine ho.continuousAt_comp_iff.1 ((hc p hx).congr ?_)
      filter_upwards [ho.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hx)] with q hq
      exact (hl q hq).symm
    · obtain ⟨q, hq⟩ := ho.surjective x
      let p : IrrTotal Q := ⟨q, hq ▸ hxi⟩
      have hπ : IsOpenMap fun q : IrrTotal Q => Q.proj q.1 :=
        ho.isOpenMap.comp ((isOpen_irreducibleModuli.preimage ho.continuous).isOpenMap_subtype_val)
      have hπc : Continuous fun q : IrrTotal Q => Q.proj q.1 :=
        ho.continuous.comp continuous_subtype_val
      have hev : ∀ᶠ q : IrrTotal Q in 𝓝 p, Q.proj q.1 ∈ W :=
        hπc.continuousAt.preimage_mem_nhds (hW.mem_nhds (hq ▸ hx))
      have h1 : ∀ᶠ q : IrrTotal Q in 𝓝 p, ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞
          (fun q : IrrTotal Q => r q.1) q := by
        filter_upwards [hev] with q hq
        exact (contDiffAt_factor ((h' _ hq).ne_zero q.1 rfl)).contMDiffAt.comp q
          ((hs q hq).prodMk_space (hs' q hq))
      have h2 := eventually_eq_of_mfderiv_eq_zero (hD.preimage hπ) h1 (by
        filter_upwards [hev, hev.eventually_nhds, h1] with q hq hev' hr hqD
        have hF : ∀ F : Q.Total → Fin m → ℂ, ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞
            (fun q : IrrTotal Q => F q.1) q → MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
              (fun q : IrrTotal Q => F q.1 b) q := fun F hF =>
          ((contDiff_apply ℝ ℂ b).contDiffAt.contMDiffAt.comp q hF).mdifferentiableAt (by simp)
        have e : (fun q : IrrTotal Q => f q.1 b) =ᶠ[𝓝 q] fun q => r q.1 * f' q.1 b := by
          filter_upwards [hev'] with q hq
          exact congrFun (hfr q.1 hq) b
        have h3 := e.mfderiv_eq (I := 𝓡 (moduliDim g n + 1)) (I' := 𝓘(ℝ, ℂ))
        ext v
        have h4 := (h _ hq).cov_eq q rfl hqD v
        have h5 := (h' _ hq).cov_eq q rfl hqD v
        simp only [QuantumModuli.cov, covDeriv] at h4 h5
        have h6 := ((hr.mdifferentiableAt (by simp)).hasMFDerivAt.mul
          (hF f' (hs' q hq)).hasMFDerivAt).mfderiv
        have h7 := congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => A v)
          (h3.trans h6)
        change (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
            (fun q : IrrTotal Q => f q.1 b) q v) : ℂ) =
          r q.1 * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
          (fun q : IrrTotal Q => f' q.1 b) q v) : ℂ) + f' q.1 b *
            (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q : IrrTotal Q => r q.1) q v) : ℂ)
          at h7
        have h8 : f q.1 b = r q.1 * f' q.1 b := congrFun (hfr q.1 hq) b
        refine (mul_eq_zero.1 (?_ : f' q.1 b * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
          (fun q : IrrTotal Q => r q.1) q v) : ℂ) = 0)).resolve_left
            ((h' _ hq).base_ne_zero rfl hqD)
        have key : ∀ {X X' R s s' l B t : ℂ}, X + t * s = B * s → X' + t * s' = B * s' →
            X = l * X' + s' * R → s = l * s' → s' * R = 0 := by
          intro X X' R s s' l B t h1 h2 h3 h4
          linear_combination h1 - l * h2 - h3 + (B - t) * h4
        exact key h4 h5 h7 h8)
      have h3 := hπ.image_mem_nhds (inter_mem h2 hev)
      rw [show Q.proj p.1 = x from hq] at h3
      filter_upwards [h3]
      rintro _ ⟨q', ⟨hq', hqW⟩, rfl⟩
      rw [hl _ hqW, ← hq, hl _ (hq ▸ hx)]
      exact hq'
  refine ⟨l, fun x hx => ⟨fun h0 => ?_, hlc x hx⟩, fun p hp => ?_⟩
  · obtain ⟨p, rfl⟩ := ho.surjective x
    refine (h _ hx).ne_zero p rfl ?_
    rw [hfr p hx, ← hl p hx, h0, zero_smul]
  · rw [hl p hp]
    exact hfr p hp

end FurtherTheory.Faithful

end
