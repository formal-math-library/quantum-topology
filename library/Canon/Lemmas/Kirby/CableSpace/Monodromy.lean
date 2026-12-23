/-
Monodromies of coverings over closed curves and over a disc with holes.
-/
import Canon.Lemmas.CWComplex.CoveringBaseChange
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The monodromy round the rim of a disc with holes

Let `q : F → A` be a covering with commutative group `G`.  A closed curve `f : ℝ → A` of period
one has lifts, and each lift `L` satisfies `L (x + 1) = t • L x` for one element `t` of `G`, the
monodromy, which only depends on the curve up to homotopy.  Over a disc less small discs with
centres on the real axis the monodromy of the rim is the product of the monodromies of the holes:
the covering is trivial over the upper and over the lower half, and the differences of the two
trivialisations on the segments between the holes telescope.

## Main results

* `IsQuotientCoveringMap.exists_monodromy`, `IsQuotientCoveringMap.monodromy_eq_of_homotopy`.
* `IsQuotientCoveringMap.monodromy_rim_eq_prod`: the rim of a disc with holes.
-/

open Set Topology Complex

noncomputable section

universe u

namespace IsQuotientCoveringMap

variable {F A G : Type u} [TopologicalSpace F] [TopologicalSpace A] {q : F → A} [CommGroup G]
  [MulAction G F]

/-- A map of a contractible space lifts to every covering. -/
theorem exists_lift_of_contractibleSpace (hq : IsQuotientCoveringMap q G) {U : Type*}
    [TopologicalSpace U] [ContractibleSpace U] (f : C(U, A)) :
    ∃ σ : C(U, F), ∀ u, q (σ u) = f u := by
  obtain ⟨u₀, ⟨H⟩⟩ := id_nullhomotopic U
  obtain ⟨e, he⟩ := hq.surjective (f u₀)
  let K : C(unitInterval × U, A) := f.comp H.symm.toContinuousMap
  have hK₀ : ∀ u, K (0, u) = q ((ContinuousMap.const U e) u) := fun u => by
    simp [K, he]
  refine ⟨(hq.isCoveringMap.liftHomotopy K (.const U e) hK₀).comp
    ((ContinuousMap.const U (1 : unitInterval)).prodMk (ContinuousMap.id U)), fun u => ?_⟩
  refine (congrFun (hq.isCoveringMap.liftHomotopy_lifts K (.const U e) hK₀) (1, u)).trans ?_
  simp [K]

/-- **The monodromy of a closed curve** of period one. -/
theorem exists_monodromy (hq : IsQuotientCoveringMap q G) (f : C(ℝ, A))
    (hf : Function.Periodic f 1) :
    ∃ (L : C(ℝ, F)) (t : G), (∀ x, q (L x) = f x) ∧ ∀ x, L (x + 1) = t • L x := by
  obtain ⟨L, hL⟩ := hq.exists_lift_of_contractibleSpace f
  obtain ⟨t, ht⟩ := Topology.RelCWComplex.exists_smul_eq_of_comp_eq hq L
    (L.comp ⟨fun x => x + 1, by fun_prop⟩) (fun x => by simp [hL, hf x])
  exact ⟨L, t, hL, fun x => (ht x).symm⟩

/-- An element which fixes a point is the unit. -/
theorem eq_of_smul_eq_smul (hq : IsQuotientCoveringMap q G) {g g' : G} {x : F}
    (h : g • x = g' • x) : g = g' :=
  hq.isCancelSMul.right_cancel' g g' x h

/-- **Homotopic closed curves have the same monodromy.** -/
theorem monodromy_eq_of_homotopy (hq : IsQuotientCoveringMap q G) (H : C(unitInterval × ℝ, A))
    (hH : ∀ s x, H (s, x + 1) = H (s, x)) {L L' : C(ℝ, F)} {t t' : G}
    (hL : ∀ x, q (L x) = H (0, x)) (ht : ∀ x, L (x + 1) = t • L x)
    (hL' : ∀ x, q (L' x) = H (1, x)) (ht' : ∀ x, L' (x + 1) = t' • L' x) : t = t' := by
  have := hq.toContinuousConstSMul
  set Φ := hq.isCoveringMap.liftHomotopy H L (fun x => (hL x).symm)
  have hΦ : ∀ s x, q (Φ (s, x)) = H (s, x) := fun s x =>
    congrFun (hq.isCoveringMap.liftHomotopy_lifts H L _) (s, x)
  have hΦ₀ : ∀ x, Φ (0, x) = L x := fun x => hq.isCoveringMap.liftHomotopy_zero H L _ x
  have hshift : ∀ s x, Φ (s, x + 1) = t • Φ (s, x) := fun s x => by
    obtain ⟨g, hg⟩ := Topology.RelCWComplex.exists_smul_eq_of_comp_eq hq
      (⟨fun s => t • Φ (s, x), by fun_prop⟩ : C(unitInterval, F))
      ⟨fun s => Φ (s, x + 1), by fun_prop⟩
      (fun s => by simp [hΦ, hH, hq.map_smul])
    have h0 := hg 0
    simp only [ContinuousMap.coe_mk, hΦ₀, ht] at h0
    have : g = 1 := hq.eq_of_smul_eq_smul (h0.trans (one_smul G _).symm)
    rw [← show g • (t • Φ (s, x)) = Φ (s, x + 1) from hg s, this, one_smul]
  obtain ⟨g, hg⟩ := Topology.RelCWComplex.exists_smul_eq_of_comp_eq hq
    (⟨fun x => Φ (1, x), by fun_prop⟩ : C(ℝ, F)) L' (fun x => by simp [hΦ, hL'])
  refine hq.eq_of_smul_eq_smul (x := L' 0) ?_
  rw [← ht' 0, ← hg (0 + 1), ← hg 0]
  simp only [ContinuousMap.coe_mk]
  rw [hshift, smul_smul, smul_smul, mul_comm]

/-- A curve which runs in `U` and then in `V`: its monodromy is the quotient of the differences of
the two sections at its corners. -/
theorem monodromy_eq_div (hq : IsQuotientCoveringMap q G) {K : Type*} [TopologicalSpace K]
    (κ : K → A) {U V : Set K} (σ : C(U, F)) (τ : C(V, F)) (hσ : ∀ z, q (σ z) = κ z)
    (hτ : ∀ z, q (τ z) = κ z) (γ : C(ℝ, K)) (hγ : Function.Periodic γ 1)
    (hU : ∀ x ∈ Icc (0 : ℝ) (1 / 2), γ x ∈ U) (hV : ∀ x ∈ Icc (1 / 2 : ℝ) 1, γ x ∈ V) {g g' : G}
    (hg : ∀ h₁ h₂, τ ⟨γ 0, h₁⟩ = g • σ ⟨γ 0, h₂⟩)
    (hg' : ∀ h₁ h₂, τ ⟨γ (1 / 2), h₁⟩ = g' • σ ⟨γ (1 / 2), h₂⟩) {L : C(ℝ, F)} {t : G}
    (hL : ∀ x, q (L x) = κ (γ x)) (ht : ∀ x, L (x + 1) = t • L x) : t = g * g'⁻¹ := by
  have : Nonempty ↥(Icc (0 : ℝ) (1 / 2)) := ⟨⟨0, by norm_num⟩⟩
  have : Nonempty ↥(Icc (1 / 2 : ℝ) 1) := ⟨⟨1, by norm_num⟩⟩
  have hp : PreconnectedSpace ↥(Icc (0 : ℝ) (1 / 2)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hp' : PreconnectedSpace ↥(Icc (1 / 2 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨c, hc⟩ := Topology.RelCWComplex.exists_smul_eq_of_comp_eq hq
    (⟨fun x => σ ⟨γ x.1, hU x x.2⟩, by fun_prop⟩ : C(↥(Icc (0 : ℝ) (1 / 2)), F))
    ⟨fun x => L x.1, by fun_prop⟩ (fun x => by simp [hσ, hL])
  obtain ⟨d, hd⟩ := Topology.RelCWComplex.exists_smul_eq_of_comp_eq hq
    (⟨fun x => τ ⟨γ x.1, hV x x.2⟩, by fun_prop⟩ : C(↥(Icc (1 / 2 : ℝ) 1), F))
    ⟨fun x => L x.1, by fun_prop⟩ (fun x => by simp [hτ, hL])
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hm' : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
  have e0 : c • σ ⟨γ 0, hU 0 h0⟩ = L 0 := hc ⟨0, h0⟩
  have e1 : d • τ ⟨γ 1, hV 1 h1⟩ = L 1 := hd ⟨1, h1⟩
  have hγ1 : γ 1 = γ 0 := by simpa using hγ 0
  have hV0 : γ 0 ∈ V := hγ1 ▸ hV 1 h1
  have hcd : d * g' = c := by
    have e2 : c • σ ⟨γ (1 / 2), hU _ hm⟩ = d • τ ⟨γ (1 / 2), hV _ hm'⟩ :=
      (hc ⟨1 / 2, hm⟩).trans (hd ⟨1 / 2, hm'⟩).symm
    rw [hg' _ (hU _ hm), smul_smul] at e2
    exact (hq.eq_of_smul_eq_smul e2).symm
  have e3 : τ ⟨γ 1, hV 1 h1⟩ = g • σ ⟨γ 0, hU 0 h0⟩ := by
    rw [show (⟨γ 1, hV 1 h1⟩ : V) = ⟨γ 0, hV0⟩ from Subtype.ext hγ1, hg _ (hU 0 h0)]
  have h := ht 0
  rw [zero_add, ← e1, e3, ← e0, smul_smul, smul_smul] at h
  have h' := hq.eq_of_smul_eq_smul h
  rw [← hcd] at h'
  calc t = t * (d * g') * (d * g')⁻¹ := by group
    _ = d * g * (d * g')⁻¹ := by rw [← h']
    _ = g * g'⁻¹ := by rw [mul_inv]; group; simp [mul_comm]

/-- The upper (`ε = 1`) and lower (`ε = -1`) half of a disc with holes on the real axis is
contractible. -/
theorem contractibleSpace_half {a : ℕ} (c : Fin a → ℝ) {R r : ℝ} (hR : 0 ≤ R)
    (hin : ∀ j, |c j| + r ≤ R) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ContractibleSpace
      ↥{z : {z : ℂ // ‖z‖ ≤ R ∧ ∀ j, r ≤ ‖z - c j‖} | 0 ≤ ε * z.1.im} := by
  let U := ↥{z : {z : ℂ // ‖z‖ ≤ R ∧ ∀ j, r ≤ ‖z - c j‖} | 0 ≤ ε * z.1.im}
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- the point of the arc over `x`, and the points of the vertical segment below it
  let arc : ℝ → ℝ := fun x => Real.sqrt (R ^ 2 - x ^ 2)
  have harc : ∀ (x y s : ℝ), x ^ 2 + y ^ 2 ≤ R ^ 2 → 0 ≤ ε * y → 0 ≤ s → s ≤ 1 →
      (∀ j, r ≤ ‖(⟨x, y⟩ : ℂ) - c j‖) →
      (‖(⟨x, (1 - s) * y + s * (ε * arc x)⟩ : ℂ)‖ ≤ R ∧
        ∀ j, r ≤ ‖(⟨x, (1 - s) * y + s * (ε * arc x)⟩ : ℂ) - c j‖) ∧
        0 ≤ ε * ((1 - s) * y + s * (ε * arc x)) := by
    intro x y s hxy hy hs hs1 hj
    have ha : arc x ^ 2 = R ^ 2 - x ^ 2 := Real.sq_sqrt (by nlinarith)
    have ha0 : 0 ≤ arc x := Real.sqrt_nonneg _
    have hya : ε * y ≤ arc x := Real.le_sqrt_of_sq_le (by nlinarith)
    have hv : ε * ((1 - s) * y + s * (ε * arc x)) = ε * y + s * (arc x - ε * y) := by
      linear_combination (s * arc x) * hεε
    set v := (1 - s) * y + s * (ε * arc x)
    have hv1 : ε * y ≤ ε * v := by rw [hv]; nlinarith
    have hv2 : ε * v ≤ arc x := by rw [hv]; nlinarith
    have hsq : y ^ 2 ≤ v ^ 2 := by nlinarith [mul_self_le_mul_self hy hv1]
    refine ⟨⟨?_, fun j => (hj j).trans ?_⟩, hy.trans hv1⟩
    · rw [Complex.norm_def, Real.sqrt_le_left hR, Complex.normSq_mk]
      nlinarith [mul_self_le_mul_self (hy.trans hv1) hv2]
    · rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im]
      nlinarith
  have htop : ∀ x : ℝ, |x| ≤ R → (‖(⟨x, ε * arc x⟩ : ℂ)‖ ≤ R ∧
      ∀ j, r ≤ ‖(⟨x, ε * arc x⟩ : ℂ) - c j‖) ∧ 0 ≤ ε * (ε * arc x) := by
    intro x hx
    have ha : arc x ^ 2 = R ^ 2 - x ^ 2 :=
      Real.sq_sqrt (sub_nonneg.2 (by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2))
    have hn : ‖(⟨x, ε * arc x⟩ : ℂ)‖ = R := by
      rw [Complex.norm_def, Complex.normSq_mk,
        show x * x + ε * arc x * (ε * arc x) = R ^ 2 by linear_combination (arc x ^ 2) * hεε + ha]
      exact Real.sqrt_sq hR
    refine ⟨⟨hn.le, fun j => ?_⟩, ?_⟩
    · calc r ≤ R - |c j| := by linarith [hin j]
        _ = ‖(⟨x, ε * arc x⟩ : ℂ)‖ - ‖(c j : ℂ)‖ := by rw [hn, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ _ := norm_sub_norm_le _ _
    · rw [← mul_assoc, hεε, one_mul]
      exact Real.sqrt_nonneg _
  have hre : ∀ z : U, |z.1.1.re| ≤ R := fun z => (Complex.abs_re_le_norm _).trans z.1.2.1
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hpf : ∀ z : U, z.1.1.re ^ 2 + z.1.1.im ^ 2 ≤ R ^ 2 := fun z => by
    have h := pow_le_pow_left₀ (norm_nonneg _) z.1.2.1 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith
  have hcre : Continuous fun z : U => z.1.1.re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hcim : Continuous fun z : U => z.1.1.im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hcarc : Continuous arc := Real.continuous_sqrt.comp (by fun_prop)
  have hs : Continuous fun p : unitInterval × U => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous fun p : unitInterval × U => p.2.1.1.re := hcre.comp continuous_snd
  have hy : Continuous fun p : unitInterval × U => p.2.1.1.im := hcim.comp continuous_snd
  let up : C(U, U) :=
    ⟨fun z => ⟨⟨⟨z.1.1.re, ε * arc z.1.1.re⟩, (htop _ (hre z)).1⟩, (htop _ (hre z)).2⟩,
      ((hmk.comp (f := fun z : U => (z.1.1.re, ε * arc z.1.1.re))
        (hcre.prodMk (continuous_const.mul (hcarc.comp hcre)))).subtype_mk
        _).subtype_mk _⟩
  have h₁ : (ContinuousMap.id U).Homotopic up := ⟨{
    toFun := fun p =>
      ⟨⟨⟨p.2.1.1.re, (1 - (p.1 : ℝ)) * p.2.1.1.im + p.1 * (ε * arc p.2.1.1.re)⟩,
        (harc _ _ _ (hpf p.2) p.2.2 p.1.2.1 p.1.2.2 (fun j => p.2.1.2.2 j)).1⟩,
        (harc _ _ _ (hpf p.2) p.2.2 p.1.2.1 p.1.2.2 (fun j => p.2.1.2.2 j)).2⟩
    continuous_toFun := ((hmk.comp (f := fun p : unitInterval × U =>
      (p.2.1.1.re, (1 - (p.1 : ℝ)) * p.2.1.1.im + p.1 * (ε * arc p.2.1.1.re)))
      (hx.prodMk (((continuous_const.sub hs).mul hy).add
        (hs.mul (continuous_const.mul (hcarc.comp hx)))))).subtype_mk _).subtype_mk _
    map_zero_left := fun z => Subtype.ext (Subtype.ext (by simp))
    map_one_left := fun z => Subtype.ext (Subtype.ext (by simp [up])) }⟩
  have hle : ∀ p : unitInterval × U, |(1 - (p.1 : ℝ)) * p.2.1.1.re| ≤ R := fun p => by
    rw [abs_mul, abs_of_nonneg (by linarith [p.1.2.2] : (0 : ℝ) ≤ 1 - p.1)]
    nlinarith [hre p.2, abs_nonneg p.2.1.1.re, p.1.2.1]
  let base : U := ⟨⟨⟨0, ε * arc 0⟩, (htop 0 (by simpa using hR)).1⟩,
    (htop 0 (by simpa using hR)).2⟩
  have h₂ : up.Homotopic (ContinuousMap.const U base) := ⟨{
    toFun := fun p =>
      ⟨⟨⟨(1 - (p.1 : ℝ)) * p.2.1.1.re, ε * arc ((1 - (p.1 : ℝ)) * p.2.1.1.re)⟩,
        (htop _ (hle p)).1⟩, (htop _ (hle p)).2⟩
    continuous_toFun := ((hmk.comp (f := fun p : unitInterval × U =>
      ((1 - (p.1 : ℝ)) * p.2.1.1.re, ε * arc ((1 - (p.1 : ℝ)) * p.2.1.1.re)))
      (((continuous_const.sub hs).mul hx).prodMk
        (continuous_const.mul
          (hcarc.comp ((continuous_const.sub hs).mul hx))))).subtype_mk _).subtype_mk _
    map_zero_left := fun z => Subtype.ext (Subtype.ext (by simp [up]))
    map_one_left := fun z => Subtype.ext (Subtype.ext (by simp [base])) }⟩
  have : Nonempty U := ⟨base⟩
  exact (contractible_iff_id_nullhomotopic U).2 ⟨_, h₁.trans h₂⟩

/-- **The rim of a disc with holes.**  For holes with centres `c 0 < c 1 < …` on the real axis,
a covering with commutative group has on the rim the product of the monodromies of the holes. -/
theorem monodromy_rim_eq_prod (hq : IsQuotientCoveringMap q G) {a : ℕ} (c : Fin a → ℝ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hin : ∀ j, |c j| + r ≤ R)
    (hsep : ∀ i j, i < j → c i + r ≤ c j - r)
    (κ : C({z : ℂ // ‖z‖ ≤ R ∧ ∀ j, r ≤ ‖z - c j‖}, A))
    (rim : C(ℝ, {z : ℂ // ‖z‖ ≤ R ∧ ∀ j, r ≤ ‖z - c j‖}))
    (hrim : ∀ x, (rim x : ℂ) = R * exp ((2 * Real.pi * x : ℝ) * I))
    (hole : Fin a → C(ℝ, {z : ℂ // ‖z‖ ≤ R ∧ ∀ j, r ≤ ‖z - c j‖}))
    (hhole : ∀ j x, (hole j x : ℂ) = c j + r * exp ((2 * Real.pi * x : ℝ) * I))
    {L : C(ℝ, F)} {t : G} (hL : ∀ x, q (L x) = κ (rim x)) (ht : ∀ x, L (x + 1) = t • L x)
    {M : Fin a → C(ℝ, F)} {s : Fin a → G} (hM : ∀ j x, q (M j x) = κ (hole j x))
    (hs : ∀ j x, M j (x + 1) = s j • M j x) : t = ∏ j, s j := by
  classical
  set K := {z : ℂ // ‖z‖ ≤ R ∧ ∀ j, r ≤ ‖z - c j‖}
  let U : Set K := {z | 0 ≤ (1 : ℝ) * (z : ℂ).im}
  let V : Set K := {z | 0 ≤ (-1 : ℝ) * (z : ℂ).im}
  have : ContractibleSpace U := contractibleSpace_half c hR.le hin (Or.inl rfl)
  have : ContractibleSpace V := contractibleSpace_half c hR.le hin (Or.inr rfl)
  obtain ⟨σ, hσ⟩ := hq.exists_lift_of_contractibleSpace
    (κ.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(U, A))
  obtain ⟨τ, hτ⟩ := hq.exists_lift_of_contractibleSpace
    (κ.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(V, A))
  -- the differences of the sections on the real axis
  have hex : ∀ z : K, ∃ g : G, ∀ h₁ h₂, τ ⟨z, h₁⟩ = g • σ ⟨z, h₂⟩ := fun z => by
    by_cases h : z ∈ V ∧ z ∈ U
    · obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1
        ((hτ ⟨z, h.1⟩).trans (hσ ⟨z, h.2⟩).symm)
      exact ⟨g, fun _ _ => hg.symm⟩
    · exact ⟨1, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose δ hδ using hex
  let pt : ∀ x : ℝ, |x| ≤ R → (∀ j, r ≤ |x - c j|) → K := fun x h₁ h₂ =>
    ⟨x, by simpa using h₁, fun j => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact h₂ j⟩
  have hptU : ∀ x h₁ h₂, pt x h₁ h₂ ∈ U := fun x _ _ => by simp [pt, U]
  have hptV : ∀ x h₁ h₂, pt x h₁ h₂ ∈ V := fun x _ _ => by simp [pt, V]
  -- the difference is constant on each segment
  have hseg : ∀ x y, x ≤ y → (∀ z ∈ Icc x y, |z| ≤ R ∧ ∀ j, r ≤ |z - c j|) →
      ∀ h₁ h₂ h₁' h₂', δ (pt x h₁ h₂) = δ (pt y h₁' h₂') := by
    intro x y hxy hz h₁ h₂ h₁' h₂'
    have := Subtype.preconnectedSpace (isPreconnected_Icc (a := x) (b := y))
    have : Nonempty ↥(Icc x y) := ⟨⟨x, left_mem_Icc.2 hxy⟩⟩
    have hpc : Continuous fun z : ↥(Icc x y) => pt z (hz z z.2).1 (hz z z.2).2 :=
      (continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    obtain ⟨g, hg⟩ := Topology.RelCWComplex.exists_smul_eq_of_comp_eq hq
      (⟨fun z => σ ⟨pt z (hz z z.2).1 (hz z z.2).2, hptU _ (hz z z.2).1 (hz z z.2).2⟩,
        by fun_prop⟩ :
        C(↥(Icc x y), F))
      ⟨fun z => τ ⟨pt z (hz z z.2).1 (hz z z.2).2, hptV _ (hz z z.2).1 (hz z z.2).2⟩, by fun_prop⟩
      (fun z => by simp [hσ, hτ])
    have key : ∀ (z : ↥(Icc x y)) h h', δ (pt z h h') = g := fun z h h' =>
      hq.eq_of_smul_eq_smul
        ((hδ (pt z h h') (hptV _ h h') (hptU _ h h')).symm.trans (hg z).symm)
    exact (key ⟨x, left_mem_Icc.2 hxy⟩ h₁ h₂).trans (key ⟨y, right_mem_Icc.2 hxy⟩ h₁' h₂').symm
  -- the marked points
  have hexp : ∀ x : ℝ, exp ((2 * Real.pi * x : ℝ) * I) =
      ⟨Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x)⟩ := fun x =>
    Complex.ext (exp_ofReal_mul_I_re _) (exp_ofReal_mul_I_im _)
  have hper : ∀ x : ℝ, exp ((2 * Real.pi * (x + 1) : ℝ) * I) =
      exp ((2 * Real.pi * x : ℝ) * I) := fun x => by
    rw [hexp, hexp, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsin : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ Real.sin (2 * Real.pi * x) := fun x hx =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2])
  have hsin' : ∀ x ∈ Icc (1 / 2 : ℝ) 1, Real.sin (2 * Real.pi * x) ≤ 0 := fun x hx => by
    rw [← neg_nonneg, ← Real.sin_sub_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2])
  have e0 : exp ((2 * Real.pi * (0 : ℝ) : ℝ) * I) = ((1 : ℝ) : ℂ) := by simp
  have eh : exp ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) * I) = ((-1 : ℝ) : ℂ) := by
    rw [show (2 * Real.pi * (1 / 2 : ℝ)) = Real.pi by ring, Complex.exp_pi_mul_I]
    simp
  have hRc : ∀ j z, R ≤ |z| → r ≤ |z - c j| := fun j z hz => by
    linarith [hin j, abs_sub_abs_le_abs_sub z (c j)]
  have hpR : |R| ≤ R ∧ ∀ j, r ≤ |R - c j| := ⟨(abs_of_pos hR).le, fun j => hRc j R (le_abs_self R)⟩
  have hnR : |-R| ≤ R ∧ ∀ j, r ≤ |-R - c j| :=
    ⟨by rw [abs_neg, abs_of_pos hR], fun j => hRc j _ (by rw [abs_neg]; exact le_abs_self R)⟩
  have hpj : ∀ i : Fin a, (|c i + r| ≤ R ∧ ∀ j, r ≤ |c i + r - c j|) ∧
      (|c i - r| ≤ R ∧ ∀ j, r ≤ |c i - r - c j|) := fun i => by
    have := abs_le.1 (le_refl |c i|)
    refine ⟨⟨abs_le.2 ⟨by linarith [hin i], by linarith [hin i]⟩, fun j => ?_⟩,
      abs_le.2 ⟨by linarith [hin i], by linarith [hin i]⟩, fun j => ?_⟩ <;>
    · rcases lt_trichotomy i j with h | rfl | h
      · rw [abs_of_nonpos (by linarith [hsep i j h])]; linarith [hsep i j h]
      · simp [abs_of_nonneg hr]
      · rw [abs_of_nonneg (by linarith [hsep j i h])]; linarith [hsep j i h]
  -- the monodromies of the rim and of the holes
  have htR : t = δ (pt R hpR.1 hpR.2) * (δ (pt (-R) hnR.1 hnR.2))⁻¹ := by
    have e0' : rim 0 = pt R hpR.1 hpR.2 := Subtype.ext (by rw [hrim, e0]; simp [pt])
    have eh' : rim (1 / 2) = pt (-R) hnR.1 hnR.2 := Subtype.ext (by rw [hrim, eh]; simp [pt])
    refine hq.monodromy_eq_div κ σ τ hσ hτ rim (fun x => Subtype.ext ?_) (fun x hx => ?_)
      (fun x hx => ?_) ?_ ?_ hL ht
    · rw [hrim, hrim, hper]
    · simp only [U, K, Set.mem_ofPred_eq, hrim, hexp]
      simpa using mul_nonneg hR.le (hsin x hx)
    · simp only [V, K, Set.mem_ofPred_eq, hrim, hexp]
      simpa using mul_nonpos_of_nonneg_of_nonpos hR.le (hsin' x hx)
    · rw [← e0']; exact hδ (rim 0)
    · rw [← eh']; exact hδ (rim (1 / 2))
  have hsj : ∀ j, s j = δ (pt (c j + r) (hpj j).1.1 (hpj j).1.2) *
      (δ (pt (c j - r) (hpj j).2.1 (hpj j).2.2))⁻¹ := fun j => by
    have e0' : hole j 0 = pt (c j + r) (hpj j).1.1 (hpj j).1.2 :=
      Subtype.ext (by rw [hhole, e0]; simp [pt])
    have eh' : hole j (1 / 2) = pt (c j - r) (hpj j).2.1 (hpj j).2.2 :=
      Subtype.ext (by rw [hhole, eh]; simp [pt, sub_eq_add_neg])
    refine hq.monodromy_eq_div κ σ τ hσ hτ (hole j) (fun x => Subtype.ext ?_) (fun x hx => ?_)
      (fun x hx => ?_) ?_ ?_ (hM j) (hs j)
    · rw [hhole, hhole, hper]
    · simp only [U, K, Set.mem_ofPred_eq, hhole, hexp]
      simpa using mul_nonneg hr (hsin x hx)
    · simp only [V, K, Set.mem_ofPred_eq, hhole, hexp]
      simpa using mul_nonpos_of_nonneg_of_nonpos hr (hsin' x hx)
    · rw [← e0']; exact hδ (hole j 0)
    · rw [← eh']; exact hδ (hole j (1 / 2))
  -- telescope
  let d : ℕ → G := fun k => match k with
    | 0 => δ (pt (-R) hnR.1 hnR.2)
    | k + 1 => if h : k < a then δ (pt (c ⟨k, h⟩ + r) (hpj ⟨k, h⟩).1.1 (hpj ⟨k, h⟩).1.2) else 1
  have hgap : ∀ j : Fin a, δ (pt (c j - r) (hpj j).2.1 (hpj j).2.2) = d j := by
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change _ = δ (pt (-R) hnR.1 hnR.2)
      refine (hseg (-R) (c ⟨0, hk⟩ - r) (neg_le_of_abs_le (hpj _).2.1)
        (fun z hz => ⟨?_, fun j => ?_⟩)
        hnR.1 hnR.2 (hpj _).2.1 (hpj _).2.2).symm
      · exact abs_le.2 ⟨hz.1, hz.2.trans (le_of_abs_le (hpj _).2.1)⟩
      · have : c ⟨0, hk⟩ ≤ c j := by
          rcases eq_or_lt_of_le (show (⟨0, hk⟩ : Fin a) ≤ j from Nat.zero_le _) with h | h
          · rw [h]
          · linarith [hsep _ _ h]
        rw [abs_of_nonpos (by linarith [hz.2])]
        linarith [hz.2]
    | succ k =>
      have hk' : k < a := by omega
      simp only [d, dif_pos hk']
      refine (hseg _ _ (by linarith [hsep ⟨k, hk'⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)])
        (fun z hz => ?_) (hpj ⟨k, hk'⟩).1.1 (hpj ⟨k, hk'⟩).1.2 (hpj _).2.1 (hpj _).2.2).symm
      refine ⟨abs_le.2 ⟨(neg_le_of_abs_le (hpj _).1.1).trans hz.1,
        hz.2.trans (le_of_abs_le (hpj _).2.1)⟩, fun j => ?_⟩
      rcases le_or_gt j.1 k with h | h
      · have : c j ≤ c ⟨k, hk'⟩ := by
          rcases eq_or_lt_of_le (show j ≤ ⟨k, hk'⟩ from h) with h | h
          · rw [h]
          · linarith [hsep _ _ h]
        rw [abs_of_nonneg (by linarith [hz.1])]
        linarith [hz.1]
      · have : c ⟨k + 1, hk⟩ ≤ c j := by
          rcases eq_or_lt_of_le (show (⟨k + 1, hk⟩ : Fin a) ≤ j from h) with h | h
          · rw [h]
          · linarith [hsep _ _ h]
        rw [abs_of_nonpos (by linarith [hz.2])]
        linarith [hz.2]
  have hlast : δ (pt R hpR.1 hpR.2) = d a := by
    cases a with
    | zero =>
      change _ = δ (pt (-R) hnR.1 hnR.2)
      exact (hseg (-R) R (by linarith) (fun z hz => ⟨abs_le.2 hz, fun j => j.elim0⟩) hnR.1 hnR.2
        hpR.1 hpR.2).symm
    | succ k =>
      have hk : k < k + 1 := Nat.lt_succ_self k
      simp only [d, dif_pos hk]
      refine (hseg _ R (le_of_abs_le (hpj _).1.1) (fun z hz => ⟨abs_le.2
        ⟨(neg_le_of_abs_le (hpj _).1.1).trans hz.1, hz.2⟩, fun j => ?_⟩)
        (hpj ⟨k, hk⟩).1.1 (hpj ⟨k, hk⟩).1.2 hpR.1 hpR.2).symm
      have : c j ≤ c ⟨k, hk⟩ := by
        rcases eq_or_lt_of_le (show j ≤ ⟨k, hk⟩ from Nat.le_of_lt_succ j.2) with h | h
        · rw [h]
        · linarith [hsep _ _ h]
      rw [abs_of_nonneg (by linarith [hz.1])]
      linarith [hz.1]
  have hsd : ∀ j : Fin a, s j = d (j + 1) / d j := fun j => by
    rw [hsj, hgap, div_eq_mul_inv]
    simp [d, j.2]
  rw [htR, hlast, Finset.prod_congr rfl (fun j _ => hsd j),
    Fin.prod_univ_eq_prod_range (fun k => d (k + 1) / d k) a, Finset.prod_range_div,
    div_eq_mul_inv]

end IsQuotientCoveringMap
