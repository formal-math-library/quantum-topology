import Canon.Lemmas.FreeFermion.Suspension

/-!
# The loop of a suspension as a loop of degree one

The loop of a suspended pair is homotopic to the pair of the trigonometric loops
`(A + B)/2 + cos θ (A - B)/2 + sin θ Γ`, whose localizer needs no smoothing.
-/

namespace FreeFermion

open Matrix Finset Filter Topology
open scoped unitInterval

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {Y : Set X}
  {e : G.ι → ℤˣ} {n : Type} [Fintype n] [DecidableEq n]

/-- The trigonometric loop through `A` at angle `0` and `B` at angle `π`. -/
noncomputable def linHam (R : Rep (G.ext e) n) (A B : X → Matrix n n ℂ) (p : X × Circle) :
    Matrix n n ℂ :=
  (((1 + (p.2 : ℂ).re) / 2 : ℝ) : ℂ) • A p.1 + (((1 - (p.2 : ℂ).re) / 2 : ℝ) : ℂ) • B p.1 +
    ((p.2 : ℂ).im : ℂ) • R.gam

/-- The coefficients of the trigonometric loop. -/
noncomputable def linCoef (R : Rep (G.ext e) n) (A B : X → Matrix n n ℂ) (d : ℤ) (x : X) :
    Matrix n n ℂ :=
  if d = 0 then (1 / 2 : ℂ) • (A x + B x)
  else if d = 1 then (1 / 4 : ℂ) • (A x - B x) - (Complex.I / 2) • R.gam
  else if d = -1 then (1 / 4 : ℂ) • (A x - B x) + (Complex.I / 2) • R.gam
  else 0

/-- A combination of two Hamiltonians and the new generator is invertible if at a vanishing
coefficient of the generator it is a multiple of one of them. -/
lemma isUnit_combination {R : Rep (G.ext e) n} {A B : X → Matrix n n ℂ}
    (hA : IsHam R (extAct e τ) A) (hB : IsHam R (extAct e τ) B) (x : X) {a b c : ℝ}
    (h : c = 0 → (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0)) :
    IsUnit ((a : ℂ) • A x + (b : ℂ) • B x + (c : ℂ) • R.gam) := by
  refine isUnit_add_smul ((Phases.isHermitian_real_smul _ (hA.herm x)).add
    (Phases.isHermitian_real_smul _ (hB.herm x))) R.gam_mul_self ?_ ?_
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hA.gam_anticomm,
      hB.gam_anticomm, smul_neg]
    abel
  · by_cases hc : c = 0
    · right
      rcases h hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp only [hb, Complex.ofReal_zero, zero_smul, add_zero]
        exact (hA.unit x).smul (Units.mk0 (a : ℂ) (by exact_mod_cast ha))
      · simp only [ha, Complex.ofReal_zero, zero_smul, zero_add]
        exact (hB.unit x).smul (Units.mk0 (b : ℂ) (by exact_mod_cast hb))
    · exact Or.inl hc

/-- A point of the circle with vanishing imaginary part has real part `1` or `-1`. -/
lemma re_eq_of_im_eq_zero {z : Circle} (h : (z : ℂ).im = 0) :
    (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
  have hn := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply, h] at hn
  exact sq_eq_one_iff.1 (by linarith [sq ((z : ℂ).re)])

/-- The trigonometric loop is a Hamiltonian for the old data. -/
lemma isHam_linHam {R : Rep (G.ext e) n} {A B : X → Matrix n n ℂ}
    (hA : IsHam R (extAct e τ) A) (hB : IsHam R (extAct e τ) B) :
    IsHam R.forget (loopAct τ e) (linHam R A B) where
  continuous := by
    have := hA.continuous; have := hB.continuous
    unfold linHam
    fun_prop
  herm p := ((Phases.isHermitian_real_smul _ (hA.herm _)).add
    (Phases.isHermitian_real_smul _ (hB.herm _))).add (Phases.isHermitian_real_smul _ R.gam_herm)
  unit p := isUnit_combination hA hB p.1 fun h => by
    rcases re_eq_of_im_eq_zero h with hr | hr <;> simp [hr]
  equiv i p := by
    have ha := hA.equiv (some i) p.1
    have hb := hB.equiv (some i) p.1
    simp only [EquivAt, extAct, Option.elim, Symm.ext_anti, Symm.ext_c] at ha hb
    have him : ((circAct (e i) p.2 : Circle) : ℂ).im = ((e i : ℤ) : ℝ) * (p.2 : ℂ).im := by
      rw [← imSI_coe, imSI_circAct]; rfl
    simp only [EquivAt, linHam, loopAct, cj_add, cj_real_smul, Matrix.mul_add, Matrix.mul_smul,
      ContinuousMap.prodMap_apply, Prod.map_fst, Prod.map_snd, R.forget_gam, Matrix.add_mul,
      Matrix.smul_mul, re_circAct, him]
    rw [show R.forget.U i * cj (G.anti i) (A p.1) = _ from ha,
      show R.forget.U i * cj (G.anti i) (B p.1) = _ from hb]
    rcases Int.units_eq_one_or (e i) with he | he <;>
      rcases Int.units_eq_one_or (G.c i) with hc | hc <;>
      simp [he, hc, Rep.forget] <;> module

/-- The coefficients of the trigonometric loop form a band of width one. -/
lemma isCoef_linCoef {R : Rep (G.ext e) n} {A B : X → Matrix n n ℂ}
    (hA : IsHam R (extAct e τ) A) (hB : IsHam R (extAct e τ) B) :
    IsCoef R.forget τ e 1 (linCoef R A B) where
  continuous d := by
    have := hA.continuous; have := hB.continuous
    unfold linCoef
    split_ifs <;> fun_prop
  band d x hd := by
    have hd' : 1 < |d| := by exact_mod_cast hd
    unfold linCoef
    rw [if_neg, if_neg, if_neg] <;> rintro rfl <;> simp at hd'
  herm d x := by
    unfold linCoef
    rcases eq_or_ne d 0 with rfl | h0
    · simp [(hA.herm x).eq, (hB.herm x).eq]
    rcases eq_or_ne d 1 with rfl | h1
    · simp [(hA.herm x).eq, (hB.herm x).eq, R.gam_herm.eq]; module
    rcases eq_or_ne d (-1) with rfl | h2
    · simp [(hA.herm x).eq, (hB.herm x).eq, R.gam_herm.eq]; module
    have h1' : -d ≠ 1 := fun h => h2 (by omega)
    have h2' : -d ≠ -1 := fun h => h1 (by omega)
    simp [h0, h1, h2, h1', h2']
  equiv i d x := by
    have ha := hA.equiv (some i) x
    have hb := hB.equiv (some i) x
    simp only [EquivAt, extAct, Option.elim, Symm.ext_anti, Symm.ext_c] at ha hb
    have ha' : R.forget.U i * cj (G.anti i) (A x) = sgn (G.c i) • (A (τ i x) * R.forget.U i) := ha
    have hb' : R.forget.U i * cj (G.anti i) (B x) = sgn (G.c i) • (B (τ i x) * R.forget.U i) := hb
    have hg := R.forget_gam i
    set r := G.refl e i with hr
    have hI : ∀ q : ℂ, (bif G.anti i then (starRingEnd ℂ) q else q) = (bif G.anti i then
      (starRingEnd ℂ) q else q) := fun _ => rfl
    unfold linCoef
    rcases eq_or_ne d 0 with rfl | h0
    · cases han : G.anti i <;> simp [han] at ha' hb' <;>
        simp [EquivAt, han, cj_smul, cj_add, map_ofNat, Matrix.mul_add, ha', hb', Matrix.add_mul] <;>
        module
    rcases eq_or_ne d 1 with rfl | h1
    · cases han : G.anti i <;> rcases Int.units_eq_one_or (G.c i) with hc | hc <;>
        rcases Int.units_eq_one_or (e i) with he | he <;>
        simp [EquivAt, hr, Symm.refl, Symm.phi, han, hc, he, cj_smul, cj_add, cj_sub, map_ofNat,
          Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul] at * <;>
        simp [ha', hb', hg] <;> module
    rcases eq_or_ne d (-1) with rfl | h2
    · cases han : G.anti i <;> rcases Int.units_eq_one_or (G.c i) with hc | hc <;>
        rcases Int.units_eq_one_or (e i) with he | he <;>
        simp [EquivAt, hr, Symm.refl, Symm.phi, han, hc, he, cj_smul, cj_add, cj_sub, map_ofNat,
          Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul] at * <;>
        simp [ha', hb', hg] <;> module
    rcases Int.units_eq_one_or r with h | h
    · simp [EquivAt, h, h0, h1, h2]
    · have h1' : -d ≠ 1 := fun h => h2 (by omega)
      have h2' : -d ≠ -1 := fun h => h1 (by omega)
      simp [EquivAt, h, h0, h1, h2, h1', h2']

/-- The Laurent polynomial of the coefficients is the trigonometric loop. -/
lemma lau_linCoef (R : Rep (G.ext e) n) (A B : X → Matrix n n ℂ) (x : X) (z : Circle) :
    lau 1 (linCoef R A B) x z = linHam R A B (x, z) := by
  have hIcc : Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by ext; simp; omega
  have hinv : (z : ℂ)⁻¹ = (starRingEnd ℂ) (z : ℂ) := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  rw [lau, hIcc, sum_insert (by simp), sum_insert (by simp), sum_singleton]
  simp only [linCoef, linHam, zpow_zero, zpow_one, _root_.zpow_neg_one, hinv, if_true, one_smul,
    show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (1 : ℤ) ≠ 0 by decide, if_false]
  conv_lhs => rw [← Complex.re_add_im (z : ℂ)]
  simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
  push_cast
  match_scalars <;> first
    | linear_combination (-(z : ℂ).im / 2 : ℂ) * Complex.I_mul_I
    | linear_combination ((z : ℂ).im / 2 : ℂ) * Complex.I_mul_I
    | ring1
    | linear_combination (-(z : ℂ).im : ℂ) * Complex.I_mul_I
    | linear_combination ((z : ℂ).im : ℂ) * Complex.I_mul_I

/-- The pair of trigonometric loops of a pair. -/
noncomputable def linData (d : Data (G.ext e) (extAct e τ) Y n) :
    Data G (loopAct τ e) (Y ×ˢ Set.univ) n where
  rep := d.rep.forget
  H := linHam d.rep d.H d.H₀
  H₀ := linHam d.rep d.H₀ d.H₀
  ham := isHam_linHam d.ham d.ham₀
  ham₀ := isHam_linHam d.ham₀ d.ham₀
  eqOn p hp := by simp [linHam, d.eqOn hp.1]

/-- The loop of a suspension on the real and imaginary parts. -/
lemma foldHam_suspHam (R : Rep (G.ext e) n) (A B : X → Matrix n n ℂ) (p : X × Circle) :
    foldHam (suspHam R A) (suspHam R B) p = ((max (p.2 : ℂ).re 0 : ℝ) : ℂ) • A p.1 +
      ((max (-(p.2 : ℂ).re) 0 : ℝ) : ℂ) • B p.1 + ((p.2 : ℂ).im : ℂ) • R.gam := by
  have hn := Complex.normSq_eq_norm_sq (p.2 : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at hn
  have hs : Real.sqrt (1 - (p.2 : ℂ).im ^ 2) = |(p.2 : ℂ).re| := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; nlinarith
  unfold foldHam suspHam
  split_ifs with h
  · simp [hs, max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h]
  · have h' := (not_le.1 h).le
    simp [hs, max_eq_right h', max_eq_left (neg_nonneg.2 h'), abs_of_nonpos h']

/-- The loops of a suspension are homotopic to the trigonometric loops. -/
lemma cls_foldData_suspData (d : Data (G.ext e) (extAct e τ) Y n) :
    Phases.cls (foldData (suspData d)) = Phases.cls (linData d) := by
  have key : ∀ {A B : X → Matrix n n ℂ}, IsHam d.rep (extAct e τ) A →
      IsHam d.rep (extAct e τ) B → ∀ p (t : I),
      IsUnit (((1 - t : ℝ) : ℂ) • foldHam (suspHam d.rep A) (suspHam d.rep B) p +
        ((t : ℝ) : ℂ) • linHam d.rep A B p) := by
    intro A B hA hB p t
    have := isUnit_combination hA hB p.1
      (a := (1 - t) * max (p.2 : ℂ).re 0 + t * ((1 + (p.2 : ℂ).re) / 2))
      (b := (1 - t) * max (-(p.2 : ℂ).re) 0 + t * ((1 - (p.2 : ℂ).re) / 2))
      (c := (p.2 : ℂ).im) fun h => by
        rcases re_eq_of_im_eq_zero h with hr | hr <;> norm_num [hr]
    convert this using 1
    rw [foldHam_suspHam, linHam]
    push_cast
    module
  exact Phases.cls_eq_of_segment rfl (key d.ham d.ham₀) (key d.ham₀ d.ham₀)

/-- The localizer of a suspension is, at any large scale, that of the exact coefficients. -/
lemma eventually_alpha_beta [CompactSpace X] (d : Data (G.ext e) (extAct e τ) Y n) :
    ∀ᶠ μ : ℝ in atTop, ∀ M : ℕ, μ + 1 ≤ M →
      ∀ (hu : ∀ x, IsUnit (localizer (linCoef d.rep d.H d.H₀) (fun _ => stdWeight (M := M) μ)
          (fun _ => prof μ) x))
        (hu₀ : ∀ x, IsUnit (localizer (linCoef d.rep d.H₀ d.H₀) (fun _ => stdWeight (M := M) μ)
          (fun _ => prof μ) x)),
      alpha G τ e Y (beta G τ e Y (Phases.cls d)) =
        Phases.cls (localizerPair d.rep.forget e (linCoef d.rep d.H d.H₀)
          (linCoef d.rep d.H₀ d.H₀) _ _ (isCoef_linCoef d.ham d.ham₀)
          (isCoef_linCoef d.ham₀ d.ham₀)
          (fun k x hx => by simp [linCoef, d.eqOn hx]) (isShape_std τ μ) hu hu₀) := by
  have hval : alpha G τ e Y (beta G τ e Y (Phases.cls d)) = locClass (linData d) := by
    rw [beta_cls, alpha, AddMonoidHom.comp_apply, fold_cls, cls_foldData_suspData, loc_cls]
  obtain ⟨m₁, hm₁, ε₁, hε₁, gap₁⟩ := exists_gap (linData d).ham
  obtain ⟨m₂, hm₂, ε₂, hε₂, gap₂⟩ := exists_gap (linData d).ham₀
  obtain ⟨B₁, hB₁, bd₁⟩ := exists_entry_bound (linData d).ham.continuous
  obtain ⟨B₂, hB₂, bd₂⟩ := exists_entry_bound (linData d).ham₀.continuous
  obtain ⟨C₁, hC₁⟩ := (isCompact_range (continuous_finsetSum (Icc (-1 : ℤ) 1) fun k _ =>
    continuous_finsetSum univ fun s _ => continuous_finsetSum univ fun t _ =>
      (((isCoef_linCoef d.ham d.ham₀).continuous k).matrix_elem s t).norm)).bddAbove
  obtain ⟨C₂, hC₂⟩ := (isCompact_range (continuous_finsetSum (Icc (-1 : ℤ) 1) fun k _ =>
    continuous_finsetSum univ fun s _ => continuous_finsetSum univ fun t _ =>
      (((isCoef_linCoef d.ham₀ d.ham₀).continuous k).matrix_elem s t).norm)).bddAbove
  have hlin : ∀ {A B : X → Matrix n n ℂ} {C : ℝ}, IsHam d.rep (extAct e τ) A →
      IsHam d.rep (extAct e τ) B →
      (C ∈ upperBounds (Set.range fun x => ∑ k ∈ Icc (-1 : ℤ) 1, ∑ s, ∑ t,
        ‖linCoef d.rep A B k x s t‖)) →
      ∀ k x s t, ‖linCoef d.rep A B k x s t‖ ≤ max C 0 := fun {A B C} hA hB hC k x s t => by
    by_cases hk : k ∈ Icc (-1 : ℤ) 1
    · refine (le_max_left _ _).trans' ((le_trans ?_ (hC ⟨x, rfl⟩)))
      refine (single_le_sum (f := fun t => ‖linCoef d.rep A B k x s t‖)
        (fun _ _ => norm_nonneg _) (mem_univ t)).trans ?_
      refine (single_le_sum (f := fun s => ∑ t, ‖linCoef d.rep A B k x s t‖)
        (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ s)).trans ?_
      exact single_le_sum (f := fun k => ∑ s, ∑ t, ‖linCoef d.rep A B k x s t‖)
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hk
    · rw [(isCoef_linCoef hA hB).band k x (by
        rw [mem_Icc] at hk; push_cast; rw [lt_abs]; omega), Matrix.zero_apply, norm_zero]
      exact le_max_right _ _
  obtain ⟨N, hN, hN1, hN₁, hN₂⟩ := ((locClass_spec (linData d)).and ((eventually_ge_atTop 1).and
    ((tendsto_lau_coef (linData d).ham.continuous hε₁).and
      (tendsto_lau_coef (linData d).ham₀.continuous hε₂)))).exists
  filter_upwards [hN, eventually_isUnit n N hm₁ (le_max_of_le_left hB₁ (c := max C₁ 0)),
    eventually_isUnit n N hm₂ (le_max_of_le_left hB₂ (c := max C₂ 0)), eventually_gt_atTop (0 : ℝ)]
    with μ hμ hu₁ hu₂ hμ0 M hM hu hu₀
  set M' := M + N
  have hM' : μ + N ≤ (M' : ℝ) := by simp [M']; linarith
  obtain ⟨r, hr⟩ := hμ M' hM'
  let seg : (X × Circle → Matrix n n ℂ) → (ℤ → X → Matrix n n ℂ) → ℤ → X × I → Matrix n n ℂ :=
    fun F a k p => ((1 - p.2 : ℝ) : ℂ) • coef N F k p.1 + ((p.2 : ℝ) : ℂ) • a k p.1
  have hseg : ∀ {F a}, IsHam d.rep.forget (loopAct τ e) F → IsCoef d.rep.forget τ e 1 a →
      IsCoef d.rep.forget (cylinderAct τ) e N (seg F a) := by
    intro F a hF ha
    have c₁ := isCoef_coef hF N
    have c₂ := ha.mono hN1
    refine ⟨fun k => ?_, fun k p hk => by simp [seg, c₁.band k p.1 hk, c₂.band k p.1 hk],
      fun k p => by simp [seg, c₁.herm, c₂.herm], fun i k p => ?_⟩
    · exact ((Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_snd))).smul
          ((c₁.continuous k).comp continuous_fst)).add
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).smul
          ((c₂.continuous k).comp continuous_fst))
    · have h1 := c₁.equiv i k p.1
      have h2 := c₂.equiv i k p.1
      simp only [EquivAt, seg, cylinderAct] at h1 h2 ⊢
      rw [cj_add, cj_real_smul, cj_real_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, h1,
        h2]
      simp only [ContinuousMap.prodMap_apply, Prod.map_fst, Prod.map_snd, ContinuousMap.id_apply,
        Matrix.add_mul, Matrix.smul_mul]
      module
  have hunit : ∀ {A B : X → Matrix n n ℂ} {F : X × Circle → Matrix n n ℂ} {m ε C₀ C : ℝ}
      (hA : IsHam d.rep (extAct e τ) A) (hB : IsHam d.rep (extAct e τ) B)
      (_hF : IsHam d.rep.forget (loopAct τ e) F), F = linHam d.rep A B → 0 ≤ ε →
      (∀ x z (Q : Matrix n n ℂ), (∀ s t, ‖Q s t - F (x, z) s t‖ ≤ ε) →
        ∀ v, m * nrm v ≤ nrm (Q *ᵥ v)) →
      (∀ p s t, ‖F p s t‖ ≤ C₀) → (∀ k x s t, ‖linCoef d.rep A B k x s t‖ ≤ C) →
      (∀ x z s t, ‖lau N (coef N F) x z s t - F (x, z) s t‖ ≤ ε) →
      (∀ {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {R : Rep G n}
        {a : ℤ → X → Matrix n n ℂ}, IsCoef R τ e N a → ∀ x,
        (∀ d s t, ‖a d x s t‖ ≤ max C₀ C) → (∀ z v, m * nrm v ≤ nrm (lau N a x z *ᵥ v)) →
        IsUnit (fromBlocks (locMat a (stdWeight (M := M') μ) x) (posMat n (prof μ))
          (posMat n (prof μ)) (-locMat a (stdWeight (M := M') μ) x))) →
      ∀ p, IsUnit (localizer (seg F (linCoef d.rep A B)) (fun _ => stdWeight (M := M') μ)
        (fun _ => prof μ) p) := by
    intro A B F m ε C₀ C hA hB hF hFA hε hgap hC₀ hC hclose hready p
    have ht := p.2.2
    have hconv : ∀ a b : ℂ, ∀ B' : ℝ, ‖a‖ ≤ B' → ‖b‖ ≤ B' →
        ‖((1 - p.2 : ℝ) : ℂ) * a + ((p.2 : ℝ) : ℂ) * b‖ ≤ B' := fun a b B' ha hb => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]
      nlinarith [ht.1, ht.2]
    refine hready (hseg hF (isCoef_linCoef hA hB)) p (fun k s t => ?_) fun z =>
      hgap p.1 z _ fun s t => ?_
    · simp only [seg, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact hconv _ _ _ ((norm_coef_le N s t (fun z => hC₀ _ _ _) k).trans (le_max_left _ _))
        ((hC k p.1 s t).trans (le_max_right _ _))
    · have hl : lau N (seg F (linCoef d.rep A B)) p z = ((1 - p.2 : ℝ) : ℂ) •
          lau N (coef N F) p.1 z + ((p.2 : ℝ) : ℂ) • linHam d.rep A B (p.1, z) := by
        rw [← lau_linCoef, ← (isCoef_linCoef hA hB).lau_eq hN1]
        simp only [lau, seg, smul_add, sum_add_distrib, smul_sum]
        congr 1 <;> exact sum_congr rfl fun k _ => smul_comm _ _ _
      rw [hl, ← hFA]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [show ((1 - p.2 : ℝ) : ℂ) * lau N (coef N F) p.1 z s t +
          ((p.2 : ℝ) : ℂ) * F (p.1, z) s t - F (p.1, z) s t =
          ((1 - p.2 : ℝ) : ℂ) * (lau N (coef N F) p.1 z s t - F (p.1, z) s t) +
          ((p.2 : ℝ) : ℂ) * 0 by push_cast; ring]
      exact hconv _ _ _ (hclose p.1 z s t) (by simpa using hε)
  have hh := hunit d.ham d.ham₀ (linData d).ham rfl hε₁.le gap₁ bd₁ (hlin d.ham d.ham₀ hC₁) hN₁
    (fun {_ _ _ _ _} ha => hu₁ M' hM' ha)
  have hh₀ := hunit d.ham₀ d.ham₀ (linData d).ham₀ rfl hε₂.le gap₂ bd₂ (hlin d.ham₀ d.ham₀ hC₂) hN₂
    (fun {_ _ _ _ _} ha => hu₂ M' hM' ha)
  have h1u : ∀ (F : X × Circle → Matrix n n ℂ) a x, localizer (seg F a) (fun _ => stdWeight (M := M') μ)
      (fun _ => prof μ) (x, (1 : I)) = localizer a (fun _ => stdWeight (M := M') μ)
      (fun _ => prof μ) x := fun F a x => by
    ext (p | p) (q | q) <;> simp [localizer, seg, locMat]
  have h0u : ∀ (F : X × Circle → Matrix n n ℂ) a x, localizer (seg F a) (fun _ => stdWeight (M := M') μ)
      (fun _ => prof μ) (x, (0 : I)) = localizer (coef N F) (fun _ => stdWeight (M := M') μ)
      (fun _ => prof μ) x := fun F a x => by
    ext (p | p) (q | q) <;> simp [localizer, seg, locMat]
  let big := localizerPair (Y := Y) d.rep.forget e (linCoef d.rep d.H d.H₀)
    (linCoef d.rep d.H₀ d.H₀) (fun _ => stdWeight (M := M') μ) (fun _ => prof μ)
    (isCoef_linCoef d.ham d.ham₀) (isCoef_linCoef d.ham₀ d.ham₀)
    (fun k x hx => by simp [linCoef, d.eqOn hx]) (isShape_std τ μ)
    (fun x => h1u _ _ x ▸ hh (x, 1)) (fun x => h1u _ _ x ▸ hh₀ (x, 1))
  have e1 : Phases.cls (locPair (linData d) N μ M' r) = Phases.cls big :=
    cls_localizer_homotopy d.rep.forget (hseg (linData d).ham (isCoef_linCoef d.ham d.ham₀))
      (hseg (linData d).ham₀ (isCoef_linCoef d.ham₀ d.ham₀))
      (fun k p hp => by
        simp only [seg]
        rw [coef_congr N k fun z => (linData d).eqOn (x := (p.1, z)) ⟨hp.1, trivial⟩]
        simp [linCoef, d.eqOn hp.1]) (isShape_std (cylinderAct τ) μ) hh hh₀ _ _ rfl rfl
      (fun x => (h0u _ _ x).symm) (fun x => (h0u _ _ x).symm) (fun x => (h1u _ _ x).symm)
      (fun x => (h1u _ _ x).symm)
  rw [hval, ← hr, locVal_eq r, e1]
  refine cls_localizer_padding (Nat.le_add_right M N) d.rep.forget
    (fun x i l i' l' hi hl => by simp only [stdWeight, siteCut, prof, hi, hl])
    (fun x i i' hi => by simp only [prof, hi]) (fun x i l hil => ?_) _ big rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hcut : ∀ i : Site M', (M : ℤ) < |i.pos| → siteCut μ i = 0 := fun i hi => by
    refine cut_eq_zero ?_
    rw [prof, abs_div, abs_of_pos hμ0, one_le_div hμ0]
    have : (M : ℝ) < |(i.pos : ℝ)| := by exact_mod_cast hi
    linarith
  rcases hil with hi | hl
  · simp [stdWeight, hcut i hi]
  · simp [stdWeight, hcut l hl]

end FreeFermion
