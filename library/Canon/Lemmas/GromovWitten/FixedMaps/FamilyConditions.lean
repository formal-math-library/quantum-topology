/-
Families of functions with given conditions at finitely many points of a compact Riemann surface.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FrameForms
import Canon.Lemmas.GromovWitten.FixedMaps.SphereMap

/-!
# Duality for local conditions on families of functions

Let `A` be a finite set of points of a compact Riemann surface, and let a space of families of
functions that are meromorphic next to the points of `A` be given by conditions at the points.  The
conditions may relate the functions to each other, and all functions with zeros of high order
satisfy them.  Then a meromorphic part is orthogonal to all families of meromorphic differentials
that are orthogonal to the space if and only if there are functions of the surface that satisfy the
conditions up to this part.

## Main definitions

* `RiemannSurface.meromorphicForms`: the meromorphic differentials that are holomorphic off `A`.
* `RiemannSurface.boundedForms`: those with poles of bounded order, a space of finite dimension.

## Main results

* `RiemannSurface.exists_le_order`: functions with zeros of high order and simple poles elsewhere.
* `RiemannSurface.exists_functions_of_conditions`: functions with given conditions.
-/

open Filter Set Topology Module StableMappingClass.Moduli TopologicalRecursion GromovWitten
open GromovWitten.FixedMaps Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace RiemannSurface

variable {X ι : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {A : Finset X}

variable (A) in
/-- There is a function whose poles are the points of `A`. -/
theorem exists_order_neg : ∃ f : X → ℂ, (∀ x ∉ A, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧
    ∀ x ∈ A, order f x < 0 := by
  classical
  -- polynomials without constant term in the inverse of the coordinate
  let e (a : X) : Polynomial ℂ →ₗ[ℂ] meromorphicGerms A :=
    { toFun := fun P => ⟨Pi.single a fun z =>
          (P * Polynomial.X).eval (z - chartAt ℂ a a)⁻¹, fun x _ => by
        obtain rfl | hxa := eq_or_ne x a
        · rw [Pi.single_eq_same]
          simp only [Polynomial.eval_eq_sum_range]
          exact MeromorphicAt.fun_sum fun k _ => by fun_prop
        · rw [Pi.single_eq_of_ne hxa]
          exact MeromorphicAt.const 0 _⟩
      map_add' := fun P R => Subtype.ext (by
        simp only [add_mul, Polynomial.eval_add]
        exact Pi.single_add a _ _)
      map_smul' := fun c P => Subtype.ext (by
        simp only [smul_mul_assoc, Polynomial.eval_smul]
        exact Pi.single_smul a c _) }
  have he (a : X) : ∃ P ≠ 0, germPairing A (e a P) = 0 := by
    by_contra! h
    refine Polynomial.not_finite (R := ℂ) (Module.Finite.of_injective (germPairing A ∘ₗ e a)
      ((injective_iff_map_eq_zero _).2 fun P hP => ?_))
    by_contra hP0
    exact h P hP0 hP
  choose P hP0 hP using he
  obtain ⟨f, hf, hfA⟩ := exists_function_of_germPairing_eq_zero (g := ∑ a ∈ A, e a (P a)) (by
    rw [map_sum]
    exact Finset.sum_eq_zero fun a _ => hP a)
  refine ⟨f, hf, fun x hx => ?_⟩
  obtain ⟨H, hH, -, hfH⟩ := hfA x hx
  set c := chartAt ℂ x x
  have h1 : (∑ a ∈ A, e a (P a)).1 x = fun z => (P x * Polynomial.X).eval (z - c)⁻¹ := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single_of_mem x hx]
    · exact Pi.single_eq_same (M := fun _ : X => ℂ → ℂ) x _
    · exact fun a _ hax => Pi.single_eq_of_ne (M := fun _ : X => ℂ → ℂ) hax.symm _
  have h2 : _root_.MeromorphicAt (fun z => (P x * Polynomial.X).eval (z - c)⁻¹) c := by
    rw [← h1]
    exact (∑ a ∈ A, e a (P a)).2 x hx
  have h3 : meromorphicOrderAt (fun z => (P x * Polynomial.X).eval (z - c)⁻¹) c < 0 := by
    rw [← tendsto_cobounded_iff_meromorphicOrderAt_neg h2, ← tendsto_norm_atTop_iff_cobounded]
    refine Polynomial.tendsto_norm_atTop _ ?_ ?_
    · rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree (hP0 x)]
      exact_mod_cast Nat.succ_pos _
    · refine tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp ?_)
      rw [← sub_self c]
      exact ((continuous_sub_right c).tendsto c).inf (tendsto_principal_principal.2 fun z hz h =>
        hz (sub_left_injective h))
  rw [order, meromorphicOrderAt_congr hfH, h1]
  exact (meromorphicOrderAt_add_eq_left_of_lt hH.meromorphicAt
    (h3.trans_le hH.meromorphicOrderAt_nonneg)).trans_lt h3

variable (A) in
/-- There is a function with zeros of order at least `N` at the points of `A` and at most simple
poles elsewhere that is not zero next to any point. -/
theorem exists_le_order (N : ℕ) : ∃ (h : X → ℂ) (B : Finset X), A ⊆ B ∧
    (∀ x ∉ B, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h x ∧ h x ≠ 0) ∧
      (∀ x, RiemannSurface.MeromorphicAt h x ∧ order h x ≠ ⊤ ∧ (-1 : ℤ) ≤ order h x) ∧
        ∀ x ∈ A, N ≤ order h x := by
  classical
  obtain ⟨f, hf, hfA⟩ := exists_order_neg A
  set T : X → OnePoint ℂ := fun x => if x ∈ A then ∞ else f x
  have hT : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T := mdifferentiable_of_order_neg A.finite_toSet hf hfA
    (fun x hx => if_pos (Finset.mem_coe.1 hx)) fun x hx => if_neg hx
  obtain ⟨s, Q, hs, hQ⟩ := exists_isLineFrame hT (-N) A.finite_toSet
  have hTf {x : X} (hx : x ∉ A) : T x = f x := if_neg hx
  have hTA {x : X} (hx : x ∈ A) : T x = ∞ := if_pos hx
  -- off `Q` the frames are holomorphic without zeros
  have hsa {b : Bool} {x : X} (hx : x ∉ Q) (hb : T x ≠ framePole b) :
      meromorphicOrderAt (s b ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0 := by
    have hxx := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    have h1 : AnalyticAt ℂ (s b ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
      refine analyticAt_comp_symm (chartMem x) (mem_chart_target ℂ x) ?_
      rw [hxx]
      filter_upwards [Q.finite_toSet.isClosed.isOpen_compl.mem_nhds hx,
        eventually_ne_framePole hT.continuous hb] with y h1 h2
      exact (hs.mdifferentiableAt _ y h1 h2).1
    refine (meromorphicOrderAt_eq_int_iff (n := 0) h1.meromorphicAt).2 ⟨_, h1, ?_, by simp⟩
    rw [Function.comp_apply, hxx]
    exact (hs.mdifferentiableAt _ x hx hb).2
  have hA (x) (hx : x ∈ A) : RiemannSurface.MeromorphicAt (s false) x ∧ order (s false) x ≠ ⊤ ∧
      N ≤ order (s false) x := by
    have hxf : frameAt T x = true := by simp [frameAt, hTA hx]
    have h1 : _root_.MeromorphicAt (s true ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      hxf ▸ hs.meromorphicAt hT.continuous x
    have h2 : _root_.MeromorphicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      meromorphicAt_of_meromorphicOrderAt_ne_zero (hfA x hx).ne
    have h3 : s false ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] chartAt ℂ x x]
        (f ∘ (chartAt ℂ x).symm) ^ (-N : ℤ) * (s true ∘ (chartAt ℂ x).symm) := by
      filter_upwards [eventually_chartAt_symm_notMem A.finite_toSet x,
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero h2).1
          ((hfA x hx).trans_le le_top).ne] with z h3 h4
      exact hs.eq_zpow_mul _ _ h4 (hTf h3)
    have h4 := hsa (b := true) (Finset.disjoint_right.1 (Finset.disjoint_coe.1 hQ) hx)
      (hxf ▸ ne_framePole_frameAt T x)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ((hfA x hx).trans_le le_top).ne
    have h5 : order (s false) x = (-N * n : ℤ) := by
      rw [order, meromorphicOrderAt_congr h3, meromorphicOrderAt_mul (h2.zpow _) h1, h4, add_zero,
        meromorphicOrderAt_zpow h2, WithTop.coe_mul]
      exact congrArg _ hn.symm
    have h6 : n < 0 := by exact_mod_cast hn.trans_lt (hfA x hx)
    refine ⟨((h2.zpow _).mul h1).congr h3.symm, h5 ▸ WithTop.coe_ne_top, ?_⟩
    rw [h5]
    exact_mod_cast (by nlinarith : (N : ℤ) ≤ -N * n)
  have hB (x) (hx : x ∉ A) : RiemannSurface.MeromorphicAt (s false) x ∧ order (s false) x ≠ ⊤ ∧
      (-1 : ℤ) ≤ order (s false) x := by
    have hxf : frameAt T x = false := by simp [frameAt, hTf hx]
    have h1 : _root_.MeromorphicAt (s false ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      hxf ▸ hs.meromorphicAt hT.continuous x
    have h2 := hxf ▸ hs.eventually_ne_zero hT.continuous x
    have h3 := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero h1).2 h2
    refine ⟨h1, h3, ?_⟩
    by_cases hxQ : x ∈ Q
    · obtain ⟨G, hG, hGs⟩ := hs.exists_analyticAt x hxQ
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h3
      have h4 := hG.meromorphicOrderAt_nonneg
      rw [← meromorphicOrderAt_congr hGs, hxf] at h4
      have h5 := meromorphicOrderAt_mul (f := (· - chartAt ℂ x x)) (by fun_prop) h1
      rw [meromorphicOrderAt_id_sub_const, ← hn] at h5
      have h6 := h4.trans_eq h5
      rw [order, ← hn]
      norm_cast at h6 ⊢
      omega
    · rw [order, hsa hxQ (hxf ▸ ne_framePole_frameAt T x)]
      exact_mod_cast (by omega : (-1 : ℤ) ≤ 0)
  refine ⟨s false, A ∪ Q, Finset.subset_union_left, fun x hx => ?_, fun x => ?_,
    fun x hx => (hA x hx).2.2⟩
  · rw [Finset.mem_union, not_or] at hx
    exact hs.mdifferentiableAt false x hx.2 (hTf hx.1 ▸ OnePoint.coe_ne_infty _)
  · by_cases hx : x ∈ A
    · obtain ⟨h1, h2, h3⟩ := hA x hx
      refine ⟨h1, h2, le_trans ?_ h3⟩
      exact_mod_cast (by omega : (-1 : ℤ) ≤ N)
    · exact hB x hx

/-- A meromorphic function with a zero of order at least `N`. -/
theorem exists_eq_pow_mul_of_le {f : ℂ → ℂ} {c : ℂ} {N : ℕ} (hf : _root_.MeromorphicAt f c)
    (h : N ≤ meromorphicOrderAt f c) : ∃ H : ℂ → ℂ, AnalyticAt ℂ H c ∧
      f =ᶠ[𝓝[≠] c] fun z => (z - c) ^ N * H z := by
  have h1 : _root_.MeromorphicAt ((· - c) ^ (-N : ℤ)) c := by fun_prop
  obtain ⟨H, hH, hfH⟩ := (h1.mul hf).meromorphicOrderAt_nonneg_iff.1 (by
    rw [meromorphicOrderAt_mul h1 hf, meromorphicOrderAt_zpow_id_sub_const]
    cases h2 : meromorphicOrderAt f c with
    | top => exact le_top
    | coe n =>
      rw [h2] at h
      have h3 : (N : ℤ) ≤ n := by exact_mod_cast h
      exact_mod_cast (by omega : (0 : ℤ) ≤ -N + n))
  refine ⟨H, hH, ?_⟩
  filter_upwards [hfH, self_mem_nhdsWithin] with z hz hzc
  rw [← hz, Pi.mul_apply, Pi.pow_apply, zpow_neg, zpow_natCast,
    mul_inv_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.2 hzc))]

/-- A meromorphic function without residues, also after multiplication by powers of the coordinate,
has no pole. -/
theorem _root_.TopologicalRecursion.meromorphicOrderAt_nonneg_of_residue {f : ℂ → ℂ} {c : ℂ}
    (hf : _root_.MeromorphicAt f c) (h : ∀ k : ℕ, residue (fun z => f z * (z - c) ^ k) c = 0) :
    0 ≤ meromorphicOrderAt f c := by
  obtain ⟨H, hH, hfH⟩ := exists_eq_principalPart_add hf
  refine hf.meromorphicOrderAt_nonneg_iff.2 ⟨H, hH, hfH.mono fun z hz => ?_⟩
  rw [hz, principalPart_eq_sum (N := 0) fun k _ => h k, Finset.sum_range_zero, zero_add]

/-- The **meromorphic differentials** that are holomorphic off the set `A`. -/
def meromorphicForms (A : Finset X) : Submodule ℂ (atlas ℂ X → ℂ → ℂ) where
  carrier := {ω | ω ∈ formsOn (A : Set X)ᶜ ∧
    ∀ x ∈ A, _root_.MeromorphicAt (ω (chartMem x)) (chartAt ℂ x x)}
  zero_mem' := ⟨zero_mem _, fun _ _ => MeromorphicAt.const 0 _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun x hx => (h.2 x hx).add (h'.2 x hx)⟩
  smul_mem' c _ h := ⟨Submodule.smul_mem _ c h.1,
    fun x hx => (MeromorphicAt.const c _).smul (h.2 x hx)⟩

variable {B : Finset X} {k : X → ℂ} {ω : atlas ℂ X → ℂ → ℂ}

omit [RiemannSurface X] [CompactSpace X] in
theorem simplePoleForms_le_meromorphicForms [RiemannSurface X] :
    simplePoleForms A ≤ meromorphicForms A := fun _ hω =>
  ⟨mem_formsOn_of_mem_simplePoleForms hω, fun _ => meromorphicAt_of_mem_simplePoleForms hω⟩

omit [CompactSpace X] in
theorem analyticAt_of_mem_meromorphicForms (hω : ω ∈ meromorphicForms A) {e : atlas ℂ X} {z : ℂ}
    (hz : z ∈ e.1.target) (hzA : e.1.symm z ∉ A) : AnalyticAt ℂ (ω e) z :=
  (hω.1 e e).1.analyticAt ((e.1.isOpen_inter_preimage_symm
    A.finite_toSet.isClosed.isOpen_compl).mem_nhds ⟨hz, hzA⟩)

omit [CompactSpace X] in
theorem meromorphicAt_of_mem_meromorphicForms (hω : ω ∈ meromorphicForms A) (x : X) :
    _root_.MeromorphicAt (ω (chartMem x)) (chartAt ℂ x x) := by
  by_cases hx : x ∈ A
  · exact hω.2 x hx
  · exact (analyticAt_of_mem_meromorphicForms hω (e := chartMem x) (mem_chart_target ℂ x) (by
      rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])).meromorphicAt

omit [CompactSpace X] in
/-- **The product of a function and a differential**, set to zero at the points of `B`. -/
theorem indicator_mul_mem_meromorphicForms (hAB : A ⊆ B)
    (hk : ∀ x ∉ B, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) k x)
    (hkB : ∀ x ∈ B, RiemannSurface.MeromorphicAt k x) (hω : ω ∈ meromorphicForms A) :
    (fun e => (e.1.symm ⁻¹' (B : Set X)ᶜ).indicator fun z => k (e.1.symm z) * ω e z :
      atlas ℂ X → ℂ → ℂ) ∈ meromorphicForms B := by
  have hBo : IsOpen (B : Set X)ᶜ := B.finite_toSet.isClosed.isOpen_compl
  refine ⟨indicator_mem_formsOn_of_differentiableAt hBo (fun e z hz hzB => ?_)
    (fun e z hz => mul_eq_zero_of_right _ ((hω.1 e e).2.1 fun h => hz h.1)) fun e e' z hz => ?_,
    fun x hx => ((hkB x hx).mul (meromorphicAt_of_mem_meromorphicForms hω x)).congr ?_⟩
  · refine (analyticAt_comp_symm e hz ?_).differentiableAt.mul
      (analyticAt_of_mem_meromorphicForms hω hz fun h => hzB (hAB h)).differentiableAt
    filter_upwards [hBo.mem_nhds hzB] with y hy using hk y hy
  · rw [symm_transition e e' hz, (hω.1 e e').2.2 z hz, mul_assoc]
  · filter_upwards [eventually_chartAt_symm_notMem B.finite_toSet x] with z hz
    exact (indicator_of_mem (s := (chartAt ℂ x).symm ⁻¹' (B : Set X)ᶜ) hz _).symm

omit [CompactSpace X] in
/-- **The product of a function and a differential**, where it has no pole off `A`. -/
theorem exists_mem_meromorphicForms_eq_mul (hAB : A ⊆ B)
    (hk : ∀ x ∉ B, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) k x)
    (hkB : ∀ x ∈ B, RiemannSurface.MeromorphicAt k x) (hω : ω ∈ meromorphicForms B)
    (h0 : ∀ x ∈ B, x ∉ A → 0 ≤ meromorphicOrderAt
      (fun z => k ((chartAt ℂ x).symm z) * ω (chartMem x) z) (chartAt ℂ x x)) :
    ∃ θ ∈ meromorphicForms A, ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ B →
      θ e z = k (e.1.symm z) * ω e z := by
  have hBo : IsOpen (B : Set X)ᶜ := B.finite_toSet.isClosed.isOpen_compl
  have h1 := (indicator_mul_mem_meromorphicForms subset_rfl hk hkB hω).1
  have hval : ∀ x : X, ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, z ∈ (chartAt ℂ x).target ∧
      (chartAt ℂ x).symm z ∉ B := fun x => inter_mem
    (mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)))
      (eventually_chartAt_symm_notMem B.finite_toSet x)
  obtain ⟨θ, hθ, hθω⟩ := exists_mem_formsOn hBo A.finite_toSet.isClosed.isOpen_compl
    (B.finite_toSet.subset fun x hx => not_not.1 hx.2) h1 fun x hx => by
      have hxB : x ∈ B := not_not.1 hx.2
      obtain ⟨G, hG, hGk⟩ := (MeromorphicAt.meromorphicOrderAt_nonneg_iff
        ((hkB x hxB).mul (hω.2 x hxB))).1 (h0 x hxB hx.1)
      have h2 := ((continuous_sub_right (chartAt ℂ x x)).tendsto _).mul hG.continuousAt.tendsto
      rw [sub_self, zero_mul] at h2
      refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hGk, hval x] with z h3 h4
      rw [← h3]
      exact congrArg _ (indicator_of_mem (s := (chartAt ℂ x).symm ⁻¹' (B : Set X)ᶜ) h4.2 _).symm
  have h2 : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ B →
      θ e z = k (e.1.symm z) * ω e z := fun e z hz hzB =>
    (hθω e z hz hzB fun h => hzB (hAB h)).trans
      (indicator_of_mem (s := e.1.symm ⁻¹' (B : Set X)ᶜ) hzB _)
  refine ⟨θ, ⟨hθ, fun x hx => ((hkB x (hAB hx)).mul (hω.2 x (hAB hx))).congr ?_⟩, h2⟩
  filter_upwards [hval x] with z hz using (h2 (chartMem x) z hz.1 hz.2).symm

omit [CompactSpace X] in
/-- The product with a function that has zeros where the differential has poles. -/
theorem indicator_mul_mem_simplePoleForms {N : ℕ} (hAB : A ⊆ B)
    (hk : ∀ x ∉ B, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) k x)
    (hkB : ∀ x ∈ B, RiemannSurface.MeromorphicAt k x ∧ (-1 : ℤ) ≤ order k x)
    (hkA : ∀ x ∈ A, N ≤ order k x) (hω : ω ∈ meromorphicForms A)
    (hN : ∀ x ∈ A, (-N : ℤ) ≤ formOrder ω x) :
    (fun e => (e.1.symm ⁻¹' (B : Set X)ᶜ).indicator fun z => k (e.1.symm z) * ω e z :
      atlas ℂ X → ℂ → ℂ) ∈ simplePoleForms B := by
  have h1 := indicator_mul_mem_meromorphicForms hAB hk (fun x hx => (hkB x hx).1) hω
  refine ⟨by rw [branches_empty, empty_union]; exact h1.1, fun k => k.elim, fun x hx => ?_⟩
  have h2 : _root_.MeromorphicAt (· - chartAt ℂ x x) (chartAt ℂ x x) := by fun_prop
  have h3 := meromorphicAt_of_mem_meromorphicForms hω x
  have h4 : (-1 : ℤ) ≤ order k x + formOrder ω x := by
    by_cases hxA : x ∈ A
    · refine le_trans ?_ (add_le_add (hkA x hxA) (hN x hxA))
      exact_mod_cast (by omega : (-1 : ℤ) ≤ N + -N)
    · refine (add_zero _).ge.trans (add_le_add (hkB x hx).2 (AnalyticAt.meromorphicOrderAt_nonneg
        (analyticAt_of_mem_meromorphicForms hω (e := chartMem x) (mem_chart_target ℂ x) ?_)))
      rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  have h5 := (hkB x hx).1.mul h3
  obtain ⟨r, hr⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (h2.mul h5)).2 (by
    rw [meromorphicOrderAt_mul h2 h5, meromorphicOrderAt_id_sub_const,
      meromorphicOrderAt_mul (hkB x hx).1 h3]
    refine le_trans ?_ (add_le_add_right h4 1)
    exact_mod_cast (by omega : (0 : ℤ) ≤ 1 + -1))
  refine ⟨r, hr.congr' ?_⟩
  filter_upwards [eventually_chartAt_symm_notMem B.finite_toSet x] with z hz
  exact congrArg ((z - chartAt ℂ x x) * ·)
    (indicator_of_mem (s := (chartAt ℂ x).symm ⁻¹' (B : Set X)ᶜ) hz _).symm

omit [CompactSpace X] in
theorem eq_zero_of_indicator_mul_eq_zero (hk : ∀ x ∉ B, k x ≠ 0) (hω : ω ∈ meromorphicForms A)
    (h0 : (fun e => (e.1.symm ⁻¹' (B : Set X)ᶜ).indicator fun z => k (e.1.symm z) * ω e z :
      atlas ℂ X → ℂ → ℂ) = 0) : ω = 0 := by
  have h1 : ∀ e : atlas ℂ X, ∀ z, e.1.symm z ∉ B → ω e z = 0 := fun e z hz =>
    (mul_eq_zero.1 ((indicator_of_mem (s := e.1.symm ⁻¹' (B : Set X)ᶜ) hz
      fun z => k (e.1.symm z) * ω e z).symm.trans (congrFun (congrFun h0 e) z))).resolve_left
        (hk _ hz)
  funext e z
  by_cases hz : z ∈ e.1.target ∧ e.1.symm z ∉ A
  · set x := e.1.symm z
    have hx := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    have h2 := (analyticAt_of_mem_meromorphicForms hω (e := chartMem x) (mem_chart_target ℂ x)
      (by rw [hx]; exact hz.2)).continuousAt
    rw [(hω.1 (chartMem x) e).2.2 z ⟨hz.1, mem_chart_source ℂ x⟩]
    refine mul_eq_zero_of_left ((h2.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (continuousAt_const (y := (0 : ℂ)))).1 ?_).self_of_nhds _
    filter_upwards [eventually_chartAt_symm_notMem B.finite_toSet x] with w hw using h1 _ w hw
  · exact (hω.1 e e).2.1 fun h' => hz ⟨h'.1, h'.2⟩

/-- The **meromorphic differentials with poles of order at most `N`** in `A`. -/
def boundedForms (A : Finset X) (N : ℕ) : Submodule ℂ (atlas ℂ X → ℂ → ℂ) where
  carrier := {ω | ω ∈ meromorphicForms A ∧ ∀ x ∈ A, ∃ c, Tendsto
    (fun z => (z - chartAt ℂ x x) ^ N * ω (chartMem x) z) (𝓝[≠] chartAt ℂ x x) (𝓝 c)}
  zero_mem' := ⟨zero_mem _, fun x _ => ⟨0, by simp⟩⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun x hx => by
    obtain ⟨⟨c, hc⟩, c', hc'⟩ := And.intro (h.2 x hx) (h'.2 x hx)
    exact ⟨c + c', (hc.add hc').congr fun z => (mul_add _ _ _).symm⟩⟩
  smul_mem' a _ h := ⟨Submodule.smul_mem _ a h.1, fun x hx => by
    obtain ⟨c, hc⟩ := h.2 x hx
    exact ⟨a * c, (hc.const_mul a).congr fun z => mul_left_comm _ _ _⟩⟩

/-- The meromorphic differentials with poles of bounded order form a space of finite dimension. -/
instance (N : ℕ) : FiniteDimensional ℂ (boundedForms A N) := by
  obtain ⟨h, B, hAB, hB, hh, hhA⟩ := exists_le_order A N
  have hN : ∀ ω ∈ boundedForms A N, ∀ x ∈ A, (-N : ℤ) ≤ formOrder ω x := fun ω hω x hx => by
    have h1 : _root_.MeromorphicAt ((· - chartAt ℂ x x) ^ N) (chartAt ℂ x x) := by fun_prop
    have h2 := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (h1.mul (hω.1.2 x hx))).1 (hω.2 x hx)
    rw [meromorphicOrderAt_mul h1 (hω.1.2 x hx), meromorphicOrderAt_pow_id_sub_const] at h2
    change _ ≤ meromorphicOrderAt _ _
    cases h3 : meromorphicOrderAt (ω (chartMem x)) (chartAt ℂ x x) with
    | top => exact le_top
    | coe n =>
      rw [h3] at h2
      have h4 : (0 : ℤ) ≤ N + n := by exact_mod_cast h2
      exact_mod_cast (by omega : -(N : ℤ) ≤ n)
  let L : boundedForms A N →ₗ[ℂ] simplePoleForms B :=
    { toFun := fun ω => ⟨_, indicator_mul_mem_simplePoleForms hAB (fun x hx => (hB x hx).1)
        (fun x _ => ⟨(hh x).1, (hh x).2.2⟩) hhA ω.2.1 (hN ω ω.2)⟩
      map_add' := fun ω η => Subtype.ext (funext fun e =>
        (congrArg _ (funext fun z => mul_add _ _ _)).trans (indicator_add _ _ _))
      map_smul' := fun c ω => Subtype.ext (funext fun e =>
        (congrArg (e.1.symm ⁻¹' (B : Set X)ᶜ).indicator (funext fun z => mul_left_comm _ c _)).trans
          (indicator_const_smul _ c fun z => h (e.1.symm z) * ω.1 e z)) }
  exact Module.Finite.of_injective L ((injective_iff_map_eq_zero _).2 fun ω hω => Subtype.ext
    (eq_zero_of_indicator_mul_eq_zero (fun x hx => (hB x hx).2) ω.2.1 (congrArg Subtype.val hω)))

variable [Fintype ι]

/-- Duality for conditions on families of functions that functions without values satisfy. -/
theorem exists_functions_of_simplePoleForms {W : Submodule ℂ (ι → meromorphicGerms A)}
    (hW : ∀ w : ι → meromorphicGerms A, (∀ i, ∀ x ∈ A, ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H (chartAt ℂ x x) ∧ H (chartAt ℂ x x) = 0 ∧
        (w i).1 x =ᶠ[𝓝[≠] chartAt ℂ x x] H) → w ∈ W) {g : ι → meromorphicGerms A}
    (hg : ∀ ω : ι → simplePoleForms A, (∀ w ∈ W, ∑ i, germPairing A (w i) (ω i) = 0) →
      ∑ i, germPairing A (g i) (ω i) = 0) :
    ∃ f : ι → X → ℂ, (∀ i, ∀ x ∉ A, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f i) x) ∧ ∃ w ∈ W, ∀ i, ∀ x ∈ A,
      f i ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] chartAt ℂ x x] fun z => (g i).1 x z + (w i).1 x z := by
  classical
  let P : (ι → meromorphicGerms A) →ₗ[ℂ] Dual ℂ (ι → simplePoleForms A) :=
    ∑ i, (LinearMap.proj i).dualMap ∘ₗ germPairing A ∘ₗ LinearMap.proj i
  have hP : ∀ g ω, P g ω = ∑ i, germPairing A (g i) (ω i) := fun g ω => by
    simp [P, LinearMap.sum_apply]
  have : FiniteDimensional ℂ (W.map P) := FiniteDimensional.finiteDimensional_submodule _
  have h1 : P g ∈ W.map P := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W.map P),
      Submodule.mem_dualAnnihilator]
    exact fun ω hω => (hP g ω).trans (hg ω fun w hw => (hP w ω).symm.trans
      ((Submodule.mem_dualCoannihilator _).1 hω _ (Submodule.mem_map_of_mem hw)))
  obtain ⟨w, hw, hwg⟩ := h1
  have h2 : ∀ i, germPairing A (g i - w i) = 0 := fun i => LinearMap.ext fun ω => by
    have h3 := LinearMap.congr_fun hwg (Pi.single i ω)
    rw [hP, hP, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, map_zero], Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero], Pi.single_eq_same] at h3
    rw [map_sub, LinearMap.sub_apply, h3, sub_self, LinearMap.zero_apply]
  choose f hf hfA using fun i => exists_function_of_germPairing_eq_zero (h2 i)
  choose! H hH hH0 hfH using hfA
  have hHg : ∀ i, H i ∈ meromorphicGerms A := fun i x hx => (hH i x hx).meromorphicAt
  refine ⟨f, hf, (fun i => ⟨H i, hHg i⟩) - w, W.sub_mem (hW _ fun i x hx =>
    ⟨H i x, hH i x hx, hH0 i x hx, .rfl⟩) hw, fun i x hx => (hfH i x hx).mono fun z hz =>
      hz.trans ?_⟩
  simp only [AddSubgroupClass.coe_sub, Pi.sub_apply]
  ring

/-- **Duality for local conditions** on families of functions.  The conditions may relate the
functions to each other, and are satisfied by functions with zeros of high order. -/
theorem exists_functions_of_conditions (N : ℕ) {W : Submodule ℂ (ι → meromorphicGerms A)}
    (hW : ∀ w : ι → meromorphicGerms A, (∀ i, ∀ x ∈ A, ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H (chartAt ℂ x x) ∧ (w i).1 x =ᶠ[𝓝[≠] chartAt ℂ x x]
        fun z => (z - chartAt ℂ x x) ^ N * H z) → w ∈ W) {g : ι → meromorphicGerms A}
    (hg : ∀ ω : ι → meromorphicForms A, (∀ w ∈ W, ∑ i, ∑ x ∈ A,
      residue (fun z => (w i).1 x z * (ω i).1 (chartMem x) z) (chartAt ℂ x x) = 0) →
        ∑ i, ∑ x ∈ A,
          residue (fun z => (g i).1 x z * (ω i).1 (chartMem x) z) (chartAt ℂ x x) = 0) :
    ∃ f : ι → X → ℂ, (∀ i, ∀ x ∉ A, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f i) x) ∧ ∃ w ∈ W, ∀ i, ∀ x ∈ A,
      f i ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] chartAt ℂ x x] fun z => (g i).1 x z + (w i).1 x z := by
  classical
  obtain ⟨h, B, hAB, hB, hh, hhA⟩ := exists_le_order A N
  set η : X → ℂ → ℂ := fun x => h ∘ (chartAt ℂ x).symm
  have hη : ∀ x, _root_.MeromorphicAt (η x) (chartAt ℂ x x) := fun x => (hh x).1
  have hη0 : ∀ x, ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, η x z ≠ 0 := fun x =>
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hη x)).1 (hh x).2.1
  -- the multiplication by `h`
  let m : (ι → meromorphicGerms B) →ₗ[ℂ] (ι → meromorphicGerms A) :=
    { toFun := fun u i => ⟨fun x z => η x z * (u i).1 x z,
        fun x hx => (hη x).mul ((u i).2 x (hAB hx))⟩
      map_add' := fun u v => funext fun i => Subtype.ext (funext₂ fun x z => mul_add _ _ _)
      map_smul' := fun c u => funext fun i => Subtype.ext (funext₂ fun x z => mul_left_comm _ _ _) }
  let W' : Submodule ℂ (ι → meromorphicGerms B) := W.comap m ⊓
    { carrier := {u | ∀ i, ∀ x ∈ B, x ∉ A → ∃ K : ℂ → ℂ, AnalyticAt ℂ K (chartAt ℂ x x) ∧
        (fun z => η x z * (u i).1 x z) =ᶠ[𝓝[≠] chartAt ℂ x x] K}
      zero_mem' := fun i x _ _ => ⟨0, analyticAt_const, .of_forall fun z => mul_zero _⟩
      add_mem' := fun {u v} hu hv i x hx hxA => by
        obtain ⟨⟨K, hK, huK⟩, L, hL, hvL⟩ := And.intro (hu i x hx hxA) (hv i x hx hxA)
        refine ⟨K + L, hK.add hL, ?_⟩
        filter_upwards [huK, hvL] with z h1 h2
        exact (mul_add _ _ _).trans (congrArg₂ (· + ·) h1 h2)
      smul_mem' := fun c u hu i x hx hxA => by
        obtain ⟨K, hK, huK⟩ := hu i x hx hxA
        refine ⟨c • K, hK.const_smul, ?_⟩
        filter_upwards [huK] with z h1
        exact (mul_left_comm _ _ _).trans (congrArg (c * ·) h1) }
  have hWc : ∀ w ∈ W, ∀ v : ι → meromorphicGerms A, (∀ i, ∀ x ∈ A,
      (v i).1 x =ᶠ[𝓝[≠] chartAt ℂ x x] (w i).1 x) → v ∈ W := fun w hw v hv => by
    rw [← sub_add_cancel v w]
    refine W.add_mem (hW _ fun i x hx => ⟨0, analyticAt_const, ?_⟩) hw
    filter_upwards [hv i x hx] with z hz
    simp [hz]
  have hW' : ∀ u : ι → meromorphicGerms B, (∀ i, ∀ x ∈ B, ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H (chartAt ℂ x x) ∧ H (chartAt ℂ x x) = 0 ∧
        (u i).1 x =ᶠ[𝓝[≠] chartAt ℂ x x] H) → u ∈ W' := fun u hu => by
    choose! H hH hH0 huH using hu
    have h1 : ∀ i, ∀ x ∈ B, 0 < meromorphicOrderAt ((u i).1 x) (chartAt ℂ x x) := fun i x hx => by
      rw [meromorphicOrderAt_congr (huH i x hx),
        ← tendsto_zero_iff_meromorphicOrderAt_pos (hH i x hx).meromorphicAt, ← hH0 i x hx]
      exact (hH i x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : ∀ i, ∀ x ∈ B, meromorphicOrderAt (fun z => η x z * (u i).1 x z) (chartAt ℂ x x) =
        order h x + meromorphicOrderAt ((u i).1 x) (chartAt ℂ x x) := fun i x hx =>
      meromorphicOrderAt_mul (hη x) ((u i).2 x hx)
    refine ⟨hW _ fun i x hx => exists_eq_pow_mul_of_le ((hη x).mul ((u i).2 x (hAB hx)))
      ((le_add_of_le_of_nonneg (hhA x hx) (h1 i x (hAB hx)).le).trans_eq (h2 i x (hAB hx)).symm),
      fun i x hx _ => (MeromorphicAt.meromorphicOrderAt_nonneg_iff ((hη x).mul ((u i).2 x hx))).1
        (le_trans ?_ (h2 i x hx).ge)⟩
    have h3 := h1 i x hx
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (hh x).2.1
    have h4 : -1 ≤ n := by exact_mod_cast (hh x).2.2.trans_eq hn.symm
    rw [← hn]
    cases h5 : meromorphicOrderAt ((u i).1 x) (chartAt ℂ x x) with
    | top => exact le_top
    | coe k =>
      rw [h5] at h3
      have h6 : 0 < k := by exact_mod_cast h3
      exact_mod_cast (by omega : 0 ≤ n + k)
  -- the division by `h`
  let d (v : ι → meromorphicGerms A) : ι → meromorphicGerms B := fun i =>
    ⟨fun x z => if x ∈ A then (η x z)⁻¹ * (v i).1 x z else 0, fun x _ => by
      by_cases hx : x ∈ A
      · simp only [if_pos hx]
        exact (hη x).inv.mul ((v i).2 x hx)
      · simp only [if_neg hx]
        exact MeromorphicAt.const 0 _⟩
  have hdA : ∀ v i, ∀ x ∈ A, (d v i).1 x = fun z => (η x z)⁻¹ * (v i).1 x z := fun v i x hx =>
    funext fun z => if_pos hx
  have hd0 : ∀ v i, ∀ x ∉ A, (d v i).1 x = 0 := fun v i x hx => funext fun z => if_neg hx
  have hmd : ∀ v i, ∀ x ∈ A, (fun z => η x z * (d v i).1 x z) =ᶠ[𝓝[≠] chartAt ℂ x x] (v i).1 x :=
    fun v i x hx => by
      filter_upwards [hη0 x] with z hz
      rw [hdA v i x hx, mul_inv_cancel_left₀ hz]
  obtain ⟨f, hf, u, hu, hfu⟩ := exists_functions_of_simplePoleForms hW' (g := d g) fun ω' hω' => by
    have h1 : ∀ i, ∃ θ ∈ meromorphicForms A, ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ B →
        θ e z = (h (e.1.symm z))⁻¹ * (ω' i).1 e z := fun i =>
      exists_mem_meromorphicForms_eq_mul hAB (fun x hx => (hB x hx).1.inv (hB x hx).2)
        (fun x _ => (hη x).inv) (simplePoleForms_le_meromorphicForms (ω' i).2) fun x hx hxA => by
          refine meromorphicOrderAt_nonneg_of_residue ((hη x).inv.mul
            (meromorphicAt_of_mem_simplePoleForms (ω' i).2 hx)) fun k => ?_
          -- the germ at `x` with the given product
          let v : ι → meromorphicGerms B := fun j => ⟨fun y z => if j = i ∧ y = x then
              (η x z)⁻¹ * (z - chartAt ℂ x x) ^ k else 0, fun y _ => by
            by_cases hy : j = i ∧ y = x
            · obtain rfl := hy.2
              simp only [hy, and_self, if_true]
              exact (hη y).inv.mul (by fun_prop)
            · simp only [if_neg hy]
              exact MeromorphicAt.const 0 _⟩
          have hv0 : ∀ j y, ¬ (j = i ∧ y = x) → (v j).1 y = 0 := fun j y hy =>
            funext fun z => if_neg hy
          have hv := hω' v ⟨hWc 0 W.zero_mem _ fun j y hy => ?_, fun j y _ _ => ?_⟩
          · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_,
              germPairing_apply, Finset.sum_eq_single_of_mem x hx fun y _ hy => ?_] at hv
            · refine Eq.trans (residue_congr (.of_forall fun z => ?_)) hv
              simp only [v, and_self, if_true]
              exact mul_right_comm _ _ _
            · simp only [hv0 i y fun h => hy h.2, Pi.zero_apply, zero_mul]
              exact residue_eq_zero_of_analyticAt analyticAt_const
            · rw [show v j = 0 from Subtype.ext (funext fun y => hv0 j y fun h => hj h.1), map_zero,
                LinearMap.zero_apply]
          · refine .of_forall fun z => ?_
            change η y z * (v j).1 y z = 0
            rw [hv0 j y fun h => hxA (h.2 ▸ hy), Pi.zero_apply, mul_zero]
          · by_cases hy : j = i ∧ y = x
            · obtain ⟨rfl, rfl⟩ := hy
              refine ⟨fun z => (z - chartAt ℂ y y) ^ k, by fun_prop, ?_⟩
              filter_upwards [hη0 y] with z hz
              simp only [v, and_self, if_true, mul_inv_cancel_left₀ hz]
            · exact ⟨0, analyticAt_const, .of_forall fun z => by simp [hv0 j y hy]⟩
    choose ω hω hωω' using h1
    have h2 : ∀ v, ∑ i, germPairing B (d v i) (ω' i) = ∑ i, ∑ x ∈ A,
        residue (fun z => (v i).1 x z * ω i (chartMem x) z) (chartAt ℂ x x) := fun v => by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [germPairing_apply, ← Finset.sum_subset hAB fun x _ hx => ?_]
      · refine Finset.sum_congr rfl fun x hx => residue_congr ?_
        filter_upwards [eventually_chartAt_symm_notMem B.finite_toSet x, mem_nhdsWithin_of_mem_nhds
          ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with z h1 h2
        rw [hdA v i x hx, hωω' i (chartMem x) z h2 h1, mul_right_comm, mul_comm]
        rfl
      · simp only [hd0 v i x hx, Pi.zero_apply, zero_mul]
        exact residue_eq_zero_of_analyticAt analyticAt_const
    rw [h2]
    refine hg (fun i => ⟨ω i, hω i⟩) fun w hw => (h2 w).symm.trans (hω' _ ⟨?_, ?_⟩)
    · exact hWc w hw _ (hmd w)
    · exact fun i x _ hx => ⟨0, analyticAt_const, .of_forall fun z => by simp [hd0 w i x hx]⟩
  choose K hK huK using hu.2
  set F : ι → X → ℂ := fun i y =>
    if hy : y ∈ B ∧ y ∉ A then K i y hy.1 hy.2 (chartAt ℂ y y) else h y * f i y
  have hF : ∀ i, ∀ y ∉ B, F i y = h y * f i y := fun i y hy => dif_neg fun h => hy h.1
  have hFB : ∀ i, ∀ y ∉ B, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F i) y := fun i y hy =>
    ((hB y hy).1.mul (hf i y hy)).congr_of_eventuallyEq (by
      filter_upwards [B.finite_toSet.isClosed.isOpen_compl.mem_nhds hy] with x hx using hF i x hx)
  have hFu : ∀ i, ∀ x ∈ B, F i ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] chartAt ℂ x x]
      fun z => η x z * (d g i).1 x z + η x z * (u i).1 x z := fun i x hx => by
    filter_upwards [eventually_chartAt_symm_notMem B.finite_toSet x, hfu i x hx] with z h1 h2
    exact (hF i _ h1).trans ((congrArg (η x z * ·) h2).trans (mul_add _ _ _))
  refine ⟨F, fun i x hx => ?_, m u, hu.1, fun i x hx => ?_⟩
  · by_cases hxB : x ∈ B
    · refine mdifferentiableAt_of_eventually (continuousAt_iff_punctured_nhds.2 ?_)
        (eventually_of_mem (nhdsNE_of_nhdsNE_sdiff_finite univ_mem B.finite_toSet)
          fun y hy => hFB i y hy.2)
      have h1 : F i x = K i x hxB hx (chartAt ℂ x x) := dif_pos ⟨hxB, hx⟩
      rw [h1]
      refine (((hK i x hxB hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp
        (tendsto_chartAt_punctured x)).congr' ?_
      filter_upwards [(tendsto_chartAt_punctured x).eventually ((hFu i x hxB).and (huK i x hxB hx)),
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))]
        with y h2 h3
      obtain ⟨h2, h4⟩ := h2
      rw [Function.comp_apply, (chartAt ℂ x).left_inv h3, hd0 g i x hx, Pi.zero_apply, mul_zero,
        zero_add] at h2
      rw [h2]
      exact h4.symm
    · exact hFB i x hxB
  · filter_upwards [hFu i x (hAB hx), hmd g i x hx] with z h1 h2
    exact h1.trans (congrArg (· + _) h2)

end RiemannSurface
