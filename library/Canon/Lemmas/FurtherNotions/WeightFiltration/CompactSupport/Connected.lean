/-
Irreducible complex algebraic sets are connected.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PolynomialGrowth
import Canon.Lemmas.FurtherTheory.Grassmannian.Jacobian
import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Connectedness of irreducible complex algebraic sets

An irreducible complex algebraic set without a hypersurface is connected for the Euclidean topology.
By Noether normalisation it is finite over an affine space.  If it were the union of two disjoint
closed parts, the product of the differences `c - H x'` over the points `x'` of one part in a fibre
would be a holomorphic function of the fibre, of polynomial growth, and so a polynomial.  This gives
two polynomials whose product vanishes on the set, one for each part.

## Main results

* `FurtherNotions.WeightFiltration.isPreconnected_zeros`
* `FurtherNotions.WeightFiltration.exists_eval_ne_zero_of_isPreconnected`: unions of connected
  components are Zariski open.
-/

open MvPolynomial Topology Filter Set FurtherTheory

noncomputable section

namespace FurtherNotions.WeightFiltration

section Bounds

variable {d : ℕ}

/-- The roots of a monic polynomial are bounded by the sum of the sizes of its coefficients. -/
theorem norm_le_of_isRoot {m : Polynomial (MvPolynomial (Fin d) ℂ)} (hm : m.Monic) {y : Fin d → ℂ}
    {z : ℂ} (hz : (m.map (eval y)).IsRoot z) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range m.natDegree, ‖eval y (m.coeff i)‖ := by
  have h : ‖z‖₊ ≤ 1 + ∑ i ∈ Finset.range m.natDegree, ‖eval y (m.coeff i)‖₊ := by
    refine (hz.norm_lt_cauchyBound (hm.map _).ne_zero).le.trans ?_
    rw [Polynomial.cauchyBound, (hm.map _).leadingCoeff, nnnorm_one, div_one, hm.natDegree_map,
      add_comm]
    gcongr
    exact Finset.sup_le fun i hi => by
      rw [Polynomial.coeff_map]
      exact Finset.single_le_sum (f := fun i => ‖eval y (m.coeff i)‖₊) (fun _ _ => zero_le) hi
  simpa using NNReal.coe_le_coe.2 h

/-- Polynomials have polynomial growth. -/
theorem exists_norm_eval_le (p : MvPolynomial (Fin d) ℂ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ y, ‖eval y p‖ ≤ C * (1 + ‖y‖) ^ k := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg a, fun y => by simp⟩
  | add p q hp hq =>
    obtain ⟨C, k, hC, hp⟩ := hp
    obtain ⟨C', k', hC', hq⟩ := hq
    refine ⟨C + C', k + k', add_nonneg hC hC', fun y => ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by simp
    rw [map_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hp y).trans ?_) ((hq y).trans ?_))
    · gcongr
      exact Nat.le_add_right _ _
    · gcongr
      exact Nat.le_add_left _ _
  | mul_X p i hp =>
    obtain ⟨C, k, hC, hp⟩ := hp
    refine ⟨C, k + 1, hC, fun y => ?_⟩
    rw [map_mul, norm_mul, eval_X, pow_succ, ← mul_assoc]
    have h1 : ‖y i‖ ≤ 1 + ‖y‖ := (norm_le_pi_norm y i).trans (by simp)
    exact mul_le_mul (hp y) h1 (norm_nonneg _) (by positivity)

/-- Near a simple root, the roots of the members of a family of polynomials are the values of a
holomorphic function. -/
theorem exists_root_function (m : Polynomial (MvPolynomial (Fin d) ℂ)) {y₀ : Fin d → ℂ} {t : ℂ}
    (ht : (m.map (eval y₀)).IsRoot t) (hd : (m.map (eval y₀)).derivative.eval t ≠ 0) :
    ∃ r : (Fin d → ℂ) → ℂ, DifferentiableAt ℂ r y₀ ∧ r y₀ = t ∧
      ∀ᶠ v in 𝓝 (y₀, t), (m.map (eval v.1)).IsRoot v.2 ↔ r v.1 = v.2 := by
  let f : (Fin d → ℂ) × ℂ → ℂ := fun v => (m.map (eval v.1)).eval v.2
  have hf : ContDiff ℂ 1 f := by
    have : f = fun v => ∑ i ∈ Finset.range (m.natDegree + 1), eval v.1 (m.coeff i) * v.2 ^ i :=
      funext fun v => (Polynomial.eval_map _ _).trans (Polynomial.eval₂_eq_sum_range _ _)
    rw [this]
    exact ContDiff.sum fun i _ => ((contDiff_eval _).comp contDiff_fst).mul (contDiff_snd.pow i)
  have h1 : HasStrictFDerivAt f (fderiv ℂ f (y₀, t)) (y₀, t) :=
    hf.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 : fderiv ℂ f (y₀, t) (0, 1) = (m.map (eval y₀)).derivative.eval t := by
    have h3 : HasDerivAt (fun s => (y₀, s)) ((0 : Fin d → ℂ), (1 : ℂ)) t :=
      HasDerivAt.prodMk (hasDerivAt_const t y₀) (hasDerivAt_id t)
    exact (h1.hasFDerivAt.comp_hasDerivAt t h3).unique ((m.map (eval y₀)).hasDerivAt t)
  have h4 : (fderiv ℂ f (y₀, t) ∘L .inr ℂ (Fin d → ℂ) ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    ext
    simp [h2]
  refine ⟨h1.implicitFunctionOfProdDomain h4,
    (h1.hasStrictFDerivAt_implicitFunctionOfProdDomain h4).differentiableAt,
    (h1.eventually_apply_eq_iff_implicitFunctionOfProdDomain h4).self_of_nhds.1 rfl, ?_⟩
  filter_upwards [h1.eventually_apply_eq_iff_implicitFunctionOfProdDomain h4] with v hv
  rw [← hv]
  exact Eq.congr_right ht.symm

end Bounds

section Projection

variable {σ : Type*} {P : Ideal (MvPolynomial σ ℂ)} {d : ℕ} {Y : Fin d → MvPolynomial σ ℂ}

/-- The zero set of an ideal, as a space. -/
abbrev Zeros (P : Ideal (MvPolynomial σ ℂ)) : Type _ := {x : σ → ℂ // ∀ p ∈ P, eval x p = 0}

/-- The map of the zero set to an affine space with the components `Y`. -/
def projection (P : Ideal (MvPolynomial σ ℂ)) (Y : Fin d → MvPolynomial σ ℂ) (x : Zeros P) :
    Fin d → ℂ :=
  fun i => eval x.1 (Y i)

/-- The zero set is **finite** over the affine space with the coordinates `Y`: over each point the
values of any polynomial are the roots of a monic polynomial with polynomial coefficients. -/
def IsFiniteOver (P : Ideal (MvPolynomial σ ℂ)) (Y : Fin d → MvPolynomial σ ℂ) : Prop :=
  ∀ H : MvPolynomial σ ℂ, ∃ m : Polynomial (MvPolynomial (Fin d) ℂ), m.Monic ∧
    (H ∉ P → m.coeff 0 ≠ 0) ∧
    (∀ x : Zeros P, (m.map (eval (projection P Y x))).IsRoot (eval x.1 H)) ∧
    ∀ y t, (m.map (eval y)).IsRoot t → ∃ x : Zeros P, projection P Y x = y ∧ eval x.1 H = t

/-- **Noether normalisation.** -/
theorem exists_isFiniteOver [Finite σ] (P : Ideal (MvPolynomial σ ℂ)) [P.IsPrime] :
    ∃ (d : ℕ) (Y : Fin d → MvPolynomial σ ℂ), IsFiniteOver P Y := by
  have := Fintype.ofFinite σ
  obtain ⟨d, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial σ ℂ ⧸ P)
  choose Y hY using fun i => Ideal.Quotient.mk_surjective (φ (X i))
  refine ⟨d, Y, fun H => ?_⟩
  obtain ⟨m, hm, hm0, hroot, hlift⟩ := exists_monic_isRoot hinj hint hY H
  refine ⟨m, hm, hm0, fun x => hroot x.1 x.2, fun y t ht => ?_⟩
  obtain ⟨x, hx, hxy, hxt⟩ := hlift y t ht
  exact ⟨⟨x, hx⟩, hxy, hxt⟩

/-- The projection to the affine space is continuous. -/
theorem continuous_projection : Continuous (projection P Y) :=
  continuous_pi fun i => (MvPolynomial.continuous_eval (Y i)).comp continuous_subtype_val

/-- The projection is proper. -/
theorem IsFiniteOver.isProperMap [Finite σ] (h : IsFiniteOver P Y) :
    IsProperMap (projection P Y) := by
  have := Fintype.ofFinite σ
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_projection, fun K hK => ?_⟩
  choose m hm _ hroot _ using fun j => h (X j)
  have hb j : ∃ R, ∀ y ∈ K,
      ‖1 + ∑ i ∈ Finset.range (m j).natDegree, ‖eval y ((m j).coeff i)‖‖ ≤ R :=
    hK.exists_bound_of_continuousOn (Continuous.continuousOn (continuous_const.add
      (continuous_finsetSum _ fun i _ => (MvPolynomial.continuous_eval _).norm)))
  choose R hR using hb
  have hZ : IsClosed {x : σ → ℂ | ∀ p ∈ P, eval x p = 0} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  refine (hZ.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (R j))).of_isClosed_subset
    (hK.isClosed.preimage continuous_projection) fun x hx j _ => mem_closedBall_zero_iff.2 ?_
  have := norm_le_of_isRoot (hm j) (hroot j x)
  rw [eval_X] at this
  exact this.trans ((le_abs_self _).trans (hR j _ hx))

/-- The projection, with one more function. -/
theorem IsFiniteOver.isClosedMap_prodMk [Finite σ] (h : IsFiniteOver P Y)
    (H : MvPolynomial σ ℂ) : IsClosedMap fun x : Zeros P => (projection P Y x, eval x.1 H) :=
  (isProperMap_of_comp_of_t2 (g := Prod.fst) (continuous_projection.prodMk
    ((MvPolynomial.continuous_eval H).comp continuous_subtype_val)) continuous_fst
      h.isProperMap).isClosedMap

/-- A polynomial separates finitely many points. -/
theorem exists_injOn_eval [Finite σ] {F : Set (σ → ℂ)} (hF : F.Finite) :
    ∃ H : MvPolynomial σ ℂ, InjOn (fun x => eval x H) F := by
  classical
  have := Fintype.ofFinite σ
  have := hF.to_subtype
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun p : {p : F × F // p.1 ≠ p.2} => (p.1.1 : σ → ℂ) - p.1.2)
    fun p => sub_ne_zero.2 fun h => p.2 (Subtype.ext h)
  refine ⟨∑ j, C (f fun k => if j = k then 1 else 0) * X j, fun x hx y hy hxy =>
    by_contra fun hne => hf ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h => hne (congrArg Subtype.val h)⟩ ?_⟩
  have key (x : σ → ℂ) : eval x (∑ j, C (f fun k => if j = k then 1 else 0) * X j) = f x := by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp [mul_comm]
  rw [map_sub, ← key, ← key]
  exact sub_eq_zero.2 hxy

/-- The fibres of the projection are finite. -/
theorem IsFiniteOver.finite_fibre [Finite σ] (h : IsFiniteOver P Y) (y : Fin d → ℂ) :
    {x : Zeros P | projection P Y x = y}.Finite := by
  choose m hm _ hroot _ using fun j => h (X j)
  refine Finite.of_finite_image ((Set.Finite.pi fun j =>
    ((m j).map (eval y)).roots.toFinset.finite_toSet).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨x, rfl, rfl⟩ j _
  have := hroot j x
  rw [eval_X] at this
  simpa [((hm j).map _).ne_zero] using this

/-- The projection is open. -/
theorem IsFiniteOver.isOpenMap [Finite σ] (h : IsFiniteOver P Y) :
    IsOpenMap (projection P Y) := by
  refine IsOpenMap.of_nhds_le fun x₀ S hS => ?_
  obtain ⟨U, hUS, hU, hxU⟩ := mem_nhds_iff.1 hS
  obtain ⟨H, hH⟩ := exists_injOn_eval ((h.finite_fibre (projection P Y x₀)).image Subtype.val)
  obtain ⟨m, hm, -, hroot, hlift⟩ := h H
  have hC := (h.isClosedMap_prodMk H _ hU.isClosed_compl).isOpen_compl.mem_nhds
    (x := (projection P Y x₀, eval x₀.1 H)) (by
      rintro ⟨x, hx, hxx⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxx
      exact hx (Subtype.ext (hH ⟨x, h1, rfl⟩ ⟨x₀, rfl, rfl⟩ h2) ▸ hxU))
  obtain ⟨N, hN, M, hM, hNM⟩ := mem_nhds_prod_iff.1 hC
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.1 hM
  filter_upwards [hN, RealAlgebraic.exists_root_near (F := fun y => m.map (eval y))
    (fun y => hm.map _) (fun y => hm.natDegree_map _) (fun k => by
      simpa only [Polynomial.coeff_map] using MvPolynomial.continuous_eval _) (hroot x₀) hε]
    with y hy ⟨w, hw, hwε⟩
  obtain ⟨x, rfl, rfl⟩ := hlift y w hw
  by_contra hxS
  exact hNM (mk_mem_prod hy (hεM (by rwa [Metric.mem_ball, dist_comm])))
    ⟨x, fun hxU => hxS (hUS hxU), rfl⟩

/-- The values of a polynomial are roots of a monic polynomial that are simple over the points of
the affine space at which some non-zero polynomial does not vanish. -/
theorem IsFiniteOver.exists_simple [Nonempty (Zeros P)] (h : IsFiniteOver P Y)
    (H : MvPolynomial σ ℂ) : ∃ (m : Polynomial (MvPolynomial (Fin d) ℂ))
      (δ : MvPolynomial (Fin d) ℂ), m.Monic ∧ δ ≠ 0 ∧
      (∀ x : Zeros P, (m.map (eval (projection P Y x))).IsRoot (eval x.1 H)) ∧
      ∀ x : Zeros P, eval (projection P Y x) δ ≠ 0 →
        (m.map (eval (projection P Y x))).derivative.eval (eval x.1 H) ≠ 0 := by
  classical
  -- a monic polynomial of the least degree
  have hex : ∃ n, ∃ m : Polynomial (MvPolynomial (Fin d) ℂ), m.Monic ∧ m.natDegree = n ∧
      ∀ x : Zeros P, (m.map (eval (projection P Y x))).IsRoot (eval x.1 H) := by
    obtain ⟨m, hm, -, hroot, -⟩ := h H
    exact ⟨_, m, hm, rfl, hroot⟩
  obtain ⟨m, hm, hmn, hroot⟩ := Nat.find_spec hex
  obtain ⟨x₀⟩ := ‹Nonempty (Zeros P)›
  obtain ⟨n, hn⟩ : ∃ n, m.natDegree = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := hroot x₀
    rw [hm.natDegree_eq_zero.1 h0] at this
    simp at this
  -- its derivative as a function on the zero set
  let K : MvPolynomial σ ℂ := m.derivative.eval₂ (aeval Y : _ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom H
  have hK (x : Zeros P) :
      eval x.1 K = (m.map (eval (projection P Y x))).derivative.eval (eval x.1 H) := by
    have hc : (eval x.1).comp (aeval Y : _ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom =
        eval (projection P Y x) := MvPolynomial.ringHom_ext (fun z => by simp) fun i => by
      simp [projection]
    rw [Polynomial.hom_eval₂, hc, Polynomial.derivative_map, Polynomial.eval_map]
  have hKP : K ∉ P := fun hKP => by
    have hle : (Polynomial.C (C ((n + 1 : ℂ)⁻¹)) * m.derivative).natDegree ≤ n :=
      (Polynomial.natDegree_C_mul_le _ _).trans (m.natDegree_derivative_le.trans (by omega))
    have hcoeff : (Polynomial.C (C ((n + 1 : ℂ)⁻¹)) * m.derivative).coeff n = 1 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative, ← hn, hm.coeff_natDegree, one_mul,
        ← map_natCast C, ← map_one C, ← map_add, ← map_mul,
        inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n)]
    refine Nat.find_min hex (show n < Nat.find hex by omega)
      ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hle hcoeff,
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff ▸ one_ne_zero), fun x => ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.eval_mul, ← Polynomial.derivative_map,
      ← hK, x.2 K hKP, mul_zero]
  obtain ⟨m', hm', hm0, hroot', -⟩ := h K
  refine ⟨m, m'.coeff 0, hm, hm0 hKP, hroot, fun x hx h0 => hx ?_⟩
  have := hroot' x
  rwa [hK, h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_map] at this

/-- The values of `H` at the points over `y` of the part `B` of the zero set. -/
def IsFiniteOver.values [Finite σ] (h : IsFiniteOver P Y) (B : Set (Zeros P)) (H : MvPolynomial σ ℂ)
    (y : Fin d → ℂ) : Finset ℂ :=
  (((h.finite_fibre y).inter_of_right B).image fun x => eval x.1 H).toFinset

/-- A number is one of these values when `H` takes it at a point of `B` over `y`. -/
theorem IsFiniteOver.mem_values [Finite σ] (h : IsFiniteOver P Y) {B : Set (Zeros P)}
    {H : MvPolynomial σ ℂ} {y : Fin d → ℂ} {s : ℂ} :
    s ∈ h.values B H y ↔ ∃ x ∈ B, projection P Y x = y ∧ eval x.1 H = s := by
  simp [values, and_assoc]

variable {H : MvPolynomial σ ℂ} {m : Polynomial (MvPolynomial (Fin d) ℂ)} {B : Set (Zeros P)}

/-- There are at most as many values as the degree of a monic polynomial with these roots. -/
theorem IsFiniteOver.card_values_le [Finite σ] (h : IsFiniteOver P Y) (hm : m.Monic)
    (hroot : ∀ x : Zeros P, (m.map (eval (projection P Y x))).IsRoot (eval x.1 H))
    (y : Fin d → ℂ) : (h.values B H y).card ≤ m.natDegree := by
  classical
  refine (Finset.card_le_card fun s hs => ?_).trans ((Multiset.toFinset_card_le _).trans
    ((m.map (eval y)).card_roots'.trans (hm.natDegree_map _).le))
  obtain ⟨x, -, rfl, rfl⟩ := h.mem_values.1 hs
  simpa [(hm.map _).ne_zero] using hroot x

/-- The values at the points of an open and closed part move with the points of the affine space. -/
theorem IsFiniteOver.differentiableAt_prod [Finite σ] (h : IsFiniteOver P Y)
    (hroot : ∀ x : Zeros P, (m.map (eval (projection P Y x))).IsRoot (eval x.1 H))
    (hB : IsClosed B) {y₀ : Fin d → ℂ}
    (hB' : ∀ x ∈ B, projection P Y x = y₀ → B ∈ 𝓝 x)
    (hsimple : ∀ x : Zeros P, projection P Y x = y₀ →
      (m.map (eval y₀)).derivative.eval (eval x.1 H) ≠ 0) (c : ℂ) :
    DifferentiableAt ℂ (fun y => ∏ s ∈ h.values B H y, (c - s)) y₀ := by
  classical
  have hV {y s} := h.mem_values (B := B) (H := H) (y := y) (s := s)
  have hc : Continuous fun x : Zeros P => (projection P Y x, eval x.1 H) :=
    continuous_projection.prodMk ((MvPolynomial.continuous_eval H).comp continuous_subtype_val)
  have hr (t : ℂ) (ht : t ∈ h.values B H y₀) : ∃ r : (Fin d → ℂ) → ℂ, DifferentiableAt ℂ r y₀ ∧
      r y₀ = t ∧ ∀ᶠ v in 𝓝 (y₀, t), (m.map (eval v.1)).IsRoot v.2 ↔ r v.1 = v.2 := by
    obtain ⟨x, -, rfl, rfl⟩ := hV.1 ht
    exact exists_root_function m (hroot x) (hsimple x rfl)
  choose! r hrd hr₀ hr using hr
  choose! N hN hNo hNt using fun t ht => eventually_nhds_iff.1 (hr t ht)
  -- the values over `y` are the values of the functions `r t`
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ t ∈ h.values B H y₀, r t y ∈ h.values B H y := by
    refine (Finset.eventually_all _).2 fun t ht => ?_
    obtain ⟨x, hx, hxy, hxt⟩ := hV.1 ht
    have hO : {x | x ∈ B ∧ (projection P Y x, eval x.1 H) ∈ N t} ∈ 𝓝 x :=
      inter_mem (hB' x hx hxy) (hc.continuousAt.preimage_mem_nhds
        ((hNo t ht).mem_nhds (by rw [hxy, hxt]; exact hNt t ht)))
    filter_upwards [hxy ▸ h.isOpenMap.image_mem_nhds hO]
    rintro _ ⟨x, ⟨hx, hxN⟩, rfl⟩
    exact hV.2 ⟨x, hx, rfl, ((hN t ht _ hxN).1 (hroot x)).symm⟩
  have h2 : ∀ᶠ y in 𝓝 y₀, ∀ s ∈ h.values B H y, ∃ t ∈ h.values B H y₀, r t y = s := by
    have hC : IsClosed (B ∩ ⋂ t ∈ h.values B H y₀,
        (fun x => (projection P Y x, eval x.1 H)) ⁻¹' (N t)ᶜ) :=
      hB.inter (isClosed_biInter fun t ht => (hNo t ht).isClosed_compl.preimage hc)
    filter_upwards [(h.isProperMap.isClosedMap _ hC).isOpen_compl.mem_nhds (x := y₀) (by
      rintro ⟨x, ⟨hx, hxN⟩, hxy⟩
      have ht := hV.2 ⟨x, hx, hxy, rfl⟩
      refine mem_iInter₂.1 hxN _ ht ?_
      show (projection P Y x, eval x.1 H) ∈ N _
      rw [hxy]
      exact hNt _ ht)] with y hy s hs
    obtain ⟨x, hx, rfl, rfl⟩ := hV.1 hs
    by_contra! hxN
    exact hy ⟨x, ⟨hx, mem_iInter₂.2 fun t ht hxt => hxN t ht ((hN t ht _ hxt).1 (hroot x))⟩, rfl⟩
  have h3 : ∀ᶠ y in 𝓝 y₀, ∀ t ∈ h.values B H y₀, ∀ t' ∈ h.values B H y₀, t ≠ t' →
      r t y ≠ r t' y :=
    (Finset.eventually_all _).2 fun t ht => (Finset.eventually_all _).2 fun t' ht' =>
      eventually_imp_distrib_left.2 fun hne => ((hrd t ht).continuousAt.ne_iff_eventually_ne
        (hrd t' ht').continuousAt).1 (by rwa [hr₀ t ht, hr₀ t' ht'])
  refine DifferentiableAt.congr_of_eventuallyEq (f := fun y => ∏ t ∈ h.values B H y₀, (c - r t y))
    (HasFDerivAt.finsetProd fun t ht => ((hrd t ht).const_sub c).hasFDerivAt).differentiableAt ?_
  filter_upwards [h1, h2, h3] with y h1 h2 h3
  rw [← Finset.prod_image (g := fun t => r t y) (f := fun s => c - s) fun t ht t' ht' h =>
    by_contra fun hne => h3 t ht t' ht' hne h]
  refine Finset.prod_congr (Finset.ext fun s => ?_) fun _ _ => rfl
  rw [Finset.mem_image]
  exact ⟨h2 s, by rintro ⟨t, ht, rfl⟩; exact h1 t ht⟩

/-- The product of the differences of a number and the values over a point is a polynomial in the
point, up to a factor. -/
theorem IsFiniteOver.exists_eval_eq_mul_prod [Finite σ] (h : IsFiniteOver P Y) (hm : m.Monic)
    (hroot : ∀ x : Zeros P, (m.map (eval (projection P Y x))).IsRoot (eval x.1 H))
    (hB : IsClosed B) {e : MvPolynomial (Fin d) ℂ} (he : e ≠ 0)
    (hB' : ∀ x ∈ B, eval (projection P Y x) e ≠ 0 → B ∈ 𝓝 x)
    (hsimple : ∀ x : Zeros P, eval (projection P Y x) e ≠ 0 →
      (m.map (eval (projection P Y x))).derivative.eval (eval x.1 H) ≠ 0) (c : ℂ) :
    ∃ g : MvPolynomial (Fin d) ℂ, ∀ y, eval y g = eval y e * ∏ s ∈ h.values B H y, (c - s) := by
  classical
  let M (y : Fin d → ℂ) : ℝ := 1 + ‖c‖ + (1 + ∑ i ∈ Finset.range m.natDegree, ‖eval y (m.coeff i)‖)
  have hM (y : Fin d → ℂ) : 1 ≤ M y := by
    have : 0 ≤ ∑ i ∈ Finset.range m.natDegree, ‖eval y (m.coeff i)‖ := by positivity
    have := norm_nonneg c
    simp only [M]
    linarith
  have hle (y : Fin d → ℂ) :
      ‖eval y e * ∏ s ∈ h.values B H y, (c - s)‖ ≤ ‖eval y e‖ * M y ^ m.natDegree := by
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ((Finset.prod_le_prod (g := fun _ => M y)
      (fun _ _ => norm_nonneg _) fun s hs => ?_).trans ?_) (norm_nonneg _)
    · obtain ⟨x, -, rfl, rfl⟩ := h.mem_values.1 hs
      have := norm_le_of_isRoot hm (hroot x)
      exact (norm_sub_le _ _).trans (by simp only [M]; linarith)
    · rw [Finset.prod_const]
      exact pow_le_pow_right₀ (hM y) (h.card_values_le hm hroot y)
  have hMc : Continuous M := continuous_const.add (continuous_const.add
    (continuous_finsetSum _ fun i _ => (MvPolynomial.continuous_eval _).norm))
  have hd (y : Fin d → ℂ) (hy : eval y e ≠ 0) :
      DifferentiableAt ℂ (fun y => eval y e * ∏ s ∈ h.values B H y, (c - s)) y :=
    ((contDiff_eval e).differentiable one_ne_zero y).mul (h.differentiableAt_prod hroot hB
      (fun x hx hxy => hB' x hx (hxy ▸ hy)) (fun x hxy => by
        subst hxy
        exact hsimple x hy) c)
  obtain ⟨C₀, k₀, hC₀, he₀⟩ := exists_norm_eval_le e
  choose C k hC hCk using fun i => exists_norm_eval_le (m.coeff i)
  obtain ⟨g, hg⟩ := Faithful.exists_mvPolynomial_of_growth
    (f := fun y => eval y e * ∏ s ∈ h.values B H y, (c - s))
    (continuous_iff_continuousAt.2 fun y => by
      by_cases hy : eval y e = 0
      · have := squeeze_zero_norm hle (((MvPolynomial.continuous_eval e).norm.mul
          (hMc.pow m.natDegree)).tendsto' y 0 (by simp [hy]))
        rwa [ContinuousAt, hy, zero_mul]
      · exact (hd y hy).continuousAt) he hd
    (k := k₀ + (∑ i ∈ Finset.range m.natDegree, k i) * m.natDegree)
    (C := C₀ * (2 + ‖c‖ + ∑ i ∈ Finset.range m.natDegree, C i) ^ m.natDegree) fun y => by
      refine (hle y).trans ?_
      have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by simp
      have h2 : M y ≤ (2 + ‖c‖ + ∑ i ∈ Finset.range m.natDegree, C i) *
          (1 + ‖y‖) ^ ∑ i ∈ Finset.range m.natDegree, k i := by
        rw [add_mul, Finset.sum_mul]
        have h3 : 2 + ‖c‖ ≤ (2 + ‖c‖) * (1 + ‖y‖) ^ ∑ i ∈ Finset.range m.natDegree, k i :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
        have h4 : ∑ i ∈ Finset.range m.natDegree, ‖eval y (m.coeff i)‖ ≤
            ∑ i ∈ Finset.range m.natDegree,
              C i * (1 + ‖y‖) ^ ∑ i ∈ Finset.range m.natDegree, k i :=
          Finset.sum_le_sum fun i hi => (hCk i y).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)) (hC i))
        simp only [M]
        linarith
      rw [pow_add, pow_mul, mul_mul_mul_comm, ← mul_pow]
      exact mul_le_mul (he₀ y) (pow_le_pow_left₀ (zero_le_one.trans (hM y)) h2 _)
        (pow_nonneg (zero_le_one.trans (hM y)) _) (by positivity)
  exact ⟨g, fun y => (hg y).symm⟩

/-- The points over which the values of `H` are also taken on the part `B` are the zeros of a
polynomial, up to a factor. -/
theorem IsFiniteOver.exists_eval_eq_zero_iff [Finite σ] (h : IsFiniteOver P Y) (hm : m.Monic)
    (hroot : ∀ x : Zeros P, (m.map (eval (projection P Y x))).IsRoot (eval x.1 H))
    (hB : IsClosed B) {e : MvPolynomial (Fin d) ℂ} (he : e ≠ 0)
    (hB' : ∀ x ∈ B, eval (projection P Y x) e ≠ 0 → B ∈ 𝓝 x)
    (hsimple : ∀ x : Zeros P, eval (projection P Y x) e ≠ 0 →
      (m.map (eval (projection P Y x))).derivative.eval (eval x.1 H) ≠ 0) :
    ∃ g : MvPolynomial σ ℂ, ∀ x : Zeros P, eval x.1 g = 0 ↔ eval (projection P Y x) e = 0 ∨
      ∃ x' ∈ B, projection P Y x' = projection P Y x ∧ eval x'.1 H = eval x.1 H := by
  classical
  choose g hg using h.exists_eval_eq_mul_prod hm hroot hB he hB' hsimple
  refine ⟨∑ j ∈ Finset.range (m.natDegree + 1), Polynomial.aeval H
    (Lagrange.basis (Finset.range (m.natDegree + 1)) (fun j : ℕ => (j : ℂ)) j) * bind₁ Y (g j),
    fun x => ?_⟩
  have key : eval x.1 (∑ j ∈ Finset.range (m.natDegree + 1), Polynomial.aeval H
      (Lagrange.basis (Finset.range (m.natDegree + 1)) (fun j : ℕ => (j : ℂ)) j) * bind₁ Y (g j)) =
      eval (projection P Y x) e * ∏ s ∈ h.values B H (projection P Y x), (eval x.1 H - s) := by
    have hp : (∏ s ∈ h.values B H (projection P Y x),
        (Polynomial.X - Polynomial.C s)).natDegree ≤ m.natDegree := by
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
      exact h.card_values_le hm hroot _
    have := Faithful.eval_eq_sum_basis hp (eval x.1 H)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at this
    rw [this, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : eval x.1 (bind₁ Y (g j)) = eval (projection P Y x) (g j) := eval₂Hom_bind₁ _ _ _ _
    have h2 (q : Polynomial ℂ) : eval x.1 (Polynomial.aeval H q) = q.eval (eval x.1 H) :=
      (Polynomial.aeval_algHom_apply (aeval x.1) H q).symm
    rw [map_mul, h1, h2, hg, mul_left_comm]
  rw [key, mul_eq_zero, Finset.prod_eq_zero_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨x', hx', hxx, rfl⟩ := h.mem_values.1 hs
    exact ⟨x', hx', hxx, (sub_eq_zero.1 hxs).symm⟩
  · rintro ⟨x', hx', hxx, hxH⟩
    exact ⟨_, h.mem_values.2 ⟨x', hx', hxx, rfl⟩, sub_eq_zero.2 hxH.symm⟩

end Projection

variable {σ : Type*} [Finite σ]

/-- **An irreducible complex algebraic set without a hypersurface is connected.** -/
theorem isPreconnected_zeros {P : Ideal (MvPolynomial σ ℂ)} [P.IsPrime] (f : MvPolynomial σ ℂ) :
    IsPreconnected {x : σ → ℂ | (∀ p ∈ P, eval x p = 0) ∧ eval x f ≠ 0} := by
  refine isPreconnected_closed_iff.2 fun t t' ht ht' hS => ?_
  rintro ⟨b, ⟨hb, hbf⟩, hbt⟩ ⟨b', ⟨hb', hbf'⟩, hbt'⟩
  by_contra! hne
  have hfP : f ∉ P := fun h => hbf (hb f h)
  obtain ⟨d, Y, h⟩ := exists_isFiniteOver P
  obtain ⟨n, hn, hn0, hnroot, -⟩ := h f
  obtain ⟨H, hH⟩ := exists_injOn_eval (((h.finite_fibre (projection P Y ⟨b, hb⟩)).union
    (h.finite_fibre (projection P Y ⟨b', hb'⟩))).image Subtype.val)
  have : Nonempty (Zeros P) := ⟨⟨b, hb⟩⟩
  obtain ⟨m, δ, hm, hδ, hroot, hsimple⟩ := h.exists_simple H
  have he : n.coeff 0 * δ ≠ 0 := mul_ne_zero (hn0 hfP) hδ
  have hef (x : Zeros P) (hx : eval (projection P Y x) (n.coeff 0 * δ) ≠ 0) : eval x.1 f ≠ 0 := by
    intro h0
    have := hnroot x
    rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map] at this
    exact hx (by rw [map_mul, this, zero_mul])
  have hc : Continuous fun x : Zeros P => (projection P Y x, eval x.1 H) :=
    continuous_projection.prodMk ((MvPolynomial.continuous_eval H).comp continuous_subtype_val)
  -- for each of the two parts, a polynomial that vanishes on it
  have key (t t' : Set (σ → ℂ)) (ht : IsClosed t) (ht' : IsClosed t')
      (hS : {x : σ → ℂ | (∀ p ∈ P, eval x p = 0) ∧ eval x f ≠ 0} ⊆ t ∪ t')
      (hne : {x : σ → ℂ | (∀ p ∈ P, eval x p = 0) ∧ eval x f ≠ 0} ∩ (t ∩ t') = ∅) :
      ∃ g, (∀ x : Zeros P, eval (projection P Y x) (n.coeff 0 * δ) = 0 ∨ x.1 ∈ t → eval x.1 g = 0) ∧
        (g ∈ P → b ∈ t ∧ b' ∈ t) := by
    have hB : IsClosed {x : Zeros P | x.1 ∈ t} := ht.preimage continuous_subtype_val
    obtain ⟨g, hg⟩ := h.exists_eval_eq_zero_iff hm hroot hB he (fun x hx hxe => by
      filter_upwards [(ht'.isOpen_compl.preimage continuous_subtype_val).mem_nhds
        fun hx' => hne.le ⟨⟨x.2, hef x hxe⟩, hx, hx'⟩, (isOpen_ne_fun
          ((MvPolynomial.continuous_eval f).comp continuous_subtype_val) continuous_const).mem_nhds
            (hef x hxe)] with z hz hzf
      exact (hS ⟨z.2, hzf⟩).resolve_right hz) fun x hx =>
        hsimple x (right_ne_zero_of_mul (by rwa [← map_mul]))
    refine ⟨g, fun x hx => (hg x).2 (hx.imp_right fun hx => ⟨x, hx, rfl, rfl⟩), fun hgP => ?_⟩
    have huniv (x : Zeros P) : x ∈ (fun x : Zeros P => (projection P Y x, eval x.1 H)) ⁻¹'
        ((fun x : Zeros P => (projection P Y x, eval x.1 H)) '' {x : Zeros P | x.1 ∈ t}) := by
      refine closure_minimal (fun x hx => ?_) ((h.isClosedMap_prodMk H _ hB).preimage hc)
        ((dense_eval_ne_zero he).preimage h.isOpenMap x)
      obtain ⟨x', hx', hxx, hxH⟩ := ((hg x).1 (x.2 g hgP)).resolve_left hx
      exact ⟨x', hx', Prod.ext hxx hxH⟩
    constructor
    · obtain ⟨x, hx, hxx⟩ := huniv ⟨b, hb⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxx
      have hxb : x.1 = b := hH ⟨x, .inl h1, rfl⟩ ⟨⟨b, hb⟩, .inl rfl, rfl⟩ h2
      exact hxb ▸ hx
    · obtain ⟨x, hx, hxx⟩ := huniv ⟨b', hb'⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxx
      have hxb : x.1 = b' := hH ⟨x, .inr h1, rfl⟩ ⟨⟨b', hb'⟩, .inr rfl, rfl⟩ h2
      exact hxb ▸ hx
  obtain ⟨g, hg, hgP⟩ := key t t' ht ht' hS hne
  obtain ⟨g', hg', hgP'⟩ := key t' t ht' ht (by rwa [union_comm]) (by rwa [inter_comm t' t])
  have hgg : g * g' ∈ P := by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P, mem_vanishingIdeal_iff]
    intro x hx
    rw [map_mul, mul_eq_zero]
    by_cases hxe : eval (projection P Y ⟨x, hx⟩) (n.coeff 0 * δ) = 0
    · exact .inl (hg ⟨x, hx⟩ (.inl hxe))
    · exact (hS ⟨hx, hef ⟨x, hx⟩ hxe⟩).imp (fun hx' => hg ⟨x, hx⟩ (.inr hx'))
        fun hx' => hg' ⟨x, hx⟩ (.inr hx')
  obtain hP | hP := Ideal.IsPrime.mem_or_mem ‹_› hgg
  · exact hne.le ⟨⟨hb', hbf'⟩, (hgP hP).2, hbt'⟩
  · exact hne.le ⟨⟨hb, hbf⟩, hbt, (hgP' hP).1⟩

/-- A part of an algebraic set without a hypersurface that contains each connected set that it meets
contains a Zariski neighbourhood of each of its points. -/
theorem exists_eval_ne_zero_of_isPreconnected {I : Set (MvPolynomial σ ℂ)} {f : MvPolynomial σ ℂ}
    {O : Set (σ → ℂ)} (hO : ∀ s ⊆ {x | (∀ p ∈ I, eval x p = 0) ∧ eval x f ≠ 0}, IsPreconnected s →
      (s ∩ O).Nonempty → s ⊆ O) {w : σ → ℂ} (hw : w ∈ O) (hwf : eval w f ≠ 0) :
    ∃ h : MvPolynomial σ ℂ, eval w h ≠ 0 ∧
      ∀ x, (∀ p ∈ I, eval x p = 0) → eval x f ≠ 0 → eval x h ≠ 0 → x ∈ O := by
  classical
  have hfin := (Ideal.span I).finite_minimalPrimes_of_isNoetherianRing
  -- a polynomial in the minimal primes that do not vanish at the point
  obtain ⟨h, hh, hhw⟩ : ∃ h ∈ {P ∈ hfin.toFinset | ¬P ≤ RingHom.ker (eval w)}.inf id,
      h ∉ RingHom.ker (eval w) := by
    refine SetLike.not_le_iff_exists.1 fun h => ?_
    obtain ⟨P, hP, hPw⟩ := (Ideal.IsPrime.inf_le' (RingHom.ker_isPrime (eval w))).1 h
    exact (Finset.mem_filter.1 hP).2 hPw
  refine ⟨h, hhw, fun x hx hxf hxh => ?_⟩
  have := RingHom.ker_isPrime (eval x)
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker (eval x))
    (Ideal.span_le.2 hx)
  have := hP.1.1
  have hPw : P ≤ RingHom.ker (eval w) := by
    by_contra hPw
    exact hxh (hPx (Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hP, hPw⟩) hh))
  exact hO _ (fun y hy => ⟨fun p hp => hy.1 p (hP.1.2 (Ideal.subset_span hp)), hy.2⟩)
    (isPreconnected_zeros (P := P) f) ⟨w, ⟨fun p hp => hPw hp, hwf⟩, hw⟩ ⟨fun p hp => hPx hp, hxf⟩

end FurtherNotions.WeightFiltration
