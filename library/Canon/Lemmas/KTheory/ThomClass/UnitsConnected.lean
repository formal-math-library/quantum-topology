/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Opposite
import Canon.Lemmas.KTheory.ThomClass.ThomGenerators
import Canon.Lemmas.FurtherProofs.PushForward.PowerSpan
import Canon.Lemmas.FurtherProofs.PushForward.RepUnits
import Canon.Lemmas.FurtherProofs.PushForward.TorusCharacters
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# The units of the representation ring of a connected group

The units of the representation ring of a connected compact group are the classes of the characters
with values in the circle, up to sign: near the unit of the group the eigenvalues have logarithms
that add up, so a unit has a single eigenvalue there, which is its determinant, and a matrix
coefficient of a connected group that vanishes near the unit vanishes.

Hence the Thom class of a module of spinors times a unit is again the Thom class of one.

## Main definitions

* `KTheory.HasCharacterUnits`: the units of the representation ring are characters, up to sign.
* `KTheory.SpinorModule.twist`: the spinors times a character.

## Main results

* `Matrix.trace_pow_eq_sum_roots_charpoly`: the traces of the powers of a matrix.
* `KTheory.exists_eq_charClass_of_repAct_eq_repOne`: the units of the representation ring.
* `KTheory.IsFreeGenerator.exists_eq_thomClass`: free generators are Thom classes.
-/

noncomputable section

open Filter Topology Module
open scoped Matrix.Norms.L2Operator

/-- **The traces of the powers of a matrix** are the power sums of its eigenvalues. -/
theorem Matrix.trace_pow_eq_sum_roots_charpoly {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n]
    [DecidableEq n] (A : Matrix n n K) (k : ℕ) :
    (A ^ k).trace = (A.charpoly.roots.map (· ^ k)).sum := by
  classical
  let T : Module.End K (n → K) := Matrix.toLinAlgEquiv' A
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.independent_maxGenEigenspace T.iSup_maxGenEigenspace_eq_top
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep T.independent_maxGenEigenspace
  have hT : ∀ (k : ℕ) (μ : K), Set.MapsTo (T ^ k) (T.maxGenEigenspace μ) (T.maxGenEigenspace μ) :=
    fun k => T.mapsTo_maxGenEigenspace_of_comm ((Commute.refl T).pow_right k)
  have hc : ∀ μ, finrank K (T.maxGenEigenspace μ) = A.charpoly.roots.count μ := fun μ => by
    rw [LinearMap.finrank_maxGenEigenspace_eq, Polynomial.count_roots]
    exact congrArg _ (Matrix.charpoly_toLin' A)
  have key : ∀ (μ : K), LinearMap.trace K _ ((T ^ k).restrict (hT k μ)) =
      A.charpoly.roots.count μ • μ ^ k := fun μ => by
    induction k with
    | zero =>
      rw [← hc, pow_zero μ, nsmul_one]
      exact LinearMap.trace_one K _
    | succ k ih =>
      have hμ := T.mapsTo_maxGenEigenspace_of_comm rfl μ
      have h := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent
        (f := (T ^ k).restrict (hT k μ)) (g := T.restrict hμ) μ
        (LinearMap.restrict_commute ((Commute.refl T).pow_left k) _ _)
        (T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)
      rw [ih] at h
      exact h.trans (by rw [pow_succ' μ, mul_smul_comm])
  have hA : (A ^ k).trace = LinearMap.trace K _ (T ^ k) := by
    rw [← map_pow]
    exact (Matrix.trace_toLin'_eq (A ^ k)).symm
  rw [hA, LinearMap.trace_eq_sum_trace_restrict' hds hfin (hT k), Finset.sum_multiset_map_count]
  refine Finset.sum_congr (Finset.ext fun μ => ?_) fun μ _ => key μ
  rw [Set.Finite.mem_toFinset, Multiset.mem_toFinset, ← Multiset.count_ne_zero, ← hc]
  exact (Submodule.finrank_eq_zero (S := T.maxGenEigenspace μ)).not.symm

/-- The values of exponential sums at the natural numbers determine them if the exponents are in a
strip. -/
theorem AddMonoidAlgebra.eq_of_forall_lift_exp_eq {a b : AddMonoidAlgebra ℤ ℂ}
    (ha : ∀ z ∈ a.coeff.support, |z.im| < Real.pi) (hb : ∀ z ∈ b.coeff.support, |z.im| < Real.pi)
    (h : ∀ k : ℕ, AddMonoidAlgebra.lift ℤ ℂ ℂ ((powMonoidHom k).comp Complex.expMonoidHom) a =
      AddMonoidAlgebra.lift ℤ ℂ ℂ ((powMonoidHom k).comp Complex.expMonoidHom) b) : a = b := by
  classical
  let S : Set ℂ := {z | |z.im| < Real.pi}
  have hli : LinearIndepOn ℂ (fun z : ℂ => fun k : ℕ => Complex.exp z ^ k) S :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp
      (fun z : S => powersHom ℂ (Complex.exp z)) fun z z' hz => Subtype.ext <|
        Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.1 z.2).1 (abs_lt.1 z.2).2.le
          (abs_lt.1 z'.2).1 (abs_lt.1 z'.2).2.le ((powersHom ℂ).injective hz)
  have hS : ∀ z ∈ (a - b).coeff.support, z ∈ S := fun z hz => by
    rcases Finset.mem_union.1 (Finsupp.support_sub hz) with h | h
    exacts [ha z h, hb z h]
  have h0 := linearIndepOn_iff.1 hli ((a - b).coeff.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero)
    (fun z hz => hS z (Finsupp.support_mapRange hz)) (funext fun k => by
      have := sub_eq_zero.2 (h k)
      rw [← map_sub, AddMonoidAlgebra.lift_apply] at this
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (fun z => by rw [zero_smul]),
        Finsupp.sum, Finset.sum_apply]
      exact Eq.trans (Finset.sum_congr rfl fun z _ => (zsmul_eq_mul _ _).symm) this)
  exact sub_eq_zero.1 (AddMonoidAlgebra.ext (Finsupp.ext fun z =>
    Int.cast_injective ((DFunLike.congr_fun h0 z).trans Int.cast_zero.symm)))

/-- **Differences of multisets with inverse power sums.**  If the power sums of two differences of
multisets of numbers with positive real part are inverse to each other, then each difference is one
number, up to sign. -/
theorem Multiset.exists_eq_cons_of_powerSum {s t s' t' : Multiset ℂ} (hs : ∀ z ∈ s, 0 < z.re)
    (ht : ∀ z ∈ t, 0 < z.re) (hs' : ∀ z ∈ s', 0 < z.re) (ht' : ∀ z ∈ t', 0 < z.re)
    (h : ∀ k : ℕ, ((s.map (· ^ k)).sum - (t.map (· ^ k)).sum) *
      ((s'.map (· ^ k)).sum - (t'.map (· ^ k)).sum) = 1) :
    (∃ z, s = z ::ₘ t) ∨ ∃ z, t = z ::ₘ s := by
  classical
  let F : Multiset ℂ → AddMonoidAlgebra ℤ ℂ := fun s =>
    (s.map fun z => AddMonoidAlgebra.single (Complex.log z) (1 : ℤ)).sum
  have hF : ∀ s w, (F s).coeff w = (s.map Complex.log).count w := fun s w => by
    induction s using Multiset.induction with
    | empty => simp [F]
    | cons z s ih =>
      simp only [F, Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons] at ih ⊢
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      simp [add_comm, eq_comm]
  have hlog : ∀ {s : Multiset ℂ}, (∀ z ∈ s, 0 < z.re) → ∀ z ∈ s, Complex.exp (Complex.log z) = z :=
    fun hs z hz => Complex.exp_log fun h => by simpa [h] using hs z hz
  have hev : ∀ {s : Multiset ℂ}, (∀ z ∈ s, 0 < z.re) → ∀ k : ℕ, AddMonoidAlgebra.lift ℤ ℂ ℂ
      ((powMonoidHom k).comp Complex.expMonoidHom) (F s) = (s.map (· ^ k)).sum := fun hs k => by
    rw [map_multiset_sum, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun z hz => ?_)
    rw [Function.comp_apply, AddMonoidAlgebra.lift_single, one_smul]
    exact congrArg (· ^ k) (hlog hs z hz)
  have hsub : ∀ {s t : Multiset ℂ}, (∀ z ∈ s, 0 < z.re) → (∀ z ∈ t, 0 < z.re) →
      ∀ w ∈ (F s - F t).coeff.support, |w.im| < Real.pi / 2 := fun hs ht w hw => by
    have key : ∀ {s : Multiset ℂ}, (∀ z ∈ s, 0 < z.re) → w ∈ (F s).coeff.support →
        |w.im| < Real.pi / 2 := fun hs hw => by
      rw [Finsupp.mem_support_iff, hF, Nat.cast_ne_zero, Multiset.count_ne_zero,
        Multiset.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [Complex.log_im]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hs z hz))
    rcases Finset.mem_union.1 (Finsupp.support_sub hw) with h | h
    exacts [key hs h, key ht h]
  have hmul : (F s - F t) * (F s' - F t') = 1 := by
    refine AddMonoidAlgebra.eq_of_forall_lift_exp_eq (fun w hw => ?_) (fun w hw => ?_) fun k => ?_
    · obtain ⟨u, hu, v, hv, rfl⟩ :=
        Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ hw)
      have h₁ := abs_lt.1 (hsub hs ht u hu)
      have h₂ := abs_lt.1 (hsub hs' ht' v hv)
      rw [Complex.add_im, abs_lt]
      constructor <;> linarith
    · rw [AddMonoidAlgebra.support_coeff_one, Finset.mem_zero] at hw
      simpa [hw] using Real.pi_pos
    · rw [map_mul, map_sub, map_sub, hev hs, hev ht, hev hs', hev ht', h, map_one]
  obtain ⟨c, ε, hc⟩ := AddMonoidAlgebra.exists_eq_single_of_mul_eq_one hmul
  have key : ∀ {s t : Multiset ℂ}, (∀ z ∈ s, 0 < z.re) → (∀ z ∈ t, 0 < z.re) →
      F s - F t = AddMonoidAlgebra.single c 1 → ∃ z, s = z ::ₘ t := fun {s t} hs ht hc => by
    have h₁ : s.map Complex.log = c ::ₘ t.map Complex.log := Multiset.ext.2 fun w => by
      have := congrArg (fun f => f.coeff w) (sub_eq_iff_eq_add.1 hc)
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hF, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply] at this
      rw [Multiset.count_cons]
      split_ifs at this ⊢ <;> first | omega | simp_all
    have hexp : ∀ {s : Multiset ℂ}, (∀ z ∈ s, 0 < z.re) →
        (s.map Complex.log).map Complex.exp = s := fun hs => by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl (hlog hs)).trans (Multiset.map_id _)
    exact ⟨Complex.exp c, by rw [← hexp hs, h₁, Multiset.map_cons, hexp ht]⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl (key hs ht hc)
  · refine Or.inr (key ht hs ?_)
    rw [← neg_sub, hc, ← AddMonoidAlgebra.single_neg]
    rfl

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Near the unit the eigenvalues of a representation have positive real parts. -/
theorem eventually_forall_roots_charpoly_re_pos {d : ℕ} {V : G →* Matrix (Fin d) (Fin d) ℂ}
    (hV : Continuous V) : ∀ᶠ g in 𝓝 1, ∀ z ∈ (V g).charpoly.roots, 0 < z.re := by
  have h : Tendsto (fun g => ‖V g - 1‖ * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖) (𝓝 1) (𝓝 0) := by
    have h : Continuous fun g => ‖V g - 1‖ * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ :=
      (hV.sub continuous_const).norm.mul_const _
    simpa using h.tendsto 1
  filter_upwards [h.eventually_lt_const one_pos] with g hg z hz
  have hs : z - 1 ∈ spectrum ℂ (V g - 1) := by
    have h := spectrum.sub_singleton_eq (V g) (1 : ℂ)
    rw [map_one] at h
    exact h ▸ Set.sub_mem_sub (Matrix.mem_spectrum_iff_isRoot_charpoly.2
      (Polynomial.isRoot_of_mem_roots hz)) rfl
  have h₁ := (Complex.abs_re_le_norm (z - 1)).trans_lt
    ((spectrum.norm_le_norm_mul_of_mem hs).trans_lt hg)
  rw [Complex.sub_re, Complex.one_re, abs_lt] at h₁
  linarith

variable [IsTopologicalGroup G]

/-- **A matrix coefficient of a connected group** that vanishes near the unit vanishes. -/
theorem eq_zero_of_eventually_apply_eq_zero [ConnectedSpace G] {A : Type*} [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] [TopologicalSpace A] [ContinuousMul A] {θ : G →* A} (hθ : Continuous θ)
    {l : A →ₗ[ℂ] ℂ} (hl : Continuous l) (h : ∀ᶠ g in 𝓝 1, l (θ g) = 0) (g : G) : l (θ g) = 0 := by
  let W : Set G → Submodule ℂ A := fun U => Submodule.span ℂ (θ '' U)
  let S : Set (Set G) := {U | U ∈ 𝓝 1}
  have hS : S.Nonempty := ⟨_, univ_mem⟩
  let U := Function.argminOn (fun U => finrank ℂ (W U)) S hS
  have hU : U ∈ 𝓝 1 := Function.argminOn_mem _ S hS
  have hW : ∀ V ∈ 𝓝 (1 : G), V ⊆ U → W V = W U := fun V hV hVU =>
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono hVU))
      (Function.argminOn_le (fun U => finrank ℂ (W U)) S hV)
  have key : ∀ (V : Set G) (x : A), V ∈ 𝓝 1 → V ⊆ U → (∀ v ∈ V, l (x * θ v) = 0) →
      ∀ w ∈ W U, l (x * w) = 0 := fun V x hV hVU h w hw => by
    rw [← hW V hV hVU] at hw
    exact (Submodule.span_le (p := LinearMap.ker (l.comp (LinearMap.mulLeft ℂ x)))).2
      (by rintro _ ⟨v, hv, rfl⟩; exact h v hv) hw
  let Z : Set G := {g | ∀ w ∈ W U, l (θ g * w) = 0}
  have hZ : IsClosed Z := by
    have : Z = ⋂ w ∈ W U, {g | l (θ g * w) = 0} := by ext; simp [Z]
    rw [this]
    exact isClosed_biInter fun w _ => isClosed_eq (hl.comp (hθ.mul continuous_const))
      continuous_const
  have hZo : IsOpen Z := isOpen_iff_mem_nhds.2 fun g hg => by
    obtain ⟨V, hV, hVU⟩ := exists_nhds_one_split hU
    have hg' : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
      rw [← inv_mul_cancel g]
      exact (continuous_const_mul g⁻¹).tendsto g
    filter_upwards [hg' hV] with x hx
    refine key _ _ (inter_mem hV hU) Set.inter_subset_right fun v hv => ?_
    rw [← map_mul, ← mul_inv_cancel_left g x, mul_assoc, map_mul]
    exact hg _ (Submodule.subset_span ⟨_, hVU _ hx v hv.1, rfl⟩)
  have h1 : (1 : G) ∈ Z := key _ _ (inter_mem hU h) Set.inter_subset_left fun v hv => by
    rw [map_one, one_mul]
    exact hv.2
  have hg : g ∈ Z := IsClopen.eq_univ ⟨hZ, hZo⟩ ⟨1, h1⟩ ▸ Set.mem_univ g
  simpa using hg 1 (Submodule.subset_span ⟨1, mem_of_mem_nhds hU, map_one θ⟩)

/-- A unit of the ring of characters of a connected group is a character of degree one if its rank
is positive. -/
theorem exists_monoidHom_eq_trace_sub [ConnectedSpace G] {k m k' m' : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} {W : G →* Matrix (Fin m) (Fin m) ℂ}
    {V' : G →* Matrix (Fin k') (Fin k') ℂ} {W' : G →* Matrix (Fin m') (Fin m') ℂ}
    (hV : Continuous V) (hW : Continuous W) (hV' : Continuous V') (hW' : Continuous W')
    (h : ∀ g, ((V g).trace - (W g).trace) * ((V' g).trace - (W' g).trace) = 1) (hkm : m ≤ k) :
    ∃ χ : G →* ℂ, Continuous χ ∧ ∀ g, (V g).trace - (W g).trace = χ g := by
  let χ : G →* ℂ :=
    { toFun := fun g => (V g).det * (W g⁻¹).det
      map_one' := by simp
      map_mul' := fun a b => by
        rw [mul_inv_rev, map_mul, map_mul, Matrix.det_mul, Matrix.det_mul]
        ring }
  have hχ : Continuous χ := hV.matrix_det.mul (hW.comp continuous_inv).matrix_det
  refine ⟨χ, hχ, fun g => sub_eq_zero.1 ?_⟩
  let l : Matrix (Fin k) (Fin k) ℂ × Matrix (Fin m) (Fin m) ℂ × ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin k) ℂ ℂ).comp (LinearMap.fst ℂ _ _) -
      (Matrix.traceLinearMap (Fin m) ℂ ℂ).comp ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)) -
      (LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)
  refine eq_zero_of_eventually_apply_eq_zero (θ := V.prod (W.prod χ)) (hV.prodMk (hW.prodMk hχ))
    (l := l) ?_ ?_ g
  · exact (continuous_fst.matrix_trace.sub continuous_snd.fst.matrix_trace).sub continuous_snd.snd
  filter_upwards [eventually_forall_roots_charpoly_re_pos hV,
    eventually_forall_roots_charpoly_re_pos hW, eventually_forall_roots_charpoly_re_pos hV',
    eventually_forall_roots_charpoly_re_pos hW'] with g h₁ h₂ h₃ h₄
  have hcard : ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ), A.charpoly.roots.card = d := fun A => by
    rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, A.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  obtain ⟨z, hz⟩ : ∃ z, (V g).charpoly.roots = z ::ₘ (W g).charpoly.roots := by
    refine (Multiset.exists_eq_cons_of_powerSum h₁ h₂ h₃ h₄ fun j => ?_).resolve_right ?_
    · rw [← Matrix.trace_pow_eq_sum_roots_charpoly, ← Matrix.trace_pow_eq_sum_roots_charpoly,
        ← Matrix.trace_pow_eq_sum_roots_charpoly, ← Matrix.trace_pow_eq_sum_roots_charpoly,
        ← map_pow, ← map_pow, ← map_pow, ← map_pow, h]
    · rintro ⟨z, hz⟩
      have := congrArg Multiset.card hz
      rw [Multiset.card_cons, hcard, hcard] at this
      omega
  have hdet : (W g).det * (W g⁻¹).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
  show (V g).trace - (W g).trace - (V g).det * (W g⁻¹).det = 0
  rw [Matrix.trace_eq_sum_roots_charpoly, Matrix.trace_eq_sum_roots_charpoly,
    Matrix.det_eq_prod_roots_charpoly (V g), hz, Multiset.sum_cons, Multiset.prod_cons,
    ← Matrix.det_eq_prod_roots_charpoly, mul_assoc, hdet]
  ring

variable [CompactSpace G]

omit [IsTopologicalGroup G] in
/-- A character of a compact group has values in the circle. -/
theorem norm_apply_eq_one_of_continuous {χ : G →* ℂ} (hχ : Continuous χ) (g : G) : ‖χ g‖ = 1 := by
  have hle : ∀ g, ‖χ g‖ ≤ 1 := fun g => by
    obtain ⟨C, hC⟩ := (isCompact_range hχ.norm).bddAbove
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    refine hn.not_ge ?_
    rw [← norm_pow, ← map_pow]
    exact hC ⟨_, rfl⟩
  have h : ‖χ g‖ * ‖χ g⁻¹‖ = 1 := by
    rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
  nlinarith [norm_nonneg (χ g), norm_nonneg (χ g⁻¹), hle g, hle g⁻¹]

variable (G) in
/-- The units of the representation ring of the group are the classes of the characters, up to
sign. -/
def HasCharacterUnits : Prop :=
  ∀ r r' : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)), repAct r r' = repOne G →
    ∃ (χ : G →* ℂ) (hχ : Continuous χ), r = charClass χ hχ ∨ r = -charClass χ hχ

/-- **The units of the representation ring** of a connected compact group are the classes of the
characters, up to sign. -/
theorem exists_eq_charClass_of_repAct_eq_repOne [ConnectedSpace G]
    {r r' : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))} (h : repAct r r' = repOne G) :
    ∃ (χ : G →* ℂ) (hχ : Continuous χ), r = charClass χ hχ ∨ r = -charClass χ hχ := by
  obtain ⟨k, m, V, hV, W, hW, rfl⟩ := FurtherProofs.PushForward.exists_eq_repClass_sub r
  obtain ⟨k', m', V', hV', W', hW', rfl⟩ := FurtherProofs.PushForward.exists_eq_repClass_sub r'
  have hc : ∀ {d e : ℕ} {V : G →* Matrix (Fin d) (Fin d) ℂ} {W : G →* Matrix (Fin e) (Fin e) ℂ}
      (hV : Continuous V) (hW : Continuous W) (g : G),
      equivariantK0.character g (repClass V hV - repClass W hW) = (V g).trace - (W g).trace :=
    fun hV hW g => by
      rw [map_sub, repClass, repClass, equivariantK0.character_idemClass_one,
        equivariantK0.character_idemClass_one]
  have h' : ∀ g, ((V g).trace - (W g).trace) * ((V' g).trace - (W' g).trace) = 1 := fun g => by
    rw [← hc hV hW, ← hc hV' hW',
      ← FurtherProofs.CoherentStates.character_k0Product (isCommutingPair_numbers 1)]
    exact (congrArg _ h).trans (character_repOne g)
  rcases le_total m k with hkm | hkm
  · obtain ⟨χ, hχ, h⟩ := exists_monoidHom_eq_trace_sub hV hW hV' hW' h' hkm
    exact ⟨χ, hχ, Or.inl (equivariantK0.eq_of_character_eq fun g => by
      rw [hc, h, character_charClass])⟩
  · obtain ⟨χ, hχ, h⟩ := exists_monoidHom_eq_trace_sub hW hV hW' hV'
      (fun g => by linear_combination h' g) hkm
    exact ⟨χ, hχ, Or.inr (equivariantK0.eq_of_character_eq fun g => by
      rw [hc, map_neg, character_charClass, ← h, neg_sub])⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] {q : V → ℝ}

/-- **The spinors times a character.** -/
def SpinorModule.twist (S : SpinorModule G V q) {χ : G →* ℂ} (hχ : Continuous χ) :
    SpinorModule G V q :=
  { S with
    rep := scalarTwistRep χ S.rep
    continuous_rep := hχ.smul S.continuous_rep
    rep_mem_unitary := fun g => Matrix.mem_unitaryGroup_iff.2 <| by
      rw [scalarTwistRep_apply, star_smul, smul_mul_smul_comm,
        Matrix.mem_unitaryGroup_iff.1 (S.rep_mem_unitary g), Complex.star_def, Complex.mul_conj',
        norm_apply_eq_one_of_continuous hχ, Complex.ofReal_one, one_pow, one_smul]
    rep_even := fun g i j h => by
      rw [scalarTwistRep_apply, Matrix.smul_apply, S.rep_even g i j h, smul_zero]
    rep_clifford := fun g v => by
      rw [scalarTwistRep_apply, smul_mul_assoc, mul_smul_comm, S.rep_clifford] }

variable [ContinuousSMul G V]

omit [IsTopologicalGroup G] in
/-- The Thom class of the spinors times a character is the product. -/
theorem SpinorModule.thomClass_twist (S : SpinorModule G V q) {χ : G →* ℂ} (hχ : Continuous χ) :
    (S.twist hχ).thomClass = repAct (charClass χ hχ) S.thomClass := by
  rw [repAct_charClass, thomClass, thomClass, map_sub, twistClass_of, twistClass_of]
  rfl

/-- **Free generators are Thom classes** if the representation has spinors and the units of the
representation ring are characters, up to sign. -/
theorem HasCharacterUnits.exists_eq_thomClass (h : HasCharacterUnits G) {u : ScalarK G V}
    (hu : IsFreeGenerator u) (S : SpinorModule G V q) :
    ∃ S' : SpinorModule G V q, u = S'.thomClass := by
  have hS := S.isFreeGenerator_thomClass_of_compact
  obtain ⟨r, hr, -⟩ := hS.2 u hu.1
  obtain ⟨r', hr', -⟩ := hu.2 S.thomClass hS.1
  obtain ⟨χ, hχ, rfl | rfl⟩ := h r r' ((hu.2 u hu.1).unique
    (((repAct_repAct r r' u).symm.trans (congrArg (repAct r) hr')).trans hr) (repAct_repOne u))
  · exact ⟨S.twist hχ, hr.symm.trans (S.thomClass_twist hχ).symm⟩
  · refine ⟨(S.twist hχ).opposite, ?_⟩
    rw [SpinorModule.thomClass_opposite, S.thomClass_twist, ← hr, map_neg, AddMonoidHom.neg_apply]

/-- **Free generators are Thom classes** if the group is connected and the representation has
spinors. -/
theorem IsFreeGenerator.exists_eq_thomClass [ConnectedSpace G] {u : ScalarK G V}
    (hu : IsFreeGenerator u) (S : SpinorModule G V q) :
    ∃ S' : SpinorModule G V q, u = S'.thomClass :=
  HasCharacterUnits.exists_eq_thomClass (fun _ _ => exists_eq_charClass_of_repAct_eq_repOne) hu S

end KTheory
