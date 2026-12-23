/-
Every simply connected compact form has a frame.
-/
import Canon.Lemmas.Lie.CompactStrata.Frame
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Canon.Lemmas.WittenVolume.Semisimple

/-!
# Frames of simply connected compact forms

A compact group of matrices is conjugate to a group of unitary matrices, so the conjugate
transpose gives the conjugation of the complexified Lie algebra whose fixed points are the Lie
algebra of the group, and the Killing form is negative on a vector and its conjugate.  The
centraliser of a maximal abelian subspace of the fixed points is then a Cartan subalgebra stable
under the conjugation, and rescaled Chevalley generators for it form a frame.

## Main results

* `LieStrata.exists_isCompactFrame_of_conj_h`: frames on given Chevalley generators.
* `LieStrata.exists_isCompactFrame`: the existence of frames.
-/

open NormedSpace Module LieAlgebra Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace LieStrata

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)}

/-- A simply connected compact form is conjugate to a group of unitary matrices, so its Lie
algebra is conjugate to skew-Hermitian matrices. -/
theorem exists_skewHermitian_conj (hG : IsKilling.IsSimplyConnectedCompactForm G φ) :
    ∃ P Q : Matrix n n ℂ, P * Q = 1 ∧ Q * P = 1 ∧
      ∀ X ∈ Gauge.lieAlgebra G, (P * X * Q)ᴴ = -(P * X * Q) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  choose i hi hgi using fun g : G => hG.exists_inv g g.2
  let : Group G :=
    { (inferInstance : Monoid G) with
      inv := fun g => ⟨i g, hi g⟩
      inv_mul_cancel := fun g => Subtype.ext (mul_eq_one_comm.1 (hgi g)) }
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG.isCompact
  have hdet : ∀ g : G, (g : Matrix n n ℂ).det ≠ 0 := fun g =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (hG.isUnit g g.2)).ne_zero
  have hinv : ∀ g : G, ((g⁻¹ : G) : Matrix n n ℂ) =
      (g : Matrix n n ℂ).det⁻¹ • (g : Matrix n n ℂ).adjugate := fun g => by
    refine left_inv_eq_right_inv (mul_eq_one_comm.1 (hgi g)) ?_
    rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hdet g), one_smul]
  have : IsTopologicalGroup G :=
    { continuous_mul := continuous_mul
      continuous_inv := by
        refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
        show Continuous fun g : G => ((g⁻¹ : G) : Matrix n n ℂ)
        simp_rw [hinv]
        exact (continuous_subtype_val.matrix_det.inv₀ hdet).smul
          continuous_subtype_val.matrix_adjugate }
  obtain ⟨P, Q, ι', hPQ, hQP, -, hu, hι'⟩ :=
    WittenVolume.exists_conj_unitary (ι := G.subtype) continuous_subtype_val
  refine ⟨P, Q, hPQ, hQP, fun X hX =>
    Gauge.conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => ?_⟩
  let u : (Matrix n n ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
  have h1 : exp (t • (P * X * Q)) = P * exp (t • X) * Q := by
    rw [show t • (P * X * Q) = P * (t • X) * Q by rw [mul_smul_comm, smul_mul_assoc]]
    exact NormedSpace.exp_units_conj u (t • X)
  rw [h1]
  have h2 := hu ⟨_, hX t⟩
  rwa [hι'] at h2

/-- The conjugation of `L` whose fixed points are the Lie algebra of a simply connected compact
form: the Killing form of a nonzero vector against its conjugate is negative. -/
theorem exists_conjugation [IsKilling ℂ L] [FiniteDimensional ℂ L]
    (hG : IsKilling.IsSimplyConnectedCompactForm G φ) :
    ∃ τ : L →ₛₗ[starRingEnd ℂ] L, (∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆) ∧ (∀ x, τ (τ x) = x) ∧
      (∀ X, X ∈ Gauge.lieAlgebra G ↔ ∃ x, τ x = x ∧ φ x = X) ∧
      ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ) := by
  obtain ⟨P, Q, hPQ, hQP, hskew⟩ := exists_skewHermitian_conj hG
  let ψ : L →ₗ[ℂ] Matrix n n ℂ := (LinearMap.mulRight ℂ Q).comp ((LinearMap.mulLeft ℂ P).comp φ)
  have hψ : ∀ x, ψ x = P * φ x * Q := fun _ => rfl
  have hψinj : Function.Injective ψ := fun x y h => hG.injective (by
    have h1 := congrArg (fun M => Q * M * P) h
    simp only [hψ, ← mul_assoc, hQP, one_mul] at h1
    simpa only [mul_assoc, hQP, mul_one] using h1)
  have hψlie : ∀ x y, ψ ⁅x, y⁆ = ψ x * ψ y - ψ y * ψ x := fun x y => by
    simp only [hψ, hG.map_lie, mul_sub, sub_mul, mul_assoc, ← mul_assoc Q P, hQP, one_mul]
  obtain ⟨K, hK, hspan⟩ := hG.exists_realForm
  have hKskew : ∀ x ∈ K, (ψ x)ᴴ = -ψ x := fun x hx => hskew _ ((hK x).1 hx)
  have hstar : ∀ x, ∃ y, ψ y = -(ψ x)ᴴ := fun x => by
    have hx : x ∈ Submodule.span ℂ (K : Set L) := hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem u hu => exact ⟨u, by rw [hKskew u hu, neg_neg]⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨u', hu'⟩ := hu
      obtain ⟨v', hv'⟩ := hv
      exact ⟨u' + v', by rw [map_add, map_add, Matrix.conjTranspose_add, hu', hv', neg_add]⟩
    | smul c u _ hu =>
      obtain ⟨u', hu'⟩ := hu
      exact ⟨starRingEnd ℂ c • u', by
        rw [map_smul, map_smul, Matrix.conjTranspose_smul, hu', smul_neg]
        rfl⟩
  choose f hf using hstar
  let τ : L →ₛₗ[starRingEnd ℂ] L :=
    { toFun := f
      map_add' := fun x y => hψinj (by
        rw [map_add, hf, hf, hf, map_add, Matrix.conjTranspose_add, neg_add])
      map_smul' := fun c x => hψinj (by
        rw [map_smul, hf, hf, map_smul, Matrix.conjTranspose_smul, smul_neg]
        rfl) }
  have hτ : ∀ x, ψ (τ x) = -(ψ x)ᴴ := hf
  have hlie : ∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆ := fun x y => hψinj (by
    rw [hτ, hψlie, hψlie, hτ, hτ]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, neg_mul, mul_neg, neg_neg,
      neg_sub])
  have hinv : ∀ x, τ (τ x) = x := fun x => hψinj (by
    rw [hτ, hτ, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg])
  have hfix : ∀ x ∈ K, τ x = x := fun x hx => hψinj (by rw [hτ, hKskew x hx, neg_neg])
  have hmemK : ∀ x, τ x = x → x ∈ K := by
    have hdec : ∀ x : L, ∃ a ∈ K, ∃ c ∈ K, x = a + Complex.I • c := fun x => by
      have hx : x ∈ Submodule.span ℂ (K : Set L) := hspan ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem u hu => exact ⟨u, hu, 0, zero_mem _, by simp⟩
      | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
      | add u v _ _ hu hv =>
        obtain ⟨a, ha, c, hc, rfl⟩ := hu
        obtain ⟨a', ha', c', hc', rfl⟩ := hv
        exact ⟨a + a', add_mem ha ha', c + c', add_mem hc hc', by module⟩
      | smul z u _ hu =>
        obtain ⟨a, ha, c, hc, rfl⟩ := hu
        refine ⟨z.re • a - z.im • c, sub_mem (K.smul_mem _ ha) (K.smul_mem _ hc),
          z.re • c + z.im • a, add_mem (K.smul_mem _ hc) (K.smul_mem _ ha), ?_⟩
        simp only [smul_add, smul_smul, ← Complex.coe_smul]
        match_scalars <;> apply Complex.ext <;> simp
    intro x hx
    obtain ⟨a, ha, c, hc, rfl⟩ := hdec x
    rw [map_add, LinearMap.map_smulₛₗ, hfix a ha, hfix c hc, Complex.conj_I, add_right_inj] at hx
    have h2 : ((2 : ℂ) * Complex.I) • c = 0 := by
      rw [mul_smul, two_smul]
      nth_rewrite 1 [← hx]
      rw [← add_smul, neg_add_cancel, zero_smul]
    rw [(smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    simpa using ha
  refine ⟨τ, hlie, hinv, fun X => ⟨fun hX => ?_, ?_⟩, fun x hx => ?_⟩
  · obtain ⟨x, rfl⟩ : X ∈ LinearMap.range φ := hG.range_eq ▸ Submodule.subset_span hX
    exact ⟨x, hfix x ((hK x).2 hX), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hK x).1 (hmemK x hx)
  · -- the Killing form is negative
    let Φ : L →ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
      { toFun := fun y => WithLp.toLp 2 fun p => ψ y p.1 p.2
        map_add' := fun y z => by ext p; simp
        map_smul' := fun c y => by ext p; simp }
    have hΦinj : Function.Injective Φ := fun y z h => hψinj <| Matrix.ext fun i j =>
      congrArg (fun v : EuclideanSpace ℂ (n × n) => v (i, j)) h
    let e : L ≃ₗ[ℂ] LinearMap.range Φ := LinearEquiv.ofInjective Φ hΦinj
    have hinner : ∀ y z : L, inner ℂ (Φ y) (Φ z) = ((ψ y)ᴴ * ψ z).trace := fun y z => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Φ, dotProduct, Fintype.sum_prod_type, Matrix.trace, diag_apply, Matrix.mul_apply,
        conjTranspose_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
    set bb := stdOrthonormalBasis ℂ (LinearMap.range Φ) with hbb
    set T := LieAlgebra.ad ℂ L x ∘ₗ LieAlgebra.ad ℂ L (τ x) with hT
    have hterm : ∀ i, inner ℂ (bb i) ((e.conj T) (bb i)) =
        -((ψ ⁅τ x, e.symm (bb i)⁆)ᴴ * ψ ⁅τ x, e.symm (bb i)⁆).trace := fun i => by
      set y := e.symm (bb i) with hy
      have hb : bb i = e y := (e.apply_symm_apply _).symm
      rw [Submodule.coe_inner, LinearEquiv.conj_apply_apply, hb, LinearEquiv.symm_apply_apply]
      simp only [e, LinearEquiv.ofInjective_apply, hT, LinearMap.coe_comp, Function.comp_apply,
        LieAlgebra.ad_apply, hinner]
      set w := ⁅τ x, y⁆ with hw
      rw [hψlie x w, mul_sub, trace_sub]
      have hwψ : (ψ w)ᴴ = -((ψ y)ᴴ * ψ x - ψ x * (ψ y)ᴴ) := by
        rw [hw, hψlie, hτ]
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
          Matrix.conjTranspose_conjTranspose, neg_mul, mul_neg]
        abel
      rw [hwψ, neg_mul, trace_neg, neg_neg, sub_mul, trace_sub, ← mul_assoc, ← mul_assoc,
        trace_mul_cycle (ψ y)ᴴ (ψ w) (ψ x)]
    have hk : killingForm ℂ L x (τ x) =
        -∑ i, ((ψ ⁅τ x, e.symm (bb i)⁆)ᴴ * ψ ⁅τ x, e.symm (bb i)⁆).trace := by
      rw [killingForm_apply_apply, ← hT, ← LinearMap.trace_conj' _ e,
        LinearMap.trace_eq_sum_inner _ bb, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hterm i
    set c : ℂ := ∑ i, ((ψ ⁅τ x, e.symm (bb i)⁆)ᴴ * ψ ⁅τ x, e.symm (bb i)⁆).trace with hc
    have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ =>
      (posSemidef_conjTranspose_mul_self _).trace_nonneg
    have hne : c ≠ 0 := fun h => hx (by
      have had : LieAlgebra.ad ℂ L (τ x) = 0 := (bb.toBasis.map e.symm).ext fun i => by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          (posSemidef_conjTranspose_mul_self _).trace_nonneg).1 (hc.symm.trans h) i
            (Finset.mem_univ i)
        simpa using hψinj ((trace_conjTranspose_mul_self_eq_zero_iff.1 h0).trans (map_zero ψ).symm)
      have h1 : τ x ∈ LieAlgebra.center ℂ L := fun y => by
        rw [← lie_skew]
        have h2 : ⁅τ x, y⁆ = 0 := LinearMap.congr_fun had y
        rw [h2, neg_zero]
      rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at h1
      rw [← hinv x, h1, map_zero])
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hc0
    have hcr : (c.re : ℂ) = c := Complex.ext rfl him
    refine ⟨c.re, lt_of_le_of_ne hre fun h => hne ?_, by rw [hk, hcr]⟩
    rw [← hcr, ← h, Complex.ofReal_zero]

/-- Chevalley generators rescaled by nonzero scalars. -/
def rescaledBasis {ι : Type*} [Finite ι] {H : LieSubalgebra ℂ L} (B : LieAlgebra.Basis ι H)
    (a : ι → ℂ) (ha : ∀ i, a i ≠ 0) : LieAlgebra.Basis ι H where
  A := B.A
  h := B.h
  e i := a i • B.e i
  f i := (a i)⁻¹ • B.f i
  cartan_eq_lieSpan := B.cartan_eq_lieSpan
  span_ef := by
    refine le_antisymm le_top ?_
    rw [← B.span_ef, LieSubalgebra.lieSpan_le]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have h := LieSubalgebra.smul_mem (LieSubalgebra.lieSpan ℂ L _) (a i)⁻¹
        (LieSubalgebra.subset_lieSpan (R := ℂ) (L := L)
          (show a i • B.e i ∈ Set.range (fun i => a i • B.e i) ∪
            Set.range (fun i => (a i)⁻¹ • B.f i) from Or.inl ⟨i, rfl⟩))
      rwa [smul_smul, inv_mul_cancel₀ (ha i), one_smul] at h
    · have h := LieSubalgebra.smul_mem (LieSubalgebra.lieSpan ℂ L _) (a i)
        (LieSubalgebra.subset_lieSpan (R := ℂ) (L := L)
          (show (a i)⁻¹ • B.f i ∈ Set.range (fun i => a i • B.e i) ∪
            Set.range (fun i => (a i)⁻¹ • B.f i) from Or.inr ⟨i, rfl⟩))
      rwa [smul_smul, mul_inv_cancel₀ (ha i), one_smul] at h
  linInd := B.linInd
  nondegen := B.nondegen
  sl2 i :=
    { h_ne_zero := (B.sl2 i).h_ne_zero
      lie_e_f := by rw [smul_lie, lie_smul, smul_smul, mul_inv_cancel₀ (ha i), one_smul,
        (B.sl2 i).lie_e_f]
      lie_h_e_nsmul := by rw [lie_smul, (B.sl2 i).lie_h_e_nsmul, smul_comm]
      lie_h_f_nsmul := by rw [lie_smul, (B.sl2 i).lie_h_f_nsmul, smul_neg, smul_comm] }
  lie_h_h := B.lie_h_h
  lie_h_e i j := by rw [lie_smul, B.lie_h_e, smul_comm]
  lie_h_f i j := by rw [lie_smul, B.lie_h_f, smul_comm]
  lie_e_f_ne i j h := by rw [smul_lie, lie_smul, B.lie_e_f_ne i j h, smul_zero, smul_zero]

/-- A Cartan subalgebra stable under a conjugation with definite Killing form, with imaginary
roots on its fixed points. -/
theorem exists_stable_cartan [IsKilling ℂ L] [FiniteDimensional ℂ L]
    (τ : L →ₛₗ[starRingEnd ℂ] L) (hlie : ∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆)
    (hinv : ∀ x, τ (τ x) = x)
    (hdef : ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ)) :
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra), ∀ e : L, e ≠ 0 → ∀ χ : H → ℂ,
      (∀ h : H, ⁅(h : L), e⁆ = χ h • e) → ∀ h : H, ⁅(h : L), τ e⁆ = -χ h • τ e := by
  let p : Submodule ℝ L → Prop := fun V => (∀ x ∈ V, τ x = x) ∧ ∀ x ∈ V, ∀ y ∈ V, ⁅x, y⁆ = 0
  obtain ⟨𝔱, ⟨h𝔱fix, h𝔱ab⟩, hmax⟩ := (IsWellFounded.wf : WellFounded ((· > ·) : Submodule ℝ L →
    Submodule ℝ L → Prop)).has_min {V | p V} ⟨⊥, fun x hx => by
      rw [(Submodule.mem_bot ℝ).1 hx, map_zero], fun x hx y _ => by
      rw [(Submodule.mem_bot ℝ).1 hx, zero_lie]⟩
  have hmem : ∀ a, τ a = a → (∀ t ∈ 𝔱, ⁅t, a⁆ = 0) → a ∈ 𝔱 := fun a ha hat => by
    by_contra hna
    refine hmax (𝔱 ⊔ ℝ ∙ a) ⟨fun x hx => ?_, fun x hx y hy => ?_⟩ ?_
    · obtain ⟨t, ht, _, hs, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
      rw [← Complex.coe_smul, map_add, h𝔱fix t ht, LinearMap.map_smulₛₗ, ha, Complex.conj_ofReal]
    · obtain ⟨t, ht, _, hs, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
      obtain ⟨t', ht', _, hs', rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hs'
      simp only [add_lie, lie_add, ← Complex.coe_smul, smul_lie, lie_smul, h𝔱ab t ht t' ht',
        hat t ht, ← lie_skew a t', hat t' ht', lie_self, neg_zero, smul_zero, add_zero]
    · refine lt_of_le_of_ne le_sup_left fun h => hna ?_
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)
  let H : LieSubalgebra ℂ L :=
    { carrier := {y | ∀ t ∈ 𝔱, ⁅t, y⁆ = 0}
      add_mem' := fun {x y} hx hy t ht => by rw [lie_add, hx t ht, hy t ht, add_zero]
      zero_mem' := fun t _ => lie_zero t
      smul_mem' := fun c x hx t ht => by rw [lie_smul, hx t ht, smul_zero]
      lie_mem' := fun {x y} hx hy t ht => by
        rw [leibniz_lie, hx t ht, hy t ht, zero_lie, lie_zero, add_zero] }
  have hτt : ∀ y, ∀ t ∈ 𝔱, ⁅t, τ y⁆ = τ ⁅t, y⁆ := fun y t ht => by rw [hlie, h𝔱fix t ht]
  have hparts : ∀ y : L, y ∈ H → ∃ a ∈ 𝔱, ∃ c ∈ 𝔱, y = a + Complex.I • c := fun y hy => by
    have hτy : ∀ t ∈ 𝔱, ⁅t, τ y⁆ = 0 := fun t ht => by rw [hτt y t ht, hy t ht, map_zero]
    refine ⟨(2 : ℂ)⁻¹ • (y + τ y), hmem _ ?_ fun t ht => ?_,
      (-Complex.I / 2) • (y - τ y), hmem _ ?_ fun t ht => ?_, ?_⟩
    · rw [LinearMap.map_smulₛₗ, map_add, hinv, map_inv₀, map_ofNat, add_comm]
    · rw [lie_smul, lie_add, hy t ht, hτy t ht, add_zero, smul_zero]
    · rw [LinearMap.map_smulₛₗ, map_sub, hinv, map_div₀, map_neg, Complex.conj_I, map_ofNat]
      module
    · rw [lie_smul, lie_sub, hy t ht, hτy t ht, sub_zero, smul_zero]
    · rw [smul_smul, show Complex.I * (-Complex.I / 2) = (2 : ℂ)⁻¹ by
        rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg, one_div]]
      module
  have hab : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = (0 : L) := fun x hx y hy => by
    obtain ⟨a, ha, c, hc, rfl⟩ := hparts x hx
    rw [add_lie, smul_lie, hy a ha, hy c hc, smul_zero, add_zero]
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (hab x x.2 y y.2)⟩
  have hcartan : H.IsCartanSubalgebra := by
    refine ⟨inferInstance, le_antisymm (fun y hy => ?_) H.le_normalizer⟩
    intro t ht
    have htH : t ∈ H := fun t' ht' => h𝔱ab t' ht' t ht
    have hw : ⁅t, y⁆ ∈ H := by
      have h1 := (LieSubalgebra.mem_normalizer_iff H y).1 hy t htH
      rw [← lie_skew]
      exact neg_mem h1
    by_contra hne
    obtain ⟨r, hr, hrB⟩ := hdef _ hne
    have hswap : ⁅t, τ ⁅t, y⁆⁆ = 0 := by rw [hτt _ t ht, hw t ht, map_zero]
    rw [← lie_skew t y, LinearMap.map_neg, LinearMap.neg_apply,
      LieModule.traceForm_apply_lie_apply, show τ (-⁅y, t⁆) = τ ⁅t, y⁆ by rw [lie_skew], hswap,
      map_zero, neg_zero] at hrB
    exact hr.ne' (by simpa using hrB.symm)
  refine ⟨H, hcartan, fun e he χ hχ h => ?_⟩
  have ht : ∀ t : L, (ht : t ∈ 𝔱) → ⁅t, τ e⁆ =
      -χ ⟨t, fun t' ht' => h𝔱ab t' ht' t ht⟩ • τ e := fun t ht => by
    set c := χ ⟨t, fun t' ht' => h𝔱ab t' ht' t ht⟩ with hc
    have h1 : ⁅t, e⁆ = c • e := hχ ⟨t, fun t' ht' => h𝔱ab t' ht' t ht⟩
    have h2 : ⁅t, τ e⁆ = starRingEnd ℂ c • τ e := by rw [hτt e t ht, h1, LinearMap.map_smulₛₗ]
    obtain ⟨r, hr, hrB⟩ := hdef e he
    have h3 : killingForm ℂ L ⁅t, e⁆ (τ e) + killingForm ℂ L e ⁅t, τ e⁆ = 0 := by
      rw [← lie_skew t e, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply]
      exact neg_add_cancel _
    rw [h1, h2, map_smul, LinearMap.smul_apply, map_smul, hrB, ← add_smul, smul_eq_zero] at h3
    have h4 : starRingEnd ℂ c = -c := eq_neg_of_add_eq_zero_right
      (h3.resolve_right (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hr.ne')))
    rw [h2, h4]
  obtain ⟨a, ha, c, hc, hdec⟩ := hparts h h.2
  have hsum : h = ⟨a, fun t' ht' => h𝔱ab t' ht' a ha⟩ +
      Complex.I • (⟨c, fun t' ht' => h𝔱ab t' ht' c hc⟩ : H) := Subtype.ext hdec
  have hlin : χ h = χ ⟨a, fun t' ht' => h𝔱ab t' ht' a ha⟩ +
      Complex.I * χ ⟨c, fun t' ht' => h𝔱ab t' ht' c hc⟩ := by
    refine smul_left_injective ℂ he ?_
    show χ h • e = (_ + _) • e
    rw [add_smul, mul_smul, ← hχ, ← hχ, ← hχ, hdec, add_lie, smul_lie]
  rw [hdec, add_lie, smul_lie, ht a ha, ht c hc, hlin, smul_smul, ← add_smul]
  congr 1
  ring

/-- A conjugation with definite Killing form that negates the `h i` of Chevalley generators
makes a frame of rescaled generators. -/
theorem exists_isCompactFrame_of_conj_h [IsKilling ℂ L] [FiniteDimensional ℂ L] {ι : Type*}
    [Fintype ι] (hG : IsKilling.IsSimplyConnectedCompactForm G φ) {H : LieSubalgebra ℂ L}
    (B : LieAlgebra.Basis ι H) (τ : L →ₛₗ[starRingEnd ℂ] L)
    (hlie : ∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆) (hinv : ∀ x, τ (τ x) = x)
    (hmem : ∀ X, X ∈ Gauge.lieAlgebra G ↔ ∃ x, τ x = x ∧ φ x = X)
    (hdef : ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ))
    (hh : ∀ i, τ (B.h i) = -B.h i) :
    ∃ b : LieAlgebra.Basis ι H, b.A = B.A ∧ b.h = B.h ∧ IsCompactFrame G φ b τ := by
  classical
  have key : ∀ i, ∃ r : ℝ, 0 < r ∧ τ (B.e i) = -(r : ℂ) • B.f i := fun i => by
    have hei : B.e i ≠ 0 := (B.sl2 i).e_ne_zero
    obtain ⟨c, hc⟩ := B.exists_smul_eq_of_mem_weightSpace (by simp)
      (B.f_mem_weightSpace i) (B.sl2 i).f_ne_zero
      (B.conjugation_mem_weightSpace τ hlie hh (B.e_mem_weightSpace i))
    have h2 : ⁅B.e i, τ (B.e i)⁆ = c • B.h i := by rw [hc, lie_smul, (B.sl2 i).lie_e_f]
    have h3 := congrArg τ h2
    rw [hlie, hinv, LinearMap.map_smulₛₗ, ← lie_skew, h2, hh, smul_neg, neg_inj] at h3
    have hτh := hh i
    have hcreal : starRingEnd ℂ c = c :=
      (smul_left_injective ℂ (B.sl2 i).h_ne_zero h3).symm
    have hcre : (c.re : ℂ) = c := Complex.conj_eq_iff_re.1 hcreal
    obtain ⟨r, hr, hrB⟩ := hdef _ hei
    obtain ⟨r', hr', hr'B⟩ := hdef _ (B.sl2 i).h_ne_zero
    rw [hτh, map_neg, neg_inj] at hr'B
    have h6 : killingForm ℂ L (B.h i) (B.h i) =
        2 * killingForm ℂ L (B.e i) (B.f i) := by
      conv_lhs => arg 1; rw [← (B.sl2 i).lie_e_f]
      rw [LieModule.traceForm_apply_lie_apply, ← lie_skew, (B.sl2 i).lie_h_f_nsmul, neg_neg,
        map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hc, map_smul, smul_eq_mul] at hrB
    rw [hr'B] at h6
    refine ⟨2 * r / r', by positivity, ?_⟩
    rw [hc]
    congr 1
    have hr'0 : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.ne'
    push_cast
    field_simp
    linear_combination 2 * hrB + c * h6
  choose r hr hre using key
  let a : ι → ℂ := fun i => ((Real.sqrt (r i))⁻¹ : ℝ)
  have ha : ∀ i, a i ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (hr i)).ne')
  refine ⟨rescaledBasis B a ha, rfl, rfl, ⟨hG, hlie, hinv, hh, fun i => ?_, fun i => ?_, hmem⟩⟩
  · show τ (a i • B.e i) = -((a i)⁻¹ • B.f i)
    rw [LinearMap.map_smulₛₗ, hre, smul_smul, ← neg_smul]
    congr 1
    simp only [a, Complex.conj_ofReal, ← Complex.ofReal_inv, inv_inv, mul_neg, ← Complex.ofReal_mul]
    congr 2
    rw [inv_mul_eq_div, Real.div_sqrt]
  · show τ ((a i)⁻¹ • B.f i) = -(a i • B.e i)
    have h1 : τ (a i • B.e i) = -((a i)⁻¹ • B.f i) := by
      rw [LinearMap.map_smulₛₗ, hre, smul_smul, ← neg_smul]
      congr 1
      simp only [a, Complex.conj_ofReal, ← Complex.ofReal_inv, inv_inv, mul_neg,
        ← Complex.ofReal_mul]
      congr 2
      rw [inv_mul_eq_div, Real.div_sqrt]
    rw [← neg_eq_iff_eq_neg, ← map_neg, ← h1, hinv]

/-- **Every simply connected compact form has a frame.** -/
theorem exists_isCompactFrame [IsKilling ℂ L] [FiniteDimensional ℂ L]
    (hG : IsKilling.IsSimplyConnectedCompactForm G φ) :
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra) (b₀ : (IsKilling.rootSystem H).Base)
      (b : LieAlgebra.Basis b₀.support H) (τ : L →ₛₗ[starRingEnd ℂ] L),
      b.A = b₀.cartanMatrix ∧ (∀ i, b.h i =
        ((IsKilling.coroot ((i : H.root) : LieModule.Weight ℂ H L) : H) : L)) ∧
      IsCompactFrame G φ b τ := by
  classical
  obtain ⟨τ, hlie, hinv, hmem, hdef⟩ := exists_conjugation hG
  obtain ⟨H, hH, hweight⟩ := exists_stable_cartan τ hlie hinv hdef
  obtain ⟨b₀⟩ := (IsKilling.rootSystem H).nonempty_base
  obtain ⟨B, hB, hBh⟩ := IsKilling.exists_basis_cartanMatrix_coroot b₀
  -- the conjugation negates the `h i`
  have hh : ∀ i, τ (B.h i) = -B.h i := fun i => by
    have hei : B.e i ≠ 0 := (B.sl2 i).e_ne_zero
    have hτe : ∀ h : H, ⁅(h : L), τ (B.e i)⁆ = -B.baseSupp i h • τ (B.e i) :=
      hweight _ hei _ fun h => (B.baseSupp_apply_smul_e i h).symm
    have hwmem : τ (B.e i) ∈ B.weightSpace (-Pi.single i 1) := fun j => by
      have h1 := hτe (B.h' j)
      rw [show ((B.h' j : H) : L) = B.h j from rfl] at h1
      rw [h1, B.baseSupp_apply_h', ← Int.cast_smul_eq_zsmul ℂ]
      simp [Pi.single_apply]
    obtain ⟨c, hc⟩ := B.exists_smul_eq_of_mem_weightSpace (by simp)
      (B.f_mem_weightSpace i) (B.sl2 i).f_ne_zero hwmem
    have hc0 : c ≠ 0 := fun h => hei (by rw [← hinv (B.e i), hc, h, zero_smul, map_zero])
    have h2 : ⁅B.e i, τ (B.e i)⁆ = c • B.h i := by rw [hc, lie_smul, (B.sl2 i).lie_e_f]
    have h3 := congrArg τ h2
    rw [hlie, hinv, LinearMap.map_smulₛₗ, ← lie_skew, h2] at h3
    -- `τ h = l • h`
    set l := -c / starRingEnd ℂ c with hl
    have hcc : starRingEnd ℂ c ≠ 0 := (map_ne_zero _).2 hc0
    have hτh : τ (B.h i) = l • B.h i := by
      rw [hl, div_eq_inv_mul, mul_smul, neg_smul, h3, smul_smul, inv_mul_cancel₀ hcc, one_smul]
    have hl1 : l = -1 := by
      have h4 := congrArg τ (B.sl2 i).lie_h_e_nsmul
      have h5 := hτe (B.h' i)
      rw [show ((B.h' i : H) : L) = B.h i from rfl] at h5
      rw [hlie, map_nsmul, hτh, smul_lie, h5, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ] at h4
      rw [B.baseSupp_apply_h', B.A_diag_eq_two_of_field] at h4
      have h5 : l * -((2 : ℤ) : ℂ) = ((2 : ℕ) : ℂ) := smul_left_injective ℂ
        (fun h => hei (by rw [← hinv (B.e i), h, map_zero])) h4
      push_cast at h5
      linear_combination (-1 / 2 : ℂ) * h5
    rw [hl1, neg_one_smul] at hτh
    exact hτh
  obtain ⟨b, hA, hbh, hF⟩ := exists_isCompactFrame_of_conj_h hG B τ hlie hinv hmem hdef hh
  exact ⟨H, hH, b₀, b, τ, hA.trans hB, fun i => (congrFun hbh i).trans (hBh i), hF⟩

end LieStrata
