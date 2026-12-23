import Canon.Lemmas.LatticeDynamics.QuasiLocal
import Canon.Lemmas.LatticeDynamics.Heisenberg

/-!
# Quasi-local elements under flows and averaged evolutions

If the conjugations by a family of unitaries spread local elements polynomially, the conjugates
of a quasi-local element are quasi-local, and so is the change of an element along the family,
with a profile linear in the commutator of the element with the generator. Averaging an evolution
against a weight with finite moments keeps the same two properties.

* `LatticeDynamics.IsQuasiLocal.conj_sub`: the change of an element along a flow.
* `LatticeDynamics.IsQuasiLocal.smearedEvolution`: the averaged evolution.
* `LatticeDynamics.isQuasiLocal_smearedEvolution_sub_self`: the change under an average of
  integral one.
-/

open MeasureTheory Set

namespace LatticeDynamics

variable {V : Type*} {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A}
  {G : SiteGeometry V} {u : V}

/-- The conjugation `a ↦ U⋆ a U` as an additive map. -/
noncomputable def conjHom (U : A) : A →+ A :=
  (AddMonoidHom.mulRight U).comp (AddMonoidHom.mulLeft (star U))

/-- The conjugation, applied. -/
@[simp]
theorem conjHom_apply (U a : A) : conjHom U a = star U * a * U :=
  rfl

/-- The spread profile is linear in the constants of the map. -/
theorem spreadProfile_mul_left (c : ℕ → ℝ) (M : ℕ → ℝ) (q : ℕ → ℕ) (C : ℕ → ℝ) (k : ℕ) :
    spreadProfile (fun j => c j * M j) q C k = c k * spreadProfile M q C k := by
  simp only [spreadProfile]
  ring

/-- A conjugation that spreads local elements polynomially carries quasi-local elements to
quasi-local elements. -/
theorem IsQuasiLocal.conj [Fintype V] [DecidableEq V] (hP : IsLocalNet P)
    (htop : P Finset.univ = ⊤) {U : A} {M : ℕ → ℝ} {q : ℕ → ℕ} (hM : ∀ k, 0 ≤ M k)
    (hU : IsSpreading P G u (fun a => star U * a * U) M q) {a : A} {C : ℕ → ℝ}
    (h : IsQuasiLocal P G u a C) :
    IsQuasiLocal P G u (star U * a * U) (spreadProfile M q C) :=
  h.map hP htop (T := conjHom U) hM hU

/-- The change of an element along a flow of unitaries is quasi-local when its commutators with
the generators are, with a profile proportional to the elapsed time. -/
theorem IsQuasiLocal.conj_sub [Fintype V] [DecidableEq V] (hP : IsLocalNet P)
    (htop : P Finset.univ = ⊤) {D : ℝ → A} (hD : ∀ r, IsSelfAdjoint (D r)) {U : ℝ → A}
    (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ r ∈ Icc 0 T, HasDerivWithinAt U (generatorField D r (U r)) (Icc 0 T) r)
    {M : ℕ → ℝ} {q : ℕ → ℕ} (hM : ∀ k, 0 ≤ M k)
    (hspread : ∀ r ∈ Icc (0 : ℝ) T, IsSpreading P G u (fun a => star (U r) * a * U r) M q) {a : A}
    {C : ℕ → ℝ} (hC : ∀ r ∈ Icc (0 : ℝ) T,
      IsQuasiLocal P G u (Complex.I • (D r * a - a * D r)) C) :
    IsQuasiLocal P G u (star (U T) * a * U T - a) fun k => T * spreadProfile M q C k := by
  have hd : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => star (U s) * a * U s)
      (star (U r) * (Complex.I • (D r * a - a * D r)) * U r) (Icc 0 T) r := by
    intro r hr
    refine (((hU r hr).star.mul_const a).mul (hU r hr)).congr_deriv ?_
    rw [star_generatorField hD]
    simp only [generatorField, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub,
      mul_sub, sub_mul]
    abel
  have hQ : ∀ r ∈ Icc (0 : ℝ) T, IsQuasiLocal P G u
      (star (U r) * (Complex.I • (D r * a - a * D r)) * U r) (spreadProfile M q C) := fun r hr =>
    (hC r hr).conj hP htop hM (hspread r hr)
  have h0 := hQ 0 (left_mem_Icc.2 hT)
  refine ⟨?_, fun k => mul_nonneg hT (h0.nonneg k), fun k R Y hY b hb => ?_⟩
  · have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun r hr => (hQ r hr).1) (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
    simpa [hU0, abs_of_nonneg hT, mul_comm] using h
  · have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => ((hd r hr).mul_const b).sub ((hd r hr).const_mul b))
      (fun r hr => (hQ r hr).commutator_le k R hY hb) (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
    rw [sub_mul, mul_sub]
    have e : (star (U T) * a * U T * b - a * b) - (b * (star (U T) * a * U T) - b * a) =
        star (U T) * a * U T * b - b * (star (U T) * a * U T) - (a * b - b * a) := by abel
    rw [e]
    refine (by simpa [hU0, abs_of_nonneg hT] using h : _ ≤ _).trans_eq ?_
    ring

variable {H : A}

/-- The evolution backwards in time by the propagator of `-H`. -/
theorem expPropagator_neg (H : A) (t : ℝ) : expPropagator (-H) t = expPropagator H (-t) := by
  simp [expPropagator]

/-- The change of an element along the evolution of a constant Hamiltonian is quasi-local when its
commutator with the Hamiltonian is. -/
theorem IsQuasiLocal.heisenberg_sub [Fintype V] [DecidableEq V] (hP : IsLocalNet P)
    (htop : P Finset.univ = ⊤) (hH : IsSelfAdjoint H) {M : ℕ → ℝ} {q : ℕ → ℕ}
    (hM : ∀ k, 0 ≤ M k)
    (hspread : ∀ t, IsSpreading P G u (heisenberg H t) (fun k => (1 + |t|) ^ k * M k) q) {a : A}
    {C : ℕ → ℝ} (hC : IsQuasiLocal P G u (Complex.I • (H * a - a * H)) C) (t : ℝ) :
    IsQuasiLocal P G u (heisenberg H t a - a)
      fun k => |t| * (1 + |t|) ^ k * spreadProfile M q C k := by
  have key : ∀ (K : A), IsSelfAdjoint K → IsQuasiLocal P G u (Complex.I • (K * a - a * K)) C →
      ∀ T : ℝ, 0 ≤ T → (∀ r ∈ Icc (0 : ℝ) T,
        IsSpreading P G u (heisenberg K r) (fun k => (1 + T) ^ k * M k) q) →
      IsQuasiLocal P G u (heisenberg K T a - a)
        fun k => T * (1 + T) ^ k * spreadProfile M q C k := fun K hK hKC T hT hKspread => by
    have h := IsQuasiLocal.conj_sub hP htop (fun _ => hK) (expPropagator_zero K) hT
      (fun r _ => (hasDerivAt_expPropagator K r).hasDerivWithinAt)
      (fun k => mul_nonneg (pow_nonneg (by linarith) k) (hM k))
      (M := fun k => (1 + T) ^ k * M k) (q := q)
      (fun r hr => by simpa only [← heisenberg_eq_conj hK] using hKspread r hr)
      fun _ _ => hKC
    simpa only [← heisenberg_eq_conj hK, spreadProfile_mul_left (fun k => (1 + T) ^ k), ← mul_assoc]
      using h
  have hmono : ∀ (s : ℝ), |s| ≤ |t| →
      IsSpreading P G u (heisenberg H s) (fun k => (1 + |t|) ^ k * M k) q := fun s hs m x hx => by
    refine ⟨((hspread s) m x hx).1.trans ?_, fun k R Y hY b hb =>
      (((hspread s) m x hx).2 k R Y hY b hb).trans ?_⟩
    · simp
    · have h0 : 0 ≤ M k := hM k
      dsimp only
      gcongr
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact key H hH hC t ht fun r hr => by
      simpa only [abs_of_nonneg ht] using
        hmono r (by rw [abs_of_nonneg hr.1, abs_of_nonneg ht]; exact hr.2)
  · rw [abs_of_nonpos ht]
    have hneg : ∀ r, heisenberg (-H) r = heisenberg H (-r) := fun r => funext fun x => by
      rw [heisenberg_eq_conj hH.neg, heisenberg_eq_conj hH, expPropagator_neg]
    have hC' : IsQuasiLocal P G u (Complex.I • (-H * a - a * -H)) C := by
      rw [show -H * a - a * -H = -(H * a - a * H) by simp [neg_add_eq_sub], smul_neg]
      exact hC.neg
    have h := key (-H) hH.neg hC' (-t) (by linarith) fun r hr => by
      rw [hneg]
      simpa only [abs_of_nonpos ht] using
        hmono (-r) (by rw [abs_neg, abs_of_nonneg hr.1, abs_of_nonpos ht]; exact hr.2)
    rwa [hneg, neg_neg] at h

/-- The averaged evolution of a quasi-local element is quasi-local. -/
theorem IsQuasiLocal.smearedEvolution [Fintype V] [DecidableEq V] (hP : IsLocalNet P)
    (htop : P Finset.univ = ⊤) {W : ℝ → ℝ} (hW : Integrable W)
    (hmom : ∀ k : ℕ, Integrable fun t => (1 + |t|) ^ k * |W t|) (hH : IsSelfAdjoint H)
    {M : ℕ → ℝ} {q : ℕ → ℕ} (hM : ∀ k, 0 ≤ M k)
    (hspread : ∀ t, IsSpreading P G u (heisenberg H t) (fun k => (1 + |t|) ^ k * M k) q) {a : A}
    {C : ℕ → ℝ} (h : IsQuasiLocal P G u a C) :
    IsQuasiLocal P G u (LatticeDynamics.smearedEvolution W H a)
      fun k => (∫ t, (1 + |t|) ^ k * |W t|) * spreadProfile M q C k := by
  have key := isQuasiLocal_integral (P := P) (G := G) (u := u) (integrable_heisenberg hW hH a)
    (c := fun k t => (1 + |t|) ^ k * |W t| * spreadProfile M q C k)
    (fun k => (hmom k).mul_const _) fun t => ?_
  · simpa only [LatticeDynamics.smearedEvolution, integral_mul_const] using key
  have h1 := (h.conj hP htop (M := fun k => (1 + |t|) ^ k * M k) (q := q)
    (fun k => mul_nonneg (by positivity) (hM k)) (U := expPropagator H t)
    (by simpa only [← heisenberg_eq_conj hH] using hspread t)).smul ((W t : ℝ) : ℂ)
  rw [← heisenberg_eq_conj hH, Complex.coe_smul] at h1
  refine h1.mono fun k => le_of_eq ?_
  rw [Complex.norm_real, Real.norm_eq_abs, spreadProfile_mul_left]
  ring

/-- The change of an element under an average of integral one is quasi-local when its commutator
with the Hamiltonian is. -/
theorem isQuasiLocal_smearedEvolution_sub_self [Fintype V] [DecidableEq V] (hP : IsLocalNet P)
    (htop : P Finset.univ = ⊤) {W : ℝ → ℝ} (hW : Integrable W) (hW1 : ∫ t, W t = 1)
    (hmom : ∀ k : ℕ, Integrable fun t => (1 + |t|) ^ k * |W t|) (hH : IsSelfAdjoint H)
    {M : ℕ → ℝ} {q : ℕ → ℕ} (hM : ∀ k, 0 ≤ M k)
    (hspread : ∀ t, IsSpreading P G u (heisenberg H t) (fun k => (1 + |t|) ^ k * M k) q) {a : A}
    {C : ℕ → ℝ} (hC : IsQuasiLocal P G u (Complex.I • (H * a - a * H)) C) :
    IsQuasiLocal P G u (LatticeDynamics.smearedEvolution W H a - a)
      fun k => (∫ t, (1 + |t|) ^ (k + 1) * |W t|) * spreadProfile M q C k := by
  have e : LatticeDynamics.smearedEvolution W H a - a = ∫ t, W t • (heisenberg H t a - a) := by
    rw [show (fun t => W t • (heisenberg H t a - a)) = fun t => W t • heisenberg H t a - W t • a
      from funext fun t => smul_sub _ _ _, integral_sub (integrable_heisenberg hW hH a)
      (hW.smul_const a), integral_smul_const, hW1, one_smul, LatticeDynamics.smearedEvolution]
  rw [e]
  have hint : Integrable fun t => W t • (heisenberg H t a - a) := by
    simpa only [smul_sub] using (integrable_heisenberg hW hH a).sub' (hW.smul_const a)
  have key := isQuasiLocal_integral (P := P) (G := G) (u := u) hint
    (c := fun k t => (1 + |t|) ^ (k + 1) * |W t| * spreadProfile M q C k)
    (fun k => (hmom (k + 1)).mul_const _) fun t => ?_
  · simpa only [integral_mul_const] using key
  have h1 := (IsQuasiLocal.heisenberg_sub hP htop hH hM hspread hC t).smul ((W t : ℝ) : ℂ)
  rw [Complex.coe_smul] at h1
  refine h1.mono fun k => ?_
  have h0 : 0 ≤ spreadProfile M q C k := by
    refine (hC.conj hP htop (U := expPropagator H 0) (M := M) (q := q) hM ?_).nonneg k
    simpa only [← heisenberg_eq_conj hH, abs_zero, add_zero, one_pow, one_mul] using hspread 0
  rw [Complex.norm_real, Real.norm_eq_abs, pow_succ]
  calc |W t| * (|t| * (1 + |t|) ^ k * spreadProfile M q C k)
      ≤ |W t| * ((1 + |t|) * (1 + |t|) ^ k * spreadProfile M q C k) := by gcongr; linarith
    _ = _ := by ring

end LatticeDynamics
