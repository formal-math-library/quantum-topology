/-
Frames along odd tori with constant changes.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Periods
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.NowhereZero

/-!
# Constant changes of a frame along an odd torus

A bundle of quaternion algebras which is odd over a torus has a frame over the plane whose changes
under the two periods are conjugations with two given constants which anticommute.  To find it one
multiplies any frame with a function that changes in the right way.  Such functions are the sections
of a vector bundle of rank four over the torus, so one of them has no zeros.

## Main results

* `FurtherProofs.InstantonKnot.exists_ne_zero_of_isShift`: functions without zeros on the plane
  which are kept by two commuting automorphisms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.exists_isFrameAlong`: the frame.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Module Manifold Filter FarTopology.Excision.ParallelFrame

noncomputable section

namespace FurtherProofs.InstantonKnot

section Shift

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {a b : (X → V) ≃ₗ[ℝ] (X → V)} {d e : X}

/-- The automorphism `a` of the functions moves them by the vector `d` and acts on their values. -/
structure IsShift (a : (X → V) ≃ₗ[ℝ] (X → V)) (d : X) : Prop where
  apply_eq_iff (f g : X → V) (z : X) : a f z = a g z ↔ f (z + d) = g (z + d)
  contDiff_iff (f : X → V) : ContDiff ℝ ∞ (a f) ↔ ContDiff ℝ ∞ f

namespace IsShift

/-- Products of shifts. -/
theorem mul (ha : IsShift a d) (hb : IsShift b e) : IsShift (a * b) (d + e) where
  apply_eq_iff f g z := by
    rw [← add_assoc, ← hb.apply_eq_iff, ← ha.apply_eq_iff]
    rfl
  contDiff_iff f := (ha.contDiff_iff (b f)).trans (hb.contDiff_iff f)

/-- Inverses of shifts. -/
theorem inv (ha : IsShift a d) : IsShift a⁻¹ (-d) where
  apply_eq_iff f g z := by
    have h := ha.apply_eq_iff (a⁻¹ f) (a⁻¹ g) (z + -d)
    rw [neg_add_cancel_right] at h
    rw [← h]
    simp
  contDiff_iff f := by
    rw [← ha.contDiff_iff, ← LinearEquiv.mul_apply, mul_inv_cancel]
    rfl

/-- Powers of shifts. -/
theorem zpow (ha : IsShift a d) (m : ℤ) : IsShift (a ^ m) (m • d) := by
  induction m using Int.induction_on with
  | zero => exact ⟨fun f g z => by simp, fun f => .rfl⟩
  | succ m h =>
    rw [zpow_add_one, add_zsmul, one_zsmul]
    exact h.mul ha
  | pred m h =>
    rw [zpow_sub_one, sub_zsmul, one_zsmul]
    exact h.mul ha.inv

end IsShift

/-- The inverse of a smooth function without zeros is smooth. -/
theorem contDiff_quaternion_inv {A : X → ℍ[ℝ]} (hA : ContDiff ℝ ∞ A) (h0 : ∀ z, A z ≠ 0) :
    ContDiff ℝ ∞ fun z => (A z)⁻¹ :=
  contDiff_iff_contDiffAt.2 fun z => by
    simpa [Ring.inverse_eq_inv', Function.comp_def] using
      (contDiffAt_ringInverse ℝ (Units.mk0 (A z) (h0 z))).comp z hA.contDiffAt

/-- Multiplication of the functions, moved by `d`, from both sides. -/
def mulShift {A : X → ℍ[ℝ]} (hA : ∀ z, A z ≠ 0) (d : X) {p : ℍ[ℝ]} (hp : p ≠ 0) :
    (X → ℍ[ℝ]) ≃ₗ[ℝ] (X → ℍ[ℝ]) where
  toFun f z := A z * f (z + d) * p⁻¹
  invFun f z := (A (z - d))⁻¹ * f (z - d) * p
  map_add' f g := by
    ext1 z
    simp [mul_add, add_mul]
  map_smul' c f := by
    ext1 z
    simp
  left_inv f := by
    ext1 z
    simp [mul_assoc, hA, hp]
  right_inv f := by
    ext1 z
    simp [mul_assoc, hA, hp]

/-- Multiplication of the moved functions from both sides is a shift. -/
theorem isShift_mulShift {A : X → ℍ[ℝ]} (hA : ∀ z, A z ≠ 0) (hA' : ContDiff ℝ ∞ A) (d : X)
    {p : ℍ[ℝ]} (hp : p ≠ 0) : IsShift (mulShift hA d hp) d where
  apply_eq_iff f g z := (mul_left_inj' (inv_ne_zero hp)).trans (mul_right_inj' (hA z))
  contDiff_iff f := by
    refine ⟨fun h => ?_, fun h => (hA'.mul (h.comp (by fun_prop))).mul contDiff_const⟩
    rw [← (mulShift hA d hp).symm_apply_apply f]
    exact (((contDiff_quaternion_inv hA' hA).mul h).comp (by fun_prop)).mul contDiff_const

end Shift

open FlatTorus in
/-- **Functions without zeros on the plane** which are kept by two commuting automorphisms of the
functions that belong to the two periods. -/
theorem exists_ne_zero_of_isShift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : 2 < finrank ℝ V)
    {a b : (EuclideanSpace ℝ (Fin 2) → V) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → V)}
    (ha : IsShift a (.single 0 1)) (hb : IsShift b (.single 1 1)) (hab : Commute a b) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → V, ContDiff ℝ ∞ f ∧ (∀ z, f z ≠ 0) ∧ a f = f ∧ b f = f := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let c (N : Fin 2 → ℤ) := a ^ N 0 * b ^ N 1
  let e (N : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => (N i : ℝ)
  have hc (N) : IsShift (c N) (e N) := by
    convert (ha.zpow (N 0)).mul (hb.zpow (N 1)) using 1
    ext i
    fin_cases i <;> simp [e]
  have hp (z n) : proj (z + e n) = proj z := (proj_eq_proj_iff.2 fun i => ⟨n i, by simp [e]⟩).symm
  have hadd (N N') : c (N + N') = c N * c N' := by
    simp only [c, Pi.add_apply, zpow_add]
    exact (hab.zpow_zpow (N' 0) (N 1)).mul_mul_mul_comm _ _
  have ho := isLocalHomeomorph_proj (d := 2)
  let l (w) := ho.localInverseAt w
  have hl {w x} (hx : x ∈ (l w).source) : proj (l w x) = x := ho.apply_localInverseAt_of_mem hx
  have hz (z) : l z (proj z) = z := ho.localInverseAt_apply_self
  have hz' (z) : proj z ∈ (l z).source := ho.apply_self_mem_localInverseAt_source
  let N (w w' : EuclideanSpace ℝ (Fin 2)) (x : FlatTorus 2) (i : Fin 2) : ℤ :=
    ⌊l w' x i - l w x i⌋
  have hN {w w' x n} (h : l w x + e n = l w' x) : N w w' x = n := by
    ext i
    simp [N, ← h, e]
  have hN' {w w' x} (hx : x ∈ (l w).source) (hx' : x ∈ (l w').source) :
      l w x + e (N w w' x) = l w' x := by
    choose n hn using proj_eq_proj_iff.1 ((hl hx).trans (hl hx').symm)
    have h : l w x + e n = l w' x := by
      ext i
      simp [e, ← hn]
    rwa [hN h]
  let T (w w' : EuclideanSpace ℝ (Fin 2)) (x : FlatTorus 2) : V →ₗ[ℝ] V :=
    .proj (l w x) ∘ₗ (c (N w w' x)).toLinearMap ∘ₗ .pi fun _ => .id
  have hT {w w' x} (hx : x ∈ (l w).source) (hx' : x ∈ (l w').source) (f : _ → V) :
      T w w' x (f (l w' x)) = c (N w w' x) f (l w x) :=
    ((hc _).apply_eq_iff _ _ _).2 (by rw [hN' hx hx']; rfl)
  obtain ⟨s, hs, hs0, hsT⟩ := Official.exists_section_ne_zero (I := 𝓡 2) (M := FlatTorus 2) (V := V)
    (O := fun w => (l w).source) (T := T) (by simpa) (fun w => (l w).open_source)
    (fun x => ⟨lift x, by simpa only [proj_lift] using hz' (lift x)⟩)
    (fun w x hx => by
      ext v
      simp [T, N, c])
    (fun w w' w'' x hx hx' hx'' v => by
      rw [show T w' w'' x v = c (N w' w'' x) (fun _ => v) (l w' x) from rfl, hT hx hx',
        ← LinearEquiv.mul_apply, ← hadd, ← hN (w := w) (w' := w'') (n := N w w' x + N w' w'' x)]
      · rfl
      · have he : e (N w w' x + N w' w'' x) = e (N w w' x) + e (N w' w'' x) := by
          ext i
          simp [e]
        rw [he, ← add_assoc, hN' hx hx', hN' hx' hx''])
    (fun w w' v x hx => by
      have h1 := ((hc (N w w' x)).contDiff_iff fun _ => v).2 contDiff_const
      refine ((h1.contMDiff.comp_contMDiffOn (ho.contMDiffOn_localInverseAt (I := 𝓡 2) proj_lift rfl
        (exists_deck ∞) w) x hx.1).mono inter_subset_left).congr_of_eventuallyEq_of_mem ?_ hx
      have h2 : ∀ᶠ z in 𝓝 (l w x), l w' (proj z) = z + e (N w w' x) :=
        ho.localInverseAt_comp_eventuallyEq (φ := fun z => z + e (N w w' x)) (by fun_prop)
          (hN' hx.1 hx.2) (.of_forall fun z => hp z _) ((l w').map_source hx.2)
      filter_upwards [nhdsWithin_le_nhds (((l w).continuousAt hx.1).eventually h2),
        self_mem_nhdsWithin] with y hy hys
      rw [hl hys.1] at hy
      simp only [T, hN hy.symm]
      rfl)
  refine ⟨fun z => s z (proj z), ?_, fun z => hs0 z _ (hz' z), ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    have h1 := ((hs z).contMDiffAt ((l z).open_source.mem_nhds (hz' z))).comp z
      (contMDiff_proj ∞ z)
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(l z).open_target.mem_nhds ho.self_mem_localInverseAt_target] with y hy
    have h2 := (l z).map_target hy
    have h3 := (l z).right_inv hy
    rw [ho.localInverseAt_symm] at h2 h3
    rw [Function.comp_apply, ← hsT z y (proj y) h2 (hz' y)]
    have h4 : N z y (proj y) = 0 := hN (by rw [h3, hz]; ext; simp [e])
    simp [T, h4, c]
  · have key (n) : c n (fun z => s z (proj z)) = fun z => s z (proj z) := by
      ext z
      have h1 := hz' (z + e n)
      have h2 := hz (z + e n)
      rw [hp] at h1 h2
      have h3 := hT (hz' z) h1 fun z => s z (proj z)
      rw [h2, hp, hsT z _ _ (hz' z) h1, hz, hN (by rw [hz, h2])] at h3
      exact h3.symm
    exact ⟨by simpa [c] using key ![1, 0], by simpa [c] using key ![0, 1]⟩

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}

/-- Smooth functions in a frame are smooth sections. -/
theorem IsFrameAlong.contDiffAt_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {φ : P → M} {V : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : F.IsFrameAlong φ V) {f : P → ℍ[ℝ]} {z : P}
    {k : T.Index} (hf : ContDiffAt ℝ ∞ f z) (hk : φ z ∈ T.source k) :
    ContDiffAt ℝ ∞ (fun y => F.turn k (φ y) (V y (f y))) z := by
  let b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 (y : P) : F.turn k (φ y) (V y (f y)) = ∑ i, ⟪b i, f y⟫ • F.turn k (φ y) (V y (b i)) := by
    conv_lhs => rw [← b.sum_repr' (f y)]
    simp
  simp only [h1]
  exact ContDiffAt.sum fun i _ => (contDiffAt_const.inner ℝ hf).smul (hV.contDiffAt (b i) hk)

/-- **Changes of a frame** by smooth unit quaternions. -/
theorem IsFrameAlong.exists_isFrameAlong_conj {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {φ : P → M} {V : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : F.IsFrameAlong φ V) {g : P → ℍ[ℝ]}
    (hg : ContDiff ℝ ∞ g) (hg1 : ∀ z, ‖g z‖ = 1) :
    ∃ V', F.IsFrameAlong φ V' ∧ ∀ z u, V' z u = V z (g z * u * (g z)⁻¹) := by
  have h0 (z : P) : g z ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1])
  have h1 (z u) : Official.conjugation (g z) (hg1 z) u = g z * u * (g z)⁻¹ :=
    congrArg (g z * u * ·) (eq_inv_of_mul_eq_one_right (unit_mul_star (hg1 z)).1)
  refine ⟨fun z => (Official.conjugation (g z) (hg1 z)).trans (V z), ⟨fun z u v => ?_,
    fun u hk => hV.contDiffAt_apply ?_ hk⟩, fun z u => congrArg (V z) (h1 z u)⟩
  · rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply, ← hV.map_mul, h1, h1, h1]
    simp [mul_assoc, h0]
  · have h2 := (hg.mul (contDiff_const (c := u))).mul (contDiff_quaternion_inv hg h0)
    exact h2.contDiffAt.congr_of_eventuallyEq (.of_forall fun z => h1 z u)

variable {φ : ℝ × ℝ → M}

/-- **A bundle which is odd over a torus** has a frame over the plane with constant changes. -/
theorem IsOddTorus.exists_isFrameAlong (h : F.IsOddTorus φ) {p q : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hpq : p * q = -(q * p)) :
    ∃ V, F.IsFrameAlong φ V ∧ (∀ z u, V (z + (1, 0)) u = V z (p * u * p⁻¹)) ∧
      ∀ z u, V (z + (0, 1)) u = V z (q * u * q⁻¹) := by
  obtain ⟨V, -, -, hV, -⟩ := h.exists_frame
  obtain ⟨P, hP, hP1⟩ := hV.exists_conj_eq (hV.comp_add h.apply_add_left)
  obtain ⟨Q, hQ, hQ1⟩ := hV.exists_conj_eq (hV.comp_add h.apply_add_right)
  have hPQ := h.mul_eq_neg hV hP.continuous hP1 hQ.continuous hQ1
  have hne {v : ℍ[ℝ]} (hv : ‖v‖ = 1) : v ≠ 0 := norm_ne_zero_iff.1 (by simp [hv])
  let j (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (x 0, x 1)
  have hj : ContDiff ℝ ∞ j := by fun_prop
  have hj0 (x) : j (x + .single 0 1) = j x + (1, 0) := by simp [j]
  have hj1 (x) : j (x + .single 1 1) = j x + (0, 1) := by simp [j]
  have hP0 (x) : P (j x) ≠ 0 := hne (hP1 _).1
  have hQ0 (x) : Q (j x) ≠ 0 := hne (hQ1 _).1
  have hc : Commute (mulShift hP0 (.single 0 1) (hne hp))
      (mulShift hQ0 (.single 1 1) (hne hq)) := by
    refine LinearEquiv.ext fun f => funext fun x => ?_
    have h1 : q⁻¹ * p⁻¹ = -(p⁻¹ * q⁻¹) := by rw [← mul_inv_rev, hpq, inv_neg, mul_inv_rev]
    have h2 := hPQ (j x)
    rw [← hj0, ← hj1] at h2
    show P (j x) * (Q (j (x + .single 0 1)) * f (x + .single 0 1 + .single 1 1) * q⁻¹) * p⁻¹ =
      Q (j x) * (P (j (x + .single 1 1)) * f (x + .single 1 1 + .single 0 1) * p⁻¹) * q⁻¹
    rw [add_right_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ q⁻¹, h2, h1]
    simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
  obtain ⟨f, hf, hf0, hfp, hfq⟩ := exists_ne_zero_of_isShift (V := ℍ[ℝ])
    (by rw [Quaternion.finrank_eq_four]; norm_num)
    (isShift_mulShift hP0 (hP.comp hj) _ (hne hp)) (isShift_mulShift hQ0 (hQ.comp hj) _ (hne hq)) hc
  let k (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[z.1, z.2]
  have hk : ContDiff ℝ ∞ k := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiff_fst, contDiff_snd]
  have hk0 (z) : k z + .single 0 1 = k (z + (1, 0)) := by
    ext i
    fin_cases i <;> simp [k]
  have hk1 (z) : k z + .single 1 1 = k (z + (0, 1)) := by
    ext i
    fin_cases i <;> simp [k]
  have hf' := hf.comp hk
  let g (z : ℝ × ℝ) : ℍ[ℝ] := ‖f (k z)‖⁻¹ • f (k z)
  have hg1 (z) : ‖g z‖ = 1 := norm_smul_inv_norm (hf0 _)
  have hgs : ContDiff ℝ ∞ g :=
    ((hf'.norm ℝ fun z => hf0 _).inv fun z => norm_ne_zero_iff.2 (hf0 _)).smul hf'
  have key {e : ℝ × ℝ} {R : ℝ × ℝ → ℍ[ℝ]} {r : ℍ[ℝ]} (hr : ‖r‖ = 1)
      (hR : ∀ z, ‖R z‖ = 1 ∧ ∀ u, V (z + e) u = V z (R z * u * (R z)⁻¹))
      (h : ∀ z, R z * f (k (z + e)) * r⁻¹ = f (k z)) (z u) :
      V (z + e) (g (z + e) * u * (g (z + e))⁻¹) = V z (g z * (r * u * r⁻¹) * (g z)⁻¹) := by
    have h1 : R z * g (z + e) = g z * r := by
      simp only [g]
      rw [← h z]
      simp [hR, hr, hne hr]
    have h2 : (g (z + e))⁻¹ * (R z)⁻¹ = r⁻¹ * (g z)⁻¹ := by rw [← mul_inv_rev, h1, mul_inv_rev]
    rw [(hR z).2, ← mul_assoc, ← mul_assoc, h1, mul_assoc _ _ (R z)⁻¹, h2]
    simp only [mul_assoc]
  obtain ⟨V', hV', hV1⟩ := hV.exists_isFrameAlong_conj hgs hg1
  refine ⟨V', hV', fun z u => ?_, fun z u => ?_⟩
  · simpa only [hV1] using key hp hP1 (fun z => by
      rw [← hk0]
      exact congrFun hfp (k z)) z u
  · simpa only [hV1] using key hq hQ1 (fun z => by
      rw [← hk1]
      exact congrFun hfq (k z)) z u

end QuaternionBundle

end FurtherProofs.InstantonKnot
