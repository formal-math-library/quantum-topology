/-
Traces of the transports round two loops which do not see signs.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.ReducibleVariation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.SeparatingTrace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LoopVariation

/-!
# Twin traces

The twin trace of two quaternions `p` and `q` is the product of the real parts of `p` and `p * q`.
It does not change if `p` changes its sign, so for a loop with a sign and one without it is a
function of the rotation of the first and the quaternion of the second.  Let the transports of a
connection round the loops in a part of a manifold span all quaternions.  Then the twin traces of
all loops, the second one in this part, see every one-form which is not tangent to the gauge orbit.
Two connections with the same twin traces have the same transports up to conjugation and signs.
This is also true if the loops in the part have signs, which are multiplicative.

## Main definitions

* `FurtherProofs.Orbifold.twin`: the twin trace.
* `FurtherProofs.Orbifold.loopTransports`: the transports round the loops in a part.
* `FurtherProofs.Orbifold.IsLoopSign`: signs of the loops in a part.

## Main results

* `FurtherProofs.Orbifold.exists_covDeriv_eq_of_twin`: one-forms.
* `FurtherProofs.Orbifold.exists_conj_of_twin`: connections.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

/-- The twin trace of two quaternions. -/
def twin (q : Fin 2 → ℍ[ℝ]) : ℝ := (q 0).re * (q 0 * q 1).re

/-- The differential of the twin trace. -/
private theorem exists_hasFDerivAt_twin (q : Fin 2 → ℍ[ℝ]) : ∃ L : (Fin 2 → ℍ[ℝ]) →L[ℝ] ℝ,
    HasFDerivAt twin L q ∧ ∀ v, L v = (v 0).re * (q 0 * q 1).re +
      (q 0).re * (v 0 * q 1 + q 0 * v 1).re := by
  have h (i : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℍ[ℝ])
    i).hasFDerivAt (x := q)
  have h1 := (realPartMap.hasFDerivAt.comp q (h 0)).mul
    (realPartMap.hasFDerivAt.comp q ((h 0).mul' (h 1)))
  refine ⟨_, h1.congr_of_eventuallyEq (.of_forall fun p => ?_), fun v => ?_⟩
  · simp only [twin, Pi.mul_apply, Function.comp_apply, realPartMap_apply]
    rfl
  · simp
    ring

/-- The twin trace is smooth. -/
theorem contDiff_twin : ContDiff ℝ ∞ twin := by
  have h (i : Fin 2) : ContDiff ℝ ∞ fun q : Fin 2 → ℍ[ℝ] => q i := contDiff_apply ℝ _ i
  have h1 := (realPartMap.contDiff.comp (h 0)).mul (realPartMap.contDiff.comp ((h 0).mul (h 1)))
  simp only [Function.comp_def, realPartMap_apply] at h1
  exact h1

/-- Conjugation does not change the twin trace. -/
theorem twin_conj {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (q : Fin 2 → ℍ[ℝ]) :
    twin (fun j => g * q j * star g) = twin q := by
  have h := (LinearTransport.star_mul_self_of_norm_eq_one hg).1
  have h1 : g * q 0 * star g * (g * q 1 * star g) = g * (q 0 * q 1) * star g := by
    simp only [mul_assoc, ← mul_assoc (star g) g, h, one_mul]
  rw [twin, h1, InstantonKnot.re_conj_unit hg, InstantonKnot.re_conj_unit hg, twin]

/-- The twin trace of two unit quaternions is small. -/
theorem abs_twin_le {q : Fin 2 → ℍ[ℝ]} (hq : ∀ j, ‖q j‖ = 1) : |twin q| ≤ 1 := by
  have h (p : ℍ[ℝ]) (hp : ‖p‖ = 1) : |p.re| ≤ 1 := by
    simpa [Quaternion.inner_def, hp] using abs_real_inner_le_norm p 1
  rw [twin, abs_mul]
  exact mul_le_one₀ (h _ (hq 0)) (abs_nonneg _) (h _ (by rw [norm_mul, hq, hq, one_mul]))

/-- A quaternion is zero if its products with a spanning set have no real parts. -/
private theorem eq_zero_of_re_mul {s : Set ℍ[ℝ]} (hs : Submodule.span ℝ s = ⊤) {p : ℍ[ℝ]}
    (h : ∀ q ∈ s, (p * q).re = 0) : p = 0 := by
  have h1 (q : ℍ[ℝ]) : (p * q).re = 0 := by
    have h2 : q ∈ Submodule.span ℝ s := hs ▸ Submodule.mem_top
    induction h2 using Submodule.span_induction with
    | mem q hq => exact h q hq
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, Quaternion.re_add, ha, hb, add_zero]
    | smul r a _ ha => rw [mul_smul_comm, Quaternion.re_smul, ha, smul_zero]
  rw [← Quaternion.normSq_eq_zero, ← h1 (star p), Quaternion.self_mul_star, Quaternion.re_coe]

/-- A quaternion which commutes with a spanning set commutes with all quaternions. -/
private theorem commute_of_span {s : Set ℍ[ℝ]} (hs : Submodule.span ℝ s = ⊤) {p : ℍ[ℝ]}
    (h : ∀ q ∈ s, Commute p q) (q : ℍ[ℝ]) : Commute p q := by
  have h2 : q ∈ Submodule.span ℝ s := hs ▸ Submodule.mem_top
  induction h2 using Submodule.span_induction with
  | mem q hq => exact h q hq
  | zero => exact .zero_right p
  | add a b _ _ ha hb => exact ha.add_right hb
  | smul r a _ ha => exact ha.smul_right r

/-- A quaternion which commutes with all quaternions is real. -/
private theorem eq_coe_re_of_commute {p : ℍ[ℝ]} (h : ∀ q, Commute p q) : p = (p.re : ℍ[ℝ]) := by
  obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imJ) (h i).eq
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imK) (h i).eq
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) (h j).eq
  simp [hi, hj] at h1 h2 h3
  ext <;> simp <;> linarith

/-- Two systems of unit quaternions with the same real parts of all products are conjugate. -/
private theorem exists_conj_of_re_eq {S : Type*} {a b : S → ℍ[ℝ]} (ha : ∀ s, ‖a s‖ = 1)
    (hb : ∀ s, ‖b s‖ = 1) (hab : ∀ s t, ∃ u, a u = a s * a t ∧ b u = b s * b t)
    (hre : ∀ s, (b s).re = (a s).re) (hspan : Submodule.span ℝ (range a) = ⊤) :
    ∃ g : ℍ[ℝ], ‖g‖ = 1 ∧ ∀ s, b s = g * a s * star g := by
  have hn {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  have hre2 (s t : S) : (b s * b t).re = (a s * a t).re := by
    obtain ⟨u, h1, h2⟩ := hab s t
    rw [← h1, ← h2, hre]
  obtain ⟨s, t, hst⟩ : ∃ s t, ¬Commute (a s) (a t) := by
    by_contra! h
    have h1 (s : S) := commute_of_span hspan (p := a s) fun _ ⟨t, ht⟩ => ht ▸ h s t
    have h2 (q : ℍ[ℝ]) : q = (q.re : ℍ[ℝ]) :=
      eq_coe_re_of_commute (commute_of_span hspan fun _ ⟨s, hs⟩ => hs ▸ (h1 s q).symm)
    exact one_ne_zero (congrArg (fun q : ℍ[ℝ] => q.imI) (h2 ⟨0, 1, 0, 0⟩))
  obtain ⟨g, hg, hs, ht⟩ := Quaternion.exists_conj_pair (hn (ha s)) (hn (ha t)) (hn (hb s))
    (hn (hb t)) hst (hre s) (hre t) (hre2 s t)
  have hg1 : ‖g‖ = 1 := by
    rwa [Quaternion.normSq_eq_norm_mul_self, mul_self_eq_one_iff, or_iff_left] at hg
    exact fun h => by linarith [norm_nonneg g]
  have hgg := LinearTransport.star_mul_self_of_norm_eq_one hg1
  have hmul (p q : ℍ[ℝ]) : g * p * star g * (g * q * star g) = g * (p * q) * star g := by
    simp only [mul_assoc, ← mul_assoc (star g) g, hgg.1, one_mul]
  refine ⟨g, hg1, fun u => eq_of_re_mul_eq (a := b s) (b := b t) (fun h => hst ?_) ?_ ?_ ?_ ?_⟩
  · rw [← hs, ← ht, Commute, SemiconjBy, hmul, hmul] at h
    have hg0 : g ≠ 0 := norm_ne_zero_iff.1 (hg1 ▸ one_ne_zero)
    exact mul_left_cancel₀ hg0 (mul_right_cancel₀ (star_ne_zero.2 hg0) h)
  · rw [InstantonKnot.re_conj_unit hg1, hre]
  · rw [hre2, ← hs, hmul, InstantonKnot.re_conj_unit hg1]
  · rw [hre2, ← ht, hmul, InstantonKnot.re_conj_unit hg1]
  · obtain ⟨v, hv, hv'⟩ := hab s t
    rw [← hv', hre2, hv, hv', ← hs, ← ht, hmul, hmul, InstantonKnot.re_conj_unit hg1]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The transports of the connection `A` round the loops at `x` in `R`. -/
def loopTransports (A : Form M) (R : Set M) (x : M) : Set ℍ[ℝ] :=
  {q | ∃ y, IsFlatPath x x y ∧ range y ⊆ R ∧ curveTransport e A y 1 = q}

/-- Signs of the loops at `x` in `R`: some composite of two loops has the product of their signs. -/
structure IsLoopSign (R : Set M) (x : M) (χ : (ℝ → M) → ℝ) : Prop where
  eq_one_or (y : ℝ → M) : χ y = 1 ∨ χ y = -1
  exists_mul {y z : ℝ → M} : IsFlatPath x x y → IsFlatPath x x z → range y ⊆ R → range z ⊆ R →
    ∃ w, IsFlatPath x x w ∧ range w ⊆ R ∧ χ w = χ z * χ y ∧ ∀ A, IsConnection A →
      curveTransport e A w 1 = curveTransport e A z 1 * curveTransport e A y 1

variable [PreconnectedSpace M] {A B b : Form M} (hA : IsConnection A) {R : Set M} {x : M}
  (hR : Submodule.span ℝ (loopTransports e A R x) = ⊤)
include hA hR

/-- The connection is irreducible. -/
private theorem isIrreducible : IsIrreducible e A := by
  intro g hg h
  have hg0 (u : M) : g u ≠ 0 := norm_ne_zero_iff.1 (hg.2 u ▸ one_ne_zero)
  have hd (a : Fin 3) (u : M) : e.deriv a g u = g u * A a u - A a u * g u := by
    have h1 := congrArg (g u * ·) (congrFun (congrFun h a) u)
    simp only [gaugeTransform, mul_add, ← mul_assoc, mul_inv_cancel₀ (hg0 u), one_mul] at h1
    exact eq_sub_of_add_eq' h1
  have h1 (q : ℍ[ℝ]) : Commute (g x) q := by
    refine commute_of_span hR ?_ q
    rintro _ ⟨y, hy, -, rfl⟩
    have h2 := parallel_mul_curveTransport e hA hg.1 hd hy.1 1
    rwa [hy.2.2 1 (by norm_num), hy.2.1 0 (by norm_num)] at h2
  have hr := eq_coe_re_of_commute h1
  have h2 (u : M) : g u = ((g x).re : ℍ[ℝ]) := by
    obtain ⟨c, hc⟩ := exists_isFlatPath e x u
    have h3 := parallel_mul_curveTransport e hA hg.1 hd hc.1 1
    rw [hc.2.2 1 (by norm_num), hc.2.1 0 (by norm_num), hr, ← Quaternion.coe_commutes] at h3
    exact mul_right_cancel₀ (norm_ne_zero_iff.1
      ((norm_curveTransport e hc.1 hA 1).trans_ne one_ne_zero)) h3
  have h3 := hg.2 x
  rw [hr, Quaternion.norm_coe, Real.norm_eq_abs, abs_eq zero_le_one] at h3
  exact h3.imp (fun h3 => funext fun u => (h2 u).trans (by simp [h3])) fun h3 =>
    funext fun u => (h2 u).trans (by simp [h3])

omit hA [PreconnectedSpace M] in
/-- The constant loop is in `R`. -/
private theorem exists_trivial_loop : ∃ y : ℝ → M, IsFlatPath x x y ∧ range y ⊆ R ∧
    ∀ {A b : Form M}, IsConnection A → IsConnection b →
      curveTransport e A y 1 = 1 ∧ curveVariation e A b y 1 = 0 := by
  obtain ⟨y, hy, hyR⟩ : ∃ y : ℝ → M, IsFlatPath x x y ∧ range y ⊆ R := by
    by_contra! h
    have h1 : loopTransports e A R x = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨y, hy, hyR, _⟩ => h y hy hyR
    rw [h1, Submodule.span_empty] at hR
    exact bot_ne_top hR
  have h0 : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ) := contDiff_const
  have hx : y 0 = x := hy.2.1 0 (by norm_num)
  refine ⟨y ∘ fun _ => 0, ⟨hy.1.comp h0.contMDiff, fun _ _ => hx, fun _ _ => hx⟩,
    (range_comp_subset_range _ _).trans hyR, fun hA hb => ⟨?_, ?_⟩⟩
  · rw [curveTransport_comp e hy.1 hA h0, (star_mul_curveTransport e hy.1 hA 0).2]
  · rw [curveVariation_comp e hy.1 hA hb h0, sub_self, mul_zero, zero_mul]

/-- **One-forms which no twin trace sees** are tangent to the gauge orbit. -/
theorem exists_covDeriv_eq_of_twin (hb : IsConnection b)
    (h : ∀ c : Fin 2 → ℝ → M, (∀ j, IsFlatPath x x (c j)) → range (c 1) ⊆ R →
      loopVariation e twin c A b = 0) :
    ∃ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      covDeriv e A ξ = b := by
  obtain ⟨y₀, hy₀, hy₀R, h₀⟩ := exists_trivial_loop e hR
  have key {c : ℝ → M} (hc : IsFlatPath x x c) {y : ℝ → M} (hy : IsFlatPath x x y)
      (hyR : range y ⊆ R) : (curveTransport e A c 1 * curveVariation e A b c 1).re *
        (curveTransport e A c 1 * curveTransport e A y 1).re + (curveTransport e A c 1).re *
          (curveTransport e A c 1 * curveVariation e A b c 1 * curveTransport e A y 1 +
          curveTransport e A c 1 * (curveTransport e A y 1 * curveVariation e A b y 1)).re = 0 := by
    have h1 := h ![c, y] (Fin.forall_fin_two.2 ⟨hc, hy⟩) hyR
    obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_twin fun j => curveTransport e A (![c, y] j) 1
    rw [loopVariation, hL.fderiv, hLv] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Quaternion.re_neg, neg_mul, mul_neg,
      Quaternion.re_add] at h1 ⊢
    linarith
  have h0 {c : ℝ → M} (hc : IsFlatPath x x c) :
      (curveTransport e A c 1 * curveVariation e A b c 1).re = 0 := by
    have h1 := key hc hy₀ hy₀R
    rw [(h₀ hA hb).1, (h₀ hA hb).2, mul_one, mul_one, mul_zero, mul_zero, add_zero] at h1
    by_contra h2
    have h3 : (curveTransport e A c 1).re = 0 := by
      refine (mul_eq_zero.1 (?_ : (curveTransport e A c 1 * curveVariation e A b c 1).re * _ = 0)
        ).resolve_left h2
      linarith
    have h4 : curveTransport e A c 1 = 0 := by
      refine eq_zero_of_re_mul hR ?_
      rintro _ ⟨y, hy, hyR, rfl⟩
      have h4 := key hc hy hyR
      rw [h3, zero_mul, add_zero] at h4
      exact (mul_eq_zero.1 h4).resolve_left h2
    exact one_ne_zero ((norm_curveTransport e hc.1 hA 1).symm.trans (by rw [h4, norm_zero]))
  have hd {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) :
      HasDerivAt (fun s : ℝ => (curveTransport e (A + s • b) c 1).re)
        (-(curveTransport e A c 1 * curveVariation e A b c 1).re) 0 := by
    have h1 := InstantonKnot.hasDerivAt_loop_line e (c := fun _ : Fin 1 => c) (fun _ => hc)
      (realPartMap.comp (ContinuousLinearMap.proj 0)).contDiff hA hb
    rw [loopVariation, ContinuousLinearMap.fderiv] at h1
    simpa using h1
  refine exists_covDeriv_eq_of_re_mul_eq_zero e hA (isIrreducible e hA hR) hb fun y c hc => ?_
  obtain ⟨c', hc', h1⟩ := InstantonKnot.exists_loop_re_eq e hc x
  have h2 := (hd hc.1).unique ((hd hc'.1).congr_of_eventuallyEq
    (.of_forall fun s => (h1 _ (hA.add (hb.smul s))).symm))
  rwa [h0 hc', neg_inj] at h2

omit [PreconnectedSpace M] in
/-- **Connections with the same twin traces** up to the signs `χ` of the second loops have the same
transports up to conjugation and signs, for the loops in `R` the signs `χ`. -/
theorem exists_conj_of_twin (hB : IsConnection B) {χ : (ℝ → M) → ℝ} (hχ : IsLoopSign e R x χ)
    (h : ∀ c : Fin 2 → ℝ → M, (∀ j, IsFlatPath x x (c j)) → range (c 1) ⊆ R →
      χ (c 1) * twin (fun j => curveTransport e B (c j) 1) =
        twin fun j => curveTransport e A (c j) 1) :
    ∃ g : ℍ[ℝ], ‖g‖ = 1 ∧ ∀ c, IsFlatPath x x c →
      (range c ⊆ R → χ c • curveTransport e B c 1 = g * curveTransport e A c 1 * star g) ∧
        (curveTransport e B c 1 = g * curveTransport e A c 1 * star g ∨
          curveTransport e B c 1 = -(g * curveTransport e A c 1 * star g)) := by
  obtain ⟨y₀, hy₀, hy₀R, h₀⟩ := exists_trivial_loop e hR
  have htwin {c : ℝ → M} (hc : IsFlatPath x x c) {y : ℝ → M} (hy : IsFlatPath x x y)
      (hyR : range y ⊆ R) : χ y * ((curveTransport e B c 1).re *
        (curveTransport e B c 1 * curveTransport e B y 1).re) = (curveTransport e A c 1).re *
          (curveTransport e A c 1 * curveTransport e A y 1).re :=
    h ![c, y] (Fin.forall_fin_two.2 ⟨hc, hy⟩) hyR
  have hχ1 (y : ℝ → M) : χ y * χ y = 1 := by
    rcases hχ.eq_one_or y with h | h <;> simp [h]
  obtain ⟨g, hg, hgR⟩ := exists_conj_of_re_eq (S := {y : ℝ → M // IsFlatPath x x y ∧ range y ⊆ R})
    (a := fun y => curveTransport e A y 1) (b := fun y => χ y • curveTransport e B y 1)
    (fun y => norm_curveTransport e y.2.1.1 hA 1)
    (fun y => by
      rw [norm_smul, norm_curveTransport e y.2.1.1 hB, mul_one]
      rcases hχ.eq_one_or y with h | h <;> simp [h])
    (fun y z => by
      obtain ⟨w, hw, hwR, hχw, hwT⟩ := hχ.exists_mul z.2.1 y.2.1 z.2.2 y.2.2
      exact ⟨⟨w, hw, hwR⟩, hwT A hA, by simp only [hχw, hwT B hB, smul_mul_smul_comm]⟩)
    (fun y => by
      have h1 := htwin hy₀ y.2.1 y.2.2
      rw [(h₀ hA hA).1, (h₀ hB hB).1, one_mul, one_mul, Quaternion.re_one, one_mul, one_mul] at h1
      rw [Quaternion.re_smul, smul_eq_mul, h1])
    (by
      rw [← hR]
      congr 1
      ext q
      simp [loopTransports, and_assoc])
  have hgg := LinearTransport.star_mul_self_of_norm_eq_one hg
  have hgR' {y : ℝ → M} (hy : IsFlatPath x x y) (hyR : range y ⊆ R) :
      star g * curveTransport e B y 1 * g = χ y • curveTransport e A y 1 := by
    have h1 : χ y • (χ y • curveTransport e B y 1) = _ := congrArg (χ y • ·) (hgR ⟨y, hy, hyR⟩)
    rw [smul_smul, hχ1, one_smul] at h1
    rw [h1, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc, hgg.1, mul_one, ← mul_assoc (star g) g, one_mul]
  -- loops whose transports have a real part
  have h1 {c : ℝ → M} (hc : IsFlatPath x x c) (h0 : (curveTransport e A c 1).re ≠ 0) :
      star g * curveTransport e B c 1 * g = curveTransport e A c 1 ∨
        star g * curveTransport e B c 1 * g = -curveTransport e A c 1 := by
    have hre (q : ℍ[ℝ]) : (star g * q * g).re = q.re := by
      simpa using InstantonKnot.re_conj_unit ((norm_star g).trans hg) q
    have h3 : (curveTransport e B c 1).re • (star g * curveTransport e B c 1 * g) -
        (curveTransport e A c 1).re • curveTransport e A c 1 = 0 := by
      refine eq_zero_of_re_mul hR ?_
      rintro _ ⟨y, hy, hyR, rfl⟩
      have h4 : star g * curveTransport e B c 1 * g * curveTransport e A y 1 =
          χ y • (star g * (curveTransport e B c 1 * curveTransport e B y 1) * g) := by
        have h5 : curveTransport e A y 1 = χ y • (star g * curveTransport e B y 1 * g) := by
          rw [hgR' hy hyR, smul_smul, hχ1, one_smul]
        rw [h5, mul_smul_comm]
        simp only [mul_assoc, ← mul_assoc g (star g), hgg.2, one_mul]
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, h4, Quaternion.re_sub, Quaternion.re_smul,
        Quaternion.re_smul, Quaternion.re_smul, hre, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← htwin hc hy hyR]
      ring
    have h4 := congrArg (fun q : ℍ[ℝ] => q.re) (sub_eq_zero.1 h3)
    simp only [Quaternion.re_smul, hre, smul_eq_mul] at h4
    rcases mul_self_eq_mul_self_iff.1 h4 with h5 | h5
    · rw [h5, ← smul_sub, smul_eq_zero_iff_right h0] at h3
      exact .inl (sub_eq_zero.1 h3)
    · rw [h5, neg_smul, ← neg_add', ← smul_add, neg_eq_zero, smul_eq_zero_iff_right h0] at h3
      exact .inr (eq_neg_of_add_eq_zero_left h3)
  have h2 {c : ℝ → M} (hc : IsFlatPath x x c) :
      star g * curveTransport e B c 1 * g = curveTransport e A c 1 ∨
        star g * curveTransport e B c 1 * g = -curveTransport e A c 1 := by
    obtain ⟨y, hy, hyR, hcy⟩ : ∃ y, IsFlatPath x x y ∧ range y ⊆ R ∧
        (curveTransport e A c 1 * curveTransport e A y 1).re ≠ 0 := by
      by_contra! h3
      refine one_ne_zero ((norm_curveTransport e hc.1 hA 1).symm.trans ?_)
      rw [eq_zero_of_re_mul hR (p := curveTransport e A c 1) ?_, norm_zero]
      rintro _ ⟨y, hy, hyR, rfl⟩
      exact h3 y hy hyR
    obtain ⟨w, hw, hwT⟩ := IsFlatPath.exists_trans e hy hc
    have h3 := h1 hw
    rw [(hwT A A hA hA).1, (hwT B B hB hB).1] at h3
    have h4 : star g * (curveTransport e B c 1 * curveTransport e B y 1) * g =
        χ y • (star g * curveTransport e B c 1 * g * curveTransport e A y 1) := by
      rw [← mul_smul_comm, ← hgR' hy hyR]
      simp only [mul_assoc, ← mul_assoc g (star g), hgg.2, one_mul]
    have hy0 : curveTransport e A y 1 ≠ 0 :=
      norm_ne_zero_iff.1 ((norm_curveTransport e hy.1 hA 1).trans_ne one_ne_zero)
    rw [h4] at h3
    rcases hχ.eq_one_or y with h5 | h5
    · simpa [h5, hy0, ← neg_mul] using h3 hcy
    · rw [h5, neg_one_smul] at h3
      exact (h3 hcy).symm.imp (fun h6 => mul_right_cancel₀ hy0 (neg_injective h6)) fun h6 =>
        mul_right_cancel₀ hy0 ((neg_eq_iff_eq_neg.1 h6).trans (neg_mul _ _).symm)
  have hP (q : ℍ[ℝ]) : g * (star g * q * g) * star g = q := by
    simp only [mul_assoc, hgg.2, mul_one, ← mul_assoc g (star g), one_mul]
  refine ⟨g, hg, fun c hc => ⟨fun hcR => hgR ⟨c, hc, hcR⟩, (h2 hc).imp (fun h3 => ?_) fun h3 => ?_⟩⟩
  · rw [← h3, hP]
  · rw [← hP (curveTransport e B c 1), h3, mul_neg, neg_mul]

end FurtherProofs.Orbifold
