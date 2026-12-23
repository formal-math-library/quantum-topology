/-
Gauges with bounds along maps to the complement of a link.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.FrameBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.GramRows
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.MoreGauge
import Canon.Lemmas.FurtherProofs.SingularForms.UnitField

/-!
# Gauges with bounds

A manifold over the complement of a link has a gauge, given by the Gram-Schmidt process in the
left-invariant frame, in which all data along a local diffeomorphism to the complement are bounded
by powers of a bound of the derivatives of the map, of the metric and of the model connection.

## Main result

* `FurtherProofs.InstantonKnot.IsReading.exists_isGaugeBound`.
-/

open scoped Manifold ContDiff Quaternion NNReal Matrix Topology RealInnerProductSpace
open SingularInstanton Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram}
  {A₀ : Form} {F : QuaternionBundle T} {p : N → ℍ[ℝ]}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The components of a tangent vector of the sphere. -/
private theorem inner_mul_sum {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (c : Fin 3 → ℝ) (b : Fin 3) :
    ⟪q * imUnit b, ∑ a, c a • (q * imUnit a)⟫ = c b := by
  have h1 (u v : ℍ[ℝ]) : ⟪q * u, q * v⟫ = ⟪u, v⟫ := by
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← mul_add, norm_mul, hq, one_mul]
  simp only [inner_sum, inner_smul_right, h1, inner_eq_components]
  fin_cases b <;> simp [Fin.sum_univ_three, imUnit]

section Component

variable {k : T.Index} {θ : Z → N} {y : Z} {S : Matrix (Fin 3) (Fin 3) ℝ}
  (hp : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) p (θ y)) (hθ : MDifferentiableAt 𝓘(ℝ, Z) I θ y)
  (hk : θ y ∈ T.source k) (hg : ∀ i, mfderiv I 𝓘(ℝ, ℍ[ℝ]) p (θ y) (T.gauge k i (θ y)) =
      ∑ a, S i a • (p (θ y) * imUnit a))
include hp hθ hk hg

omit [FiniteDimensional ℝ E] in
/-- The derivative of a map to the sphere by components. -/
private theorem fderiv_apply_eq (v : Z) : fderiv ℝ (fun y => p (θ y)) y v =
    ∑ b, (Sᵀ *ᵥ fun i => T.component k θ i y v) b • (p (θ y) * imUnit b) := by
  have h2 : fderiv ℝ (fun y => p (θ y)) y v =
      mfderiv I 𝓘(ℝ, ℍ[ℝ]) p (θ y) (mfderiv 𝓘(ℝ, Z) I θ y v) := by
    rw [← mfderiv_eq_fderiv]
    exact congrArg (fun L : Z →L[ℝ] ℍ[ℝ] => L v) (mfderiv_comp y hp hθ)
  have h3 := (T.isLocalFrameOn_gauge k).coeff_sum_eq (fun _ => (mfderiv 𝓘(ℝ, Z) I θ y v : E)) hk
  have h4 : ∑ j, T.component k θ j y v • ∑ a, S j a • (p (θ y) * imUnit a) =
      ∑ b, (Sᵀ *ᵥ fun i => T.component k θ i y v) b • (p (θ y) * imUnit b) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul]
    exact congrArg (· • _) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  exact h2.trans ((congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p (θ y)) h3).trans ((map_sum _ _ _).trans
    ((Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
      (congrArg (T.component k θ j y v • ·) (hg j))).trans h4)))

omit [FiniteDimensional ℝ E] in
/-- The components of the derivative of a map to the sphere in an orthonormal frame. -/
private theorem component_eq {P : Matrix (Fin 3) (Fin 3) ℝ} (hn : ‖p (θ y)‖ = 1)
    (hS : S * P * Sᵀ = 1) (i : Fin 3) :
    T.component k θ i y = ∑ b, (S * P) i b •
      ((innerSL ℝ (p (θ y) * imUnit b)) ∘L fderiv ℝ (fun y => p (θ y)) y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  set c : Fin 3 → ℝ := fun i => T.component k θ i y v with hc
  have h2 : c i = ((S * P) *ᵥ (Sᵀ *ᵥ c)) i := by rw [Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]
  have h3 (b) : ⟪p (θ y) * imUnit b, fderiv ℝ (fun y => p (θ y)) y v⟫ = (Sᵀ *ᵥ c) b :=
    (congrArg _ (fderiv_apply_eq hp hθ hk hg v)).trans (inner_mul_sum hn _ b)
  rw [sum_apply]
  refine h2.trans ?_
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun b _ => congrArg ((S * P) i b * ·) (h3 b).symm

end Component

namespace IsReading

variable {T₁ : MetricFrame I N 3} {F₁ : QuaternionBundle T₁} {k : T₁.Index} {Λ : Type*} {m : ℕ}
  {θ : Λ → Z → N} {B : Λ → ℝ≥0} {z : Λ → Z}

/-- **Bounds in one gauge** for families of local diffeomorphisms. -/
private theorem exists_bounds (h : IsReading V G A₀ R F p) (hA : ∀ a, SmoothOn (A₀ a) V)
    (hZ : Module.finrank ℝ Z = 3) (hk : T₁.source k = p ⁻¹' V)
    (hg : ∀ x, p x ∈ V → ∀ i, mfderiv I 𝓘(ℝ, ℍ[ℝ]) p x (T₁.gauge k i x) =
      ∑ a, gramRows (G (p x)) i a • (p x * imUnit a))
    (hF : ∀ x, p x ∈ V → ∀ i v, F₁.gaugeForm k i x v =
      ⁅∑ a, gramRows (G (p x)) i a • A₀ a (p x), v⁆)
    (hθ : ∀ l, ContMDiff 𝓘(ℝ, Z) I ∞ (θ l)) (hV : ∀ l y, p (θ l y) ∈ V)
    (hB : ∀ l, ∀ i ≤ m + 2, ‖iteratedFDeriv ℝ i (fun y => (p (θ l y), fun a => A₀ a (p (θ l y)),
      fun a b => G (p (θ l y)) a b)) (z l)‖₊ ≤ B l)
    (hB₁ : ∀ l v, ‖v‖ ≤ B l * ‖fderiv ℝ (fun y => p (θ l y)) (z l) v‖)
    (hB₂ : ∀ l, 1 ≤ B l * (G (p (θ l (z l)))).det) :
    ∃ C ∈ growthPower B, ∃ w : Fin 3 → Λ → Z → Z, ∀ l, F₁.IsGaugeBound k (θ l) m (C l) (z l) ∧
      T₁.IsFieldBound k (θ l) (fun i => w i l) m (C l) (z l) := by
  have hs {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (l y) {f : ℍ[ℝ] → W}
      (hf : SmoothOn f V) : ContDiffAt ℝ ∞ (fun y => f (p (θ l y))) y :=
    ((h.contMDiffAt_comp hf (hV l y)).comp y (hθ l y)).contDiffAt
  have h0 : HasPointBounds (growthPower B) (m + 2) (fun l y => (p (θ l y),
      fun a => A₀ a (p (θ l y)), fun a b => G (p (θ l y)) a b)) z :=
    ⟨B, self_mem_growthPower B, fun l => ⟨(h.contMDiff.comp (hθ l)).contDiff.contDiffAt.prodMk
      ((contDiffAt_pi.2 fun a => hs l _ (hA a)).prodMk (contDiffAt_pi.2 fun a =>
        contDiffAt_pi.2 fun b => hs l _ (h.smoothOn_gram a b))), fun hi => hB l _ hi⟩⟩
  have hq := h0.fst
  have hA' := h0.snd.fst.apply
  have hG a := (h0.snd.snd.apply a).apply
  have hS := HasPointBounds.gramRows hG (fun l => h.posDef (hV l (z l)))
    (self_mem_growthPower B) hB₂
  have hξ (b : Fin 3) : HasPointBounds (growthPower B) (m + 1) (fun l y =>
      (innerSL ℝ (p (θ l y) * imUnit b)) ∘L fderiv ℝ (fun y => p (θ l y)) y) z :=
    ((hq.mono (Nat.le_succ _)).clm ((innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) ∘L
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imUnit b))).bilinear
        (ContinuousLinearMap.compL ℝ Z ℍ[ℝ] ℝ) hq.fderiv
  have hm (l y) := (hθ l).mdifferentiable (by simp) y
  have hp (x) := h.contMDiff.mdifferentiable (by simp) x
  have hk' (l y) : θ l y ∈ T₁.source k := hk ▸ hV l y
  have hc (i) : HasPointBounds (growthPower B) (m + 1) (fun l => T₁.component k (θ l) i) z :=
    (HasPointBounds.sum (s := Finset.univ) fun b _ => ((HasPointBounds.sum (s := Finset.univ)
      fun a _ => (hS i a).mul (hG a b)).mono (Nat.le_succ _)).smul (hξ b)).congr fun l =>
        .of_forall fun y => component_eq (hp _) (hm l y) (hk' l y) (hg _ (hV l y))
          (h.norm_eq_one _) (gramRows_mul (h.posDef (hV l y))) i
  have hΓ (i) : HasPointBounds (growthPower B) m (fun l y => F₁.gaugeForm k i (θ l y)) z :=
    (((HasPointBounds.sum (s := Finset.univ) fun a _ => (hS i a).smul (hA' a)).mono
      (Nat.le_add_right m 2)).clm (ContinuousLinearMap.mul ℝ ℍ[ℝ] -
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip)).congr fun l => .of_forall fun y =>
          ContinuousLinearMap.ext fun v => hF _ (hV l y) i v
  obtain ⟨C, hC, hC'⟩ := HasPointBounds.exists_forall fun q : Fin 3 × Fin 3 => hS q.1 q.2
  have hK (l v) : ‖v‖ ≤ (B * (9 * C)) l * ‖fun i => T₁.component k (θ l) i (z l) v‖ := by
    set c : Fin 3 → ℝ := fun i => T₁.component k (θ l) i (z l) v
    have h1 (b i) : ‖gramRows (G (p (θ l (z l)))) i b * c i‖ ≤ C l * ‖c‖ :=
      (norm_mul_le _ _).trans (mul_le_mul (hC' (i, b) l).nnnorm_apply_le (norm_le_pi_norm c i)
        (norm_nonneg _) (C l).2)
    have h2 (b) : ‖((gramRows (G (p (θ l (z l)))))ᵀ *ᵥ c) b • (p (θ l (z l)) * imUnit b)‖ ≤
        3 * (C l * ‖c‖) := by
      rw [norm_smul, norm_mul, h.norm_eq_one, norm_imUnit, mul_one, mul_one]
      refine (norm_sum_le_of_le Finset.univ fun i _ => h1 b i).trans_eq ?_
      simp
    have h3 : ‖fderiv ℝ (fun y => p (θ l y)) (z l) v‖ ≤ 9 * C l * ‖c‖ := by
      rw [fderiv_apply_eq (hp _) (hm l _) (hk' l _) (hg _ (hV l _))]
      refine (norm_sum_le_of_le _ fun b _ => h2 b).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    refine (hB₁ l v).trans ((mul_le_mul_of_nonneg_left h3 (B l).2).trans_eq ?_)
    rw [← mul_assoc]
    rfl
  obtain ⟨w, hw, hw', hΓ'⟩ := T₁.exists_hasPointBounds (k := fun _ => k) hZ hθ
    (fun l => hk' l (z l)) hc (mul_mem (self_mem_growthPower B) (mul_mem (natCast_mem _ 9) hC)) hK
  obtain ⟨C₁, hC₁, h₁⟩ := HasPointBounds.exists_forall fun i => (hc i).mono (Nat.le_succ m)
  obtain ⟨C₂, hC₂, h₂⟩ := HasPointBounds.exists_forall hΓ
  obtain ⟨C₃, hC₃, h₃⟩ := HasPointBounds.exists_forall fun q : Fin 3 × Fin 3 × Fin 3 =>
    hΓ' q.1 q.2.1 q.2.2
  obtain ⟨C₄, hC₄, h₄⟩ := HasPointBounds.exists_forall fun i => (hw i).mono (Nat.le_succ m)
  refine ⟨C₁ + C₂ + (C₃ + C₄), add_mem (add_mem hC₁ hC₂) (add_mem hC₃ hC₄), w, fun l =>
    ⟨⟨hk' l (z l), fun i _ hl => ((h₁ i l).nnnorm_le hl).trans ?_,
      fun i _ hl => ((h₂ i l).nnnorm_le hl).trans ?_,
        fun i a b _ hl => ((h₃ (i, a, b) l).nnnorm_le hl).trans ?_⟩,
      fun i => (h₄ i l).contDiffAt, hw' l, fun i _ hl => ((h₄ i l).nnnorm_le hl).trans ?_⟩⟩
  · exact le_self_add.trans le_self_add
  · exact le_add_self.trans le_self_add
  · exact le_self_add.trans le_add_self
  · exact le_add_self.trans le_add_self

/-- **Gauges with bounds.** -/
theorem exists_isGaugeBound (h : IsReading V G A₀ R F p) (hA : ∀ a, SmoothOn (A₀ a) V)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (hZ : Module.finrank ℝ Z = 3) :
    ∃ (T₁ : MetricFrame I N 3) (F₁ : QuaternionBundle T₁), T₁.frame = T.frame ∧
      F.IsIdentification F₁.toMetricBundle (.refl N) ∧ ∀ m : ℕ, ∃ (C : ℝ≥0) (n : ℕ),
        ∀ (θ : Z → N) (B : ℝ≥0) (z : Z), ContMDiff 𝓘(ℝ, Z) I ∞ θ → (∀ y, p (θ y) ∈ V) → 1 ≤ B →
          (∀ i ≤ m + 2, ‖iteratedFDeriv ℝ i (fun y => (p (θ y), fun a => A₀ a (p (θ y)),
            fun a b => G (p (θ y)) a b)) z‖ ≤ B) →
          (∀ v, ‖v‖ ≤ B * ‖fderiv ℝ (fun y => p (θ y)) z v‖) → 1 ≤ B * (G (p (θ z))).det →
          ∃ (k : T₁.Index) (w : Fin 3 → Z → Z), (∀ x ∈ T₁.source k, ∀ v, F₁.turn k x v = v) ∧
            F₁.IsGaugeBound k θ m (C * B ^ n) z ∧ T₁.IsFieldBound k θ w m (C * B ^ n) z := by
  have hS (a b) : SmoothOn (fun x => gramRows (G x) a b) V := fun x hx =>
    (contDiffAt_gramRows (P := fun x => G (‖x‖⁻¹ • x)) (fun a b =>
      (h.smoothOn_gram a b x hx).contDiffAt (h.isOpen.mem_nhds hx)) (h.posDef hx) a
        b).contDiffWithinAt
  obtain ⟨T₁, F₁, e, hT, hF, he⟩ := h.exists_gauges (κ := Unit) (U := fun _ => univ)
    (S := fun _ x => gramRows (G x)) (fun _ => isOpen_univ)
    (fun _ i a => by simpa using hS i a) (fun _ x hx => gramRows_mul (h.posDef hx.1))
    fun _ x hx => det_gramRows_pos (h.posDef hx.1)
  have he₁ := (he ()).1
  refine ⟨T₁, F₁, hT, hF, fun m => ?_⟩
  let Λ := {q : (Z → N) × ℝ≥0 × Z // ContMDiff 𝓘(ℝ, Z) I ∞ q.1 ∧ (∀ y, p (q.1 y) ∈ V) ∧
    1 ≤ q.2.1 ∧ (∀ i ≤ m + 2, ‖iteratedFDeriv ℝ i (fun y => (p (q.1 y), fun a => A₀ a (p (q.1 y)),
      fun a b => G (p (q.1 y)) a b)) q.2.2‖ ≤ q.2.1) ∧
      (∀ v, ‖v‖ ≤ q.2.1 * ‖fderiv ℝ (fun y => p (q.1 y)) q.2.2 v‖) ∧
        1 ≤ q.2.1 * (G (p (q.1 q.2.2))).det}
  obtain ⟨C, hC, w, hw⟩ := h.exists_bounds (F₁ := F₁) (θ := fun q : Λ => q.1.1)
    (B := fun q => q.1.2.1) (z := fun q => q.1.2.2) hA hZ (by simpa using he₁)
    (fun x hx => ((he ()).2 x ⟨hx, trivial⟩).1) (fun x hx => ((he ()).2 x ⟨hx, trivial⟩).2.2)
    (fun q => q.2.1) (fun q => q.2.2.1) (fun q => q.2.2.2.2.1) (fun q => q.2.2.2.2.2.1)
    fun q => q.2.2.2.2.2.2
  obtain ⟨C', n, hC'⟩ := exists_le_of_mem_growthPower hC fun q => q.2.2.2.1
  refine ⟨C', n, fun θ B z h1 h2 h3 h4 h5 h6 => ?_⟩
  have h7 := hw ⟨(θ, B, z), h1, h2, h3, h4, h5, h6⟩
  have h8 := hC' ⟨(θ, B, z), h1, h2, h3, h4, h5, h6⟩
  exact ⟨e (), _, fun x hx => ((he ()).2 x (he₁.subset hx)).2.1, h7.1.mono le_rfl h8,
    h7.2.mono le_rfl h8⟩

end IsReading

end FurtherProofs.InstantonKnot
