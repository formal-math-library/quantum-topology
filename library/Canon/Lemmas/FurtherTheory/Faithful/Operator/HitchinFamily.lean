/-
Families of Hitchin's operators.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Hitchin

/-!
# Families of Hitchin's operators

Hitchin's operators of a smooth family of complex structures are linear, depend smoothly on the
parameter, and commute with the maps of the circle bundle that preserve its connection and cover
maps preserving the complex structures and the functions in the operator.

## Main results

* `FurtherTheory.Faithful.IsHamiltonianFrame.contMDiff_hitchinOperator`: smoothness.
* `FurtherTheory.Faithful.IsHamiltonianFrame.hitchinOperator_comp`: naturality.
-/

open Module Set QuantumRep.SUn Disproofs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] {ι : Type*} [Fintype ι] {r : ℝ → P → P} {π : P → M}
  {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}

namespace IsHamiltonianFrame

variable (hF : IsHamiltonianFrame π θ Ω H X Y W)

include hF

section Smooth

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J J' : T → M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  (hΩ : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => Ω x (Y i x) (Y j x))
  (hJ : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞
    fun q : T × M => rawDeriv (𝓡 m) 𝓘(ℝ) (H j) q.2 (J q.1 q.2 (Y i q.2)))
  (hJ' : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞
    fun q : T × M => rawDeriv (𝓡 m) 𝓘(ℝ) (H j) q.2 (J' q.1 q.2 (Y i q.2)))

include hΩ hJ hJ'

/-- The coefficients of the second order part are smooth. -/
theorem contMDiff_hitchinCoeff (i j : ι) :
    ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
      fun q : T × M => hitchinCoeff Ω Y (J q.1) (J' q.1) i j q.2 := by
  have h1 : ∀ q : T × M, Ω q.2 (J' q.1 q.2 (Y i q.2)) (Y j q.2) =
      ∑ a, rawDeriv (𝓡 m) 𝓘(ℝ) (H a) q.2 (J' q.1 q.2 (Y i q.2)) * Ω q.2 (Y a q.2) (Y j q.2) :=
    fun q => by
    conv_lhs => rw [← hF.sum_smul_dual q.2 (J' q.1 q.2 (Y i q.2))]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have h2 : ∀ q : T × M, Ω q.2 (J' q.1 q.2 (Y i q.2)) (J q.1 q.2 (Y j q.2)) =
      ∑ a, ∑ b, rawDeriv (𝓡 m) 𝓘(ℝ) (H a) q.2 (J' q.1 q.2 (Y i q.2)) *
        rawDeriv (𝓡 m) 𝓘(ℝ) (H b) q.2 (J q.1 q.2 (Y j q.2)) * Ω q.2 (Y a q.2) (Y b q.2) :=
    fun q => by
    conv_lhs => rw [← hF.sum_smul_dual q.2 (J' q.1 q.2 (Y i q.2)),
      ← hF.sum_smul_dual q.2 (J q.1 q.2 (Y j q.2))]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
  have hr : ∀ {f : T × M → ℝ}, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞ f →
      ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞ fun q => ((f q : ℝ) : ℂ) := fun hf =>
    Complex.ofRealCLM.contDiff.contMDiff.comp hf
  have s1 := hr ((contMDiff_finsetSum fun a _ =>
    (hJ' i a).mul ((hΩ a j).comp contMDiff_snd)).congr h1)
  have s2 := hr ((contMDiff_finsetSum fun a _ => contMDiff_finsetSum fun b _ =>
    ((hJ' i a).mul (hJ j b)).mul ((hΩ a b).comp contMDiff_snd)).congr h2)
  exact contMDiff_complex_mul (s1.add (contMDiff_complex_mul contMDiff_const s2))
    (contMDiff_const (c := (2 : ℂ)⁻¹))

/-- The coefficients of the first order part are smooth. -/
theorem contMDiff_hitchinDrift {φ : T → M → ℝ}
    (hφ : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞ fun q : T × M => φ q.1 q.2) (j : ι) :
    ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
      fun q : T × M => hitchinDrift Ω X Y (J q.1) (J' q.1) (φ q.1) j q.2 :=
  contMDiff_finsetSum fun i _ => contMDiff_complex_mul (hF.contMDiff_hitchinCoeff hΩ hJ hJ' i j)
    (Complex.ofRealCLM.contDiff.contMDiff.comp
      (contMDiff_mfderiv_family (P := T) (I := 𝓡 m) hφ (hF.contMDiff_hamiltonian i)))

/-- **Hitchin's operators of a smooth family**, applied to a smooth family of functions, give a
smooth family. -/
theorem contMDiff_hitchinOperator (hπ : ContMDiff (𝓡 n) (𝓡 m) ∞ π) {φ : T → M → ℝ}
    (hφ : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞ fun q : T × M => φ q.1 q.2) {ψ : T → M → ℂ}
    (hψ : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞ fun q : T × M => ψ q.1 q.2) (k l : ℕ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : V → P → ℂ}
    (hs : ContMDiff (𝓘(ℝ, V).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ fun q : V × P => s q.1 q.2) :
    ContMDiff (𝓘(ℝ, T × V).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ fun q : (T × V) × P =>
      hitchinOperator Ω X Y (J q.1.1) (J' q.1.1) (φ q.1.1) π W (ψ q.1.1) k l (s q.1.2) q.2 := by
  have h1 : ContMDiff (𝓘(ℝ, T × V).prod (𝓡 n)) (𝓘(ℝ, T).prod (𝓡 m)) ∞
      fun q : (T × V) × P => (q.1.1, π q.2) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk (hπ.comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ, T × V).prod (𝓡 n)) (𝓘(ℝ, V).prod (𝓡 n)) ∞
      fun q : (T × V) × P => (q.1.2, q.2) :=
    (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h3 := contMDiff_secondOrderOperator hF.contMDiff_lift
    (fun i j => (hF.contMDiff_hitchinCoeff hΩ hJ hJ' i j).comp h1)
    (fun j => (hF.contMDiff_hitchinDrift hΩ hJ hJ' hφ j).comp h1)
    (contMDiff_complex_mul (contMDiff_const (c := (k : ℂ))) (hψ.comp h1)) (hs.comp h2)
  exact (contMDiff_complex_mul h3.neg (contMDiff_const (c := (4 * ((k : ℂ) + l))⁻¹)))

end Smooth

variable {J J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {φ : M → ℝ} {ψ : M → ℂ}
  {k l : ℕ}

/-- **Hitchin's operator is natural**: it commutes with the maps of the bundle that preserve the
connection and cover maps that permute the functions of the frame and preserve the symplectic form,
the complex structure, its variation, and the other data of the operator. -/
theorem hitchinOperator_comp (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ)
    (hn : n = m + 1) (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0)
    (hA : ∀ i j, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun p => hitchinCoeff Ω Y J J' i j (π p)) {τ : M → M}
    (hτ : ContMDiff (𝓡 m) (𝓡 m) ∞ τ) (hτs : ∀ x, Function.Surjective (rawDeriv (𝓡 m) (𝓡 m) τ x))
    (hτΩ : ∀ x v w, Ω (τ x) (rawDeriv (𝓡 m) (𝓡 m) τ x v) (rawDeriv (𝓡 m) (𝓡 m) τ x w) = Ω x v w)
    (hτJ : ∀ x v, J (τ x) (rawDeriv (𝓡 m) (𝓡 m) τ x v) = rawDeriv (𝓡 m) (𝓡 m) τ x (J x v))
    (hτJ' : ∀ x v, J' (τ x) (rawDeriv (𝓡 m) (𝓡 m) τ x v) = rawDeriv (𝓡 m) (𝓡 m) τ x (J' x v))
    (hφ : ∀ x v, rawDeriv (𝓡 m) 𝓘(ℝ) φ (τ x) (rawDeriv (𝓡 m) (𝓡 m) τ x v) =
      rawDeriv (𝓡 m) 𝓘(ℝ) φ x v)
    (hψ : ∀ x, ψ (τ x) = ψ x) {σ : Equiv.Perm ι} (hσ : ∀ i x, H (σ i) (τ x) = H i x) {Φ : P → P}
    (hΦ : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ) (hΦθ : PreservesForm (𝓡 n) θ Φ)
    (hπ : ∀ p, π (Φ p) = τ (π p)) {s : P → ℂ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s) (p : P) :
    hitchinOperator Ω X Y J J' φ π W ψ k l (fun q => s (Φ q)) p =
      hitchinOperator Ω X Y J J' φ π W ψ k l s (Φ p) := by
  have h := hF.map_fields hc hn hnd hτ hτs hτΩ hσ hΦ hΦθ hπ
  have h1 : ∀ i j x, hitchinCoeff Ω Y J J' (σ i) (σ j) (τ x) = hitchinCoeff Ω Y J J' i j x :=
    fun i j x => by
      simp only [hitchinCoeff, hitchinTensor, ← (h _).2.1, hτJ', hτJ, hτΩ]
  have h2 : ∀ j x, hitchinDrift Ω X Y J J' φ (σ j) (τ x) = hitchinDrift Ω X Y J J' φ j x :=
    fun j x => by
      rw [hitchinDrift, ← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun i _ => by rw [h1, ← (h i).1, hφ]
  rw [hitchinOperator, hitchinOperator, secondOrderOperator_comp hF.contMDiff_lift hA _ _ hΦ σ
    (fun i => (h i).2.2) (fun i j p => by rw [hπ, h1]) (fun i p => by rw [hπ, h2])
    (fun p => by rw [hπ, hψ]) hs]

/-- Hitchin's operator commutes with the rotations of the bundle. -/
theorem hitchinOperator_rotation (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ)
    (hn : n = m + 1) (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0)
    (hA : ∀ i j, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun p => hitchinCoeff Ω Y J J' i j (π p)) {s : P → ℂ}
    (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s) (t : ℝ) (p : P) :
    hitchinOperator Ω X Y J J' φ π W ψ k l (fun q => s (r t q)) p =
      hitchinOperator Ω X Y J J' φ π W ψ k l s (r t p) := by
  have hid : ∀ x v, rawDeriv (𝓡 m) (𝓡 m) (id : M → M) x v = v := fun x v =>
    congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) => L v)
      (mfderiv_id (I := 𝓡 m) (x := x))
  exact hF.hitchinOperator_comp hc hn hnd hA contMDiff_id (fun x v => ⟨v, hid x v⟩)
    (fun x v w => by rw [hid, hid]; rfl) (fun x v => by rw [hid, hid]; rfl)
    (fun x v => by rw [hid, hid]; rfl) (fun x v => by rw [hid]; rfl) (fun _ => rfl)
    (σ := Equiv.refl ι) (fun _ _ => rfl)
    (hc.contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id))
    (fun p v => hc.form_invariant t p v) (fun p => ((hc.proj_eq_iff _ _).2 ⟨t, rfl⟩).symm) hs p

section Linear

variable (hA : ∀ i j, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun p => hitchinCoeff Ω Y J J' i j (π p))

include hA

/-- Hitchin's operator is additive on smooth functions. -/
theorem hitchinOperator_add {s s' : P → ℂ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s)
    (hs' : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s') :
    hitchinOperator Ω X Y J J' φ π W ψ k l (s + s') =
      hitchinOperator Ω X Y J J' φ π W ψ k l s + hitchinOperator Ω X Y J J' φ π W ψ k l s' :=
  funext fun p => by
    have h := secondOrderOperator_add hF.contMDiff_lift hA
      (fun j p => hitchinDrift Ω X Y J J' φ j (π p)) (fun p => k * ψ (π p)) hs hs' p
    change -secondOrderOperator W _ _ _ (fun q => s q + s' q) p / _ = _ / _ + _ / _
    rw [h]
    ring

/-- Hitchin's operator is homogeneous on smooth functions. -/
theorem hitchinOperator_smul (a : ℂ) {s : P → ℂ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s) :
    hitchinOperator Ω X Y J J' φ π W ψ k l (a • s) =
      a • hitchinOperator Ω X Y J J' φ π W ψ k l s :=
  funext fun p => by
    have h := secondOrderOperator_smul hF.contMDiff_lift hA
      (fun j p => hitchinDrift Ω X Y J J' φ j (π p)) (fun p => k * ψ (π p)) a hs p
    change -secondOrderOperator W _ _ _ (fun q => a * s q) p / _ = a * (_ / _)
    rw [h]
    ring

end Linear

end IsHamiltonianFrame

end FurtherTheory.Faithful

end
