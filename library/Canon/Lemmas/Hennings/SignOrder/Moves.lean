/-
The sign of the circles of a Heegaard diagram after changes of their order and of their directions.
-/
import Canon.Lemmas.Hennings.SignOrder.Positive
import Canon.Lemmas.Hennings.SignOrder.PairSign
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold3.HeegaardCodeOrder
import Canon.Lemmas.Manifold3.HeegaardTurn
import Canon.Lemmas.Manifold3.SurfaceStructureDiffeomorph
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The sign of the circles after changes of the diagram

The sign of the two families of circles of a Heegaard diagram gets the sign of the permutation when
the circles are numbered otherwise, and it changes when a circle is run backwards. It stays when one
circle is slid over another one of its family, and when the diagram is carried to another manifold.

## Main results

* `AdditionalLemmas.SignOrder.pairSign_rearranged`: other orders and directions.
* `AdditionalLemmas.SignOrder.pairSign_update`: a slide of an upper circle.
* `AdditionalLemmas.SignOrder.pairSign_map_diffeomorph`: a diagram which is carried by a
  diffeomorphism.
-/

open Kuperberg Set HeegaardFloer Manifold3 AdditionalLemmas.Hennings
open FloerAnalysis hiding intersectionMatrix
open scoped Manifold ContDiff Real Matrix

namespace AdditionalLemmas.SignOrder

section Winding

variable {M : Type*} {f : M → Circle} {c c' : Circle → M} {w : ℤ}

/-- The winding number along a closed curve which is run in the direction `σ`. -/
theorem hasWinding_zpow_iff (σ : ℤˣ) :
    HasWinding f (fun z => c (z ^ (σ : ℤ))) w ↔ HasWinding f c (σ * w) := by
  have key : ∀ {c : Circle → M} {w : ℤ}, HasWinding f c w →
      HasWinding f (fun z => c (z ^ (σ : ℤ))) (σ * w) := fun {c w} h => by
    have h1 := hasWinding_comp h ⟨fun z : Circle => z ^ (σ : ℤ), continuous_zpow _⟩
    rwa [Circle.degree_zpow, mul_comm] at h1
  have hσ : (σ : ℤ) * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := key h
    simpa only [← zpow_mul, hσ, zpow_one] using h1
  · have h1 := key h
    rwa [← mul_assoc, hσ, one_mul] at h1

/-- Curves which turn alike still do when both are run in the direction `σ`. -/
theorem TurnAlike.zpow [TopologicalSpace M] {R : Set M} (h : TurnAlike R c c') (σ : ℤˣ) :
    TurnAlike R (fun z => c (z ^ (σ : ℤ))) fun z => c' (z ^ (σ : ℤ)) := fun f w hf => by
  rw [hasWinding_zpow_iff, hasWinding_zpow_iff]
  exact h f _ hf

end Winding

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g c c' : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ} {lower' upper' : Fin g → List (Fin c')}
  {ε' : Fin c' → ℤˣ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A smoothly embedded circle which is run in the direction `σ`. -/
private theorem isSmoothEmbedding_zpow {γ : Circle → M}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ γ) (σ : ℤˣ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ fun u => γ (u ^ (σ : ℤ)) := by
  rcases comp_zpow_unit γ σ with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
  · exact hγ
  · exact hγ.comp_diffeomorph ⟨Equiv.inv Circle, contMDiff_inv _ _, contMDiff_inv _ _⟩

omit [FiniteDimensional ℝ E] in
/-- The circles in another order and with other directions have a code. -/
theorem HasSmoothCode.exists_rearranged (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (p q : Equiv.Perm (Fin g)) (σ τ : Fin g → ℤˣ) :
    ∃ (lower' upper' : Fin g → List (Fin c)) (ε' : Fin c → ℤˣ),
      HasSmoothCode o H₁ H₂ (fun i s => α (p i) (s ^ (σ i : ℤ)))
        (fun j s => β (q j) (s ^ (τ j : ℤ))) lower' upper' ε' := by
  obtain ⟨hS, a, b, ha, hb, hαa, hβb, hc⟩ := h
  obtain ⟨lower', ε', h', -⟩ := (hc.perm p q).turn_lower σ
  obtain ⟨upper', ε'', h'', -⟩ := h'.symm.turn_lower τ
  exact ⟨lower', upper', ε'', hS, _, _, fun i => isSmoothEmbedding_zpow (ha (p i)) (σ i),
    fun j => isSmoothEmbedding_zpow (hb (q j)) (τ j), fun i => (hαa (p i)).zpow (σ i),
    fun j => (hβb (q j)).zpow (τ j), h''.symm⟩

/-- The signs of two pairs of families whose classes differ by regular matrices. -/
theorem pairSign_eq_of_areHomologous {α' β' : Fin g → Circle → M}
    (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (h' : HasSmoothCode o H₁ H₂ α' β' lower' upper' ε') {P Q : Matrix (Fin g) (Fin g) ℝ}
    (hP : ∀ i, AreHomologous (H₁ ∩ H₂) α' α (Pi.single i 1) (P i))
    (hQ : ∀ j, AreHomologous (H₁ ∩ H₂) β' β (Pi.single j 1) (Q j)) {s : ℤˣ}
    (hs : 0 < P.det * Q.det ↔ s = 1) : pairSign o H₁ H₂ α' β' = s * pairSign o H₁ H₂ α β := by
  have h1 := isPositivePair_iff_of_areHomologous h h' hP hQ
  rw [hs, ← pairSign_eq_one_iff, ← pairSign_eq_one_iff] at h1
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or (pairSign o H₁ H₂ α β) with h2 | h2 <;>
    rcases Int.units_eq_one_or (pairSign o H₁ H₂ α' β') with h3 | h3 <;>
    simp_all

/-- The classes of the circles in another order and with other directions. -/
private theorem areHomologous_rearranged {M : Type*} [TopologicalSpace M] {R : Set M}
    (γ : Fin g → Circle → M) (p : Equiv.Perm (Fin g)) (σ : Fin g → ℤˣ) (i : Fin g) :
    AreHomologous R (fun i s => γ (p i) (s ^ (σ i : ℤ))) γ (Pi.single i 1)
      ((Matrix.diagonal (fun i => ((σ i : ℤ) : ℝ)) * p.permMatrix ℝ) i) := fun f a b _ ha hb => by
  have h1 := eq_of_hasWinding (hb (p i)) ((hasWinding_zpow_iff (σ i)).1 (ha i))
  have hσ : ((σ i : ℤ) : ℝ) * (σ i : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have h2 : ∑ j, (Matrix.diagonal (fun i => ((σ i : ℤ) : ℝ)) * p.permMatrix ℝ) i j * (b j : ℝ) =
      σ i * b (p i) := by
    simp [Matrix.diagonal_mul, PEquiv.toMatrix_apply]
  rw [h2, h1, Int.cast_mul, ← mul_assoc, hσ]
  simp [Pi.single_apply]

/-- **The sign of the circles in other orders and directions.** -/
theorem pairSign_rearranged (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (p q : Equiv.Perm (Fin g)) (σ τ : Fin g → ℤˣ) :
    pairSign o H₁ H₂ (fun i s => α (p i) (s ^ (σ i : ℤ))) (fun j s => β (q j) (s ^ (τ j : ℤ))) =
      (p.sign * ∏ i, σ i) * (q.sign * ∏ j, τ j) * pairSign o H₁ H₂ α β := by
  obtain ⟨_, _, _, h'⟩ := h.exists_rearranged p q σ τ
  have hdet : ∀ (p : Equiv.Perm (Fin g)) (σ : Fin g → ℤˣ),
      (Matrix.diagonal (fun i => ((σ i : ℤ) : ℝ)) * p.permMatrix ℝ).det =
        ((p.sign * ∏ i, σ i : ℤˣ) : ℤ) := fun p σ => by
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation, mul_comm]
    push_cast
    rfl
  refine pairSign_eq_of_areHomologous h h' (areHomologous_rearranged α p σ)
    (areHomologous_rearranged β q τ) ?_
  rw [hdet, hdet, ← Int.cast_mul, ← Units.val_mul, Int.cast_pos]
  rcases Int.units_eq_one_or ((p.sign * ∏ i, σ i) * (q.sign * ∏ j, τ j)) with h | h <;> simp [h]

/-- **The sign after a slide.** The class of an upper circle is changed by a multiple of the class
of another upper circle. -/
theorem pairSign_update {γ : Circle → M} {j m : Fin g} (hjm : j ≠ m) (s : ℤ)
    (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (h' : HasSmoothCode o H₁ H₂ α (Function.update β j γ) lower' upper' ε')
    (hγ : ∀ (f : M → Circle) (w w' : ℤ), ContinuousOn f (H₁ ∩ H₂) → HasWinding f (β j) w →
      HasWinding f (β m) w' → HasWinding f γ (w + s * w')) :
    pairSign o H₁ H₂ α (Function.update β j γ) = pairSign o H₁ H₂ α β := by
  have h1 := pairSign_eq_of_areHomologous (s := 1) h h' (areHomologous_self α)
    (Q := Matrix.transvection j m (s : ℝ)) (fun i f a b hf ha hb => ?_) (by
      rw [Matrix.det_one, Matrix.det_transvection_of_ne _ _ hjm]
      simp)
  · rwa [one_mul] at h1
  · have h2 : ∑ k, Matrix.transvection j m (s : ℝ) i k * (b k : ℝ) =
        b i + if i = j then (s : ℝ) * b m else 0 := by
      simp [Matrix.transvection, add_mul, Finset.sum_add_distrib, Matrix.one_apply,
        Matrix.single_apply, eq_comm, ite_and]
    have h3 : ∑ k, (Pi.single i 1 : Fin g → ℝ) k * (a k : ℝ) = a i := by simp [Pi.single_apply]
    rw [h2, h3]
    have h4 := ha i
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self] at h4
      rw [if_pos rfl, eq_of_hasWinding h4 (hγ f _ _ hf (hb i) (hb m))]
      push_cast
      ring
    · rw [Function.update_of_ne hij] at h4
      rw [if_neg hij, add_zero, eq_of_hasWinding h4 (hb i)]

end Order

section Diffeomorph

/-- Winding numbers are carried along with the curves. -/
theorem turnAlike_map_iff {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] (φ : M ≃ₜ M')
    {R : Set M} {c c' : Circle → M} :
    TurnAlike (φ '' R) (fun z => φ (c z)) (fun z => φ (c' z)) ↔ TurnAlike R c c' := by
  constructor
  · intro h f w hf
    have h1 := h (f ∘ φ.symm) w (hf.comp φ.symm.continuous.continuousOn (by
      rintro _ ⟨x, hx, rfl⟩
      rwa [φ.symm_apply_apply]))
    simpa [HasWinding] using h1
  · intro h f w hf
    exact h (f ∘ φ) w (hf.comp φ.continuous.continuousOn (mapsTo_image φ R))

/-- Homology relations are carried along with the curves. -/
theorem areHomologous_map_iff {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    (φ : M ≃ₜ M') {R : Set M} {g : ℕ} {α β : Fin g → Circle → M} {u v : Fin g → ℝ} :
    AreHomologous (φ '' R) (fun i z => φ (α i z)) (fun j z => φ (β j z)) u v ↔
      AreHomologous R α β u v := by
  constructor
  · intro h f a b hf ha hb
    refine h (f ∘ φ.symm) a b (hf.comp φ.symm.continuous.continuousOn (by
      rintro _ ⟨x, hx, rfl⟩
      rwa [φ.symm_apply_apply])) (fun i => ?_) fun j => ?_
    · simpa [HasWinding] using ha i
    · simpa [HasWinding] using hb j
  · intro h f a b hf ha hb
    exact h (f ∘ φ) a b (hf.comp φ.continuous.continuousOn (mapsTo_image φ R)) ha hb

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {g c : ℕ}
  {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}

/-- **The canonical sign-ordering is carried along** by a diffeomorphism which preserves
orientation. -/
theorem isSignOrdered_map_iff {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'} (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hφ : o.Preserves o' φ) :
    IsSignOrdered o' (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z)) (fun j z => φ (β j z)) ↔
      IsSignOrdered o H₁ H₂ α β := by
  have hR : φ '' H₁ ∩ φ '' H₂ = φ.toHomeomorph '' (H₁ ∩ H₂) := (image_inter φ.injective).symm
  have hr : ∀ {u v : Fin g → ℝ}, AreHomologous (φ '' H₁ ∩ φ '' H₂) (fun i z => φ (α i z))
      (fun j z => φ (β j z)) u v ↔ AreHomologous (H₁ ∩ H₂) α β u v := by
    rw [hR]
    exact areHomologous_map_iff φ.toHomeomorph
  constructor
  · rintro ⟨c, lower, upper, ε, K, U, V, h, hUV, hK, hd⟩
    have h' := h.map_diffeomorph φ.symm hφ.diffeomorph_symm
    simp only [image_image, Diffeomorph.symm_apply_apply, image_id'] at h'
    exact ⟨c, lower, upper, ε, K, U, V, h', hUV, fun i hi => hr.1 (hK i hi), hd⟩
  · rintro ⟨c, lower, upper, ε, K, U, V, h, hUV, hK, hd⟩
    exact ⟨c, lower, upper, ε, K, U, V, h.map_diffeomorph φ hφ, hUV, fun i hi => hr.2 (hK i hi), hd⟩

variable {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {o' : Manifold.Orientation I M'}

/-- The code of a smooth diagram is carried along by a diffeomorphism which preserves
orientation. -/
theorem HasSmoothCode.map_diffeomorph (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (φ : M ≃ₘ^∞⟮I, I⟯ M') (hφ : o.Preserves o' φ) :
    HasSmoothCode o' (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z)) (fun j z => φ (β j z)) lower upper
      ε := by
  obtain ⟨⟨S, _, _, _, ι, hι⟩, a, b, ha, hb, hαa, hβb, hc⟩ := h
  have hR : φ '' H₁ ∩ φ '' H₂ = φ.toHomeomorph '' (H₁ ∩ H₂) := (image_inter φ.injective).symm
  refine ⟨⟨S, inferInstance, inferInstance, inferInstance, _,
    FloerAnalysis.isSurfaceComplexStructure_map hι φ hφ⟩, _, _, fun i => (ha i).diffeomorph_comp φ,
    fun j => (hb j).diffeomorph_comp φ, fun i => ?_, fun j => ?_, hc.map_diffeomorph φ hφ⟩
  · rw [hR]
    exact (turnAlike_map_iff φ.toHomeomorph).2 (hαa i)
  · rw [hR]
    exact (turnAlike_map_iff φ.toHomeomorph).2 (hβb j)

/-- **The sign of two families of curves is carried along** by a diffeomorphism which preserves
orientation. -/
theorem pairSign_map_diffeomorph (φ : M ≃ₘ^∞⟮I, I⟯ M') (hφ : o.Preserves o' φ) :
    pairSign o' (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z)) (fun j z => φ (β j z)) =
      pairSign o H₁ H₂ α β := by
  have hR : φ '' H₁ ∩ φ '' H₂ = φ.toHomeomorph '' (H₁ ∩ H₂) := (image_inter φ.injective).symm
  have hr : relations (φ '' H₁ ∩ φ '' H₂) (fun i z => φ (α i z)) (fun j z => φ (β j z)) =
      relations (H₁ ∩ H₂) α β := by
    rw [hR]
    exact Set.ext fun p => areHomologous_map_iff φ.toHomeomorph
  refine pairSign_eq_of_iff ?_
  rw [IsPositivePair, IsPositivePair, hr]
  refine exists_congr fun c => exists_congr fun lower => exists_congr fun upper =>
    exists_congr fun ε => and_congr_left fun _ => ⟨fun h => ?_, fun h => h.map_diffeomorph φ hφ⟩
  have h' := h.map_diffeomorph φ.symm hφ.diffeomorph_symm
  simpa only [image_image, Diffeomorph.symm_apply_apply, image_id'] using h'

end Diffeomorph

end AdditionalLemmas.SignOrder
