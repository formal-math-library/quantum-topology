/-
Tubes in a piece with a product structure are parts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TubeTime
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Excision
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LineHalf

/-!
# Tubes in a neck

A product of the line and a slice which runs along the neck of a piece is a part of it.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isPart_comp_symm`: maps of the tube to the piece.
* `FurtherProofs.PropertyP.IsProductPart.isPart_time`: tubes in a neck with another time.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N E' H' ι : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ}

omit [IsManifold J ∞ N] in
/-- **Tubes in a piece** are a part if their frame is that of the piece up to the length in the
direction of the time. -/
theorem IsProductPart.isPart_comp_symm {G : Type} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
    {X R : Piece G q} {τ : R → ℝ} {k : OpenPartialHomeomorph (ℝ × N) R}
    (h : IsProductPart G f R.frame univ τ A k) {Φ : ℝ × N → X}
    (hΦ : IsCylinderMap (𝓡 4) J G univ Φ) {δ : ℝ × N → ℝ} (hδ : ∀ p, 0 < δ p)
    (hδΦ : ∀ p i, mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p) =
      (Fin.cons (δ p) fun _ => 1 : Fin 4 → ℝ) i • ∑ l, A p.2 i l • X.frame l (Φ p)) :
    Piece.IsPart (fun x : R => Φ (k.symm x)) ∧ ∀ x : R, δ (k.symm x) = 1 → ∀ i,
      mfderiv (𝓡 4) (𝓡 4) (fun x : R => Φ (k.symm x)) x (R.frame i x) =
        X.frame i (Φ (k.symm x)) := by
  let K := 𝓘(ℝ, ℝ).prod J
  have hk : ∀ p, k.symm (k p) = p := fun p => k.left_inv (h.mem_source (mem_univ _))
  have hks : ∀ x, ∃ p, k p = x := fun x => ⟨_, k.right_inv (h.target_eq.superset (mem_univ _))⟩
  have hk' : ContMDiff (𝓡 4) K ∞ k.symm := by
    have h3 := h.contMDiffOn_symm
    rwa [show k.target = univ from h.target_eq.trans (eq_univ_of_forall fun x => mem_univ _),
      contMDiffOn_univ] at h3
  have hΦs : ContMDiff K (𝓡 4) ∞ Φ := contMDiffOn_univ.1 (hΦ.contMDiffOn.mono fun _ _ => trivial)
  have h3 : ∀ (p : ℝ × N) i, mfderiv (𝓡 4) (𝓡 4) (Φ ∘ k.symm) (k p) (R.frame i (k p)) =
      ∑ l, (∑ m, A p.2 m i * (Fin.cons (δ p) fun _ => 1 : Fin 4 → ℝ) m * A p.2 m l) •
        X.frame l (Φ p) := fun p i => by
    have h3 : (Φ ∘ k.symm) ∘ k = Φ := funext fun p => congrArg Φ (hk p)
    have h4 := mfderiv_comp_apply p (((hΦs.comp hk') (k p)).mdifferentiableAt (by simp))
      ((h.contMDiffAt (mem_univ p.1)).mdifferentiableAt (by simp)) (turnedFrame f A i p)
    rw [h.mfderiv_turnedFrame (mem_univ _)] at h4
    have h5 : mfderiv K (𝓡 4) Φ p (turnedFrame f A i p) = ∑ m, A p.2 m i •
        (Fin.cons (δ p) fun _ => 1 : Fin 4 → ℝ) m • ∑ l, A p.2 m l • X.frame l (Φ p) := by
      rw [turnedFrame, map_sum]
      exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg _ (hδΦ p m))
    refine h4.symm.trans ?_
    rw [h3]
    refine h5.trans ?_
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul, ← mul_assoc]
    exact Finset.sum_comm
  refine ⟨⟨fun x y hxy => ?_, hΦs.comp hk', fun g x => ?_, fun x => ?_⟩, fun x hx i => ?_⟩
  · obtain ⟨p, rfl⟩ := hks x
    obtain ⟨p', rfl⟩ := hks y
    have h4 : Φ p = Φ p' := by simpa only [hk] using hxy
    rw [hΦ.injOn (mem_univ p.1) (mem_univ p'.1) h4]
  · obtain ⟨p, rfl⟩ := hks x
    rw [← h.smul g p.1 p.2 (mem_univ _), hk, hk]
    exact hΦ.smul g p.1 p.2 (mem_univ _)
  · obtain ⟨p, rfl⟩ := hks x
    refine ⟨(A p.2)ᵀ * Matrix.diagonal (Fin.cons (δ p) fun _ => 1) * A p.2, ?_,
      fun i => (h3 p i).trans ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem _)).2, Matrix.det_diagonal,
        Fin.prod_univ_succ]
      simpa using hδ p
    · rw [hk]
      refine Finset.sum_congr rfl fun l _ => congrArg (· • X.frame l (Φ p)) ?_
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun m _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  · obtain ⟨p, rfl⟩ := hks x
    rw [hk] at hx
    refine (h3 p i).trans ?_
    have h4 : (Fin.cons (δ p) fun _ => 1 : Fin 4 → ℝ) = fun _ => 1 := by
      rw [hx]
      exact funext fun m => Fin.cases rfl (fun _ => rfl) m
    simp only [h4, mul_one, sum_column_mul_column (h.turn_mem _), ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hk]

omit [IsManifold J ∞ N] in
/-- **A tube in a product part** with another time is a part. -/
theorem IsProductPart.isPart_time {G : Type} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
    {X R : Piece G q} {S : Set ℝ} {σ : X → ℝ}
    {j : OpenPartialHomeomorph (ℝ × N) X} {τ : R → ℝ} {k : OpenPartialHomeomorph (ℝ × N) R}
    (h : IsProductPart G f X.frame S σ A j) (h' : IsProductPart G f R.frame univ τ A k)
    (hS : IsOpen S) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < deriv θ t)
    (hθS : ∀ t, θ t ∈ S) :
    Piece.IsPart (fun x : R => j (θ (k.symm x).1, (k.symm x).2)) ∧ ∀ x : R, deriv θ (τ x) = 1 →
      ∀ i, mfderiv (𝓡 4) (𝓡 4) (fun x : R => j (θ (k.symm x).1, (k.symm x).2)) x (R.frame i x) =
        X.frame i (j (θ (k.symm x).1, (k.symm x).2)) := by
  have hΦ : IsCylinderMap (𝓡 4) J G univ fun p : ℝ × N => j (θ p.1, p.2) :=
    (h.isCylinderMap.comp_time hS hθ (fun t => (hθ' t).ne')
      (strictMono_of_deriv_pos hθ').injective).mono fun t _ => hθS t
  have h2 := h'.isPart_comp_symm (X := X) hΦ (δ := fun p => deriv θ p.1) (fun p => hθ' _)
    fun p i => by
      refine (mfderiv_comp_time (hθ.differentiable (by simp) p.1).hasDerivAt
        ((h.contMDiffAt (p := (_, p.2)) (hθS p.1)).mdifferentiableAt (by simp)) _).trans ?_
      rw [← h.mfderiv_eq (_, p.2) i (hθS p.1)]
      refine Eq.trans (congrArg _ ?_) (map_smul _ _ _)
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Prod.ext (mul_comm _ _) (smul_zero _).symm
      · exact Prod.ext ((zero_mul _).trans (mul_zero _).symm) (one_smul ℝ (f i p.2 : E')).symm
  refine ⟨h2.1, fun x hx => h2.2 x ?_⟩
  have h3 := h'.height (k.symm x) (mem_univ _)
  rw [k.right_inv (h'.target_eq.superset (mem_univ _))] at h3
  exact h3 ▸ hx

end FurtherProofs.PropertyP
