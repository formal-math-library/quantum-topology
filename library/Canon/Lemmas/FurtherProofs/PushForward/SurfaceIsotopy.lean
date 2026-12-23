/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.SurfacePoint

/-!
# Tubular embeddings of a surface are isotopic

Two tubular embeddings of the flat connections of a surface are joined by such embeddings after a
squeeze of the normal space.

## Main results

* `KTheory.ConjugationTwisting.exists_surfaceIsotopy`: the isotopy.
-/

noncomputable section

open Topology Module Set NormedSpace QuantisationTheory.SurfaceCorrespondence
open scoped Matrix.Norms.L2Operator

namespace KTheory

section segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {δ ε t : ℝ} {φ φ' : E → E}

/-- The segment between two maps, after a squeeze. -/
def squeezedSegment (δ : ℝ) (φ φ' : E → E) (t : ℝ) (v : E) : E :=
  (1 - t) • φ (squeeze δ v) + t • φ' (squeeze δ v)

/-- The segment is continuous. -/
theorem continuous_squeezedSegment (hc : Continuous φ) (hc' : Continuous φ') :
    Continuous fun q : E × ℝ => squeezedSegment δ φ φ' q.2 q.1 :=
  ((continuous_const.sub continuous_snd).smul
    (hc.comp (continuous_squeeze.comp continuous_fst))).add
      (continuous_snd.smul (hc'.comp (continuous_squeeze.comp continuous_fst)))

/-- The segment between radial maps consists of injective maps. -/
theorem injective_squeezedSegment (hδ : 0 < δ) (hφ : IsRadial φ) (hc : Continuous φ)
    (hi : Function.Injective φ) (hφ' : IsRadial φ') (hc' : Continuous φ')
    (hi' : Function.Injective φ') (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (squeezedSegment δ φ φ' t) :=
  (hφ.injective_comb hc hi hφ' hc' hi' ht).comp (injective_squeeze hδ)

/-- The origin does not move. -/
theorem squeezedSegment_zero (hφ : IsRadial φ) (hφ' : IsRadial φ') :
    squeezedSegment δ φ φ' t 0 = 0 := by
  simp [squeezedSegment, squeeze, hφ.map_zero, hφ'.map_zero]

/-- After a small squeeze the values are small. -/
theorem exists_norm_squeezedSegment_lt (hφ : IsRadial φ) (hc : Continuous φ) (hφ' : IsRadial φ')
    (hc' : Continuous φ') (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : E,
      ‖squeezedSegment δ φ φ' t v‖ < ε := by
  have h : ∀ {ψ : E → E}, IsRadial ψ → Continuous ψ → ∀ᶠ v in 𝓝 (0 : E), ψ v ∈ Metric.ball 0 ε :=
    fun hψ hψc => hψc.continuousAt.eventually (by
      rw [hψ.map_zero]
      exact Metric.ball_mem_nhds 0 hε)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h hφ hc).and (h hφ' hc'))
  refine ⟨δ₀, hδ₀, fun δ hδ hle t ht v => mem_ball_zero_iff.1 ?_⟩
  obtain ⟨h1, h2⟩ := hball _ (mem_ball_zero_iff.2 ((norm_squeeze_lt hδ v).trans_le hle))
  exact convex_ball 0 ε h1 h2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- The segment begins at the first map after the squeeze. -/
theorem squeezedSegment_left (v : E) :
    squeezedSegment δ φ φ' 0 v = φ ((1 - (1 : ℝ)) • v + (1 : ℝ) • squeeze δ v) := by
  simp [squeezedSegment]

/-- The segment ends at the second map after the squeeze. -/
theorem squeezedSegment_right (v : E) :
    squeezedSegment δ φ φ' 1 v = φ' ((1 - (1 : ℝ)) • v + (1 : ℝ) • squeeze δ v) := by
  simp [squeezedSegment]

end segment

namespace ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ}

/-- The gauge action on the source of a tubular embedding, found at once. -/
local instance : SMul (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d) :=
  inferInstance

set_option synthInstance.maxHeartbeats 100000 in
/-- The gauge action on the target of a tubular embedding, found at once. -/
local instance : SMul (Fin (m + 1) → G) (CirclePower G d (m + 1) × TargetNormal G g p m d) :=
  inferInstance

set_option synthInstance.maxHeartbeats 100000 in
/-- The gauge action on the normal space, found at once. -/
local instance : SMul (Fin (m + 1) → G) (SourceNormal G g p m d) :=
  inferInstance

/-- The gauge action on the points of tubular embeddings. -/
theorem surfacePoint_smul {π : MatrixConj G → AdjointSpace G}
    (hπ : ∀ (u : G) A, π (u • A) = u • π A) (W : SurfaceSlot g p m → MatrixConj G) (w : G)
    (u : Fin (m + 1) → G) (y : SuspendedConnection G g p m d × SourceNormal G g p m d) :
    surfacePoint π (fun s => u 0 • W s) (u 0 * w * (u 0)⁻¹) (u • y) =
      u • surfacePoint π W w y := by
  refine Prod.ext (funext fun i => Prod.ext ?_ rfl)
    (Prod.ext (funext fun s => ?_) (Prod.ext (funext fun s => hπ _ _) (funext fun s => ?_)))
  · induction i using Fin.cases with
    | zero =>
      change (u • y.1.1).headHolonomy * (u 0 * w * (u 0)⁻¹) =
        u 0 * (y.1.1.headHolonomy * w) * (u 0)⁻¹
      rw [SurfaceConnection.headHolonomy_smul]
      group
    | succ k => rfl
  · change (1 + ((u 0 • W s).out - (π (u 0 • W s)).out.out)) *
        toMatrix G (u 0 * y.1.1.transport s * (u (slotEnd s))⁻¹) =
      toMatrix G (u 0) * ((1 + ((W s).out - (π (W s)).out.out)) * toMatrix G (y.1.1.transport s)) *
        star (toMatrix G (u (slotEnd s)))
    have e : (u 0 • W s).out - (π (u 0 • W s)).out.out =
        toMatrix G (u 0) * ((W s).out - (π (W s)).out.out) * star (toMatrix G (u 0)) := by
      rw [hπ, mul_sub, sub_mul]
      rfl
    rw [e, toMatrix_mul, toMatrix_mul, toMatrix_inv]
    simp only [mul_add, add_mul, one_mul, mul_assoc]
    congr 1
    rw [← mul_assoc (star (toMatrix G (u 0))), star_toMatrix_mul, one_mul]
  · rcases s with h | i | k <;> rfl

/-- The points depend continuously on all data. -/
theorem continuous_surfacePoint {T : Type*} [TopologicalSpace T]
    {π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G} {r : T → ℝ} (hr : Continuous r)
    {W : T → SurfaceSlot g p m → Matrix n n ℂ} (hW : ∀ s, Continuous fun t => W t s) {w : T → G}
    (hw : Continuous w) {y : T → SuspendedConnection G g p m d × SourceNormal G g p m d}
    (hy : Continuous y) :
    Continuous fun t => surfacePoint (fun A => (1 - r t) • π A + r t • π' A)
      (fun s => MatrixConj.mk (W t s)) (w t) (y t) := by
  have hx : ∀ s, Continuous fun t => (y t).1.1.transport s := fun s => (continuous_apply s).comp
    (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp hy)))
  have he : ∀ i, Continuous fun t => (y t).2.out.2.2.out i := fun i => (continuous_apply i).comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hy)))
  have hp : ∀ s, Continuous fun t =>
      (1 - r t) • π (MatrixConj.mk (W t s)) + r t • π' (MatrixConj.mk (W t s)) := fun s =>
    continuous_induced_rng.2 (show Continuous fun t =>
        (1 - r t) • projectionMatrix π (W t s) + r t • projectionMatrix π' (W t s) from
      ((continuous_const.sub hr).smul
        ((projectionMatrix π).continuous_of_finiteDimensional.comp (hW s))).add
      (hr.smul ((projectionMatrix π').continuous_of_finiteDimensional.comp (hW s))))
  refine (continuous_pi fun i => Continuous.prodMk ?_ (he _)).prodMk
    ((continuous_pi fun s => ?_).prodMk ((continuous_pi hp).prodMk (continuous_pi fun s => ?_)))
  · induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact (SurfaceConnection.continuous_headHolonomy.comp
        (continuous_fst.comp (continuous_fst.comp hy))).mul hw
    | succ k =>
      simp only [Fin.cons_succ]
      exact (continuous_apply k).comp
        (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp hy)))
  · exact (continuous_const.add ((hW s).sub (continuous_out_out.comp (hp s)))).mul
      (continuous_toMatrix.comp (hx s))
  · rcases s with h | i | k
    exacts [he _, (continuous_apply i).comp
      (continuous_snd.comp (continuous_fst.comp hy)), he _]

/-- **The points determine all data** if the matrices are small. -/
theorem eq_of_surfacePoint_eq {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    (hπ₁ : ∀ A : AdjointSpace G, π A.out = A) (hπ₂ : ∀ (u : G) A, π (u • A) = u • π A) {C ε : ℝ}
    (hπC : ∀ A, ‖projectionMatrix π A‖ ≤ C * ‖A‖)
    (htube : ∀ P : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ,
      (∀ A ∈ lieSubmodule G, P A = A) → (∀ A, ‖P A‖ ≤ C * ‖A‖) →
      ∀ (g g' : G) (D D' : Matrix n n ℂ), P D = 0 → P D' = 0 → ‖D‖ < ε → ‖D'‖ < ε →
        toMatrix G g * (1 + D) = toMatrix G g' * (1 + D') → g = g' ∧ D = D')
    {W W' : SurfaceSlot g p m → MatrixConj G} (hW : ∀ s, (1 + C) * ‖(W s).out‖ < ε)
    (hW' : ∀ s, (1 + C) * ‖(W' s).out‖ < ε) {w w' : G}
    {y y' : SuspendedConnection G g p m d × SourceNormal G g p m d}
    (h : surfacePoint π W w y = surfacePoint π W' w' y') :
    y.1 = y'.1 ∧ W = W' ∧ w = w' ∧ y.2.out.2.2 = y'.2.out.2.2 := by
  have hsmall : ∀ (x : G) (A : MatrixConj G), (1 + C) * ‖A.out‖ < ε →
      ‖(x⁻¹ • (A - (π A).out)).out‖ < ε := fun x A hA => by
    rw [norm_smul_out]
    refine lt_of_le_of_lt ((norm_sub_le A.out (π A).out.out).trans
      ((add_le_add le_rfl (hπC A.out)).trans (le_of_eq ?_))) hA
    ring
  have hker : ∀ (x : G) (A : MatrixConj G),
      projectionMatrix π (x⁻¹ • (A - (π A).out)).out = 0 := fun x A => by
    have h0 : π (A - (π A).out) = 0 := by rw [map_sub, hπ₁, sub_self]
    change (π (x⁻¹ • (A - (π A).out))).out.out = 0
    rw [hπ₂, h0]
    change toMatrix G x⁻¹ * (0 : Matrix n n ℂ) * star (toMatrix G x⁻¹) = 0
    rw [mul_zero, zero_mul]
  have hmove : ∀ (x : G) (A : MatrixConj G),
      toMatrix G x * (1 + (x⁻¹ • A).out) = (1 + A.out) * toMatrix G x := fun x A => by
    change toMatrix G x * (1 + toMatrix G x⁻¹ * A.out * star (toMatrix G x⁻¹)) = _
    rw [toMatrix_inv, star_star, mul_add, mul_one, add_mul, one_mul, ← mul_assoc, ← mul_assoc,
      toMatrix_mul_star, one_mul]
  obtain ⟨hfst, hM, hL, hE⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨congrArg Prod.fst h, congrArg (fun q => q.2.1) h, congrArg (fun q => q.2.2.out.1) h,
      congrArg (fun q => q.2.2.out.2) h⟩
  have hslot : ∀ s, y.1.1.transport s = y'.1.1.transport s ∧ W s = W' s := fun s => by
    have hs : (1 + (W s - (π (W s)).out).out) * toMatrix G (y.1.1.transport s) =
        (1 + (W' s - (π (W' s)).out).out) * toMatrix G (y'.1.1.transport s) := congrFun hM s
    rw [← hmove, ← hmove] at hs
    obtain ⟨hx, hD⟩ := htube (projectionMatrix π)
      (fun A hA => congrArg (fun X : AdjointSpace G => X.out.out) (hπ₁ ⟨A, hA⟩)) hπC _ _ _ _
      (hker _ _) (hker _ _) (hsmall _ _ (hW s)) (hsmall _ _ (hW' s)) hs
    rw [← hx] at hD
    have hD' : W s - (π (W s)).out = W' s - (π (W' s)).out :=
      (MulAction.injective (α := G) (β := MatrixConj G) _ hD : _)
    have hl : π (W s) = π (W' s) := congrFun hL s
    rw [hl, sub_left_inj] at hD'
    exact ⟨hx, hD'⟩
  have hconn : y.1.1 = y'.1.1 := Prod.ext (funext fun s => (hslot s).1)
    (funext fun k => congrArg Prod.fst (congrFun hfst k.succ))
  refine ⟨Prod.ext hconn (funext fun i => congrFun hE (.inr (.inl i))),
    funext fun s => (hslot s).2, ?_, funext fun i => ?_⟩
  · have h' := congrArg Prod.fst (congrFun hfst 0)
    simp only [surfacePoint, Fin.cons_zero] at h'
    rw [hconn] at h'
    exact mul_left_cancel h'
  · rcases i with i | i | i
    exacts [congrFun hE (.inl i), congrArg Prod.snd (congrFun hfst i), congrFun hE (.inr (.inr i))]

variable (g p m d) in
/-- A normal vector for each number, on the way from the identity to a squeeze. -/
def normalSqueeze (ε t : ℝ) (v : SourceNormal G g p m d) : SourceNormal G g p m d :=
  Along.mk _ (fun s => MatrixConj.mk ((1 - t) • (v.out.1 s).out + t • squeeze ε (v.out.1 s).out),
    adjointPoint ((1 - t) • liePoint v.out.2.1 + t • squeeze ε (liePoint v.out.2.1)), v.out.2.2)

/-- **The squeeze of the normal space is isotopic to the identity.** -/
theorem exists_normalSqueeze {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Icc (0 : ℝ) 1 → EquivariantMap (Fin (m + 1) → G) (SourceNormal G g p m d)
        (SourceNormal G g p m d),
      IsOpenEmbedding (fun q : SourceNormal G g p m d × Icc (0 : ℝ) 1 => ((s q.2).1 q.1, q.2)) ∧
      ∀ t v, (s t).1 v = normalSqueeze g p m d ε t v := by
  have hc : Continuous fun q : SourceNormal G g p m d × ℝ => normalSqueeze g p m d ε q.2 q.1 := by
    have hA : ∀ s, Continuous fun q : SourceNormal G g p m d × ℝ => (q.1.out.1 s).out := fun s =>
      (continuous_apply s).comp (continuous_fst.comp continuous_fst)
    have hB : Continuous fun q : SourceNormal G g p m d × ℝ => liePoint q.1.out.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    exact (continuous_pi fun s => ((continuous_const.sub continuous_snd).smul (hA s)).add
      (continuous_snd.smul (continuous_squeeze.comp (hA s)))).prodMk
      ((((continuous_const.sub continuous_snd).smul hB).add
        (continuous_snd.smul (continuous_squeeze.comp hB))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have he : ∀ (t : ℝ) (u : Fin (m + 1) → G) (v : SourceNormal G g p m d),
      normalSqueeze g p m d ε t (u • v) = u • normalSqueeze g p m d ε t v := fun t u v => by
    refine Prod.ext (funext fun s => ?_) (Prod.ext ?_ rfl)
    · exact (congrArg (fun A : MatrixConj G => MatrixConj.mk ((1 - t) • (u 0 • v.out.1 s).out +
        t • A.out)) (squeeze_smul ε (u 0) (v.out.1 s))).trans (comb_smul t (u 0) _ _)
    · exact (congrArg (fun B : AdjointSpace G => (1 - t) • (u 0 • v.out.2.1) + t • B)
        (adjointPoint_squeeze_smul ε (u 0) v.out.2.1)).trans (comb_smul_adjoint t (u 0) _ _)
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (normalSqueeze (G := G) g p m d ε t) :=
      fun t ht v v' h => by
    refine Prod.ext (funext fun s => ?_) (Prod.ext ?_ ?_)
    · exact injective_comb_squeeze (E := Matrix n n ℂ) hε ht
        (congrArg (fun w : SourceNormal G g p m d => (w.out.1 s).out) h)
    · exact injective_comb_squeeze (E := lieSubmodule G) hε ht
        (congrArg (fun w : SourceNormal G g p m d => liePoint w.out.2.1) h)
    · exact (congrArg (fun w : SourceNormal G g p m d => w.out.2.2) h :)
  have hM : HasModel (SourceNormal G g p m d) ((SurfaceSlot g p m → Matrix n n ℂ) ×
      lieSubmodule G × ((Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d))) :=
    HasModel.of_homeomorph (Homeomorph.refl _)
  have : FiniteDimensional ℝ (lieSubmodule G) := inferInstance
  have : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstance
  exact ⟨fun t => ⟨⟨normalSqueeze g p m d ε t, hc.comp (continuous_id.prodMk continuous_const)⟩,
    he t⟩, (isOpenEmbedding_family hM hM rfl _ hc hi).1, fun _ _ => rfl⟩

variable [CompactSpace G]

set_option synthInstance.maxHeartbeats 100000 in
/-- **Continuous families of injective maps from the source to the target of tubular embeddings**
are open embeddings, as families and at every time. -/
theorem isOpenEmbedding_surfaceFamily
    {k : ℝ → SuspendedConnection G g p m d × SourceNormal G g p m d →
      CirclePower G d (m + 1) × TargetNormal G g p m d}
    (hc : Continuous fun q : (SuspendedConnection G g p m d × SourceNormal G g p m d) × ℝ =>
      k q.2 q.1) (hi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (k t)) :
    IsOpenEmbedding (fun q : (SuspendedConnection G g p m d × SourceNormal G g p m d) ×
      Icc (0 : ℝ) 1 => (k q.2 q.1, q.2)) ∧ ∀ t : Icc (0 : ℝ) 1, IsOpenEmbedding (k t) := by
  have hS : HasModel (SuspendedConnection G g p m d × SourceNormal G g p m d)
      ((((SurfaceSlot g p m → lieSubmodule G) × (Fin m → lieSubmodule G)) ×
          (Fin p → EuclideanSpace ℝ (Fin d))) ×
        ((SurfaceSlot g p m → Matrix n n ℂ) × lieSubmodule G ×
          ((Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d)))) :=
    (((hasModel_pi hasModel_conjugation).prod (hasModel_pi hasModel_conjugation)).prod
      (HasModel.of_homeomorph (Homeomorph.refl _))).prod
        (HasModel.of_homeomorph (Homeomorph.refl _))
  have hT : HasModel (CirclePower G d (m + 1) × TargetNormal G g p m d)
      ((Fin (m + 1) → lieSubmodule G × EuclideanSpace ℝ (Fin d)) ×
        ((SurfaceSlot g p m → Matrix n n ℂ) × (SurfaceSlot g p m → lieSubmodule G) ×
          (SurfaceSlot g p m → EuclideanSpace ℝ (Fin d)))) :=
    (hasModel_pi (hasModel_suspended d)).prod (HasModel.of_homeomorph (Homeomorph.refl _))
  have hL : FiniteDimensional ℝ (lieSubmodule G) := inferInstance
  have hM : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstance
  have hLd : FiniteDimensional ℝ (lieSubmodule G × EuclideanSpace ℝ (Fin d)) := inferInstance
  have hS1 : FiniteDimensional ℝ (((SurfaceSlot g p m → lieSubmodule G) ×
      (Fin m → lieSubmodule G)) × (Fin p → EuclideanSpace ℝ (Fin d))) := inferInstance
  have hS2 : FiniteDimensional ℝ ((SurfaceSlot g p m → Matrix n n ℂ) × lieSubmodule G ×
      ((Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d))) := inferInstance
  refine isOpenEmbedding_family hS hT ?_ k hc hi
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, finrank_euclideanSpace_fin,
    Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul]
  ring

variable {π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G} {δ t : ℝ}
  {Φ Φ' : Matrix n n ℂ → Matrix n n ℂ} {φ φ' : lieSubmodule G → lieSubmodule G}

/-- The points on the way from one tubular embedding to another, after a squeeze. -/
def surfaceSegment (π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G) (Φ Φ' : Matrix n n ℂ → Matrix n n ℂ)
    (φ φ' : lieSubmodule G → lieSubmodule G) (δ t : ℝ)
    (y : SuspendedConnection G g p m d × SourceNormal G g p m d) :
    CirclePower G d (m + 1) × TargetNormal G g p m d :=
  surfacePoint (fun A => (1 - t) • π A + t • π' A)
    (fun s => MatrixConj.mk (squeezedSegment δ Φ Φ' t (y.2.out.1 s).out))
    (expGroup (squeezedSegment δ φ φ' t (liePoint y.2.out.2.1))) y

omit [CompactSpace G] in
/-- The matrices depend continuously on all data. -/
theorem IsRadialPair.continuous_segment_left (h : IsRadialPair G Φ φ) (h' : IsRadialPair G Φ' φ')
    {T : Type*} [TopologicalSpace T] {A : T → Matrix n n ℂ} {r : T → ℝ} (hA : Continuous A)
    (hr : Continuous r) : Continuous fun q => squeezedSegment δ Φ Φ' (r q) (A q) :=
  (continuous_squeezedSegment h.continuous_left h'.continuous_left).comp (hA.prodMk hr)

omit [CompactSpace G] in
/-- The vectors of the Lie algebra depend continuously on all data. -/
theorem IsRadialPair.continuous_segment_right (h : IsRadialPair G Φ φ) (h' : IsRadialPair G Φ' φ')
    {T : Type*} [TopologicalSpace T] {B : T → lieSubmodule G} {r : T → ℝ} (hB : Continuous B)
    (hr : Continuous r) : Continuous fun q => squeezedSegment δ φ φ' (r q) (B q) :=
  (continuous_squeezedSegment h.continuous_right h'.continuous_right).comp (hB.prodMk hr)

/-- The points depend continuously on all data. -/
theorem continuous_surfaceSegment (h : IsRadialPair G Φ φ) (h' : IsRadialPair G Φ' φ') :
    Continuous fun q : (SuspendedConnection G g p m d × SourceNormal G g p m d) × ℝ =>
      surfaceSegment π π' Φ Φ' φ φ' δ q.2 q.1 := by
  have hA : ∀ s, Continuous fun q : (SuspendedConnection G g p m d × SourceNormal G g p m d) × ℝ =>
      ((q.1.2.out.1 s).out : Matrix n n ℂ) := fun s =>
    (continuous_apply s).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have hB : Continuous fun q : (SuspendedConnection G g p m d × SourceNormal G g p m d) × ℝ =>
      liePoint q.1.2.out.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  exact continuous_surfacePoint (r := Prod.snd) (y := Prod.fst)
    (T := (SuspendedConnection G g p m d × SourceNormal G g p m d) × ℝ)
    (W := fun q s => squeezedSegment δ Φ Φ' q.2 (q.1.2.out.1 s).out)
    (w := fun q => expGroup (squeezedSegment δ φ φ' q.2 (liePoint q.1.2.out.2.1)))
    continuous_snd (fun s => h.continuous_segment_left h' (hA s) continuous_snd)
    (continuous_expGroup.comp (h.continuous_segment_right h' hB continuous_snd)) continuous_fst

omit [CompactSpace G] in
/-- The group acts on the matrices. -/
theorem IsRadialPair.segment_left_smul (h : IsRadialPair G Φ φ) (h' : IsRadialPair G Φ' φ') (u : G)
    (A : MatrixConj G) : (MatrixConj.mk (squeezedSegment δ Φ Φ' t (u • A).out) : MatrixConj G) =
      u • MatrixConj.mk (squeezedSegment δ Φ Φ' t A.out) := by
  have h1 : ∀ {ψ : Matrix n n ℂ → Matrix n n ℂ}, (∀ (u : G) (A : MatrixConj G),
      (MatrixConj.mk (ψ (u • A).out) : MatrixConj G) = u • MatrixConj.mk (ψ A.out)) →
      (MatrixConj.mk (ψ (squeeze δ (u • A).out)) : MatrixConj G) =
        u • MatrixConj.mk (ψ (squeeze δ A.out)) := fun {ψ} hψ =>
    (congrArg (fun B : MatrixConj G => MatrixConj.mk (ψ B.out)) (squeeze_smul δ u A)).trans
      (hψ u (MatrixConj.mk (squeeze δ A.out)))
  exact (congrArg₂ (fun X Y : MatrixConj G => MatrixConj.mk ((1 - t) • X.out + t • Y.out))
    (h1 h.smul_left) (h1 h'.smul_left)).trans (comb_smul t u _ _)

/-- The group acts on the elements for the first holonomy. -/
theorem IsRadialPair.expGroup_segment_smul (h : IsRadialPair G Φ φ) (h' : IsRadialPair G Φ' φ')
    (u : G) (B : AdjointSpace G) : expGroup (squeezedSegment δ φ φ' t (liePoint (u • B))) =
      u * expGroup (squeezedSegment δ φ φ' t (liePoint B)) * u⁻¹ := by
  have h1 : ∀ {ψ : lieSubmodule G → lieSubmodule G}, (∀ (u : G) (B : AdjointSpace G),
      adjointPoint (ψ (liePoint (u • B))) = u • adjointPoint (ψ (liePoint B))) →
      adjointPoint (ψ (squeeze δ (liePoint (u • B)))) =
        u • adjointPoint (ψ (squeeze δ (liePoint B))) := fun {ψ} hψ =>
    (congrArg (fun X : AdjointSpace G => adjointPoint (ψ (liePoint X)))
      (adjointPoint_squeeze_smul δ u B)).trans (hψ u (adjointPoint (squeeze δ (liePoint B))))
  have h2 : adjointPoint (squeezedSegment δ φ φ' t (liePoint (u • B))) =
      u • adjointPoint (squeezedSegment δ φ φ' t (liePoint B)) :=
    (congrArg₂ (fun X Y : AdjointSpace G => (1 - t) • X + t • Y)
      (h1 h.smul_right) (h1 h'.smul_right)).trans (comb_smul_adjoint t u _ _)
  exact (congrArg (fun X : AdjointSpace G => expGroup (liePoint X)) h2).trans
    (mk_expGroup_smul u (adjointPoint (squeezedSegment δ φ φ' t (liePoint B))))

/-- The gauge action on the points. -/
theorem surfaceSegment_smul (hπ : ∀ (u : G) A, π (u • A) = u • π A)
    (hπ' : ∀ (u : G) A, π' (u • A) = u • π' A) (h : IsRadialPair G Φ φ) (h' : IsRadialPair G Φ' φ')
    (u : Fin (m + 1) → G) (y : SuspendedConnection G g p m d × SourceNormal G g p m d) :
    surfaceSegment π π' Φ Φ' φ φ' δ t (u • y) = u • surfaceSegment π π' Φ Φ' φ φ' δ t y := by
  refine Eq.trans ?_ (surfacePoint_smul (comb_equivariant hπ hπ' t)
    (fun s => MatrixConj.mk (squeezedSegment δ Φ Φ' t (y.2.out.1 s).out))
    (expGroup (squeezedSegment δ φ φ' t (liePoint y.2.out.2.1))) u y)
  rw [← h.expGroup_segment_smul h']
  exact congrArg (fun W => surfacePoint _ W _ _) (funext fun s => h.segment_left_smul h' _ _)

/-- **After a small squeeze the segment consists of injective maps.** -/
theorem exists_injective_surfaceSegment (hπ₁ : ∀ A : AdjointSpace G, π A.out = A)
    (hπ₂ : ∀ (u : G) A, π (u • A) = u • π A) (hπ₁' : ∀ A : AdjointSpace G, π' A.out = A)
    (hπ₂' : ∀ (u : G) A, π' (u • A) = u • π' A) (h : IsRadialPair G Φ φ)
    (h' : IsRadialPair G Φ' φ') :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (surfaceSegment (g := g) (p := p) (m := m) (d := d) π π' Φ Φ' φ φ' δ t) := by
  obtain ⟨C, hC, hπC⟩ := exists_norm_projectionMatrix_le π π'
  obtain ⟨ε, hε, htube⟩ := exists_tube (G := G) hC
  obtain ⟨r, hr, hinj⟩ := exists_injOn_expGroup_ball (G := G)
  have hC1 : 0 < 1 + C := by positivity
  obtain ⟨δ₁, hδ₁, hW⟩ := exists_norm_squeezedSegment_lt h.isRadial_left h.continuous_left
    h'.isRadial_left h'.continuous_left (div_pos hε hC1)
  obtain ⟨δ₂, hδ₂, hw⟩ := exists_norm_squeezedSegment_lt h.isRadial_right h.continuous_right
    h'.isRadial_right h'.continuous_right hr
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht y y' hy => ?_⟩
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  let P : MatrixConj G →ₗ[ℝ] AdjointSpace G := (1 - t) • π + t • π'
  have hP₁ : ∀ A : AdjointSpace G, P A.out = A := fun A => by
    show (1 - t) • π A.out + t • π' A.out = A
    rw [hπ₁, hπ₁', ← add_smul, sub_add_cancel, one_smul]
  have hPC : ∀ A, ‖projectionMatrix P A‖ ≤ C * ‖A‖ := fun A => by
    show ‖(1 - t) • projectionMatrix π A + t • projectionMatrix π' A‖ ≤ C * ‖A‖
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    have h1 := mul_le_mul_of_nonneg_left (hπC A).1 (sub_nonneg.2 ht.2)
    have h2 := mul_le_mul_of_nonneg_left (hπC A).2 ht.1
    linarith
  have hsmall : ∀ A, (1 + C) * ‖squeezedSegment (min δ₁ δ₂) Φ Φ' t A‖ < ε := fun A =>
    (mul_comm _ _).trans_lt ((lt_div_iff₀ hC1).1 (hW _ hδ (min_le_left _ _) t ht A))
  obtain ⟨h3, h4, h5, h6⟩ := eq_of_surfacePoint_eq (π := P) hP₁ (comb_equivariant hπ₂ hπ₂' t) hPC
    htube (fun s => hsmall _) (fun s => hsmall _) hy
  refine Prod.ext h3 (Prod.ext (funext fun s => ?_) (Prod.ext ?_ h6))
  · exact injective_squeezedSegment hδ h.isRadial_left h.continuous_left h.injective_left
      h'.isRadial_left h'.continuous_left h'.injective_left ht (congrFun h4 s)
  · exact injective_squeezedSegment hδ h.isRadial_right h.continuous_right h.injective_right
      h'.isRadial_right h'.continuous_right h'.injective_right ht
      (hinj (mem_ball_zero_iff.2 (hw _ hδ (min_le_right _ _) t ht _))
        (mem_ball_zero_iff.2 (hw _ hδ (min_le_right _ _) t ht _)) h5)

/-- The segment as a family of equivariant open embeddings. -/
theorem exists_surfaceSegmentMap (hπ : ∀ (u : G) A, π (u • A) = u • π A)
    (hπ' : ∀ (u : G) A, π' (u • A) = u • π' A) (h : IsRadialPair G Φ φ) (h' : IsRadialPair G Φ' φ')
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (surfaceSegment (g := g) (p := p) (m := m) (d := d) π π' Φ Φ' φ φ' δ t)) :
    ∃ k : Icc (0 : ℝ) 1 → EquivariantMap (Fin (m + 1) → G)
        (SuspendedConnection G g p m d × SourceNormal G g p m d)
        (CirclePower G d (m + 1) × TargetNormal G g p m d),
      IsOpenEmbedding (fun q : (SuspendedConnection G g p m d × SourceNormal G g p m d) ×
        Icc (0 : ℝ) 1 => ((k q.2).1 q.1, q.2)) ∧
      ∀ t y, (k t).1 y = surfaceSegment π π' Φ Φ' φ φ' δ t y := by
  have hc : Continuous fun q : (SuspendedConnection G g p m d × SourceNormal G g p m d) × ℝ =>
    surfaceSegment π π' Φ Φ' φ φ' δ q.2 q.1 := continuous_surfaceSegment h h'
  have ht : ∀ t : ℝ, Continuous fun y : SuspendedConnection G g p m d × SourceNormal G g p m d =>
    surfaceSegment π π' Φ Φ' φ φ' δ t y := fun t => Continuous.comp
      (f := fun y : SuspendedConnection G g p m d × SourceNormal G g p m d => (y, t)) hc
        (Continuous.prodMk_left t)
  exact ⟨fun t => ⟨⟨_, ht t⟩, fun u y => surfaceSegment_smul hπ hπ' h h' u y⟩,
    (isOpenEmbedding_surfaceFamily hc hi).1, fun _ _ => rfl⟩

omit [CompactSpace G] in
/-- The way to the squeeze begins at the identity. -/
theorem normalSqueeze_zero (v : SourceNormal G g p m d) : normalSqueeze g p m d δ 0 v = v := by
  refine Prod.ext (funext fun s => ?_) (Prod.ext ?_ rfl)
  · show (1 - (0 : ℝ)) • (v.out.1 s).out + (0 : ℝ) • squeeze δ (v.out.1 s).out = (v.out.1 s).out
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · show (1 - (0 : ℝ)) • liePoint v.out.2.1 + (0 : ℝ) • squeeze δ (liePoint v.out.2.1) =
      liePoint v.out.2.1
    rw [sub_zero, one_smul, zero_smul, add_zero]

omit [CompactSpace G] in
/-- The squeeze fixes the origin. -/
theorem normalSqueeze_zero_right (t : ℝ) : normalSqueeze (G := G) g p m d δ t 0 = 0 := by
  refine Prod.ext (funext fun s => ?_) (Prod.ext ?_ rfl)
  · show (1 - t) • (0 : Matrix n n ℂ) + t • squeeze δ (0 : Matrix n n ℂ) = 0
    simp [squeeze]
  · show (1 - t) • (0 : lieSubmodule G) + t • squeeze δ (0 : lieSubmodule G) = 0
    simp [squeeze]

/-- The segment begins at the first embedding. -/
theorem surfaceSegment_zero (y : SuspendedConnection G g p m d) (v : SourceNormal G g p m d) :
    surfaceSegment π π' Φ Φ' φ φ' δ 0 (y, v) = surfacePoint π
      (fun s => MatrixConj.mk (Φ ((normalSqueeze g p m d δ 1 v).out.1 s).out))
      (expGroup (φ (liePoint (normalSqueeze g p m d δ 1 v).out.2.1)))
      (y, normalSqueeze g p m d δ 1 v) := by
  have h1 : (fun A => (1 - (0 : ℝ)) • π A + (0 : ℝ) • π' A) = π := funext fun A => by simp
  rw [surfaceSegment, h1, squeezedSegment_left]
  exact congrArg (fun W => surfacePoint π W _ (y, v))
    (funext fun s => squeezedSegment_left (E := Matrix n n ℂ) _)

/-- The segment ends at the second embedding. -/
theorem surfaceSegment_one (y : SuspendedConnection G g p m d) (v : SourceNormal G g p m d) :
    surfaceSegment π π' Φ Φ' φ φ' δ 1 (y, v) = surfacePoint π'
      (fun s => MatrixConj.mk (Φ' ((normalSqueeze g p m d δ 1 v).out.1 s).out))
      (expGroup (φ' (liePoint (normalSqueeze g p m d δ 1 v).out.2.1)))
      (y, normalSqueeze g p m d δ 1 v) := by
  have h1 : (fun A => (1 - (1 : ℝ)) • π A + (1 : ℝ) • π' A) = π' := funext fun A => by simp
  rw [surfaceSegment, h1, squeezedSegment_right]
  exact congrArg (fun W => surfacePoint π' W _ (y, v))
    (funext fun s => squeezedSegment_right (E := Matrix n n ℂ) _)

/-- Over the zero vector the segment does not move. -/
theorem surfaceSegment_zero_right (h : IsRadialPair G Φ φ) (h' : IsRadialPair G Φ' φ')
    (y : SuspendedConnection G g p m d) :
    surfaceSegment π π' Φ Φ' φ φ' δ t (y, 0) =
      surfacePoint π (fun _ => MatrixConj.mk (Φ 0)) (expGroup (φ 0)) (y, 0) := by
  have h1 : ∀ π₀ : MatrixConj G → AdjointSpace G, π₀ 0 = π 0 →
      surfacePoint π₀ (fun _ => 0) (expGroup 0) (y, (0 : SourceNormal G g p m d)) =
        surfacePoint π (fun _ => 0) (expGroup 0) (y, 0) := fun π₀ h0 => by
    simp only [surfacePoint, h0]
  rw [h.isRadial_right.map_zero, h.isRadial_left.map_zero]
  refine Eq.trans (congrArg₂ (fun W w => surfacePoint _ W (expGroup w) (y, 0)) (funext fun s => ?_)
    ?_) (h1 (fun A => (1 - t) • π A + t • π' A) (by simp))
  · exact squeezedSegment_zero (E := Matrix n n ℂ) h.isRadial_left h'.isRadial_left
  · exact squeezedSegment_zero h.isRadial_right h'.isRadial_right

/-- **Tubular embeddings of a surface are isotopic** after a squeeze `s 1` of the normal space. -/
theorem exists_surfaceIsotopy {π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j j' : EquivariantMap (Fin (m + 1) → G)
      (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)}
    {hj : IsOpenEmbedding j.1} {hj' : IsOpenEmbedding j'.1} (h : IsSurfaceTube π j hj)
    (h' : IsSurfaceTube π' j' hj') :
    ∃ (s : Icc (0 : ℝ) 1 → EquivariantMap (Fin (m + 1) → G) (SourceNormal G g p m d)
        (SourceNormal G g p m d))
      (k : Icc (0 : ℝ) 1 → EquivariantMap (Fin (m + 1) → G)
        (SuspendedConnection G g p m d × SourceNormal G g p m d)
        (CirclePower G d (m + 1) × TargetNormal G g p m d)),
      IsOpenEmbedding (fun q : SourceNormal G g p m d × Icc (0 : ℝ) 1 => ((s q.2).1 q.1, q.2)) ∧
      (∀ v, (s 0).1 v = v) ∧ (∀ t, (s t).1 0 = 0) ∧
      IsOpenEmbedding (fun q : (SuspendedConnection G g p m d × SourceNormal G g p m d) ×
        Icc (0 : ℝ) 1 => ((k q.2).1 q.1, q.2)) ∧
      (∀ y v, (k 0).1 (y, v) = j.1 (y, (s 1).1 v)) ∧
      (∀ y v, (k 1).1 (y, v) = j'.1 (y, (s 1).1 v)) ∧ ∀ t y, (k t).1 (y, 0) = j.1 (y, 0) := by
  obtain ⟨Φ, φ, hr, hjy⟩ := h.exists_isRadialPair
  obtain ⟨Φ', φ', hr', hjy'⟩ := h'.exists_isRadialPair
  obtain ⟨δ, hδ, hi⟩ := exists_injective_surfaceSegment (g := g) (p := p) (m := m) (d := d)
    h.1 h.2.1 h'.1 h'.2.1 hr hr'
  obtain ⟨s, hs, hsq⟩ := exists_normalSqueeze (G := G) (g := g) (p := p) (m := m) (d := d) hδ
  obtain ⟨k, hk, hkq⟩ := exists_surfaceSegmentMap h.2.1 h'.2.1 hr hr' hi
  refine ⟨s, k, hs, fun v => ?_, fun t => ?_, hk, fun y v => ?_, fun y v => ?_, fun t y => ?_⟩
  · exact (hsq 0 v).trans (normalSqueeze_zero v)
  · exact (hsq t 0).trans (normalSqueeze_zero_right t)
  · rw [hkq, hjy, hsq]
    exact surfaceSegment_zero y v
  · rw [hkq, hjy', hsq]
    exact surfaceSegment_one y v
  · rw [hkq, hjy]
    exact surfaceSegment_zero_right hr hr' y

end ConjugationTwisting

end KTheory
