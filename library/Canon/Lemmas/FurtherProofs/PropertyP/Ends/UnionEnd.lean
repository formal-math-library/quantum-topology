/-
The disjoint union of two product ends.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Mathlib.Algebra.Group.Action.Sum

/-!
# The disjoint union of two product ends

Two disjoint product ends of a framed four-manifold are one product end, whose slices are the
disjoint union of the slices.

## Main definitions

* `FurtherProofs.PropertyP.IsTimeUnion τ₁ τ₂ τ`: the time on two parts of the ends.
* `FurtherProofs.PropertyP.sumFrame f f'`: the frame of a disjoint union.

## Main results

* `FurtherProofs.PropertyP.isLocalFrameOn_sumFrame`: it is a frame.
* `FurtherProofs.PropertyP.IsTimeUnion.exists_isProductEnd`: the end.
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Time

variable {M : Type*} {τ₁ τ₂ τ : M → ℝ}

/-- Two parts of the ends are disjoint, `τ₁` and `τ₂` are the times on them, and `τ` is the time on
both. -/
structure IsTimeUnion (τ₁ τ₂ τ : M → ℝ) : Prop where
  left (x : M) : 0 < τ₁ x → τ x = τ₁ x
  right (x : M) : 0 < τ₂ x → τ x = τ₂ x
  disjoint (x : M) : 0 < τ₁ x → τ₂ x ≤ 0
  pos_or_pos (x : M) : 1 < τ x → 0 < τ₁ x ∨ 0 < τ₂ x

theorem IsTimeUnion.symm (h : IsTimeUnion τ₁ τ₂ τ) : IsTimeUnion τ₂ τ₁ τ where
  left := h.right
  right := h.left
  disjoint x hx := not_lt.1 fun h1 => (h.disjoint x h1).not_gt hx
  pos_or_pos x hx := (h.pos_or_pos x hx).symm

end Time

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']

/-- The frame of a disjoint union. -/
def sumFrame {ι : Type*} (f : ι → (y : N) → TangentSpace J y)
    (f' : ι → (y : N') → TangentSpace J y) (i : ι) : (y : N ⊕ N') → TangentSpace J y
  | .inl y => f i y
  | .inr y => f' i y

/-- The frame of a disjoint union is a frame. -/
theorem isLocalFrameOn_sumFrame {ι : Type*} [IsManifold J ∞ N] [IsManifold J ∞ N']
    {f : ι → (y : N) → TangentSpace J y} {f' : ι → (y : N') → TangentSpace J y}
    (hf : IsLocalFrameOn J E' ∞ f univ) (hf' : IsLocalFrameOn J E' ∞ f' univ) :
    IsLocalFrameOn J E' ∞ (sumFrame f f') univ where
  linearIndependent {y} _ := by
    cases y with
    | inl y => exact hf.linearIndependent (mem_univ y)
    | inr y => exact hf'.linearIndependent (mem_univ y)
  generating {y} _ := by
    cases y with
    | inl y => exact hf.generating (mem_univ y)
    | inr y => exact hf'.generating (mem_univ y)
  contMDiffOn i := by
    have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold J 1 N' := IsManifold.of_le (n := ∞) (by simp)
    have h1 : (fun y => (⟨y, sumFrame f f' i y⟩ : TangentBundle J (N ⊕ N'))) =
        Sum.elim (fun y => tangentMap J J Sum.inl ⟨y, f i y⟩)
          fun y => tangentMap J J Sum.inr ⟨y, f' i y⟩ := by
      funext y
      cases y with
      | inl y =>
        refine congrArg (fun v : E' => (⟨Sum.inl y, v⟩ : TangentBundle J (N ⊕ N'))) ?_
        exact (DFunLike.congr_fun (mfderiv_sumInl (M' := N') (I := J) (q := y) (p := .inl y))
          (f i y)).symm
      | inr y =>
        refine congrArg (fun v : E' => (⟨Sum.inr y, v⟩ : TangentBundle J (N ⊕ N'))) ?_
        exact (DFunLike.congr_fun (mfderiv_sumInr (M := N) (I := J) (q' := y)) (f' i y)).symm
    have h2 := (ContMDiff.inl (I := J) (M := N) (M' := N') (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp)
    have h3 := (ContMDiff.inr (I := J) (M := N) (M' := N') (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp)
    refine ContMDiff.contMDiffOn ?_
    show ContMDiff J _ ∞ fun y => (⟨y, sumFrame f f' i y⟩ : TangentBundle J (N ⊕ N'))
    rw [h1]
    exact (h2.comp (contMDiffOn_univ.1 (hf.contMDiffOn i))).sumElim
      (h3.comp (contMDiffOn_univ.1 (hf'.contMDiffOn i)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G N] [MulAction G N'] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {f' : Fin 3 → (y : N') → TangentSpace J y} {τ₁ τ₂ τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {R' : N' → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {j' : OpenPartialHomeomorph (ℝ × N') M}

/-- A map which is the coordinate of a product end on an open part of the slices. -/
private theorem coord_of_part {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
    {F : Fin 3 → (y : P) → TangentSpace J y} {φ : N → P} {k : ℝ × P → M}
    (h : IsProductEnd G f e τ₁ R j) {y : N} (hφ : IsLocalDiffeomorphAt J J ∞ φ y)
    (hF : ∀ i, mfderiv J J φ y (f i y) = F i (φ y)) (hk : ∀ t y, k (t, φ y) = j (t + 1, y)) {t : ℝ}
    (ht : 0 < t) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ k (t, φ y) ∧
      ∀ i, (mfderiv (𝓘(ℝ, ℝ).prod J) I k (t, φ y) (cylinderFrame F i (t, φ y)) : E) =
        ∑ l, R y i l • e l (j (t + 1, y)) := by
  have ht1 : 0 < t + 1 := by linarith
  have hΦ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ (Prod.map id φ) (t, y) :=
    ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap hφ
  have hj := isLocalDiffeomorphAt_of_symm_contMDiffOn j h.contMDiffOn h.contMDiffOn_symm
    (h.mem_source (p := (t + 1, y)) ht1)
  let σ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := ⟨Equiv.addRight 1, (contDiff_id.add contDiff_const).contMDiff,
    (contDiff_id.add contDiff_const).contMDiff⟩
  have hs : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      (Prod.map (fun t => t + 1) id : ℝ × N → ℝ × N) (t, y) :=
    (σ.isLocalDiffeomorph t).prodMap ((Diffeomorph.refl J N ∞).isLocalDiffeomorph y)
  have hkj : k ∘ Prod.map id φ = j ∘ Prod.map (fun t => t + 1) id := funext fun p => hk p.1 p.2
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ k (t, φ y) := by
    refine isLocalDiffeomorphAt_of_comp_right (j := Prod.map id φ) (w := (t, y)) hΦ ?_
    rw [hkj]
    exact hs.comp _ _ hj
  refine ⟨h2, fun i => ?_⟩
  have h3 := mfderiv_comp_apply (t, y) (f := Prod.map id φ) (h2.mdifferentiableAt (by simp))
    (hΦ.mdifferentiableAt (by simp)) (cylinderFrame f i (t, y))
  have h4 := mfderiv_comp_apply (t, y) (f := Prod.map (fun t => t + 1) id)
    (hj.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) (cylinderFrame f i (t, y))
  rw [mfderiv_prodMap_cylinderFrame (hasDerivAt_id t) (hφ.mdifferentiableAt (by simp)) hF] at h3
  rw [mfderiv_prodMap_cylinderFrame ((hasDerivAt_id t).add_const 1) mdifferentiableAt_id
    (f' := f) fun i => by rw [mfderiv_id]; rfl] at h4
  exact h3.symm.trans ((congrArg (fun F : ℝ × N → M => (mfderiv (𝓘(ℝ, ℝ).prod J) I F (t, y)
    (cylinderFrame f i (t, y)) : E)) hkj).trans (h4.trans (h.mfderiv_eq (t + 1, y) i ht1)))

/-- **Two disjoint product ends** are one, from the time one on. -/
theorem IsTimeUnion.exists_isProductEnd [Nonempty (N ⊕ N')] (h : IsTimeUnion τ₁ τ₂ τ)
    (h₁ : IsProductEnd G f e τ₁ R j) (h₂ : IsProductEnd G f' e τ₂ R' j') :
    ∃ k : OpenPartialHomeomorph (ℝ × (N ⊕ N')) M,
      IsProductEnd G (sumFrame f f') e (fun x => τ x - 1) (Sum.elim R R') k ∧
        (∀ t y, k (t, .inl y) = j (t + 1, y)) ∧ ∀ t y, k (t, .inr y) = j' (t + 1, y) := by
  let K : ℝ × (N ⊕ N') → M := fun p =>
    p.2.elim (fun y => j (p.1 + 1, y)) fun y => j' (p.1 + 1, y)
  have hl := fun (y : N) {t : ℝ} (ht : 0 < t) => coord_of_part (F := sumFrame f f') (k := K) h₁
    (isLocalDiffeomorphAt_inl y) (fun i => by rw [mfderiv_sumInl (p := .inl y)]; rfl)
      (fun _ _ => rfl) ht
  have hr := fun (y : N') {t : ℝ} (ht : 0 < t) => coord_of_part (F := sumFrame f f') (k := K) h₂
    (isLocalDiffeomorphAt_inr y) (fun i => by rw [mfderiv_sumInr]; rfl) (fun _ _ => rfl) ht
  have hS : (Ioi 0 ×ˢ univ : Set (ℝ × (N ⊕ N'))) = {p | 0 < p.1} := by
    ext p
    simp
  have hU : IsOpen {p : ℝ × (N ⊕ N') | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h1 : ∀ t y, 0 < t → τ₁ (K (t, .inl y)) = t + 1 := fun t y ht => h₁.height _ (by linarith)
  have h2 : ∀ t y, 0 < t → τ₂ (K (t, .inr y)) = t + 1 := fun t y ht => h₂.height _ (by linarith)
  have hτ : ∀ p : ℝ × (N ⊕ N'), 0 < p.1 → τ (K p) = p.1 + 1 := by
    rintro ⟨t, y | y⟩ (ht : 0 < t)
    · exact (h.left _ (by rw [h1 t y ht]; linarith)).trans (h1 t y ht)
    · exact (h.right _ (by rw [h2 t y ht]; linarith)).trans (h2 t y ht)
  have hne : ∀ t y y', 0 < t → K (t, .inl y) ≠ K (t, .inr y') := fun t y y' ht hyy' => by
    have h3 := h.disjoint (K (t, .inl y)) (by rw [h1 t y ht]; linarith)
    rw [hyy', h2 t y' ht] at h3
    linarith
  have hinj : InjOn K {p | 0 < p.1} := by
    rintro ⟨t, y⟩ (ht : 0 < t) ⟨t', y'⟩ ht' hpp'
    obtain rfl : t = t' := add_right_cancel
      ((hτ (t, y) ht).symm.trans ((congrArg τ hpp').trans (hτ _ ht')))
    have ht1 : 0 < t + 1 := by linarith
    rcases y with y | y <;> rcases y' with y' | y'
    · have h3 := j.injOn (h₁.mem_source (p := (t + 1, y)) ht1)
        (h₁.mem_source (p := (t + 1, y')) ht1) hpp'
      exact congrArg (fun z => (t, Sum.inl z)) (Prod.ext_iff.1 h3).2
    · exact (hne t y y' ht hpp').elim
    · exact (hne t y' y ht hpp'.symm).elim
    · have h3 := j'.injOn (h₂.mem_source (p := (t + 1, y)) ht1)
        (h₂.mem_source (p := (t + 1, y')) ht1) hpp'
      exact congrArg (fun z => (t, Sum.inr z)) (Prod.ext_iff.1 h3).2
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := exists_openPartialHomeomorph_of_injOn
    (I := 𝓘(ℝ, ℝ).prod J) (J := I) (n := ∞) hU hinj fun p hp => by
      obtain ⟨t, y | y⟩ := p
      exacts [(hl y hp).1, (hr y hp).1]
  refine ⟨k, ⟨hk1.trans hS.symm, hk2.trans ?_, hk4, hk5, fun i l => ?_, fun y => ?_,
    fun p i hp => ?_, fun p hp => ?_, fun g t y ht => ?_⟩, fun t y => congrFun hk3 _,
      fun t y => congrFun hk3 _⟩
  · ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact (show (0 : ℝ) < p.1 from hp).trans_eq (by rw [hτ p hp, add_sub_cancel_right])
    · have hx' : 1 < τ x := by linarith [show 0 < τ x - 1 from hx]
      rcases h.pos_or_pos x hx' with h3 | h3
      · obtain ⟨y, hy⟩ := h₁.exists_eq h3
        refine ⟨(τ x - 1, .inl y), hx, ?_⟩
        show j (τ x - 1 + 1, y) = x
        rw [sub_add_cancel, h.left x h3, hy]
      · obtain ⟨y, hy⟩ := h₂.exists_eq h3
        refine ⟨(τ x - 1, .inr y), hx, ?_⟩
        show j' (τ x - 1 + 1, y) = x
        rw [sub_add_cancel, h.right x h3, hy]
  · refine ((h₁.contMDiff_turn i l).sumElim (h₂.contMDiff_turn i l)).congr fun y => ?_
    cases y <;> rfl
  · cases y
    exacts [h₁.turn_mem _, h₂.turn_mem _]
  · rw [hk3]
    obtain ⟨t, y | y⟩ := p
    exacts [(hl y hp).2 i, (hr y hp).2 i]
  · rw [hk3, hτ p hp, add_sub_cancel_right]
  · rw [hk3]
    cases y with
    | inl y => exact h₁.smul g (t + 1) y (by linarith)
    | inr y => exact h₂.smul g (t + 1) y (by linarith)

end FurtherProofs.PropertyP
