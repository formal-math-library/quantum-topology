/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.Inverse
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceCharts
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowStack
import Canon.Lemmas.FurtherTheorems.SLnInjective.TopPart
import Canon.Lemmas.FurtherTheorems.SLnInjective.TrivialArc

/-!
# Raising of the states at the walls

Let `n ≤ 3`, and let the bad arcs be killed.  Corner arcs with highest states raise the states of
a web on their wall: the corner arc and the topmost end that is not highest are joined by a vertex,
for `n = 3` together with a trivial arc at the wall.  They are invertible, so that every class comes
from the span of the webs with highest states.

## Main definitions

* `FurtherTheorems.SLnInjective.boundedWebs n o v δ`: the span of the webs whose states are below the
  highest ones by at most `δ`.

## Main results

* `FurtherTheorems.SLnInjective.exists_mul_mem_highest`: multiplication into the span of the webs with
  highest states.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

open SLnQuantumTrace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {ι : Type*} {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {R : Type*}
  [CommRing R] {v : Rˣ} {d : ι → Bool} {w : ι → Set S} {r : ι → ℝ}
  {G : (ι → Fin n) → StatedSLnSkein n o R v}

/-- The walls of the ends, each as often as the state of the end is below the highest one. -/
def defect [Fintype ι] (w : ι → Set S) (t : ι → Fin n) : Multiset (Set S) :=
  ∑ i, ((t i).rev : ℕ) • {w i}

variable (n o v) in
/-- The span of the webs whose states are below the highest ones by at most `δ`. -/
def boundedWebs (δ : Multiset (Set S)) : Submodule R (StatedSLnSkein n o R v) :=
  .span R {y | ∃ (m : ℕ) (d : Fin m → Bool) (w : Fin m → Set S) (r : Fin m → ℝ)
    (G : (Fin m → Fin n) → StatedSLnSkein n o R v) (t : Fin m → Fin n),
      IsRow o v d w r G ∧ defect w t ≤ δ ∧ G t = y}

theorem IsRow.mem_boundedWebs [Fintype ι] (h : IsRow o v d w r G) {t : ι → Fin n}
    {δ : Multiset (Set S)} (ht : defect w t ≤ δ) : G t ∈ boundedWebs n o v δ := by
  let e := (Fintype.equivFin ι).symm
  refine Submodule.subset_span ⟨_, _, _, _, _, t ∘ e, h.reindex e, ?_, ?_⟩
  · exact (e.sum_comp fun k => ((t k).rev : ℕ) • ({w k} : Multiset (Set S))).trans_le ht
  · exact congrArg G (funext fun k => congrArg t (e.apply_symm_apply k))

theorem boundedWebs_mono {δ δ' : Multiset (Set S)} (h : δ ≤ δ') :
    boundedWebs (R := R) n o v δ ≤ boundedWebs n o v δ' :=
  Submodule.span_mono fun _ ⟨m, d, w, r, G, t, hG, ht, e⟩ => ⟨m, d, w, r, G, t, hG, ht.trans h, e⟩

/-- Every class is bounded. -/
theorem exists_mem_boundedWebs (x : StatedSLnSkein n o R v) : ∃ δ, x ∈ boundedWebs n o v δ := by
  have hx : x ∈ Submodule.span R (Set.range (StatedSLnSkein.mk o R v)) := by
    rw [StatedSLnSkein.span_range_mk]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, rfl⟩ := hx
    obtain ⟨m, d, w, r, G, s, hG, hs⟩ := exists_isRow (o := o) (v := v) W
    exact ⟨_, hs ▸ hG.mem_boundedWebs le_rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨δ, hx⟩ := hx
    obtain ⟨δ', hy⟩ := hy
    exact ⟨δ + δ', Submodule.add_mem _ (boundedWebs_mono (Multiset.le_add_right _ _) hx)
      (boundedWebs_mono (Multiset.le_add_left _ _) hy)⟩
  | smul a x _ hx => exact hx.imp fun δ hx => Submodule.smul_mem _ a hx

/-- The webs with the smallest bound have highest states. -/
theorem boundedWebs_zero_le : boundedWebs n o v 0 ≤
    Submodule.span R (StatedSLnSkein.mk o R v '' {W | HasHighestStates W}) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨m, d, w, r, G, t, ⟨W, p, h, -, hG⟩, ht, rfl⟩
  refine ⟨_, fun k hk => Set.eq_empty_of_forall_notMem ?_, (hG t).symm⟩
  rintro _ ⟨i, rfl, -⟩
  have h1 : ((t i).rev : ℕ) • ({w i} : Multiset (Set S)) = 0 :=
    Multiset.le_zero.1 ((Finset.single_le_sum (fun _ _ => Multiset.zero_le _)
      (Finset.mem_univ i)).trans ht)
  have h2 := congrArg Multiset.card h1
  rw [Multiset.nsmul_singleton, Multiset.card_replicate, Multiset.card_zero, Fin.val_rev] at h2
  omega

variable [T2Space S] {A : Type*} [Ring A] [Algebra R A] (φ : StatedSLnSkein n o R v →ₐ[R] A)

/-- A vertex for `n` neighbouring ends with different states, if all other orders of these states
are killed. -/
theorem IsRow.map_mem_of_vertex [Fintype ι] (hκ : IsFaceCharts o lam κ) (hn : 2 ≤ n)
    (h : IsRow o v d w r G) {f : Fin n → ι} (hf : StrictMono (r ∘ f)) {b : Bool} {C : Set S}
    (hb : ∀ i, d (f i) = b) (hC : ∀ i, w (f i) = C)
    (hc : ∀ k ∉ range f, w k = C → (∀ i, r k < r (f i)) ∨ ∀ i, r (f i) < r k)
    {T : Equiv.Perm (Fin n) → ι → Fin n} (hT : ∀ σ i, T σ (f i) = σ i)
    (hT' : ∀ σ σ', ∀ k ∉ range f, T σ k = T σ' k) {σ₀ : Equiv.Perm (Fin n)}
    (h1 : ∀ σ ≠ σ₀, φ (G (T σ)) = 0) {δ : Multiset (Set S)}
    (hδ : defect w (T σ₀) ≤ δ + (∑ i : Fin n, (i : ℕ)) • {C}) :
    φ (G (T σ₀)) ∈ (boundedWebs n o v δ).map φ.toLinearMap := by
  classical
  have hinj : Function.Injective f := fun i j e => hf.injective (congrArg r e)
  obtain ⟨V, hV, u, hu⟩ := h.exists_vertexAt hκ hn hf hb hC hc hT hT'
  refine ⟨(u σ₀)⁻¹ • V (T σ₀ ∘ Subtype.val), Submodule.smul_mem _ _ (hV.mem_boundedWebs ?_), ?_⟩
  · have h4 : ∑ i, ((T σ₀ (f i)).rev : ℕ) = ∑ i : Fin n, (i : ℕ) := by
      simp_rw [hT]
      exact (σ₀.trans Fin.revPerm).sum_comp fun i : Fin n => (i : ℕ)
    have h5 := Fintype.sum_subtype_add_sum_subtype (· ∈ range f) fun i =>
      ((T σ₀ i).rev : ℕ) • ({w i} : Multiset (Set S))
    rw [defect, ← h5, add_comm, ← h4, Finset.sum_smul] at hδ
    refine le_of_add_le_add_right (hδ.trans_eq (congrArg (δ + ·) (Eq.symm ?_)))
    convert ((Equiv.ofInjective f hinj).sum_comp fun k =>
        ((T σ₀ k).rev : ℕ) • ({w k} : Multiset (Set S))).symm using 3
    · rfl
    · exact congrArg _ (hC _).symm
  · rw [hu, AlgHom.toLinearMap_apply, Units.smul_def, map_smul, map_sum,
      Finset.sum_eq_single σ₀ (fun σ _ hσ => ?_) (by simp)]
    · simp [Units.smul_def, smul_smul]
    · rw [Units.smul_def, map_smul, h1 σ hσ, smul_zero]

/-- For `n = 2` a corner arc absorbs the topmost end of a wall that is not highest. -/
theorem IsRow.map_mem_of_two [Fintype ι] (hκ : IsFaceCharts o lam κ)
    {G : (ι → Fin 2) → StatedSLnSkein 2 o R v} (hG : IsRow o v d w r G)
    (φ : StatedSLnSkein 2 o R v →ₐ[R] A) {t : ι → Fin 2} {x : ι} (hx : t x = 0)
    (htop : ∀ i, w i = w x → r x < r i → t i = 1) {C : Set S}
    {r' : Fin 2 → ℝ} {c : (Fin 2 → Fin 2) → StatedSLnSkein 2 o R v}
    (hc : IsRow o v ![d x, !(d x)] ![w x, C] r' c) (hbad : φ (c ![0, 1]) = 0)
    {δ : Multiset (Set S)} (hδ : defect w t ≤ δ + {w x}) :
    φ (c ![1, 1] * G t) ∈ (boundedWebs 2 o v δ).map φ.toLinearMap := by
  classical
  obtain ⟨r₁, G₁, hG₁, rfl, h1, h2, h3, h4⟩ := hc.exists_stackDown hκ le_rfl hG (j := 0) (x := x)
    rfl
  let T : Equiv.Perm (Fin 2) → Fin 2 ⊕ ι → Fin 2 := fun σ =>
    Sum.elim ![σ 1, 1] (Function.update t x (σ 0))
  have h5 : ∀ σ, ∃ u : Rˣ, c ![σ 1, 1] * G (Function.update t x (σ 0)) = u • G₁ (T σ) :=
    fun σ => by
      refine h4 (T σ) (fun k _ hk => ?_) fun i hi hi' => ?_
      · fin_cases k
        · exact absurd hk (lt_irrefl _)
        · rfl
      · change (Function.update t x (σ 0) i : ℕ) + 1 = 2
        rw [Function.update_of_ne (fun e => hi'.ne (congrArg _ e.symm)), htop i hi hi']
        rfl
  have h6 : Function.update t x ((1 : Equiv.Perm (Fin 2)) 0) = t :=
    Function.update_eq_self_iff.2 hx.symm
  obtain ⟨u, hu⟩ := h5 1
  rw [h6] at hu
  rw [show (![1, 1] : Fin 2 → Fin 2) = ![(1 : Equiv.Perm (Fin 2)) 1, 1] from rfl, hu,
    Units.smul_def, map_smul]
  refine Submodule.smul_mem _ _ (hG₁.map_mem_of_vertex φ hκ le_rfl (f := ![.inr x, .inl 0])
    (b := d x) (C := w x) (T := T) (σ₀ := 1) (Fin.strictMono_iff_lt_succ.2 (by simpa)) (by simp)
    (by simp) ?_ ?_ ?_ ?_ ?_)
  · rintro (k | i) hk hw
    · have h6 := h2 k fun e => hk ⟨1, congrArg Sum.inl e.symm⟩
      exact .inr (Fin.forall_fin_two.2 ⟨h1.trans h6, h6⟩)
    · rcases lt_or_ge ((r₁ ∘ Sum.inr) x) ((r₁ ∘ Sum.inr) i) with h6 | h6
      · exact .inr (Fin.forall_fin_two.2 ⟨h6, h3 i h6⟩)
      · have h7 := h6.lt_of_ne (hG.ne (fun e => hk ⟨0, congrArg Sum.inr e.symm⟩) hw)
        exact .inl (Fin.forall_fin_two.2 ⟨h7, h7.trans h1⟩)
  · exact fun σ => Fin.forall_fin_two.2 ⟨show Function.update t x (σ 0) x = σ 0 from
      Function.update_self x _ t, rfl⟩
  · rintro σ σ' (k | i) hk
    · fin_cases k
      · exact absurd ⟨1, rfl⟩ hk
      · rfl
    · have hi : i ≠ x := fun e => hk ⟨0, congrArg Sum.inr e.symm⟩
      exact (Function.update_of_ne hi _ _).trans (Function.update_of_ne hi _ _).symm
  · intro σ hσ
    obtain ⟨u, hu⟩ := h5 σ
    rw [← inv_smul_eq_iff.2 hu, Units.smul_def, map_smul, map_mul,
      (by decide : ∀ σ : Equiv.Perm (Fin 2), σ ≠ 1 → σ 1 = 0) σ hσ, hbad, zero_mul, smul_zero]
  · refine Eq.trans_le ?_ (hδ.trans_eq ?_)
    · simp only [T, defect, Fintype.sum_sum_type, h6]
      simp
    · simp

/-- For `n = 3` a corner arc raises the topmost end of a wall that is not highest. -/
theorem IsRow.map_mem_of_three [Fintype ι] (hκ : IsFaceCharts o lam κ)
    {G : (ι → Fin 3) → StatedSLnSkein 3 o R v} (hG : IsRow o v d w r G)
    (φ : StatedSLnSkein 3 o R v →ₐ[R] A) {t : ι → Fin 3} {x : ι} (hx : t x ≠ 2)
    (htop : ∀ i, w i = w x → r x < r i → t i = 2) {C : Set S}
    {r' : Fin 2 → ℝ} {c : (Fin 2 → Fin 3) → StatedSLnSkein 3 o R v}
    (hc : IsRow o v ![d x, !(d x)] ![w x, C] r' c) (hbad : ∀ a < 2, φ (c ![a, 2]) = 0)
    {δ : Multiset (Set S)} (hδ : defect w t ≤ δ + {w x}) :
    φ (c ![2, 2] * G t) ∈ (boundedWebs 3 o v δ).map φ.toLinearMap := by
  classical
  obtain ⟨r₁, G₁, hG₁, rfl, h1, h2, h3, h4⟩ := hc.exists_stackDown hκ (by norm_num) hG (j := 0)
    (x := x) rfl
  obtain ⟨y, hy, hxy⟩ := hG.exists_wall x
  obtain ⟨B, hB, hB0, hB1⟩ : ∃ B : (Fin 2 → Fin 3) → StatedSLnSkein 3 o R v,
      IsRow o v ![d x, !(d x)] (fun _ => w x) ![0, 1] B ∧ (∀ a b, a ≠ b.rev → B ![a, b] = 0) ∧
        ∀ b, ∃ u : Rˣ, B ![b.rev, b] = u • 1 := by
    obtain ⟨B, hB, u, hu⟩ := exists_trivialArc (n := 3) (o := o) (v := v) (by norm_num) hy (d x)
    exact ⟨B, hxy ▸ hB, fun a b h => (hu _).trans (if_neg h), fun b =>
      ⟨u b.rev, (hu _).trans (if_pos rfl)⟩⟩
  obtain ⟨r₂, G₂, hG₂, rfl, k1, k2, k3, k4⟩ := hB.exists_stackDown hκ (by norm_num) hG₁ (j := 0)
    (x := .inl 0) rfl
  let T : Equiv.Perm (Fin 3) → Fin 2 ⊕ Fin 2 ⊕ ι → Fin 3 := fun σ =>
    Sum.elim ![σ 2, t x + 1] (Sum.elim ![σ 1, 2] (Function.update t x (σ 0)))
  have h5 : ∀ σ, ∃ u : Rˣ, B ![σ 2, t x + 1] * (c ![σ 1, 2] * G (Function.update t x (σ 0))) =
      u • G₂ (T σ) := fun σ => by
    obtain ⟨u, hu⟩ := h4 (Sum.elim ![σ 1, 2] (Function.update t x (σ 0))) (fun k _ hk => by
      fin_cases k
      · exact absurd hk (lt_irrefl _)
      · rfl) fun i hi hi' => by
        change (Function.update t x (σ 0) i : ℕ) + 1 = 3
        rw [Function.update_of_ne (fun e => hi'.ne (congrArg _ e.symm)), htop i hi hi']
        rfl
    obtain ⟨u', hu'⟩ := k4 (T σ) (fun k _ hk => absurd hk (by fin_cases k <;> simp)) (by
      rintro (k | i) hi hi'
      · fin_cases k
        · exact absurd hi' (lt_irrefl _)
        · rfl
      · change (Function.update t x (σ 0) i : ℕ) + 1 = 3
        have hi' := h1.trans hi'
        rw [Function.update_of_ne (fun e => hi'.ne (congrArg _ e.symm)), htop i hi hi']
        rfl)
    exact ⟨u * u', (congrArg (B ![σ 2, t x + 1] * ·) hu).trans ((mul_smul_comm _ _ _).trans
      ((congrArg (u • ·) hu').trans (mul_smul _ _ _).symm))⟩
  obtain ⟨σ₀, e0, e1, e2, hσ₀⟩ : ∃ σ₀ : Equiv.Perm (Fin 3), σ₀ 0 = t x ∧ σ₀ 1 = 2 ∧
      σ₀ 2 = (t x + 1).rev ∧ ∀ σ ≠ σ₀, σ 2 ≠ (t x + 1).rev ∨ σ 1 < 2 :=
    (by decide : ∀ a : Fin 3, a ≠ 2 → ∃ σ₀ : Equiv.Perm (Fin 3), σ₀ 0 = a ∧ σ₀ 1 = 2 ∧
      σ₀ 2 = (a + 1).rev ∧ ∀ σ ≠ σ₀, σ 2 ≠ (a + 1).rev ∨ σ 1 < 2) _ hx
  have h6 : Function.update t x (σ₀ 0) = t := Function.update_eq_self_iff.2 e0
  obtain ⟨u, hu⟩ := h5 σ₀
  obtain ⟨u', hu'⟩ := hB1 (t x + 1)
  rw [h6, e1, e2, hu', smul_mul_assoc, one_mul, ← eq_inv_smul_iff] at hu
  rw [hu, Units.smul_def, map_smul, Units.smul_def, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hG₂.map_mem_of_vertex φ hκ (by norm_num)
    (f := ![.inr (.inr x), .inr (.inl 0), .inl 0]) (b := d x) (C := w x) (T := T) (σ₀ := σ₀)
    (Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2 ⟨h1, k1⟩))
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]) ?_ ?_ ?_ ?_ ?_))
  · have h6 : ∀ k, r₂ (.inl 0) < r₂ k →
        ∀ i, r₂ ((![.inr (.inr x), .inr (.inl 0), .inl 0] : Fin 3 → _) i) < r₂ k := fun k hk i => by
      fin_cases i
      · exact (h1.trans k1).trans hk
      · exact k1.trans hk
      · exact hk
    rintro (k | k | i) hk hw
    · exact .inr (h6 _ (k2 k fun e => hk ⟨2, congrArg Sum.inl e.symm⟩))
    · exact .inr (h6 _ (k3 _ (h2 k fun e => hk ⟨1, congrArg (Sum.inr ∘ Sum.inl) e.symm⟩)))
    · rcases lt_or_ge (r₂ (.inr (.inr x))) (r₂ (.inr (.inr i))) with h7 | h7
      · exact .inr (h6 _ (k3 (.inr i) (h3 i h7)))
      · have h8 := h7.lt_of_ne (hG.ne (fun e => hk ⟨0, congrArg (Sum.inr ∘ Sum.inr) e.symm⟩) hw)
        refine .inl fun j => ?_
        fin_cases j
        · exact h8
        · exact h8.trans h1
        · exact (h8.trans h1).trans k1
  · intro σ j
    fin_cases j
    · exact Function.update_self x _ t
    · rfl
    · rfl
  · rintro σ σ' (k | k | i) hk
    · fin_cases k
      · exact absurd ⟨2, rfl⟩ hk
      · rfl
    · fin_cases k
      · exact absurd ⟨1, rfl⟩ hk
      · rfl
    · have hi : i ≠ x := fun e => hk ⟨0, congrArg (Sum.inr ∘ Sum.inr) e.symm⟩
      exact (Function.update_of_ne hi _ _).trans (Function.update_of_ne hi _ _).symm
  · intro σ hσ
    obtain ⟨u, hu⟩ := h5 σ
    rw [← inv_smul_eq_iff.2 hu, Units.smul_def, map_smul, map_mul, map_mul]
    rcases hσ₀ σ hσ with h6 | h6
    · rw [hB0 _ _ h6, map_zero, zero_mul, smul_zero]
    · rw [hbad _ h6, zero_mul, mul_zero, smul_zero]
  · have h8 := (by decide : ∀ b : Fin 3, (b.rev.rev : ℕ) + b.rev = 2) (t x + 1)
    have h9 : defect (Sum.elim (fun _ => w x) (Sum.elim ![w x, C] w)) (T σ₀) =
        defect w t + 2 • {w x} := by
      simp only [T, defect, Fintype.sum_sum_type, h6, e1, e2, Fin.sum_univ_two, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← add_smul, h8, show ((2 : Fin 3).rev : ℕ) = 0 from rfl, zero_smul, zero_smul, zero_add,
        zero_add, add_comm]
    rw [h9, show ∑ i : Fin 3, (i : ℕ) = 1 + 2 from rfl, add_smul, one_smul, ← add_assoc]
    exact add_le_add_left hδ _

/-- **Raising of a state.**  For `n ≤ 3` a corner arc with highest states raises the topmost end of
a wall that is not highest. -/
theorem IsRow.map_mem_of_corner [Fintype ι] (hκ : IsFaceCharts o lam κ) (hn : 2 ≤ n)
    (hn3 : n ≤ 3) (hG : IsRow o v d w r G)
    {h : Fin n} (hh : (h : ℕ) + 1 = n) {t : ι → Fin n} {x : ι} (hx : t x ≠ h)
    (htop : ∀ i, w i = w x → r x < r i → t i = h) {C : Set S}
    {r' : Fin 2 → ℝ} {c : (Fin 2 → Fin n) → StatedSLnSkein n o R v}
    (hc : IsRow o v ![d x, !(d x)] ![w x, C] r' c) (hbad : ∀ s, s 0 < s 1 → φ (c s) = 0)
    {δ : Multiset (Set S)} (hδ : defect w t ≤ δ + {w x}) :
    φ (c (fun _ => h) * G t) ∈ (boundedWebs n o v δ).map φ.toLinearMap := by
  interval_cases n
  · obtain rfl : h = 1 := by omega
    rw [show (fun _ : Fin 2 => (1 : Fin 2)) = ![1, 1] by ext i; fin_cases i <;> rfl]
    exact hG.map_mem_of_two hκ φ (by omega) htop hc (hbad _ (by simp)) hδ
  · obtain rfl : h = 2 := by omega
    rw [show (fun _ : Fin 2 => (2 : Fin 3)) = ![2, 2] by ext i; fin_cases i <;> rfl]
    exact hG.map_mem_of_three hκ φ hx htop hc (fun a ha => hbad _ ha) hδ

/-- A web with highest states above another one does not change the bound. -/
theorem IsRow.mul_mem_boundedWebs (hn : 2 ≤ n) [Fintype ι] (hG : IsRow o v d w r G) {h : Fin n}
    (hh : (h : ℕ) + 1 = n) {δ : Multiset (Set S)} {y : StatedSLnSkein n o R v}
    (hy : y ∈ boundedWebs n o v δ) : G (fun _ => h) * y ∈ boundedWebs n o v δ := by
  suffices boundedWebs n o v δ ≤
    (boundedWebs n o v δ).comap (LinearMap.mulLeft R (G fun _ => h)) from this hy
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, d', w', r', G', t, hG', ht, rfl⟩
  obtain ⟨K, -, hK⟩ := hG.exists_stack hn hG'
  refine hK.mem_boundedWebs (t := Sum.elim (fun _ => h) t) (Eq.trans_le ?_ ht)
  simp [defect, hh]

/-- Corner arcs of both directions with highest states raise a state on their wall. -/
theorem map_mem_of_corners (hκ : IsFaceCharts o lam κ) (hn : 2 ≤ n) (hn3 : n ≤ 3) {h : Fin n}
    (hh : (h : ℕ) + 1 = n) {C : Set S} {C' : Bool → Set S} {r' : Bool → Fin 2 → ℝ}
    {c : Bool → (Fin 2 → Fin n) → StatedSLnSkein n o R v}
    (hc : ∀ b, IsRow o v ![b, !b] ![C, C' b] (r' b) (c b))
    (hbad : ∀ b s, s 0 < s 1 → φ (c b s) = 0) {δ : Multiset (Set S)} {y : StatedSLnSkein n o R v}
    (hy : y ∈ boundedWebs n o v (δ + {C})) :
    φ (c true (fun _ => h)) * φ (c false (fun _ => h)) * φ y ∈
      (boundedWebs n o v δ).map φ.toLinearMap := by
  classical
  suffices boundedWebs n o v (δ + {C}) ≤ ((boundedWebs n o v δ).map φ.toLinearMap).comap
    ((LinearMap.mulLeft R (φ (c true fun _ => h) * φ (c false fun _ => h))).comp φ.toLinearMap) from
      this hy
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, d, w, r, G, t, hG, ht, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply]
  rw [mul_assoc, ← map_mul]
  have hmul : ∀ z ∈ (boundedWebs n o v δ).map φ.toLinearMap,
      φ (c true fun _ => h) * z ∈ (boundedWebs n o v δ).map φ.toLinearMap := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (hc true).mul_mem_boundedWebs hn hh hz, map_mul φ _ _⟩
  by_cases hx : (Finset.univ.filter fun x => w x = C ∧ t x ≠ h).Nonempty
  · obtain ⟨x, hx', hmax⟩ := Finset.exists_max_image _ r hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' hmax
    obtain ⟨rfl, hxh⟩ := hx'
    have htop : ∀ i, w i = w x → r x < r i → t i = h := fun i hi hi' => by
      by_contra h1
      exact (hmax i ⟨hi, h1⟩).not_gt hi'
    rcases hd : d x with _ | _
    · exact hmul _ (hG.map_mem_of_corner φ hκ hn hn3 hh hxh htop (by rw [hd]; exact hc false)
        (hbad false) ht)
    · obtain ⟨K, hK, hG'⟩ := (hc false).exists_stack hn hG
      rw [← map_mul]
      refine hG'.map_mem_of_corner φ hκ hn hn3 hh (t := Sum.elim (fun _ => h) t) (x := .inr x) hxh
        ?_ (by rw [Sum.elim_inr, hd]; exact hc true) (hbad true) (Eq.trans_le ?_ ht)
      · rintro (k | i) hi hi'
        · rfl
        · exact htop i hi hi'
      · simp [defect, hh]
  · have hC : C ∉ defect w t := fun h1 => by
      obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 h1
      obtain ⟨hi, hC⟩ := Multiset.mem_nsmul.1 hi
      refine hx ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, (Multiset.mem_singleton.1 hC).symm, ?_⟩⟩
      rintro rfl
      exact hi (by simp [hh])
    rw [add_comm, Multiset.singleton_add, Multiset.le_cons_of_notMem hC] at ht
    exact hmul _ ⟨_, (hc false).mul_mem_boundedWebs hn hh (hG.mem_boundedWebs ht), rfl⟩

omit [T2Space S] in
/-- **Multiplication into the span of the webs with highest states.**  Let `φ` be an algebra
homomorphism that kills the bad arcs.  The value of every class comes into that of the span of the
webs with highest states after the multiplication with an element that has a left inverse. -/
theorem exists_mul_mem_highest (hlam : lam.IsSmooth (𝓡∂ 2) o) (hn : 2 ≤ n) (hn3 : n ≤ 3)
    (hφ : ∀ W, IsBadArc o W → φ (StatedSLnSkein.mk o R v W) = 0) (x : StatedSLnSkein n o R v) :
    ∃ m m' : A, m' * m = 1 ∧ m * φ x ∈
      (Submodule.span R (StatedSLnSkein.mk o R v '' {W | HasHighestStates W})).map
        φ.toLinearMap := by
  have := lam.t2Space
  obtain ⟨κ, hκ⟩ := exists_isFaceCharts hlam
  obtain ⟨h, hh⟩ : ∃ h : Fin n, (h : ℕ) + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
  suffices h : ∀ δ : Multiset (Set S), ∃ m m' : A, m' * m = 1 ∧ ∀ y ∈ boundedWebs n o v δ,
      m * φ y ∈ (boundedWebs n o v 0).map φ.toLinearMap by
    obtain ⟨δ, hx⟩ := exists_mem_boundedWebs x
    obtain ⟨m, m', hm, hy⟩ := h δ
    exact ⟨m, m', hm, Submodule.map_mono boundedWebs_zero_le (hy x hx)⟩
  intro δ
  induction δ using Multiset.induction_on with
  | empty => exact ⟨1, 1, one_mul 1, fun y hy => ⟨y, hy, (one_mul _).symm⟩⟩
  | cons C δ ih =>
    obtain ⟨m, m', hm, hy⟩ := ih
    by_cases hC : ∃ x ∈ (𝓡∂ 2).boundary S, C = connectedComponentIn ((𝓡∂ 2).boundary S) x
    · obtain ⟨x, hx, rfl⟩ := hC
      choose C' r c hc hbad u hu using exists_cornerRow hlam φ hφ hh hx
      refine ⟨m * (φ (c true fun _ => h) * φ (c false fun _ => h)), u false * u true * m', ?_,
        fun y hy' => ?_⟩
      · rw [show u false * u true * m' * (m * (φ (c true fun _ => h) * φ (c false fun _ => h))) =
            u false * (u true * (m' * m) * φ (c true fun _ => h)) * φ (c false fun _ => h) by
          simp only [mul_assoc], hm, mul_one, hu, mul_one, hu]
      · obtain ⟨z, hz, e⟩ := map_mem_of_corners φ hκ hn hn3 hh hc hbad
          (by rwa [add_comm, Multiset.singleton_add])
        rw [mul_assoc, ← e]
        exact hy z hz
    · refine ⟨m, m', hm, fun y hy' => hy y (Submodule.span_mono ?_ hy')⟩
      rintro _ ⟨k, d, w, r, G, t, hG, ht, rfl⟩
      refine ⟨k, d, w, r, G, t, hG, (Multiset.le_cons_of_notMem fun h1 => hC ?_).1 ht, rfl⟩
      obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 h1
      rw [Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 hi).2]
      exact hG.exists_wall i

end FurtherTheorems.SLnInjective
