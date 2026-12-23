import Canon.Lemmas.Jacobi.ConwayWeight
import Canon.Lemmas.Lie.EndTraceForm
import Canon.Lemmas.StrandChord.LieWeight.Closure
import Canon.Lemmas.StrandChord.LieWeight.Trace

/-!
# Chord diagrams and the Lie algebra of all endomorphisms

The weight of a chord diagram on a circle for the Lie algebra of all endomorphisms of a space of
dimension `N`, with the trace form, is `N ^ c` where `c` is the number of circles that are left when
all chords are smoothed.

## Main statements

* `Jacobi.exists_lieWeightSystem_end_eq_pow`: the weight, with `c = 1` exactly when smoothing all
  chords leaves one circle.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Jacobi

open InvariantTheory LieModule

variable {k : Type*} [Field k]

/-- The trace of a product of matrices as a sum over the labels of the places. -/
theorem trace_prod_finRange {m N : ℕ} (hm : 0 < m) (Y : Fin m → Matrix (Fin N) (Fin N) k) :
    Matrix.trace ((List.finRange m).map Y).prod =
      ∑ i : Fin m → Fin N, ∏ x, Y x (i x) (i ((List.finRange m).formPerm x)) := by
  rw [sum_prod_entries_eq_permTrace, StrandChord.permTrace_eq_prod_lists _ _ _ _
    (comp := fun _ => (0 : Fin 1)) (o := fun _ => List.finRange m)
    (fun a i => by simp [Subsingleton.elim i 0]) (fun _ => List.nodup_finRange m)
    (fun _ => List.ne_nil_of_length_pos (by rwa [List.length_finRange])) fun _ => ?_]
  · rw [Fin.prod_univ_one]
  · refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
    rw [List.getElem_map, List.formPerm_apply_getElem _ (List.nodup_finRange m),
      List.getElem_rotate]

/-- The number of labellings that are constant on the cycles of a permutation. -/
theorem sum_prod_ite_eq_pow {m N : ℕ} (σ : Equiv.Perm (Fin m)) :
    ∑ i : Fin m → Fin N, ∏ x, (if i x = i (σ x) then (1 : k) else 0) =
      (N : k) ^ Fintype.card (Cycles σ) := by
  have h := sum_prod_entries_eq_permTrace σ fun _ => (1 : Matrix (Fin N) (Fin N) k)
  simp only [Matrix.one_apply] at h
  rw [h, permTrace]
  refine (Finset.prod_congr rfl fun q _ => ?_).trans ((Finset.prod_const _).trans
    (congrArg _ Finset.card_univ))
  induction q using Quotient.inductionOn with
  | h a =>
    show cycleTrace _ _ _ _ = _
    rw [cycleTrace, orbitProd]
    simp

/-- The state sum of a word for matrices whose tensor exchanges two vectors. -/
theorem sum_trace_prod_eq_pow {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) (hw : 0 < w.length)
    {N d : ℕ} (M : Fin d → Matrix (Fin N) (Fin N) k)
    (hM : ∀ i j i' j', ∑ a, M a i j * M a i' j' = if i = j' ∧ j = i' then 1 else 0)
    {s : Finset ℕ} (hs : ∀ a ∈ w, a ∈ s) (hs' : ∀ a ∈ s, a ∈ w) :
    ∑ σ : s → Fin d, Matrix.trace
        ((List.finRange w.length).map fun x => M (σ ⟨w.get x, hs _ (List.get_mem w x)⟩)).prod =
      (N : k) ^ Fintype.card (Cycles ((List.finRange w.length).formPerm *
        (chordPartner_involutive h).toPerm)) := by
  set c := (List.finRange w.length).formPerm
  set τ := (chordPartner_involutive h).toPerm
  set g : Fin w.length → s := fun x => ⟨w.get x, hs _ (List.get_mem w x)⟩ with hg
  rw [← sum_prod_ite_eq_pow]
  simp only [trace_prod_finRange hw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ σ : s → Fin d, ∏ x, M (σ (g x)) (i x) (i (c x)) =
      ∏ l, ∏ x with g x = l, M (σ l) (i x) (i (c x)) := fun σ => by
    rw [← Finset.prod_fiberwise _ g]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun x hx => by
      rw [(Finset.mem_filter.mp hx).2]
  refine (Finset.sum_congr rfl fun σ _ => h1 σ).trans ?_
  rw [← Fintype.prod_sum fun (l : s) (a : Fin d) => ∏ x with g x = l, M a (i x) (i (c x)),
    ← Finset.prod_fiberwise _ g]
  refine Finset.prod_congr rfl fun l _ => ?_
  obtain ⟨x, hx⟩ := List.mem_iff_get.mp (hs' l l.2)
  have hτ := (chordPartner_spec h x _).mp rfl
  have hf : (Finset.univ.filter fun y => g y = l) = {x, chordPartner w x} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      and_iff_right (Finset.mem_univ y), Subtype.ext_iff, hg, ← hx]
    refine ⟨fun hy => or_iff_not_imp_left.mpr fun hyx =>
      ((chordPartner_spec h x y).mpr ⟨hyx, hy⟩).symm, ?_⟩
    rintro (rfl | rfl)
    · rfl
    · exact hτ.2
  have hne : x ∉ ({chordPartner w x} : Finset _) := fun e => hτ.1 (Finset.mem_singleton.mp e).symm
  have hττ : τ (chordPartner w x) = x := chordPartner_involutive h x
  have hτx : τ x = chordPartner w x := rfl
  rw [hf, Finset.prod_insert hne, Finset.prod_singleton]
  simp only [Finset.prod_insert hne, Finset.prod_singleton]
  refine (hM _ _ _ _).trans ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hττ, hτx]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr (by rw [and_comm, eq_comm]) rfl rfl

/-- The permutation of the state sum has one cycle exactly when smoothing all chords of the word
leaves one circle. -/
theorem card_cycles_eq_one_iff {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) (hw : 0 < w.length) :
    Fintype.card (Cycles ((List.finRange w.length).formPerm *
        (chordPartner_involutive h).toPerm)) = 1 ↔
      ∀ x y, (smoothingPerm w h).SameCycle x y := by
  set c := (List.finRange w.length).formPerm with hc
  set τ := (chordPartner_involutive h).toPerm with hτ
  have hττ : τ⁻¹ = τ := Equiv.ext fun x => by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (chordPartner_involutive h x).symm
  have he : (c * τ)⁻¹ = τ * smoothingPerm w h * τ⁻¹ := by
    rw [smoothingPerm, ← hc, ← hτ, mul_inv_rev, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, hττ]
  have hcyc : ∀ x y, (c * τ).SameCycle x y ↔ (smoothingPerm w h).SameCycle (τ⁻¹ x) (τ⁻¹ y) :=
    fun x y => by rw [← Equiv.Perm.sameCycle_inv, he, Equiv.Perm.sameCycle_conj]
  rw [Fintype.card_eq_one_iff_nonempty_unique]
  constructor
  · rintro ⟨u⟩ x y
    have := (hcyc (τ x) (τ y)).mp
      (Quotient.exact (Subsingleton.elim (α := Cycles (c * τ)) ⟦τ x⟧ ⟦τ y⟧))
    simpa using this
  · intro H
    refine ⟨⟨⟨⟦⟨0, hw⟩⟧⟩, fun q => ?_⟩⟩
    induction q using Quotient.inductionOn with
    | h a => exact Quotient.sound ((hcyc _ _).mpr (H _ _))

/-- **The weight of a chord diagram for the Lie algebra of all endomorphisms** is a power of the
dimension, the first power exactly when smoothing all chords leaves one circle. -/
theorem exists_lieWeightSystem_end_eq_pow {w : Fin 1 → List ℕ} (hw : ChordDiagram.IsCode w) :
    ∃ c : ℕ, (c = 1 ↔ ∀ x y, (smoothingPerm (w 0) (count_eq_two_of_isCode hw)).SameCycle x y) ∧
      ∀ {N d : ℕ} (b : Module.Basis (Fin d) k (Module.End k (Fin N → k)))
        (hb : ∀ i j, traceForm k (Module.End k (Fin N → k)) (Fin N → k) (b i) (b j) =
          if i = j then 1 else 0),
        ChordDiagram.lieWeightSystem _ (traceForm_lieInvariant k _ (Fin N → k)) b hb LieHom.id 1
          (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk w hw)) = (N : k) ^ c := by
  have h := count_eq_two_of_isCode hw
  have hs' : ∀ a ∈ (ChordDiagram.flat w).toFinset, a ∈ w 0 := fun a ha => by
    obtain ⟨c, hc⟩ := ChordDiagram.mem_flat.mp (List.mem_toFinset.mp ha)
    rwa [Subsingleton.elim c 0] at hc
  rcases Nat.eq_zero_or_pos (w 0).length with h0 | h0
  · refine ⟨1, iff_of_true rfl fun x => absurd x.isLt (by omega), fun b hb => ?_⟩
    have : IsEmpty ↥(ChordDiagram.flat w).toFinset := ⟨fun a =>
      List.ne_nil_of_mem (hs' a a.2) (List.length_eq_zero_iff.mp h0)⟩
    rw [StrandChord.ChordAlgebra.lieWeightSystem_of_code, Fintype.sum_unique, Fin.prod_univ_one,
      ChordDiagram.stateOps, List.length_eq_zero_iff.mp h0]
    simp
  · refine ⟨_, card_cycles_eq_one_iff h h0, fun {N d} b hb => ?_⟩
    have hM : ∀ i j i' j', ∑ a, LinearMap.toMatrixAlgEquiv' (b a) i j *
        LinearMap.toMatrixAlgEquiv' (b a) i' j' = if i = j' ∧ j = i' then 1 else 0 := by
      intro i j i' j'
      have := congrFun (sum_smul_of_orthonormal hb (LinearMap.proj i) (Pi.single j 1)
        (Pi.single j' 1)) i'
      simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.proj_apply, smul_eq_mul] at this
      simp only [LinearMap.toMatrixAlgEquiv'_apply]
      rw [this, Pi.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, ← ite_and]
      exact if_congr (by rw [and_comm, eq_comm (a := i')]) rfl rfl
    have hs : ∀ a ∈ w 0, a ∈ (ChordDiagram.flat w).toFinset := fun a ha =>
      List.mem_toFinset.mpr (ChordDiagram.mem_flat.mpr ⟨0, ha⟩)
    rw [StrandChord.ChordAlgebra.lieWeightSystem_of_code]
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (sum_trace_prod_eq_pow h h0
      (fun a => LinearMap.toMatrixAlgEquiv' (b a)) hM hs hs')
    rw [Fin.prod_univ_one, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin N)),
      LinearMap.toMatrix_eq_toMatrix']
    refine congrArg Matrix.trace ((map_list_prod LinearMap.toMatrixAlgEquiv' _).trans
      (congrArg List.prod (List.ext_getElem (by simp [ChordDiagram.stateOps]) fun n h₁ h₂ => ?_)))
    simp only [ChordDiagram.stateOps, List.getElem_map, List.getElem_finRange]
    rw [dif_pos (hs _ (List.getElem_mem _))]
    rfl

end Jacobi

end
