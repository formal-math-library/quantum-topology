/-
A four-manifold which is cut along the middles of two necks is one part closed by the other one.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Composite
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.JoinedHalves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.NeckEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Tubes

/-!
# Parts which close one another

A four-manifold which is cut along the middles of two necks with one slice consists of two parts:
the manifold is the first part, closed by the second one.

* `FurtherProofs.MonopoleKnot.exists_isClosure_of_isCut`: one part, closed by the other one.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

section Closure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] [T2Space M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {K : FramedSlice}
  {L : Bordism (Fin.cons K Y) (Fin.cons K Y')} {R : Bordism (fun _ : Fin 1 => K) fun _ => K}
  {c c' : OpenPartialHomeomorph (ℝ × K.Slice) M} {U V : Set M} {e : ∀ i, ℝ × (Y i).Slice → M}
  {e' : ∀ i, ℝ × (Y' i).Slice → M} {a : OpenPartialHomeomorph L.Space M}
  {b : OpenPartialHomeomorph R.Space M}

/-- A manifold which is cut along two necks with the slice `K` is one part closed by the other. -/
theorem exists_isClosure_of_isCut (h : IsCut (fun _ : Unit => c) (fun _ : Unit => c') V U)
    (hc : K.metric.cylinder.IsPositive T c) (hc' : K.metric.cylinder.IsPositive T c')
    (hne : ∀ y y', c (0, y) ≠ c' (0, y'))
    (hL : L.IsEmbedded T U (consEnd (halfEarly c) e) (consEnd (halfLate c') e') a)
    (hR : R.IsEmbedded T V (fun _ => halfEarly c') (fun _ => halfLate c) b)
    (hM : ∀ x : M, ∃ y ∈ connectedComponent x, (∃ i, ∃ p : ℝ × (Y i).Slice, p.1 < 0 ∧ e i p = y) ∨
      ∃ i, ∃ p : ℝ × (Y' i).Slice, 0 < p.1 ∧ e' i p = y) :
    ∃ (X : Bordism Y Y') (j : _) (j' : _) (f : _),
      X.IsClosure L R j j' ∧ X.IsEmbedded T univ e e' f := by
  have h0 (y : K.Slice) : ((0 : ℝ), y) ∈ c.source := (h.source_eq ()).ge ⟨by simp, trivial⟩
  have h0' (y : K.Slice) : ((0 : ℝ), y) ∈ c'.source := (h.source_eq' ()).ge ⟨by simp, trivial⟩
  have h1 (i) {p} (hp : p.1 < 0) : (L.incoming i).map p ∈ (L.incoming i).map.target :=
    (L.incoming i).map.map_source (((L.incoming i).mem_source_map p).2 (by linarith))
  have h2 (i) {p} (hp : 0 < p.1) : (L.outgoing i).map p ∈ (L.outgoing i).map.target :=
    (L.outgoing i).map.map_source (((L.outgoing i).mem_source_map p).2 (by linarith))
  have hJ := isJoined_of_halves (κ := Bool) (L := L.Space) (R := R.Space) (M := M)
    (Φ := fun b => bif b then L.outgoingEnd 0 else L.incomingEnd 0)
    (Φ' := fun b => bif b then R.incomingEnd 0 else R.outgoingEnd 0)
    (g := Bool.rec (.refl K.Slice) (.refl K.Slice)) (a := a) (a' := b)
    (c := Bool.rec (fun p : ℝ × K.Slice => c p) (fun p : ℝ × K.Slice => c' p))
    ⟨?_, ?_, Bool.rec (neg_neg 1).symm rfl, Bool.rec (MetricFrame.isIdentification_refl_iff.2 rfl)
      (MetricFrame.isIdentification_refl_iff.2 rfl)⟩ hL.toIsPositive hR.toIsPositive hL.source_eq
        hR.source_eq (by rw [hL.target_eq, hR.target_eq]; exact h.disjoint.symm) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨X, j, j', i, hX, hi, his, hit, hj, -⟩ := Bordism.exists_isClosure
      hL.toIsPositive hR.toIsPositive hL.source_eq hR.source_eq hJ fun x => by
        obtain ⟨y, hy, ⟨i, p, hp, rfl⟩ | ⟨i, p, hp, rfl⟩⟩ := hM x
        · exact ⟨_, hy, .inl ⟨i, _, h1 i.succ hp, hL.incoming i.succ p hp⟩⟩
        · exact ⟨_, hy, .inr ⟨i, _, h2 i.succ hp, hL.outgoing i.succ p hp⟩⟩
    refine ⟨X, j, j', i.symm, hX, ⟨hi.symm, hit, his, fun k p hp => ?_, fun k p hp => ?_⟩⟩
    · rw [hX.incoming k p hp, hj, i.left_inv (his.ge trivial)]
      · exact hL.incoming k.succ p hp
      · exact disjoint_left.1 (L.isEndSystem.disjoint (i := .inl k.succ) (j := .inl 0) (by simp))
          (h1 k.succ hp)
      · exact disjoint_left.1 (L.isEndSystem.disjoint (i := .inl k.succ) (j := .inr 0) (by simp))
          (h1 k.succ hp)
    · rw [hX.outgoing k p hp, hj, i.left_inv (his.ge trivial)]
      · exact hL.outgoing k.succ p hp
      · exact disjoint_left.1 (L.isEndSystem.disjoint (i := .inr k.succ) (j := .inl 0) (by simp))
          (h2 k.succ hp)
      · exact disjoint_left.1 (L.isEndSystem.disjoint (i := .inr k.succ) (j := .inr 0) (by simp))
          (h2 k.succ hp)
  · have h3 := L.isEndSystem.disjoint (i := .inl 0) (j := .inr 0) (by simp)
    exact Bool.rec (Bool.rec (absurd rfl) fun _ => h3) (Bool.rec (fun _ => h3.symm) (absurd rfl))
  · have h3 := R.isEndSystem.disjoint (i := .inl 0) (j := .inr 0) (by simp)
    exact Bool.rec (Bool.rec (absurd rfl) fun _ => h3.symm) (Bool.rec (fun _ => h3) (absurd rfl))
  · exact Bool.rec (fun y => isLocalDiffeomorphAt_of_symm_contMDiffOn c hc.contMDiffOn
      hc.contMDiffOn_symm (h0 y)) fun y => isLocalDiffeomorphAt_of_symm_contMDiffOn c'
        hc'.contMDiffOn hc'.contMDiffOn_symm (h0' y)
  · rintro ⟨_ | _, y⟩ ⟨_ | _, y'⟩ hy
    · exact congrArg (Sigma.mk false) (Prod.ext_iff.1 (c.injOn (h0 y) (h0 y') hy)).2
    · exact absurd hy (hne _ _)
    · exact absurd hy.symm (hne _ _)
    · exact congrArg (Sigma.mk true) (Prod.ext_iff.1 (c'.injOn (h0' y) (h0' y') hy)).2
  · rw [hL.target_eq, hR.target_eq, union_comm, h.compl_eq, iUnion_const, iUnion_const, union_comm,
      union_eq_iUnion]
    exact iUnion_congr (Bool.rec rfl rfl)
  · exact Bool.rec (fun s y hs => (hL.incoming 0 (-1 * s, y) (by linarith)).trans
      (congrArg (fun t => c (t, y)) (show (1 - -1 * s)⁻¹ / 2 = - -1 * (1 + s)⁻¹ / 2 by simp)))
        fun s y hs => (hL.outgoing 0 (1 * s, y) (by linarith)).trans (congrArg (fun t => c' (t, y))
          (show -(1 + 1 * s)⁻¹ / 2 = -1 * (1 + s)⁻¹ / 2 by simp))
  · exact Bool.rec (fun s y hs => (hR.outgoing 0 (- -1 * s, y) (by linarith)).trans
      (congrArg (fun t => c (t, y)) (show -(1 + - -1 * s)⁻¹ / 2 = -1 * (1 + s)⁻¹ / 2 by simp)))
        fun s y hs => (hR.incoming 0 (-1 * s, y) (by linarith)).trans (congrArg (fun t => c' (t, y))
          (show (1 - -1 * s)⁻¹ / 2 = 1 * (1 + s)⁻¹ / 2 by simp))

end Closure

end FurtherProofs.MonopoleKnot
