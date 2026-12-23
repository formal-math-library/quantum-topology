/-
Finitely many disjoint arcs of the plane are segments of one line up to a homeomorphism.
-/
import Canon.Lemmas.Jordan.ArcIsotopy

/-!
# Straightening a family of disjoint arcs

Finitely many pairwise disjoint arcs of the plane lie on one arc which runs through them in the
given order and in the given directions: a union of disjoint compact logarithmically trivial sets
does not separate the plane, so the chain can be prolonged from the last end point to the next
arc.  Straightening this arc carries the family onto intervals of the real axis, in this order,
by a homeomorphism of the plane which moves no point outside a disc.

## Main statements

* `Jordan.exists_isArc_chain`: the arc through the family.
* `Jordan.exists_homeomorph_straighten_arcs`: the straightening.
-/

open Set Metric ContinuousLog

noncomputable section

namespace Jordan

/-- The union of two disjoint closed logarithmically trivial sets is logarithmically trivial. -/
theorem IsLogTrivial.union {X : Type*} [TopologicalSpace X] {A B : Set X} (hA : IsLogTrivial A)
    (hB : IsLogTrivial B) (hAc : IsClosed A) (hBc : IsClosed B) (h : Disjoint A B) :
    IsLogTrivial (A ∪ B) := fun f hf hf0 =>
  HasLogOn.union hAc hBc (by rw [h.inter_eq]; exact isPreconnected_empty)
    (hA f (hf.mono subset_union_left) fun z hz => hf0 z (Or.inl hz))
    (hB f (hf.mono subset_union_right) fun z hz => hf0 z (Or.inr hz))

/-- The empty set is logarithmically trivial. -/
theorem isLogTrivial_empty {X : Type*} [TopologicalSpace X] : IsLogTrivial (∅ : Set X) :=
  fun _ _ _ => ⟨fun _ => 0, continuousOn_empty _, fun _ h => h.elim⟩

/-- The end point of an arc is reached by an arc which avoids the arc and a closed set that does
not contain the point. -/
theorem IsArc.exists_isArc_compl_union {α F : Set ℂ} {p q : ℂ} (hα : IsArc α p q)
    (hF : IsClosed F) (hp : p ∉ F) :
    ∃ x ∈ (α ∪ F)ᶜ, ∃ A, IsArc A x p ∧ A ⊆ (α ∪ F)ᶜ ∪ {p} := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl p hp
  obtain ⟨x, hx, A, hA, hAsub⟩ := hα.exists_isArc_compl hε
  refine ⟨x, ?_, A, hA, fun z hz => ?_⟩
  · rintro (h | h)
    exacts [hx h, hball (hAsub hA.left_mem).2 h]
  · rcases (hAsub hz).1 with h | h
    · exact Or.inl fun h' => h'.elim h (hball (hAsub hz).2)
    · exact Or.inr h

/-- Two disjoint arcs off a compact logarithmically trivial set lie on an arc off it, which runs
through the first one and then through the second one. -/
theorem IsArc.exists_join {A B F : Set ℂ} {a b c d : ℂ} (hA : IsArc A a b) (hB : IsArc B c d)
    (hAB : Disjoint A B) (hF : IsLogTrivial F) (hFc : IsCompact F) (hAF : Disjoint A F)
    (hBF : Disjoint B F) :
    ∃ C, IsArc C a d ∧ A ⊆ C ∧ B ⊆ C ∧ Disjoint C F := by
  have hABF : Disjoint (A ∪ B) F := hAF.union_left hBF
  set U := A ∪ B ∪ F
  have hU : IsLogTrivial U := (hA.isLogTrivial.union hB.isLogTrivial hA.isClosed hB.isClosed
    hAB).union hF (hA.isClosed.union hB.isClosed) hFc.isClosed hABF
  have hUc : IsCompact U := (hA.isCompact.union hB.isCompact).union hFc
  have hcU : c ∈ U := Or.inl (Or.inr hB.left_mem)
  have hbc : b ≠ c := fun h => disjoint_left.1 hAB hA.right_mem (h ▸ hB.left_mem)
  have hpb : ∃ x ∈ Uᶜ, ∃ L, IsArc L x b ∧ L ⊆ Uᶜ ∪ {b} := by
    have h := hA.symm.exists_isArc_compl_union (hB.isClosed.union hFc.isClosed) fun h => h.elim
      (disjoint_left.1 hAB hA.right_mem) (disjoint_left.1 hAF hA.right_mem)
    rwa [show A ∪ (B ∪ F) = U from (union_assoc _ _ _).symm] at h
  have hpc : ∃ x ∈ Uᶜ, ∃ L, IsArc L x c ∧ L ⊆ Uᶜ ∪ {c} := by
    have h := hB.exists_isArc_compl_union (hA.isClosed.union hFc.isClosed) fun h => h.elim
      (fun h => disjoint_left.1 hAB h hB.left_mem) (disjoint_left.1 hBF hB.left_mem)
    rwa [show B ∪ (A ∪ F) = U by rw [← union_assoc, union_comm B A]] at h
  obtain ⟨L, hL, hLsub⟩ := exists_isArc_subset_union_pair hUc.isClosed.isOpen_compl
    (hU.isPreconnected_compl hUc) hbc (fun h => h (Or.inl (Or.inl hA.right_mem))) hpb hpc
  have hAL : A ∩ L = {b} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 ⟨hA.right_mem, hL.left_mem⟩)
    rcases hLsub hz.2 with h | rfl | h
    · exact absurd (Or.inl (Or.inl hz.1)) h
    · rfl
    · exact absurd (h ▸ hz.1) (disjoint_right.1 hAB hB.left_mem)
  have hALB : (A ∪ L) ∩ B = {c} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inr hL.right_mem, hB.left_mem⟩)
    rintro z ⟨hz | hz, hzB⟩
    · exact absurd hzB (disjoint_left.1 hAB hz)
    · rcases hLsub hz with h | rfl | h
      · exact absurd (Or.inl (Or.inr hzB)) h
      · exact absurd hzB (disjoint_left.1 hAB hA.right_mem)
      · exact h
  refine ⟨A ∪ L ∪ B, (hA.union hL hAL).union hB hALB, subset_union_left.trans subset_union_left,
    subset_union_right, disjoint_left.2 ?_⟩
  rintro z ((hz | hz) | hz)
  · exact disjoint_left.1 hAF hz
  · rcases hLsub hz with h | rfl | rfl
    · exact fun h' => h (Or.inr h')
    · exact disjoint_left.1 hAF hA.right_mem
    · exact disjoint_left.1 hBF hB.left_mem
  · exact disjoint_left.1 hBF hz

/-- **An arc through a family of disjoint arcs.**  Pairwise disjoint arcs `α i` from `a i` to
`b i` off a compact logarithmically trivial set `F` lie on an arc off `F` from the first point
`a 0` to the last point `b k`, whose initial piece up to `b i` contains `a i` and misses the
later arcs. -/
theorem exists_isArc_chain : ∀ {k : ℕ} (α : Fin (k + 1) → Set ℂ) (a b : Fin (k + 1) → ℂ),
    (∀ i, IsArc (α i) (a i) (b i)) → Pairwise (fun i j => Disjoint (α i) (α j)) →
    ∀ F, IsLogTrivial F → IsCompact F → (∀ i, Disjoint (α i) F) →
    ∃ A, IsArc A (a 0) (b (Fin.last k)) ∧ Disjoint A F ∧ (∀ i, α i ⊆ A) ∧
      ∀ i, ∃ A' ⊆ A, IsArc A' (a 0) (b i) ∧ a i ∈ A' ∧ ∀ j, i < j → Disjoint A' (α j) := by
  intro k
  induction k with
  | zero =>
    intro α a b hα hd F hF hFc hαF
    refine ⟨α 0, hα 0, hαF 0, fun i => by rw [Fin.fin_one_eq_zero i], fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    exact ⟨α 0, Subset.rfl, hα 0, (hα 0).left_mem,
      fun j hj => absurd (Fin.fin_one_eq_zero j) hj.ne'⟩
  | succ k ih =>
    intro α a b hα hd F hF hFc hαF
    set l := Fin.last (k + 1)
    have hne : ∀ i : Fin (k + 1), i.castSucc ≠ l := fun i => (Fin.castSucc_lt_last i).ne
    obtain ⟨A, hA, hAF, hαA, hinit⟩ := ih (fun i => α i.castSucc) (fun i => a i.castSucc)
      (fun i => b i.castSucc) (fun i => hα _)
      (fun i j hij => hd ((Fin.castSucc_injective _).ne hij)) (α l ∪ F)
      ((hα l).isLogTrivial.union hF (hα l).isClosed hFc.isClosed (hαF l))
      ((hα l).isCompact.union hFc) fun i => (hd (hne i)).union_right (hαF _)
    obtain ⟨hAl, hAF'⟩ := disjoint_union_right.1 hAF
    obtain ⟨C, hC, hAC, hlC, hCF⟩ := hA.exists_join (hα l) hAl hF hFc hAF' (hαF l)
    refine ⟨C, by simpa using hC, hCF, fun i => ?_, fun i => ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      exacts [(hαA i).trans hAC, hlC]
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · obtain ⟨A', hA'A, hA', hai, hdis⟩ := hinit i
        refine ⟨A', hA'A.trans hAC, by simpa using hA', hai, fun j hj => ?_⟩
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · exact hdis j (by simpa using hj)
        · exact hAl.mono_left hA'A
      · exact ⟨C, Subset.rfl, by simpa using hC, hlC (hα l).left_mem,
          fun j hj => absurd hj (Fin.le_last j).not_gt⟩

/-- An arc on the real axis is the interval between its end points. -/
theorem IsArc.eq_ofReal_Icc {A : Set ℂ} {u v : ℝ} (hA : IsArc A u v) (huv : u < v)
    (h : A ⊆ range ((↑) : ℝ → ℂ)) : A = ((↑) : ℝ → ℂ) '' Icc u v := by
  refine ((IsArc.of_Icc huv Complex.continuous_ofReal.continuousOn
    Complex.ofReal_injective.injOn).eq_of_subset hA ?_).symm
  rintro _ ⟨x, hx, rfl⟩
  have hpre := hA.isPreconnected.image Complex.re Complex.continuous_re.continuousOn
  obtain ⟨z, hz, e⟩ := hpre.ordConnected.out ⟨u, hA.left_mem, rfl⟩ ⟨v, hA.right_mem, rfl⟩ hx
  obtain ⟨y, rfl⟩ := h hz
  rw [← e]
  simpa using hz

/-- **Straightening disjoint arcs.**  A homeomorphism of the plane which moves no point outside a
disc carries finitely many pairwise disjoint arcs onto intervals of the real axis, in the given
order and directions. -/
theorem exists_homeomorph_straighten_arcs {k : ℕ} (α : Fin k → Set ℂ) (a b : Fin k → ℂ)
    (hα : ∀ i, IsArc (α i) (a i) (b i)) (hd : Pairwise fun i j => Disjoint (α i) (α j)) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (R : ℝ) (u v : Fin k → ℝ),
      (∀ z : ℂ, R ≤ ‖z‖ → Φ z = z) ∧ (∀ i, u i < v i) ∧ (∀ i j, i < j → v i < u j) ∧
      (∀ i, Φ (a i) = u i) ∧ (∀ i, Φ (b i) = v i) ∧
      ∀ i, Φ '' α i = ((↑) : ℝ → ℂ) '' Icc (u i) (v i) := by
  rcases k with _ | k
  · exact ⟨Homeomorph.refl ℂ, 0, Fin.elim0, Fin.elim0, fun _ _ => rfl, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨A, hA, -, hαA, hinit⟩ := exists_isArc_chain α a b hα hd ∅ isLogTrivial_empty
    isCompact_empty fun i => disjoint_empty _
  obtain ⟨R, hR, hAR⟩ := hA.isCompact.isBounded.subset_ball_lt 0 0
  set L : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (R : ℂ) (by exact_mod_cast hR.ne')
  have hball : L.symm '' A ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have := mem_ball_zero_iff.1 (hAR hz)
    simp [L, abs_of_pos hR, inv_mul_lt_one₀ hR, this]
  obtain ⟨g, s, t, -, hst, -, hgout, hgs, -, hgA⟩ :=
    (hA.image L.symm.continuous.continuousOn L.symm.injective.injOn).exists_homeomorph_eq_segment
      hball
  set Φ : ℂ ≃ₜ ℂ := (L.symm.trans g).trans L
  have hΦA : Φ '' A = ((↑) : ℝ → ℂ) '' Icc (R * s) (R * t) := by
    rw [show Φ '' A = L '' (g '' (L.symm '' A)) by simp only [image_image]; rfl, hgA, image_image,
      ← Set.image_mul_left_Icc hR.le hst.le, image_image]
    exact image_congr fun x _ => by simp [L]
  have hΦs : Φ (a 0) = ((R * s : ℝ) : ℂ) := by
    show L (g (L.symm (a 0))) = _
    rw [hgs]
    simp [L]
  have hreal : ∀ z ∈ A, Φ z = ((Φ z).re : ℂ) := fun z hz => by
    obtain ⟨x, -, e⟩ : Φ z ∈ ((↑) : ℝ → ℂ) '' Icc (R * s) (R * t) := hΦA ▸ mem_image_of_mem Φ hz
    rw [← e, Complex.ofReal_re]
  have hrange : ∀ {S : Set ℂ}, S ⊆ A → Φ '' S ⊆ range ((↑) : ℝ → ℂ) := fun hS =>
    (image_mono hS).trans (hΦA ▸ image_subset_range _ _)
  have hs_le : ∀ z ∈ A, R * s ≤ (Φ z).re := fun z hz => by
    obtain ⟨x, hx, e⟩ : Φ z ∈ ((↑) : ℝ → ℂ) '' Icc (R * s) (R * t) := hΦA ▸ mem_image_of_mem Φ hz
    rw [← e, Complex.ofReal_re]
    exact hx.1
  set u : Fin (k + 1) → ℝ := fun i => (Φ (a i)).re
  set v : Fin (k + 1) → ℝ := fun i => (Φ (b i)).re
  have haA : ∀ i, a i ∈ A := fun i => hαA i (hα i).left_mem
  have hbA : ∀ i, b i ∈ A := fun i => hαA i (hα i).right_mem
  have hinit' : ∀ i, u i < v i ∧ ∀ j, i < j → ∀ z ∈ α j, v i < (Φ z).re := fun i => by
    obtain ⟨A', hA'A, hA', hai, hdis⟩ := hinit i
    have hsv : R * s < v i := (hs_le _ (hbA i)).lt_of_ne fun e => hA'.ne <| Φ.injective <| by
      rw [hΦs, e, ← hreal _ (hbA i)]
    have himg : Φ '' A' = ((↑) : ℝ → ℂ) '' Icc (R * s) (v i) := by
      refine IsArc.eq_ofReal_Icc ?_ hsv (hrange hA'A)
      rw [← hΦs, show ((v i : ℝ) : ℂ) = Φ (b i) from (hreal _ (hbA i)).symm]
      exact hA'.image Φ.continuous.continuousOn Φ.injective.injOn
    refine ⟨?_, fun j hj z hz => ?_⟩
    · obtain ⟨x, hx, e⟩ : Φ (a i) ∈ ((↑) : ℝ → ℂ) '' Icc (R * s) (v i) :=
        himg ▸ mem_image_of_mem Φ hai
      have hle : u i ≤ v i := by
        simp only [u, ← e, Complex.ofReal_re]
        exact hx.2
      exact hle.lt_of_ne fun h => (hα i).ne (Φ.injective (by
        rw [hreal _ (haA i), hreal _ (hbA i)]
        exact congrArg Complex.ofReal h))
    · by_contra hle
      obtain ⟨w, hw, e⟩ : Φ z ∈ Φ '' A' := by
        rw [himg, hreal z (hαA j hz)]
        exact ⟨_, ⟨hs_le z (hαA j hz), not_lt.1 hle⟩, rfl⟩
      exact disjoint_left.1 (hdis j hj) hw (Φ.injective e ▸ hz)
  refine ⟨Φ, R, u, v, fun z hz => ?_, fun i => (hinit' i).1,
    fun i j hij => (hinit' i).2 j hij _ (hα j).left_mem, fun i => hreal _ (haA i),
    fun i => hreal _ (hbA i), fun i => ?_⟩
  · show L (g (L.symm z)) = z
    rw [hgout _ fun h => ?_, L.apply_symm_apply]
    have h1 : ‖L.symm z‖ < 1 := mem_ball_zero_iff.1 h
    simp [L, abs_of_pos hR, inv_mul_lt_one₀ hR] at h1
    linarith
  · refine IsArc.eq_ofReal_Icc ?_ (hinit' i).1 (hrange (hαA i))
    rw [show ((u i : ℝ) : ℂ) = Φ (a i) from (hreal _ (haA i)).symm,
      show ((v i : ℝ) : ℂ) = Φ (b i) from (hreal _ (hbA i)).symm]
    exact (hα i).image Φ.continuous.continuousOn Φ.injective.injOn

end Jordan
