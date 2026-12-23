import Canon.Lemmas.Lie.TwistedRMatrix.GradedStep
import Canon.Lemmas.Lie.TwistedRMatrix.Lines

/-!
# Partners of weight vectors

A family of operators with the equations of a trigonometric r-matrix has a torus that is invariant
in degree zero. The partner of a vector of nonzero weight in `one` is zero or a vector of another
weight of the same degree, and the two weights, as elements of the torus, are partners in degree
zero.

## Main results

* `LieAlgebra.IsLoopTorus.map_mem`: the torus is invariant.
* `LieAlgebra.IsLoopTorus.exists_partner`: partners of weight vectors.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.BelavinDrinfeld

namespace LieAlgebra.IsLoopTorus

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {h : LieSubalgebra K L} {N : ℕ} {V : ℤ → Submodule K L}
  {F : ℤ → Module.End K L} {m n : ℤ} {s t e f u v x : L}

variable (hV : IsLoopTorus N V h)
include hV

omit [CharZero K] in
/-- An element of degree zero orthogonal to the vectors of nonzero weight lies in the torus. -/
theorem mem_of_forall_killingForm (hx : x ∈ V 0)
    (h0 : ∀ t ∈ h, t ≠ 0 → ∀ e ∈ loopWeight V h t 0, killingForm K L x e = 0) : x ∈ h := by
  refine hV.mem_of_lie_eq_zero x hx fun k hk ↦ hV.grading.eq_zero_of_orthogonal
    (IsKilling.killingForm_nondegenerate K L)
    (by simpa using hV.grading.lie_mem (hV.le_zero k hk) hx) fun y hy ↦ ?_
  rw [neg_zero] at hy
  refine hV.induction_degree (p := fun y ↦ killingForm K L ⁅k, x⁆ y = 0) (by simp)
    (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) (fun t ht e he ↦ ?_) hy
  rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply,
    (mem_loopWeight.1 he).2 k hk, map_smul, smul_eq_mul, neg_eq_zero]
  by_cases ht0 : t = 0
  · rw [ht0, map_zero, LinearMap.zero_apply, zero_mul]
  · rw [h0 t ht ht0 e he, mul_zero]

variable (hH : IsFramedBy h V F) (hF : IsLoopCayley (killingForm K L) N V F)
include hH hF

/-- The image of a vector of `one` of nonzero weight in degree zero is orthogonal to the torus. -/
theorem killingForm_map_eq_zero (ht : t ∈ h) (ht0 : t ≠ 0) (he : e ∈ loopWeight V h t 0)
    (he1 : e ∈ loopOne V F 0) (hx : x ∈ h) : killingForm K L x (F 0 e) = 0 := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  set S : Submodule K L := Submodule.span K
    {z | ∃ x ∈ loopUpper V F 0, ∃ y ∈ loopOne V F 0, ⁅x, y⁆ = z}
  have hx0 : x ∈ loopWeight V h 0 0 := hV.mem_loopWeight_zero.2 hx
  have hSorth : ∀ z ∈ S, killingForm K L x z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
    | mem z hz =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hz
      have hu' := hV.mem_iSup_inf_loopWeight (hH.lie_upper · · 0) (IsLoopCayley.upper_le _) hu
      have hv' := hV.mem_iSup_inf_loopWeight (hH.lie_one · · 0) inf_le_left hv
      clear hu hv
      induction hu' using Submodule.iSup_induction' with
      | zero => simp
      | add a b _ _ ha hb => rw [add_lie, map_add, ha, hb, add_zero]
      | mem s u hu =>
        induction hv' using Submodule.iSup_induction' with
        | zero => simp
        | add a b _ _ ha hb => rw [lie_add, map_add, ha, hb, add_zero]
        | mem r v hv =>
          have huv := hV.lie_mem_loopWeight hu.2 hv.2
          rw [add_zero] at huv
          by_cases hsr : (s : L) + r = 0
          · have hr : (r : L) = -s := eq_neg_of_add_eq_zero_right hsr
            have hv2 : v ∈ loopWeight V h (-(s : L)) (-0) := by rw [neg_zero, ← hr]; exact hv.2
            rw [hV.lie_eq_smul s.2 hu.2 hv2, map_smul, smul_eq_mul, mul_eq_zero]
            by_cases hs : (s : L) = 0
            · exact Or.inr (by rw [hs, map_zero])
            · refine Or.inl ?_
              have hu1 := hV.mem_one_of_mem_upper hH hF s.2 hs hu.2 hu.1
              exact hF.form_one_upper hu1 (by simpa using IsLoopCayley.one_le_upper 0 hv.1)
          · exact hV.killingForm_eq_zero_of_add_ne_zero (zero_mem h) (add_mem s.2 r.2) hx0 huv
              (by rwa [zero_add])
  -- every vector of `one` of nonzero weight is in `S`
  obtain ⟨s, hs, hsu, hst⟩ : ∃ s ∈ h, s ∈ loopUpper V F 0 ∧ killingForm K L t s ≠ 0 := by
    by_contra! hall
    refine hV.killingForm_self_ne_zero (isLoopWeight_of_mem ht he he0) ht0 (hall t ht
      (IsLoopCayley.one_le_upper 0 (hF.mem_one_of_orthogonal
        (IsKilling.killingForm_nondegenerate K L) (hV.le_zero t ht) fun u hu ↦ ?_)))
    rw [neg_zero] at hu
    have hu' := hV.mem_iSup_inf_loopWeight (hH.lie_upper · · 0) (IsLoopCayley.upper_le _) hu
    clear hu
    induction hu' using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | mem r v hv =>
      by_cases hr : (r : L) = 0
      · have hv2 := hv.2
        rw [hr] at hv2
        exact hall v (hV.mem_loopWeight_zero.1 hv2) hv.1
      · exact hV.killingForm_eq_zero_of_add_ne_zero (zero_mem h) r.2 (hV.mem_loopWeight_zero.2 ht)
          hv.2 (by rwa [zero_add])
  have heS : e ∈ S := by
    rw [show e = (killingForm K L t s)⁻¹ • ⁅s, e⁆ by
      rw [(mem_loopWeight.1 he).2 s hs, inv_smul_smul₀ hst]]
    exact S.smul_mem _ (Submodule.subset_span ⟨s, hsu, e, he1, rfl⟩)
  -- `S` is invariant
  have hle : S ≤ S.map (F 0) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨x', hx', rfl⟩ := hF.exists_map_eq_of_mem_upper hx
    obtain ⟨y', hy', rfl⟩ := hF.exists_map_eq_of_mem_one hy
    refine ⟨⁅F 0 x', y'⁆ + ⁅x', F 0 y'⁆ - ⁅x', y'⁆, ?_, ?_⟩
    · exact sub_mem (add_mem (Submodule.subset_span ⟨_, hF.map_mem_upper hx', y', hy', rfl⟩)
        (Submodule.subset_span ⟨x', hx', _, hF.map_mem_eigen hy', rfl⟩))
        (Submodule.subset_span ⟨x', hx', y', hy', rfl⟩)
    · have := hF.lie_map (IsLoopCayley.upper_le 0 hx') hy'.1
      rw [add_zero] at this
      exact this.symm
  have hmap : S.map (F 0) = S :=
    (Submodule.eq_of_le_of_finrank_le hle (Submodule.finrank_map_le _ _)).symm
  exact hSorth _ (hmap ▸ Submodule.mem_map_of_mem heS)

/-- The torus is invariant in degree zero. -/
theorem map_mem (hx : x ∈ h) : F 0 x ∈ h := by
  have hx0 := hV.le_zero x hx
  refine hV.mem_of_forall_killingForm (hF.map_mem hx0) fun t ht ht0 e he ↦ ?_
  have hxe : killingForm K L x e = 0 := hV.killingForm_eq_zero_of_add_ne_zero (zero_mem h) ht
    (hV.mem_loopWeight_zero.2 hx) he (by rwa [zero_add])
  have h1 := hF.form_map hx0 (y := e) (by rw [neg_zero]; exact he.1)
  rw [hxe, neg_zero] at h1
  suffices h2 : killingForm K L x (F 0 e) = 0 by rwa [h2, add_zero] at h1
  rcases hV.mem_one_or_zero hH hF ht ht0 he with hb | hb
  · exact hV.killingForm_map_eq_zero hH hF ht ht0 he hb hx
  · have := hV.reverse.killingForm_map_eq_zero hH.dual hF.dual (t := t) ht ht0 (e := e) he
      (by rw [loopOne, IsLoopCayley.eigen_dual, sub_self, neg_zero]; exact hb) hx
    simp only [neg_zero, LinearMap.sub_apply, Module.End.one_apply, map_sub, hxe] at this
    simpa using this

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] [IsKilling K L] hH hF in
/-- The pair of an element of the torus in degree zero. -/
theorem isLoopPair_map (hx : x ∈ h) : IsLoopPair V F 0 (F 0 x) (F 0 x - x) := by
  simpa [IsLoopPair] using And.intro (hV.le_zero x hx) (Eq.refl (F 0 x))

/-- A weight of the partner of a weight vector is the partner of its weight. -/
theorem isLoopPair_of_mem (ht : t ∈ h) (hu : u ∈ loopWeight V h t n) (hv : v ∈ loopOne V F n)
    (hp : IsLoopPair V F n u v) (hs : s ∈ h)
    (hne : ∃ w ∈ loopWeight V h (-s) (-n), killingForm K L v w ≠ 0) : IsLoopPair V F 0 t s := by
  obtain ⟨w, hw, hvw⟩ := hne
  have key : ∀ k ∈ h, killingForm K L s (F 0 k - k) = killingForm K L t (F 0 k) := by
    intro k hk
    have hFk := hV.map_mem hH hF hk
    have h1 := (hV.isLoopPair_map hk).lie hF hp
    rw [zero_add, (mem_loopWeight.1 hu).2 _ hFk] at h1
    have h2 := IsLoopPair.unique (hH.lie_one _ (sub_mem hFk hk) n v hv)
      ((loopOne V F n).smul_mem _ hv) h1 (hp.smul _)
    have h3 := congrArg (fun z ↦ killingForm K L z w) h2
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
    rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply,
      (mem_loopWeight.1 hw).2 _ (sub_mem hFk hk), map_smul, smul_eq_mul, map_neg,
      LinearMap.neg_apply, neg_mul, neg_neg] at h3
    exact mul_right_cancel₀ hvw h3
  have hts := sub_mem ht hs
  refine ⟨hV.le_zero _ hts, hV.eq_of_forall_killingForm (hV.map_mem hH hF hts) ht fun k hk ↦ ?_⟩
  have h1 := hF.form_map (hV.le_zero _ hts) (y := k) (by rw [neg_zero]; exact hV.le_zero k hk)
  have h2 := key k hk
  rw [neg_zero] at h1
  simp only [map_sub, LinearMap.sub_apply] at h1 h2 ⊢
  linear_combination h1 + h2

omit hH in
/-- Two weights with the same partner in degree zero are equal. -/
theorem eq_of_isLoopPair {s' : L} (hs : IsLoopWeight V h s m) (hs' : IsLoopWeight V h s' n)
    (hp : IsLoopPair V F 0 t s) (hp' : IsLoopPair V F 0 t s') : s = s' := by
  have e1 := hp.form hF (by rw [neg_zero]; exact hp)
  have e2 := hp.form hF (by rw [neg_zero]; exact hp')
  have e3 := hp'.form hF (by rw [neg_zero]; exact hp')
  obtain ⟨q, -, hq, hq0⟩ := hV.exists_rat_killingForm_self (sub_mem hs.1 hs'.1) fun r i hr ↦ by
    obtain ⟨a, ha⟩ := hV.exists_rat_killingForm hs hr
    obtain ⟨b, hb⟩ := hV.exists_rat_killingForm hs' hr
    exact ⟨a - b, by rw [map_sub, ha, hb, Rat.cast_sub]⟩
  refine sub_eq_zero.1 (hq0 ?_)
  have h0 : killingForm K L (s - s') (s - s') = 0 := by
    have h1 := LieModule.traceForm_comm K L L s' s
    simp only [map_sub, LinearMap.sub_apply]
    change killingForm K L s' s = killingForm K L s s' at h1
    linear_combination -e1 + 2 * e2 - e3 - h1
  rw [hq] at h0
  exact_mod_cast h0

/-- The partner of a weight vector in `one` is zero or a weight vector, and the two weights are
partners in degree zero. -/
theorem exists_partner (ht : t ∈ h) (hu : u ∈ loopWeight V h t n) (hv : v ∈ loopOne V F n)
    (hp : IsLoopPair V F n u v) (hv0 : v ≠ 0) :
    ∃ s ∈ h, v ∈ loopWeight V h s n ∧ IsLoopPair V F 0 t s := by
  have hnd := IsKilling.killingForm_nondegenerate K L
  have key : ∀ {s : L}, s ∈ h → ∀ w ∈ loopWeight V h s (-n), killingForm K L v w ≠ 0 →
      IsLoopWeight V h (-s) n ∧ IsLoopPair V F 0 t (-s) := fun {s} hs w hw hvw ↦ by
    have h1 := hV.isLoopWeight_neg (isLoopWeight_of_mem hs hw fun h0 ↦ hvw (by rw [h0, map_zero]))
    rw [neg_neg] at h1
    exact ⟨h1, hV.isLoopPair_of_mem hH hF ht hu hv hp (neg_mem hs)
      ⟨w, by rwa [neg_neg], hvw⟩⟩
  obtain ⟨s, hs, w, hw, hvw⟩ : ∃ s ∈ h, ∃ w ∈ loopWeight V h s (-n), killingForm K L v w ≠ 0 := by
    by_contra! h0
    refine hv0 (hV.grading.eq_zero_of_orthogonal hnd hv.1 fun y hy ↦ ?_)
    exact hV.induction_degree (p := fun y ↦ killingForm K L v y = 0) (by simp)
      (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero]) h0 hy
  obtain ⟨h1, h2⟩ := key hs w hw hvw
  refine ⟨-s, neg_mem hs, mem_loopWeight.2 ⟨hv.1, fun k hk ↦ ?_⟩, h2⟩
  refine hV.grading.eq_of_form hnd (by simpa using hV.grading.lie_mem (hV.le_zero k hk) hv.1)
    ((V n).smul_mem _ hv.1) fun y hy ↦ ?_
  refine hV.induction_degree (p := fun y ↦ killingForm K L ⁅k, v⁆ y =
    killingForm K L (killingForm K L (-s) k • v) y) (by simp)
    (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb]) (fun r hr w' hw' ↦ ?_) hy
  rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply,
    (mem_loopWeight.1 hw').2 k hk, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul]
  by_cases hvw' : killingForm K L v w' = 0
  · rw [hvw', mul_zero, mul_zero, neg_zero]
  · obtain ⟨h1', h2'⟩ := key hr w' hw' hvw'
    rw [neg_injective (hV.eq_of_isLoopPair hF h1 h1' h2 h2'), map_neg, LinearMap.neg_apply, neg_mul]

end LieAlgebra.IsLoopTorus
