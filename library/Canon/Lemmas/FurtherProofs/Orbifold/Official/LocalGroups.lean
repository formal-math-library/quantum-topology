/-
The orders of the local groups of a bifold.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Signs
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.DoublePoint

/-!
# The local groups of a bifold

The local group at a point of a bifold consists of the sign changes which fix the point in a chart.
These keep the unit fields in dimension three and the almost complex structures in dimension four.
So with such a field the local groups have order at most two.

## Main results

* `FurtherProofs.Orbifold.Official.isDoubleAt_iff`: the order of the local group.
* `FurtherProofs.Orbifold.Official.eq_one_or_eq_of_signAct`: sign changes which fix a vector.
* `FarTopology.Excision.OrbifoldField.isLocallyDouble`,
  `FarTopology.Excision.ComplexField.isLocallyDouble`: bifolds with fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  {y : Over A}

/-- Near a point only the sign changes which fix it return. -/
private theorem isDoubleAt_of_forall {s : Fin n → ℤˣ} (h : ∀ t ∈ signGroup (A.axes y.index),
    signAct t y.coord = y.coord → t = 1 ∨ t = s) : IsDoubleAt 𝓘(ℝ, Coord n) y := by
  have h1 : ∀ᶠ p in 𝓝 (y.coord, y.coord), ∀ t, signAct t p.1 = p.2 →
      signAct t y.coord = y.coord := eventually_all.2 fun t => by
    by_cases ht : signAct t y.coord = y.coord
    · exact .of_forall fun _ _ => ht
    · exact ((((continuous_signAct t).comp continuous_fst).continuousAt.ne_iff_eventually_ne
        (x := (y.coord, y.coord)) continuousAt_snd).1 ht).mono fun p hp e => (hp e).elim
  rw [nhds_prod_eq] at h1
  obtain ⟨W, hW, h1⟩ := eventually_prod_self_iff'.1 h1
  refine ⟨Over.coord ⁻¹' W ∩ {z : Over A | z.index = y.index}, inter_mem
    (Over.contMDiff_coord.continuous.continuousAt hW) ((Over.isOpen_index_eq _).mem_nhds rfl),
      fun (u : Over A) hu => ?_⟩
  refine (encard_le_encard (t := (fun t => Over.mk y.index (signAct t u.coord)) '' {1, s})
    ?_).trans ((encard_image_le _ _).trans ((encard_insert_le _ _).trans_eq ?_))
  · rintro (z : Over A) ⟨⟨hz, hzi⟩, hzu⟩
    have hui : u.index = y.index := hu.2
    have hzi' : z.index = y.index := hzi
    have e : A.chart u.index u.coord = A.chart z.index z.coord := hzu.symm
    rw [hui, hzi'] at e
    obtain ⟨t, ht, e⟩ := (A.chart_eq_iff _ _ (hui ▸ u.coord_mem) _ (hzi' ▸ z.coord_mem)).1 e
    refine ⟨t, h t ht (h1 _ hu.1 _ hz t e.symm), ?_⟩
    show Over.mk y.index (signAct t u.coord) = z
    rw [← e, ← hzi', Over.mk_coord]
  · rw [encard_singleton, one_add_one_eq_two]

/-- **The order of the local group** is at most two if at most one sign change but the identity
fixes the point. -/
theorem isDoubleAt_iff : IsDoubleAt 𝓘(ℝ, Coord n) y ↔ ∃ s : Fin n → ℤˣ,
    ∀ t ∈ signGroup (A.axes y.index), signAct t y.coord = y.coord → t = 1 ∨ t = s := by
  refine ⟨fun hy => ?_, fun ⟨s, h⟩ => isDoubleAt_of_forall h⟩
  by_contra! h
  obtain ⟨s, hs, hsy, hs1, -⟩ := h 1
  obtain ⟨t, ht, hty, ht1, hts⟩ := h s
  obtain ⟨W, hW, h2⟩ := hy
  have h3 : ∀ r ∈ ({1, s, t} : Set (Fin n → ℤˣ)), r ∈ signGroup (A.axes y.index) ∧
      signAct r y.coord = y.coord := by
    rintro r (rfl | rfl | rfl)
    exacts [⟨⟨fun _ _ => rfl, by simp⟩, by ext k; simp [signAct]⟩, ⟨hs, hsy⟩, ⟨ht, hty⟩]
  have h4 : ∀ᶠ x in 𝓝 y.coord, ∀ r ∈ ({1, s, t} : Set (Fin n → ℤˣ)),
      Over.mk y.index (signAct r x) ∈ W := (toFinite _).eventually_all.2 fun r hr => by
    have h5 := (continuous_signAct r).continuousAt (x := y.coord)
    rw [ContinuousAt, (h3 r hr).2] at h5
    exact h5 (y.nhds_eq ▸ hW)
  have := neBot_isFree (A.axes y.index) y.coord
  have h5 : ∀ᶠ x in 𝓝[{x | IsFree (A.axes y.index) x}] y.coord, IsFree (A.axes y.index) x :=
    self_mem_nhdsWithin
  obtain ⟨x, hxf, hx, hxd⟩ := (h5.and (nhdsWithin_le_nhds
    (h4.and ((A.isOpen_domain y.index).mem_nhds y.coord_mem)))).exists
  have h6 : ({1, s, t} : Set (Fin n → ℤˣ)).encard ≤ 2 := by
    have h6 : Over.mk y.index x ∈ W := by simpa [signAct] using hx 1 (.inl rfl)
    refine le_trans ?_ (h2 _ h6)
    refine encard_le_encard_of_injOn (f := fun r => Over.mk y.index (signAct r x))
      (fun r hr => ⟨hx r hr, ?_⟩) fun r hr r' hr' e => ?_
    · have h7 := A.stable_domain y.index r (h3 r hr).1 hxd
      show (proj (Over.mk y.index (signAct r x)) : Bifold A) = proj (Over.mk y.index x)
      rw [proj_mk h7, proj_mk hxd]
      exact ((A.chart_eq_iff _ x hxd _ h7).2 ⟨r, (h3 r hr).1, rfl⟩).symm
    · refine eq_of_signAct_eq (h3 r' hr').1 (h3 r hr).1 hxf ?_
      rw [← Over.coord_mk (A.stable_domain y.index r (h3 r hr).1 hxd),
        ← Over.coord_mk (A.stable_domain y.index r' (h3 r' hr').1 hxd)]
      exact congrArg Over.coord e
  rw [encard_eq_three.2 ⟨1, s, t, hs1.symm, ht1.symm, hts.symm, rfl⟩] at h6
  norm_num at h6

/-- **Even sign changes of three axes** which fix a vector other than zero. -/
theorem eq_one_or_eq_of_signAct {t : Fin 3 → ℤˣ} (ht : ∏ k, t k = 1) {v : Coord 3} {m : Fin 3}
    (hm : v m ≠ 0) (h : signAct t v = v) : t = 1 ∨ t = fun k => if k = m then 1 else -1 := by
  have h1 (m : Fin 3) (t : Fin 3 → ℤˣ) :
      ∏ k, t k = 1 → t m = 1 → t = 1 ∨ t = fun k => if k = m then 1 else -1 := by
    revert m t
    decide
  refine h1 m t ht (Units.ext (Int.cast_injective
    (((mul_eq_right₀ hm).1 ?_).trans Int.cast_one.symm)))
  exact congrArg (fun v : Coord 3 => v m) h

end FurtherProofs.Orbifold.Official

namespace FarTopology.Excision

open FurtherProofs.Orbifold.Official

variable {M : Type*} [TopologicalSpace M] [LindelofSpace M] [T2Space M] {S : Set M}

/-- **The local groups of a bifold with a unit field** have order at most two. -/
theorem OrbifoldField.isLocallyDouble {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [ChartedSpace H M]
    {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} (ξ : OrbifoldField g) :
    IsLocallyDouble 𝓘(ℝ, Coord 3) (Bifold A) := fun (y : Over A) => by
  obtain ⟨m, hm⟩ : ∃ m, ξ.toFun y.index y.coord m ≠ 0 := by
    by_contra! h
    simpa [h] using ξ.unit y.index y.coord y.coord_mem
  refine isDoubleAt_iff.2 ⟨_, fun t ht hty => eq_one_or_eq_of_signAct ht.2 hm ?_⟩
  have h1 := ξ.fderiv_lift _ _ _ _ (isLift_signAct _ ht) y.coord y.coord_mem
  rwa [hty, WebAtlas.fderiv_signAct] at h1

/-- A change of two signs of four is even. -/
private theorem prod_eq_one {a b : Fin 4} (h : a ≠ b) :
    ∏ k, (if k = a ∨ k = b then (-1 : ℤˣ) else 1) = 1 := by
  revert a b
  decide

/-- **The local groups of a bifold with an almost complex structure** have order at most two. -/
theorem ComplexField.isLocallyDouble {W : Type} [TopologicalSpace W] [LindelofSpace W] [T2Space W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {R : Set W} {A : BifoldAtlas 4 (𝓡 4) W R}
    {g : BifoldMetric A} (J : ComplexField g) :
    IsLocallyDouble 𝓘(ℝ, Coord 4) (Bifold A) := fun (y : Over A) => isDoubleAt_iff.2 <| by
  -- each axis has a partner with the same signs
  have h1 (a : Fin 4) : ∃ b ≠ a, ∀ t ∈ signGroup (A.axes y.index), signAct t y.coord = y.coord →
      t b = t a := by
    obtain ⟨b, hb⟩ : ∃ b, J.toFun y.index y.coord a b * J.toFun y.index y.coord b a < 0 := by
      by_contra! h
      have h2 := congrFun (congrFun (J.square y.index y.coord y.coord_mem) a) a
      rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply_eq] at h2
      linarith [Finset.sum_nonneg (s := .univ) fun b _ => h b]
    refine ⟨b, ?_, fun t ht hty => ?_⟩
    · rintro rfl
      exact hb.not_ge (mul_self_nonneg _)
    · have h2 := congrFun (congrFun (J.comm_lift _ _ _ _ (isLift_signAct _ ht) _ y.coord_mem) a) b
      rw [hty, jacobian_signAct, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h2
      exact_mod_cast (mul_left_cancel₀ (left_ne_zero_of_mul hb.ne) h2).symm
  have h2 {t} (ht : t ∈ signGroup (A.axes y.index)) (hty : signAct t y.coord = y.coord) (k : Fin 4)
      (hk : k ∈ A.axes y.index → y.coord k ≠ 0) : t k = 1 := by
    by_cases hk' : k ∈ A.axes y.index
    · have h3 : ((t k : ℤ) : ℝ) * y.coord k = y.coord k := congrArg (fun v : Coord 4 => v k) hty
      exact Units.ext (Int.cast_injective
        (((mul_eq_right₀ (hk hk')).1 h3).trans Int.cast_one.symm))
    · exact ht.1 k hk'
  by_cases h3 : ∃ a ∈ A.axes y.index, y.coord a = 0
  · obtain ⟨a, ha, ha0⟩ := h3
    obtain ⟨b, hba, hb⟩ := h1 a
    have h4 (c) (hc : c ∈ A.axes y.index) (hc0 : y.coord c = 0) : c = a ∨ c = b := by
      by_contra! h
      have h5 := hb (fun k => if k = a ∨ k = c then -1 else 1) ⟨fun k hk => if_neg ?_,
        prod_eq_one h.1.symm⟩ (PiLp.ext fun k => ?_)
      · simp [hba, h.2.symm] at h5
      · rintro (rfl | rfl)
        exacts [hk ha, hk hc]
      · show (((if k = a ∨ k = c then -1 else 1 : ℤˣ) : ℤ) : ℝ) * y.coord k = y.coord k
        split_ifs with h6
        · obtain rfl | rfl := h6 <;> simp [*]
        · simp
    refine ⟨fun k => if k = a ∨ k = b then -1 else 1, fun t ht hty => ?_⟩
    have h5 (k) (hk : ¬(k = a ∨ k = b)) : t k = 1 := h2 ht hty k fun h h0 => hk (h4 k h h0)
    refine (Int.units_eq_one_or (t a)).imp (fun h6 => funext fun k => ?_)
      fun h6 => funext fun k => ?_
    · by_cases hk : k = a ∨ k = b
      · obtain rfl | rfl := hk
        exacts [h6, (hb t ht hty).trans h6]
      · exact h5 k hk
    · by_cases hk : k = a ∨ k = b
      · rw [if_pos hk]
        obtain rfl | rfl := hk
        exacts [h6, (hb t ht hty).trans h6]
      · rw [if_neg hk, h5 k hk]
  · push Not at h3
    exact ⟨1, fun t ht hty => .inl (funext fun k => h2 ht hty k (h3 k))⟩

end FarTopology.Excision
