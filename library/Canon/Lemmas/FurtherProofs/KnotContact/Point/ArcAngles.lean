/-
The classes of the arcs of discs on thin knots round the origin, by angles.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.LinkCopies
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisKnot

/-!
# The classes of arcs by angles

A point of the conormal torus of a thin knot has two angles, that of its foot round the axis and
that of its covector in the normal plane.  Both are known up to whole turns for all thin knots
alike.  So an arc over the common part of two thin knots has the same class for both, if it stays
away from the place where they are cut.

## Main results

* `KnotContact.Thin.AxisKnot.IsThin.eq_of_hasArcClass`
-/

open Filter Set Topology Braid Braid.ClosedBraid

noncomputable section

namespace KnotContact.Thin

/-- Continuous functions on a connected set that agree up to whole turns differ by a constant. -/
private theorem sub_eq_sub {S : Set ℝ} (hS : IsPreconnected S) {f g : ℝ → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (h : ∀ s ∈ S, ∃ k : ℤ, f s - g s = k * (2 * Real.pi)) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f a - g a = f b - g b := by
  have hc : ((fun s => f s - g s) '' S).Countable := by
    refine (countable_range fun k : ℤ => (k * (2 * Real.pi) : ℝ)).mono ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (h s hs).imp fun k hk => hk.symm
  exact hc.isTotallyDisconnected _ subset_rfl (hS.image _ (hf.sub hg)) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

/-- A continuous function on a connected set that stays away from a value does not pass it. -/
private theorem not_lt_of_le {S : Set ℝ} (hS : IsPreconnected S) {f : ℝ → ℝ}
    (hf : ContinuousOn f S) {F G : Filter ℝ} [F.NeBot] [G.NeBot] (hF : S ∈ F) (hG : S ∈ G)
    {x y z η : ℝ} (hη : 0 < η) (hz : ∀ t ∈ S, η ≤ |f t - z|) (hx : Tendsto f F (𝓝 x))
    (hy : Tendsto f G (𝓝 y)) (h : z ≤ y) : ¬ x < z := fun h' => by
  obtain ⟨s, hs, hs'⟩ := ((hx.eventually_lt_const h').and hF).exists
  obtain ⟨t, ht, ht'⟩ := ((hy.eventually_const_lt (by linarith : z - η < y)).and hG).exists
  obtain ⟨r, hr, hr'⟩ := hS.intermediate_value hs' ht' hf ⟨hs.le, by
    obtain h1 | h1 := le_abs'.1 (hz t ht') <;> linarith⟩
  have h1 := hz r hr
  rw [hr', sub_self, abs_zero] at h1
  linarith

/-- An arc that stays away from the cut does not go round. -/
private theorem eq_zero_of_cut {S : Set ℝ} (hS : IsPreconnected S) {f : ℝ → ℝ}
    (hf : ContinuousOn f S) {F G : Filter ℝ} [F.NeBot] [G.NeBot] (hF : S ∈ F) (hG : S ∈ G) {n : ℕ}
    {x y z η : ℝ} (hη : 0 < η) (hz : ∀ t ∈ S, ∀ k : ℤ, η ≤ |f t - (z + k * (2 * Real.pi))|)
    (hx : x ∈ Ico z (z + 2 * Real.pi * n)) (hy : y ∈ Ico z (z + 2 * Real.pi * n)) {a : ℤ}
    (hfx : Tendsto f F (𝓝 x)) (hfy : Tendsto f G (𝓝 (y + 2 * Real.pi * n * a))) : a = 0 := by
  have hn : 0 < 2 * Real.pi * n := by linarith [hx.1, hx.2]
  obtain h | h | h := lt_trichotomy a 0
  · have h1 : (a : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    refine absurd ?_ (not_lt_of_le hS hf hG hF hη (z := z) (fun t ht => by
      simpa using hz t ht 0) hfy hfx hx.1)
    nlinarith [hy.2]
  · exact h
  · have h1 : (1 : ℝ) ≤ a := by exact_mod_cast h
    refine absurd ?_ (not_lt_of_le hS hf hF hG hη (z := z + 2 * Real.pi * n) (fun t ht => by
      have h2 := hz t ht n
      push_cast at h2
      rwa [mul_comm (n : ℝ)] at h2) hfx hfy ?_)
    · exact hx.2
    · nlinarith [hy.1]

/-- Angles in one interval that agree up to whole turns are equal. -/
private theorem eq_of_mem_Ico {x y z : ℝ} (hx : x ∈ Ico z (z + 2 * Real.pi))
    (hy : y ∈ Ico z (z + 2 * Real.pi)) {k : ℤ} (h : x - y = k * (2 * Real.pi)) : x = y := by
  have hpi := Real.two_pi_pos
  have h1 : (k : ℝ) < 1 := by by_contra! h1; nlinarith [hx.2, hy.1]
  have h2 : (-1 : ℝ) < k := by by_contra! h1; nlinarith [hx.1, hy.2]
  obtain rfl : k = 0 := by
    have h3 : k < 1 := by exact_mod_cast h1
    have h4 : -1 < k := by exact_mod_cast h2
    omega
  linarith [h, show ((0 : ℤ) : ℝ) * (2 * Real.pi) = 0 by simp]

namespace AxisKnot

variable {n m q : ℕ} {A A' : AxisKnot n m} {β β' : Blocks n} {δ b c ε δ' b' c' ε' : ℝ}

/-- The angles of the end of a chord: that of its foot round the axis, along the knot, and that of
its covector. -/
def endAngles (A : AxisKnot n m) (x : LinkChord A.knot 0 × Bool) : ℝ × ℝ :=
  (n * (A.coord x.1 x.2).1, A.angle ![(A.coord x.1 x.2).1, (A.coord x.1 x.2).2, 0])

/-- The angles of the ends of the chords on the torus lie in given intervals. -/
private theorem IsThin.endAngles_mem (hA : A.IsThin β q δ b c ε) {x : LinkChord A.knot 0 × Bool}
    (hx : x.1.endAt x.2 ∈ unitConormal A.knot) :
    (A.endAngles x).1 ∈ Ico (9 * Real.pi / (4 * m)) (9 * Real.pi / (4 * m) + 2 * Real.pi * n) ∧
      (A.endAngles x).2 ∈ Ico (bif x.2 then -Real.pi else 0)
        ((bif x.2 then -Real.pi else 0) + 2 * Real.pi) := by
  have hv (v : Fin 3 → ℝ) : A.angle v = A.angle ![v 0, v 1, 0] := by
    rw [← angle_eq_of_continuous A.coordinates.isSeifertNormal hA.continuous_angle hA.hasAngle (v 0)
      (v 1) (v 2)]
    congr 1
    ext j
    fin_cases j <;> rfl
  obtain ⟨x, _ | _⟩ := x
  · obtain ⟨h1, h2⟩ := hA.isAxisFraming.right_mem x hx
    rw [endAngles, ← (hA.isChordFraming x).2.2.1 hx]
    rw [hv] at h2
    simpa using ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hA.isAxisFraming.left_mem x hx
    rw [endAngles, ← (hA.isChordFraming x).2.2.2 hx]
    rw [hv] at h2
    refine ⟨h1, h2.1, h2.2.trans_eq ?_⟩
    rw [cond_true]
    ring

/-- The angles along an arc on the torus, with their limits at its ends. -/
private theorem IsThin.exists_angles (hA : A.IsThin β q δ b c ε) (hε : 0 < ε)
    {J : Phase → Phase →L[ℝ] Phase} {D : LinkDisc A.knot 0 J} {j : Fin (D.arity + 1)}
    {γ : Multiplicative (ℤ × ℤ)} (h : D.HasArcClass A.coordinates.normal A.coord j γ) :
    ∃ f : ℝ → ℝ × ℝ, ContinuousOn f (D.arc j) ∧
      (∀ t ∈ D.arc j, HasAngle (f t).1 (f t).2 (direction (D.toFun t)) ∧
        ∃ p : ℝ × ℝ, 0 < p.1 ∧ (D.toFun t).1 = cyl p (f t).1) ∧
      Tendsto f (D.arcBegin j) (𝓝 (A.endAngles (D.arcSource j))) ∧
      Tendsto f (D.arcEnd j) (𝓝 (A.endAngles (D.arcTarget j) + (2 * Real.pi * n * γ.toAdd.1,
        2 * Real.pi * (β.loopClass 1 * γ.toAdd.1 - γ.toAdd.2)))) := by
  obtain ⟨-, -, lift, h1, h2, h3, h4⟩ := h
  let G (v : ℝ × ℝ) : ℝ × ℝ := (n * v.1, A.angle ![v.1, v.2, 0])
  have hG : Continuous G := (continuous_const.mul continuous_fst).prodMk
    (hA.continuous_angle.comp (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop))
  refine ⟨fun t => G (lift t), hG.comp_continuousOn h1, fun t ht => ⟨?_, ?_⟩,
    (hG.tendsto _).comp h3, ?_⟩
  · have h5 := hA.hasAngle ![(lift t).1, (lift t).2, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h5
    rwa [h2 t ht] at h5
  · have h5 : A.knot 0 (lift t).1 = (D.toFun t).1 := congrArg Prod.fst (h2 t ht)
    exact ⟨_, add_pos one_pos (mul_pos hε (hA.isSliced.pos _ _)), h5.symm.trans (hA.knot_eq _)⟩
  · have h5 := hA.angle_add_turns ![(A.coord (D.arcTarget j).1 (D.arcTarget j).2).1,
      (A.coord (D.arcTarget j).1 (D.arcTarget j).2).2, 0] ![γ.toAdd.1, γ.toAdd.2, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h5
    have h6 : A.endAngles (D.arcTarget j) + (2 * Real.pi * n * γ.toAdd.1,
        2 * Real.pi * (β.loopClass 1 * γ.toAdd.1 - γ.toAdd.2)) =
          G (A.coord (D.arcTarget j).1 (D.arcTarget j).2 +
            (2 * Real.pi) • ((γ.toAdd.1 : ℝ), (γ.toAdd.2 : ℝ))) := by
      refine Prod.ext ?_ (h5.symm.trans (congrArg A.angle ?_))
      · simp [G, endAngles]
        ring
      · ext i
        fin_cases i <;> simp [turns]
    exact h6 ▸ (hG.tendsto _).comp h4

/-- **The class of an arc over the common part of two thin knots** is the same for both, if the arc
stays away from the place where they are cut. -/
theorem IsThin.eq_of_hasArcClass (hA : A.IsThin β q δ b c ε) (hε : 0 < ε)
    (hA' : A'.IsThin β' q δ' b' c' ε') (hε' : 0 < ε') {U : Set Space}
    (h : AgreesOver U A.knot A'.knot) {J : Phase → Phase →L[ℝ] Phase} {D : LinkDisc A.knot 0 J}
    (hD : D.IsOver U) {j : Fin (D.arity + 1)} {γ γ' : Multiplicative (ℤ × ℤ)}
    (hs : (D.arcSource j).1.endAt (D.arcSource j).2 ∈ unitConormal A.knot)
    (ht : (D.arcTarget j).1.endAt (D.arcTarget j).2 ∈ unitConormal A.knot) {η : ℝ} (hη : 0 < η)
    (hcut : ∀ t ∈ D.arc j, ∀ (p : ℝ × ℝ) (T : ℝ), 0 < p.1 → (D.toFun t).1 = cyl p T → ∀ k : ℤ,
      η ≤ |T - (9 * Real.pi / (4 * m) + k * (2 * Real.pi))|)
    (h1 : D.HasArcClass A.coordinates.normal A.coord j γ)
    (h2 : (D.carry h hD).HasArcClass A'.coordinates.normal A'.coord j γ') : γ' = γ := by
  obtain ⟨f, hf, hfD, hfs, hft⟩ := hA.exists_angles hε h1
  obtain ⟨g, hg, hgD, hgs, hgt⟩ := hA'.exists_angles hε' h2
  -- the ends of the arc in both knots
  have hend (c : LinkChord A.knot 0) (hc : c.IsOver U) (i : Bool) : (c.endAt i).1 ∈ U := by
    cases i
    exacts [hc.1, hc.2]
  obtain ⟨hs1, hs2⟩ : ((D.carry h hD).arcSource j).2 = (D.arcSource j).2 ∧
      ((D.carry h hD).arcSource j).1.endAt ((D.carry h hD).arcSource j).2 ∈
        unitConormal A'.knot := by
    unfold LinkDisc.arcSource at hs ⊢
    split_ifs at hs ⊢
    exacts [⟨rfl, h.mem_unitConormal hs (hend _ (hD.chord _) _)⟩,
      ⟨rfl, h.mem_unitConormal hs (hend _ hD.top _)⟩]
  obtain ⟨ht1, ht2⟩ : ((D.carry h hD).arcTarget j).2 = (D.arcTarget j).2 ∧
      ((D.carry h hD).arcTarget j).1.endAt ((D.carry h hD).arcTarget j).2 ∈
        unitConormal A'.knot := by
    have e : (D.carry h hD).arcTarget j = if hj : (j : ℕ) < D.arity then
        ((D.chord ⟨j, hj⟩).carry h (hD.chord _), !D.isPositive ⟨j, hj⟩)
      else (D.top.carry h hD.top, false) := rfl
    rw [e]
    unfold LinkDisc.arcTarget at ht ⊢
    split_ifs at ht ⊢
    exacts [⟨rfl, h.mem_unitConormal ht (hend _ (hD.chord _) _)⟩,
      ⟨rfl, h.mem_unitConormal ht (hend _ hD.top _)⟩]
  obtain ⟨hs3, hs4⟩ := hA.endAngles_mem hs
  obtain ⟨ht3, ht4⟩ := hA.endAngles_mem ht
  obtain ⟨hs5, hs6⟩ := hA'.endAngles_mem hs2
  obtain ⟨ht5, ht6⟩ := hA'.endAngles_mem ht2
  rw [hs1] at hs6
  rw [ht1] at ht6
  have := D.arcBegin_neBot j
  have := D.arcEnd_neBot j
  have hconn := D.isPreconnected_arc j
  have hmem := D.arc_mem_arcBegin j
  have hmem' := D.arc_mem_arcEnd j
  -- the arc does not go round
  have h3 : γ.toAdd.1 = 0 := eq_zero_of_cut hconn (continuous_fst.comp_continuousOn hf) hmem hmem'
    hη (fun t ht k => by
      obtain ⟨-, p, hp, e⟩ := hfD t ht
      exact hcut t ht p _ hp e k) hs3 ht3 ((continuous_fst.tendsto _).comp hfs)
      ((continuous_fst.tendsto _).comp hft)
  have h4 : γ'.toAdd.1 = 0 := eq_zero_of_cut hconn (continuous_fst.comp_continuousOn hg) hmem hmem'
    hη (fun t ht k => by
      obtain ⟨-, p, hp, e⟩ := hgD t ht
      exact hcut t ht p _ hp e k) hs5 ht5 ((continuous_fst.tendsto _).comp hgs)
      ((continuous_fst.tendsto _).comp hgt)
  -- the angles of the covectors agree
  have h5 (t) (ht : t ∈ D.arc j) : ∃ k : ℤ, (f t).2 - (g t).2 = k * (2 * Real.pi) := by
    obtain ⟨h5, p, hp, e⟩ := hfD t ht
    obtain ⟨h5', p', hp', e'⟩ := hgD t ht
    obtain ⟨-, k, hk⟩ := cyl_eq_cyl hp hp' (e.symm.trans e')
    refine h5'.exists_int h5 ?_
    rw [sub_eq_iff_eq_add'.1 hk, cyl, cyl, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]
  obtain ⟨t, ht'⟩ := Filter.nonempty_of_mem hmem
  have h6 (s) (hs : s ∈ D.arc j) : (f s).2 - (g s).2 = (f t).2 - (g t).2 :=
    sub_eq_sub hconn (continuous_snd.comp_continuousOn hf) (continuous_snd.comp_continuousOn hg) h5
      hs ht'
  have key {F : Filter ℝ} [F.NeBot] (hF : D.arc j ∈ F) {x y : ℝ × ℝ} (hx : Tendsto f F (𝓝 x))
      (hy : Tendsto g F (𝓝 y)) : x.2 - y.2 = (f t).2 - (g t).2 :=
    tendsto_nhds_unique_of_eventuallyEq
      (((continuous_snd.tendsto _).comp hx).sub ((continuous_snd.tendsto _).comp hy))
      tendsto_const_nhds (eventually_of_mem hF h6)
  obtain ⟨k, hk⟩ := h5 t ht'
  have h7 := key hmem hfs hgs
  have h8 := key hmem' hft hgt
  rw [← h7, sub_eq_zero.2 (eq_of_mem_Ico hs4 hs6 (h7.trans hk))] at h8
  simp only [h3, h4, Int.cast_zero, mul_zero, zero_sub, Prod.snd_add] at h8
  have h9 := eq_of_mem_Ico ht4 ht6 (k := γ.toAdd.2 - γ'.toAdd.2) (by
    push_cast
    linear_combination h8)
  refine Multiplicative.toAdd.injective (Prod.ext (h4.trans h3.symm) ?_)
  rw [h9] at h8
  have h10 : (γ'.toAdd.2 : ℝ) = γ.toAdd.2 := mul_left_cancel₀ Real.two_pi_pos.ne' (by
    linear_combination h8)
  exact_mod_cast h10

end AxisKnot

end KnotContact.Thin

end
