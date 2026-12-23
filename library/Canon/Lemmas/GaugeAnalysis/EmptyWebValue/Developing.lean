/-
Developing maps of the flat connections over the bifold of the empty web.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.ConvexGauge
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.RootLift
import Canon.Lemmas.FurtherTheorems.DottedFoams.RegularPart

/-!
# Developing maps over the bifold of the empty web

A flat connection has flat gauges on the four charts.  Between two points over one regular point the
change of frames becomes a rotation that depends only on the two signs between the square roots: the
pairs of square roots form a simply connected covering.

## Main result

* `GaugeAnalysis.EmptyWebValue.exists_developing`: the gauges and the rotations.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.EmptyWebFlat GaugeAnalysis.WebAtlas FurtherTheorems.DottedFoams

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

/-! ### Points with given signs -/

/-- A pair of complex numbers with given signs of the four coordinates. -/
private def cornerPair (ε : Bool × Bool → Bool) : ℂ × ℂ :=
  (⟨if ε (false, false) then -1 else 1, if ε (false, true) then -1 else 1⟩,
    ⟨if ε (true, false) then -1 else 1, if ε (true, true) then -1 else 1⟩)

private theorem bandHeight_cornerPair (ε : Bool × Bool → Bool) (i : Bool × Bool) :
    bandHeight i (cornerPair ε) = if ε i then -1 else 1 := by
  have h : phase (-(Real.pi / 2)) = -Complex.I := by
    simp [phase, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  obtain ⟨k, e⟩ := i
  cases k <;> cases e <;> simp [bandHeight, h, bandMid, phase_zero, entry, cornerPair]

private theorem entry_cornerPair_ne_zero (ε : Bool × Bool → Bool) (k : Bool) :
    entry k (cornerPair ε) ≠ 0 := fun h => by
  have := congrArg Complex.re h
  cases k <;> simp [entry, cornerPair] at this <;> split_ifs at this <;> norm_num at this

variable {r : ℝ} {hr : 0 < r} {i j l i' j' : Bool × Bool} {s t : Bool → Bool} {x y z x' y' : E3}
  {v : ℂ × ℂ}

/-- Two points of charts over one regular point, and the signs between their square roots. -/
private def HasSigns (hr : 0 < r) (i j : Bool × Bool) (x y : E3) (s : Bool → Bool) : Prop :=
  (flatAtlas hr).IsRegularPoint i x ∧ (flatAtlas hr).IsRegularPoint j y ∧
    coverPoint r i x = coverPoint r j y ∧
      ∀ k, opposite (entry k (rootPair j y)) (entry k (rootPair i x)) = s k

private theorem entry_signPair_ne_zero (hv : ∀ k, entry k v ≠ 0) (k : Bool) :
    entry k (signPair s v) ≠ 0 := by
  rw [entry_signPair]
  exact mul_ne_zero (by split_ifs <;> simp) (hv k)

/-- The points of two bands with roots that differ by given signs. -/
private theorem hasSigns_rootPoint (hr : 0 < r) (hv : ∀ k, entry k v ≠ 0) (hi : 0 < bandHeight i v)
    (hj : 0 < bandHeight j (signPair s v)) :
    HasSigns hr i j (rootPoint i v) (rootPoint j (signPair s v)) s := by
  have hfree {i : Bool × Bool} {v : ℂ × ℂ} (hv : ∀ k, entry k v ≠ 0) (hi : 0 < bandHeight i v) :
      IsFree ({1, 2} : Finset (Fin 3)) (rootPoint i v) := by
    have h := congrArg (entry (!i.1)) (rootPoint_mem hi).2
    rw [entry_rootPair, if_neg (by cases i.1 <;> simp), entry_smul] at h
    rw [isFree_pair, h]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 (hv _)))) (hv _)
  have hs := entry_signPair_ne_zero (s := s) hv
  have hv0 : squares v ≠ 0 := fun h => pow_ne_zero 2 (hv false) (congrArg Prod.fst h)
  refine ⟨⟨(rootPoint_mem hi).1, hfree hv hi⟩, ⟨(rootPoint_mem hj).1, hfree hs hj⟩, ?_, fun k => ?_⟩
  · rw [coverPoint, coverPoint, (rootPoint_mem hi).2, (rootPoint_mem hj).2, squares_smul,
      squares_smul, squares_signPair,
      rayPoint_smul hr hv0 (pow_pos (inv_pos.2 (norm_pos_iff.2 (hv _))) 2),
      rayPoint_smul hr hv0 (pow_pos (inv_pos.2 (norm_pos_iff.2 (hs _))) 2)]
  · have h1 := inv_pos.2 (norm_pos_iff.2 (hv i.1))
    have h2 := inv_pos.2 (norm_pos_iff.2 (hs j.1))
    rw [(rootPoint_mem hi).2, (rootPoint_mem hj).2, entry_smul, entry_smul, entry_signPair s v k]
    set a := ‖entry i.1 v‖⁻¹
    set b := ‖entry j.1 (signPair s v)‖⁻¹
    have h3 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
    have h4 : (b : ℂ) * ((if s k then -1 else 1) * entry k v) =
        ((b / a * if s k then -1 else 1 : ℝ) : ℂ) * (a * entry k v) := by
      split_ifs <;> push_cast <;> field_simp
    rw [h4, opposite_smul (mul_ne_zero h3 (hv k))]
    have h5 := div_pos h2 h1
    cases s k <;> simp [h5, h5.le]

private theorem hasSigns_rootPoint_self (hr : 0 < r) (hv : ∀ k, entry k v ≠ 0)
    (hi : 0 < bandHeight i v) (hj : 0 < bandHeight j v) :
    HasSigns hr i j (rootPoint i v) (rootPoint j v) fun _ => false := by
  have h : signPair (fun _ => false) v = v := pair_ext fun k => by simp [entry_signPair]
  have h1 := hasSigns_rootPoint (s := fun _ => false) hr hv hi (by rwa [h])
  rwa [h] at h1

private theorem HasSigns.symm (h : HasSigns hr i j x y s) : HasSigns hr j i y x s :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun k => (opposite_comm _ _).trans (h.2.2.2 k)⟩

private theorem HasSigns.trans (h : HasSigns hr i j x y s) (h' : HasSigns hr j l y z t) :
    HasSigns hr i l x z fun k => Bool.xor (t k) (s k) :=
  ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, fun k => by
    rw [opposite_trans (sameRay_entry hr h'.2.2.1 k (entry_ne_zero j h'.1.2 k))
      (sameRay_entry hr h.2.2.1 k (entry_ne_zero i h.1.2 k)), h.2.2.2, h'.2.2.2]⟩

/-- The first root does not change its sign in one chart. -/
private theorem HasSigns.eq_false (h : HasSigns hr i j x y s) (hij : i = j) : s i.1 = false := by
  subst hij
  have h1 := (rootPoint_eq hr h.1.1 h.1.2 h.2.1.1 h.2.2.1 h.2.2.2).1.2
  have h2 := bandHeight_rootPair h.1.1
  rw [bandHeight_signPair] at h1
  cases hs : s i.1
  · rfl
  · rw [hs, if_pos rfl] at h1
    linarith

/-- A point of one chart and two points of other charts with the same signs against it. -/
private theorem exists_hasSigns (hr : 0 < r) (h : i = j → s i.1 = false)
    (h' : i = j' → s i.1 = false) : ∃ x y y', HasSigns hr i j x y s ∧ HasSigns hr i j' x y' s ∧
      HasSigns hr j j' y y' fun _ => false := by
  set v := cornerPair fun m => if m = i then false else s m.1
  have hv : ∀ k, entry k v ≠ 0 := entry_cornerPair_ne_zero _
  have hi : 0 < bandHeight i v := by
    rw [bandHeight_cornerPair, if_pos rfl]
    simp
  have hj {m : Bool × Bool} (hm : i = m → s i.1 = false) : 0 < bandHeight m (signPair s v) := by
    rw [bandHeight_signPair, bandHeight_cornerPair]
    by_cases hmi : m = i
    · subst hmi
      rw [hm rfl]
      simp
    · rw [if_neg hmi]
      split_ifs <;> norm_num
  exact ⟨_, _, _, hasSigns_rootPoint hr hv hi (hj h), hasSigns_rootPoint hr hv hi (hj h'),
    hasSigns_rootPoint_self hr (entry_signPair_ne_zero hv) (hj h) (hj h')⟩

/-- Between two different charts all signs occur. -/
theorem exists_signs (hr : 0 < r) (hij : i ≠ j) (s : Bool → Bool) : ∃ x y,
    (flatAtlas hr).IsRegularPoint i x ∧ (flatAtlas hr).IsRegularPoint j y ∧
      coverPoint r i x = coverPoint r j y ∧
        ∀ k, opposite (entry k (rootPair j y)) (entry k (rootPair i x)) = s k :=
  have ⟨x, y, _, h, _⟩ := exists_hasSigns hr (fun e => absurd e hij) fun e => absurd e hij
  ⟨x, y, h⟩

/-! ### Changes of frames in gauges -/

variable {P : BifoldBundle (flatAtlas hr)} {B : FrameOneForm (flatAtlas hr)}
  {G : Bool × Bool → E3 → ℍ[ℝ]}

/-- The change of frames between two points in given gauges. -/
private def gaugeChange (P : BifoldBundle (flatAtlas hr)) (G : Bool × Bool → E3 → ℍ[ℝ])
    (i j : Bool × Bool) (x y : E3) : End3 :=
  conjTurn (G j y) * P.transition i j x y * star (conjTurn (G i x))

private theorem gaugeChange_mul (hG : ∀ i, IsFlatGauge B i (band i) (G i))
    (hxy : HasSigns hr i j x y s) (hyz : HasSigns hr j l y z t) :
    gaugeChange P G j l y z * gaugeChange P G i j x y = gaugeChange P G i l x z := by
  have h := star_mul_self_of_lifts (liftsRotation_conjTurn (hG j y hyz.1.1).1)
  simp only [gaugeChange, mul_assoc]
  rw [← mul_assoc (star (conjTurn (G j y))), h, one_mul, ← mul_assoc (P.transition j l y z),
    P.transition_comp i j l x y z hxy.1 hyz.1 hyz.2.1 hxy.2.2.1 hyz.2.2.1]

private theorem exists_lifts_gaugeChange (hG : ∀ i, IsFlatGauge B i (band i) (G i))
    (h : HasSigns hr i j x y s) : ∃ q, LiftsRotation q (gaugeChange P G i j x y) := by
  obtain ⟨q, hq⟩ := exists_lifts (P.isRotation i j x y h.1 h.2.1 h.2.2.1)
  exact ⟨_, lifts_mul (lifts_mul (liftsRotation_conjTurn (hG j y h.2.1.1).1) hq)
    (lifts_star (liftsRotation_conjTurn (hG i x h.1.1).1)).1⟩

/-- For points of two given charts the change of frames depends only on the signs. -/
private theorem gaugeChange_eq_of_same (hB : P.IsConnection B)
    (hG : ∀ i, IsFlatGauge B i (band i) (G i)) (h : HasSigns hr i j x y s)
    (h' : HasSigns hr i j x' y' s) : gaugeChange P G i j x y = gaugeChange P G i j x' y' := by
  have hl := isLift_rootPoint hr i j s
  obtain ⟨hx, hy, hxy, hs⟩ := h
  obtain ⟨hx', hy', hxy', hs'⟩ := h'
  obtain ⟨h1, rfl⟩ := rootPoint_eq hr hx.1 hx.2 hy.1 hxy hs
  obtain ⟨h1', rfl⟩ := rootPoint_eq hr hx'.1 hx'.2 hy'.1 hxy' hs'
  set ψ : E3 → E3 := fun x => rootPoint j (signPair s (rootPair i x))
  set V : Set E3 := signDomain i j s ∩ {x | IsFree ({1, 2} : Finset (Fin 3)) x}
  have hV (t) (ht : t ∈ V) : (flatAtlas hr).IsRegularPoint i t ∧
      (flatAtlas hr).IsRegularPoint j (ψ t) ∧ coverPoint r i t = coverPoint r j (ψ t) := by
    have h2 : coverPoint r j (ψ t) = coverPoint r i t := hl.2.2.2.2 t ht.1
    refine ⟨⟨ht.1.1, ht.2⟩, ⟨hl.2.2.1 ht.1, ?_⟩, h2.symm⟩
    by_contra h3
    exact (coverPoint_mem_sharpSet_iff (i := i) hr t).1
      (h2 ▸ (coverPoint_mem_sharpSet_iff (i := j) hr (ψ t)).2 h3) ht.2
  choose! q hq using fun t (ht : t ∈ V) =>
    exists_lifts (P.isRotation i j t (ψ t) (hV t ht).1 (hV t ht).2.1 (hV t ht).2.2)
  have hL (t) (ht : t ∈ V) : LiftsRotation (G j (ψ t) * q t * star (G i t))
      (gaugeChange P G i j t (ψ t)) :=
    lifts_mul (lifts_mul (liftsRotation_conjTurn (hG j _ (hV t ht).2.1.1).1) (hq t ht))
      (lifts_star (liftsRotation_conjTurn (hG i t (hV t ht).1.1).1)).1
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  have hxV : x ∈ V := ⟨h1, hx.2⟩
  have hxV' : x' ∈ V := ⟨h1', hx'.2⟩
  rw [(hL x hxV).2, (hL x' hxV').2]
  exact conj_change_const hB hl (hG i) (hG j) (hl.1.inter (GaugeAnalysis.isOpen_setOf_isFree _))
    (isPreconnected_inter_isFree hl.1 (convex_signDomain i j s))
    (fun t ht => ⟨ht.1, ht.1.1, hl.2.2.1 ht.1, ht.2⟩) hq hxV hxV' v

/-- Flat gauges in which the change of frames is trivial where the square roots agree. -/
private theorem exists_gauges (hB : P.IsConnection B)
    (hflat : ∀ i, ∀ x ∈ band i, ∀ μ ν, curvature B i x μ ν = 0) :
    ∃ G : Bool × Bool → E3 → ℍ[ℝ], (∀ i, IsFlatGauge B i (band i) (G i)) ∧
      ∀ i j x y, HasSigns hr i j x y (fun _ => false) → gaugeChange P G i j x y = 1 := by
  choose G₀ hG₀ using fun i => exists_isFlatGauge_of_convex hB (hflat i) (convex_band i)
  -- the points over one pair in the four bands
  set c : Bool × Bool → E3 := fun i => rootPoint i (cornerPair fun _ => false)
  have hpos (i) : 0 < bandHeight i (cornerPair fun _ => false) := by
    rw [bandHeight_cornerPair]
    simp
  have hc (i j) : HasSigns hr i j (c i) (c j) fun _ => false :=
    hasSigns_rootPoint_self hr (entry_cornerPair_ne_zero fun _ => false) (hpos i) (hpos j)
  choose u hu using fun i : Bool × Bool => exists_lifts (P.isRotation (false, false) i
    (c (false, false)) (c i) (hc (false, false) i).1 (hc (false, false) i).2.1
    (hc (false, false) i).2.2.1)
  set G : Bool × Bool → E3 → ℍ[ℝ] := fun i x => star (u i) * star (G₀ i (c i)) * G₀ i x
  have hG (i) : IsFlatGauge B i (band i) (G i) := (hG₀ i).const_mul (by
    rw [norm_mul, norm_star, norm_star, (hu i).1, (hG₀ i _ (hc i i).1.1).1, one_mul])
  have hGc (i) : conjTurn (G i (c i)) =
      star (P.transition (false, false) i (c (false, false)) (c i)) := by
    have h : G i (c i) = star (u i) := by
      simp only [G, mul_assoc]
      rw [(unit_mul_star (hG₀ i _ (hc i i).1.1).1).2, mul_one]
    rw [h]
    exact eq_of_lifts (liftsRotation_conjTurn (by rw [norm_star, (hu i).1])) (lifts_star (hu i)).1
  refine ⟨G, hG, fun i j x y h => ?_⟩
  rw [gaugeChange_eq_of_same hB hG h (hc i j), gaugeChange, hGc, hGc, star_star, mul_assoc,
    P.transition_comp _ _ _ _ _ _ (hc (false, false) i).1 (hc i j).1 (hc i j).2.1
      (hc (false, false) i).2.2.1 (hc i j).2.2.1]
  exact star_mul_self_of_lifts (hu j)

private theorem gaugeChange_eq_of_left (hB : P.IsConnection B)
    (hG : ∀ i, IsFlatGauge B i (band i) (G i))
    (hone : ∀ i j x y, HasSigns hr i j x y (fun _ => false) → gaugeChange P G i j x y = 1)
    (h : HasSigns hr i j x y s) (h' : HasSigns hr i j' x' y' s) :
    gaugeChange P G i j x y = gaugeChange P G i j' x' y' := by
  obtain ⟨a, b, c, h1, h2, h3⟩ := exists_hasSigns hr h.eq_false h'.eq_false
  rw [gaugeChange_eq_of_same hB hG h h1, gaugeChange_eq_of_same hB hG h' h2,
    ← gaugeChange_mul hG h1 h3, hone _ _ _ _ h3, one_mul]

/-- **The change of frames depends only on the signs.** -/
private theorem gaugeChange_eq (hB : P.IsConnection B) (hG : ∀ i, IsFlatGauge B i (band i) (G i))
    (hone : ∀ i j x y, HasSigns hr i j x y (fun _ => false) → gaugeChange P G i j x y = 1)
    (h : HasSigns hr i j x y s) (h' : HasSigns hr i' j' x' y' s) :
    gaugeChange P G i j x y = gaugeChange P G i' j' x' y' := by
  obtain ⟨m, hm, hm'⟩ : ∃ m : Bool × Bool, m ≠ i ∧ m ≠ i' := by
    clear * -
    revert i i'
    decide
  have hright {i i' j x y x' y'} (h : HasSigns hr i j x y s) (h' : HasSigns hr i' j x' y' s) :
      gaugeChange P G i j x y = gaugeChange P G i' j x' y' := by
    have h1 {i x y} (h : HasSigns hr i j x y s) :
        gaugeChange P G i j x y = star (gaugeChange P G j i y x) := by
      obtain ⟨q, hq⟩ := exists_lifts_gaugeChange (P := P) hG h.symm
      have h2 := (gaugeChange_mul (P := P) hG h h.symm).trans
        (hone i i x x ⟨h.1, h.1, rfl, fun k => opposite_self _⟩)
      rw [← mul_one (star _), ← h2, ← mul_assoc, star_mul_self_of_lifts hq, one_mul]
    rw [h1 h, h1 h', gaugeChange_eq_of_left hB hG hone h.symm h'.symm]
  obtain ⟨a, b, -, h1, -, -⟩ := exists_hasSigns (s := s) (j := m) (j' := m) hr
    (fun e => (hm e.symm).elim) (fun e => (hm e.symm).elim)
  obtain ⟨a', b', -, h2, -, -⟩ := exists_hasSigns (s := s) (j := m) (j' := m) hr
    (fun e => (hm' e.symm).elim) (fun e => (hm' e.symm).elim)
  exact (gaugeChange_eq_of_left hB hG hone h h1).trans
    ((hright h1 h2).trans (gaugeChange_eq_of_left hB hG hone h2 h'))

/-- **Developing maps.**  A flat connection has gauges on the four charts in which the changes of
frames are rotations that depend only on the signs between the square roots. -/
theorem exists_developing (hB : P.IsConnection B)
    (hflat : ∀ i, ∀ x ∈ band i, ∀ μ ν, curvature B i x μ ν = 0) :
    ∃ (G : Bool × Bool → E3 → ℍ[ℝ]) (ρ : (Bool → Bool) → End3),
      (∀ i, IsFlatGauge B i (band i) (G i)) ∧ (∀ s, ∃ q, LiftsRotation q (ρ s)) ∧
      (∀ s t, ρ s * ρ t = ρ fun k => Bool.xor (s k) (t k)) ∧
      ∀ i j x y, (flatAtlas hr).IsRegularPoint i x → (flatAtlas hr).IsRegularPoint j y →
        coverPoint r i x = coverPoint r j y →
          conjTurn (G j y) * P.transition i j x y * star (conjTurn (G i x)) =
            ρ fun k => opposite (entry k (rootPair j y)) (entry k (rootPair i x)) := by
  obtain ⟨G, hG, hone⟩ := exists_gauges hB hflat
  choose X Y Z h _ _ using fun s => exists_hasSigns (i := (false, false)) (j := (true, false))
    (j' := (true, false)) (s := s) hr (by simp) (by simp)
  refine ⟨G, fun s => gaugeChange P G _ _ (X s) (Y s), hG,
    fun s => exists_lifts_gaugeChange hG (h s), fun s t => ?_, fun i j x y hx hy hxy =>
      gaugeChange_eq hB hG hone ⟨hx, hy, hxy, fun _ => rfl⟩ (h _)⟩
  set v := cornerPair fun m => if m = (false, false) then false else
    if m = (true, false) then t true else Bool.xor (s m.1) (t m.1)
  have hv : ∀ k, entry k v ≠ 0 := entry_cornerPair_ne_zero _
  have h1 : 0 < bandHeight (false, false) v := by
    rw [bandHeight_cornerPair]
    simp
  have h2 : 0 < bandHeight (true, false) (signPair t v) := by
    rw [bandHeight_signPair, bandHeight_cornerPair]
    cases t true <;> simp
  have h3 : 0 < bandHeight (false, true) (signPair s (signPair t v)) := by
    rw [bandHeight_signPair, bandHeight_signPair, bandHeight_cornerPair]
    cases t false <;> cases s false <;> simp
  have h4 := hasSigns_rootPoint hr hv h1 h2
  have h5 := hasSigns_rootPoint hr (entry_signPair_ne_zero hv) h2 h3
  exact (congrArg₂ (· * ·) (gaugeChange_eq hB hG hone (h s) h5)
    (gaugeChange_eq hB hG hone (h t) h4)).trans ((gaugeChange_mul hG h4 h5).trans
      (gaugeChange_eq hB hG hone (h4.trans h5) (h _)))

end GaugeAnalysis.EmptyWebValue

end
