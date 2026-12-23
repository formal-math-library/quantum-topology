/-
An invariant off the axes does not change across a time of crossings.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Flip
import Mathlib.Data.Finset.Max

/-!
# One time of crossings

Just before and just after a time of crossings the stages of a family in general position are
joined to hybrids with turned framings by loose moves off the axes, and these hybrids are joined
to one another by passages, one for each crossing.

## Main results

* `LatticeConjectures.Removal.map_eq_of_event`: one value on both sides.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {M : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The windows are off the ends of the ribbons. -/
theorem EventData.windows_ends {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {A : Set M}
    {F : LooseFamily C} {t₀ : ℝ} (D : EventData ψ N A F t₀) {χ b : Fin D.count → ℝ → ℝ}
    (hχ0 : ∀ i s, s ∈ Icc (-D.radius) (1 + D.radius) → D.size / 4 ≤ |s - D.pos i| → χ i s = 0)
    (hb0 : ∀ i s, s ∈ Icc (-D.radius) (1 + D.radius) → D.radius ≤ |s - D.pos i| → b i s = 0) :
    (∀ i (e : Bool) s, |s - level e| < D.radius → χ i s = 0) ∧
      ∀ i (e : Bool), b i (level e) = 0 := by
  have hR := D.radius_pos
  have hle := D.size_le
  refine ⟨fun i e s hs => ?_, fun i e => ?_⟩
  · obtain ⟨h1, h2⟩ := D.pos_mem i
    obtain ⟨h3, h4⟩ := abs_lt.1 hs
    cases e <;> simp only [level, Bool.false_eq_true, if_false, if_true] at h3 h4
    · exact hχ0 i s ⟨by linarith, by linarith⟩ (le_abs.2 (.inr (by linarith [D.size_pos])))
    · exact hχ0 i s ⟨by linarith, by linarith⟩ (le_abs.2 (.inl (by linarith [D.size_pos])))
  · obtain ⟨h1, h2⟩ := D.pos_mem i
    cases e <;> simp only [level, Bool.false_eq_true, if_false, if_true]
    · exact hb0 i 0 ⟨by linarith, by linarith⟩ (le_abs.2 (.inr (by linarith)))
    · exact hb0 i 1 ⟨by linarith, by linarith⟩ (le_abs.2 (.inl (by linarith)))

/-- At the time of the crossings the framings that turn in the windows are independent of the
velocities. -/
theorem EventData.hybridFraming_independent {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {A : Set M}
    {F : LooseFamily C} {t₀ : ℝ} (D : EventData ψ N A F t₀) (htI : t₀ ∈ Icc (0 : ℝ) 1)
    {χ b : Fin D.count → ℝ → ℝ} {κ : ℝ → ℝ} (hκ0 : κ 0 = 0) (hb01 : ∀ i s, b i s ∈ Icc (0 : ℝ) 1)
    (hb0 : ∀ i s, s ∈ Icc (-D.radius) (1 + D.radius) → D.radius ≤ |s - D.pos i| → b i s = 0)
    (hapart : ∀ i j s, j ≠ i → D.rib j = D.rib i → b i s ≠ 0 → b j s = 0) :
    ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![deriv (fun s => F.strand r (t₀, s)) s,
        hybridFraming F D.rib χ b D.dir t₀ κ r 0 l s] := by
  have hR := D.radius_pos
  intro r s hs l hl
  have ht : hybridTime F D.rib χ t₀ κ r 0 s = t₀ := by simp [hybridTime, hκ0]
  by_cases h : ∃ i, D.rib i = r ∧ b i s ≠ 0
  · obtain ⟨i, rfl, hi⟩ := h
    have hlt : |s - D.pos i| < D.radius :=
      not_le.1 fun hge => hi (hb0 i s ⟨by linarith [hs.1], by linarith [hs.2]⟩ hge)
    rw [hybridFraming_eq_window rfl fun j hj he => hapart i j s hj he hi, ht]
    exact D.framing_segment i s hlt.le _
      ⟨mul_nonneg hl.1 (hb01 i s).1, mul_le_one₀ hl.2 (hb01 i s).1 (hb01 i s).2⟩
  · simp only [not_exists, not_and, not_not] at h
    rw [hybridFraming_eq (fun i hi => h i hi), ht]
    exact (F.isLoose t₀ htI).framing_independent r s hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {W A : Set M} {m : ℕ}
  {σ : Fin m → ℝ × ℝ × ℝ → M} {X : Type*}

omit [CompleteSpace E] in
/-- A value that is constant along drawn paths of hybrids is that of the stage at a shift of the
time on the hybrid with that shift in every window. -/
theorem map_eq_of_hybridPath {f : InManifold C o → X} {F : LooseFamily C} {n : ℕ}
    {rib : Fin n → Fin F.graph.ribbons} {χ b : Fin n → ℝ → ℝ} {dir : Fin n → ℝ × ℝ × ℝ} {κ : ℝ → ℝ}
    {t₀ g d : ℝ} (hκid : ∀ x, |x| ≤ g → κ x = x) (hd0 : 0 < d) (hdg : d ≤ g)
    (hex : ∀ p : ℝ × (Fin n → ℝ), (‖p‖ ≤ d ∧ ∀ i, p.1 + p.2 i ≠ 0) → ∀ l ∈ Icc (0 : ℝ) 1,
      ∃ T : InManifold C o,
        T.figure = Figure.image I ψ (shapeFigure (hybridShape F rib χ b dir t₀ κ p l)))
    (hpath : ∀ π : ℝ → (ℝ × (Fin n → ℝ)) × ℝ, ContDiff ℝ ∞ π →
      (∀ t ∈ Icc (0 : ℝ) 1, (‖(π t).1‖ ≤ d ∧ ∀ i, (π t).1.1 + (π t).1.2 i ≠ 0) ∧
        (π t).2 ∈ Icc (0 : ℝ) 1) → ∀ T T' : InManifold C o,
      T.figure =
          Figure.image I ψ (shapeFigure (hybridShape F rib χ b dir t₀ κ (π 0).1 (π 0).2)) →
      T'.figure =
          Figure.image I ψ (shapeFigure (hybridShape F rib χ b dir t₀ κ (π 1).1 (π 1).2)) →
        f T = f T')
    (hnorm : ∀ (q : ℝ) (a : Fin n → ℝ), |q| ≤ d → (∀ i, |a i| ≤ d) →
      ‖((q, a) : ℝ × (Fin n → ℝ))‖ ≤ d)
    {ε' : ℝ} (hε' : |ε'| = d) {T₀ T₁ : InManifold C o}
    (h0 : T₀.figure = Figure.image I ψ (shapeFigure (F.shapeAt (t₀ + ε'))))
    (h1 : T₁.figure =
      Figure.image I ψ (shapeFigure (hybridShape F rib χ b dir t₀ κ (0, fun _ => ε') 1))) :
    f T₀ = f T₁ := by
  have h01 : ∀ t : ℝ, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hne : ε' ≠ 0 := fun h => by rw [h, abs_zero] at hε'; linarith
  have hg0 : ‖((0 : ℝ), fun _ : Fin n => ε')‖ ≤ d ∧
      ∀ i : Fin n, (0 : ℝ) + (fun _ : Fin n => ε') i ≠ 0 :=
    ⟨hnorm _ _ (by rw [abs_zero]; exact hd0.le) (fun _ => hε'.le),
      fun i => by rw [zero_add]; exact hne⟩
  obtain ⟨Tm, hTm⟩ := hex _ hg0 0 (left_mem_Icc.2 zero_le_one)
  have e0 : shapeFigure (F.shapeAt (t₀ + ε')) =
      shapeFigure (hybridShape F rib χ b dir t₀ κ (ε', 0) 0) := by
    rw [hybridShape_zero, hκid _ (hε'.le.trans hdg)]
  have h2 : f T₀ = f Tm := by
    refine hpath (fun t => ((ε' * (1 - Real.smoothTransition t),
      fun _ => ε' * Real.smoothTransition t), 0)) ?_ (fun t _ => ⟨⟨hnorm _ _ ?_ fun i => ?_,
        fun i => ?_⟩, left_mem_Icc.2 zero_le_one⟩) T₀ Tm ?_ ?_
    · exact (((contDiff_const.mul (contDiff_const.sub Real.smoothTransition.contDiff)).prodMk
        (contDiff_pi.2 fun _ => contDiff_const.mul Real.smoothTransition.contDiff))).prodMk
        contDiff_const
    · rw [abs_mul, hε', abs_of_nonneg (sub_nonneg.2 (h01 t).2)]
      exact mul_le_of_le_one_right hd0.le (by linarith [(h01 t).1])
    · rw [abs_mul, hε', abs_of_nonneg (h01 t).1]
      exact mul_le_of_le_one_right hd0.le (h01 t).2
    · rw [← mul_add, sub_add_cancel, mul_one]
      exact hne
    · simp only [Real.smoothTransition.zero, sub_zero, mul_one, mul_zero]
      rw [show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, ← e0]
      exact h0
    · simp only [Real.smoothTransition.one, sub_self, mul_one, mul_zero]
      exact hTm
  refine h2.trans (hpath (fun t => ((0, fun _ => ε'), Real.smoothTransition t))
    ((contDiff_const.prodMk Real.smoothTransition.contDiff)) (fun t _ => ⟨hg0, h01 t⟩) Tm T₁
    ?_ ?_)
  · simpa only [Real.smoothTransition.zero] using hTm
  · simpa only [Real.smoothTransition.one] using h1

/-- **One time of crossings.** A function that is invariant under loose moves off `A` and takes
one value on the two sides of every passage takes one value on the stages just before and just
after a time of crossings of a family in general position. -/
theorem map_eq_of_event {f : InManifold C o → X} (hψ : IsSpaceChart o ψ N) (hW : MapsTo ψ N W)
    (hU : IsOpen (W \ A)) (hσ : ∀ j, IsSpaceChart o (σ j) univ)
    (hdisj : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hA : A = ⋃ j, range fun z : ℝ => σ j (0, 0, z)) (F : LooseFamily C)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N)
    (hpl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, ψ (F.plaque c (t, q)) ∉ A)
    (htr : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j z,
      σ j (0, 0, z) = ψ (F.strand r (t, s)) →
      LinearIndependent ℝ ![fderiv ℝ (F.strand r) (t, s) (1, 0),
        fderiv ℝ (F.strand r) (t, s) (0, 1),
        deriv (invFunOn ψ N ∘ fun z : ℝ => σ j (0, 0, z)) z])
    (hlevel : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ e, ψ (F.strand r (t, level e)) ∉ A)
    (hf : ∀ T T', IsLooseMove (W \ A) T T' → f T = f T')
    (hpass : ∀ T T', IsPassage W A T T' → f T = f T') {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ d ∈ Ioc (0 : ℝ) δ, ∀ T T' : InManifold C o,
      T.figure = Figure.image I ψ (shapeFigure (F.shapeAt (t₀ - d))) →
      T'.figure = Figure.image I ψ (shapeFigure (F.shapeAt (t₀ + d))) → f T = f T' := by
  classical
  obtain ⟨D⟩ := exists_eventData hψ hW hU hσ hdisj hA F hF hpl htr hlevel ht₀
  obtain ⟨χ, b, hχ, hb, hχp, hbp, hχ01, hb01, hχ1, hb1, hχ0, hb0, hχb, hapart, hsep⟩ :=
    D.exists_windows
  obtain ⟨κ, hκ, hκm, hκ0, hκle, hκid⟩ := exists_timeClamp D.gap_pos
  have hR := D.radius_pos
  have hle := D.size_le
  obtain ⟨hend, hbend⟩ := D.windows_ends hχ0 hb0
  have htI : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₀
  have hind := D.hybridFraming_independent (χ := χ) htI hκ0 hb01 hb0 hapart
  obtain ⟨ε, hε, hloose⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (eventually_isLoose_hybridShape (F := F) (rib := D.rib) (e := D.dir) (t₀ := t₀) hχ hb hχp hbp hκ
      hκ0 (fun u => D.time_mem (by rw [add_sub_cancel_left]; exact hκle u)) hR hend hbend hind)
  refine ⟨min ε (min (D.gap / 4) (D.size / 4)),
    lt_min hε (lt_min (by linarith [D.gap_pos]) (by linarith [D.size_pos])),
    fun d hd T T' hT hT' => ?_⟩
  obtain ⟨hd0, hd'⟩ := hd
  have hdε : d ≤ ε := hd'.trans (min_le_left _ _)
  have hdg : d ≤ D.gap / 4 := hd'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hds : d ≤ D.size / 4 := hd'.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- hybrids with small shifts, none of them zero
  let Good : ℝ × (Fin D.count → ℝ) → Prop := fun p => ‖p‖ ≤ d ∧ ∀ i, p.1 + p.2 i ≠ 0
  let Drawn : InManifold C o → ℝ × (Fin D.count → ℝ) → ℝ → Prop := fun T p l =>
    T.figure = Figure.image I ψ (shapeFigure (hybridShape F D.rib χ b D.dir t₀ κ p l))
  have hl : ∀ p, Good p → ∀ l ∈ Icc (0 : ℝ) 1,
      (hybridShape F D.rib χ b D.dir t₀ κ p l).IsLoose := fun p hp =>
    hloose (show p ∈ Metric.closedBall 0 ε by
      rw [mem_closedBall_zero_iff]
      exact hp.1.trans hdε)
  have hex : ∀ p, Good p → ∀ l ∈ Icc (0 : ℝ) 1, ∃ T : InManifold C o, Drawn T p l :=
    fun p hp l h => exists_looseGraph hψ (hl p hp l h) (D.hybrid_subset hF hκle p l)
  have hpath : ∀ π : ℝ → (ℝ × (Fin D.count → ℝ)) × ℝ, ContDiff ℝ ∞ π →
      (∀ t ∈ Icc (0 : ℝ) 1, Good (π t).1 ∧ (π t).2 ∈ Icc (0 : ℝ) 1) → ∀ T T' : InManifold C o,
      Drawn T (π 0).1 (π 0).2 → Drawn T' (π 1).1 (π 1).2 → f T = f T' := by
    intro π hπ hgood T T' h0 h1
    obtain ⟨G, hG⟩ := exists_hybridFamily (F := F) (rib := D.rib) (e := D.dir) (t₀ := t₀)
      hχ hb hκ hπ
      fun t ht => hl _ (hgood t ht).1 _ (hgood t ht).2
    refine hf _ _ ⟨ψ, N, G, hψ, fun t ht => ?_, by rw [hG]; exact h0, by rw [hG]; exact h1⟩
    rw [hG]
    refine ⟨D.hybrid_subset hF hκle _ _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hW (D.hybrid_subset hF hκle _ _ hx), D.notMem_hybrid hχ1 hsep hκle
      (fun i h => (hgood t ht).1.2 i (hκm.injective (h.trans hκ0.symm))) hx⟩
  have hnorm : ∀ (q : ℝ) (a : Fin D.count → ℝ), |q| ≤ d → (∀ i, |a i| ≤ d) →
      ‖((q, a) : ℝ × (Fin D.count → ℝ))‖ ≤ d := fun q a hq ha => by
    rw [Prod.norm_def]
    exact max_le (by rwa [Real.norm_eq_abs]) ((pi_norm_le_iff_of_nonneg hd0.le).2 fun i => by
      rw [Real.norm_eq_abs]
      exact ha i)
  have side := fun ε' (hε' : |ε'| = d) T₀ T₁ h0 h1 =>
    map_eq_of_hybridPath (T₀ := T₀) (T₁ := T₁) hκid hd0 hdg hex hpath hnorm hε' h0 h1
  -- the flips
  let vec : Finset (Fin D.count) → Fin D.count → ℝ := fun S j => if j ∈ S then d else -d
  have hvec : ∀ S j, |vec S j| = d := fun S j => by
    simp only [vec]
    split_ifs <;> simp [abs_of_pos hd0]
  have hvec0 : ∀ S j, vec S j ≠ 0 := fun S j h => by
    have := hvec S j
    rw [h, abs_zero] at this
    linarith
  have hgv : ∀ S, Good (0, vec S) := fun S =>
    ⟨hnorm _ _ (by rw [abs_zero]; exact hd0.le) (fun j => (hvec S j).le), fun j => by
      rw [zero_add]
      exact hvec0 S j⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  choose G hG using fun S => hex _ (hgv S) 1 one
  have hflip : ∀ S : Finset (Fin D.count), f (G S) = f (G ∅) := by
    intro S
    induction S using Finset.induction with
    | empty => rfl
    | insert i S hi ih =>
      refine Eq.trans ?_ ih
      have hins : vec (insert i S) = update (vec S) i d := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [vec]
        · simp [vec, hj]
      have hS : vec S = update (vec (insert i S)) i (-d) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [vec, hi]
        · simp [vec, hj]
      have key : ∀ S₀ S₁ : Finset (Fin D.count), vec S₀ i = -D.side i * d →
          vec S₁ = update (vec S₀) i (D.side i * d) → f (G S₀) = f (G S₁) := fun S₀ S₁ h0 h1 =>
        hpass _ _ (D.isPassage_flip hψ hW hF hχ hχ01 hχ1 hb1 hχ0 hχb hapart hsep hκ hκ0 hκle hκid
          hκm.injective hd0 hdg hds (hvec0 S₀) i h0 (hl _ (hgv S₀) 1 one)
          (h1 ▸ hl _ (hgv S₁) 1 one) (hG S₀)
          (h1 ▸ hG S₁))
      rcases D.side_sign i with h | h
      · exact (key S (insert i S) (by simp [vec, hi, h]) (by rw [hins, h, one_mul])).symm
      · exact key (insert i S) S (by simp [vec, h]) (by rw [h, neg_one_mul]; exact hS)
  calc f T = f (G ∅) := side (-d) (by rw [abs_neg, abs_of_pos hd0]) T _
        (by rwa [← sub_eq_add_neg]) (by simpa [vec] using hG ∅)
    _ = f (G Finset.univ) := (hflip _).symm
    _ = f T' := (side d (abs_of_pos hd0) T' _ hT' (by simpa [vec] using hG Finset.univ)).symm

end LatticeConjectures.Removal
