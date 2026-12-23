/-
Two hybrids that differ in one window differ by a passage.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.EventWindows
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Passage

/-!
# Flipping one window

At a time of crossings, two hybrids with turned framings and no common shift of time that differ
only by the sign of the shift in one window differ by a passage through the axis in the box of
that crossing.

## Main results

* `LatticeConjectures.Removal.EventData.notMem_hybrid`: hybrids without a stage of crossings in
  their windows miss `A`.
* `LatticeConjectures.Removal.EventData.isPassage_flip`: the passage.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {M : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {A : Set M} {F : LooseFamily C} {t₀ : ℝ}
  {D : EventData ψ N A F t₀} {χ b : Fin D.count → ℝ → ℝ} {κ : ℝ → ℝ}

/-- A hybrid whose time in no window is the time of the crossings misses `A`. -/
theorem EventData.notMem_hybrid (D : EventData ψ N A F t₀) {χ b : Fin D.count → ℝ → ℝ}
    (hχ1 : ∀ i, χ i (D.pos i) = 1)
    (hsep : ∀ i j s, j ≠ i → D.rib j = D.rib i → |s - D.pos i| ≤ D.radius →
      χ j s = 0 ∧ b j s = 0) (hκle : ∀ x, |κ x| ≤ D.gap) {p : ℝ × (Fin D.count → ℝ)} {l : ℝ}
    (hp : ∀ i, κ (p.1 + p.2 i) ≠ 0) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ shapePoints (hybridShape F D.rib χ b D.dir t₀ κ p l)) : ψ x ∉ A := by
  intro hA
  rcases hx with hx | hx
  · simp only [mem_iUnion, mem_image] at hx
    obtain ⟨r, s, hs, rfl⟩ := hx
    have hgap : |hybridTime F D.rib χ t₀ κ r p s - t₀| ≤ D.gap := by
      rw [hybridTime, add_sub_cancel_left]
      exact hκle _
    obtain ⟨h, i, rfl, rfl⟩ := D.crossing r _ hgap s hs hA
    have hw : ∀ j ≠ i, D.rib j = D.rib i → χ j (D.pos i) = 0 := fun j hj he =>
      (hsep i j _ hj he (by rw [sub_self, abs_zero]; exact D.radius_pos.le)).1
    rw [hybridTime_eq_window rfl hw, hχ1, mul_one] at h
    exact hp i (by linarith)
  · simp only [mem_iUnion, mem_image] at hx
    obtain ⟨c, q, hq, rfl⟩ := hx
    exact D.plaque_notMem _ (by rw [add_sub_cancel_left]; exact hκle _) c q hq hA

/-- The points of a hybrid lie in the domain of the chart. -/
theorem EventData.hybrid_subset (D : EventData ψ N A F t₀)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N) {χ b : Fin D.count → ℝ → ℝ}
    (hκle : ∀ x, |κ x| ≤ D.gap) (p : ℝ × (Fin D.count → ℝ)) (l : ℝ) :
    shapePoints (hybridShape F D.rib χ b D.dir t₀ κ p l) ⊆ N := fun x hx => by
  obtain ⟨u, hu⟩ := exists_mem_shapePoints hx
  exact hF _ (D.time_mem (by rw [add_sub_cancel_left]; exact hκle u)) hu

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A shift of the time in one window changes no time outside it. -/
theorem sum_update_window {n : ℕ} {m : ℕ} {rib : Fin n → Fin m} {χ : Fin n → ℝ → ℝ}
    (a : Fin n → ℝ) (v : ℝ) (i : Fin n) {r : Fin m} {s : ℝ} (h : rib i = r → χ i s = 0) :
    ∑ j, (if rib j = r then update a i v j * χ j s else 0) =
      ∑ j, if rib j = r then a j * χ j s else 0 :=
  Finset.sum_congr rfl fun j _ => by
    split_ifs with hj
    · rcases eq_or_ne j i with rfl | hne
      · rw [h hj, mul_zero, mul_zero]
      · rw [update_of_ne hne]
    · rfl

/-- The framing of a hybrid with turned framings does not depend on the shift in a window. -/
theorem EventData.hybridFraming_update (D : EventData ψ N A F t₀) {χ b : Fin D.count → ℝ → ℝ}
    (hχb : ∀ i s, χ i s ≠ 0 → b i s = 1)
    (hapart : ∀ i j s, j ≠ i → D.rib j = D.rib i → b i s ≠ 0 → b j s = 0)
    (a : Fin D.count → ℝ) (v : ℝ) (i : Fin D.count) (r' : Fin F.graph.ribbons) (s : ℝ) :
    hybridFraming F D.rib χ b D.dir t₀ κ r' (0, update a i v) 1 s =
      hybridFraming F D.rib χ b D.dir t₀ κ r' (0, a) 1 s := by
  by_cases h : D.rib i = r' ∧ χ i s ≠ 0
  · have hbi := hχb i s h.2
    have hz : ∀ j ≠ i, D.rib j = r' → b j s = 0 := fun j hj he =>
      hapart i j s hj (he.trans h.1.symm) (by rw [hbi]; exact one_ne_zero)
    rw [hybridFraming_eq_window h.1 hz, hybridFraming_eq_window h.1 hz, hbi]
    simp
  · have ht : hybridTime F D.rib χ t₀ κ r' (0, update a i v) s =
        hybridTime F D.rib χ t₀ κ r' (0, a) s :=
      congrArg (fun x => t₀ + κ (0 + x))
        (sum_update_window a v i fun hj => not_not.1 fun hc => h ⟨hj, hc⟩)
    simp only [hybridFraming, ht]

/-- A hybrid with a changed shift in one window is the hybrid with one strand replaced. -/
theorem EventData.hybridShape_update (D : EventData ψ N A F t₀) {χ b : Fin D.count → ℝ → ℝ}
    (hχb : ∀ i s, χ i s ≠ 0 → b i s = 1)
    (hapart : ∀ i j s, j ≠ i → D.rib j = D.rib i → b i s ≠ 0 → b j s = 0)
    (a : Fin D.count → ℝ) (v : ℝ) (i : Fin D.count) :
    hybridShape F D.rib χ b D.dir t₀ κ (0, update a i v) 1 =
      replaceStrand (hybridShape F D.rib χ b D.dir t₀ κ (0, a) 1) (D.rib i) fun s =>
        F.strand (D.rib i) (hybridTime F D.rib χ t₀ κ (D.rib i) (0, update a i v) s, s) := by
  refine congrArg₂ (fun S V => Shape.mk F.graph F.colouring S V fun c q =>
    F.plaque c (t₀ + κ 0, q)) ?_
    (funext fun r' => funext fun s => D.hybridFraming_update hχb hapart a v i r' s)
  funext r'
  rcases eq_or_ne r' (D.rib i) with rfl | hne
  · rw [update_self]
  · rw [update_of_ne hne]
    funext s
    exact congrArg (fun x => F.strand r' (t₀ + κ (0 + x), s))
      (sum_update_window a v i fun hj => absurd hj.symm hne)

/-- Outside the window of a crossing a hybrid keeps off its box. -/
theorem EventData.strand_notMem_box (D : EventData ψ N A F t₀) {χ b : Fin D.count → ℝ → ℝ}
    (hsep : ∀ i j s, j ≠ i → D.rib j = D.rib i → |s - D.pos i| ≤ D.radius →
      χ j s = 0 ∧ b j s = 0)
    (hχ0 : ∀ i s, s ∈ Icc (-D.radius) (1 + D.radius) → D.size / 4 ≤ |s - D.pos i| → χ i s = 0)
    (hκ0 : κ 0 = 0) (hκle : ∀ x, |κ x| ≤ D.gap) (i : Fin D.count)
    {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hβcoord : ∀ y, ∃ x : ℝ × ℝ × ℝ, ‖x‖ ≤ 2 * D.size ∧ β y = D.coord i x)
    (hβout : ∀ z, |z| ≤ D.radius → D.size / 2 < |z| → D.coord i (0, 0, z) ∉ β '' Icc 0 1) :
    ∀ (c : Fin D.count → ℝ) r', ∀ s ∈ Icc (0 : ℝ) 1,
      (r' ≠ D.rib i ∨ s ∉ Icc (D.pos i - D.size / 2) (D.pos i + D.size / 2)) →
      F.strand r' (hybridTime F D.rib χ t₀ κ r' (0, c) s, s) ∉ β '' Icc 0 1 := by
  intro c r' s hs hout
  have hη := D.size_pos
  have hR := D.radius_pos
  have hle := D.size_le
  by_cases hcase : r' ≠ D.rib i ∨ D.radius ≤ |s - D.pos i|
  · rintro ⟨y, -, hy⟩
    obtain ⟨x, hx, hxy⟩ := hβcoord y
    exact D.strand_far i x hx _ (by rw [hybridTime, add_sub_cancel_left]; exact hκle _) r' s hs
      hcase (hy.symm.trans hxy)
  · simp only [not_or, not_ne_iff, not_le] at hcase
    obtain ⟨rfl, hs'⟩ := hcase
    have hbig : D.size / 2 < |s - D.pos i| := by
      by_contra hsm
      obtain ⟨h1, h2⟩ := abs_le.1 (not_lt.1 hsm)
      exact hout.elim (fun h => h rfl) fun h => h ⟨by linarith, by linarith⟩
    rw [hybridTime_eq_window rfl (fun j hj he => (hsep i j s hj he hs'.le).1), zero_add,
      hχ0 i s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith),
      mul_zero, hκ0]
    have e := hβout (s - D.pos i) hs'.le hbig
    rwa [D.coord_plane, mul_zero, add_sub_cancel] at e

/-- The graph of a small shift in a window stays in the unit interval. -/
theorem EventData.graph_mem_Ioo (D : EventData ψ N A F t₀) (i : Fin D.count)
    {f : ℝ → ℝ} (hf : ∀ s, f s ∈ Icc (0 : ℝ) 1) (hκid : ∀ x, |x| ≤ D.gap / 4 → κ x = x) {d : ℝ}
    (hd : 0 < d) (hdg : d ≤ D.gap / 4) (hds : d ≤ D.size / 4) (c : ℝ) (hc : |c| = d) (s : ℝ) :
    1 / 2 + D.side i * κ (c * f s) / D.size ∈ Ioo (0 : ℝ) 1 := by
  have hη := D.size_pos
  have hsmall : |κ (c * f s)| ≤ D.size / 4 := by
    have h : |c * f s| ≤ d := by
      rw [abs_mul, hc, abs_of_nonneg (hf s).1]
      exact mul_le_of_le_one_right hd.le (hf s).2
    rw [hκid _ (h.trans hdg)]
    exact h.trans hds
  have h : |D.side i * κ (c * f s) / D.size| ≤ 1 / 4 := by
    rw [abs_div, abs_mul, abs_of_pos hη, div_le_iff₀ hη]
    rcases D.side_sign i with h | h <;> rw [h] <;> simp <;> linarith
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨by linarith, by linarith⟩

/-- The squares of a hybrid keep off the box of a crossing. -/
theorem EventData.plaque_notMem_box (D : EventData ψ N A F t₀) (hκle : ∀ x, |κ x| ≤ D.gap)
    (i : Fin D.count) {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hβcoord : ∀ y, ∃ x : ℝ × ℝ × ℝ, ‖x‖ ≤ 2 * D.size ∧ β y = D.coord i x) (u : ℝ)
    (c : Fin F.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    F.plaque c (t₀ + κ u, q) ∉ β '' Icc 0 1 := by
  rintro ⟨y, -, hy⟩
  obtain ⟨x, hx, hxy⟩ := hβcoord y
  exact D.plaque_far i x hx _ (by rw [add_sub_cancel_left]; exact hκle _) c q hq
    (hy.symm.trans hxy)

/-- At the crossing small shifts against and along the direction of time lie on the two sides of
the middle. -/
theorem EventData.graph_sides_shift (D : EventData ψ N A F t₀) (i : Fin D.count) {d : ℝ}
    (hd : 0 < d) (hdg : d ≤ D.gap / 4) (hκid : ∀ x, |x| ≤ D.gap / 4 → κ x = x) :
    1 / 2 + D.side i * κ (-D.side i * d) / D.size < 1 / 2 ∧
      1 / 2 < 1 / 2 + D.side i * κ (D.side i * d) / D.size := by
  have hη := D.size_pos
  have hs : ∀ c, |c| = d → κ c = c := fun c hc => hκid c (hc.le.trans hdg)
  have hpos := div_pos hd hη
  rcases D.side_sign i with h | h <;> rw [h, hs _ (by simp [abs_of_pos hd]),
    hs _ (by simp [abs_of_pos hd])] <;> simp [neg_div] <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **A flip of one window is a passage.** -/
theorem EventData.isPassage_flip (D : EventData ψ N A F t₀) {W : Set M}
    (hψ : IsSpaceChart o ψ N) (hW : MapsTo ψ N W)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N) {χ b : Fin D.count → ℝ → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hχ01 : ∀ i s, χ i s ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ i, χ i (D.pos i) = 1)
    (hb1 : ∀ i s, |s - D.pos i| ≤ D.size / 2 → b i s = 1)
    (hχ0 : ∀ i s, s ∈ Icc (-D.radius) (1 + D.radius) → D.size / 4 ≤ |s - D.pos i| → χ i s = 0)
    (hχb : ∀ i s, χ i s ≠ 0 → b i s = 1)
    (hapart : ∀ i j s, j ≠ i → D.rib j = D.rib i → b i s ≠ 0 → b j s = 0)
    (hsep : ∀ i j s, j ≠ i → D.rib j = D.rib i → |s - D.pos i| ≤ D.radius →
      χ j s = 0 ∧ b j s = 0)
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ 0 = 0) (hκle : ∀ x, |κ x| ≤ D.gap)
    (hκid : ∀ x, |x| ≤ D.gap / 4 → κ x = x) (hκinj : Function.Injective κ) {d : ℝ} (hd : 0 < d)
    (hdg : d ≤ D.gap / 4) (hds : d ≤ D.size / 4) {a : Fin D.count → ℝ} (ha : ∀ j, a j ≠ 0)
    (i : Fin D.count) (hai : a i = -D.side i * d)
    (hloose : (hybridShape F D.rib χ b D.dir t₀ κ (0, a) 1).IsLoose)
    (hloose' : (hybridShape F D.rib χ b D.dir t₀ κ (0, update a i (D.side i * d)) 1).IsLoose)
    {T T' : InManifold C o}
    (hT : T.figure = Figure.image I ψ
      (shapeFigure (hybridShape F D.rib χ b D.dir t₀ κ (0, a) 1)))
    (hT' : T'.figure = Figure.image I ψ
      (shapeFigure (hybridShape F D.rib χ b D.dir t₀ κ (0, update a i (D.side i * d)) 1))) :
    IsPassage W A T T' := by
  have hη := D.size_pos
  have hR := D.radius_pos
  have hle := D.size_le
  obtain ⟨hp1, hp2⟩ := D.pos_mem i
  obtain ⟨β, hβ, hβdet, hβinj, hβN, hβcoord, hβaxis, hβplane, hβdir, hβout⟩ := D.exists_box i
  set a' := update a i (D.side i * d) with ha'
  set r := D.rib i with hr
  have hside : D.side i * D.side i = 1 := by rcases D.side_sign i with h | h <;> rw [h] <;> norm_num
  have hgood : ∀ c : Fin D.count → ℝ, (∀ j, c j ≠ 0) →
      ∀ j, κ (((0 : ℝ), c).1 + ((0 : ℝ), c).2 j) ≠ 0 :=
    fun c hc j h => hc j (hκinj (((congrArg κ (zero_add (c j))).symm.trans h).trans hκ0.symm))
  -- near the crossing only its window is active
  have hnear : ∀ (c : Fin D.count → ℝ) (s : ℝ), |s - D.pos i| ≤ D.radius →
      hybridTime F D.rib χ t₀ κ r (0, c) s = t₀ + κ (c i * χ i s) := fun c s hs => by
    rw [hybridTime_eq_window rfl (fun j hj he => (hsep i j s hj he hs).1), zero_add]
  set γ := fun s => F.strand r (hybridTime F D.rib χ t₀ κ r (0, a') s, s) with hγ
  have hshape : hybridShape F D.rib χ b D.dir t₀ κ (0, a') 1 =
      replaceStrand (hybridShape F D.rib χ b D.dir t₀ κ (0, a) 1) r γ :=
    D.hybridShape_update hχb hapart a (D.side i * d) i
  set A' := D.pos i - D.size / 2 with hA'
  set B' := D.pos i + D.size / 2 with hB'
  have hseg : ∀ s ∈ Icc A' B', |s - D.pos i| ≤ D.size / 2 := fun s hs =>
    abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hunit : ∀ s ∈ Icc A' B', s ∈ Icc (-D.radius) (1 + D.radius) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set V := fun (c : ℝ) (s : ℝ) => 1 / 2 + D.side i * κ (c * χ i s) / D.size with hV
  have hVc : ∀ c, ContDiff ℝ ∞ (V c) := fun c => contDiff_const.add
    ((contDiff_const.mul (hκ.comp (contDiff_const.mul (hχ i)))).div_const _)
  have hVmem : ∀ c, |c| = d → ∀ s, V c s ∈ Ioo (0 : ℝ) 1 := fun c hc s =>
    D.graph_mem_Ioo i (hχ01 i) hκid hd hdg hds c hc s
  have habs : |D.side i * d| = d ∧ |a i| = d := by
    rw [hai]
    rcases D.side_sign i with h | h <;> rw [h] <;> simp [abs_of_pos hd]
  have hBA : B' - A' = D.size := by simp only [hA', hB']; ring
  have hH : ∀ s ∈ Icc A' B', (s - A') / (B' - A') ∈ Icc (0 : ℝ) 1 := fun s hs => by
    rw [hBA]
    exact ⟨div_nonneg (by linarith [hs.1]) hη.le, (div_le_one hη).2 (by linarith [hs.2])⟩
  have hcurve : ∀ (c : Fin D.count → ℝ), |c i| = d → ∀ s ∈ Icc A' B',
      F.strand r (hybridTime F D.rib χ t₀ κ r (0, c) s, s) =
        β (1 / 2, V (c i) s, (s - A') / (B' - A')) := fun c hc s hs => by
    rw [hβplane _ (Ioo_subset_Icc_self (hVmem _ hc s)) _ (hH s hs),
      hnear c s ((hseg s hs).trans (by linarith)), hBA]
    refine congrArg (F.strand r) (Prod.ext (congrArg (t₀ + ·) ?_) ?_)
    · simp only [hV, add_sub_cancel_left, mul_div_cancel₀ _ hη.ne', ← mul_assoc, hside, one_mul]
    · simp only [hA']
      field_simp
      ring
  have hframeIn : ∀ s ∈ Icc A' B',
      hybridFraming F D.rib χ b D.dir t₀ κ r (0, a) 1 s = D.dir i := fun s hs => by
    rw [hybridFraming_eq_window rfl
      (fun j hj he => (hsep i j s hj he ((hseg s hs).trans (by linarith))).2),
      hb1 i s (hseg s hs)]
    simp
  have hfar := D.strand_notMem_box hsep hχ0 hκ0 hκle i hβcoord hβout
  refine ⟨ψ, N, β, hybridShape F D.rib χ b D.dir t₀ κ (0, a) 1, r, γ, A', B', V (a i),
    V (D.side i * d), D.size⁻¹, ?_, hT, ?_⟩
  swap
  · rw [← hshape]
    exact hT'
  exact {
    chart := hψ
    mapsTo := hW
    box_contDiff := hβ
    box_det := hβdet
    box_injOn := hβinj
    box_mem := hβN
    box_axis := hβaxis
    loose := hloose
    loose' := hshape ▸ hloose'
    points := D.hybrid_subset hF hκle _ _
    notMem := fun x hx => D.notMem_hybrid hχ1 hsep hκle (hgood a ha) hx
    mem_Ioo := ⟨by simp only [hA']; linarith, by simp only [hA', hB']; linarith,
      by simp only [hB']; linarith⟩
    eq_outside := fun s hs hs' => by
      have hbig : D.size / 2 ≤ |s - D.pos i| := by
        by_contra hsm
        obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hsm)
        exact hs' ⟨by linarith, by linarith⟩
      have hz := hχ0 i s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith)
      exact congrArg (fun x => F.strand r (t₀ + κ (0 + x), s))
        (sum_update_window a (D.side i * d) i fun _ => hz)
    strand_outside := hfar a
    plaque_outside := fun k q hq => D.plaque_notMem_box hκle i hβcoord _ k hq
    strand_inside := fun s hs => ⟨hcurve a habs.2 s hs, by
      have h := hcurve a' (by rw [ha', update_self]; exact habs.1) s hs
      rwa [ha', update_self] at h⟩
    framing_inside := ⟨inv_pos.2 hη, fun s hs =>
      ⟨(hframeIn s hs).trans
        (hβdir _ (Ioo_subset_Icc_self (hVmem _ habs.2 s)) _ (hH s hs)).symm,
      (hframeIn s hs).trans
        (hβdir _ (Ioo_subset_Icc_self (hVmem _ habs.1 s)) _ (hH s hs)).symm⟩⟩
    graph_contDiff := ⟨hVc _, hVc _⟩
    graph_mem := fun s _ => ⟨hVmem _ habs.2 s, hVmem _ habs.1 s⟩
    graph_ports := ⟨D.size / 4, by linarith, fun s hs hport => by
      have hbig : D.size / 4 ≤ |s - D.pos i| := by
        rcases hport with h | h
        · exact le_abs.2 (.inr (by simp only [hA'] at h; linarith))
        · exact le_abs.2 (.inl (by simp only [hB'] at h; linarith))
      have hz := hχ0 i s (hunit s hs) hbig
      simp [hV, hz, hκ0]⟩
    graph_sides := by
      have hm : (A' + B') / 2 = D.pos i := by simp only [hA', hB']; ring
      simp only [hV, hm, hχ1, mul_one, hai]
      exact D.graph_sides_shift i hd hdg hκid }

end LatticeConjectures.Removal
