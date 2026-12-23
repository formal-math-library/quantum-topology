/-
Fillings of families of points that nearly match, for proper faces.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.SmallSimplices
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Fillings of nearly matching families

Let the faces of an augmented semi-simplicial space be proper.  If below `N` the points that match
are the faces of a point, then families of points that nearly match are near to the faces of a
family of points.  So the classes of families of small simplices have fillings.

## Main definition

* `FurtherNotions.WeightFiltration.baseMap`: the maps of the levels to the lowest one.

## Main result

* `FurtherNotions.WeightFiltration.exists_face_simplexCones_eq`
-/

open CategoryTheory Filter TopologicalSpace Topology
open Set (diagonal)

namespace FurtherNotions.WeightFiltration

/-- If matching points are the faces of a point, then there are points all of whose faces agree. -/
theorem Filling.exists_isMatching_const {Y : ℕ → Type*} {d : ∀ p, Fin (p + 1) → Y (p + 1) → Y p}
    {N : ℕ} (hfill : ∀ p < N, ∀ y, IsMatching d p y → ∃ t, ∀ i, d p i t = y i) (x : Y 0) :
    ∀ p ≤ N, ∃ x : Y p, IsMatching d p fun _ => x
  | 0, _ => ⟨x, trivial⟩
  | p + 1, hp => by
    obtain ⟨y, hy⟩ := exists_isMatching_const hfill x p (by omega)
    obtain ⟨t, ht⟩ := hfill p hp _ hy
    exact ⟨t, fun i j _ => (ht i).trans (ht j).symm⟩

section Base

variable {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)]

/-- The map of a level of an augmented semi-simplicial space to the lowest one. -/
def baseMap (d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)) : ∀ p, C(Y p, Y 0)
  | 0 => .id _
  | p + 1 => (baseMap d p).comp (d p 0)

variable {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}
  (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
    d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))

include hd in
/-- The faces of a point lie over the same point of the lowest level. -/
theorem baseMap_face (p : ℕ) (i : Fin (p + 1)) (x : Y (p + 1)) :
    baseMap d p (d p i x) = baseMap d (p + 1) x := by
  induction p with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ p ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rfl
    · exact (congrArg (baseMap d p) (hd p 0 i (Fin.zero_le _) x)).trans (ih i _)

/-- If the faces are proper, the maps to the lowest level are. -/
theorem isProperMap_baseMap (hp : ∀ p i, IsProperMap (d p i)) : ∀ p, IsProperMap (baseMap d p)
  | 0 => isProperMap_id
  | p + 1 => (isProperMap_baseMap hp p).comp (hp p 0)

end Base

section Metric

variable {Y : ℕ → Type} [∀ p, MetricSpace (Y p)] {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}
  (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
    d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
  (hproper : ∀ p i, IsProperMap (d p i)) {q : ℕ} {U : Set (Fin (q + 2) → Y (q + 1))} (hU : IsOpen U)
  (hmatch : ∀ v, Filling.IsMatching (fun p i => d p i) (q + 1) v → v ∈ U)

include hproper hU hmatch in
/-- Let `U` be an open set that contains the matching points.  Near a point of the lowest level it
contains the points that nearly match. -/
theorem exists_forall_dist_lt (x : Y 0) : ∃ ε > 0, ∀ v : Fin (q + 2) → Y (q + 1),
    (∀ i, dist (baseMap d (q + 1) (v i)) x < ε) →
      (∀ i j : Fin (q + 1), i ≤ j → dist (d q i (v j.succ)) (d q j (v i.castSucc)) < ε) →
        v ∈ U := by
  by_contra! h
  choose v hvx hv hvU using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  -- an ultrafilter limit of the `v n` matches and is not in `U`
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hle
  have hx : Tendsto (fun n i => baseMap d (q + 1) (v n i)) (hyperfilter ℕ) (𝓝 fun _ => x) :=
    tendsto_pi_nhds.2 fun i => tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hvx n i).le) hzero)
  obtain ⟨w, -, hw⟩ := (IsProperMap.pi_map (f := fun _ : Fin (q + 2) => baseMap d (q + 1))
    fun _ => isProperMap_baseMap hproper (q + 1)).ultrafilter_le_nhds_of_tendsto
      (𝒰 := (hyperfilter ℕ).map v) hx
  have hw' : Tendsto v (hyperfilter ℕ) (𝓝 w) := hw
  refine (hw'.eventually (hU.mem_nhds (hmatch w fun i j hij => ?_))).exists.elim hvU
  have hc : Continuous fun v : Fin (q + 2) → Y (q + 1) =>
    dist (d q i (v j.succ)) (d q j (v i.castSucc)) := by fun_prop
  exact dist_eq_zero.1 (tendsto_nhds_unique ((hc.tendsto w).comp hw')
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hv n i j hij).le) hzero))

include hd hproper hU hmatch in
/-- An open set that contains the matching points contains those that nearly match. -/
theorem exists_nhdsSet_diagonal_forall_mem : ∃ W ∈ 𝓝ˢ (diagonal (Y q)),
    ∀ v : Fin (q + 2) → Y (q + 1),
      (∀ i j : Fin (q + 1), i ≤ j → (d q i (v j.succ), d q j (v i.castSucc)) ∈ W) → v ∈ U := by
  obtain ⟨η, hη⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x => {r : ℝ | 0 < r ∧ ∀ v : Fin (q + 2) → Y (q + 1),
      (∀ i, dist (baseMap d (q + 1) (v i)) x < 2 * r) →
        (∀ i j : Fin (q + 1), i ≤ j → dist (d q i (v j.succ)) (d q j (v i.castSucc)) < 2 * r) →
          v ∈ U})
    (fun x => Set.OrdConnected.convex ⟨fun r hr s hs t ht => ⟨hr.1.trans_le ht.1, fun v hv hv' =>
      hs.2 v (fun i => (hv i).trans_le (by linarith [ht.2])) fun i j hij =>
        (hv' i j hij).trans_le (by linarith [ht.2])⟩⟩)
    fun x => by
      obtain ⟨ε, hε, h⟩ := exists_forall_dist_lt hproper hU hmatch x
      refine ⟨ε / 4, ?_⟩
      filter_upwards [Metric.ball_mem_nhds x (half_pos hε)] with y hy
      refine ⟨by positivity, fun v hv hv' => h v (fun i => ?_) fun i j hij =>
        (hv' i j hij).trans_le (by linarith)⟩
      linarith [dist_triangle (baseMap d (q + 1) (v i)) y x, hv i, Metric.mem_ball.1 hy]
  let b := baseMap d q
  refine ⟨{x | dist (b x.1) (b x.2) < η (b x.2)} ∩ ({x | dist x.1 x.2 < η (b x.1)} ∩
    {x | η (b x.1) < 2 * η (b x.2)}), IsOpen.mem_nhdsSet
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop)))) |>.2 fun x hx => ?_, fun v hv => ?_⟩
  · have h := (hη (b x.2)).1
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, show x.1 = x.2 from hx, dist_self]
    exact ⟨h, h, by linarith⟩
  · have hpos := (hη (baseMap d (q + 1) (v 0))).1
    have h0 (j : Fin (q + 1)) := hv 0 j (Fin.zero_le _)
    simp only [b, Set.mem_inter_iff, Set.mem_ofPred_eq, baseMap_face hd, Fin.castSucc_zero] at hv h0
    refine (hη (baseMap d (q + 1) (v 0))).2 v (fun i => ?_) fun i j hij =>
      (hv i j hij).2.1.trans (h0 j).2.2
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [dist_self]
      positivity
    · exact (h0 j).1.trans (by linarith)

end Metric

/-- **The classes of families of small simplices have fillings** where the points have. -/
theorem exists_face_simplexCones_eq {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)]
    [∀ p, MetrizableSpace (Y p)] {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}
    (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    (hproper : ∀ p i, IsProperMap (d p i)) (K : ∀ p, SmallCones (Set.univ : Set (Y p))) {N : ℕ}
    (hfill : ∀ p < N, ∀ y, Filling.IsMatching (fun p i => d p i) p y → ∃ t, ∀ i, d p i t = y i)
    (X : FilteredType) : ∀ p < N, ∀ y, Filling.IsMatching (simplexCones hd K X).face p y →
      ∃ t, ∀ i, (simplexCones hd K X).face p i t = y i := by
  let := fun p => metrizableSpaceMetric (Y p)
  intro p hp y hy
  rcases p with _ | q
  · choose t ht using fun k => hfill 0 hp (fun i => (y i).out k) trivial
    exact ⟨⟦t⟧, fun i => (congrArg _ (funext fun k => ht k i)).trans (y i).out_eq⟩
  -- choose nearest faces
  let Z : Set (Fin (q + 2) → Y (q + 1)) := {v | Filling.IsMatching (fun p i => d p i) (q + 1) v}
  have hZ : IsClosed Z := by
    simp only [Z, Filling.IsMatching, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)
  have hnear (v : Fin (q + 2) → Y (q + 1)) :
      ∃ t, dist (fun i => d (q + 1) i t) v ≤ 2 * Metric.infDist v Z := by
    obtain ⟨x, hx⟩ := Filling.exists_isMatching_const hfill (baseMap d (q + 1) (v 0)) (q + 1) hp.le
    have hne : Z.Nonempty := ⟨fun _ => x, hx⟩
    have : ∃ z ∈ Z, dist v z ≤ 2 * Metric.infDist v Z := by
      rcases (Metric.infDist_nonneg (x := v) (s := Z)).eq_or_lt with h | h
      · exact ⟨v, (hZ.mem_iff_infDist_zero hne).2 h.symm, by rw [dist_self, ← h, mul_zero]⟩
      · obtain ⟨z, hz, hvz⟩ := (Metric.infDist_lt_iff hne).1 (lt_two_mul_self h)
        exact ⟨z, hz, hvz.le⟩
    obtain ⟨z, hz, hvz⟩ := this
    obtain ⟨t, ht⟩ := hfill (q + 1) hp z hz
    exact ⟨t, by rwa [funext ht, dist_comm]⟩
  choose F hF using hnear
  refine ⟨⟦fun k => F fun i => (y i).out k⟧, fun i => (Quotient.sound fun V hV => ?_).trans
    (y i).out_eq⟩
  obtain ⟨δ, hδ, hδV⟩ := exists_dist_lt_of_mem_nhdsSet_diagonal hV
  have hU : IsOpen {v : Fin (q + 2) → Y (q + 1) | 2 * Metric.infDist v Z < δ (v i)} :=
    isOpen_lt (continuous_const.mul (Metric.continuous_infDist_pt Z)) (by fun_prop)
  obtain ⟨W, hW, hWU⟩ := exists_nhdsSet_diagonal_forall_mem hd hproper hU fun v hv => by
    rw [Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hv, mul_zero]
    exact hδ _
  have hev : ∀ i j : Fin (q + 1), ∀ᶠ k in X.filter, i ≤ j →
      (d q i ((y j.succ).out k), d q j ((y i.castSucc).out k)) ∈ W := fun i j => by
    by_cases hij : i ≤ j
    · have h := hy i j hij
      rw [← (y j.succ).out_eq, ← (y i.castSucc).out_eq] at h
      exact (Quotient.exact h W hW).mono fun k hk _ => hk
    · exact Eventually.of_forall fun _ h => absurd h hij
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (hev i)] with k hk
  exact hδV _ _ ((dist_le_pi_dist (fun i => d (q + 1) i (F fun i => (y i).out k)) _ i).trans_lt
    ((hF _).trans_lt (hWU _ hk)))

end FurtherNotions.WeightFiltration
