/-
Walls which are carried to another four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedFibres
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Apart
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Carry

/-!
# Walls which are carried to another four-orbifold

Let walls in a four-orbifold with a bundle bound parts of a compact set, and let this set with an
isomorphic bundle be found in another four-orbifold.  Then the other bundle may be changed such that
the walls are found there as well.

## Main result

* `FurtherProofs.Orbifold.exists_walls_of_isCovered`
-/

open scoped Manifold Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {M' : Type*}
  [TopologicalSpace M'] [T2Space M'] [OrbifoldSpace I M'] {T' : MetricFrame I M' 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : QuaternionBundle T} {G : QuaternionBundle T'} {r : ℝ} {κ : Type*} {N : κ → SliceDatum J}

/-- A function which is at most `a` on a compact part of an open piece is carried along the piece.
It is `a` elsewhere. -/
private theorem exists_continuous_min {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (j : OpenPartialHomeomorph X Y) {K : Set X} (hK : IsCompact K)
    (hKj : K ⊆ j.source) {f : X → ℝ} (hf : Continuous f) {a : ℝ} (ha : ∀ x, f x < a → x ∈ K) :
    ∃ g : Y → ℝ, Continuous g ∧ (∀ x ∈ K, g (j x) = min (f x) a) ∧ ∀ y ∉ j '' K, g y = a := by
  classical
  have hc : IsClosed (j '' K) := (hK.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed
  let g (y : Y) : ℝ := if y ∈ j '' K then min (f (j.symm y)) a else a
  have h1 (y) (hy : y ∉ j '' K) : g y = a := if_neg hy
  refine ⟨g, continuous_iff_continuousAt.2 fun y => ?_, fun x hx => ?_, h1⟩
  · by_cases hy : y ∈ j.target
    · have h2 : ContinuousAt (fun z => min (f (j.symm z)) a) y :=
        (hf.continuousAt.comp (j.continuousAt_symm hy)).min continuousAt_const
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [j.open_target.mem_nhds hy] with z hz
      by_cases h : z ∈ j '' K
      · exact if_pos h
      · rw [h1 z h]
        exact (min_eq_right (not_lt.1 fun h2 => h ⟨_, ha _ h2, j.right_inv hz⟩)).symm
    · have h2 : y ∉ j '' K := fun h => hy (image_subset_iff.2 (fun x hx => j.map_source (hKj hx)) h)
      refine (continuousAt_const (y := a)).congr_of_eventuallyEq ?_
      filter_upwards [hc.isOpen_compl.mem_nhds h2] with z hz using h1 z hz
  · exact (if_pos ⟨x, hx, rfl⟩).trans (by rw [j.left_inv (hKj hx)])

/-- **A wall in a compact set** is carried along with this set. -/
theorem Wall.exists_carry_of_isCompact {N : SliceDatum J} (w : Wall F N r)
    {j : OpenPartialHomeomorph M M'}
    (hj : F.toMetricBundle.IsIdentification G.toMetricBundle j) {K : Set M} (hK : IsCompact K)
    (hKj : K ⊆ j.source) (hw : w.core ⊆ K) (hw' : ∀ x, w.place x < r + 4 → x ∈ K) :
    ∃ w' : Wall G N r, w'.core = j '' w.core ∧ (∀ x ∈ K, w'.place (j x) = min (w.place x) (r + 4)) ∧
      (∀ y ∉ j '' K, w'.place y = r + 4) ∧ w'.map = w.map.trans j ∧
      ∀ x ∈ j.source, w'.metric.toFun (j x) = w.metric.toFun x := by
  obtain ⟨g, hg, hgK, hgj⟩ := exists_continuous_min j hK hKj w.continuous_place (a := r + 4) hw'
  obtain ⟨w', hc, hp, hm, hG⟩ := w.exists_carry hj (hw.trans hKj) hg (fun x hx =>
    (hgK x (hw (w.target_subset hx))).trans
      (min_eq_left ((le_abs_self _).trans_lt (w.mem_target_iff.1 hx)).le)) fun y hy => by
    have h5 := (le_abs_self _).trans_lt hy
    obtain ⟨x, hx, rfl⟩ := not_not.1 fun h => h5.ne (hgj y h)
    rw [hgK x hx] at hy h5
    rw [min_eq_left ((min_lt_iff.1 h5).resolve_right (lt_irrefl _)).le] at hy
    exact ⟨x, w.mem_target_iff.2 hy, rfl⟩
  exact ⟨w', hc, fun x hx => by rw [hp, hgK x hx], fun y hy => by rw [hp, hgj y hy], hm, hG⟩

/-- **Walls are carried to another four-orbifold** where an isomorphic bundle is found.  The walls
`w k` bound compact parts of `K`.  Then the other bundle may be changed such that near `K` it is the
given one, and the walls are found there as well. -/
theorem exists_walls_of_isCovered {j : OpenPartialHomeomorph M M'} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hj : T.IsPositive T' j) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : F.IsCovered G.toMetricBundle j U) (w : ∀ k, Wall F (N k) r) {K : Set M} (hK : IsCompact K)
    (hKj : K ⊆ j.source) (hw : ∀ k, (w k).core ⊆ K) (hw' : ∀ k x, (w k).place x < r + 4 → x ∈ K) :
    ∃ (T₁ : MetricFrame I M' 4) (F₁ : QuaternionBundle T₁) (V : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : Set M)
      (hs : IsOpen s) (D : Set M') (hD : IsOpen D) (w' : ∀ k, Wall F₁ (N k) r),
      T₁.IsPositive T' (.refl M') ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
      G.IsCovered F₁.toMetricBundle (.refl M') V ∧ (∀ x ∈ D, V x = .refl ℝ ℍ[ℝ]) ∧ K ⊆ s ∧
      j.targetᶜ ⊆ D ∧ F.toMetricBundle.IsIdentification F₁.toMetricBundle (j.restrOpen s hs) ∧
      G.toMetricBundle.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet D hD) ∧
      (∀ k, (w' k).core = j '' (w k).core ∧
        (∀ p ∈ (w k).map.source, (w' k).map p = j ((w k).map p)) ∧
        (∀ x ∈ K, (w' k).place (j x) = min ((w k).place x) (r + 4) ∧
          (w' k).metric.toFun (j x) = (w k).metric.toFun x) ∧
        ∀ y ∉ j '' K, (w' k).place y = r + 4) ∧
      ∀ k l, (w k).AreApart (w l) 1 1 → (w' k).AreApart (w' l) 1 1 := by
  obtain ⟨T₁, F₁, V, s, hs, D, hD, h1, hV, h2, hVD, -, hC, hjD, h3, h4⟩ :=
    QuaternionBundle.exists_isIdentification_restrOpen hj hU hF
      (hK.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed
      (image_subset_iff.2 fun x hx => j.map_source (hKj hx))
  have hKs : K ⊆ s := fun x hx => by
    have h5 : j.symm (j x) ∈ s := (hC ⟨x, hx, rfl⟩).2
    rwa [j.left_inv (hKj hx)] at h5
  choose g hg hgK hgj using fun k =>
    exists_continuous_min j hK hKj (w k).continuous_place (a := r + 4) (hw' k)
  have hr {k x} (hx : x ∈ K) (h : g k (j x) < r + 4) : g k (j x) = (w k).place x := by
    rw [hgK k x hx] at h ⊢
    exact min_eq_left ((min_lt_iff.1 h).resolve_right (lt_irrefl _)).le
  choose w' hc hp hm hG using fun k => (w k).exists_carry h3
    (fun x hx => ⟨hKj (hw k hx), hKs (hw k hx)⟩) (hg k)
    (fun x hx => by
      have h5 := (w k).mem_target_iff.1 hx
      exact (hgK k x (hw k ((w k).target_subset hx))).trans
        (min_eq_left ((le_abs_self _).trans_lt h5).le))
    fun y hy => by
      have h5 := (le_abs_self _).trans_lt hy
      obtain ⟨x, hx, rfl⟩ := not_not.1 fun h => h5.ne (hgj k y h)
      exact ⟨x, (w k).mem_target_iff.2 (hr hx h5 ▸ hy), rfl⟩
  refine ⟨T₁, F₁, V, s, hs, D, hD, w', h1, hV, h2, hVD, hKs, hjD, h3, h4, fun k => ⟨hc k,
    fun p _ => by rw [hm]; rfl, fun x hx => ⟨by rw [hp, hgK k x hx], hG k x ⟨hKj hx, hKs hx⟩⟩,
    fun y hy => by rw [hp, hgj k y hy]⟩, fun k l h => ?_⟩
  have hmem {k y} (hy : (w' k).place y < r + 4) : y ∈ j '' K :=
    not_not.1 fun h => hy.ne (by rw [hp, hgj k y h])
  refine ⟨?_, fun {y} hy => ?_, fun {y} hy => ?_, fun {y} hy => ?_, fun {y} hy => ?_⟩
  · rw [hc, hc]
    exact h.disjoint_core.image j.injOn ((hw k).trans hKj) ((hw l).trans hKj)
  · obtain ⟨x, hx, rfl⟩ := hmem (show (w' k).place y < r + 4 by linarith)
    rw [hp, hgK k x hx, one_mul, min_le_iff] at hy
    have h5 := h.place_le (x := x) (by linarith [hy.resolve_right (by linarith)])
    rw [hp, hgK l x hx, one_mul]
    exact (min_le_left _ _).trans (by linarith)
  · rw [hp, one_mul] at hy ⊢
    by_cases hyK : y ∈ j '' K
    · obtain ⟨x, hx, rfl⟩ := hyK
      rw [hgK l x hx, le_min_iff] at hy
      rw [hgK k x hx, le_min_iff]
      exact ⟨by linarith [h.le_place (x := x) (by linarith)], le_rfl⟩
    · exact (hgj k y hyK).ge
  · rw [hc] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change 1 * (w' l).place (j x) ≤ -(r + 4)
    rw [hp, hgK l x (hw k hx), one_mul]
    exact (min_le_left _ _).trans (by linarith [h.place_le_of_mem_core hx])
  · rw [hc] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change r + 4 ≤ 1 * (w' k).place (j x)
    rw [hp, hgK k x (hw l hx), one_mul, le_min_iff]
    exact ⟨by linarith [h.le_place_of_mem_core hx], le_rfl⟩

end FurtherProofs.Orbifold
