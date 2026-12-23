/-
Lemmas only: the grid of a lattice link presents it.
-/
import Canon.Lemmas.FloerLinks.Detection.LatticeLink.Drawing
import Canon.Lemmas.FloerLinks.Detection.LatticeLink.JoinPolygons
import Canon.Lemmas.FloerLinks.Detection.NearClass.Lattice

/-!
# The grid of a lattice link presents the link

A curve of the cubical lattice may have several circles.  Recorded by a grid diagram and drawn
with the vertex `(x, y, z)` at the point `(y, x, z)` it is a family of disjoint simple polygons,
and the diagram presents every link in their class, each circle through one of its columns.

## Main results

* `FloerLinks.Detection.LatticeLink.presentsAt_toSphere_of_nearIso`: the diagram presents the
  link of the lattice polygons.
-/

open Set

open scoped Manifold InnerProductSpace

namespace FloerLinks.Detection.LatticeLink

open Grid Grid.Cubical

variable {n l : ℕ} {G : Grid.Diagram n} {cols rows : Fin n → Vertex} {S : Finset Vertex}
  {next : Equiv.Perm Vertex} {start : Fin l → Fin n} {m : Fin l → ℕ}

/-- A column lies on the circle of the curve after twice as many steps as on the link of the
diagram. -/
theorem minimalPeriod_cols (h : Records G cols rows S next) (hcv : IsCurve S next) (c : Fin n) :
    Function.minimalPeriod next (cols c) = 2 * Function.minimalPeriod G.next c := by
  have hS : cols c ∈ S := (h.mem_iff _).2 (Or.inl ⟨c, rfl⟩)
  refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ?_) ?_
  · show next^[2 * Function.minimalPeriod G.next c] (cols c) = cols c
    rw [← h.cols_iterate_next, Function.iterate_minimalPeriod]
  · set M := Function.minimalPeriod next (cols c)
    have hM : next^[M] (cols c) = cols c := Function.iterate_minimalPeriod
    have hl := (hcv.level_iterate hS M).2
    rw [hM, Int.add_emod, h.bipartite.cols_level] at hl
    obtain ⟨q, hq⟩ : 2 ∣ M := by omega
    rw [hq, ← h.cols_iterate_next] at hM
    rw [hq]
    exact Nat.mul_dvd_mul_left 2 (Function.IsPeriodicPt.minimalPeriod_dvd
      (injective_of_precedes h.straightened.cols_precedes hM))

/-- The successive vertices of one circle: after one turn it is back, and during a turn it stays
on the curve and never repeats. -/
theorem circle_vertices (h : Records G cols rows S next) (hcv : IsCurve S next) (c : Fin n)
    {M : ℕ} (hM : M + 1 = 2 * Function.minimalPeriod G.next c) :
    2 ≤ M ∧ next^[M + 1] (cols c) = cols c ∧
      Function.Injective (fun r : Fin (M + 1) => next^[(r : ℕ)] (cols c)) ∧
      (∀ r : Fin (M + 1), next^[(r : ℕ)] (cols c) ∈ S) ∧
      ∀ r : Fin (M + 1), Adjacent (next^[(r : ℕ)] (cols c))
        (next^[((r + 1 : Fin (M + 1)) : ℕ)] (cols c)) := by
  have hS : cols c ∈ S := (h.mem_iff _).2 (Or.inl ⟨c, rfl⟩)
  have hper : next^[M + 1] (cols c) = cols c := by
    rw [hM, ← minimalPeriod_cols h hcv, Function.iterate_minimalPeriod]
  have h2 : 2 ≤ Function.minimalPeriod G.next c := by
    have h0 := Diagram.minimalPeriod_pos G.next c
    by_contra hlt
    have h1 : Function.minimalPeriod G.next c = 1 := by omega
    exact G.next_ne c (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1)
  refine ⟨by omega, hper, fun r r' e => Fin.ext ?_, fun r => (hcv.level_iterate hS r).1,
    fun r => ?_⟩
  · refine Function.iterate_injOn_Iio_minimalPeriod ?_ ?_ e <;>
      rw [mem_Iio, minimalPeriod_cols h hcv, ← hM]
    exacts [r.2, r'.2]
  · have hadj := hcv.adjacent _ (hcv.level_iterate hS r).1
    rw [← Function.iterate_succ_apply' next] at hadj
    have h1 : ((1 : Fin (M + 1)) : ℕ) = 1 % (M + 1) := Fin.val_one' (M + 1)
    rw [Fin.val_add, h1, Nat.add_mod_mod]
    rcases (show (r : ℕ) + 1 < M + 1 ∨ (r : ℕ) + 1 = M + 1 by omega) with hr | hr
    · rwa [Nat.mod_eq_of_lt hr]
    · rw [hr, Nat.mod_self, Function.iterate_zero_apply]
      rwa [Nat.succ_eq_add_one, hr, hper] at hadj

/-- Circles through columns of different components are disjoint. -/
theorem eq_of_iterate_eq (h : Records G cols rows S next) (hcv : IsCurve S next)
    (hstart : Function.Injective (G.comp ∘ start)) {k k' : Fin l} {r r' : ℕ}
    (e : next^[r] (cols (start k)) = next^[r'] (cols (start k'))) : k = k' := by
  have hlev : ∀ i r, (next^[r] (cols i)).level % 2 = (r : ℤ) % 2 := fun i r => by
    have hl := (hcv.level_iterate ((h.mem_iff _).2 (Or.inl ⟨i, rfl⟩)) r).2
    rw [hl, Int.add_emod, h.bipartite.cols_level]
    omega
  have hpar : r % 2 = r' % 2 := by
    have h₁ := hlev (start k) r
    have h₂ := hlev (start k') r'
    rw [e] at h₁
    omega
  have e' : next^[2 * (r / 2)] (cols (start k)) = next^[2 * (r' / 2)] (cols (start k')) := by
    rw [← Nat.div_add_mod r 2, ← Nat.div_add_mod r' 2, add_comm, Function.iterate_add_apply,
      add_comm (2 * (r' / 2)), Function.iterate_add_apply, hpar] at e
    exact next.injective.iterate _ e
  rw [← h.cols_iterate_next, ← h.cols_iterate_next] at e'
  refine hstart (G.comp_eq_comp_iff.2 (Equiv.Perm.SameCycle.trans (y := G.next^[r / 2] (start k))
    ⟨((r / 2 : ℕ) : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
    (Equiv.Perm.SameCycle.symm ⟨((r' / 2 : ℕ) : ℤ), ?_⟩)))
  rw [zpow_natCast, Equiv.Perm.coe_pow, injective_of_precedes h.straightened.cols_precedes e']

/-- **The grid of a lattice link presents it.**  A grid diagram that records a lattice curve
presents every link in the class of the polygons through the successive vertices of its circles,
the component of a circle through the column from which it is read. -/
theorem presentsAt_toSphere_of_nearIso (h : Records G cols rows S next) (hcv : IsCurve S next)
    (hstart : Function.Bijective (G.comp ∘ start))
    (hm : ∀ k, m k + 1 = 2 * Function.minimalPeriod G.next (start k))
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hL : Knot.NearIso (fun k => Diagram.polygonLoop fun r : Fin (m k + 1) =>
      latticePoint (next^[(r : ℕ)] (cols (start k)))) L) :
    G.PresentsAt start L.toSphere := by
  have hv := fun k => circle_vertices h hcv (start k) (hm k)
  obtain ⟨A, hA, hiff⟩ := exists_nearIso_latticePoint_iff_joinVertex S
  have hL' := (hiff (u := fun k r => next^[(r : ℕ)] (cols (start k)))
    (fun k k' r r' e => eq_of_iterate_eq h hcv hstart.1 e) (fun k => (hv k).2.2.1)
    (fun k => (hv k).2.2.2.1) (fun k => (hv k).2.2.2.2) (fun k => (hv k).1) L).1 hL
  have hcS : ∀ c, cols c ∈ S := fun c => (h.mem_iff _).2 (Or.inl ⟨c, rfl⟩)
  have hrS : ∀ c, rows c ∈ S := fun c => (h.mem_iff _).2 (Or.inr ⟨c, rfl⟩)
  have ha : StrictMono fun c => A (cols c) / 2 := fun c d hcd =>
    div_lt_div_of_pos_right (hA _ (hcS c) _ (hcS d) (h.straightened.cols_precedes hcd)) two_pos
  have hb : StrictMono fun c => A (rows c) / 2 := fun c d hcd =>
    div_lt_div_of_pos_right (hA _ (hrS c) _ (hrS d) (h.straightened.rows_precedes hcd)) two_pos
  have e : ∀ k, (fun r : Fin (m k + 1) => joinVertex A (next^[(r : ℕ)] (cols (start k)))) =
      fun r : Fin (m k + 1) => Diagram.joinSeq G (start k) (fun c => A (cols c) / 2)
        (fun c => A (rows c) / 2) ((r : ℕ) : ℤ) := by
    intro k
    funext r
    rcases Nat.even_or_odd' (r : ℕ) with ⟨q, hq | hq⟩
    · rw [hq, Diagram.joinSeq, if_pos (by omega), show ((2 * q : ℕ) : ℤ) / 2 = q by omega,
        zpow_natCast, Equiv.Perm.coe_pow, ← h.cols_iterate_next, joinVertex,
        if_pos (h.bipartite.cols_level _)]
      ext j
      fin_cases j <;> simp
      ring
    · rw [hq, Diagram.joinSeq, if_neg (by omega), show ((2 * q + 1 : ℕ) : ℤ) / 2 = q by omega,
        zpow_natCast, Equiv.Perm.coe_pow, Function.iterate_succ_apply', ← h.cols_iterate_next,
        ← h.rows_O, joinVertex, if_neg (by rw [h.bipartite.rows_level]; decide)]
      ext j
      fin_cases j <;> simp
      ring
  simp only [e] at hL'
  exact presentsAt_toSphere_of_nearIso_joinSeq G hstart ha hb
    (fun k => by exact_mod_cast hm k) hL'

/-- Vertices on different circles give columns on different components, and vertices on all
circles reach all components. -/
theorem exists_start (h : Records G cols rows S next) (hcv : IsCurve S next) {v₀ : Fin l → Vertex}
    (hv₀ : ∀ k, v₀ k ∈ S) (hsep : ∀ k k', next.SameCycle (v₀ k) (v₀ k') → k = k')
    (hcover : ∀ v ∈ S, ∃ k, next.SameCycle (v₀ k) v) :
    ∃ (start : Fin l → Fin n) (j : Fin l → ℕ),
      Function.Bijective (G.comp ∘ start) ∧ ∀ k, next^[j k] (v₀ k) = cols (start k) := by
  have hfirst : ∀ k, ∃ (j : ℕ) (c : Fin n), next^[j] (v₀ k) = cols c := fun k => by
    rcases (h.mem_iff _).1 (hv₀ k) with ⟨c, hc⟩ | ⟨r, hr⟩
    · exact ⟨0, c, hc.symm⟩
    · rcases (h.mem_iff _).1 ((hcv.mem _).1 (hv₀ k)) with ⟨c, hc⟩ | ⟨r', hr'⟩
      · exact ⟨1, c, hc.symm⟩
      · have h1 := (hcv.adjacent _ (hv₀ k)).level_emod
        rw [← hr', ← hr, h.bipartite.rows_level, h.bipartite.rows_level] at h1
        omega
  choose j start hjs using hfirst
  have hv : ∀ k, next.SameCycle (v₀ k) (cols (start k)) := fun k =>
    ⟨(j k : ℕ), by simp [Equiv.Perm.coe_pow, hjs k]⟩
  refine ⟨start, j, ⟨fun k k' e => hsep k k' ?_, fun C => ?_⟩, hjs⟩
  · obtain ⟨q, hq⟩ := (G.comp_eq_comp_iff.1 e).exists_nat_pow_eq
    refine ((hv k).trans ⟨((2 * q : ℕ) : ℤ), ?_⟩).trans (hv k').symm
    rw [zpow_natCast, Equiv.Perm.coe_pow, ← h.cols_iterate_next, ← Equiv.Perm.coe_pow, hq]
  · obtain ⟨c, rfl⟩ := G.comp_surjective C
    obtain ⟨k, hk⟩ := hcover _ ((h.mem_iff _).2 (Or.inl ⟨c, rfl⟩))
    have hS : cols (start k) ∈ S := (h.mem_iff _).2 (Or.inl ⟨_, rfl⟩)
    obtain ⟨z, hz⟩ := (hv k).symm.trans hk
    set M := Function.minimalPeriod next (cols (start k))
    have hMpos : 0 < M := by
      rw [show M = _ from minimalPeriod_cols h hcv (start k)]
      have := Diagram.minimalPeriod_pos G.next (start k)
      omega
    obtain ⟨r, hr⟩ : ∃ r : ℕ, next^[r] (cols (start k)) = cols c := by
      refine ⟨(z % (M : ℤ)).toNat, ?_⟩
      rw [← Equiv.Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg
        (Int.emod_nonneg _ (by exact_mod_cast hMpos.ne')), ← hz]
      have hfix : Function.IsFixedPt (⇑(next ^ (M : ℤ))) (cols (start k)) := by
        rw [zpow_natCast, Equiv.Perm.coe_pow]
        exact Function.iterate_minimalPeriod
      conv_rhs => rw [← Int.emod_add_mul_ediv z M, zpow_add, zpow_mul, Equiv.Perm.mul_apply,
        (hfix.perm_zpow (z / (M : ℤ))).eq]
    have hl := (hcv.level_iterate hS r).2
    rw [hr, Int.add_emod, h.bipartite.cols_level, h.bipartite.cols_level] at hl
    obtain ⟨q, rfl⟩ : 2 ∣ r := by omega
    rw [← h.cols_iterate_next] at hr
    exact ⟨k, G.comp_eq_comp_iff.2 ⟨q, by
      simpa [Equiv.Perm.coe_pow] using injective_of_precedes h.straightened.cols_precedes hr⟩⟩

end FloerLinks.Detection.LatticeLink
