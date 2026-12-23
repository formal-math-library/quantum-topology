import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.NhdsChart

/-!
# Products of intervals are topological manifolds

A convex set of real numbers is an interval, open or not, or has at most one point. A product of
finitely many such sets has corners, but as a topological space it is a manifold with boundary.

## Main results

* `TopManifold.exists_isTopologicalManifold_pi`: products of intervals are manifolds.
-/

open Set Topology

namespace TopManifold

/-- About each of its points an interval is a half-line in some coordinate. -/
theorem exists_isOpen_mem_iff_nonneg {K : Set ℝ} (hK : Convex ℝ K) (hne : K.Nontrivial) {t : ℝ}
    (ht : t ∈ K) : ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∃ h : ℝ ≃ₜ ℝ, ∀ s ∈ U, s ∈ K ↔ 0 ≤ h s := by
  have hK' := hK.ordConnected
  by_cases h1 : ∃ a ∈ K, a < t
  · obtain ⟨a, ha, hat⟩ := h1
    by_cases h2 : ∃ b ∈ K, t < b
    · obtain ⟨b, hb, htb⟩ := h2
      exact ⟨Ioo a b, isOpen_Ioo, ⟨hat, htb⟩, Homeomorph.subRight a, fun s hs =>
        iff_of_true (hK'.out ha hb ⟨hs.1.le, hs.2.le⟩) (sub_nonneg.2 hs.1.le)⟩
    · push Not at h2
      exact ⟨Ioi a, isOpen_Ioi, hat, Homeomorph.subLeft t, fun s hs =>
        ⟨fun h => sub_nonneg.2 (h2 s h), fun h => hK'.out ha ht ⟨le_of_lt hs, sub_nonneg.1 h⟩⟩⟩
  · push Not at h1
    obtain ⟨b, hb, hbt⟩ := hne.exists_ne t
    exact ⟨Iio b, isOpen_Iio, (h1 b hb).lt_of_ne hbt.symm, Homeomorph.subRight t, fun s hs =>
      ⟨fun h => sub_nonneg.2 (h1 s h), fun h => hK'.out ht hb ⟨sub_nonneg.1 h, le_of_lt hs⟩⟩⟩

/-- Every point of an interval has a chart into the closed half-line. -/
theorem exists_chart_interval {K : Set ℝ} (hK : Convex ℝ K) (hne : K.Nontrivial) (t : K) :
    ∃ φ : OpenPartialHomeomorph K (EuclideanHalfSpace 1), t ∈ φ.source := by
  obtain ⟨U, hU, htU, h, hUK⟩ := exists_isOpen_mem_iff_nonneg hK hne t.2
  refine exists_nhds_homeomorph_iff.1 ⟨{s : K | (s : ℝ) ∈ U},
    (hU.preimage continuous_subtype_val).mem_nhds htU, {x | h.symm (x.1 0) ∈ U},
    hU.preimage (by fun_prop), ⟨?_⟩⟩
  exact
    { toFun := fun s => ⟨⟨WithLp.toLp 2 fun _ => h s.1, (hUK s.1 s.2).1 s.1.2⟩,
        (congrArg (· ∈ U) (h.symm_apply_apply _)).mpr s.2⟩
      invFun := fun x => ⟨⟨h.symm (x.1.1 0), (hUK _ x.2).2 (by simpa using x.1.2)⟩, x.2⟩
      left_inv := fun s => by simp
      right_inv := fun x => Subtype.ext <| Subtype.ext <| by
        ext i
        simp [Subsingleton.elim i 0]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The product of a topological manifold and an interval is a topological manifold. -/
theorem exists_isTopologicalManifold_interval_prod {Y : Type*} [TopologicalSpace Y] {m : ℕ}
    (hY : IsTopologicalManifold m Y) {K : Set ℝ} (hK : Convex ℝ K) :
    ∃ n, IsTopologicalManifold n (Y × K) := by
  have := hY.secondCountableTopology
  have := hY.t2Space
  rcases K.subsingleton_or_nontrivial with h | h
  · rcases K.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · exact ⟨0, inferInstance, inferInstance, fun p => p.2.2.elim⟩
    · obtain rfl := h.eq_singleton_of_mem ht
      exact ⟨m, hY.of_homeomorph (Homeomorph.prodUnique Y _).symm⟩
  · refine ⟨m + 1, isTopologicalManifold_of_forall_exists_chart fun p => ?_⟩
    obtain ⟨φ, hφ⟩ := exists_chart_interval hK h p.2
    rcases eq_or_ne m 0 with rfl | hm
    · exact exists_halfSpaceChart_prod' (k := 1) (m := 0) (hY.exists_chart_zero p.1) ⟨φ, hφ⟩
    · have : NeZero m := ⟨hm⟩
      obtain ⟨ψ, hψ⟩ := hY.exists_halfSpace_chart p.1
      obtain ⟨Θ, hΘ, -⟩ := exists_chart_prod_of_halfSpace_charts ψ hψ φ hφ
      exact ⟨Θ, hΘ⟩

/-- A product of sets of real numbers with one more factor. -/
def piSuccHomeomorph {k : ℕ} (K : Fin (k + 1) → Set ℝ) :
    univ.pi K ≃ₜ univ.pi (fun i : Fin k => K i.succ) × K 0 where
  toFun x := (⟨fun i => x.1 i.succ, fun i _ => x.2 i.succ trivial⟩, ⟨x.1 0, x.2 0 trivial⟩)
  invFun p := ⟨Fin.cons p.2.1 p.1.1, fun i _ => by
    refine Fin.cases p.2.2 (fun j => ?_) i
    exact p.1.2 j trivial⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.1)
  right_inv p := by simp
  continuous_toFun := (Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_apply i.succ).comp continuous_subtype_val) _).prodMk
      (Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _)
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_subtype_val.comp continuous_snd
    · exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)) _

/-- **Products of intervals are topological manifolds.** -/
theorem exists_isTopologicalManifold_pi {k : ℕ} {K : Fin k → Set ℝ} (hK : ∀ i, Convex ℝ (K i)) :
    ∃ m, IsTopologicalManifold m (univ.pi K) := by
  induction k with
  | zero => exact ⟨0, inferInstance, inferInstance, fun x =>
      .inl (exists_chart_zero_of_discreteTopology x)⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih fun i => hK i.succ
    obtain ⟨n, hn⟩ := exists_isTopologicalManifold_interval_prod hm (hK 0)
    exact ⟨n, hn.of_homeomorph (piSuccHomeomorph K).symm⟩

end TopManifold
