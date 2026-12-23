/-
The first disc in the limit of clusters whose targets change with the index.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitRadii
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TrivialCluster

/-!
# Clusters for targets with limits in a setting

The targets of a cluster need not have cylinders of their own.  If their limits at all scales are
targets of a setting, the cluster either has one small end, over the cylinder of the large one, or a
subsequence converges to a disc for a target of the setting, and in small half discs about the
punctures of this disc it is again a cluster.

## Main results

* `KnotContact.Compactness.IsCluster.eq_of_action_eq`: clusters without energy.
* `KnotContact.Compactness.IsCluster.exists_hasCylinderEnds`: the first disc.
-/

open Set Filter Topology Metric

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  [Finite κ] {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ}
  {e : κ → ι}

/-- **A cluster without energy** has one small end, over the cylinder of the large one. -/
theorem IsCluster.eq_of_action_eq (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) (hpos : ∀ i, 0 < V.action (e i)) {i : κ}
    (hi : V.action (e i) = V.action c) : e i = c ∧ ∀ j, j = i := by
  have := Fintype.ofFinite κ
  have heq : ∀ j, j = i := fun j => by
    by_contra hj
    have h1 := (hc.tendsto_energy h le_rfl).2
    rw [← hi] at h1
    exact (Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (hpos j)
      fun k _ _ => (hpos k).le).not_ge h1
  obtain ⟨n, hn, -⟩ := (hc.eventually_forall_isNearTranslate h heq hi one_pos).exists
  exact ⟨hn, heq⟩

/-- **The first disc.**  A cluster with positive actions that has energy converges, along a
subsequence, to a disc off small half discs about its punctures, in which it is again a cluster with
positive actions, and that of the large end is smaller. -/
theorem IsCluster.exists_hasCylinderEnds (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) (hpos : ∀ i, 0 < V.action (e i))
    (hi : ∀ i, V.action (e i) ≠ V.action c) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y σ s t : ℕ → ℝ), (∀ n, 0 < σ n ∧ 0 < s n) ∧ ∃ T' ∈ 𝒯₀,
      ∃ (Z : Finset ℝ) (e' : ℝ → ι) (w : ℂ → Phase) (f : κ → ℝ), HasCylinderEnds T' L R V Z c e' w ∧
        (∀ i, f i ∈ Z ∧ Tendsto (fun n => (p (φ n) i - y n) / σ n) atTop (𝓝 (f i))) ∧
        ∀ a ∈ Z, 0 < V.action (e' a) ∧ V.action (e' a) < V.action c ∧
          IsCluster 𝒯 L R V (κ := {i // f i = a}) (fun n => (T (φ n)).scale (s n)⁻¹)
            (fun n z => scaleFibre (s n) (u (φ n) (y n + σ n * z))) (fun _ => a) t (e' a)
            (fun n i => (p (φ n) i - y n) / σ n) (fun n i => r (φ n) i / σ n) (fun i => e i) := by
  have := Fintype.ofFinite κ
  have : Nonempty ι := ⟨c⟩
  have hneg : ∀ i, ¬ V.action (e i) < 0 := fun i => (hpos i).not_gt
  obtain ⟨δ, hδ⟩ := h.isSetting.exists_gap
  obtain ⟨y, σ, s, hσ, hs, hn⟩ :=
    hc.exists_isNormalised h (fun i hi' => (hneg i hi').elim) (fun i _ => hi i) hδ
  have hs' : ∀ n, 0 < (s n)⁻¹ := fun n => inv_pos.2 (hs n)
  obtain ⟨φ, T', w, Z, f, hφ, hl⟩ := hn.exists_hasLimit (h.scale hs') hδ
  have h' := (h.scale hs').comp hφ
  obtain ⟨hw, hwc⟩ := hl.exists_infinity h' hδ
  have hend := fun a (ha : a ∈ Z) => hl.exists_end h'
    ⟨fun i hi' => (hneg i hi').elim, fun i hi' => (hneg i hi').elim⟩ hδ.1 ha
  choose! e' hpos' hlt hact hws using hend
  obtain ⟨q, -, hq⟩ := HasLimit.exists_abs_le Z
  obtain ⟨t, -, -, hclu⟩ := hl.exists_isCluster h' (D := fun _ => closedBall 0 (q + 1))
    (fun a ha => .of_forall fun n => closedBall_subset_closedBall' (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      linarith [hq a ha]))
    (fun τ hτ η hη => by
      have hK : IsCompact (closedBall (0 : ℂ) (q + 1) \ ⋃ a ∈ Z, ball (a : ℂ) τ) :=
        (isCompact_closedBall _ _).diff (isOpen_biUnion fun _ _ => isOpen_ball)
      filter_upwards [hl.eventually_relDist_le hK (fun z hz a ha hza => hz.2 (mem_iUnion₂.2
        ⟨a, ha, by rw [hza]; exact mem_ball_self hτ⟩)) hη] with n hn z hz hzq hza
      refine hn z ⟨⟨hzq, fun h2 => ?_⟩, hz⟩
      obtain ⟨a, ha, h3⟩ := mem_iUnion₂.1 h2
      exact (mem_ball_iff_norm.1 h3).not_ge (hza a ha))
    fun a ha => ⟨hact a ha, hws a ha⟩
  exact ⟨φ, hφ, fun n => y (φ n), fun n => σ (φ n), fun n => s (φ n), t, fun n => ⟨hσ _, hs _⟩, T',
    hl.mem_limit h', Z, e', w, f, ⟨hl.isBoundedCurve_limit, hwc, hw, hws, hact⟩,
    fun i => ⟨hl.mem_points i, hl.tendsto_centre i⟩, fun a ha =>
      ⟨hpos' a ha fun j hj => (hneg j hj).elim, hlt a ha fun j hj => (hneg j hj).elim, hclu a ha⟩⟩

end KnotContact.Compactness
