/-
Changes of charts of a bifold over simply connected sets.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Lifts
import Canon.Lemmas.Topology.GermContinuation

/-!
# Changes of charts over simply connected sets

The charts of a bifold are coverings in the sense of orbifolds.  So a simply connected open set of
one chart is carried to another chart as a whole if its points lie there, and two such maps differ
by one sign change.

## Main results

* `InstantonWeb.BifoldAtlas.IsLift.exists_signAct`: two changes of charts on a connected set.
* `InstantonWeb.BifoldAtlas.exists_isLift_of_isSimplyConnected`: the change of charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter GaugeAnalysis GermContinuation InstantonWeb.FlatModel

namespace InstantonWeb.BifoldAtlas

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {i j : A.Index} {U V D : Set (Coord n)}
  {φ ψ : Coord n → Coord n}

/-- **Two changes of charts** on a connected set differ by one sign change. -/
theorem IsLift.exists_signAct (hψ : A.IsLift i j U ψ) (hφ : A.IsLift i j V φ)
    (hD : IsPreconnected D) (hDU : D ⊆ U) (hDV : D ⊆ V) :
    ∃ s ∈ signGroup (A.axes j), ∀ x ∈ D, φ x = signAct s (ψ x) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, one_mem_signGroup _, fun x hx => hx.elim⟩
  obtain ⟨s, hs, h⟩ := hψ.exists_eventuallyEq_signAct hφ (hDU hx) (hDV hx)
  refine ⟨s, hs, fun y hy => (hD.subset_left_of_subset_union (u := {y | φ =ᶠ[𝓝 y]
    fun z => signAct s (ψ z)}) (v := {y | y ∈ U ∧ ∃ t ∈ signGroup (A.axes j), t ≠ s ∧ φ =ᶠ[𝓝 y]
      fun z => signAct t (ψ z)}) ?_ ?_ ?_ (fun y hy => ?_) ⟨x, hx, h⟩ hy).self_of_nhds⟩
  · exact isOpen_iff_mem_nhds.2 fun y hy => hy.eventuallyEq_nhds
  · refine isOpen_iff_mem_nhds.2 fun y ⟨hyU, t, ht, hts, hy⟩ => ?_
    filter_upwards [hy.eventuallyEq_nhds, hψ.1.mem_nhds hyU] with z hz hzU
      using ⟨hzU, t, ht, hts, hz⟩
  · refine disjoint_left.2 fun y hy ⟨hyU, t, ht, hts, hy'⟩ => hts ?_
    exact hψ.eq_of_eventuallyEq hyU ht hs (hy'.symm.trans hy)
  · obtain ⟨t, ht, h1⟩ := hψ.exists_eventuallyEq_signAct hφ (hDU hy) (hDV hy)
    by_cases hts : t = s
    exacts [.inl (hts ▸ h1), .inr ⟨hDU hy, t, ht, hts, h1⟩]

/-- **A change of charts** on a simply connected open set. -/
theorem exists_isLift_of_isSimplyConnected (hD : IsOpen D) (hs : IsSimplyConnected D)
    (hDi : D ⊆ A.domain i) (h : ∀ x ∈ D, ∃ y ∈ A.domain j, A.chart j y = A.chart i x) :
    ∃ ψ, A.IsLift i j D ψ := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨id, isOpen_empty, empty_subset _, mapsTo_empty _ _, contDiffOn_empty,
      fun _ => False.elim⟩
  have : SimplyConnectedSpace D := hs
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  have hn (x : D) {p : Coord n → Prop} : (∀ᶠ z : D in 𝓝 x, p z) ↔ ∀ᶠ z in 𝓝 (x : Coord n), p z := by
    rw [← map_nhds_subtype_coe_eq_nhds x.2 (hD.mem_nhds x.2), eventually_map]
  have h1 (x) (hx : x ∈ D) : ∃ V φ, A.IsLift i j V φ ∧ x ∈ V := by
    obtain ⟨y, hy, e⟩ := h x hx
    obtain ⟨V, φ, hV, hxV, hVd, -, h1⟩ := A.exists_lift i j x (hDi hx) y hy e.symm
    exact ⟨V, φ, ⟨hV, hVd, h1⟩, hxV⟩
  let P (x : D) (f : D → Coord n) : Prop :=
    ∃ V φ, A.IsLift i j V φ ∧ (x : Coord n) ∈ V ∧ ∀ᶠ z in 𝓝 x, f z = φ z
  -- maps on the subset as maps of the whole space
  let G (f : D → Coord n) (z : Coord n) : Coord n := if h : z ∈ D then f ⟨z, h⟩ else 0
  have hG {W : Set (Coord n)} (hW : IsOpen W) (hWD : W ⊆ D) {f : D → Coord n}
      (hf : ∀ z : D, (z : Coord n) ∈ W → P z f) : A.IsLift i j W (G f) := by
    have h2 (z) (hz : z ∈ W) : ∃ V φ, A.IsLift i j V φ ∧ z ∈ V ∧ G f =ᶠ[𝓝 z] φ := by
      obtain ⟨V, φ, hφ, hzV, h2⟩ := hf ⟨z, hWD hz⟩ hz
      refine ⟨V, φ, hφ, hzV, (hn ⟨z, hWD hz⟩).1 (h2.mono fun w hw => ?_)⟩
      exact (dif_pos w.2).trans hw
    refine ⟨hW, hWD.trans hDi, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
      obtain ⟨V, φ, hφ, hzV, h3⟩ := h2 z hz
    · exact h3.self_of_nhds ▸ hφ.2.2.1 hzV
    · exact ((hφ.2.2.2.1.contDiffAt (hφ.1.mem_nhds hzV)).congr_of_eventuallyEq h3).contDiffWithinAt
    · exact h3.self_of_nhds ▸ hφ.2.2.2.2 z hzV
  have hext (x : D) : ∃ U : Set D, IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, ∀ f, P y f → ∃ g, g =ᶠ[𝓝 y] f ∧ ∀ z ∈ U, P z g) ∧
        ∀ f g, (∀ z ∈ U, P z f) → (∀ z ∈ U, P z g) → ∀ y ∈ U, f =ᶠ[𝓝 y] g → EqOn f g U := by
    obtain ⟨V, φ, hφ, hxV⟩ := h1 x x.2
    have hVD : IsOpen (V ∩ D) := hφ.1.inter hD
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hVD (x : Coord n) ⟨hxV, x.2⟩
    refine ⟨Subtype.val ⁻¹' Metric.ball (x : Coord n) r,
      Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hr,
      fun y hy f ⟨W, ψ, hψ, hyW, hf⟩ => ?_, fun f g hf hg y hy e => ?_⟩
    · obtain ⟨s, hs, h2⟩ := hφ.exists_eventuallyEq_signAct hψ (hB hy).1 hyW
      have h3 : A.IsLift i j V fun z => signAct s (φ z) :=
        ((isLift_signAct j hs).comp hφ).mono hφ.1 fun q hq => ⟨hq, hφ.2.2.1 hq⟩
      refine ⟨fun z => signAct s (φ z), ?_,
        fun z hz => ⟨V, _, h3, (hB hz).1, .of_forall fun _ => rfl⟩⟩
      filter_upwards [hf, (hn y).2 h2] with z h4 h5 using h5.symm.trans h4.symm
    · have hBD : Metric.ball (x : Coord n) r ⊆ D := fun z hz => (hB hz).2
      have h2 := hG Metric.isOpen_ball hBD hf
      obtain ⟨s, hs, h3⟩ := h2.exists_signAct (hG Metric.isOpen_ball hBD hg)
        (convex_ball _ _).isPreconnected subset_rfl subset_rfl
      have hGf (f) (z : D) : G f z = f z := dif_pos z.2
      obtain rfl : s = 1 := h2.eq_of_eventuallyEq hy hs (one_mem_signGroup _) <| by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy,
          (hn y (p := fun z => G f z = G g z)).1 (e.mono fun z hz => by rw [hGf, hGf, hz])]
          with z hz hz' using by rw [← h3 z hz, signAct_one, hz']
      exact fun z hz => by rw [← hGf f, ← hGf g, h3 z hz, signAct_one]
  obtain ⟨V₀, φ₀, h₀, hx₀V⟩ := h1 x₀ hx₀
  obtain ⟨F, hF, -⟩ := exists_continuation (P := P) (x₀ := ⟨x₀, hx₀⟩) (f₀ := fun z => φ₀ z)
    (fun x f g e ⟨V, φ, hφ, hx, hf⟩ => ⟨V, φ, hφ, hx, by
      filter_upwards [e, hf] with z h1 h2 using h1.symm.trans h2⟩) hext
    ⟨V₀, φ₀, h₀, hx₀V, .of_forall fun _ => rfl⟩
  exact ⟨G F, hG hD subset_rfl fun z _ => hF z⟩

end InstantonWeb.BifoldAtlas
