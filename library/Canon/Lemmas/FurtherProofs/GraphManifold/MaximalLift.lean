/-
The largest interval over which a point of a curve lifts.
-/
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.SeparatedMap

/-!
# Maximal lifts of curves

Let `p : E → Y` be a local homeomorphism of Hausdorff spaces.  A curve in `Y` parametrised by the
line need not lift to `E`, but there is a largest interval over which it lifts with a given point,
and the graph of this lift is closed.

## Main results

* `exists_maximal_lift`: the largest lift of a curve.
-/

open Set Filter Topology

namespace FurtherProofs.GraphManifold

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] [T2Space E] {p : E → Y}

/-- Two lifts of a curve over open intervals that agree at a point form one lift. -/
theorem exists_lift_union (hp : IsLocalHomeomorph p) {κ : ℝ → Y} {K L : Set ℝ} {f g : ℝ → E}
    (hK : IsOpen K) (hL : IsOpen L) (hK' : IsPreconnected K) (hL' : IsPreconnected L)
    (hf : ContinuousOn f K) (hg : ContinuousOn g L) (hfp : ∀ v ∈ K, p (f v) = κ v)
    (hgp : ∀ v ∈ L, p (g v) = κ v) {w : ℝ} (hwK : w ∈ K) (hwL : w ∈ L) (hw : f w = g w) :
    ∃ k : ℝ → E, ContinuousOn k (K ∪ L) ∧ (∀ v ∈ K ∪ L, p (k v) = κ v) ∧ EqOn k f K ∧
      EqOn k g L := by
  classical
  have hKL : IsPreconnected (K ∩ L) :=
    (hK'.ordConnected.inter hL'.ordConnected).isPreconnected
  have h : EqOn f g (K ∩ L) := (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn hp.isLocallyInjective
    hKL (hf.mono inter_subset_left) (hg.mono inter_subset_right)
    (fun v hv => (hfp v hv.1).trans (hgp v hv.2).symm) ⟨hwK, hwL⟩ hw
  have h1 : EqOn (K.piecewise f g) f K := fun v hv => piecewise_eq_of_mem _ _ _ hv
  have h2 : EqOn (K.piecewise f g) g L := fun v hv => by
    by_cases hvK : v ∈ K
    · rw [piecewise_eq_of_mem _ _ _ hvK, h ⟨hvK, hv⟩]
    · exact piecewise_eq_of_notMem _ _ _ hvK
  refine ⟨K.piecewise f g, ?_, ?_, h1, h2⟩
  · exact (hf.congr h1).union_of_isOpen (hg.congr h2) hK hL
  · rintro v (hv | hv)
    · rw [h1 hv, hfp v hv]
    · rw [h2 hv, hgp v hv]

omit [T2Space E] in
/-- A curve lifts near each of its points. -/
theorem exists_local_lift (hp : IsLocalHomeomorph p) {κ : ℝ → Y} (hκ : Continuous κ) {v : ℝ} {x : E}
    (h : p x = κ v) :
    ∃ (L : Set ℝ) (g : ℝ → E), IsOpen L ∧ IsPreconnected L ∧ v ∈ L ∧ ContinuousOn g L ∧
      (∀ w ∈ L, p (g w) = κ w) ∧ g v = x ∧ ∀ᶠ x' in 𝓝 x, ∀ w ∈ L, p x' = κ w → g w = x' := by
  obtain ⟨φ, hx, rfl⟩ := hp x
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hκ.continuousAt.preimage_mem_nhds
    (φ.open_target.mem_nhds (h ▸ φ.map_source hx)))
  refine ⟨Metric.ball v r, φ.symm ∘ κ, Metric.isOpen_ball,
    Real.ball_eq_Ioo v r ▸ isPreconnected_Ioo, Metric.mem_ball_self hr,
    φ.continuousOn_symm.comp hκ.continuousOn hb,
    fun w hw => φ.right_inv (hb hw), by rw [Function.comp_apply, ← h, φ.left_inv hx],
    mem_of_superset (φ.open_source.mem_nhds hx) fun x' hx' w _ hw => ?_⟩
  rw [Function.comp_apply, ← hw, φ.left_inv hx']

/-- **Maximal lifts.**  A curve lifts with a given point over a largest open interval, and the graph
of this lift is closed. -/
theorem exists_maximal_lift [T2Space Y] (hp : IsLocalHomeomorph p) {κ : ℝ → Y} (hκ : Continuous κ)
    {v₀ : ℝ} {e : E} (he : p e = κ v₀) :
    ∃ (J : Set ℝ) (τ : ℝ → E), IsOpen J ∧ IsPreconnected J ∧ v₀ ∈ J ∧ ContinuousOn τ J ∧ τ v₀ = e ∧
      (∀ v ∈ J, p (τ v) = κ v) ∧ IsClosed {z : ℝ × E | z.1 ∈ J ∧ τ z.1 = z.2} := by
  have : Nonempty E := ⟨e⟩
  let P : Set ℝ → (ℝ → E) → Prop := fun K g => IsOpen K ∧ IsPreconnected K ∧ v₀ ∈ K ∧
    ContinuousOn g K ∧ (∀ v ∈ K, p (g v) = κ v) ∧ g v₀ = e
  let J : Set ℝ := ⋃₀ {K | ∃ g, P K g}
  have hJ : ∀ v ∈ J, ∃ K g, v ∈ K ∧ P K g := fun v ⟨K, ⟨g, hg⟩, hv⟩ => ⟨K, g, hv, hg⟩
  choose! K g hvK hP using hJ
  let τ : ℝ → E := fun v => g v v
  have huniq : ∀ {L f}, P L f → EqOn τ f L := by
    intro L f hL v hv
    have hvJ : v ∈ J := ⟨L, ⟨f, hL⟩, hv⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP v hvJ
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hL
    exact (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn hp.isLocallyInjective
      (h2.ordConnected.inter k2.ordConnected).isPreconnected (h4.mono inter_subset_left)
      (k4.mono inter_subset_right) (fun v hv => (h5 v hv.1).trans (k5 v hv.2).symm) ⟨h3, k3⟩
      (h6.trans k6.symm) ⟨hvK v hvJ, hv⟩
  obtain ⟨L, f, hL⟩ : ∃ L f, P L f := by
    obtain ⟨L, f, h1, h2, h3, h4, h5, h6, -⟩ := exists_local_lift hp hκ he
    exact ⟨L, f, h1, h2, h3, h4, h5, h6⟩
  refine ⟨J, τ, isOpen_sUnion fun K ⟨g, hg⟩ => hg.1, isPreconnected_sUnion v₀ _
    (fun K ⟨g, hg⟩ => hg.2.2.1) fun K ⟨g, hg⟩ => hg.2.1, ⟨L, ⟨f, hL⟩, hL.2.2.1⟩, fun v hv => ?_,
    (huniq hL hL.2.2.1).trans hL.2.2.2.2.2, fun v hv => (hP v hv).2.2.2.2.1 v (hvK v hv), ?_⟩
  · have h := hP v hv
    exact ((h.2.2.2.1.congr (huniq h)).continuousAt (h.1.mem_nhds (hvK v hv))).continuousWithinAt
  · refine isClosed_of_closure_subset fun ⟨v, x⟩ hz => ?_
    have hx : p x = κ v := by
      refine closure_minimal (s := {z : ℝ × E | z.1 ∈ J ∧ τ z.1 = z.2}) ?_
        (isClosed_eq (hp.continuous.comp continuous_snd) (hκ.comp continuous_fst)) hz
      rintro ⟨w, y⟩ ⟨hw, hy⟩
      obtain rfl : τ w = y := hy
      exact (hP w hw).2.2.2.2.1 w (hvK w hw)
    obtain ⟨M, k, k1, k2, k3, k4, k5, k6, k7⟩ := exists_local_lift hp hκ hx
    obtain ⟨⟨w, y⟩, ⟨hwJ, hy⟩, hwM, h7⟩ := ((mem_closure_iff_frequently.1 hz).and_eventually
      ((eventually_mem_set.2 (k1.mem_nhds k3)).prodMk_nhds k7)).exists
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP w hwJ
    have hky : k w = y := h7 w hwM (hy ▸ h5 w (hvK w hwJ))
    obtain ⟨l, l1, l2, l3, l4⟩ := exists_lift_union hp h1 k1 h2 k2 h4 k4 h5 k5 (hvK w hwJ) hwM
      (hy.trans hky.symm)
    have hl : P (K w ∪ M) l := ⟨h1.union k1, h2.union w (hvK w hwJ) hwM k2, .inl h3, l1, l2,
      (l3 h3).trans h6⟩
    exact ⟨⟨_, ⟨l, hl⟩, .inr k3⟩, (huniq hl (.inr k3)).trans ((l4 k3).trans k6)⟩

end FurtherProofs.GraphManifold
