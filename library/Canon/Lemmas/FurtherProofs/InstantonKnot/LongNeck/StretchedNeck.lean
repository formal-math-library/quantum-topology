/-
The cylinder in the place of a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretched

/-!
# The cylinder in the place of a neck

Let a manifold with a neck have a metric for which the neck is long.  The neck is a cylinder.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.HasNeck T N c ℓ`: a cylinder of length `ℓ` along the
  neck `c`.

## Main result

* `FurtherProofs.InstantonKnot.IsJoined.hasNeck`: the neck of a stretched manifold.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {n : ℕ}

/-- The manifold with the metric `T` contains a cylinder over `N` of length `ℓ`, which lies along
the neck `c`: its slice at the time `t` is that of the neck at the time `b t`. -/
def MetricFrame.HasNeck {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
    (T : MetricFrame I M (n + 1)) (N : MetricFrame J Y n) (c : ℝ × Y → M) (ℓ : ℝ) : Prop :=
  ∃ (b : ℝ → ℝ) (e : OpenPartialHomeomorph (ℝ × Y) M),
    (∀ t ∈ Ioo 0 ℓ, |b t| < 1 ∧ ContDiffAt ℝ ∞ b t ∧ 0 < deriv b t) ∧
      (∀ t ∈ Ioc 0 2, b t = -(1 / (1 + t))) ∧ (∀ t ∈ Ioc 0 2, b (ℓ - t) = 1 / (1 + t)) ∧
        N.cylinder.IsIdentification T e ∧ e.source = Ioo 0 ℓ ×ˢ univ ∧
          ∀ p ∈ e.source, e p = c (b p.1, p.2)

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T₁ : MetricFrame I₁ L (n + 1)} {T₂ : MetricFrame I₂ R (n + 1)} {K : Type*}
  {Φ : K → T₁.End J} {Φ' : K → T₂.End J} {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice} {a : L → M}
  {a' : R → M} {c : ∀ k, ℝ × (Φ k).Slice → M} {r : ℝ} {j : OpenPartialHomeomorph L M}
  {j' : OpenPartialHomeomorph R M} {b : ℝ → ℝ} {T : MetricFrame I M (n + 1)}

/-- **The neck of a stretched manifold** is a cylinder. -/
theorem IsJoined.hasNeck (h : IsJoined I Φ Φ' g a a' c) (hr : 0 < r)
    (hb : ∀ t ∈ Ioo 0 (2 * r + 6), |b t| < 1 ∧ ContDiffAt ℝ ∞ b t ∧ 0 < deriv b t)
    (hb0 : ∀ t ∈ Ioc 0 2, b t = -(1 / (1 + t)))
    (hb1 : ∀ t ∈ Ioc 0 2, b (2 * r + 6 - t) = 1 / (1 + t))
    (st : IsStretched Φ Φ' g a a' c r j j' b) (hj : T₁.IsIdentification T j)
    (hj' : T₂.IsIdentification T j') {k : K} (hk : (Φ k).sign = 1) :
    T.HasNeck (Φ k).frame (c k) (2 * r + 6) := by
  rcases isEmpty_or_nonempty (Φ k).Slice with hY | hY
  · exact ⟨b, _, hb, hb0, hb1, (Φ k).isIdentification.trans hj, Subsingleton.elim _ _,
      fun p => isEmptyElim p⟩
  have hm : StrictMonoOn b (Ioo 0 (2 * r + 6)) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (hb t ht).2.1.continuousAt.continuousWithinAt) fun t ht =>
      (hb t (interior_subset ht)).2.2
  obtain ⟨e, hes, -, he, he1, he2⟩ := exists_openPartialHomeomorph_of_injOn
    (f := fun p : ℝ × (Φ k).Slice => c k (b p.1, p.2)) (U := Ioo 0 (2 * r + 6) ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ) (fun p hp q hq hpq => by
      obtain ⟨h2, h3⟩ := h.neck_injective (k := k) (l := k) (y := p.2) (z := q.2) (hb _ hp.1).1
        (hb _ hq.1).1 (by simpa only [hk, one_mul] using hpq)
      exact Prod.ext (hm.injOn hp.1 hq.1 h3) (eq_of_heq (Sigma.mk.inj_iff.1 h2).2))
    fun p hp => by
      have h5 : ∀ᶠ u in 𝓝 p.1, ContDiffAt ℝ ∞ b u := by
        filter_upwards [isOpen_Ioo.mem_nhds hp.1] with u hu using (hb u hu).2.1
      have h6 := (Φ k).isLocalDiffeomorphAt_sign_mul h5 (hb _ hp.1).2.2.ne' p.2
      have h7 := h.isLocalDiffeomorphAt_neck_of_abs_lt k (hb _ hp.1).1 p.2
      simp only [hk, one_mul] at h6 h7
      exact h6.comp I M h7
  refine ⟨b, e, hb, hb0, hb1, ⟨he1, he2, fun i p hp => ?_⟩, hes, fun p _ => by rw [he]⟩
  obtain ⟨f, hf, hpf, hef⟩ : ∃ f : OpenPartialHomeomorph (ℝ × (Φ k).Slice) M,
      (Φ k).frame.cylinder.IsIdentification T f ∧ p ∈ f.source ∧ e =ᶠ[𝓝 p] f := by
    have h2 {t : ℝ} (ht : 0 < t) (y : (Φ k).Slice) : (t, y) ∈ (Φ k).map.source := by
      rw [(Φ k).mem_source_map, hk, one_mul]
      exact ht
    have h3 {t : ℝ} (ht : t < 0) (y : (Φ' k).Slice) : (t, y) ∈ (Φ' k).map.source := by
      rw [(Φ' k).mem_source_map, h.sign_eq, hk]
      linarith
    rw [hes] at hp
    rcases lt_or_ge p.1 (2 * r + 3) with h1 | h1
    · have h4 (q : ℝ × (Φ k).Slice) (hq : q ∈ Ioo 0 (2 * r + 3) ×ˢ univ) :
          q ∈ ((Φ k).map.trans j).source ∧ e q = (Φ k).map.trans j q := by
        obtain ⟨h5, h6⟩ := st.apply_map_left k q.1 q.2 hq.1
        rw [hk, one_mul] at h5 h6
        rw [one_mul] at h6
        exact ⟨⟨h2 hq.1.1 q.2, h5⟩, (congrFun he q).trans h6.symm⟩
      have h5 : ∀ᶠ q in 𝓝 p, q ∈ ((Φ k).map.trans j).source ∧ e q = (Φ k).map.trans j q := by
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hp.1.1, h1⟩, hp.2⟩] with q hq
          using h4 q hq
      exact ⟨_, (Φ k).isIdentification.trans hj, h5.self_of_nhds.1, h5.mono fun q hq => hq.2⟩
    · have hf := ((Φ k).frame.isIdentification_translate (-(2 * r + 6))).trans
        ((h.isIdentification k).cylinder.trans ((Φ' k).isIdentification.trans hj'))
      set f := (translate (Φ k).Slice (-(2 * r + 6))).trans
        (((OpenPartialHomeomorph.refl ℝ).prod (g k).toOpenPartialHomeomorph).trans
          ((Φ' k).map.trans j'))
      have h4 (q : ℝ × (Φ k).Slice) (hq : q ∈ Ioo 3 (2 * r + 6) ×ˢ univ) :
          q ∈ f.source ∧ e q = f q := by
        obtain ⟨h5, h6⟩ := st.apply_map_right k q.1 q.2 hq.1
        rw [hk, one_mul] at h5 h6
        rw [one_mul] at h6
        have h7 : q.1 - (2 * r + 6) < 0 := by linarith [hq.1.2]
        exact ⟨⟨trivial, ⟨⟨trivial, trivial⟩, h3 h7 _, h5⟩⟩, (congrFun he q).trans h6.symm⟩
      have h5 : ∀ᶠ q in 𝓝 p, q ∈ f.source ∧ e q = f q := by
        have h6 : p ∈ Ioo 3 (2 * r + 6) ×ˢ univ := ⟨⟨by linarith, hp.1.2⟩, hp.2⟩
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds h6] with q hq using h4 q hq
      exact ⟨f, hf, h5.self_of_nhds.1, h5.mono fun q hq => hq.2⟩
  have h1 := hf.mfderiv_frame i p hpf
  rw [← hef.mfderiv_eq] at h1
  exact h1.trans (congrArg (fun y => (T.frame i y : E)) hef.self_of_nhds.symm)

end FurtherProofs.InstantonKnot
