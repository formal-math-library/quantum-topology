/-
Closed curves of closed 3-manifolds are pushed off each other by diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.PushOff

/-!
# Diffeomorphisms that push closed curves off each other

A closed curve in a closed oriented 3-manifold has a tube, and almost all small parallels of it in
the tube are off a second closed curve.  A diffeomorphism of the discs of the tube carries the curve
to such a parallel, and it is homotopic to the identity along the discs.

## Main results

* `InstantonKnot.exists_diffeomorph_pushOff`: closed curves are pushed off each other.
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A closed curve is pushed off another one** by a diffeomorphism that is homotopic to the
identity. -/
theorem exists_diffeomorph_pushOff {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y) {θ θ' : Y → ℂ} {w δ : Set Y}
    (hw : IsTransverseCurve (𝓡 3) θ w) (hne : w.Nonempty) (hδ : IsTransverseCurve (𝓡 3) θ' δ) :
    ∃ Ψ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, o.Preserves o Ψ ∧ Disjoint (Ψ '' w) δ ∧
      (ContinuousMap.id Y).Homotopic (Ψ.toHomeomorph : C(Y, Y)) := by
  obtain ⟨n, L, rfl, -⟩ := isTransverseCurve_iff_exists_link.1 hw
  obtain ⟨m, c, -, -, rfl, -⟩ := hδ
  obtain ⟨T⟩ := L.nonempty_tube_of_compactSpace o
  obtain ⟨i, -⟩ := mem_iUnion.1 hne.some_mem
  have hB : ∀ p : Fin n × Fin m, IsOpen {v | ∃ t, T p.1 (t, v) ∈ range (c p.2)}ᶜ := fun p =>
    (isClosed_discs (T.continuous p.1) (fun v t => T.periodic p.1 t v)
      (isCompact_range (c p.2).contMDiff.continuous).isClosed).isOpen_compl
  obtain ⟨a, ha, haB⟩ := (dense_iInter_of_isOpen hB fun p =>
    dense_compl_disc (I := 𝓡 1) (by simp) T p.1 (c p.2).contMDiff).exists_mem_open
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 (isOpen_iInter_of_finite hB) a ha
  obtain ⟨φ, ψ, hφ, hψ, h1, h2, hfix, hball⟩ := exists_disc_push (mem_ball_zero_iff.1 haB).le hr
  obtain ⟨Ψ, hΨ, hΨfix⟩ := exists_diffeomorph_push T hφ hψ h1 h2 hfix
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · refine (o.preserves_or_neg_of_diffeomorph o Ψ).resolve_right fun h => ?_
    have h3 : T i '' {p | 2 < ‖p.2‖} ∈ 𝓝 (T i (0, 3)) := (T.isOpenMap i).image_mem_nhds
      ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds (by norm_num))
    have h4 : id =ᶠ[𝓝 (T i (0, 3))] Ψ := Filter.eventuallyEq_of_mem h3 <| by
      rintro _ ⟨⟨t, w⟩, hw, rfl⟩
      rw [hΨ, hfix w (le_of_lt hw), id]
    exact ((o.preservesAt_id _).congr_of_eventuallyEq h4).not_neg (h _)
  · refine disjoint_iUnion_right.2 fun l => disjoint_left.2 ?_
    rintro _ ⟨_, hy, rfl⟩ hl
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hy
    rw [← T.core, hΨ] at hl
    exact mem_iInter.1 (hrB (hball 0 (by simp))) (k, l) ⟨t, hl⟩
  · let f : ℝ → Fin n → ℝ → ℂ → ℂ := fun s _ _ w => w + s • (φ w - w)
    have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => T.fibrePush (f p.1) p.2 :=
      ContactClass.contMDiff_fibrePush_family T (fun _ _ _ _ => rfl) (fun _ => by
        simp only [f]
        fun_prop) (R := 2) fun s i t w hw => by simp [f, hfix w hw]
    have key : ∀ (s : ℝ) (Φ : Y → Y), (∀ i t w, Φ (T i (t, w)) = T i (t, f s i t w)) →
        (∀ x, (∀ i t w, T i (t, w) = x → 2 ≤ ‖w‖) → Φ x = x) → ∀ x, T.fibrePush (f s) x = Φ x :=
        fun s Φ hΦ hΦ' x => by
      by_cases hx : ∃ i, ∃ p : ℝ × ℂ, T i p = x
      · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hx
        rw [T.fibrePush_apply fun _ _ _ => rfl, hΦ]
      · rw [T.fibrePush_of_forall_ne _ fun i p hp => hx ⟨i, p, hp⟩,
          hΦ' x fun i t w h => absurd ⟨i, _, h⟩ hx]
    exact ⟨{
      toFun := fun p => T.fibrePush (f p.1) p.2
      continuous_toFun := hf.continuous.comp (continuous_subtype_val.prodMap continuous_id)
      map_zero_left := key 0 id (fun i t w => by simp [f]) fun _ _ => rfl
      map_one_left := key 1 Ψ (fun i t w => by simp [f, hΨ]) hΨfix }⟩

end FurtherProofs.InstantonKnot
