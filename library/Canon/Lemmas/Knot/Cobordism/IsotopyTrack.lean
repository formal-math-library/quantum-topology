/-
The track of an isotopy of oriented links of Euclidean space.
-/
import Canon.Knot.IsotopyTrack
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Knot.Isotopy

/-!
# The track of an isotopy

An isotopy of oriented links of `ℝ³` sweeps out a link cobordism: its level at every time is the
link that the isotopy has then.  The isotopy may end at a reparametrization of its last link, and
the components of that link may be numbered in another way, so the orientation near the top is
written with the velocity of the link at which the cobordism ends.

## Main definitions and results

* `Knot.Link.Isotopy.track`: the cobordism swept out by an isotopy.
* `Knot.Link.Isotopy.isTrackOf_track`: it is a track of the isotopy.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot.Link

variable {n m : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The last link of an isotopy has the points of the link it leads to. -/
theorem Isotopy.carrier_toFun_one (f : Isotopy L L') : (f.toFun 1).carrier = L'.carrier := by
  have h : f.toFun 1 = (L'.reindex f.endPerm).reparam f.endParam (fun i => (f.endParam_spec i).1)
      (fun i => (f.endParam_spec i).2.1) fun i => (f.endParam_spec i).2.2.1 :=
    Link.ext fun i t => (f.endParam_spec i).2.2.2 t
  rw [h, carrier_reparam, carrier_reindex]

/-- An isotopy of links of `ℝ³` is smooth in the time and the parameter together. -/
theorem Isotopy.contDiff_apply (f : Isotopy L L') (i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => f.toFun p.1 i p.2 :=
  contMDiff_prod_iff_contDiff.1 (f.contMDiff' i)

/-- The first vector of the coframe of a track: the velocity of the moving link, and where the
isotopy has come to rest in the upper half the velocity of the link at which the track ends. -/
def Isotopy.trackVelocity (f : Isotopy L L') (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  open Classical in
  if p.2 ≤ 1 / 2 ∨ f.toFun p.2 ≠ f.toFun 1 then (f.toFun p.2).velocityAt p.1
  else K'.velocityAt p.1

/-- The swept surface of an isotopy is covered by pieces on which the coframe of its track is
positive. -/
theorem Isotopy.track_exists_chart (f : Isotopy L L') (e : Fin n ≃ Fin m)
    (he : ∀ i s, L' i s = K' (e i) s) :
    ∀ p ∈ {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (f.toFun p.2).carrier},
      ∃ V φ, IsPositiveChart {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (f.toFun p.2).carrier}
        (fun p => collarCoframe (f.trackVelocity K' p)) V φ ∧ p ∈ φ '' V := by
  intro p hp
  obtain ⟨i, s₀, hs₀⟩ := Set.mem_iUnion.1 hp
  obtain ⟨hV, hsm, hinj, hopen, hpos⟩ := isPositiveChart_traceMap f.toFun f.contDiff_apply i s₀
  refine ⟨_, _, ⟨hV, hsm, hinj, hopen, fun q hq => ?_⟩,
    (s₀, p.2), ⟨by constructor <;> linarith [Real.pi_pos], Set.mem_univ _⟩, Prod.ext hs₀ rfl⟩
  by_cases hc : q.2 ≤ 1 / 2 ∨ f.toFun q.2 ≠ f.toFun 1
  · simp only [trackVelocity, if_pos hc]
    exact hpos q hq
  simp only [trackVelocity, if_neg hc]
  have hrest : f.toFun q.2 = f.toFun 1 := by
    by_contra hne
    exact hc (Or.inr hne)
  rw [fderiv_traceMap_fst f.toFun (f.contDiff_apply i),
    fderiv_traceMap_snd f.toFun (f.contDiff_apply i), hrest]
  obtain ⟨hθ, hθ', -, hend⟩ := f.endParam_spec i
  set u := f.endParam i q.1
  have hend' : ∀ t, f.toFun 1 i t = K' (e (f.endPerm i)) (f.endParam i t) := fun t =>
    (hend t).trans (he _ _)
  have hv : deriv (f.toFun 1 i) q.1 =
      deriv (f.endParam i) q.1 • deriv (K' (e (f.endPerm i))) u := by
    rw [show f.toFun 1 i = fun t => K' (e (f.endPerm i)) (f.endParam i t) from funext hend']
    exact ((((K'.contDiff (e (f.endPerm i))).differentiable (by simp) u).hasDerivAt.scomp q.1
      ((hθ.differentiable (by simp) q.1).hasDerivAt)).deriv)
  have hne := K'.deriv_ne_zero (e (f.endPerm i)) u
  have hd := hθ' q.1
  rw [hend' q.1, velocityAt_apply, hv]
  have e1 : ∀ (w a : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      wedge (collarCoframe w) (r • w, 0) (a, 1) = r * ‖w‖ ^ 2 := fun w a r => by
    simp [wedge, collarCoframe]
  rw [e1]
  positivity

/-- The part of the swept surface between the heights `0` and `1` is compact. -/
theorem Isotopy.track_isCompact (f : Isotopy L L') :
    IsCompact ({p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (f.toFun p.2).carrier} ∩
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  obtain ⟨ε, hε, h0⟩ := f.start'
  obtain ⟨ε', hε', h1⟩ := f.finish'
  exact (LinkCobordism.ofFamily f.toFun f.contDiff_apply (lt_min hε hε')
    (fun t ht => by rw [h0 t (ht.trans_le (min_le_left _ _)), h0 0 hε])
    fun t ht => h1 t (by linarith [min_le_right ε ε'])).isCompact'

/-- Near the bottom the coframe of a track is that of the collar of the first link. -/
theorem Isotopy.track_bottom (f : Isotopy L L') :
    ∃ ε > 0, ∀ t < ε,
      (∀ x, (x, t) ∈ {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (f.toFun p.2).carrier} ↔
        x ∈ L.carrier) ∧
      ∀ i s, collarCoframe (f.trackVelocity K' (L i s, t)) = collarCoframe (deriv (L i) s) := by
  obtain ⟨ε, hε, h0⟩ := f.start'
  refine ⟨min ε (1 / 2), by positivity, fun t ht => ?_⟩
  have ht0 := h0 t (ht.trans_le (min_le_left _ _))
  have hhalf : t ≤ 1 / 2 := (ht.trans_le (min_le_right _ _)).le
  refine ⟨fun x => ?_, fun i s => ?_⟩
  · show x ∈ (f.toFun t).carrier ↔ x ∈ L.carrier
    rw [ht0]
  · simp only [trackVelocity, if_pos (Or.inl hhalf), ht0, velocityAt_apply]

/-- Near the top the coframe of a track is that of the collar of the link at which it ends. -/
theorem Isotopy.track_top (f : Isotopy L L') (e : Fin n ≃ Fin m)
    (he : ∀ i s, L' i s = K' (e i) s) :
    ∃ ε > 0, ∀ t > 1 - ε,
      (∀ x, (x, t) ∈ {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (f.toFun p.2).carrier} ↔
        x ∈ K'.carrier) ∧
      ∀ i s, collarCoframe (f.trackVelocity K' (K' i s, t)) = collarCoframe (deriv (K' i) s) := by
  obtain ⟨ε, hε, h1⟩ := f.finish'
  refine ⟨min ε (1 / 2), by positivity, fun t ht => ?_⟩
  have ht1 := h1 t (by linarith [min_le_left ε (1 / 2)])
  have hhalf : ¬ t ≤ 1 / 2 := not_le.2 (by linarith [min_le_right ε (1 / 2)])
  refine ⟨fun x => ?_, fun i s => ?_⟩
  · show x ∈ (f.toFun t).carrier ↔ x ∈ K'.carrier
    rw [ht1, f.carrier_toFun_one]
    simp only [mem_carrier, he]
    exact ⟨fun ⟨j, u, hu⟩ => ⟨e j, u, hu⟩, fun ⟨j, u, hu⟩ => ⟨e.symm j, u, by simpa using hu⟩⟩
  · have hc : ¬ (t ≤ 1 / 2 ∨ f.toFun t ≠ f.toFun 1) := fun h => h.elim hhalf fun h => h ht1
    simp only [trackVelocity, if_neg hc, velocityAt_apply]

/-- **The track of an isotopy** from `L` to `L'`, as a cobordism to a link `K'` that is `L'` with
its components renumbered by `e`: the surface whose level at every time is the link of the
isotopy, oriented by the velocity of the link followed by the upward direction. -/
def Isotopy.track (f : Isotopy L L') (e : Fin n ≃ Fin m) (he : ∀ i s, L' i s = K' (e i) s) :
    LinkCobordism L K' where
  carrier := {p | p.1 ∈ (f.toFun p.2).carrier}
  coframe p := collarCoframe (f.trackVelocity K' p)
  exists_chart' := f.track_exists_chart e he
  isCompact' := f.track_isCompact
  bottom' := f.track_bottom
  top' := f.track_top e he

/-- The track of an isotopy is a track of it. -/
theorem Isotopy.isTrackOf_track (f : Isotopy L L') (e : Fin n ≃ Fin m)
    (he : ∀ i s, L' i s = K' (e i) s) : (f.track e he).IsTrackOf f :=
  ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩

end Knot.Link

end
