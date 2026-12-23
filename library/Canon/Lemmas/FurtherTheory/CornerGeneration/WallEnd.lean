/-
Changing an edge of a web near an end on a wall.
-/
import Canon.Lemmas.Skein.SLnCut.PlugCongr
import Canon.Lemmas.Skein.SLnCut.WindowSum

/-!
# Changing an edge of a web near an end on a wall

An edge of a web may be changed near an end on a wall, the end included, if it meets nothing new and
the end keeps its place in height among the ends on its wall.  A smooth family of such changes is an
isotopy.

## Main results

* `FurtherTheory.CornerGeneration.isWebParam_update_wall`: the changed web.
* `FurtherTheory.CornerGeneration.exists_isotopic_update`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- Two different ends of an edge are at distance `1` in time. -/
theorem abs_endTime_sub {b b' : Bool} (h : b ≠ b') : |endTime b - endTime b'| = 1 := by
  cases b <;> cases b' <;> simp [endTime] at h ⊢

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- An edge changed near one end keeps the other ends. -/
theorem endFrame_update_of_ne {j₀ : Fin nE} {bb : Bool} {η : ℝ} (hη : η < 1)
    {g : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, η ≤ |t - endTime bb| → g t = e j₀ t) {y : Fin nE × Bool}
    (hy : y ≠ (j₀, bb)) : endFrame (update e j₀ g) y = endFrame e y := by
  obtain ⟨j, b⟩ := y
  simp only [endFrame]
  rcases eq_or_ne j j₀ with rfl | hj
  · rw [update_self]
    refine hout _ (endTime_mem_Icc b) (hη.le.trans (le_of_eq ?_))
    exact (abs_endTime_sub fun h => hy (by rw [h])).symm
  · rw [update_of_ne hj]

/-- **Changing an edge near an end on a wall.**  The edge `j₀` of a web is changed near its end on a
wall.  The result is a web if the new piece leaves the wall at its end only, with upward framing
there, meets neither itself nor the rest of the web, and ends at a height different from those of
the other ends on the wall. -/
theorem isWebParam_update_wall (h : IsWebParam n c e) (j₀ : Fin nE) (bb : Bool) {η : ℝ}
    (hη : η < 1) (hx : (endFrame e (j₀, bb)).proj.1 ∈ (𝓡∂ 2).boundary S)
    {g : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hg : IsFramedCurve g (Icc 0 1))
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, η ≤ |t - endTime bb| → g t = e j₀ t)
    (hend : (g (endTime bb)).proj.1 ∈ (𝓡∂ 2).boundary S)
    (hup : ∃ r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (g (endTime bb)).2 (0, r))
    (hint : ∀ t ∈ Ioo (0 : ℝ) 1, |t - endTime bb| < η → (g t).proj.1 ∈ (𝓡∂ 2).interior S)
    (hcirc : ∀ i t, ∀ t' ∈ Icc (0 : ℝ) 1, |t' - endTime bb| < η → (c i t).proj ≠ (g t').proj)
    (hmeet : ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime bb| < η → ∀ j, j ≠ j₀ → ∀ t' ∈ Icc (0 : ℝ) 1,
      (g t).proj ≠ (e j t').proj)
    (hself : ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime bb| < η → ∀ t' ∈ Icc (0 : ℝ) 1,
      (g t).proj = (g t').proj → t = t')
    (hheight : ∀ y, y ≠ (j₀, bb) → (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e y).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (g (endTime bb)).proj.1 →
      (endFrame e y).proj.2 ≠ (g (endTime bb)).proj.2) :
    IsWebParam n c (update e j₀ g) := by
  have hef : ∀ y, y ≠ (j₀, bb) → endFrame (update e j₀ g) y = endFrame e y := fun y hy =>
    endFrame_update_of_ne hη hout hy
  have hex : endFrame (update e j₀ g) (j₀, bb) = g (endTime bb) := by
    simp only [endFrame, update_self]
  have hdis := Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hfr : ∀ y, y ≠ (j₀, bb) →
      @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (endFraming (update e j₀ g) y) (endFraming e y) :=
    fun y hy => congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) (hef y hy)
  have hev : ∀ y, y ≠ (j₀, bb) → (endFrame e y).proj.1 ∈ (𝓡∂ 2).interior S →
      @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (endVelocity (update e j₀ g) y) (endVelocity e y) := by
    rintro ⟨j, b⟩ hy -
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [endVelocity, endVelocity, update_self]
      refine WallTangle.curveVelocity_congr_eventually (endTime_mem_Icc b) ?_
      have hb : η < |endTime b - endTime bb| := by
        rw [abs_endTime_sub fun h => hy (by rw [h])]
        exact hη
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
        (continuous_id.sub continuous_const).abs).mem_nhds hb)] with z hz hz'
      exact hout z hz (le_of_lt hz')
    · rw [endVelocity, endVelocity, update_of_ne hj]
  have hedge : ∀ j, j ≠ j₀ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (g t).proj = (e j t').proj →
        (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) ∧ (g t).proj.1 ∈ (𝓡∂ 2).interior S := by
    intro j hj t ht t' ht' heq
    rcases le_or_gt η |t - endTime bb| with htb | htb
    · rw [hout t ht htb] at heq ⊢
      rcases h5 j₀ j t ht t' ht' heq with ⟨k, -⟩ | k
      exacts [absurd k.symm hj, k]
    · exact absurd heq (hmeet t ht htb j hj t' ht')
  refine ⟨h1, fun j => ?_, h3, fun i j t t' ht' => ?_, fun j j' t ht t' ht' heq => ?_,
    fun y hy => ?_, fun y z hy hz hc hh => ?_, fun y hy => ?_⟩
  · rcases eq_or_ne j j₀ with rfl | hj
    · rw [update_self]
      refine ⟨hg, fun t ht => ?_⟩
      rcases le_or_gt η |t - endTime bb| with htb | htb
      · rw [hout t (Ioo_subset_Icc_self ht) htb]; exact (h2 j).2 t ht
      · exact hint t ht htb
    · rw [update_of_ne hj]; exact h2 j
  · rcases eq_or_ne j j₀ with rfl | hj
    · rw [update_self]
      rcases le_or_gt η |t' - endTime bb| with htb | htb
      · rw [hout t' ht' htb]; exact h4 i j t t' ht'
      · exact hcirc i t t' ht' htb
    · rw [update_of_ne hj]; exact h4 i j t t' ht'
  · rcases eq_or_ne j j₀ with rfl | hj
    · rw [update_self] at heq ⊢
      rcases eq_or_ne j' j with rfl | hj'
      · rw [update_self] at heq
        rcases le_or_gt η |t - endTime bb| with htb | htb
        · rcases le_or_gt η |t' - endTime bb| with htb' | htb'
          · rw [hout t ht htb, hout t' ht' htb'] at heq
            rw [hout t ht htb]
            exact h5 j' j' t ht t' ht' heq
          · exact .inl ⟨rfl, (hself t' ht' htb' t ht heq.symm).symm⟩
        · exact .inl ⟨rfl, hself t ht htb t' ht' heq⟩
      · rw [update_of_ne hj'] at heq
        exact .inr (hedge j' hj' t ht t' ht' heq)
    · rw [update_of_ne hj] at heq ⊢
      rcases eq_or_ne j' j₀ with rfl | hj'
      · rw [update_self] at heq
        obtain ⟨k1, k2, k3⟩ := hedge j hj t' ht' t ht heq.symm
        exact .inr ⟨k2, k1, heq ▸ k3⟩
      · rw [update_of_ne hj'] at heq
        exact h5 j j' t ht t' ht' heq
  · rcases eq_or_ne y (j₀, bb) with rfl | hyx
    · obtain ⟨r, hr, he⟩ := hup
      refine ⟨r, hr, ?_⟩
      exact Eq.trans (congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) hex) he
    · rw [hef y hyx] at hy
      obtain ⟨r, hr, he⟩ := h6 y hy
      exact ⟨r, hr, (hfr y hyx).trans he⟩
  · rcases eq_or_ne y (j₀, bb) with rfl | hyx
    · rcases eq_or_ne z (j₀, bb) with rfl | hzx
      · rfl
      · rw [hex, hef z hzx] at hc hh
        rw [hef z hzx] at hz
        exact absurd hh.symm (hheight z hzx hz hc.symm)
    · rcases eq_or_ne z (j₀, bb) with rfl | hzx
      · rw [hex, hef y hyx] at hc hh
        rw [hef y hyx] at hy
        exact absurd hh (hheight y hyx hy hc)
      · rw [hef y hyx, hef z hzx] at hc hh
        rw [hef y hyx] at hy
        rw [hef z hzx] at hz
        exact h7 y z hy hz hc hh
  · have hyx : y ≠ (j₀, bb) := by
      rintro rfl
      rw [hex] at hy
      exact hdis hy hend
    rw [hef y hyx] at hy
    obtain ⟨k1, k2⟩ := h8 y hy
    have hiff : ∀ z, (endFrame (update e j₀ g) z).proj = (endFrame e y).proj ↔
        (endFrame e z).proj = (endFrame e y).proj := by
      intro z
      rcases eq_or_ne z (j₀, bb) with rfl | hzx
      · rw [hex]
        constructor
        · intro hz
          rw [← hz] at hy
          exact absurd hend (hdis hy)
        · intro hz
          rw [← hz] at hy
          exact absurd hx (hdis hy)
      · rw [hef z hzx]
    rw [hef y hyx]
    refine ⟨by simp only [hiff, k1], fun z hz => ?_⟩
    rw [hiff] at hz
    obtain ⟨m1, m2, m3⟩ := k2 z hz
    have hzx : z ≠ (j₀, bb) := by
      rintro rfl
      rw [← hz] at hy
      exact hdis hy hx
    refine ⟨m1, (hef z hzx).trans m2, m3.imp_right fun m3 a r ha heq => m3 a r ha ?_⟩
    rw [hev z hzx (by rw [hz]; exact hy), hev y hyx hy, hfr y hyx] at heq
    exact heq

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- What a web records depends on its edges at the times in `[0, 1]` alone. -/
theorem record_eq_of_eqOn {e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : ∀ j, EqOn (e j) (e' j) (Icc 0 1)) (s : Fin nE → Bool → Fin n) :
    webFrames c e = webFrames c e' ∧ webVertices e = webVertices e' ∧
      webStates e s = webStates e' s := by
  have hend : ∀ x, endFrame e x = endFrame e' x := fun x => h x.1 (endTime_mem_Icc x.2)
  refine ⟨congrArg (_ ∪ ·) (iUnion_congr fun j => framedPoints_eq_of_eqOn (h j)), ?_,
    funext fun k => ?_⟩
  · simp only [webVertices, hend]
  · simp only [webStates, hend]

/-- The circles `c` and the edges `e` with the states `s` parametrise the web `W`. -/
def IsDrawing (W : FramedWeb (𝓡∂ 2) S n)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (s : Fin nE → Bool → Fin n) : Prop :=
  IsWebParam n c e ∧ W.frames = webFrames c e ∧ W.vertices = webVertices e ∧
    W.states = webStates e s

/-- **Moving one edge.**  A family of edges that can take the place of an edge of a web, beginning
with this edge, gives an isotopy. -/
theorem exists_isotopic_update {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n}
    (h : IsDrawing W c e s) (j₀ : Fin nE)
    {G : ℝ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (G p.1 p.2).proj)
      (univ ×ˢ Icc 0 1))
    (hGc : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (univ ×ˢ Icc 0 1))
    (hG0 : EqOn (G 0) (e j₀) (Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n c (update e j₀ (G u))) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, IsDrawing W' c (update e j₀ (G 1)) s ∧ W.Isotopic W' := by
  obtain ⟨h, hfr, hvx, hst⟩ := h
  have h0 : ∀ j, EqOn (e j) (update e j₀ (G 0) j) (Icc 0 1) := fun j t ht => by
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [update_self, hG0 ht]
    · rw [update_of_ne hj]
  obtain ⟨k1, k2, k3⟩ := record_eq_of_eqOn (c := c) h0 s
  have h1 := hp 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨_, _, _, nC, nE, c, _, s, h1, rfl, rfl, rfl⟩, ⟨h1, rfl, rfl, rfl⟩,
    .rel _ _ ⟨nC, nE, fun _ => c, fun u => update e j₀ (G u), s, fun i =>
      ⟨(contMDiffOn_univ.1 (h.1 i).1.1).comp contDiff_snd.contMDiff,
        (continuousOn_univ.1 (h.1 i).1.2.1).comp continuous_snd⟩, fun j => ?_, hp,
      hfr.trans k1, hvx.trans k2, hst.trans k3, rfl, rfl, rfl⟩⟩
  rcases eq_or_ne j j₀ with rfl | hj
  · simp only [update_self]
    exact ⟨hG, hGc⟩
  · simp only [update_of_ne hj]
    exact ⟨(h.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
      (h.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩

end FurtherTheory.CornerGeneration
