import Canon.Lemmas.FurtherNotions.SingularManifold.Walls

/-!
# The values of the links along the collars

On a cone the structure takes a tangent vector to a value of the link.  Changing the distance
changes the radial component alone, and the points of the link can be moved off its walls.

## Main results

* `ConeMaps.CollarSystem.frame_slide_link`: the structure on a vector at another distance.
* `ConeMaps.CollarSystem.offWalls_mem_link`: the points of a link moved off the walls.
-/

open Bundle HigherBord Set Function

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

/-- Applied to no coordinates a function does nothing. -/
theorem mapFirst_zero (f : ℝ → ℝ) (e : ℕ → ℝ) : mapFirst f 0 e = e :=
  funext fun _ => if_neg (Nat.not_lt_zero _)

/-- A function applied to one more coordinate. -/
theorem mapFirst_succ (f : ℝ → ℝ) (c : ℕ) (e : ℕ → ℝ) :
    mapFirst f (c + 1) e = update (mapFirst f c e) c (f (e c)) := by
  funext q
  rcases lt_trichotomy q c with h | rfl | h
  · simp [mapFirst, h, h.ne, h.trans c.lt_succ_self]
  · simp [mapFirst]
  · simp [mapFirst, h.ne', h.not_gt, Nat.not_lt.2 (Nat.succ_le_of_lt h)]

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable (C : S.CollarSystem) {i : Fin k} {j : Fin (k + 1)} (h : (j : ℕ) ≤ i)

/-- The structure on a vector put to another distance: the value of the link at the same vectors of
the link and of the stratum beneath, with the new radial component. -/
theorem frame_slide_link (hS : S.IsSingularManifold) {x : S.linkPoints i (linkIdx h)}
    (hx : x ∈ S.openLinkPoints i (linkIdx h)) {r : ℝ} (h0 : 0 < r) (hr : r < 4 * C.a)
    {y : S.Stratum j} (hy : y.1 = S.cone i (r, .mk (linkIdx h) x)) {u : ℕ → ℝ} {b : ℝ}
    {v : TangentSpace (𝓡 (n - (i.succ : ℕ))) x.1.2} {w : TangentSpace (𝓡 (n - (j : ℕ))) y}
    (hw : (((x.1.1, u), (b, S.frame i.succ ⟨x.1.2, v⟩)), S.frame j ⟨y, w⟩) ∈ X.link i (linkIdx h))
    {t : ℝ} (h0' : 0 < t) (ht : t < 4 * C.a) (b' : ℝ) :
    (((x.1.1, u), (b', S.frame i.succ ⟨x.1.2, v⟩)), S.frame j (tangentMap
      (𝓘(ℝ).prod (𝓡 (n - (j : ℕ)))) (𝓡 (n - (j : ℕ))) (C.slide i j) ⟨(t, y), (b', w)⟩)) ∈
      X.link i (linkIdx h) := by
  obtain ⟨_, _, slide, hs⟩ : ∃ (height : S.Stratum j → ℝ) (foot : S.Stratum j → S.Stratum i.succ)
      (slide : ℝ × S.Stratum j → S.Stratum j), S.IsSmoothCone i (linkIdx h) height foot slide :=
    hS.smooth i (linkIdx h) ⟨x.1.2⟩
  obtain ⟨z, hz⟩ := X.exists_link_value i (linkIdx h) hw b' (S.frame i.succ ⟨x.1.2, v⟩).2
  have hopen : IsOpen {q : ℝ × S.Stratum j | (0 < q.1 ∧ q.1 < 4 * C.a) ∧
      C.height i j q.2 < 4 * C.a} :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
        (isOpen_lt ((C.continuous_height i j h).comp continuous_snd) continuous_const)
  have e : C.slide i j =ᶠ[𝓝 (t, y)] slide := by
    filter_upwards [hopen.mem_nhds ⟨⟨h0', ht⟩, (C.height_eq h hx h0 hr hy).trans_lt hr⟩] with q hq
    obtain ⟨x', hx', e'⟩ := C.exists_cone i j h q.2 hq.2
    exact Subtype.ext ((C.slide_eq h hx' (C.height_pos i j q.2) hq.2 hq.1.1 hq.1.2 e').trans
      ((hs.apply_cone x' hx' _ (C.height_pos i j q.2) (hq.2.trans (C.lt_width _)) q.2 e').2.2 q.1
        hq.1.1 (hq.1.2.trans (C.lt_width _))).symm)
  have e1 : tangentMap (𝓘(ℝ).prod (𝓡 (n - (j : ℕ)))) (𝓡 (n - (j : ℕ))) (C.slide i j)
      ⟨(t, y), (b', w)⟩ = tangentMap (𝓘(ℝ).prod (𝓡 (n - (j : ℕ)))) (𝓡 (n - (j : ℕ))) slide
        ⟨(t, y), (b', w)⟩ := by
    unfold tangentMap
    rw [e.mfderiv_eq]
    exact congrArg (fun p => (⟨p, _⟩ : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j))) e.eq_of_nhds
  rw [e1]
  exact (congrArg (fun z => (_, z) ∈ X.link i (linkIdx h)) (hs.frame_slide x hx r h0
    (hr.trans (C.lt_width _)) y hy u b' b v z _ hz hw w rfl t h0' (ht.trans (C.lt_width _)))).mpr hz

/-- In a link at the label of a stratum the points can be moved off the walls. -/
theorem offWalls_mem_link {s : S.Stratum i.succ} {e u : ℕ → ℝ} {b : ℝ}
    {v : TangentSpace (𝓡 (n - (i.succ : ℕ))) s} {z : (X.bundle j).Total}
    (he : ∀ q < (i : ℕ) - j, 0 ≤ e q) :
    (((C.offWalls (i - j) e, u), (b, S.frame i.succ ⟨s, v⟩)), z) ∈ X.link i (linkIdx h) ↔
      (((e, u), (b, S.frame i.succ ⟨s, v⟩)), z) ∈ X.link i (linkIdx h) := by
  have ha := C.pos
  suffices H : ∀ c ≤ (i : ℕ) - j,
      (((C.offWalls c e, u), (b, S.frame i.succ ⟨s, v⟩)), z) ∈ X.link i (linkIdx h) ↔
        (((e, u), (b, S.frame i.succ ⟨s, v⟩)), z) ∈ X.link i (linkIdx h) from H _ le_rfl
  intro c hc
  induction c with
  | zero => rw [offWalls, mapFirst_zero]
  | succ c ih =>
    have hc' : C.offWalls c e c = e c := if_neg (lt_irrefl c)
    rw [← ih (by omega), offWalls, mapFirst_succ, ← offWalls]
    rcases le_or_gt C.a (e c) with h1 | h1
    · rw [squeeze_of_le h1, ← hc', update_eq_self]
    · have h2 := squeeze_lt h1
      have h3 := half_le_squeeze (a := C.a) (he c (by omega))
      let i' : Fin (i : ℕ) := ⟨i - 1 - c, by omega⟩
      have hi : (j : ℕ) ≤ i' := by simp only [i']; omega
      have hq : c = radialCoord i i' := by simp only [i', radialCoord]; omega
      constructor
      · intro hm
        have := C.link_update i (linkIdx h) s _ u b v z hm i' hi (by
          rw [← hq, update_self]
          linarith) (e c) (he c (by omega)) (by linarith)
        rwa [← hq, update_idem, ← hc', update_eq_self] at this
      · intro hm
        have := C.link_update i (linkIdx h) s _ u b v z hm i' hi (by
          rw [← hq, hc']
          linarith) (squeeze C.a (e c)) (by linarith) (by linarith)
        rwa [← hq] at this

end ConeMaps.CollarSystem

end CobordismSingularities
