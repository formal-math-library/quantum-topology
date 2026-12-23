import Canon.Lemmas.FurtherNotions.SingularManifold.LinkLabels
import Canon.Lemmas.FurtherNotions.SingularManifold.LinkSlides
import Canon.Lemmas.FurtherNotions.SingularManifold.WallVectors

/-!
# The cut-open strata along the cones

Two tangent vectors on the cone of one stratum can have the same point and vector of the link and
the same vector of the stratum beneath.  In the cut-open stratum they then differ in the radial
coordinate and the radial component alone.

## Main results

* `ConeMaps.CollarSystem.exists_cone_vector`: a vector at another distance, with another radial
  component.
* `ConeMaps.CollarSystem.IsBody.cut_cone`: how the two differ in the cut-open stratum.
* `ConeMaps.CollarSystem.IsBody.cut_cone_eq_add`: the same from the wall.
-/

open Bundle HigherBord Set Function

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

/-- A coordinate that is zero changed. -/
theorem update_eq_single_add {f : ℕ → ℝ} {c : ℕ} (h : f c = 0) (t : ℝ) :
    update f c t = Pi.single c t + f := by
  funext d
  by_cases hd : d = c
  · subst hd
    rw [update_self, Pi.add_apply, Pi.single_eq_same, h, add_zero]
  · rw [update_of_ne hd, Pi.add_apply, Pi.single_eq_of_ne hd, zero_add]

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

/-- A vector of a link has one value. -/
theorem StructuredSingularityDatum.eq_of_mem_link {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {q : PointVector × (ℝ × (X.bundle i.succ).Total)} {z z' : (X.bundle (linkCodim j)).Total}
    (h : (q, z) ∈ X.link i j) (h' : (q, z') ∈ X.link i j) : z = z' := by
  obtain ⟨F, -, hF⟩ := (X.isLinkBundle i).1 j
  obtain ⟨a, ha⟩ := hF.subset h
  obtain ⟨a', ha'⟩ := hF.subset h'
  have : a = a' := Subtype.ext ((congrArg Prod.fst ha).trans (congrArg Prod.fst ha').symm)
  exact (congrArg Prod.snd ha).symm.trans (this ▸ congrArg Prod.snd ha')

/-- A tangent vector is determined by its point and value. -/
theorem StratifiedFrames.eq_of_frame_eq (S : StratifiedFrames X M) {j : Fin (k + 1)}
    {w w' : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)} (h : w.1 = w'.1)
    (h' : S.frame j w = S.frame j w') : w = w' := by
  obtain ⟨x, w⟩ := w
  obtain ⟨x', w'⟩ := w'
  obtain rfl : x = x' := h
  exact congrArg (TotalSpace.mk x) (S.frame_injective x h')

namespace ConeMaps.CollarSystem

/-- The radial coordinates of the points of a link are not negative. -/
theorem nonneg_of_mem_linkVectors {i : Fin k} {j : Fin ((i : ℕ) + 1)} {a : (X.bundle i.succ).Base}
    {q : PointVector} (h : (a, q) ∈ X.toStructuredShape.linkVectors i j) {p : ℕ}
    (hp : p < (i : ℕ) - j) : 0 ≤ q.1 p := by
  have h1 := StructuredSingularityDatum.radialCoord_nonneg h
    (i' := ⟨(i : ℕ) - 1 - p, by omega⟩) (by simp only; omega)
  rwa [show radialCoord i ((i : ℕ) - 1 - p) = p by unfold radialCoord; omega] at h1

variable {C : S.CollarSystem} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ} {i : Fin k}
  {j : Fin (k + 1)} (h : (j : ℕ) ≤ i)

include h

/-- Points of a link moved off the walls are off the walls. -/
theorem offWalls_mem_openLinkPoints {s : S.Stratum i.succ} {e : ℕ → ℝ}
    (he : ∀ q < (i : ℕ) - j, 0 ≤ e q)
    (hq : (C.offWalls (i - j) e, s) ∈ S.linkPoints i (linkIdx h)) :
    (⟨_, hq⟩ : S.linkPoints i (linkIdx h)) ∈ S.openLinkPoints i (linkIdx h) := by
  intro i' hi'
  have ha := C.pos
  have h1 : radialCoord i i' < i - j := radialCoord_lt_sub hi'
  have h2 := half_le_squeeze (a := C.a) (he _ h1)
  change C.offWalls (i - j) e (radialCoord i i') ≠ 0
  rw [offWalls, mapFirst, if_pos h1]
  linarith

variable {x : S.linkPoints i (linkIdx h)} {t t' b b' : ℝ} {u : ℕ → ℝ}
  {v : TangentSpace (𝓡 (n - (i.succ : ℕ))) x.1.2}
  {w w' : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)}

/-- A vector on a cone moved to another distance and another radial component. -/
theorem exists_cone_vector (hS : S.IsSingularManifold) (hx : x ∈ S.openLinkPoints i (linkIdx h))
    (h0 : 0 < t) (ht : t < C.a) (h0' : 0 < t') (ht' : t' < C.a)
    (hw : w.1.1 = S.cone i (t, .mk (linkIdx h) x))
    (hz : (((x.1.1, u), (b, S.frame i.succ ⟨x.1.2, v⟩)), S.frame j w) ∈ X.link i (linkIdx h))
    (b' : ℝ) : ∃ w' : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j),
      w'.1.1 = S.cone i (t', .mk (linkIdx h) x) ∧
      (((x.1.1, u), (b', S.frame i.succ ⟨x.1.2, v⟩)), S.frame j w') ∈ X.link i (linkIdx h) := by
  have ha := C.pos
  exact ⟨_, C.slide_eq h hx h0 (by linarith) h0' (by linarith) hw,
    C.frame_slide_link h hS hx h0 (by linarith) hw hz h0' (by linarith) b'⟩

namespace IsBody

/-- Vectors on a cone over one vector of the link and one of the stratum beneath differ in the
cut-open stratum in the radial coordinate and the radial component. -/
theorem cut_cone (hS : S.IsSingularManifold) (B : C.IsBody r β)
    (hx : x ∈ S.openLinkPoints i (linkIdx h)) (h0 : 0 < t) (ht : t < C.a) (h0' : 0 < t')
    (ht' : t' < C.a) (hw : w.1.1 = S.cone i (t, .mk (linkIdx h) x))
    (hw' : w'.1.1 = S.cone i (t', .mk (linkIdx h) x))
    (hz : (((x.1.1, u), (b, S.frame i.succ ⟨x.1.2, v⟩)), S.frame j w) ∈ X.link i (linkIdx h))
    (hz' : (((x.1.1, u), (b', S.frame i.succ ⟨x.1.2, v⟩)), S.frame j w') ∈
      X.link i (linkIdx h)) :
    C.cut β r j w' = (update (C.cut β r j w).1 (radialCoord k i) (stretch C.a t'),
      update (C.cut β r j w).2 (radialCoord k i) b') := by
  have ha := C.pos
  have e : w' = tangentMap (𝓘(ℝ).prod (𝓡 (n - (j : ℕ)))) (𝓡 (n - (j : ℕ))) (C.slide i j)
      ⟨(t', w.1), (b', w.2)⟩ :=
    S.eq_of_frame_eq (Subtype.ext (hw'.trans
      (C.slide_eq h hx h0 (by linarith) h0' (by linarith) hw).symm))
      (X.eq_of_mem_link hz' (C.frame_slide_link h hS hx h0 (by linarith) hw hz h0' (by linarith) b'))
  rw [e, B.cut_slide h (by rwa [C.height_eq h hx h0 (by linarith) hw]) h0' ht' b']

/-- A vector on a cone and the wall vector beneath it differ in the cut-open stratum by the radial
coordinate and the radial component. -/
theorem cut_cone_eq_add (hS : S.IsSingularManifold) (B : C.IsBody r β)
    (hx : x ∈ S.openLinkPoints i (linkIdx h)) (h0 : 0 ≤ t) (ht : t < C.a)
    (hw : w.1.1 = S.cone i (C.a / 2, .mk (linkIdx h) x))
    (hw' : w'.1.1 = S.cone i (squeeze C.a t, .mk (linkIdx h) x))
    (hz : (((x.1.1, u), (0, S.frame i.succ ⟨x.1.2, v⟩)), S.frame j w) ∈ X.link i (linkIdx h))
    (hz' : (((x.1.1, u), (b, S.frame i.succ ⟨x.1.2, v⟩)), S.frame j w') ∈ X.link i (linkIdx h)) :
    C.cut β r j w' = (Pi.single (radialCoord k i) t + (C.cut β r j w).1,
      Pi.single (radialCoord k i) b + (C.cut β r j w).2) := by
  have ha := C.pos
  have h1 := half_le_squeeze (a := C.a) h0
  have h2 := B.cut_cone h hS hx (half_pos ha) (half_lt_self ha) (half_pos ha) (half_lt_self ha)
    hw hw hz hz
  have h3 := B.cut_cone h hS hx (half_pos ha) (half_lt_self ha) (by linarith) (squeeze_lt ht)
    hw hw' hz hz'
  have h4 : (C.cut β r j w).1 (radialCoord k i) = 0 := by
    refine (congrFun (congrArg Prod.fst h2) _).trans ((update_self _ _ _).trans ?_)
    rw [← squeeze_zero ha.le, stretch_squeeze]
  have h5 : (C.cut β r j w).2 (radialCoord k i) = 0 :=
    (congrFun (congrArg Prod.snd h2) _).trans (update_self _ _ _)
  rw [h3, stretch_squeeze, update_eq_single_add h4, update_eq_single_add h5]

end IsBody

end ConeMaps.CollarSystem

end CobordismSingularities
