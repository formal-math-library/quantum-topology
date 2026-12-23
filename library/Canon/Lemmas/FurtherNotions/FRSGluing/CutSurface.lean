/-
Surfaces cut along circles: a second cut, exact framings, and the map back.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Extended
import Canon.Lemmas.DefectTQFT.RT.Reframe
import Canon.Lemmas.FurtherTheory.FRSGluing.CutCaps
import Canon.Lemmas.FurtherTheory.FRSGluing.MarkTransport
import Canon.Lemmas.FurtherTheory.FRSGluing.TwiceCut
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Surfaces cut along circles

A surface `N` that is cut along circles is cut again along the rims of its lower hemispheres.  The
lower hemispheres become the southern halves of round spheres, and new hemispheres close `N` and the
spheres.

The marked points of a cut surface are given up to positive multiples of their framings.  There are
such points with exactly the framings of the old surface and of the round hemispheres, and with any
signs and colours at the poles.  Let `S` be what is left of a decorated surface `E` after two cuts,
with the points `(U i, +)` and `(U' i, +)` at the poles of its hemispheres, and let `H` consist of
round spheres with the points `(U' i, -)` and `(U i, -)`.  Then `S ⊔ H` is `E` cut twice.

A surface that is cut along circles maps back to the old surface: what is left of a point goes to
the point, and next to the rims the hemispheres go to the two sides of the circles.  With exact
framings this map closes the hemispheres as pairs of caps.

## Main definitions

* `FurtherNotions.FRSGluing.secondRest K sphere`: what is left of `N`, in `N` and the spheres.
* `FurtherNotions.FRSGluing.second K sphere ho hi hs`: the pieces of the second cut.
* `FurtherNotions.FRSGluing.markedCut hm positive colour`: the cut surface with exact framings.
* `FurtherNotions.FRSGluing.glue K`: the map of the cut surface to the old one.

## Main results

* `FurtherNotions.FRSGluing.isMarked_markedCut`: these are the marked points of the cut surface.
* `FurtherNotions.FRSGluing.sameRays_markedCut`: only the lengths of the framings have changed.
* `FurtherNotions.FRSGluing.isMarked_second`: the marked points after the second cut.
* `FurtherNotions.FRSGluing.isTwicePieces_second`: the pieces of the two cuts match.
* `FurtherNotions.FRSGluing.isFolded_glue`: the map closes the hemispheres.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open DefectTQFT.MappingCylinder (SameRays withMarks)
open DefectTQFT.RoundSheets (spacePoint)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

section Second

section Oriented

variable {M N P : ClosedOrientedManifold 2}

/-- Smoothness and orientation may be tested after a local diffeomorphism. -/
theorem isOrientedAt_of_comp {g : N.carrier → P.carrier} {h : M.carrier → N.carrier} {x : M.carrier}
    (hl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h x) (hh : IsOrientedAt (M := M) (N := N) h x)
    (hg : IsOrientedAt (M := M) (N := P) (g ∘ h) x) : IsOrientedAt (M := N) (N := P) g (h x) := by
  have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ g (h x) := hl.contMDiffAt_comp_iff.1 hg.1
  exact ⟨h1, hh.2.of_comp_right hg.2 (h1.mdifferentiableAt (by simp)) hh.mdifferentiableAt⟩

/-- The identity preserves orientation. -/
theorem isOrientedAt_id (x : M.carrier) : IsOrientedAt (M := M) (N := M) id x :=
  ⟨contMDiffAt_id, Orientation.preservesAt_id _ _⟩

end Oriented

/-- Below height `ε` is the lower cap. -/
theorem mem_polarCap_false {ε : ℝ} {u : S2} (hu : height u < ε) : u ∈ polarCap ε false := by
  show -ε < side false * height u
  simp only [side, Bool.false_eq_true, if_false]
  linarith

variable {M N P : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier} {ε : ℝ}

open Classical in
/-- What is left of `N` after the second cut: the open lower hemispheres go to the spheres, and the
rest stays in `N`. -/
def secondRest (K : CutPieces f ε N) (sphere : ι → S2 → P.carrier) (x : N.carrier) :
    (N.sum P).carrier :=
  if h : ∃ p : ι × S2, height p.2 < 0 ∧ K.cap p.1 false p.2 = x then
    Sum.inr (sphere h.choose.1 h.choose.2)
  else Sum.inl x

variable (K : CutPieces f ε N) (sphere : ι → S2 → P.carrier)

/-- The open lower hemispheres go to the spheres. -/
theorem secondRest_cap (i : ι) {u : S2} (hu : height u < 0) :
    secondRest K sphere (K.cap i false u) = Sum.inr (sphere i u) := by
  have h : ∃ p : ι × S2, height p.2 < 0 ∧ K.cap p.1 false p.2 = K.cap i false u :=
    ⟨(i, u), hu, rfl⟩
  obtain ⟨h1, -, h2⟩ := K.cap_injective _ _ _ _ _
    (mem_polarCap_false (h.choose_spec.1.trans K.width.1)) _
    (mem_polarCap_false (hu.trans K.width.1)) h.choose_spec.2
  exact (dif_pos h).trans (congrArg₂ (fun i u => Sum.inr (sphere i u)) h1 h2)

/-- Off the open lower hemispheres nothing moves. -/
theorem secondRest_of_forall {x : N.carrier} (hx : ∀ i u, height u < 0 → K.cap i false u ≠ x) :
    secondRest K sphere x = Sum.inl x :=
  dif_neg fun ⟨p, h, e⟩ => hx p.1 p.2 h e

/-- In a lower hemisphere the map is that of the spheres. -/
theorem secondRest_comp_cap_eventuallyEq (i : ι) {u : S2} (hu : height u < 0) :
    secondRest K sphere ∘ K.cap i false =ᶠ[𝓝 u] fun v => Sum.inr (sphere i v) := by
  filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds hu] with v hv
  exact secondRest_cap K sphere i hv

/-- Off the closed lower hemispheres the map is the inclusion. -/
theorem secondRest_eventuallyEq {x : N.carrier} (hx : ∀ i u, height u ≤ 0 → K.cap i false u ≠ x) :
    secondRest K sphere =ᶠ[𝓝 x] Sum.inl := by
  have := K.finite_index
  have hc : IsClosed (⋃ i, K.cap i false '' {u | height u ≤ 0}) :=
    isClosed_iUnion_of_finite fun i => (((isClosed_le continuous_height
      continuous_const).isCompact).image_of_continuousOn fun u (hu : height u ≤ 0) =>
        (K.cap_oriented i false u (mem_polarCap_false
          (hu.trans_lt K.width.1))).1.continuousAt.continuousWithinAt).isClosed
  have hx' : x ∉ ⋃ i, K.cap i false '' {u | height u ≤ 0} := fun h' => by
    obtain ⟨i, u, hu, e⟩ := mem_iUnion.1 h'
    exact hx i u hu e
  filter_upwards [hc.isOpen_compl.mem_nhds hx'] with y hy
  exact secondRest_of_forall K sphere fun i u hu e => hy (mem_iUnion.2 ⟨i, u, hu.le, e⟩)

variable {sphere}

/-- In a lower hemisphere the map keeps the orientation, as that of the spheres does. -/
theorem isOrientedAt_secondRest_cap {i : ι} {u : S2} (hu : height u < 0)
    (ho : IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := P) (sphere i) u) :
    IsOrientedAt (M := N) (N := N.sum P) (secondRest K sphere) (K.cap i false u) := by
  have hu' := mem_polarCap_false (hu.trans K.width.1)
  exact isOrientedAt_of_comp (M := ClosedOrientedManifold.sphere 2)
    (K.isLocalDiffeomorphAt_cap hu') (K.cap_oriented i false u hu')
    (((isOrientedAt_inr_comp_iff (N := N)).2 ho).congr
      (secondRest_comp_cap_eventuallyEq K sphere i hu).symm)

/-- The pieces of the second cut, along the rims of the lower hemispheres.  The hemispheres that
close `N` are the lower ones, turned, and those that close the spheres are their northern halves. -/
def second (ho : ∀ i u, IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := P) (sphere i) u)
    (hi : ∀ i j u v, sphere i u = sphere j v → i = j ∧ u = v)
    (hs : ∀ y, ∃ i u, sphere i u = y) :
    CutPieces (M := N) (fun i u => K.cap i false (halfTurn u)) ε (N.sum P) where
  finite_index := K.finite_index
  width := K.width
  collar_oriented i u hu := (K.cap_oriented i false (halfTurn u)
    (halfTurn_mem_polarCap (b := true) (mem_polarCap_of_abs hu))).comp (isOrientedAt_halfTurn u)
  collar_injective i j u v hu hv h := by
    obtain ⟨h1, -, h2⟩ := K.cap_injective i j false false _
      (halfTurn_mem_polarCap (b := true) (mem_polarCap_of_abs hu)) _
      (halfTurn_mem_polarCap (b := true) (mem_polarCap_of_abs hv)) h
    exact ⟨h1, halfTurn_injective h2⟩
  rest := secondRest K sphere
  cap i b w := if b then Sum.inl (K.cap i false (halfTurn w)) else Sum.inr (sphere i (halfTurn w))
  rest_oriented x hx := by
    by_cases h : ∃ i u, height u < 0 ∧ K.cap i false u = x
    · obtain ⟨i, u, hu, rfl⟩ := h
      exact isOrientedAt_secondRest_cap K hu (ho i u)
    · refine ((isOrientedAt_inl_comp_iff (P := P)).2 (isOrientedAt_id x)).congr
        (secondRest_eventuallyEq K sphere fun i u hu e => ?_).symm
      rcases lt_or_eq_of_le hu with h0 | h0
      · exact h ⟨i, u, h0, e⟩
      · exact hx (mem_equators_iff.2 ⟨i, halfTurn u, by rw [height_halfTurn, h0, neg_zero],
          by rw [halfTurn_halfTurn, e]⟩)
  rest_injOn x _ y _ h := by
    by_cases hx : ∃ i u, height u < 0 ∧ K.cap i false u = x <;>
      by_cases hy : ∃ i u, height u < 0 ∧ K.cap i false u = y
    · obtain ⟨i, u, hu, rfl⟩ := hx
      obtain ⟨j, v, hv, rfl⟩ := hy
      rw [secondRest_cap K sphere i hu, secondRest_cap K sphere j hv] at h
      obtain ⟨rfl, rfl⟩ := hi _ _ _ _ (Sum.inr_injective h)
      rfl
    · obtain ⟨i, u, hu, rfl⟩ := hx
      push Not at hy
      rw [secondRest_cap K sphere i hu, secondRest_of_forall K sphere hy] at h
      exact (Sum.inr_ne_inl h).elim
    · obtain ⟨j, v, hv, rfl⟩ := hy
      push Not at hx
      rw [secondRest_of_forall K sphere hx, secondRest_cap K sphere j hv] at h
      exact (Sum.inl_ne_inr h).elim
    · push Not at hx hy
      rw [secondRest_of_forall K sphere hx, secondRest_of_forall K sphere hy] at h
      exact Sum.inl_injective h
  cap_oriented i b u hu := by
    cases b
    · exact (isOrientedAt_inr_comp_iff (N := N)).2 ((ho i _).comp (isOrientedAt_halfTurn u))
    · exact (isOrientedAt_inl_comp_iff (P := P)).2 ((K.cap_oriented i false (halfTurn u)
        (halfTurn_mem_polarCap hu)).comp (isOrientedAt_halfTurn u))
  cap_injective i j b c u hu v hv h := by
    cases b <;> cases c
    · obtain ⟨h1, h2⟩ := hi _ _ _ _ (Sum.inr_injective h)
      exact ⟨h1, rfl, halfTurn_injective h2⟩
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inl_ne_inr h).elim
    · obtain ⟨h1, -, h2⟩ := K.cap_injective i j false false _ (halfTurn_mem_polarCap hu) _
        (halfTurn_mem_polarCap hv) (Sum.inl_injective h)
      exact ⟨h1, rfl, halfTurn_injective h2⟩
  overlap x hx i b u hu := by
    by_cases h : ∃ i u, height u < 0 ∧ K.cap i false u = x
    · obtain ⟨j, v, hv, rfl⟩ := h
      have hv' := mem_polarCap_false (hv.trans K.width.1)
      rw [secondRest_cap K sphere j hv]
      cases b
      · refine ⟨fun e => ?_, fun ⟨h1, h2⟩ => ?_⟩
        · obtain ⟨rfl, rfl⟩ := hi _ _ _ _ (Sum.inr_injective e)
          rw [height_halfTurn] at hv
          exact ⟨by simpa [side] using hv, rfl⟩
        · have h1' : 0 < height u := by simpa [side] using h1
          obtain ⟨rfl, -, rfl⟩ := K.cap_injective j i false false v hv' (halfTurn u)
            (mem_polarCap_false (by rw [height_halfTurn]; linarith [K.width.1])) h2
          rfl
      · refine ⟨fun e => (Sum.inr_ne_inl e).elim, fun ⟨h1, h2⟩ => ?_⟩
        have h1' : height u < 0 := by simpa [side] using h1
        obtain ⟨-, -, rfl⟩ := K.cap_injective j i false false v hv' (halfTurn u)
          (halfTurn_mem_polarCap hu) h2
        rw [height_halfTurn] at hv
        linarith
    · push Not at h
      rw [secondRest_of_forall K sphere h]
      cases b
      · refine ⟨fun e => (Sum.inl_ne_inr e).elim, fun ⟨h1, h2⟩ => ?_⟩
        have h1' : 0 < height u := by simpa [side] using h1
        exact (h i (halfTurn u) (by rw [height_halfTurn]; linarith) h2.symm).elim
      · refine ⟨fun e => ?_, fun ⟨_, h2⟩ => congrArg Sum.inl h2⟩
        have e' := Sum.inl_injective e
        refine ⟨?_, e'⟩
        rcases lt_trichotomy (height u) 0 with h0 | h0 | h0
        · simpa [side] using h0
        · exact (hx (mem_equators_iff.2 ⟨i, u, h0, e'.symm⟩)).elim
        · exact (h i (halfTurn u) (by rw [height_halfTurn]; linarith) e'.symm).elim
  cover y := by
    have hε := K.width.1
    rcases y with x | p
    · by_cases h : ∃ i u, height u ≤ 0 ∧ K.cap i false u = x
      · obtain ⟨i, u, hu, rfl⟩ := h
        exact Or.inr ⟨i, true, halfTurn u, halfTurn_mem_polarCap (mem_polarCap_false
          (hu.trans_lt hε)), congrArg Sum.inl (by rw [halfTurn_halfTurn])⟩
      · push Not at h
        refine Or.inl ⟨x, fun hx => ?_, secondRest_of_forall K sphere fun i u hu => h i u hu.le⟩
        obtain ⟨i, u, hu, e⟩ := mem_equators_iff.1 hx
        exact h i (halfTurn u) (by rw [height_halfTurn, hu, neg_zero]) e
    · obtain ⟨i, u, rfl⟩ := hs p
      rcases lt_or_ge (height u) 0 with hu | hu
      · refine Or.inl ⟨K.cap i false u, fun hx => ?_, secondRest_cap K sphere i hu⟩
        obtain ⟨j, v, hv, e⟩ := mem_equators_iff.1 hx
        obtain ⟨-, -, h2⟩ := K.cap_injective j i false false (halfTurn v)
          (mem_polarCap_false (by rw [height_halfTurn, hv, neg_zero]; exact hε)) u
          (mem_polarCap_false (hu.trans hε)) e
        rw [← h2, height_halfTurn, hv, neg_zero] at hu
        exact lt_irrefl _ hu
      · exact Or.inr ⟨i, false, halfTurn u, mem_polarCap_false (by
          rw [height_halfTurn]; linarith), congrArg Sum.inr (by rw [halfTurn_halfTurn])⟩

end Second

section Marked

variable {C : Type u} {E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {K : CutPieces (M := E.surface) f ε Γ.surface} {s₀ : Bool → Bool} {U₀ : ι → Bool → C}
  (hm : K.IsMarked s₀ U₀) (positive : Bool → Bool) (colour : ι → Bool → C)
include hm

/-- What is left of a marked point. -/
def restMark (m : E.marks) : MarkedPoint C Γ.surface where
  pt := K.rest m.1.pt
  vec := mfderiv (𝓡 2) (𝓡 2) K.rest m.1.pt m.1.vec
  vec_ne_zero h := m.1.vec_ne_zero <|
    (K.rest_oriented _ (hm.notMem _ m.2)).2.bijective_mfderiv.injective (h.trans (map_zero _).symm)
  positive := m.1.positive
  colour := m.1.colour

/-- A marked point at a pole. -/
def poleMark (p : ι × Bool) : MarkedPoint C Γ.surface where
  pt := K.cap p.1 p.2 (ofSpace (pole p.2))
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (K.cap p.1 p.2 ∘ ofSpace) (pole p.2)
    ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  vec_ne_zero h := by
    obtain ⟨m, -, -, -, -, c, -, hv⟩ := hm.new p.1 p.2
    exact m.vec_ne_zero ((hv.trans
      (congrArg (c • ·) (h : _ = (0 : EuclideanSpace ℝ (Fin 2))))).trans (smul_zero c))
  positive := positive p.2
  colour := colour p.1 p.2

/-- The cut surface with these signs and colours at the poles and with exact framings. -/
def markedCut : DecoratedSurface C :=
  withMarks Γ (range (restMark hm) ∪ range (poleMark hm positive colour))
    (by
      have := E.finite_marks.to_subtype
      have := K.finite_index
      exact (finite_range _).union (finite_range _))
    (by
      have hp := pole_mem_polarCap K.width.1
      have hne : ∀ (m : E.marks) (p : ι × Bool),
          K.rest m.1.pt ≠ K.cap p.1 p.2 (ofSpace (pole p.2)) := fun m p =>
        K.rest_ne_cap (hm.notMem _ m.2) (by
          rw [height, spacePoint_ofSpace_of_sqLength (sqLength_pole _)]
          cases p.2 <;> simp [side, pole])
      rintro _ (⟨m, rfl⟩ | ⟨p, rfl⟩) _ (⟨m', rfl⟩ | ⟨p', rfl⟩) h
      · rw [Subtype.ext (E.injOn_pt m.2 m'.2
          (K.rest_injOn (hm.notMem _ m.2) (hm.notMem _ m'.2) h))]
      · exact absurd h (hne m p')
      · exact absurd h.symm (hne m' p)
      · obtain ⟨h1, h2, -⟩ := K.cap_injective _ _ _ _ _ (hp _) _ (hp _) h
        rw [Prod.ext h1 h2])

/-- These are its marked points. -/
theorem isMarked_markedCut :
    CutPieces.IsMarked (E := E) (Γ := markedCut hm positive colour) K positive colour where
  notMem := hm.notMem
  old m h := ⟨restMark (Γ := Γ) hm ⟨m, h⟩, Or.inl ⟨_, rfl⟩, rfl, rfl, rfl, 1, one_pos,
    (one_smul _ _).symm⟩
  new i b := ⟨poleMark (Γ := Γ) hm positive colour (i, b), Or.inr ⟨_, rfl⟩, rfl, rfl, rfl, 1,
    one_pos, (one_smul _ _).symm⟩
  only := by
    rintro _ (⟨m, rfl⟩ | ⟨p, rfl⟩)
    · exact Or.inl ⟨m.1, m.2, rfl⟩
    · exact Or.inr ⟨p.1, p.2, rfl⟩

omit hm in
/-- With the signs and colours of a cut surface only the lengths of the framings change. -/
theorem sameRays_markedCut {positive : Bool → Bool} {colour : ι → Bool → C}
    (hm : K.IsMarked positive colour) :
    SameRays (markedCut hm positive colour).marks Γ.marks := by
  have old : ∀ m : E.marks, ∃ q ∈ Γ.marks, q.pt = (restMark hm m).pt ∧
      q.positive = (restMark hm m).positive ∧ q.colour = (restMark hm m).colour ∧
      ∃ c > (0 : ℝ), (q.vec : EuclideanSpace ℝ (Fin 2)) = c • (restMark hm m).vec :=
    fun m => hm.old _ m.2
  have new : ∀ p : ι × Bool, ∃ q ∈ Γ.marks, q.pt = (poleMark hm positive colour p).pt ∧
      q.positive = (poleMark hm positive colour p).positive ∧
      q.colour = (poleMark hm positive colour p).colour ∧
      ∃ c > (0 : ℝ), (q.vec : EuclideanSpace ℝ (Fin 2)) =
        c • (poleMark hm positive colour p).vec :=
    fun p => hm.new p.1 p.2
  have back : ∀ {p q q' : MarkedPoint C Γ.surface}, q ∈ Γ.marks → q' ∈ Γ.marks → q.pt = q'.pt →
      (q'.pt = p.pt ∧ q'.positive = p.positive ∧ q'.colour = p.colour ∧
        ∃ c > (0 : ℝ), (q'.vec : EuclideanSpace ℝ (Fin 2)) = c • p.vec) →
      p.pt = q.pt ∧ p.positive = q.positive ∧ p.colour = q.colour ∧
        ∃ c > (0 : ℝ), (p.vec : EuclideanSpace ℝ (Fin 2)) = c • q.vec := by
    rintro p q q' hq hq' e ⟨h1, h2, h3, c, hc, hv⟩
    obtain rfl := Γ.injOn_pt hq hq' e
    exact ⟨h1.symm, h2.symm, h3.symm, c⁻¹, inv_pos.2 hc,
      (inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) hv.symm)⟩
  refine ⟨?_, fun q hq => ?_⟩
  · rintro _ (⟨m, rfl⟩ | ⟨p, rfl⟩)
    exacts [old m, new p]
  · rcases hm.only q hq with ⟨m, h, e⟩ | ⟨i, b, e⟩
    · obtain ⟨q', hq', h'⟩ := old ⟨m, h⟩
      exact ⟨restMark (Γ := Γ) hm ⟨m, h⟩, Or.inl ⟨_, rfl⟩, back hq hq' (e.trans h'.1.symm) h'⟩
    · obtain ⟨q', hq', h'⟩ := new (i, b)
      exact ⟨poleMark (Γ := Γ) hm positive colour (i, b), Or.inr ⟨_, rfl⟩,
        back hq hq' (e.trans h'.1.symm) h'⟩

end Marked

section Twice

variable {C : Type u} {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier}
  {ε : ℝ} {U U' : ι → C} {K : CutPieces (M := E.surface) f ε S.surface}
  {sphere : ι → S2 → H.surface.carrier}

/-- The point and the framing of a marked point may be replaced by equal ones. -/
theorem HasMark.congr {p : Bool} {v w : EuclideanSpace ℝ (Fin 2)} {c : C} {x y : S.surface.carrier}
    (h : HasMark S x p v c) (hx : y = x) (hv : w = v) : HasMark S y p w c := by
  rwa [hx, hv]

/-- Off the closed lower hemispheres the marked points stay in `S`. -/
theorem hasMark_secondRest {x : S.surface.carrier} {p : Bool} {v : EuclideanSpace ℝ (Fin 2)} {c : C}
    (hx : ∀ i u, height u ≤ 0 → K.cap i false u ≠ x) (h : HasMark S x p v c) :
    HasMark (S.sum H) (secondRest K sphere x) p
      (mfderiv (𝓡 2) (𝓡 2) (secondRest K sphere) x v) c := by
  have he := secondRest_eventuallyEq K sphere hx
  have hd : mfderiv (𝓡 2) (𝓡 2) (secondRest K sphere) x =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :) :=
    he.mfderiv_eq.trans ((mfderiv_inl_comp (M' := H.surface.carrier) id x).trans mfderiv_id)
  exact HasMark.congr (hasMark_inl_iff.2 h) he.self_of_nhds
    (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) hd)

/-- What is left of the old surface avoids the closed lower hemispheres. -/
theorem rest_ne_lower {x : E.surface.carrier} (hx : x ∉ equators f) (i : ι) (u : S2)
    (hu : height u ≤ 0) : K.cap i false u ≠ K.rest x :=
  (K.rest_ne_cap hx (b := false) (by simpa [side] using hu)).symm

/-- The upper hemispheres avoid the closed lower ones. -/
theorem upper_ne_lower {i : ι} {v : S2} (hv : v ∈ polarCap ε true) (j : ι) (u : S2)
    (hu : height u ≤ 0) : K.cap j false u ≠ K.cap i true v := fun e =>
  Bool.false_ne_true (K.cap_injective j i false true u
    (mem_polarCap_false (hu.trans_lt K.width.1)) v hv e).2.1

/-- The marked points after the second cut. -/
theorem isMarked_second (hm : K.IsMarked (fun _ => false) fun i b => if b then U i else U' i)
    (hs : IsSpheres sphere U U') :
    CutPieces.IsMarked (E := markedCut hm (! ·) fun i _ => U i) (Γ := S.sum H)
      (second K hs.oriented hs.injective hs.surjective) (! ·) fun i _ => U' i where
  notMem := by
    have hp := pole_mem_polarCap K.width.1
    rintro _ (⟨m, rfl⟩ | ⟨⟨i, b⟩, rfl⟩) h <;> obtain ⟨j, u, hu, e⟩ := mem_equators_iff.1 h
    · exact rest_ne_lower (hm.notMem _ m.2) j _ (by simp [hu]) e
    · cases b
      · have h1 := (K.cap_injective _ _ _ _ _ (mem_polarCap_false (by simpa [hu] using K.width.1)) _
          (hp false) e).2.2
        have h2 := congrArg height h1
        rw [height_halfTurn, hu, neg_zero] at h2
        exact TwiceCut.south_pole_lt.ne h2.symm
      · exact upper_ne_lower (hp true) j _ (by simp [hu]) e
  old := by
    rintro _ (⟨m, rfl⟩ | ⟨⟨i, b⟩, rfl⟩)
    · exact hasMark_secondRest (rest_ne_lower (hm.notMem _ m.2)) (hm.old _ m.2)
    · cases b
      · have hp := TwiceCut.south_pole_lt
        refine HasMark.congr ((hasMark_inr_pole_iff (S := S) (g := sphere i)).2 (hs.marks i false))
          (secondRest_cap K sphere i hp) ?_
        exact (mfderiv_poleVec (M := S.surface) (N := (S.sum H).surface)
          (isOrientedAt_secondRest_cap K hp (hs.oriented i _)).mdifferentiableAt
          (K.cap_oriented i false _ (pole_mem_polarCap K.width.1 false)).mdifferentiableAt).trans
            (poleVec_congr (M := (S.sum H).surface)
              (secondRest_comp_cap_eventuallyEq K sphere i hp))
      · exact hasMark_secondRest (upper_ne_lower (pole_mem_polarCap K.width.1 true)) (hm.new i true)
  new i b := by
    cases b
    · refine HasMark.congr ((hasMark_inr_pole_iff (S := S) (g := sphere i)).2 (hs.marks i true))
        (congrArg (fun u => Sum.inr (sphere i u)) (halfTurn_pole false)) ?_
      exact poleVec_comp_halfTurn (M := (S.sum H).surface) (g := fun u => Sum.inr (sphere i u))
        (b := false) ((isOrientedAt_inr_comp_iff (N := S.surface)).2
          (hs.oriented i _)).mdifferentiableAt
    · refine HasMark.congr ((hasMark_inl_pole_iff (H := H) (g := K.cap i false)).2 (hm.new i false))
        (congrArg (fun u => Sum.inl (K.cap i false u)) (halfTurn_pole true)) ?_
      exact poleVec_comp_halfTurn (M := (S.sum H).surface) (g := fun u => Sum.inl (K.cap i false u))
        (b := true) ((isOrientedAt_inl_comp_iff (P := H.surface)).2
          (K.cap_oriented i false _ (pole_mem_polarCap K.width.1 false))).mdifferentiableAt
  only := by
    rintro _ (⟨m, h, rfl⟩ | ⟨m, h, rfl⟩)
    · rcases hm.only m h with ⟨m', h', e⟩ | ⟨i, b, e⟩
      · exact Or.inl ⟨restMark (Γ := S) hm ⟨m', h'⟩, Or.inl ⟨_, rfl⟩, (congrArg Sum.inl e).trans
          (secondRest_of_forall K sphere fun i u hu =>
            rest_ne_lower (hm.notMem m' h') i u hu.le).symm⟩
      · cases b
        · exact Or.inr ⟨i, true, congrArg Sum.inl (e.trans (by rw [halfTurn_pole]; rfl))⟩
        · exact Or.inl ⟨poleMark (Γ := S) hm (! ·) (fun i _ => U i) (i, true), Or.inr ⟨_, rfl⟩,
            (congrArg Sum.inl e).trans (secondRest_of_forall K sphere fun j u hu =>
              upper_ne_lower (pole_mem_polarCap K.width.1 true) j u hu.le).symm⟩
    · obtain ⟨i, b, e⟩ := hs.marks_only m h
      cases b
      · exact Or.inl ⟨poleMark (Γ := S) hm (! ·) (fun i _ => U i) (i, false), Or.inr ⟨_, rfl⟩,
          (congrArg Sum.inr e).trans (secondRest_cap K sphere i TwiceCut.south_pole_lt).symm⟩
      · exact Or.inr ⟨i, false, congrArg Sum.inr (e.trans (by rw [halfTurn_pole]; rfl))⟩

/-- **Surfaces that are cut twice.**  Let `K` be the pieces of a surface `S` that is cut along
circles, with the points `(U i, +)` and `(U' i, +)` at the poles, and let `H` consist of round
spheres.  Then the pieces of `S`, with the points `(U i, ±)`, and those of `S ⊔ H` match. -/
theorem isTwicePieces_second [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (hm : K.IsMarked (fun _ => false) fun i b => if b then U i else U' i)
    (hs : IsSpheres sphere U U') :
    IsTwicePieces (S' := markedCut hm (! ·) fun i _ => U i) K sphere K
      (second K hs.oriented hs.injective hs.surjective) where
  rest _ hx := secondRest_of_forall K sphere fun i u hu => rest_ne_lower hx i u hu.le
  upper _ _ hu := secondRest_of_forall K sphere fun j v hv => upper_ne_lower hu j v hv.le
  lower i u _ := congrArg (fun u => Sum.inl (K.cap i false u)) (halfTurn_halfTurn u)
  south i _ hu := secondRest_cap K sphere i hu
  north i u _ := congrArg (fun u => Sum.inr (sphere i u)) (halfTurn_halfTurn u)

end Twice

section Glue

variable {M N : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier} {ε : ℝ}
  (K : CutPieces f ε N)

open Classical in
/-- The map of the cut surface to the old one: what is left of a point goes to the point, and a
point of a hemisphere over a point of a rim goes to the circle. -/
def glue (y : N.carrier) : M.carrier :=
  if h : ∃ x ∉ equators f, K.rest x = y then h.choose
  else f ((K.rest_or_cap y).resolve_left h).choose
    ((K.rest_or_cap y).resolve_left h).choose_spec.choose_spec.choose

/-- What is left of a point goes to the point. -/
theorem glue_rest {x : M.carrier} (hx : x ∉ equators f) : glue K (K.rest x) = x := by
  have h : ∃ x' ∉ equators f, K.rest x' = K.rest x := ⟨x, hx, rfl⟩
  exact (dif_pos h).trans (K.rest_injOn h.choose_spec.1 hx h.choose_spec.2)

/-- Next to the rims the hemispheres go to the sides of the circles. -/
theorem glue_cap {i : ι} {b : Bool} {u : S2} (hu : |height u| < ε) (h : side b * height u ≤ 0) :
    glue K (K.cap i b u) = f i u := by
  rcases h.lt_or_eq with h | h
  · rw [K.cap_eq_rest (mem_polarCap_of_abs hu) h]
    exact glue_rest K (K.collar_notMem hu fun h0 => by simp [h0] at h)
  · have h' : ¬ ∃ x ∉ equators f, K.rest x = K.cap i b u := fun ⟨x, hx, e⟩ =>
      K.rest_ne_cap hx h.ge e
    set H := (K.rest_or_cap (K.cap i b u)).resolve_left h'
    obtain ⟨hp, e⟩ := H.choose_spec.choose_spec.choose_spec
    obtain ⟨h1, -, h2⟩ := K.cap_injective _ _ _ _ _ (mem_polarCap_of_nonneg K.width.1 hp) _
      (mem_polarCap_of_abs hu) e
    exact (dif_neg h').trans (congrArg₂ f h1 h2)

/-- Near what is left of the old surface the map undoes that of the rest. -/
theorem glue_comp_rest_eventuallyEq {x : M.carrier} (hx : x ∉ equators f) :
    glue K ∘ K.rest =ᶠ[𝓝 x] id := by
  filter_upwards [K.isClosed_equators.isOpen_compl.mem_nhds hx] with y hy
  exact glue_rest K hy

/-- Off the hemispheres the map is smooth and preserves orientation. -/
theorem isOrientedAt_glue {x : M.carrier} (hx : x ∉ equators f) :
    IsOrientedAt (M := N) (N := M) (glue K) (K.rest x) :=
  isOrientedAt_of_comp (K.isLocalDiffeomorphAt_rest hx) (K.rest_oriented x hx)
    ((isOrientedAt_id x).congr (glue_comp_rest_eventuallyEq K hx).symm)

/-- The differentials are inverse to each other. -/
theorem mfderiv_glue_rest {x : M.carrier} (hx : x ∉ equators f) (v : TangentSpace (𝓡 2) x) :
    (mfderiv (𝓡 2) (𝓡 2) (glue K) (K.rest x) (mfderiv (𝓡 2) (𝓡 2) K.rest x v) :
      EuclideanSpace ℝ (Fin 2)) = v := by
  refine (mfderiv_comp_apply x ((isOrientedAt_glue K hx).1.mdifferentiableAt (by simp))
    ((K.rest_oriented x hx).1.mdifferentiableAt (by simp)) v).symm.trans ?_
  rw [(glue_comp_rest_eventuallyEq K hx).mfderiv_eq, mfderiv_id]
  rfl

end Glue

/-- A linear equivalence that preserves orientation takes an oriented basis to an oriented one. -/
private theorem exists_basis_of_map {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {m : ℕ} (h : m = m) (A : V ≃ₗ[ℝ] W) {o : _root_.Orientation ℝ V (Fin m)}
    {o' : _root_.Orientation ℝ W (Fin m)}
    (hA : _root_.Orientation.reindex ℝ W (finCongr h) (_root_.Orientation.map (Fin m) A o) = o')
    (β : Module.Basis (Fin m) ℝ V) (hβ : β.orientation = o) :
    ∃ γ : Module.Basis (Fin m) ℝ W, γ.orientation = o' ∧ ∀ j, A (β j) = γ j :=
  ⟨(β.map A).reindex (finCongr h),
    by rw [Module.Basis.orientation_reindex, Module.Basis.orientation_map, hβ, hA],
    fun j => (β.map_apply A ((finCongr h).symm j)).symm.trans
      ((β.map A).reindex_apply (finCongr h) j).symm⟩

/-- Through an oriented map of the round sphere a positive frame at a point of it gives a positive
frame. -/
theorem isPositiveFrame_ofSpace {M : ClosedOrientedManifold 2} {g : S2 → M.carrier}
    {p v w : ℝ × ℝ × ℝ} (hp : 0 < sqLength p)
    (hg : IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := M) g (ofSpace p))
    (h : 0 < RibbonGraphB.det3 p v w) :
    IsPositiveFrame M.orientation (g (ofSpace p))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (fun q => g (ofSpace q)) p v,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (fun q => g (ofSpace q)) p w] := by
  obtain ⟨hn, β, hβ, ho⟩ := positive_basis_ofSpace hp h
  obtain ⟨A, hA, hAo⟩ := hg.2
  obtain ⟨γ, hγ, hβγ⟩ := exists_basis_of_map rfl A hAo β ho
  have hd : ∀ x, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (fun q => g (ofSpace q)) p x =
      mfderiv (𝓡 2) (𝓡 2) g (ofSpace p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p x) := fun x =>
    mfderiv_comp_apply p (g := g) (f := ofSpace) (hg.1.mdifferentiableAt (by simp))
      ((contMDiffAt_ofSpace hp).mdifferentiableAt (by simp)) x
  refine ⟨hn, γ, fun j => ((hβγ j).symm.trans (hA (β j))).trans ?_, hγ⟩
  rw [hβ]
  generalize Fin.cast hn j = k
  fin_cases k
  exacts [(hd v).symm, (hd w).symm]

section Folded

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {K : CutPieces (M := E.surface) f ε S.surface} {colour : ι → Bool → C}
  (hK : CutPieces.IsMarked (E := E) K (fun _ => false) colour) {n : ℕ} (σ : ι ≃ Fin n)
  (coupon : ∀ i, (colour i false)ᘁ ⟶ colour i true)

/-- The closed hemispheres are the closed caps. -/
theorem cap_mem_closedCaps {i : ι} {b : Bool} {u : S2} (hu : 0 ≤ side b * height u) :
    K.cap i b u ∈ (K.arcPairs hK σ coupon).closedCaps := by
  refine mem_iUnion.2 ⟨σ i, mem_iUnion.2 ⟨b, spacePoint u,
    ⟨DefectTQFT.RoundSheets.sqLength_spacePoint u, hu⟩, ?_⟩⟩
  simp [DefectTQFT.RoundSheets.ofSpace_spacePoint]

/-- What is left of the old surface avoids the closed caps. -/
theorem rest_notMem_closedCaps {x : E.surface.carrier} (hx : x ∉ equators f) :
    K.rest x ∉ (K.arcPairs hK σ coupon).closedCaps := fun h => by
  obtain ⟨i, h⟩ := mem_iUnion.1 h
  obtain ⟨b, p, hp, e⟩ := mem_iUnion.1 h
  refine K.rest_ne_cap hx (i := σ.symm i) (b := b) (u := ofSpace p) ?_ e.symm
  rw [height, spacePoint_ofSpace_of_sqLength hp.1]
  exact hp.2

/-- What is left of the old surface avoids the poles. -/
theorem rest_notMem_centres {x : E.surface.carrier} (hx : x ∉ equators f) :
    K.rest x ∉ (K.arcPairs hK σ coupon).centres := by
  rintro ⟨⟨j, b⟩, e⟩
  refine K.rest_ne_cap hx ?_ e.symm
  rw [height, spacePoint_ofSpace_of_sqLength (sqLength_pole b)]
  cases b <;> simp [side, pole]

/-- Off the closed caps there is only what is left of the old surface. -/
theorem exists_rest_of_notMem {s : S.surface.carrier}
    (hs : s ∉ (K.arcPairs hK σ coupon).closedCaps) : ∃ x ∉ equators f, K.rest x = s := by
  rcases K.rest_or_cap s with h | ⟨i, b, u, hu, rfl⟩
  · exact h
  · exact absurd (cap_mem_closedCaps hK σ coupon hu) hs

end Folded

section Folded

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {K : CutPieces (M := E.surface) f ε Γ.surface} {s₀ : Bool → Bool} {U₀ : ι → Bool → C}
  (hm : K.IsMarked s₀ U₀) {colour : ι → Bool → C} {n : ℕ} (σ : ι ≃ Fin n)
  (coupon : ∀ i, (colour i false)ᘁ ⟶ colour i true)

/-- **The map closes the hemispheres.** -/
theorem isFolded_glue : IsFolded (T := E) (CutPieces.arcPairs
    (S := markedCut hm (fun _ => false) colour) K (isMarked_markedCut hm _ _) σ coupon)
    (glue K) where
  smooth s hs := by
    obtain ⟨x, hx, rfl⟩ := exists_rest_of_notMem _ σ coupon hs
    exact isOrientedAt_glue K hx
  injOn s hs t ht h := by
    obtain ⟨x, hx, rfl⟩ := exists_rest_of_notMem _ σ coupon hs
    obtain ⟨y, hy, rfl⟩ := exists_rest_of_notMem _ σ coupon ht
    exact congrArg K.rest ((glue_rest K hx).symm.trans (h.trans (glue_rest K hy)))
  exists_rim := by
    have hε := K.width.1
    have hh : ∀ {p : ℝ × ℝ × ℝ}, p ∈ roundSphere → height (ofSpace p) = p.2.2 := fun {p} hp => by
      rw [height, spacePoint_ofSpace_of_sqLength hp]
    have hc : ∀ {p : ℝ × ℝ × ℝ}, p ∈ equator → |height (ofSpace p)| < ε := fun {p} hp => by
      rwa [hh hp.1, hp.2, abs_zero]
    refine ⟨fun j p => f (σ.symm j) (ofSpace p), ε, hε, fun j => ?_, fun j p hp v w _ _ h => ?_,
      fun i j p hp q hq h => ?_, fun i p hp s hs h => ?_, fun i b p hp h1 h2 => ?_⟩
    · refine ⟨{p | 0 < sqLength p} ∩ ofSpace ⁻¹' {u | |height u| < ε}, ?_, fun p hp =>
        ⟨lt_of_lt_of_eq one_pos hp.1.symm, hc hp⟩, fun p hp => ?_⟩
      · exact ContinuousOn.isOpen_inter_preimage (fun p hp =>
          (contMDiffAt_ofSpace hp).continuousAt.continuousWithinAt) isOpen_sqLength_pos
          (isOpen_lt continuous_height.abs continuous_const)
      · exact ((K.collar_oriented _ _ hp.2).1.comp p (contMDiffAt_ofSpace hp.1)).contMDiffWithinAt
    · exact isPositiveFrame_ofSpace (lt_of_lt_of_eq one_pos hp.1.symm)
        (K.collar_oriented _ _ (hc hp)) h
    · obtain ⟨h1, h2⟩ := K.collar_injective _ _ _ _ (hc hp) (hc hq) h
      refine ⟨σ.symm.injective h1, ?_⟩
      rw [← spacePoint_ofSpace_of_sqLength hp.1, h2, spacePoint_ofSpace_of_sqLength hq.1]
    · obtain ⟨x, hx, rfl⟩ := exists_rest_of_notMem _ σ coupon hs
      exact hx (mem_equators_iff.2 ⟨_, _, (hh hp.1).trans hp.2, h.symm.trans (glue_rest K hx)⟩)
    · exact glue_cap K (by rwa [hh hp]) (by rwa [hh hp])
  surj t := by
    by_cases ht : t ∈ equators f
    · obtain ⟨i, u, hu, rfl⟩ := mem_equators_iff.1 ht
      refine ⟨K.cap i true u, fun h => ?_, glue_cap K (by rw [hu, abs_zero]; exact K.width.1)
        (by rw [hu, mul_zero])⟩
      obtain ⟨j, h⟩ := mem_iUnion.1 h
      obtain ⟨b, p, ⟨hp, hp0⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨-, -, rfl⟩ := K.cap_injective _ _ _ _ _ (ofSpace_mem_polarCap K.width.1 hp) _
        (mem_polarCap_of_nonneg K.width.1 (by rw [hu, mul_zero])) e
      rw [height, spacePoint_ofSpace_of_sqLength hp.1] at hu
      exact hp0 hu
    · exact ⟨K.rest t, fun h => rest_notMem_closedCaps (isMarked_markedCut hm _ _) σ coupon ht
        (ArcPairs.openCaps_subset_closedCaps _ h), glue_rest K ht⟩
  marks := by
    rintro _ (⟨m, rfl⟩ | ⟨⟨i, b⟩, rfl⟩) hc
    · have hx := hm.notMem _ m.2
      refine ⟨rest_notMem_closedCaps (isMarked_markedCut hm _ _) σ coupon hx, m.1, m.2,
        (glue_rest K hx).symm, rfl, rfl, mfderiv_glue_rest K hx _⟩
    · exact absurd ⟨(σ i, b), congrArg (fun j => K.cap j b (ofSpace (pole b)))
        (σ.symm_apply_apply i)⟩ hc
  marks_surj m h := by
    exact ⟨restMark (Γ := Γ) hm ⟨m, h⟩, Or.inl ⟨_, rfl⟩, rest_notMem_centres
      (isMarked_markedCut hm _ _) σ coupon (hm.notMem m h), glue_rest K (hm.notMem m h)⟩

end Folded

end FurtherNotions.FRSGluing

end
