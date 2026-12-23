/-
Cutting a surface a second time, along the rims of hemispheres.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.TwicePieces
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# The second cut

A surface `N` that is cut along circles is cut again along the rims of its lower hemispheres.  The
new surface is `N` and a round sphere for each circle: the lower hemispheres of `N` become the
southern halves of the spheres, and new hemispheres close `N` and the spheres.

## Main definitions

* `FurtherTheory.FRSGluing.CutPieces.secondRest`: what is left of `N`, in `N` and the spheres.
* `FurtherTheory.FRSGluing.CutPieces.second`: the pieces of the second cut.

## Main results

* `FurtherTheory.FRSGluing.mfderiv_comp_halfTurn`: the half-turn keeps the frames at the poles.
-/

open BordismB Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint toE3_spacePoint ofSpace_smul)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FRSGluing

section Oriented

variable {M N P : ClosedOrientedManifold 2}

/-- Composites of maps that keep the orientation. -/
theorem IsOrientedAt.comp {g : N.carrier → P.carrier} {h : M.carrier → N.carrier} {x : M.carrier}
    (hg : IsOrientedAt (M := N) (N := P) g (h x)) (hh : IsOrientedAt (M := M) (N := N) h x) :
    IsOrientedAt (M := M) (N := P) (g ∘ h) x :=
  ⟨hg.1.comp x hh.1, hg.2.comp hh.2 (hg.1.mdifferentiableAt (by simp))
    (hh.1.mdifferentiableAt (by simp))⟩

/-- The property depends on the germ alone. -/
theorem IsOrientedAt.congr {g g' : M.carrier → N.carrier} {x : M.carrier}
    (hg : IsOrientedAt (M := M) (N := N) g x) (h : g' =ᶠ[𝓝 x] g) :
    IsOrientedAt (M := M) (N := N) g' x :=
  ⟨hg.1.congr_of_eventuallyEq h, hg.2.congr_of_eventuallyEq h.symm⟩

/-- The property may be tested after a local diffeomorphism. -/
theorem IsOrientedAt.of_comp {g : N.carrier → P.carrier} {h : M.carrier → N.carrier} {x : M.carrier}
    (hl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h x) (hh : IsOrientedAt (M := M) (N := N) h x)
    (hg : IsOrientedAt (M := M) (N := P) (g ∘ h) x) : IsOrientedAt (M := N) (N := P) g (h x) := by
  have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ g (h x) := hl.contMDiffAt_comp_iff.1 hg.1
  exact ⟨h1, hh.2.of_comp_right hg.2 (h1.mdifferentiableAt (by simp))
    (hh.1.mdifferentiableAt (by simp))⟩

/-- The inclusion of the first summand keeps the orientation. -/
theorem isOrientedAt_inl (x : M.carrier) : IsOrientedAt (M := M) (N := M.sum N) Sum.inl x :=
  ⟨ContMDiff.inl x, (Orientation.preservesAt_inl_comp_iff M.orientation N.orientation
    M.orientation id x).2 (Orientation.preservesAt_id _ _)⟩

/-- The inclusion of the second summand keeps the orientation. -/
theorem isOrientedAt_inr (x : N.carrier) : IsOrientedAt (M := N) (N := M.sum N) Sum.inr x :=
  ⟨ContMDiff.inr x, (Orientation.preservesAt_inr_comp_iff M.orientation N.orientation
    N.orientation id x).2 (Orientation.preservesAt_id _ _)⟩

end Oriented

section HalfTurn

/-- The half-turn of space. -/
def spaceTurn : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (-(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))

theorem spaceTurn_apply (p : ℝ × ℝ × ℝ) : spaceTurn p = (-p.1, p.2.1, -p.2.2) := rfl

theorem sqLength_spaceTurn (p : ℝ × ℝ × ℝ) : sqLength (spaceTurn p) = sqLength p := by
  simp [sqLength, spaceTurn_apply]

/-- The half-turn of the sphere is that of space. -/
theorem halfTurn_ofSpace {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    halfTurn (ofSpace p) = ofSpace (spaceTurn p) := by
  have h : spacePoint (ofSpace p) = (Real.sqrt (sqLength p))⁻¹ • p :=
    toE3_injective (by rw [toE3_spacePoint, val_ofSpace hp, map_smul])
  have hc : 0 < (Real.sqrt (sqLength p))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hp)
  rw [← ofSpace_smul hc (p := spaceTurn p) (by rwa [sqLength_spaceTurn]), ← map_smul, ← h]
  rfl

theorem sqLength_pole (b : Bool) : sqLength (pole b) = 1 := by
  cases b <;> simp [sqLength, pole]

theorem spaceTurn_pole (b : Bool) : spaceTurn (pole b) = pole (!b) := by
  cases b <;> simp [spaceTurn_apply, pole]

/-- The half-turn exchanges the poles. -/
theorem halfTurn_pole (b : Bool) : halfTurn (ofSpace (pole b)) = ofSpace (pole !b) := by
  rw [halfTurn_ofSpace (by rw [sqLength_pole]; exact one_pos), spaceTurn_pole]

theorem height_pole (b : Bool) : height (ofSpace (pole b)) = side b := by
  rw [height, spacePoint_ofSpace_of_sqLength (sqLength_pole b)]
  cases b <;> simp [side, pole]

/-- **The half-turn keeps the frames at the poles.** -/
theorem mfderiv_comp_halfTurn {N : ClosedOrientedManifold 2} {g : S2 → N.carrier} {b : Bool}
    (hg : ContMDiffAt (𝓡 2) (𝓡 2) ∞ g (ofSpace (pole !b))) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ((g ∘ halfTurn) ∘ ofSpace) (pole b)
      ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2)) =
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (g ∘ ofSpace) (pole !b)
      ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :) := by
  have hp : ∀ b, 0 < sqLength (pole b) := fun b => by rw [sqLength_pole]; exact one_pos
  have he : (g ∘ halfTurn) ∘ ofSpace =ᶠ[𝓝 (pole b)] (g ∘ ofSpace) ∘ spaceTurn :=
    (isOpen_sqLength_pos.eventually_mem (hp b)).mono fun r hr => congrArg g (halfTurn_ofSpace hr)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (g ∘ ofSpace) (spaceTurn (pole b)) := by
    rw [spaceTurn_pole]
    exact (hg.comp _ (contMDiffAt_ofSpace (hp !b))).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (pole b) (f := spaceTurn) (g := g ∘ ofSpace)
    (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓡 2) hd spaceTurn.differentiableAt.mdifferentiableAt
    ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  rw [mfderiv_eq_fderiv, spaceTurn.fderiv] at h
  rw [he.mfderiv_eq]
  have e : spaceTurn ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    simp [spaceTurn_apply]
  exact h.trans ((congrArg (fun v => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (g ∘ ofSpace)
    (spaceTurn (pole b)) v) e).trans (congrArg (fun q => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2)
      (g ∘ ofSpace) q ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2)))
        (spaceTurn_pole b)))

end HalfTurn

theorem mem_polarCap_false {ε : ℝ} {u : S2} (hu : height u < ε) : u ∈ polarCap ε false := by
  show -ε < side false * height u
  simp only [side, Bool.false_eq_true, if_false]
  linarith

variable {M N P : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier} {ε : ℝ}

namespace CutPieces

open Classical in
/-- What is left of `N` after the second cut: the open lower hemispheres go to the spheres, and the
rest stays in `N`. -/
def secondRest (K : CutPieces f ε N) (sphere : ι → S2 → P.carrier) (x : N.carrier) :
    (N.sum P).carrier :=
  if h : ∃ p : ι × S2, height p.2 < 0 ∧ K.cap p.1 false p.2 = x then
    Sum.inr (sphere h.choose.1 h.choose.2)
  else Sum.inl x

variable (K : CutPieces f ε N) (sphere : ι → S2 → P.carrier)

theorem secondRest_cap (i : ι) {u : S2} (hu : height u < 0) :
    K.secondRest sphere (K.cap i false u) = Sum.inr (sphere i u) := by
  have h : ∃ p : ι × S2, height p.2 < 0 ∧ K.cap p.1 false p.2 = K.cap i false u :=
    ⟨(i, u), hu, rfl⟩
  have hε := K.width.1
  obtain ⟨h1, -, h2⟩ := K.cap_injective _ _ _ _ _
    (mem_polarCap_false (h.choose_spec.1.trans hε)) _ (mem_polarCap_false (hu.trans hε))
    h.choose_spec.2
  exact (dif_pos h).trans (by rw [h1, h2])

theorem secondRest_of_forall {x : N.carrier}
    (hx : ∀ i u, height u < 0 → K.cap i false u ≠ x) : K.secondRest sphere x = Sum.inl x :=
  dif_neg fun ⟨p, h, e⟩ => hx p.1 p.2 h e

/-- In a lower hemisphere the map is that of the spheres. -/
theorem secondRest_comp_cap_eventuallyEq (i : ι) {u : S2} (hu : height u < 0) :
    K.secondRest sphere ∘ K.cap i false =ᶠ[𝓝 u] Sum.inr ∘ sphere i := by
  filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds hu] with v hv
  exact K.secondRest_cap sphere i hv

/-- Off the closed lower hemispheres the map is the inclusion. -/
theorem secondRest_eventuallyEq {x : N.carrier}
    (hx : ∀ i u, height u ≤ 0 → K.cap i false u ≠ x) :
    K.secondRest sphere =ᶠ[𝓝 x] Sum.inl := by
  have hc : IsClosed (⋃ i, K.cap i false '' {u | height u ≤ 0}) := by
    have := K.finite_index
    refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
    refine ((isClosed_le continuous_height continuous_const).isCompact).image_of_continuousOn
      fun u (hu : height u ≤ 0) => (K.cap_oriented i false u
        (mem_polarCap_false (hu.trans_lt K.width.1))).1.continuousAt.continuousWithinAt
  have hx' : x ∉ ⋃ i, K.cap i false '' {u | height u ≤ 0} := fun h' => by
    obtain ⟨i, u, hu, e⟩ := mem_iUnion.1 h'
    exact hx i u hu e
  filter_upwards [hc.isOpen_compl.mem_nhds hx'] with y hy
  exact K.secondRest_of_forall sphere fun i u hu e => hy (mem_iUnion.2 ⟨i, u, hu.le, e⟩)

variable {sphere}

/-- In a lower hemisphere the map keeps the orientation, as that of the spheres does. -/
theorem isOrientedAt_secondRest_cap {i : ι} {u : S2} (hu : height u < 0)
    (ho : IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := P) (sphere i) u) :
    IsOrientedAt (M := N) (N := N.sum P) (K.secondRest sphere) (K.cap i false u) := by
  have hu' := mem_polarCap_false (hu.trans K.width.1)
  exact IsOrientedAt.of_comp (M := ClosedOrientedManifold.sphere 2)
    (K.isLocalDiffeomorphAt_cap hu') (K.cap_oriented i false u hu')
    (((isOrientedAt_inr (M := N) _).comp ho).congr
      (K.secondRest_comp_cap_eventuallyEq sphere i hu))

/-- The pieces of the second cut, along the rims of the lower hemispheres.  The hemispheres that
close `N` are the lower ones, turned, and those that close the spheres are their northern halves. -/
def second (ho : ∀ i u, IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := P) (sphere i) u)
    (hi : ∀ i j u v, sphere i u = sphere j v → i = j ∧ u = v)
    (hs : ∀ y, ∃ i u, sphere i u = y) :
    CutPieces (M := N) (fun i u => K.cap i false (halfTurn u)) ε (N.sum P) where
  finite_index := K.finite_index
  width := K.width
  collar_oriented i u hu := (K.cap_oriented i false (halfTurn u) (mem_polarCap_false (by
    rw [height_halfTurn]; exact (neg_le_abs _).trans_lt hu))).comp (isOrientedAt_halfTurn u)
  collar_injective i j u v hu hv h := by
    obtain ⟨h1, -, h2⟩ := K.cap_injective i j false false (halfTurn u) (mem_polarCap_false (by
      rw [height_halfTurn]; exact (neg_le_abs _).trans_lt hu)) (halfTurn v) (mem_polarCap_false (by
      rw [height_halfTurn]; exact (neg_le_abs _).trans_lt hv)) h
    exact ⟨h1, halfTurn_injective h2⟩
  rest := K.secondRest sphere
  cap i b w := if b then Sum.inl (K.cap i false (halfTurn w)) else Sum.inr (sphere i (halfTurn w))
  rest_oriented x hx := by
    by_cases h : ∃ i u, height u < 0 ∧ K.cap i false u = x
    · obtain ⟨i, u, hu, rfl⟩ := h
      exact K.isOrientedAt_secondRest_cap hu (ho i u)
    · refine (isOrientedAt_inl (N := P) x).congr (K.secondRest_eventuallyEq sphere
        fun i u hu e => ?_)
      rcases lt_or_eq_of_le hu with h0 | h0
      · exact h ⟨i, u, h0, e⟩
      · exact hx (mem_equators_iff.2 ⟨i, halfTurn u, by rw [height_halfTurn, h0, neg_zero],
          by rw [halfTurn_halfTurn, e]⟩)
  rest_injOn x _ y _ h := by
    by_cases hx : ∃ i u, height u < 0 ∧ K.cap i false u = x
    · obtain ⟨i, u, hu, rfl⟩ := hx
      by_cases hy : ∃ i u, height u < 0 ∧ K.cap i false u = y
      · obtain ⟨j, v, hv, rfl⟩ := hy
        rw [K.secondRest_cap sphere i hu, K.secondRest_cap sphere j hv] at h
        obtain ⟨rfl, rfl⟩ := hi _ _ _ _ (Sum.inr_injective h)
        rfl
      · push Not at hy
        rw [K.secondRest_cap sphere i hu, K.secondRest_of_forall sphere hy] at h
        exact (Sum.inr_ne_inl h).elim
    · push Not at hx
      by_cases hy : ∃ i u, height u < 0 ∧ K.cap i false u = y
      · obtain ⟨j, v, hv, rfl⟩ := hy
        rw [K.secondRest_of_forall sphere hx, K.secondRest_cap sphere j hv] at h
        exact (Sum.inl_ne_inr h).elim
      · push Not at hy
        rw [K.secondRest_of_forall sphere hx, K.secondRest_of_forall sphere hy] at h
        exact Sum.inl_injective h
  cap_oriented i b u hu := by
    cases b
    · exact (isOrientedAt_inr (M := N) _).comp ((ho i _).comp (isOrientedAt_halfTurn u))
    · have h : -ε < height u := by simpa [polarCap, side] using hu
      exact (isOrientedAt_inl (N := P) _).comp ((K.cap_oriented i false (halfTurn u)
        (mem_polarCap_false (by rw [height_halfTurn]; linarith))).comp (isOrientedAt_halfTurn u))
  cap_injective i j b c u hu v hv h := by
    cases b <;> cases c
    · obtain ⟨h1, h2⟩ := hi _ _ _ _ (Sum.inr_injective h)
      exact ⟨h1, rfl, halfTurn_injective h2⟩
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inl_ne_inr h).elim
    · have hu' : -ε < height u := by simpa [polarCap, side] using hu
      have hv' : -ε < height v := by simpa [polarCap, side] using hv
      obtain ⟨h1, -, h2⟩ := K.cap_injective i j false false (halfTurn u) (mem_polarCap_false
        (by rw [height_halfTurn]; linarith)) (halfTurn v) (mem_polarCap_false
        (by rw [height_halfTurn]; linarith)) (Sum.inl_injective h)
      exact ⟨h1, rfl, halfTurn_injective h2⟩
  overlap x hx i b u hu := by
    by_cases h : ∃ i u, height u < 0 ∧ K.cap i false u = x
    · obtain ⟨j, v, hv, rfl⟩ := h
      rw [K.secondRest_cap sphere j hv]
      cases b
      · refine ⟨fun e => ?_, fun ⟨h1, h2⟩ => ?_⟩
        · obtain ⟨rfl, rfl⟩ := hi _ _ _ _ (Sum.inr_injective e)
          rw [height_halfTurn] at hv
          exact ⟨by simpa [side] using hv, rfl⟩
        · have h1' : 0 < height u := by simpa [side] using h1
          obtain ⟨rfl, -, rfl⟩ := K.cap_injective j i false false v
            (mem_polarCap_false (hv.trans K.width.1)) (halfTurn u)
            (mem_polarCap_false (by rw [height_halfTurn]; linarith [K.width.1])) h2
          rfl
      · refine ⟨fun e => (Sum.inr_ne_inl e).elim, fun ⟨h1, h2⟩ => ?_⟩
        have h1' : height u < 0 := by simpa [side] using h1
        have hu' : -ε < height u := by simpa [polarCap, side] using hu
        obtain ⟨-, -, rfl⟩ := K.cap_injective j i false false v
          (mem_polarCap_false (hv.trans K.width.1)) (halfTurn u)
          (mem_polarCap_false (by rw [height_halfTurn]; linarith)) h2
        rw [height_halfTurn] at hv
        linarith
    · push Not at h
      rw [K.secondRest_of_forall sphere h]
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
        refine Or.inr ⟨i, true, halfTurn u, ?_, congrArg Sum.inl (by rw [halfTurn_halfTurn])⟩
        exact mem_polarCap_of_nonneg hε (by simpa [side] using hu)
      · push Not at h
        refine Or.inl ⟨x, fun hx => ?_, K.secondRest_of_forall sphere fun i u hu => h i u hu.le⟩
        obtain ⟨i, u, hu, e⟩ := mem_equators_iff.1 hx
        exact h i (halfTurn u) (by rw [height_halfTurn, hu, neg_zero]) e
    · obtain ⟨i, u, rfl⟩ := hs p
      rcases lt_or_ge (height u) 0 with hu | hu
      · refine Or.inl ⟨K.cap i false u, fun hx => ?_, K.secondRest_cap sphere i hu⟩
        obtain ⟨j, v, hv, e⟩ := mem_equators_iff.1 hx
        obtain ⟨-, -, h2⟩ := K.cap_injective j i false false (halfTurn v)
          (mem_polarCap_false (by rw [height_halfTurn, hv, neg_zero]; exact hε)) u
          (mem_polarCap_false (hu.trans hε)) e
        rw [← h2, height_halfTurn, hv, neg_zero] at hu
        exact lt_irrefl _ hu
      · refine Or.inr ⟨i, false, halfTurn u, mem_polarCap_false ?_,
          congrArg Sum.inr (by rw [halfTurn_halfTurn])⟩
        rw [height_halfTurn]
        linarith

end CutPieces

end FurtherTheory.FRSGluing

end
