/-
Discs on the faces of thin tori become tubes of the surface through the rims.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Knot.AlexanderOne.Rim
import Canon.Lemmas.Surface.TypeCircle

/-!
# Tubes from discs in the exterior of thin tori

Let `ρ i` be rims for an open set `U` of the open ball of `ℝ⁴`, which is the open ball off a
surface `F`, and let `e i` be discs with trivialised normal planes in the exterior of the thin
tori, with disjoint ranges, which over the circle are the faces `‖z‖ = 3/4` of the rims up to a
squeeze `r i` of the fibres that keeps the axis `t = 0`.  Continued through the thin tori, they
are tubes of `F`; if the meridians of the discs are null-homotopic in the exterior off all core
discs, those of the tubes are null-homotopic off `F` and all their core discs.

## Main definitions

* `Knot.AlexanderOne.Rim.tubeMap`: the continued disc.

## Main results

* `Knot.AlexanderOne.Rim.exists_tubes`: the tubes.
-/

open Set Metric Topology TopManifold.Compression

noncomputable section

namespace Knot.AlexanderOne.Rim

/-- Two numbers as a point of the plane. -/
def pairVec (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[v.1, v.2]

/-- Pairing is injective. -/
theorem injective_pairVec : Function.Injective pairVec := fun v w h => by
  have h0 : pairVec v 0 = pairVec w 0 := by rw [h]
  have h1 : pairVec v 1 = pairVec w 1 := by rw [h]
  exact Prod.ext (by simpa [pairVec] using h0) (by simpa [pairVec] using h1)

/-- Pairing is continuous. -/
theorem continuous_pairVec : Continuous pairVec := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Pairing keeps the origin. -/
theorem pairVec_zero : pairVec ((0 : ℝ), (0 : ℝ)) = 0 := by
  ext k
  fin_cases k <;> simp [pairVec]

/-- The radius in the rim of the radius `a` in a tube: the identity up to `1`, then slower, so
that `2` goes to `5/4`. -/
def bendRadius (a : ℝ) : ℝ := min a (3 / 4 + a / 4)

/-- The radius is strictly increasing. -/
theorem strictMono_bendRadius : StrictMono bendRadius := fun a b h =>
  min_lt_min h (by linarith)

/-- The disc coordinates of a point of a tube inside radius `3/4`. -/
def innerPoint (q : Coords) :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) :=
  (⟨(max (3 / 4) ‖q.1‖)⁻¹ • q.1, by
    have h : (0 : ℝ) < max (3 / 4) ‖q.1‖ := lt_max_of_lt_left (by norm_num)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h.le),
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩, pairVec q.2)

/-- The rim coordinates of a point of a tube outside radius `3/4`. -/
def outerPoint (r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (q : Coords) : Coords :=
  ((bendRadius ‖q.1‖ / ‖q.1‖) • q.1, r (pairVec q.2) 0, r (pairVec q.2) 1)

/-- The disc coordinates are continuous. -/
theorem continuous_innerPoint : Continuous innerPoint :=
  ((((continuous_const.max (continuous_norm.comp continuous_fst)).inv₀
    fun q => (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 3 / 4)).ne').smul
      continuous_fst).subtype_mk
      _).prodMk (continuous_pairVec.comp continuous_snd)

/-- The rim coordinates of a point outside radius `3/4` lie in the thin torus or on its face. -/
theorem outerPoint_spec {r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hr : ∀ v, ‖r v‖ < 1) {q : Coords} (hq : q ∈ tubeDomain) (ha : 3 / 4 ≤ ‖q.1‖) :
    outerPoint r q ∈ rimDomain ∧ ‖(outerPoint r q).1‖ = bendRadius ‖q.1‖ ∧
      (3 / 4 < ‖q.1‖ → outerPoint r q ∈ thinTorus) := by
  have h2 : ‖q.1‖ < 2 := mem_tubeDomain_iff.1 hq
  have hb : 3 / 4 ≤ bendRadius ‖q.1‖ ∧ bendRadius ‖q.1‖ < 5 / 4 :=
    ⟨le_min ha (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hn : ‖(outerPoint r q).1‖ = bendRadius ‖q.1‖ := by
    show ‖(bendRadius ‖q.1‖ / ‖q.1‖) • q.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)),
      div_mul_cancel₀ _ (by linarith : ‖q.1‖ ≠ 0)]
  have hdom : outerPoint r q ∈ rimDomain := by
    show ‖(outerPoint r q).1‖ ∈ Ioo (1 / 2 : ℝ) 2
    rw [hn]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hdom, hn, fun hlt => ⟨hdom, ?_⟩⟩
  have hgt : 3 / 4 < bendRadius ‖q.1‖ := lt_min hlt (by linarith)
  have hv : (outerPoint r q).2.1 ^ 2 + (outerPoint r q).2.2 ^ 2 < 1 := by
    have h := hr (pairVec q.2)
    have h' : ‖r (pairVec q.2)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (r (pairVec q.2))]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h'
  rw [rimFun, hn, expNegInvGlue.zero_of_nonpos (by linarith), add_zero, sub_neg]
  nlinarith

/-- An injective continuous map of the tube domain into the open ball is a tube-shaped partial
homeomorphism into the closed ball. -/
theorem exists_openPartialHomeomorph_tube {f : Coords → EuclideanSpace ℝ (Fin 4)}
    (hc : ContinuousOn f tubeDomain) (hi : InjOn f tubeDomain)
    (hb : ∀ q ∈ tubeDomain, ‖f q‖ < 1) :
    ∃ e : OpenPartialHomeomorph Coords (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      e.source = tubeDomain ∧ e.target = Subtype.val ⁻¹' (f '' tubeDomain) ∧
      ∀ q ∈ tubeDomain, (e q : EuclideanSpace ℝ (Fin 4)) = f q := by
  classical
  let g : Coords → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun q =>
    if h : q ∈ tubeDomain then ⟨f q, mem_closedBall_zero_iff.2 (hb q h).le⟩
    else ⟨0, mem_closedBall_self zero_le_one⟩
  have hg : ∀ {q : Coords}, q ∈ tubeDomain → (g q : EuclideanSpace ℝ (Fin 4)) = f q :=
    fun {q} h => by simp only [g, dif_pos h]
  have hgi : InjOn g tubeDomain := fun q hq q' hq' h => hi hq hq' (by rw [← hg hq, ← hg hq', h])
  have hgc : ContinuousOn g tubeDomain := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact hc.congr fun q hq => hg hq
  have himg : ∀ W ⊆ tubeDomain, g '' W = Subtype.val ⁻¹' (f '' W) := fun W hWD => by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (hg (hWD hq)).symm⟩
    · rintro ⟨q, hq, hqy⟩
      exact ⟨q, hq, Subtype.ext ((hg (hWD hq)).trans hqy)⟩
  have hgo : IsOpenMap (tubeDomain.domRestrict g) := fun O hO => by
    have hO' : IsOpen (Subtype.val '' O : Set Coords) :=
      isOpen_tubeDomain.isOpenMap_subtype_val O hO
    have hsub : (Subtype.val '' O : Set Coords) ⊆ tubeDomain := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have h : IsOpen (g '' (Subtype.val '' O)) := by
      rw [himg _ hsub]
      refine (Brouwer.isOpen_image_of_injOn_of_finrank_eq ?_ hO' (hc.mono hsub)
        (hi.mono hsub)).preimage continuous_subtype_val
      simp [Module.finrank_prod]
    rwa [image_image] at h
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hgi.toPartialEquiv g tubeDomain) hgc hgo
    isOpen_tubeDomain, rfl, himg _ subset_rfl, fun q hq => hg hq⟩

variable {ι : Type*} {U : Set (EuclideanSpace ℝ (Fin 4))}
  {ρ : ι → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}

open Classical in
/-- The disc `e i`, continued through the thin torus. -/
def tubeMap (e : ι → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) →
      exterior U ρ)
    (r : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (i : ι) (q : Coords) :
    EuclideanSpace ℝ (Fin 4) :=
  if ‖q.1‖ ≤ 3 / 4 then e i (innerPoint q) else ρ i (outerPoint (r i) q)

variable (hρ : ∀ i, IsRim (ρ i) U)
  (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)
  {e : ι → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) →
    exterior U ρ}
  {r : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  (hr : ∀ i v, ‖r i v‖ < 1)

/-- Inside radius `3/4` the tube is the disc. -/
theorem tubeMap_inner (i : ι) {q : Coords} (h : ‖q.1‖ ≤ 3 / 4) :
    tubeMap e r i q = e i (innerPoint q) := if_pos h

/-- Outside radius `3/4` the tube is the rim. -/
theorem tubeMap_outer (i : ι) {q : Coords} (h : ¬ ‖q.1‖ ≤ 3 / 4) :
    tubeMap e r i q = ρ i (outerPoint (r i) q) := if_neg h

include hρ hd hr in
/-- Outside radius `3/4` a tube runs in its thin torus, off the exterior. -/
theorem tubeMap_outer_spec (i : ι) {q : Coords} (hq : q ∈ tubeDomain) (h : ¬ ‖q.1‖ ≤ 3 / 4) :
    tubeMap e r i q ∈ (ρ i).target ∧ tubeMap e r i q ∉ exterior U ρ := by
  obtain ⟨h1, -, h3⟩ := outerPoint_spec (hr i) hq (le_of_not_ge h)
  rw [tubeMap_outer i h]
  exact ⟨map_mem_target hρ h1,
    fun hE => ((mem_exterior_iff hρ hd).1 hE).2 i ⟨_, h3 (not_le.1 h), rfl⟩⟩

include hρ hr in
/-- The tubes meet the complement of `U` in the annulus only. -/
theorem tubeMap_mem_iff (hraxis : ∀ i v, r i v 1 = 0 ↔ v 1 = 0) (i : ι) {q : Coords}
    (hq : q ∈ tubeDomain) : tubeMap e r i q ∈ U ↔ q ∉ modelAnnulus := by
  by_cases h : ‖q.1‖ ≤ 3 / 4
  · rw [tubeMap_inner i h]
    exact iff_of_true (e i _).2.1 fun hA => by linarith [hA.1]
  · obtain ⟨h1, h2, -⟩ := outerPoint_spec (hr i) hq (le_of_not_ge h)
    rw [tubeMap_outer i h, (hρ i).mem_iff _ h1, not_iff_not]
    show ‖(outerPoint (r i) q).1‖ = 1 ∧ r i (pairVec q.2) 1 = 0 ↔ _
    rw [h2, hraxis]
    have h1' : bendRadius 1 = 1 := by norm_num [bendRadius]
    exact and_congr ⟨fun hb => strictMono_bendRadius.injective (hb.trans h1'.symm),
      fun hb => by rw [hb, h1']⟩ (by simp [pairVec])

include hρ hd hr in
/-- The tubes are injective and disjoint. -/
theorem tubeMap_inj (hei : ∀ i, Function.Injective (e i))
    (hed : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hri : ∀ i, Function.Injective (r i)) {i j : ι} {q q' : Coords} (hq : q ∈ tubeDomain)
    (hq' : q' ∈ tubeDomain) (h : tubeMap e r i q = tubeMap e r j q') : i = j ∧ q = q' := by
  by_cases ha : ‖q.1‖ ≤ 3 / 4 <;> by_cases ha' : ‖q'.1‖ ≤ 3 / 4
  · rw [tubeMap_inner i ha, tubeMap_inner j ha'] at h
    have h' := Subtype.ext h
    obtain rfl : i = j := by_contra fun hne =>
      disjoint_left.1 (hed hne) (mem_range_self _) ⟨_, h'.symm⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hei i h')
    refine ⟨rfl, Prod.ext ?_ (injective_pairVec h2)⟩
    have h1' : (max (3 / 4) ‖q.1‖)⁻¹ • q.1 = (max (3 / 4) ‖q'.1‖)⁻¹ • q'.1 :=
      congrArg Subtype.val h1
    rw [max_eq_left ha, max_eq_left ha'] at h1'
    exact smul_right_injective _ (by norm_num) h1'
  · exact absurd (h ▸ (tubeMap_inner i ha).symm ▸ (e i (innerPoint q)).2)
      (tubeMap_outer_spec hρ hd hr j hq' ha').2
  · exact absurd (h.symm ▸ (tubeMap_inner j ha').symm ▸ (e j (innerPoint q')).2)
      (tubeMap_outer_spec hρ hd hr i hq ha).2
  · obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (hd hne)
      (tubeMap_outer_spec hρ hd hr i hq ha).1 (h ▸ (tubeMap_outer_spec hρ hd hr j hq' ha').1)
    obtain ⟨h1, h2, -⟩ := outerPoint_spec (hr i) hq (le_of_not_ge ha)
    obtain ⟨h1', h2', -⟩ := outerPoint_spec (hr i) hq' (le_of_not_ge ha')
    rw [tubeMap_outer i ha, tubeMap_outer i ha'] at h
    have h' := (ρ i).injOn ((hρ i).source_eq.symm ▸ h1) ((hρ i).source_eq.symm ▸ h1') h
    have hn : ‖q.1‖ = ‖q'.1‖ := strictMono_bendRadius.injective (by rw [← h2, ← h2', h'])
    refine ⟨rfl, Prod.ext ?_ (injective_pairVec (hri i ?_))⟩
    · have hz : (bendRadius ‖q.1‖ / ‖q.1‖) • q.1 = (bendRadius ‖q'.1‖ / ‖q'.1‖) • q'.1 :=
        congrArg Prod.fst h'
      rw [← hn] at hz
      have h34 : 3 / 4 < ‖q.1‖ := not_le.1 ha
      exact smul_right_injective _
        (div_pos (lt_min (by linarith) (by linarith)) (by linarith)).ne' hz
    · ext k
      fin_cases k
      · exact congrArg (fun p : Coords => p.2.1) h'
      · exact congrArg (fun p : Coords => p.2.2) h'

include hρ hr in
/-- The tubes are continuous. -/
theorem continuousOn_tubeMap (i : ι) (hec : Continuous (e i)) (hrc : Continuous (r i))
    (hface : ∀ p, ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 → (e i p : EuclideanSpace ℝ (Fin 4)) =
      ρ i ((3 / 4 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 2)), r i p.2 0, r i p.2 1)) :
    ContinuousOn (tubeMap e r i) tubeDomain := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hn : Continuous fun q : tubeDomain => ‖(q : Coords).1‖ :=
    continuous_norm.comp (continuous_fst.comp continuous_subtype_val)
  refine continuous_if_le hn continuous_const (continuous_subtype_val.comp (hec.comp
    (continuous_innerPoint.comp continuous_subtype_val))).continuousOn ?_ ?_
  · have hv : Continuous fun q : tubeDomain => r i (pairVec (q : Coords).2) :=
      hrc.comp (continuous_pairVec.comp (continuous_snd.comp continuous_subtype_val))
    have hz : Continuous fun q : tubeDomain => (q : Coords).1 :=
      continuous_fst.comp continuous_subtype_val
    have hb : Continuous fun q : tubeDomain => bendRadius ‖(q : Coords).1‖ := by
      unfold bendRadius
      fun_prop
    refine ((ρ i).continuousOn.comp ?_ fun q hq => ?_)
    · refine ((hb.continuousOn.div hn.continuousOn fun q hq => ?_).smul hz.continuousOn).prodMk
        (((PiLp.continuous_apply 2 _ 0).comp hv).prodMk
          ((PiLp.continuous_apply 2 _ 1).comp hv)).continuousOn
      exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hq).ne'
    · rw [(hρ i).source_eq]
      exact (outerPoint_spec (hr i) q.2 hq).1
  · intro q hq
    have hq0 : (q : Coords).1 ≠ 0 := fun h => by
      rw [h, norm_zero] at hq
      norm_num at hq
    have hθ : ‖((innerPoint (q : Coords)).1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      show ‖(max (3 / 4) ‖(q : Coords).1‖)⁻¹ • (q : Coords).1‖ = 1
      rw [hq, max_self, norm_smul, hq]
      norm_num
    refine (hface _ hθ).trans (congrArg (ρ i) (Prod.ext ?_ rfl))
    show (3 / 4 : ℝ) • ((max (3 / 4) ‖(q : Coords).1‖)⁻¹ • (q : Coords).1) =
      (bendRadius ‖(q : Coords).1‖ / ‖(q : Coords).1‖) • (q : Coords).1
    rw [smul_smul, hq]
    norm_num [bendRadius]

/-- The core circle of a tube is that of the rim. -/
theorem tubeMap_circle (hr0 : ∀ i, r i 0 = 0) (i : ι) {q : Coords}
    (hq : q ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))) :
    q ∈ tubeDomain ∧ tubeMap e r i q = ρ i q := by
  obtain ⟨z, s, t⟩ := q
  obtain ⟨hz, hs, ht⟩ := hq
  obtain rfl : s = 0 := hs
  obtain rfl : t = 0 := ht
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  refine ⟨mem_tubeDomain_iff.2 (show ‖z‖ < 2 by linarith), ?_⟩
  rw [tubeMap_outer i (q := ((z, 0, 0) : Coords)) (show ¬ ‖z‖ ≤ 3 / 4 by linarith)]
  simp only [outerPoint, pairVec_zero, hr0, hz1]
  norm_num [bendRadius]

include hρ hd hr in
/-- A point of the exterior on the core disc of a tube is on the core of the disc. -/
theorem exists_core_eq (k : ι) {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 1)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ exterior U ρ)
    (h : tubeMap e r k (z, 0, 0) = y) :
    ∃ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (e k (x, 0) : EuclideanSpace ℝ (Fin 4)) = y := by
  by_cases ha : ‖z‖ ≤ 3 / 4
  · refine ⟨(innerPoint (z, 0, 0)).1, ?_⟩
    rw [← h, tubeMap_inner k (q := ((z, 0, 0) : Coords)) ha,
      show innerPoint (z, 0, 0) = ((innerPoint (z, 0, 0)).1, 0) from Prod.ext rfl pairVec_zero]
  · have hD : ((z, 0, 0) : Coords) ∈ tubeDomain :=
      mem_tubeDomain_iff.2 (show ‖z‖ < 2 by linarith)
    have := (tubeMap_outer_spec (e := e) hρ hd hr k hD ha).2
    rw [h] at this
    exact absurd hy this

include hρ hd hr in
/-- The meridian of a disc, seen off the surface and all tube cores. -/
theorem exists_meridian {F : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : U ⊆ ball 0 1)
    (hUF : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖(p : EuclideanSpace ℝ (Fin 4))‖ < 1 → ((p : EuclideanSpace ℝ (Fin 4)) ∈ U ↔ p ∉ F))
    {e' : ι → OpenPartialHomeomorph Coords (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hval : ∀ k, ∀ q ∈ tubeDomain, (e' k q : EuclideanSpace ℝ (Fin 4)) = tubeMap e r k q) (i : ι)
    (m : C(Circle, ↥(exterior U ρ \
        ⋃ j, range fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
          (e j (x, 0) : EuclideanSpace ℝ (Fin 4)))))
    (hmz : ∀ z : Circle, (m z : EuclideanSpace ℝ (Fin 4)) =
      e i (⟨0, mem_closedBall_self zero_le_one⟩, Surface.circlePlane z))
    (hmn : m.Nullhomotopic) :
    ∃ m' : C(Circle,
        ((F ∪ ⋃ j, e' j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ :
          Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))),
      (∀ z : Circle, (m' z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        e' i (0, (z : ℂ).re, (z : ℂ).im)) ∧ m'.Nullhomotopic := by
  let S : Set (EuclideanSpace ℝ (Fin 4)) := exterior U ρ \
    ⋃ j, range fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      (e j (x, 0) : EuclideanSpace ℝ (Fin 4))
  have hn : ∀ y : S, ‖(y : EuclideanSpace ℝ (Fin 4))‖ < 1 :=
    fun y => mem_ball_zero_iff.1 (hU y.2.1.1)
  let g : S → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun y => ⟨y, mem_closedBall_zero_iff.2 (hn y).le⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have hoff : ∀ y, g y ∈
      (F ∪ ⋃ j, e' j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ := by
    intro y hy
    rcases hy with hy | hy
    · exact (hUF (g y) (hn y)).1 y.2.1.1 hy
    · obtain ⟨k, ⟨z, s, t⟩, ⟨hz, hs, ht⟩, hk⟩ := mem_iUnion.1 hy
      obtain rfl : s = 0 := hs
      obtain rfl : t = 0 := ht
      have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      have hD : ((z, 0, 0) : Coords) ∈ tubeDomain :=
        mem_tubeDomain_iff.2 (show ‖z‖ < 2 by linarith)
      obtain ⟨x, hx⟩ := exists_core_eq hρ hd hr k hz' y.2.1
        ((hval k _ hD).symm.trans (congrArg Subtype.val hk))
      exact y.2.2 (mem_iUnion.2 ⟨k, x, hx⟩)
  let j : C(S, _) := ⟨fun y => (⟨g y, hoff y⟩ :
    ↥(F ∪ ⋃ j, e' j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ), hg.subtype_mk _⟩
  refine ⟨j.comp m, fun z => Subtype.ext ?_, hmn.comp_right j⟩
  have hD : ((0, (z : ℂ).re, (z : ℂ).im) : Coords) ∈ tubeDomain :=
    mem_tubeDomain_iff.2 (by simp)
  rw [hval i _ hD, tubeMap_inner i (q := ((0, (z : ℂ).re, (z : ℂ).im) : Coords)) (by norm_num)]
  show (m z : EuclideanSpace ℝ (Fin 4)) = _
  rw [hmz]
  congr 2
  exact Prod.ext (Subtype.ext (by simp [innerPoint])) rfl

include hρ hd hr in
/-- **Discs on the faces give tubes.**  Discs in the exterior that over the circle are the faces
of the rims continue through the thin tori to disjoint tubes of the surface with the rims' core
circles, and null-homotopic meridians stay null-homotopic. -/
theorem exists_tubes {F : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hball : ∀ i, (ρ i).target ⊆ ball 0 1) (hU : U ⊆ ball 0 1)
    (hUF : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖(p : EuclideanSpace ℝ (Fin 4))‖ < 1 → ((p : EuclideanSpace ℝ (Fin 4)) ∈ U ↔ p ∉ F))
    (hec : ∀ i, Continuous (e i)) (hei : ∀ i, Function.Injective (e i))
    (hed : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hrc : ∀ i, Continuous (r i)) (hri : ∀ i, Function.Injective (r i))
    (hr0 : ∀ i, r i 0 = 0) (hraxis : ∀ i v, r i v 1 = 0 ↔ v 1 = 0)
    (hface : ∀ i p, ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 → (e i p : EuclideanSpace ℝ (Fin 4)) =
      ρ i ((3 / 4 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 2)), r i p.2 0, r i p.2 1))
    (hm : ∀ i, ∃ m : C(Circle, ↥(exterior U ρ \
        ⋃ j, range fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
          (e j (x, 0) : EuclideanSpace ℝ (Fin 4)))),
      (∀ z : Circle, (m z : EuclideanSpace ℝ (Fin 4)) =
        e i (⟨0, mem_closedBall_self zero_le_one⟩, Surface.circlePlane z)) ∧ m.Nullhomotopic) :
    ∃ e' : ι → OpenPartialHomeomorph Coords (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i, IsTube (e' i) F) ∧ (Pairwise fun i j => Disjoint (e' i).target (e' j).target) ∧
      (∀ i, Subtype.val '' (e' i '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
          (({0} : Set ℝ) ×ˢ ({0} : Set ℝ)))) =
        ρ i '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ)))) ∧
      ∀ i, ∃ m : C(Circle,
          ((F ∪ ⋃ j, e' j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ :
            Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))),
        (∀ z : Circle, (m z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          e' i (0, (z : ℂ).re, (z : ℂ).im)) ∧ m.Nullhomotopic := by
  have hU' : ∀ y ∈ exterior U ρ, ‖y‖ < 1 := fun y hy => mem_ball_zero_iff.1 (hU hy.1)
  have hball' : ∀ i, ∀ q ∈ tubeDomain, ‖tubeMap e r i q‖ < 1 := fun i q hq => by
    by_cases h : ‖q.1‖ ≤ 3 / 4
    · rw [tubeMap_inner i h]
      exact hU' _ (e i _).2
    · exact mem_ball_zero_iff.1 (hball i (tubeMap_outer_spec hρ hd hr i hq h).1)
  choose e' hsrc htgt hval using fun i => exists_openPartialHomeomorph_tube
    (continuousOn_tubeMap hρ hr i (hec i) (hrc i) (hface i))
    (fun q hq q' hq' h => (tubeMap_inj hρ hd hr hei hed hri hq hq' h).2) (hball' i)
  refine ⟨e', fun i => ⟨hsrc i, fun q hq => ?_⟩, fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← not_iff_not, ← hUF _ (by rw [hval i q hq]; exact hball' i q hq), hval i q hq,
      tubeMap_mem_iff hρ hr hraxis i hq]
  · show Disjoint (e' i).target (e' j).target
    rw [htgt, htgt]
    refine disjoint_left.2 ?_
    rintro y ⟨q, hq, hqy⟩ ⟨q', hq', hqy'⟩
    exact hij (tubeMap_inj hρ hd hr hei hed hri hq hq' (hqy.trans hqy'.symm)).1
  · rw [image_image]
    exact image_congr fun q hq =>
      (hval i q (tubeMap_circle (e := e) hr0 i hq).1).trans (tubeMap_circle (e := e) hr0 i hq).2
  · obtain ⟨m, hmz, hmn⟩ := hm i
    exact exists_meridian hρ hd hr hU hUF hval i m hmz hmn

end Knot.AlexanderOne.Rim
