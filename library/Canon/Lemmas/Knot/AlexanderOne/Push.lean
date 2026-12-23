/-
A surface of the 3-sphere pushed radially into the 4-ball, and the complement of the result.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenCollarInt
import Canon.Knot.Stereographic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Surfaces pushed into the 4-ball

Let `G` be a compact subset of the unit sphere of `ℝ⁴` with a subset `C` (a surface and its
boundary curve), and `d` a depth: a continuous function on `G` with values in `[0, 1)` that
vanishes exactly on `C`.  The pushed surface is the radial graph of `1 - d` over `G`; it is a
copy of `G` that meets the sphere in `C`.  Its trace, the union of the radial segments from `G`
down to the pushed surface, cuts the complement of the pushed surface into a set that is
star-shaped about the centre; a two-sided collar of `G \ C` in the sphere gives a two-sided
collar of the trace.  So the complement of the pushed surface has infinite cyclic fundamental
group, counted by the crossings of the trace.

## Main definitions

* `Knot.AlexanderOne.pushDir`: the radial projection to the sphere.
* `Knot.AlexanderOne.IsPushDepth`: depths.
* `Knot.AlexanderOne.pushedSurface`, `Knot.AlexanderOne.pushTrace`: the pushed surface and its
  trace.
* `Knot.AlexanderOne.IsSideCollar`: two-sided collars of `G \ C` in the complement of `C`.
* `Knot.AlexanderOne.pushCollar`: the collar of the trace.

## Main results

* `Knot.AlexanderOne.nonempty_homeomorph_pushedSurface`: the pushed surface is a copy of `G`.
* `Knot.AlexanderOne.exists_crossingCount_pushedSurface`: the count of crossings of the trace.
* `Knot.AlexanderOne.pathConnectedSpace_pushedSurface_compl`,
  `Knot.AlexanderOne.nonempty_mulEquiv_int_pushedSurface`: the complement is path connected with
  infinite cyclic fundamental group.
-/

open Set Metric Topology

noncomputable section

namespace Knot.AlexanderOne

/-- The radial projection of `ℝ⁴` to the unit sphere; the centre is sent to `stereoInv 0`. -/
def pushDir (p : EuclideanSpace ℝ (Fin 4)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  haveI : Decidable (p = 0) := Classical.propDecidable _
  if h : p = 0 then stereoInv 0
  else ⟨‖p‖⁻¹ • p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- Off the centre the radial projection is normalisation. -/
theorem coe_pushDir {p : EuclideanSpace ℝ (Fin 4)} (hp : p ≠ 0) :
    (pushDir p : EuclideanSpace ℝ (Fin 4)) = ‖p‖⁻¹ • p := by
  rw [pushDir, dif_neg hp]

/-- A point is its norm times its radial projection. -/
theorem norm_smul_pushDir (p : EuclideanSpace ℝ (Fin 4)) :
    ‖p‖ • (pushDir p : EuclideanSpace ℝ (Fin 4)) = p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [coe_pushDir hp, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hp), one_smul]

/-- A non-negative multiple of a unit vector has that factor as norm. -/
theorem norm_smul_sphere {r : ℝ} (hr : 0 ≤ r) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖r • (x : EuclideanSpace ℝ (Fin 4))‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr]

/-- A positive multiple of a unit vector is not the centre. -/
theorem smul_sphere_ne_zero {r : ℝ} (hr : 0 < r) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    r • (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
  have := norm_smul_sphere hr.le x
  rw [h, norm_zero] at this
  exact hr.ne this

/-- The radial projection of a positive multiple of a unit vector is that vector. -/
theorem pushDir_smul {r : ℝ} (hr : 0 < r) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    pushDir (r • (x : EuclideanSpace ℝ (Fin 4))) = x := by
  refine Subtype.ext ?_
  rw [coe_pushDir (smul_sphere_ne_zero hr x), norm_smul_sphere hr.le, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

/-- The radial projection is continuous off the centre. -/
theorem continuousOn_pushDir :
    ContinuousOn pushDir {p : EuclideanSpace ℝ (Fin 4) | p ≠ 0} := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  exact ((continuous_norm.continuousOn.inv₀ fun p hp => norm_ne_zero_iff.2 hp).smul
    continuousOn_id).congr fun p hp => coe_pushDir hp

variable {G C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}

/-- A depth for pushing `G` into the ball: continuous on `G`, zero on `C`, positive on `G \ C`
and less than one. -/
structure IsPushDepth (G C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) : Prop where
  /-- The boundary curve lies in the surface. -/
  subset : C ⊆ G
  /-- The depth is continuous on the surface. -/
  continuousOn : ContinuousOn d G
  /-- The depth vanishes on the boundary curve. -/
  eq_zero : ∀ x ∈ C, d x = 0
  /-- The depth is positive off the boundary curve. -/
  pos : ∀ x ∈ G \ C, 0 < d x
  /-- The depth is less than the radius. -/
  lt_one : ∀ x ∈ G, d x < 1

/-- A depth is non-negative on the surface. -/
theorem IsPushDepth.nonneg (h : IsPushDepth G C d) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ G) : 0 ≤ d x := by
  by_cases hC : x ∈ C
  · exact (h.eq_zero x hC).ge
  · exact (h.pos x ⟨hx, hC⟩).le

/-- The surface `G` pushed into the ball to the depth `d`: the radial graph of `1 - d`. -/
def pushedSurface (G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) :
    Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | ∃ x ∈ G, (p : EuclideanSpace ℝ (Fin 4)) = (1 - d x) • (x : EuclideanSpace ℝ (Fin 4))}

/-- The trace of the push: the radial segments from `G` down to the pushed surface. -/
def pushTrace (G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) :
    Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | ∃ x ∈ G, ∃ t, 0 ≤ t ∧ t ≤ d x ∧
    (p : EuclideanSpace ℝ (Fin 4)) = (1 - t) • (x : EuclideanSpace ℝ (Fin 4))}

/-- The pushed surface lies in its trace. -/
theorem pushedSurface_subset_pushTrace (hd : IsPushDepth G C d) :
    pushedSurface G d ⊆ pushTrace G d := fun _ ⟨x, hx, h⟩ => ⟨x, hx, d x, hd.nonneg hx, le_rfl, h⟩

/-- A point of the ball lies on the pushed surface exactly when it is not the centre, its radial
projection lies in the surface and its norm is `1` minus the depth there. -/
theorem mem_pushedSurface_iff (hd : IsPushDepth G C d)
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    p ∈ pushedSurface G d ↔ (p : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧ pushDir p ∈ G ∧
      ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 - d (pushDir p) := by
  constructor
  · rintro ⟨x, hx, h⟩
    have h1 : 0 < 1 - d x := by linarith [hd.lt_one x hx]
    rw [h, pushDir_smul h1, norm_smul_sphere h1.le]
    exact ⟨smul_sphere_ne_zero h1 x, hx, rfl⟩
  · rintro ⟨-, hG, hn⟩
    exact ⟨_, hG, by rw [← hn, norm_smul_pushDir]⟩

/-- A point of the ball lies on the trace exactly when it is not the centre, its radial
projection lies in the surface and its norm is at least `1` minus the depth there. -/
theorem mem_pushTrace_iff (hd : IsPushDepth G C d)
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    p ∈ pushTrace G d ↔ (p : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧ pushDir p ∈ G ∧
      1 - d (pushDir p) ≤ ‖(p : EuclideanSpace ℝ (Fin 4))‖ := by
  constructor
  · rintro ⟨x, hx, t, -, ht, h⟩
    have h1 : 0 < 1 - t := by linarith [hd.lt_one x hx]
    rw [h, pushDir_smul h1, norm_smul_sphere h1.le]
    exact ⟨smul_sphere_ne_zero h1 x, hx, by linarith⟩
  · rintro ⟨-, hG, hn⟩
    refine ⟨_, hG, 1 - ‖(p : EuclideanSpace ℝ (Fin 4))‖, ?_, by linarith, ?_⟩
    · linarith [mem_closedBall_zero_iff.1 p.2]
    · rw [sub_sub_cancel, norm_smul_pushDir]

/-- The map that pushes the surface into the ball. -/
def pushMap (hd : IsPushDepth G C d) (x : G) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨(1 - d x.1) • (x.1 : EuclideanSpace ℝ (Fin 4)), by
    rw [mem_closedBall_zero_iff, norm_smul_sphere (by linarith [hd.lt_one _ x.2])]
    linarith [hd.nonneg x.2]⟩

/-- The push is continuous. -/
theorem continuous_pushMap (hd : IsPushDepth G C d) : Continuous (pushMap hd) :=
  ((continuous_const.sub hd.continuousOn.domRestrict).smul
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

/-- The push is injective. -/
theorem injective_pushMap (hd : IsPushDepth G C d) : Function.Injective (pushMap hd) := by
  intro x y h
  have h1 : (1 - d x.1) • (x.1 : EuclideanSpace ℝ (Fin 4)) =
      (1 - d y.1) • (y.1 : EuclideanSpace ℝ (Fin 4)) := congrArg Subtype.val h
  have h2 := congrArg pushDir h1
  rw [pushDir_smul (by linarith [hd.lt_one _ x.2]), pushDir_smul (by linarith [hd.lt_one _ y.2])]
    at h2
  exact Subtype.ext h2

/-- The image of the push is the pushed surface. -/
theorem range_pushMap (hd : IsPushDepth G C d) : range (pushMap hd) = pushedSurface G d := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.2, rfl⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, Subtype.ext h.symm⟩

/-- The pushed surface is homeomorphic to the surface, by the push. -/
theorem nonempty_homeomorph_pushedSurface (hd : IsPushDepth G C d) (hG : IsCompact G) :
    ∃ e : G ≃ₜ pushedSurface G d, ∀ x, ((e x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = (1 - d x.1) • (x.1 : EuclideanSpace ℝ (Fin 4)) := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG
  have he := ((continuous_pushMap hd).isClosedEmbedding (injective_pushMap hd)).isEmbedding
  exact ⟨he.toHomeomorph.trans (Homeomorph.setCongr (range_pushMap hd)), fun x => rfl⟩

/-- The pushed surface is compact. -/
theorem isCompact_pushedSurface (hd : IsPushDepth G C d) (hG : IsCompact G) :
    IsCompact (pushedSurface G d) := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG
  rw [← range_pushMap hd]
  exact isCompact_range (continuous_pushMap hd)

/-- The pushed surface is closed. -/
theorem isClosed_pushedSurface (hd : IsPushDepth G C d) (hG : IsCompact G) :
    IsClosed (pushedSurface G d) :=
  (isCompact_pushedSurface hd hG).isClosed

/-- The pushed surface meets the sphere in the boundary curve. -/
theorem norm_eq_one_iff_of_mem_pushedSurface (hd : IsPushDepth G C d)
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ pushedSurface G d) :
    ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔ pushDir p ∈ C := by
  obtain ⟨-, hG, hn⟩ := (mem_pushedSurface_iff hd).1 hp
  rw [hn, sub_eq_self]
  refine ⟨fun h => ?_, hd.eq_zero _⟩
  by_contra hC
  exact (hd.pos _ ⟨hG, hC⟩).ne' h

/-- The trace is closed. -/
theorem isClosed_pushTrace (hd : IsPushDepth G C d) (hG : IsCompact G) :
    IsClosed (pushTrace G d) := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG
  have hset : IsClosed {q : G × Icc (0 : ℝ) 1 | (q.2 : ℝ) ≤ d q.1.1} :=
    isClosed_le (continuous_subtype_val.comp continuous_snd)
      (hd.continuousOn.domRestrict.comp continuous_fst)
  have hmem : ∀ q : G × Icc (0 : ℝ) 1,
      (1 - (q.2 : ℝ)) • (q.1.1 : EuclideanSpace ℝ (Fin 4)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_smul_sphere (by linarith [q.2.2.2])]
    linarith [q.2.2.1]
  let f : G × Icc (0 : ℝ) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun q => ⟨_, hmem q⟩
  have hf : Continuous f :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  have himg : pushTrace G d = f '' {q | (q.2 : ℝ) ≤ d q.1.1} := by
    ext p
    constructor
    · rintro ⟨x, hx, t, ht0, htd, h⟩
      exact ⟨(⟨x, hx⟩, ⟨t, ht0, by linarith [hd.lt_one x hx]⟩), htd, Subtype.ext h.symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1, q.1.2, q.2, q.2.2.1, hq, rfl⟩
  rw [himg]
  exact (hset.isCompact.image hf).isClosed

/-- **The ball cut along the trace is star-shaped about the centre**, so it is simply
connected. -/
theorem isSimplyConnected_compl_pushTrace (hd : IsPushDepth G C d) :
    IsSimplyConnected (pushTrace G d)ᶜ := by
  set A : Set (EuclideanSpace ℝ (Fin 4)) := Subtype.val '' (pushTrace G d)ᶜ with hA
  have h0 : (⟨0, by simp⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ (pushTrace G d)ᶜ :=
    fun h => ((mem_pushTrace_iff hd).1 h).1 rfl
  have hstar : StarConvex ℝ 0 A := by
    rw [starConvex_zero_iff]
    rintro _ ⟨p, hp, rfl⟩ a ha0 ha1
    have hle : ‖a • (p : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖(p : EuclideanSpace ℝ (Fin 4))‖ := by
      rw [norm_smul, Real.norm_of_nonneg ha0]
      exact mul_le_of_le_one_left (norm_nonneg _) ha1
    refine ⟨⟨a • (p : EuclideanSpace ℝ (Fin 4)),
      mem_closedBall_zero_iff.2 (hle.trans (mem_closedBall_zero_iff.1 p.2))⟩, fun h => ?_, rfl⟩
    obtain ⟨hne, hG, hn⟩ := (mem_pushTrace_iff hd).1 h
    have ha : 0 < a := lt_of_le_of_ne ha0 fun h => hne (by simp [← h])
    have hpne : (p : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => hne (by simp [h])
    have hdir : pushDir (a • (p : EuclideanSpace ℝ (Fin 4))) = pushDir p := by
      conv_lhs => rw [← norm_smul_pushDir (p : EuclideanSpace ℝ (Fin 4)), smul_smul]
      exact pushDir_smul (mul_pos ha (norm_pos_iff.2 hpne)) _
    simp only [hdir] at hG hn
    exact hp ((mem_pushTrace_iff hd).2 ⟨hpne, hG, hn.trans hle⟩)
  have := hstar.contractibleSpace ⟨_, ⟨⟨0, by simp⟩, h0, rfl⟩⟩
  exact (IsEmbedding.subtypeVal.isSimplyConnected_image).1
    (SimplyConnectedSpace.ofContractible A)

/-- A two-sided collar of `G \ C` in the complement of `C`: an open embedding of the product with
the line that is the inclusion at the height `0` and misses `C`. -/
structure IsSideCollar (G C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (Φ : ↥(G \ C) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  /-- The collar is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding Φ
  /-- At the height `0` the collar is the inclusion. -/
  apply_zero : ∀ b, Φ (b, 0) = b
  /-- The collar misses the boundary curve. -/
  notMem : ∀ z, Φ z ∉ C

variable {Φ : ↥(G \ C) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A collar meets the surface at the height `0` only. -/
theorem IsSideCollar.mem_iff (hΦ : IsSideCollar G C Φ) (z : ↥(G \ C) × ℝ) :
    Φ z ∈ G ↔ z.2 = 0 := by
  obtain ⟨b, s⟩ := z
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : Φ (⟨Φ (b, s), h, hΦ.notMem _⟩, 0) = Φ (b, s) := hΦ.apply_zero _
    exact (congrArg Prod.snd (hΦ.isOpenEmbedding.injective h1)).symm
  · change s = 0 at h
    rw [h, hΦ.apply_zero]
    exact b.2.1

/-- The part of the product of `G \ C` with the half line over the trace off the pushed
surface. -/
abbrev pushBase (G C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) : Type :=
  {q : ↥(G \ C) × ℝ // 0 ≤ q.2 ∧ q.2 < d q.1.1}

/-- The collar of the trace in the complement of the pushed surface: the collar of `G \ C` at
every depth. -/
def pushCollar (hd : IsPushDepth G C d) (hΦ : IsSideCollar G C Φ)
    (z : pushBase G C d × ℝ) : ↥(pushedSurface G d)ᶜ :=
  ⟨⟨(1 - z.1.1.2) • (Φ (z.1.1.1, z.2) : EuclideanSpace ℝ (Fin 4)), by
    rw [mem_closedBall_zero_iff,
      norm_smul_sphere (by linarith [z.1.2.2, hd.lt_one _ z.1.1.1.2.1])]
    linarith [z.1.2.1]⟩, fun h => by
    obtain ⟨-, hG, hn⟩ := (mem_pushedSurface_iff hd).1 h
    have h1 : 0 < 1 - z.1.1.2 := by linarith [z.1.2.2, hd.lt_one _ z.1.1.1.2.1]
    dsimp only at hG hn
    rw [pushDir_smul h1] at hG hn
    rw [norm_smul_sphere h1.le] at hn
    have hs : z.2 = 0 := (hΦ.mem_iff _).1 hG
    rw [hs, hΦ.apply_zero] at hn
    linarith [z.1.2.2]⟩

/-- The collar of the trace, read in `ℝ⁴`. -/
theorem coe_pushCollar (hd : IsPushDepth G C d) (hΦ : IsSideCollar G C Φ)
    (z : pushBase G C d × ℝ) :
    ((pushCollar hd hΦ z).1 : EuclideanSpace ℝ (Fin 4)) =
      (1 - z.1.1.2) • (Φ (z.1.1.1, z.2) : EuclideanSpace ℝ (Fin 4)) :=
  rfl

/-- The factor of the collar of the trace is positive. -/
theorem pushBase_pos (hd : IsPushDepth G C d) (q : pushBase G C d) : 0 < 1 - q.1.2 := by
  linarith [q.2.2, hd.lt_one _ q.1.1.2.1]

/-- The collar of the trace is an open embedding. -/
theorem isOpenEmbedding_pushCollar (hd : IsPushDepth G C d) (hΦ : IsSideCollar G C Φ) :
    IsOpenEmbedding (pushCollar hd hΦ) := by
  have hcont : Continuous (pushCollar hd hΦ) := by
    refine (Continuous.subtype_mk ?_ _).subtype_mk _
    refine (continuous_const.sub (continuous_snd.comp (continuous_subtype_val.comp
      continuous_fst))).smul (continuous_subtype_val.comp (hΦ.isOpenEmbedding.continuous.comp ?_))
    exact (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hdir : ∀ z, pushDir (pushCollar hd hΦ z).1 = Φ (z.1.1.1, z.2) := fun z => by
    rw [coe_pushCollar, pushDir_smul (pushBase_pos hd z.1)]
  have hnorm : ∀ z, ‖((pushCollar hd hΦ z).1 : EuclideanSpace ℝ (Fin 4))‖ = 1 - z.1.1.2 :=
    fun z => by rw [coe_pushCollar, norm_smul_sphere (pushBase_pos hd z.1).le]
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont (fun z w h => ?_) ?_
  · have h1 : Φ (z.1.1.1, z.2) = Φ (w.1.1.1, w.2) := by rw [← hdir, ← hdir, h]
    have h2 := hΦ.isOpenEmbedding.injective h1
    simp only [Prod.mk.injEq] at h2
    have h3 : z.1.1.2 = w.1.1.2 := by
      have h4 : ‖((pushCollar hd hΦ z).1 : EuclideanSpace ℝ (Fin 4))‖ =
          ‖((pushCollar hd hΦ w).1 : EuclideanSpace ℝ (Fin 4))‖ := by rw [h]
      rw [hnorm, hnorm] at h4
      linarith
    exact Prod.ext (Subtype.ext (Prod.ext h2.1 h3)) h2.2
  intro O hO
  rcases O.eq_empty_or_nonempty with rfl | ⟨z₀, -⟩
  · simp
  have : Nonempty (↥(G \ C) × ℝ) := ⟨(z₀.1.1.1, 0)⟩
  set e := hΦ.isOpenEmbedding.toOpenPartialHomeomorph with he
  -- the open set of `(G \ C) × ℝ × ℝ` that `O` comes from
  have hind : IsInducing fun z : pushBase G C d × ℝ => ((z.1.1.1, z.1.1.2), z.2) :=
    IsInducing.subtypeVal.prodMap IsInducing.id
  obtain ⟨W, hW, hWO⟩ := hind.isOpen_iff.1 hO
  set S : Set ↥(pushedSurface G d)ᶜ := {p | (p.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
    pushDir p.1 ∈ e.target} with hS
  have hne : IsOpen {p : ↥(pushedSurface G d)ᶜ | (p.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0} :=
    isOpen_ne_fun (continuous_subtype_val.comp continuous_subtype_val) continuous_const
  have hdirc : ContinuousOn (fun p : ↥(pushedSurface G d)ᶜ => pushDir p.1)
      {p | (p.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0} :=
    continuousOn_pushDir.comp (continuous_subtype_val.comp continuous_subtype_val).continuousOn
      fun p hp => hp
  have hSo : IsOpen S := hdirc.isOpen_inter_preimage hne e.open_target
  let inv : ↥(pushedSurface G d)ᶜ → (↥(G \ C) × ℝ) × ℝ := fun p =>
    (((e.symm (pushDir p.1)).1, 1 - ‖(p.1 : EuclideanSpace ℝ (Fin 4))‖),
      (e.symm (pushDir p.1)).2)
  have hsymm : ContinuousOn (fun p : ↥(pushedSurface G d)ᶜ => e.symm (pushDir p.1)) S :=
    e.continuousOn_symm.comp (hdirc.mono fun p hp => hp.1) fun p hp => hp.2
  have hinv : ContinuousOn inv S :=
    ((continuous_fst.comp_continuousOn hsymm).prodMk (continuous_const.sub
      (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))).continuousOn
      ).prodMk (continuous_snd.comp_continuousOn hsymm)
  have hD : IsOpen {w : (↥(G \ C) × ℝ) × ℝ | w.1.2 < d w.1.1.1} :=
    isOpen_lt (continuous_snd.comp continuous_fst)
      ((hd.continuousOn.comp_continuous continuous_subtype_val fun b => b.2.1).comp
        (continuous_fst.comp continuous_fst))
  have himg : pushCollar hd hΦ '' O =
      S ∩ inv ⁻¹' (W ∩ {w | w.1.2 < d w.1.1.1}) := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have ht : Φ (z.1.1.1, z.2) ∈ e.target := by simp [he]
      have hs : e.symm (pushDir (pushCollar hd hΦ z).1) = (z.1.1.1, z.2) := by
        rw [hdir]
        exact hΦ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
      refine ⟨⟨?_, by rw [hdir]; exact ht⟩, ?_⟩
      · rw [coe_pushCollar]
        exact smul_sphere_ne_zero (pushBase_pos hd z.1) _
      · have hz' : ((z.1.1.1, z.1.1.2), z.2) ∈ W := by
          rw [← hWO] at hz
          exact hz
        simp only [mem_preimage, inv, hs, hnorm, sub_sub_cancel]
        exact ⟨hz', z.1.2.2⟩
    · rintro ⟨⟨hp0, hpt⟩, hpW, hplt⟩
      simp only [inv, mem_ofPred_eq] at hpW hplt
      set w := e.symm (pushDir p.1) with hw
      have hΦw : Φ w = pushDir p.1 := by
        have := e.right_inv hpt
        rw [← hw] at this
        simpa [he] using this
      have h0 : 0 ≤ 1 - ‖(p.1 : EuclideanSpace ℝ (Fin 4))‖ := by
        linarith [mem_closedBall_zero_iff.1 p.1.2]
      refine ⟨(⟨(w.1, 1 - ‖(p.1 : EuclideanSpace ℝ (Fin 4))‖), h0, hplt⟩, w.2), ?_, ?_⟩
      · rw [← hWO]
        exact hpW
      · refine Subtype.ext (Subtype.ext ?_)
        rw [coe_pushCollar]
        dsimp only
        rw [sub_sub_cancel, hΦw, norm_smul_pushDir]
  rw [himg]
  exact hinv.isOpen_inter_preimage hSo (hW.inter hD)

/-- The complement of the trace, inside the complement of the pushed surface, is cut out by the
collar at the height `0`. -/
theorem compl_preimage_pushTrace_compl (hd : IsPushDepth G C d) (hΦ : IsSideCollar G C Φ) :
    (Subtype.val ⁻¹' (pushTrace G d)ᶜ : Set ↥(pushedSurface G d)ᶜ)ᶜ =
      pushCollar hd hΦ '' {z | z.2 = 0} := by
  ext p
  rw [preimage_compl, compl_compl, mem_preimage]
  constructor
  · rintro ⟨x, hx, t, ht0, htd, h⟩
    have hlt : t < d x := lt_of_le_of_ne htd fun e => p.2 ⟨x, hx, by rw [h, e]⟩
    have hC : x ∉ C := fun hC => by linarith [hd.eq_zero x hC]
    refine ⟨(⟨(⟨x, hx, hC⟩, t), ht0, hlt⟩, 0), rfl, Subtype.ext (Subtype.ext ?_)⟩
    rw [coe_pushCollar, h]
    dsimp only
    rw [hΦ.apply_zero]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.1.1.1, z.1.1.1.2.1, z.1.1.2, z.1.2.1, z.1.2.2.le, ?_⟩
    rw [coe_pushCollar, (hz : z.2 = 0), hΦ.apply_zero]

/-- The base of the collar of the trace is path connected. -/
theorem pathConnectedSpace_pushBase (hd : IsPushDepth G C d) (hc : IsPathConnected (G \ C)) :
    PathConnectedSpace (pushBase G C d) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hc
  have : PathConnectedSpace (Ico (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Ico 0 1).isPathConnected ⟨0, by simp⟩)
  have hmem : ∀ q : ↥(G \ C) × Ico (0 : ℝ) 1,
      0 ≤ (q.2 : ℝ) * d q.1.1 ∧ (q.2 : ℝ) * d q.1.1 < d q.1.1 := fun q =>
    ⟨mul_nonneg q.2.2.1 (hd.pos _ q.1.2).le,
      mul_lt_of_lt_one_left (hd.pos _ q.1.2) q.2.2.2⟩
  refine Function.Surjective.pathConnectedSpace
    (f := fun q : ↥(G \ C) × Ico (0 : ℝ) 1 =>
      (⟨(q.1, (q.2 : ℝ) * d q.1.1), hmem q⟩ : pushBase G C d)) ?_ ?_
  · rintro ⟨⟨b, t⟩, h0, hlt⟩
    have hpos := hd.pos _ b.2
    exact ⟨(b, ⟨t / d b.1, div_nonneg h0 hpos.le, (div_lt_one hpos).2 hlt⟩),
      Subtype.ext (Prod.ext rfl (div_mul_cancel₀ t hpos.ne'))⟩
  · exact (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).mul
      ((hd.continuousOn.comp_continuous continuous_subtype_val fun b => b.2.1).comp
        continuous_fst))).subtype_mk _

/-- The ball cut along the trace is simply connected, inside the complement of the pushed
surface. -/
theorem isSimplyConnected_preimage_pushTrace_compl (hd : IsPushDepth G C d) :
    IsSimplyConnected (Subtype.val ⁻¹' (pushTrace G d)ᶜ : Set ↥(pushedSurface G d)ᶜ) := by
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, image_preimage_eq_of_subset]
  · exact isSimplyConnected_compl_pushTrace hd
  · rw [Subtype.range_coe_subtype]
    exact fun p hp h => hp (pushedSurface_subset_pushTrace hd h)

/-- **The count of crossings of the trace.**  If `G` is compact, `G \ C` is path connected and
has a collar, there is a multiplicative homotopy invariant function on the paths of the
complement of the pushed surface with values in `ℤ` that vanishes on the paths that avoid the
trace and is `1` on the paths that cross the trace along the collar from the height `1` to the
height `-1`; a loop on which it vanishes is null homotopic, and at every point it takes every
value on some loop. -/
theorem exists_crossingCount_pushedSurface (hd : IsPushDepth G C d) (hΦ : IsSideCollar G C Φ)
    (hG : IsCompact G) (hc : IsPathConnected (G \ C)) :
    ∃ Θ : ∀ a b : ↥(pushedSurface G d)ᶜ, Path a b → Multiplicative ℤ,
      (∀ {a b c} (p : Path a b) (q : Path b c), Θ _ _ (p.trans q) = Θ _ _ p * Θ _ _ q) ∧
      (∀ {a b} (p q : Path a b), p.Homotopic q → Θ _ _ p = Θ _ _ q) ∧
      (∀ {a b} (p : Path a b), (∀ t, (p t).1 ∉ pushTrace G d) → Θ _ _ p = 1) ∧
      (∀ b, Θ _ _ ((VanKampen.vertPath b 1 (-1)).map
        (isOpenEmbedding_pushCollar hd hΦ).continuous) = Multiplicative.ofAdd (1 : ℤ)) ∧
      (∀ x (l : Path x x), Θ _ _ l = 1 → l.Homotopic (Path.refl x)) ∧
      ∀ x (n : Multiplicative ℤ), ∃ l : Path x x, Θ _ _ l = n :=
  have := pathConnectedSpace_pushBase hd hc
  VanKampen.exists_crossingCount (isOpenEmbedding_pushCollar hd hΦ)
    ((isClosed_pushTrace hd hG).isOpen_compl.preimage continuous_subtype_val)
    (compl_preimage_pushTrace_compl hd hΦ) (isSimplyConnected_preimage_pushTrace_compl hd)

/-- The complement of the pushed surface is path connected. -/
theorem pathConnectedSpace_pushedSurface_compl (hd : IsPushDepth G C d)
    (hΦ : IsSideCollar G C Φ) : PathConnectedSpace ↥(pushedSurface G d)ᶜ :=
  VanKampen.pathConnectedSpace_of_cut (isOpenEmbedding_pushCollar hd hΦ)
    (compl_preimage_pushTrace_compl hd hΦ)
    (isSimplyConnected_preimage_pushTrace_compl hd).isPathConnected

/-- **The complement of the pushed surface has infinite cyclic fundamental group.** -/
theorem nonempty_mulEquiv_int_pushedSurface (hd : IsPushDepth G C d) (hΦ : IsSideCollar G C Φ)
    (hG : IsCompact G) (hc : IsPathConnected (G \ C)) (x : ↥(pushedSurface G d)ᶜ) :
    Nonempty (FundamentalGroup ↥(pushedSurface G d)ᶜ x ≃* Multiplicative ℤ) :=
  have := pathConnectedSpace_pushBase hd hc
  VanKampen.nonempty_mulEquiv_int_of_collar (isOpenEmbedding_pushCollar hd hΦ)
    ((isClosed_pushTrace hd hG).isOpen_compl.preimage continuous_subtype_val)
    (compl_preimage_pushTrace_compl hd hΦ) (isSimplyConnected_preimage_pushTrace_compl hd) x

end Knot.AlexanderOne
