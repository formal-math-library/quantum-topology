import Canon.Lemmas.Analysis.OneSidedInverse
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Basic

/-!
# Projections to walls with two sides

Near a wall with two sides a space over the parameters has coordinates that are smooth on either
side.  They are glued, chart by chart, to a projection to the wall and a height.  With these, the
coordinates of a point are those of its projection and the height; so all changes of coordinates are
smooth across the wall.

## Main definitions

* `HigherFusion.IsTwoSidedAtlas`: the conditions on the coordinates.
* `HigherFusion.IsProjectionAt`: a projection to the wall with a height.
* `HigherFusion.straighten`: the new coordinates.

## Main results

* `HigherFusion.IsTwoSidedAtlas.isProjectionAt`: projections from coordinates.
* `HigherFusion.IsTwoSidedAtlas.exists_straighten_inverse`: the new coordinates have an inverse.
* `HigherFusion.IsTwoSidedAtlas.contDiffWithinAt_straighten`: they are smooth functions of each
  other.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

/-- A class of maps from subsets of the spaces `ℝ^k` to a space. -/
abbrev MapClass (T : Type) : Type := ∀ k : ℕ, Set (Set (Fin k → ℝ) × ((Fin k → ℝ) → T))

variable {T ι F F' : Type} [TopologicalSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {D : MapClass T} {P : ParameterSpace}

namespace MapClass

/-- Near the point `y` the composites of `f` with the maps of the class are smooth. -/
def IsSmoothNear (D : MapClass T) (f : T → F) (y : T) : Prop :=
  ∀ᶠ z in 𝓝 y, ∀ k, ∀ c ∈ D k, ∀ v ∈ c.1, c.2 v = z →
    ContDiffWithinAt ℝ ∞ (fun w => f (c.2 w)) c.1 v

variable {f g : T → F} {f' : T → F'} {y : T}

/-- A function that is smooth near a point is smooth near the points near it. -/
theorem IsSmoothNear.eventually (h : D.IsSmoothNear f y) : ∀ᶠ z in 𝓝 y, D.IsSmoothNear f z :=
  eventually_eventually_nhds.2 h

/-- Smoothness near a point depends only on the function near it. -/
theorem IsSmoothNear.congr (h : D.IsSmoothNear f y) (hD : ∀ k, ∀ c ∈ D k, ContinuousOn c.2 c.1)
    (hfg : f =ᶠ[𝓝 y] g) : D.IsSmoothNear g y := by
  filter_upwards [h, eventually_eventually_nhds.2 hfg] with z hz hz' k c hc v hv hcv
  subst hcv
  exact (hz k c hc v hv rfl).congr_of_eventuallyEq
    (((hD k c hc v hv).eventually hz').mono fun w hw => hw.symm) hz'.self_of_nhds.symm

/-- Pairs of smooth functions are smooth. -/
theorem IsSmoothNear.prodMk (h : D.IsSmoothNear f y) (h' : D.IsSmoothNear f' y) :
    D.IsSmoothNear (fun z => (f z, f' z)) y := by
  filter_upwards [h, h'] with z hz hz' k c hc v hv hcv
  exact (hz k c hc v hv hcv).prodMk (hz' k c hc v hv hcv)

/-- Smooth functions of smooth functions are smooth. -/
theorem IsSmoothNear.comp (h : D.IsSmoothNear f y) {Φ : F → F'}
    (hΦ : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ Φ (f z)) : D.IsSmoothNear (fun z => Φ (f z)) y := by
  filter_upwards [h, hΦ] with z hz hz' k c hc v hv hcv
  subst hcv
  exact hz'.comp_contDiffWithinAt v (hz k c hc v hv rfl)

end MapClass

open MapClass

/-- The conditions on coordinates near a wall with two sides, in open parts `U i` of a space over
the parameters, for a class `D` of maps to it.  The coordinates are smooth along the maps of the
class, and a map to `U i` that stays on one side belongs to the class if its coordinates are
smooth. -/
structure IsTwoSidedAtlas (D : MapClass T) (base : T → P.Point) (wall : Set T) (U : ι → Set T)
    (t : ι → T → Fin 3 → ℝ) (κ : ι → (Fin 3 → ℝ) × P.Point → T) : Prop where
  continuous_base : Continuous base
  continuousOn : ∀ k, ∀ c ∈ D k, ContinuousOn c.2 c.1
  contDiffOn : ∀ k, ∀ c ∈ D k, ContDiffOn ℝ ∞ (fun v => P.vec (base (c.2 v))) c.1
  isOpen : ∀ i, IsOpen (U i)
  continuousAt_coord : ∀ i, ∀ y ∈ U i, ContinuousAt (t i) y
  isSmoothNear : ∀ i, ∀ y ∈ U i, D.IsSmoothNear (t i) y
  left_inv : ∀ i, ∀ y ∈ U i, κ i (t i y, base y) = y
  right_inv : ∀ i, ∀ y ∈ U i, ∀ᶠ x in 𝓝 (t i y, base y), t i (κ i x) = x.1 ∧ base (κ i x) = x.2
  continuousAt : ∀ i, ∀ y ∈ U i, ContinuousAt (κ i) (t i y, base y)
  mem_wall : ∀ i, ∀ y ∈ U i, y ∈ wall ↔ t i y 2 = 0
  mem : ∀ i k (S : Set (Fin k → ℝ)) (c : (Fin k → ℝ) → T), (∀ v ∈ S, c v ∈ U i) →
    ContDiffOn ℝ ∞ (fun v => t i (c v)) S → ContDiffOn ℝ ∞ (fun v => P.vec (base (c v))) S →
      (∃ s : ℤˣ, ∀ v ∈ S, 0 ≤ (s : ℤ) * t i (c v) 2) → (S, c) ∈ D k
  sign : ∀ i j, ∀ y ∈ U i, y ∈ U j → y ∈ wall → ∃ s : ℤˣ, ∀ᶠ z in 𝓝 y,
    (SignType.sign (t j z 2) : ℝ) = (s : ℤ) * SignType.sign (t i z 2)

/-- The coordinates given by a map to the wall and a height: those of the point of the wall, and the
height on the side of the point. -/
def straighten (t : T → Fin 3 → ℝ) (f : T → T × ℝ) (z : T) : Fin 3 → ℝ :=
  Function.update (t (f z).1) 2 (SignType.sign (t z 2) * (f z).2)

/-- Near the point `y` of the wall the map `f` is a smooth projection to the wall and a height. -/
structure IsProjectionAt (D : MapClass T) (base : T → P.Point) (wall : Set T) (U : ι → Set T)
    (t : ι → T → Fin 3 → ℝ) (f : T → T × ℝ) (y : T) : Prop where
  continuousAt : ContinuousAt (fun z => (f z).1) y
  eventually_mem : ∀ᶠ z in 𝓝 y, (f z).1 ∈ wall ∧ base (f z).1 = base z ∧ 0 ≤ (f z).2 ∧
    (z ∈ wall → f z = (z, 0))
  isSmoothNear : ∀ i, y ∈ U i → D.IsSmoothNear (straighten (t i) f) y
  exists_le : ∀ i, y ∈ U i → ∃ ε > 0, ∀ᶠ z in 𝓝 y, ε * |t i z 2| ≤ (f z).2

/-- Changing a coordinate is smooth. -/
theorem contDiff_update_two :
    ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × ℝ => Function.update x.1 2 x.2 :=
  contDiff_pi.2 fun i => by
    by_cases hi : i = 2
    · subst hi
      simpa using contDiff_snd
    · simp only [Function.update_of_ne hi]
      exact (contDiff_apply ℝ ℝ i).comp contDiff_fst

namespace IsTwoSidedAtlas

variable {base : T → P.Point} {wall : Set T} {U : ι → Set T} {t : ι → T → Fin 3 → ℝ}
  {κ : ι → (Fin 3 → ℝ) × P.Point → T} {f : T → F} {y : T} {i j : ι}

/-- The parameters are smooth. -/
theorem isSmoothNear_base (h : IsTwoSidedAtlas D base wall U t κ) :
    D.IsSmoothNear (fun z => P.vec (base z)) y :=
  .of_forall fun _ k c hc v hv _ => h.contDiffOn k c hc v hv

/-- The coordinates, with those of the parameters, are continuous. -/
theorem continuousAt_vec (h : IsTwoSidedAtlas D base wall U t κ) (hy : y ∈ U i) :
    ContinuousAt (fun z => (t i z, P.vec (base z))) y :=
  (h.continuousAt_coord i y hy).prodMk (P.continuous_vec.comp h.continuous_base).continuousAt

/-- Coordinates near those of a point belong to points near it. -/
theorem eventually_coord (h : IsTwoSidedAtlas D base wall U t κ) (hy : y ∈ U i) {p : T → Prop}
    (hp : ∀ᶠ z in 𝓝 y, p z) : ∀ᶠ x in 𝓝 (t i y, P.vec (base y)),
      p (κ i (x.1, P.retract x.2)) ∧ t i (κ i (x.1, P.retract x.2)) = x.1 ∧
        base (κ i (x.1, P.retract x.2)) = P.retract x.2 := by
  have h1 : ContinuousAt (fun x : (Fin 3 → ℝ) × P.Vec => (x.1, P.retract x.2))
      (t i y, P.vec (base y)) :=
    continuousAt_fst.prodMk (P.continuous_retract.continuousAt.comp continuousAt_snd)
  have h2 := h.continuousAt i y hy
  rw [ContinuousAt, h.left_inv i y hy] at h2
  rw [ContinuousAt, P.retract_vec] at h1
  exact h1.eventually ((h2.eventually hp).and (h.right_inv i y hy))

/-- **On either side of the wall** a smooth function is a smooth function of the coordinates and of
the parameters. -/
theorem exists_eq_on_side [FiniteDimensional ℝ P.Vec] [CompleteSpace F]
    (h : IsTwoSidedAtlas D base wall U t κ) (hf : D.IsSmoothNear f y) (hy : y ∈ U i) (s : ℤˣ) :
    ∃ G : (Fin 3 → ℝ) × P.Vec → F,
      (∀ᶠ v in 𝓝 (t i y, P.vec (base y)), ContDiffAt ℝ ∞ G v) ∧
        ∀ᶠ z in 𝓝 y, 0 ≤ (s : ℤ) * t i z 2 → f z = G (t i z, P.vec (base z)) := by
  let E : Type := (Fin 3 → ℝ) × P.Vec
  have e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
    (ContinuousLinearEquiv.ofFinrankEq (by simp)).symm
  obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1
    (h.eventually_coord hy (((h.isOpen i).eventually_mem hy).and hf))
  let c (x : E) : T := κ i (x.1, P.retract x.2)
  let S : Set (Fin (Module.finrank ℝ E) → ℝ) := {v | e v ∈ N ∧ 0 ≤ (s : ℤ) * (e v).1 2}
  have hS : (S, fun v => c (e v)) ∈ D _ := by
    refine h.mem i _ S _ (fun v hv => (hN _ hv.1).1.1) ?_ ?_ ⟨s, fun v hv => ?_⟩
    · exact (contDiff_fst.comp e.contDiff).contDiffOn.congr fun v hv => (hN _ hv.1).2.1
    · exact (P.contDiff_vec_retract.comp (contDiff_snd.comp e.contDiff)).contDiffOn.congr
        fun v hv => congrArg P.vec (hN _ hv.1).2.2
    · exact (congrArg (fun x : Fin 3 → ℝ => 0 ≤ (s : ℤ) * x 2) (hN _ hv.1).2.1).mpr hv.2
  let ℓ : E →L[ℝ] ℝ := ((s : ℤ) : ℝ) • (ContinuousLinearMap.proj 2).comp (.fst ℝ _ _)
  have hℓ : ℓ (((s : ℤ) : ℝ) • OneSided.up, 0) = 1 := by
    change ((s : ℤ) : ℝ) * (((s : ℤ) : ℝ) * (Pi.single 2 1 : Fin 3 → ℝ) 2) = 1
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hfc : ContDiffOn ℝ ∞ (fun x => f (c x)) (N ∩ {x | 0 ≤ ℓ x}) := by
    have h1 : ContDiffOn ℝ ∞ (fun v => f (c (e v))) S :=
      fun v hv => (hN _ hv.1).1.2 _ _ hS v hv rfl
    refine (h1.comp e.symm.contDiff.contDiffOn fun x hx => ?_).congr fun x hx => ?_
    · exact (congrArg (fun x => x ∈ N ∧ 0 ≤ (s : ℤ) * x.1 2) (e.apply_symm_apply x)).mpr hx
    · exact congrArg (fun x => f (c x)) (e.apply_symm_apply x).symm
  obtain ⟨G, O, hO, hyO, hG, hGf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds ℓ
    hℓ hfc (hNo.mem_nhds hyN)
  refine ⟨G, ?_, ?_⟩
  · filter_upwards [hO.mem_nhds hyO] with v hv
    exact hG.contDiffAt (hO.mem_nhds hv)
  · filter_upwards [(h.continuousAt_vec hy).eventually (hO.mem_nhds hyO),
      (h.isOpen i).eventually_mem hy] with z hz hzU hs
    refine (Eq.trans (hGf _ hz hs) (congrArg f ?_)).symm
    exact (congrArg (fun b => κ i (t i z, b)) (P.retract_vec _)).trans (h.left_inv i z hzU)

/-- Smooth functions are continuous at the points of the wall. -/
theorem continuousAt_of_isSmoothNear [FiniteDimensional ℝ P.Vec] [CompleteSpace F]
    (h : IsTwoSidedAtlas D base wall U t κ) (hf : D.IsSmoothNear f y) (hy : y ∈ U i)
    (hyw : y ∈ wall) : ContinuousAt f y := by
  have h1 := h.continuousAt_vec hy
  have h0 := (h.mem_wall i y hy).1 hyw
  have h2 (s : ℤˣ) : ContinuousWithinAt f {z | 0 ≤ (s : ℤ) * t i z 2} y := by
    obtain ⟨G, hG, hfG⟩ := h.exists_eq_on_side hf hy s
    refine (ContinuousAt.comp (g := G) (f := fun z => (t i z, P.vec (base z)))
      hG.self_of_nhds.continuousAt h1).continuousWithinAt.congr_of_eventuallyEq ?_
        (hfG.self_of_nhds ?_)
    · filter_upwards [nhdsWithin_le_nhds hfG, self_mem_nhdsWithin] with z hz hz' using hz hz'
    · rw [h0, mul_zero]
  have h3 := (h2 1).union (h2 (-1))
  refine (continuousWithinAt_univ f y).1 (h3.mono fun z _ => ?_)
  rcases le_total 0 (t i z 2) with hz | hz
  · exact Or.inl (by simpa using hz)
  · exact Or.inr (by simpa using hz)

/-- A smooth function that vanishes on the wall is bounded by a multiple of the height. -/
theorem exists_abs_le [FiniteDimensional ℝ P.Vec] {f : T → ℝ}
    (h : IsTwoSidedAtlas D base wall U t κ) (hf : D.IsSmoothNear f y) (hy : y ∈ U i)
    (hyw : y ∈ wall) (hfw : ∀ᶠ z in 𝓝 y, z ∈ wall → f z = 0) :
    ∃ C > 0, ∀ᶠ z in 𝓝 y, |f z| ≤ C * |t i z 2| := by
  have h0 := (h.mem_wall i y hy).1 hyw
  have h1 := h.continuousAt_vec hy
  -- the point of the wall with the same other coordinates
  let u (z : T) : (Fin 3 → ℝ) × P.Vec := (Function.update (t i z) 2 0, P.vec (base z))
  have hu0 : u y = (t i y, P.vec (base y)) := Prod.ext
    ((congrArg (Function.update (t i y) 2) h0.symm).trans (Function.update_eq_self _ _)) rfl
  have hu : Tendsto u (𝓝 y) (𝓝 (t i y, P.vec (base y))) := by
    have h2 : Continuous fun x : (Fin 3 → ℝ) × P.Vec => (Function.update x.1 2 (0 : ℝ), x.2) :=
      (continuous_fst.update 2 continuous_const).prodMk continuous_snd
    have h3 : ContinuousAt u y := h2.continuousAt.comp h1
    rwa [ContinuousAt, hu0] at h3
  have key (s : ℤˣ) : ∃ C : ℝ, ∀ᶠ z in 𝓝 y, 0 ≤ (s : ℤ) * t i z 2 → |f z| ≤ C * |t i z 2| := by
    obtain ⟨G, hG, hfG⟩ := h.exists_eq_on_side hf hy s
    obtain ⟨C, N, hN, hC⟩ := (hG.self_of_nhds.of_le (m := 1) (by simp)).exists_lipschitzOnWith
    refine ⟨C, ?_⟩
    filter_upwards [hfG, h1.eventually_mem hN, hu.eventually_mem hN,
      hu.eventually (h.eventually_coord hy (hfG.and (hfw.and ((h.isOpen i).eventually_mem hy))))]
      with z hz hzN huN ⟨⟨h2, h3, h4⟩, h5, h6⟩ hs
    have h7 : G (u z) = 0 := by
      have h8 := h2 (by rw [h5]; simp [u])
      rw [h5, h6, h3 ((h.mem_wall i _ h4).2 (by rw [h5]; simp [u]))] at h8
      exact (congrArg (fun b => G (_, P.vec b)) (P.retract_vec _)).symm.trans h8.symm
    rw [hz hs, ← sub_zero (G _), ← h7, ← Real.dist_eq]
    refine (hC.dist_le_mul _ hzN _ huN).trans (mul_le_mul_of_nonneg_left ?_ C.2)
    refine max_le ((dist_pi_le_iff (abs_nonneg _)).2 fun k => ?_) (by simp [u])
    by_cases hk : k = 2
    · subst hk
      simp [u]
    · simp [u, hk]
  obtain ⟨C, hC⟩ := key 1
  obtain ⟨C', hC'⟩ := key (-1)
  refine ⟨max 1 (max C C'), lt_max_of_lt_left one_pos, ?_⟩
  filter_upwards [hC, hC'] with z hz hz'
  rcases le_total 0 (t i z 2) with h2 | h2
  · exact (hz (by simpa using h2)).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))
  · exact (hz' (by simpa using h2)).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))

/-- A map to the wall is smooth if its coordinates are: it takes smooth functions to smooth
functions. -/
theorem isSmoothNear_comp (h : IsTwoSidedAtlas D base wall U t κ) {w : T → T}
    (hw : ContinuousAt w y) (hy : w y ∈ U i)
    (hww : ∀ᶠ z in 𝓝 y, w z ∈ wall ∧ base (w z) = base z)
    (hs : D.IsSmoothNear (fun z => t i (w z)) y) (hf : D.IsSmoothNear f (w y)) :
    D.IsSmoothNear (fun z => f (w z)) y := by
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1
    ((hww.and (hw.eventually ((h.isOpen i).eventually_mem hy))).and (hs.and (hw.eventually hf)))
  filter_upwards [hOo.mem_nhds hyO] with z hz k c hc v hv hcv
  subst hcv
  let S' : Set (Fin k → ℝ) := {v ∈ c.1 | c.2 v ∈ O}
  have hS' : (S', fun v => w (c.2 v)) ∈ D k := by
    refine h.mem i k S' _ (fun v hv => (hO _ hv.2).1.2) (fun v hv => ?_) (fun v hv => ?_)
      ⟨1, fun v hv => ?_⟩
    · exact ((hO _ hv.2).2.1 k c hc v hv.1 rfl).mono fun _ h => h.1
    · exact ((h.contDiffOn k c hc v hv.1).mono fun _ h => h.1).congr
        (fun v hv => congrArg P.vec (hO _ hv.2).1.1.2) (congrArg P.vec (hO _ hv.2).1.1.2)
    · rw [(h.mem_wall i _ (hO _ hv.2).1.2).1 (hO _ hv.2).1.1.1, mul_zero]
  exact ((hO _ hz).2.2 k _ hS' v ⟨hv, hz⟩ rfl).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin ((h.continuousOn k c hc v hv).eventually (hOo.mem_nhds hz)))

/-- **Coordinates that agree with given ones on the wall** and keep its sides give a projection to
the wall and a height. -/
theorem isProjectionAt [FiniteDimensional ℝ P.Vec] (h : IsTwoSidedAtlas D base wall U t κ)
    (hy : y ∈ U i) (hyw : y ∈ wall) {v : T → Fin 3 → ℝ} (hv : D.IsSmoothNear v y)
    (hvw : ∀ᶠ z in 𝓝 y, z ∈ wall → v z = t i z)
    (hvs : ∀ᶠ z in 𝓝 y, SignType.sign (v z 2) = SignType.sign (t i z 2)) {ε : ℝ} (hε : 0 < ε)
    (hvε : ∀ᶠ z in 𝓝 y, ε * |t i z 2| ≤ |v z 2|) :
    IsProjectionAt D base wall U t
      (fun z => (κ i (Function.update (v z) 2 0, base z), |v z 2|)) y := by
  have h0 := (h.mem_wall i y hy).1 hyw
  have hup (x : Fin 3 → ℝ) (hx : x 2 = 0) : Function.update x 2 0 = x :=
    hx ▸ Function.update_eq_self _ _
  let w (z : T) : T := κ i (Function.update (v z) 2 0, base z)
  have hvy : v y = t i y := hvw.self_of_nhds hyw
  have hu0 : (Function.update (v y) 2 0, base y) = (t i y, base y) :=
    Prod.ext ((congrArg (Function.update · 2 0) hvy).trans (hup _ h0)) rfl
  have hwy : w y = y := (congrArg (κ i) hu0).trans (h.left_inv i y hy)
  have hu : ContinuousAt (fun z => (Function.update (v z) 2 (0 : ℝ), base z)) y :=
    ((h.continuousAt_of_isSmoothNear hv hy hyw).update 2 continuousAt_const).prodMk
      h.continuous_base.continuousAt
  have hw : ContinuousAt w y := ContinuousAt.comp (g := κ i)
    (f := fun z => (Function.update (v z) 2 (0 : ℝ), base z)) (hu0 ▸ h.continuousAt i y hy) hu
  rw [ContinuousAt, hu0] at hu
  have hwU : ∀ᶠ z in 𝓝 y, w z ∈ U i := hw.eventually (hwy.symm ▸ (h.isOpen i).eventually_mem hy)
  have hwt : ∀ᶠ z in 𝓝 y, t i (w z) = Function.update (v z) 2 0 ∧ base (w z) = base z :=
    hu.eventually (h.right_inv i y hy)
  have hww : ∀ᶠ z in 𝓝 y, w z ∈ wall ∧ base (w z) = base z := by
    filter_upwards [hwU, hwt] with z hz hz'
    exact ⟨(h.mem_wall i _ hz).2 (by rw [hz'.1, Function.update_self]), hz'.2⟩
  refine ⟨hw, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · filter_upwards [hww, hvw, (h.isOpen i).eventually_mem hy] with z hz hz' hzU
    refine ⟨hz.1, hz.2, abs_nonneg _, fun hzw => ?_⟩
    have hz0 := (h.mem_wall i z hzU).1 hzw
    refine Prod.ext ?_ ?_
    · change κ i _ = z
      rw [hz' hzw, hup _ hz0, h.left_inv i z hzU]
    · change |v z 2| = 0
      rw [hz' hzw, hz0, abs_zero]
  · -- the coordinates of another chart
    obtain ⟨s, hs⟩ := h.sign i j y hy hj hyw
    have h1 : D.IsSmoothNear (fun z => t i (w z)) y :=
      (hv.comp (Φ := fun x => Function.update x 2 0) (.of_forall fun z =>
        (contDiff_update_two.comp (contDiff_id.prodMk contDiff_const)).contDiffAt)).congr
          h.continuousOn (hwt.mono fun z hz => hz.1.symm)
    have h2 : D.IsSmoothNear (fun z => t j (w z)) y := h.isSmoothNear_comp hw (hwy.symm ▸ hy) hww h1
      (hwy.symm ▸ h.isSmoothNear j y hj)
    refine ((h2.prodMk hv).comp (Φ := fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      Function.update x.1 2 ((s : ℤ) * x.2 2)) (.of_forall fun z => (contDiff_update_two.comp
        (contDiff_fst.prodMk (contDiff_const.mul
          ((contDiff_apply ℝ ℝ 2).comp contDiff_snd)))).contDiffAt)).congr h.continuousOn ?_
    filter_upwards [hs, hvs] with z hz hz'
    refine congrArg (Function.update (t j (w z)) 2) ?_
    rw [hz, ← hz', mul_assoc, sign_mul_abs]
  · obtain ⟨C, hC, hC'⟩ := h.exists_abs_le (f := fun z => t j z 2)
      ((h.isSmoothNear j y hj).comp (Φ := fun x => x 2)
        (.of_forall fun z => (contDiff_apply ℝ ℝ 2).contDiffAt)) hy hyw (by
          filter_upwards [(h.isOpen j).eventually_mem hj] with z hz hzw
            using (h.mem_wall j z hz).1 hzw)
    refine ⟨ε / C, div_pos hε hC, ?_⟩
    filter_upwards [hC', hvε] with z hz hz'
    refine le_trans ?_ hz'
    rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz.trans_eq (mul_comm _ _)) hε.le

/-- The new coordinates agree with the old ones on the wall and keep the sides. -/
theorem eventually_straighten {f : T → T × ℝ} (h : IsTwoSidedAtlas D base wall U t κ)
    (hf : IsProjectionAt D base wall U t f y) (hy : y ∈ U i) :
    ∀ᶠ z in 𝓝 y, (z ∈ wall → straighten (t i) f z = t i z) ∧
      SignType.sign (straighten (t i) f z 2) = SignType.sign (t i z 2) := by
  obtain ⟨ε, hε, hε'⟩ := hf.exists_le i hy
  filter_upwards [hf.eventually_mem, hε', (h.isOpen i).eventually_mem hy] with z hz hz' hzU
  refine ⟨fun hzw => ?_, ?_⟩
  · have h0 := (h.mem_wall i z hzU).1 hzw
    rw [straighten, hz.2.2.2 hzw, mul_zero, ← h0, Function.update_eq_self]
  · rw [straighten, Function.update_self, sign_mul]
    rcases eq_or_ne (t i z 2) 0 with h0 | h0
    · simp [h0]
    · have h1 : 0 < (f z).2 := (mul_pos hε (abs_pos.2 h0)).trans_le hz'
      rw [sign_pos h1, mul_one]
      rcases lt_or_gt_of_ne h0 with h2 | h2
      · simp [sign_neg h2]
      · simp [sign_pos h2]

/-- **The new coordinates are coordinates.**  They have an inverse near every point of the wall, and
on either side the old coordinates are smooth functions of them. -/
theorem exists_straighten_inverse [FiniteDimensional ℝ P.Vec] {f : T → T × ℝ}
    (h : IsTwoSidedAtlas D base wall U t κ) (hf : IsProjectionAt D base wall U t f y) (hy : y ∈ U i)
    (hyw : y ∈ wall) : ∃ κ' : (Fin 3 → ℝ) × P.Point → T,
      (∀ᶠ z in 𝓝 y, κ' (straighten (t i) f z, base z) = z) ∧
      (∀ᶠ x in 𝓝 (t i y, base y), straighten (t i) f (κ' x) = x.1 ∧ base (κ' x) = x.2) ∧
      ContinuousAt κ' (t i y, base y) ∧
      ∀ s : ℤˣ, ∃ K : (Fin 3 → ℝ) × P.Vec → Fin 3 → ℝ,
        (∀ᶠ v in 𝓝 (t i y, P.vec (base y)), ContDiffAt ℝ ∞ K v) ∧
          ∀ᶠ z in 𝓝 y, 0 ≤ (s : ℤ) * t i z 2 →
            t i z = K (straighten (t i) f z, P.vec (base z)) := by
  have h0 := (h.mem_wall i y hy).1 hyw
  have hst := h.eventually_straighten hf hy
  have hy' : straighten (t i) f y = t i y := hst.self_of_nhds.1 hyw
  obtain ⟨ε, hε, hε'⟩ := hf.exists_le i hy
  have := FiniteDimensional.complete ℝ P.Vec
  have h1 := h.continuousAt_vec hy
  have hr : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × P.Vec => (x.1, P.vec (P.retract x.2)) :=
    contDiff_fst.prodMk (P.contDiff_vec_retract.comp contDiff_snd)
  have hr0 : ((t i y, P.vec (P.retract (P.vec (base y)))) : (Fin 3 → ℝ) × P.Vec) =
      (t i y, P.vec (base y)) := congrArg (fun b => (t i y, P.vec b)) (P.retract_vec _)
  have key (s : ℤˣ) : ∃ G K : (Fin 3 → ℝ) × P.Vec → Fin 3 → ℝ,
      (∀ᶠ w in 𝓝 (t i y, P.vec (base y)), ContDiffAt ℝ ∞ K w) ∧
      (∀ᶠ w in 𝓝 (t i y, P.vec (base y)), G (K w, w.2) = w.1) ∧
      (∀ᶠ w in 𝓝 (t i y, P.vec (base y)), K (G w, w.2) = w.1) ∧
      (∀ᶠ w in 𝓝 (t i y, P.vec (base y)), SignType.sign (K w 2) = SignType.sign (w.1 2)) ∧
        ∀ᶠ z in 𝓝 y, 0 ≤ (s : ℤ) * t i z 2 →
          straighten (t i) f z = G (t i z, P.vec (base z)) := by
    obtain ⟨G, hG, hfG⟩ := h.exists_eq_on_side (hf.isSmoothNear i hy) hy s
    let G' (x : (Fin 3 → ℝ) × P.Vec) : Fin 3 → ℝ := G (x.1, P.vec (P.retract x.2))
    have hG' : ∀ᶠ x in 𝓝 (t i y, P.vec (base y)), ContDiffAt ℝ ∞ G' x := by
      have h2 := hr.continuous.continuousAt (x := (t i y, P.vec (base y)))
      rw [ContinuousAt, hr0] at h2
      exact (h2.eventually hG).mono fun x hx => ContDiffAt.comp (g := G) x hx hr.contDiffAt
    -- the map on one side of the wall
    have hG1 : ∀ᶠ x in 𝓝 (t i y, P.vec (base y)), 0 ≤ ((s : ℤ) : ℝ) * x.1 2 →
        ∃ z ∈ U i, t i z = x.1 ∧ G' x = straighten (t i) f z ∧ ε * |t i z 2| ≤ (f z).2 ∧
          (z ∈ wall → straighten (t i) f z = t i z) := by
      filter_upwards [h.eventually_coord hy (hfG.and (((h.isOpen i).eventually_mem hy).and
        (hε'.and hst)))] with x ⟨⟨h2, h3, h4, h5⟩, h6, h7⟩ hx
      refine ⟨_, h3, h6, ?_, h4, h5.1⟩
      rw [h2 (h6.symm ▸ hx), h6, h7]
    have hw : ∀ᶠ x in 𝓝 (t i y, P.vec (base y)), x.1 2 = 0 → G' x = x.1 := by
      filter_upwards [hG1] with x hx hx0
      obtain ⟨z, hz, hzx, h2, -, h3⟩ := hx (by rw [hx0, mul_zero])
      rw [h2, h3 ((h.mem_wall i z hz).2 (hzx ▸ hx0)), hzx]
    have hpos : 0 < fderiv ℝ G' (t i y, P.vec (base y)) (OneSided.up, 0) 2 := by
      refine hε.trans_le (OneSided.le_fderiv_up (hG'.self_of_nhds.differentiableAt (by simp))
        ((congrFun (hw.self_of_nhds h0) 2).trans h0) (s := s) ?_)
      have h2 : Tendsto (fun r : ℝ => ((t i y, P.vec (base y)) : (Fin 3 → ℝ) × P.Vec) +
          ((s : ℤ) * r : ℝ) • (OneSided.up, 0)) (𝓝[>] 0) (𝓝 (t i y, P.vec (base y))) := by
        have h3 : Continuous fun r : ℝ => ((t i y, P.vec (base y)) : (Fin 3 → ℝ) × P.Vec) +
            ((s : ℤ) * r : ℝ) • (OneSided.up, 0) := by fun_prop
        have h4 := h3.continuousAt (x := 0)
        rw [ContinuousAt, mul_zero, zero_smul, add_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      filter_upwards [h2.eventually hG1, self_mem_nhdsWithin] with r hr hr0
      have hs : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
      have e : ((t i y, P.vec (base y)) + ((s : ℤ) * r : ℝ) • ((OneSided.up, 0) :
          (Fin 3 → ℝ) × P.Vec)).1 2 = (s : ℤ) * r := by simp [h0]
      obtain ⟨z, hz, hzx, h4, h5, -⟩ := hr (by
        rw [e, ← mul_assoc, hs, one_mul]
        exact le_of_lt hr0)
      have h6 : t i z 2 = (s : ℤ) * r := (congrFun hzx 2).trans e
      have hr0 : 0 < r := hr0
      rw [h4, straighten, Function.update_self, h6]
      rw [h6] at h5
      rcases Int.units_eq_one_or s with rfl | rfl
      · simpa [sign_pos hr0, abs_of_pos hr0] using h5
      · simpa [Left.sign_neg, sign_pos hr0, abs_of_pos hr0] using h5
    obtain ⟨K, h2, h3, h4, h5⟩ := OneSided.exists_inverse hG' h0 hw hpos
    refine ⟨G', K, h2, h3, h4, h5, ?_⟩
    filter_upwards [hfG] with z hz hz'
    rw [hz hz']
    exact congrArg (fun b => G (t i z, P.vec b)) (P.retract_vec _).symm
  choose G K hK hGK hKG hKs hG using key
  have hK0 (s : ℤˣ) : K s (t i y, P.vec (base y)) = t i y := by
    have h2 : G s (t i y, P.vec (base y)) = t i y :=
      ((hG s).self_of_nhds (by rw [h0, mul_zero])).symm.trans hy'
    have h3 := (hKG s).self_of_nhds
    rwa [h2] at h3
  -- the inverse on either side
  have hv : Tendsto (fun x : (Fin 3 → ℝ) × P.Point => (x.1, P.vec x.2)) (𝓝 (t i y, base y))
      (𝓝 (t i y, P.vec (base y))) :=
    (continuous_fst.prodMk (P.continuous_vec.comp continuous_snd)).tendsto _
  have hKt (s : ℤˣ) : Tendsto (fun x : (Fin 3 → ℝ) × P.Point => (K s (x.1, P.vec x.2), x.2))
      (𝓝 (t i y, base y)) (𝓝 (t i y, base y)) := by
    have h2 := (hK s).self_of_nhds.continuousAt.tendsto.comp hv
    rw [hK0] at h2
    exact h2.prodMk_nhds (continuous_snd.tendsto _)
  have hκ := h.continuousAt i y hy
  rw [ContinuousAt, h.left_inv i y hy] at hκ
  let σ (r : ℝ) : ℤˣ := if 0 ≤ r then 1 else -1
  have hσ (r : ℝ) : 0 ≤ ((σ r : ℤ) : ℝ) * r := by
    by_cases hr : 0 ≤ r
    · simp [σ, hr]
    · simpa [σ, hr] using le_of_not_ge hr
  have hσ' {r r' : ℝ} {s : ℤˣ} (hr : SignType.sign r = SignType.sign r')
      (hr' : 0 ≤ ((s : ℤ) : ℝ) * r) : 0 ≤ ((s : ℤ) : ℝ) * r' := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at hr' ⊢
      exact sign_nonneg_iff.1 (hr ▸ sign_nonneg_iff.2 hr')
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Left.nonneg_neg_iff] at hr' ⊢
      exact sign_nonpos_iff.1 (hr ▸ sign_nonpos_iff.2 hr')
  let κ' (x : (Fin 3 → ℝ) × P.Point) : T := κ i (K (σ (x.1 2)) (x.1, P.vec x.2), x.2)
  have hκ' (x : (Fin 3 → ℝ) × P.Point) : ∃ s : ℤˣ, 0 ≤ ((s : ℤ) : ℝ) * x.1 2 ∧
      κ' x = κ i (K s (x.1, P.vec x.2), x.2) := ⟨_, hσ _, rfl⟩
  refine ⟨κ', ?_, ?_, ?_, fun s => ⟨K s, hK s, ?_⟩⟩
  · filter_upwards [hst, eventually_all.2 hG, h1.eventually (eventually_all.2 hKG),
      (h.isOpen i).eventually_mem hy] with z hz hzG hzK hzU
    obtain ⟨s, hs, e⟩ := hκ' (straighten (t i) f z, base z)
    rw [e, hzG s (hσ' hz.2 hs), hzK s, h.left_inv i z hzU]
  · filter_upwards [eventually_all.2 fun s => (hKt s).eventually (h.right_inv i y hy),
      eventually_all.2 fun s => (hκ.comp (hKt s)).eventually (hG s),
      hv.eventually (eventually_all.2 hGK), hv.eventually (eventually_all.2 hKs)] with x h2 h3 h4 h5
    obtain ⟨s, hs, e⟩ := hκ' x
    rw [e]
    refine ⟨(h3 s ?_).trans ?_, (h2 s).2⟩
    · rw [Function.comp_apply, (h2 s).1]
      exact hσ' (h5 s).symm hs
    · rw [Function.comp_apply, (h2 s).1, (h2 s).2]
      exact h4 s
  · obtain ⟨s, -, e⟩ := hκ' (t i y, base y)
    rw [ContinuousAt, e, hK0, h.left_inv i y hy]
    refine fun N hN => mem_map.2 ?_
    filter_upwards [eventually_all.2 fun s => (hκ.comp (hKt s)).eventually_mem hN] with x hx
    obtain ⟨s, -, e⟩ := hκ' x
    exact mem_preimage.2 (e ▸ hx s)
  · filter_upwards [hG s, h1.eventually (hKG s)] with z hz hz' hzs
    rw [hz hzs, hz']

/-- The new coordinates of different charts are smooth functions of each other: for every map whose
new coordinates for the chart `i` are smooth, those for the chart `j` are smooth. -/
theorem contDiffWithinAt_straighten [FiniteDimensional ℝ P.Vec] {f : T → T × ℝ}
    (h : IsTwoSidedAtlas D base wall U t κ) (hy : y ∈ U i) (hy' : y ∈ U j) (hyw : y ∈ wall)
    (hf : IsProjectionAt D base wall U t f y) {k : ℕ} {S : Set (Fin k → ℝ)} {c : (Fin k → ℝ) → T}
    (hc : ContinuousOn c S) (hcb : ContDiffOn ℝ ∞ (fun v => P.vec (base (c v))) S)
    (hcs : ContDiffOn ℝ ∞ (fun v => straighten (t i) f (c v)) S) {v : Fin k → ℝ} (hv : v ∈ S)
    (hcv : c v = y) : ContDiffWithinAt ℝ ∞ (fun v => straighten (t j) f (c v)) S v := by
  subst hcv
  have hfy : (f (c v)).1 = c v := congrArg Prod.fst (hf.eventually_mem.self_of_nhds.2.2.2 hyw)
  obtain ⟨s, hs⟩ := h.sign i j _ hy hy' hyw
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 ((hf.eventually_mem.and hs).and
    (hf.continuousAt.eventually (hfy.symm ▸ (h.isOpen i).eventually_mem hy)))
  -- the coordinates of the projections
  have ht : ∀ z ∈ O, t i (f z).1 = Function.update (straighten (t i) f z) 2 0 := fun z hz => by
    rw [straighten, Function.update_idem, ← (h.mem_wall i _ (hO z hz).2).1 (hO z hz).1.1.1,
      Function.update_eq_self]
  let S' : Set (Fin k → ℝ) := {v ∈ S | c v ∈ O}
  have hS' : (S', fun v => (f (c v)).1) ∈ D k := by
    refine h.mem i k S' _ (fun v hv => (hO _ hv.2).2) ?_ ?_ ⟨1, fun v hv => ?_⟩
    · exact (contDiff_update_two.comp_contDiffOn ((hcs.mono fun _ h => h.1).prodMk
        contDiffOn_const)).congr fun v hv => ht _ hv.2
    · exact (hcb.mono fun _ h => h.1).congr fun v hv => congrArg P.vec (hO _ hv.2).1.1.2.1
    · rw [(h.mem_wall i _ (hO _ hv.2).2).1 (hO _ hv.2).1.1.1, mul_zero]
  have hSO : S' ∈ 𝓝[S] v :=
    inter_mem self_mem_nhdsWithin ((hc v hv).eventually (hOo.mem_nhds hyO))
  have h1 : ContDiffWithinAt ℝ ∞ (fun v => t j (f (c v)).1) S v :=
    ((h.isSmoothNear j _ hy').self_of_nhds k _ hS' v ⟨hv, hyO⟩ hfy).mono_of_mem_nhdsWithin hSO
  have h2 : ContDiffWithinAt ℝ ∞ (fun v => (s : ℤ) * straighten (t i) f (c v) 2) S v :=
    contDiffWithinAt_const.mul
      ((contDiff_apply ℝ ℝ 2).contDiffAt.comp_contDiffWithinAt v (hcs v hv))
  have e : ∀ v ∈ S', straighten (t j) f (c v) =
      Function.update (t j (f (c v)).1) 2 ((s : ℤ) * straighten (t i) f (c v) 2) := fun v hv => by
    rw [straighten, (hO _ hv.2).1.2, straighten, Function.update_self, mul_assoc]
  refine (contDiff_update_two.contDiffAt.comp_contDiffWithinAt v
    (h1.prodMk h2)).congr_of_eventuallyEq ?_ (e v ⟨hv, hyO⟩)
  filter_upwards [hSO] with v hv using e v hv

end IsTwoSidedAtlas

end HigherFusion

end
