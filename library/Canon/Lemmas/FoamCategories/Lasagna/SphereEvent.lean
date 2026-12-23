/-
A round sphere drawn as a flat piece between empty links.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Knot.CobordismReverse
import Canon.Knot.CobordismStack
import Canon.Lemmas.FoamCategories.Lasagna.DoubleConeFoam
import Canon.Lemmas.FoamCategories.Lasagna.RoundCircle
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc

/-!
# A sphere as a flat piece

The cap followed by its reverse is a round sphere over the empty link.  It lies at height zero,
and at every time its level is that of the double cone moved by a homeomorphism of the plane.  In
a disc round it the double cone gives a flat map of degree `2 - 2 N`, zero for `N ≥ 2`.

## Main results

* `FoamCat.RoundSphere.mem_sphere_iff`: the levels of the sphere.
* `FoamCat.exists_flatMap_sphere`: the flat map, with zero as its map on homology.
-/

open GlFoam Knot Set
open FoamCat.RoundCircle

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace RoundSphere

/-- The cap followed by its reverse. -/
def sphere : LinkCobordism RoundCircle.source.link RoundCircle.source.link :=
  RoundCircle.cap.stack RoundCircle.cap.reverse

/-- The time of the cap that the sphere shows at time `t`. -/
def capTime (t : ℝ) : ℝ := 1 - |2 * t - 1|

/-- The sphere at time `t` is the cap at its time. -/
theorem mem_sphere (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ sphere.carrier ↔ (x, capTime t) ∈ RoundCircle.cap.carrier := by
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ RoundCircle.cap.carrier ∨
    1 / 2 ≤ t ∧ (x, 1 - (2 * t - 1)) ∈ RoundCircle.cap.carrier) ↔ _
  rcases lt_trichotomy t (1 / 2) with h | h | h
  · rw [capTime, abs_of_neg (by linarith), sub_neg_eq_add, add_sub_cancel]
    rw [or_iff_left fun h' => absurd h'.1 (not_le.2 h), and_iff_right h.le]
  · subst h
    norm_num [capTime]
  · rw [capTime, abs_of_pos (by linarith)]
    rw [or_iff_right fun h' => absurd h'.1 (not_le.2 h), and_iff_right h.le]

/-- The taxicab radius of the double cone at time `t`. -/
def diamondLevel (t : ℝ) : ℝ := 1 - |4 * t - 2|

/-- The factor from the double cone to the cone of the birth. -/
def factor (t : ℝ) : ℝ := (max (1 / 2) (diamondLevel t))⁻¹

theorem diamondLevel_le (t : ℝ) : diamondLevel t ≤ 1 := by
  have := abs_nonneg (4 * t - 2)
  unfold diamondLevel
  linarith

theorem factor_mem (t : ℝ) : 1 ≤ factor t ∧ factor t ≤ 2 := by
  have h1 : max (1 / 2) (diamondLevel t) ≤ 1 := max_le (by norm_num) (diamondLevel_le t)
  have h2 : (1 : ℝ) / 2 ≤ max (1 / 2) (diamondLevel t) := le_max_left _ _
  refine ⟨(one_le_inv₀ (by linarith)).2 h1, ?_⟩
  rw [factor, inv_le_comm₀ (by linarith) two_pos]
  linarith

/-- The sphere's cap time in terms of the double cone. -/
theorem two_mul_capTime (t : ℝ) : 2 * capTime t - 1 = diamondLevel t := by
  unfold capTime diamondLevel
  rw [show 4 * t - 2 = 2 * (2 * t - 1) by ring, abs_mul, abs_two]
  ring

/-- The factor carries the double cone's radius to that of the birth. -/
theorem factor_mul (t : ℝ) :
    factor t * diamondLevel t = coneLevel (capTime t) := by
  have h1 := two_mul_capTime t
  rw [coneLevel, show 4 * (capTime t - 1 / 2) = 2 * diamondLevel t by linarith, factor]
  rcases le_total (1 / 2) (diamondLevel t) with h' | h'
  · rw [max_eq_right h', inv_mul_cancel₀ (by linarith), min_eq_left (by linarith)]
  · rw [max_eq_left h', min_eq_right (by linarith)]
    norm_num

/-- The radial map: the factor near the centre, the identity from two on. -/
def spread (t r : ℝ) : ℝ := max r (min (factor t * r) (r / 2 + 1))

/-- The inverse radial map. -/
def spreadInv (t r : ℝ) : ℝ := min r (max (r / factor t) (2 * (r - 1)))

theorem spreadInv_spread (t r : ℝ) (hr : 0 ≤ r) : spreadInv t (spread t r) = r := by
  obtain ⟨h1, h2⟩ := factor_mem t
  have hμ : 0 < factor t := by linarith
  unfold spread spreadInv
  have hle : r ≤ factor t * r := le_mul_of_one_le_left hr h1
  rcases le_total (factor t * r) (r / 2 + 1) with h | h
  · rw [min_eq_left h, max_eq_right hle, mul_div_cancel_left₀ r hμ.ne',
      max_eq_left (by linarith), min_eq_right hle]
  · rw [min_eq_right h]
    rcases le_total r (r / 2 + 1) with h' | h'
    · rw [max_eq_right h', show 2 * (r / 2 + 1 - 1) = r by ring,
        max_eq_right ((div_le_iff₀ hμ).2 (by linarith)), min_eq_right h']
    · rw [max_eq_left h', min_eq_left (le_max_of_le_right (by linarith))]

theorem spread_spreadInv (t r : ℝ) (hr : 0 ≤ r) : spread t (spreadInv t r) = r := by
  obtain ⟨h1, h2⟩ := factor_mem t
  have hμ : 0 < factor t := by linarith
  unfold spread spreadInv
  have hle : r / factor t ≤ r := div_le_self hr h1
  rcases le_total (2 * (r - 1)) (r / factor t) with h | h
  · rw [max_eq_left h, min_eq_right hle, mul_div_cancel₀ _ hμ.ne',
      min_eq_left (by linarith), max_eq_right hle]
  · rw [max_eq_right h]
    rcases le_total r (2 * (r - 1)) with h' | h'
    · rw [min_eq_left h', min_eq_right (by nlinarith), max_eq_left (by linarith)]
    · rw [min_eq_right h', show 2 * (r - 1) / 2 + 1 = r by ring,
        min_eq_right (by rwa [div_le_iff₀' hμ] at h), max_eq_right h']

theorem spread_pos (t : ℝ) {r : ℝ} (hr : 0 < r) : 0 < spread t r := lt_max_of_lt_left hr

theorem spreadInv_pos (t : ℝ) {r : ℝ} (hr : 0 < r) : 0 < spreadInv t r :=
  lt_min hr (lt_max_of_lt_left (div_pos hr (by linarith [(factor_mem t).1])))

theorem spread_of_le (t : ℝ) {r : ℝ} (hr : 2 ≤ r) : spread t r = r :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The radial map carries the double cone's radius to that of the birth. -/
theorem spread_diamondLevel {t : ℝ} (h : 0 ≤ diamondLevel t) :
    spread t (diamondLevel t) = coneLevel (capTime t) := by
  have h1 : coneLevel (capTime t) ≤ 1 := min_le_left _ _
  have h2 := factor_mul t
  rw [spread, min_eq_left (by linarith), max_eq_right (le_mul_of_one_le_left h (factor_mem t).1), h2]

theorem continuous_factor : Continuous factor := by
  refine Continuous.inv₀ ?_ fun t => ?_
  · unfold diamondLevel; fun_prop
  · have : (1 : ℝ) / 2 ≤ max (1 / 2) (diamondLevel t) := le_max_left _ _
    linarith

theorem continuous_spread : Continuous fun p : ℝ × ℝ => spread p.1 p.2 :=
  continuous_snd.max (((continuous_factor.comp continuous_fst).mul continuous_snd).min (by fun_prop))

theorem continuous_spreadInv : Continuous fun p : ℝ × ℝ => spreadInv p.1 p.2 :=
  continuous_snd.min ((continuous_snd.div (continuous_factor.comp continuous_fst)
    fun p => (zero_lt_one.trans_le (factor_mem p.1).1).ne').max (by fun_prop))

theorem spread_zero (t : ℝ) : spread t 0 = 0 := by simp [spread]

theorem spreadInv_zero (t : ℝ) : spreadInv t 0 = 0 := by simp [spreadInv]

/-- The plane stretched by the radial map at time `t`. -/
def dilate (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := scaled spread t
  invFun := scaled spreadInv t
  left_inv := scaled_scaled t (fun _ => spread_pos t) (spreadInv_spread t)
  right_inv := scaled_scaled t (fun _ => spreadInv_pos t) (spread_spreadInv t)
  continuous_toFun := (continuous_scaled continuous_spread spread_zero
    fun t _ => spread_pos t).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_scaled continuous_spreadInv spreadInv_zero
    fun t _ => spreadInv_pos t).comp (continuous_const.prodMk continuous_id)

/-- The homeomorphism that places the level of the sphere at time `t`. -/
def place (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (dilate t).trans (level (capTime t))

theorem continuous_place : Continuous fun p : ℝ × (ℝ × ℝ) => place p.1 p.2 := by
  have h : Continuous fun p : ℝ × (ℝ × ℝ) => (capTime p.1, scaled spread p.1 p.2) :=
    ((show Continuous capTime by unfold capTime; fun_prop).comp continuous_fst).prodMk
      (continuous_scaled continuous_spread spread_zero fun t _ => spread_pos t)
  have h' := continuous_level.comp h
  exact h'.congr fun p => by
    simp only [Function.comp_apply, place, Homeomorph.trans_apply, dilate, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk]

theorem taxi_dilate (t : ℝ) (q : ℝ × ℝ) : taxi (dilate t q) = spread t (taxi q) := by
  rcases eq_or_ne q 0 with rfl | h
  · show taxi (scaled spread t 0) = _
    simp [scaled, taxi, spread_zero]
  · exact taxi_scaled t (fun _ => spread_pos t) h

theorem eucl_place (t : ℝ) (q : ℝ × ℝ) :
    eucl (place t q) = profile (capTime t) (spread t (taxi q)) := by
  rw [place, Homeomorph.trans_apply, eucl_level, taxi_dilate]

theorem place_eq_of_le (t : ℝ) {q : ℝ × ℝ} (h : 6 ≤ taxi q) : place t q = roundChart q := by
  have h1 : dilate t q = q := by
    show scaled spread t q = q
    rw [scaled, spread_of_le t (by linarith), div_self (by linarith), one_smul]
  show level (capTime t) (dilate t q) = _
  rw [h1, level_eq_of_le _ h]

/-- The points of the sphere at time `t` lie at height zero over the moved level of the double
cone. -/
theorem mem_sphere_iff (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ sphere.carrier ↔
      x 2 = 0 ∧ ∃ q, taxi q + |4 * t - 2| = 1 ∧ place t q = planeProj x := by
  rw [mem_sphere, mem_cap_iff]
  refine and_congr_right fun _ => ⟨fun ⟨hu, q, hq, hp⟩ => ?_, fun ⟨q, hq, hp⟩ => ?_⟩
  · have hl : 0 ≤ diamondLevel t := by linarith [two_mul_capTime t]
    refine ⟨(dilate t).symm q, ?_, ?_⟩
    · have h1 := taxi_dilate t ((dilate t).symm q)
      rw [(dilate t).apply_symm_apply, hq, ← spread_diamondLevel hl] at h1
      have h2 := congrArg (spreadInv t) h1
      rw [spreadInv_spread t _ hl, spreadInv_spread t _ (taxi_nonneg _)] at h2
      rw [← h2, diamondLevel]
      ring
    · show level (capTime t) (dilate t ((dilate t).symm q)) = _
      rw [(dilate t).apply_symm_apply, hp]
  · have hl : taxi q = diamondLevel t := by unfold diamondLevel; linarith
    have h0 : 0 ≤ diamondLevel t := hl ▸ taxi_nonneg q
    refine ⟨by linarith [two_mul_capTime t], dilate t q, ?_, hp⟩
    rw [taxi_dilate, hl, spread_diamondLevel h0]

/-- The sphere is not empty. -/
theorem sphere_nonempty : sphere.carrier.Nonempty := by
  let q : ℝ × ℝ := (1, 0)
  refine ⟨(!₂[(place (1 / 2) q).1, (place (1 / 2) q).2, 0], 1 / 2), (mem_sphere_iff _ _).2
    ⟨by simp, q, ?_, by simp [planeProj]⟩⟩
  norm_num [q, taxi]

end RoundSphere

/-- A chain map that is zero in every degree gives zero on homology. -/
theorem homologyMap_eq_zero {N : ℕ} (k : Type) [CommRing k] {D D' : DrawnDiagram} {d : ℤ}
    (F : GradedChainMap N D D' d) (h : ∀ i, F.toFun i = 0) : F.homologyMap k = 0 := by
  have hs : ∀ i (x : D.SpecialChain N ℤ k i), F.specialMap k i x = 0 := fun i x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a y =>
      induction y using Submodule.Quotient.induction_on with
      | _ y => rw [GradedChainMap.specialMap_tmul_mk, h]; simp
  refine KhR.hom_ext fun i j x => ?_
  rw [F.homologyMap_of, LinearMap.zero_apply]
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    have hc : F.cycleMap k i j x = 0 := Subtype.ext (hs i x.1)
    show KhR.of N k D' i (j + d) (Submodule.Quotient.mk (F.cycleMap k i j x)) = 0
    rw [hc]
    exact map_zero (KhR.of N k D' i (j + d))

/-- The double cone in a disc of radius at least two is a flat piece between empty diagrams, with
zero as its map for `N ≥ 2`. -/
theorem exists_flatMap_sphere {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 2 ≤ R) :
    ∃ (T : LocalTerm N)
      (F : GradedChainMap N Witness.emptyDiagram Witness.emptyDiagram (2 - 2 * (N : ℤ))),
      IsFlatMap (roundDisc 0 R) T F ∧ (∀ i, F.toFun i = 0) ∧
        T.support = {p | taxi p.1 + |4 * p.2 - 2| = 1} := by
  classical
  let E := Witness.emptyDiagram
  let r₀ : E.State := fun c => c.elim0
  have hr : ∀ r : E.State, r = r₀ := fun r => funext fun c => c.elim0
  choose W hW hth hund hhom hdeg using fun s : E.State =>
    exists_doubleCone (Crossingless.emptyDiagram_resolution r₀)
      (Crossingless.emptyDiagram_resolution s)
  have hmem : ∀ t i, ((W r₀).vertex t i).1 ∈ interior (roundDisc 0 R) := fun t i => by
    have h : (W r₀).vertex t i ∈ foamSupport (W r₀) :=
      mem_iUnion.2 ⟨t, subset_convexHull ℝ _ ⟨i, rfl⟩⟩
    rw [hW r₀] at h
    have h' : taxi ((W r₀).vertex t i).1 + |4 * ((W r₀).vertex t i).2 - 2| = 1 := h
    refine lt_mem_interior ?_
    have h1 := eucl_le_taxi ((W r₀).vertex t i).1
    have h2 := eucl_sq ((W r₀).vertex t i).1
    have h3 := abs_nonneg (4 * ((W r₀).vertex t i).2 - 2)
    have h4 : 0 ≤ eucl ((W r₀).vertex t i).1 := Real.sqrt_nonneg _
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    nlinarith
  obtain ⟨F, hF⟩ : ∃ F : GradedChainMap N E E (2 - 2 * (N : ℤ)),
      F.component r₀ r₀ = StateSpace.foamMap N ℤ (W r₀) := by
    rw [← hdeg r₀ N]
    exact exists_chainMap_of_foams N rfl rfl r₀ W hhom r₀
  have hzero : StateSpace.foamMap N ℤ (W r₀) = 0 :=
    foamMap_eq_zero_of_degree_neg (Crossingless.emptyDiagram_resolution r₀)
      (Crossingless.emptyDiagram_resolution r₀) (W r₀) (hhom r₀) (by rw [hdeg r₀ N]; omega)
  let P : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) := {p | ∃ t r,
    (∀ i, ((W r₀).vertex t i).1 ∈ roundDisc 0 R) ∧
    p.1 = (fun i => (W r₀).vertex t (i + r)) ∧
    p.2 = (W r₀).thickness ((W r₀).toFoam.facet t)}
  have hne : (interior (roundDisc 0 R)).Nonempty :=
    ⟨0, lt_mem_interior (by simp only [sub_zero, Prod.fst_zero, Prod.snd_zero]; nlinarith)⟩
  have hfits : FitsDisc E (roundDisc 0 R) 0 :=
    ⟨Nat.zero_le _, fun e => e.elim0, fun c => c.elim0, fun c => c.elim0⟩
  refine ⟨(1, P, []), F, ⟨0, ⟨strictConvex_roundDisc 0 R, isCompact_roundDisc 0 R, hne,
    fun e => e.elim0, fun e => e.elim0, hfits, hfits, rfl, fun c => c.elim0⟩,
    rfl, rfl, rfl, rfl, ?_, fun r s => ?_⟩, fun i => ?_, ?_⟩
  · rintro p ⟨t, r, -, -, hp⟩
    rw [hp]
    exact hth r₀ _
  · obtain rfl := hr r
    obtain rfl := hr s
    refine ⟨fun h => absurd (fun c => c.elim0) h, fun _ => ⟨W r₀, ⟨rfl,
      fun t ⟨i, hi⟩ => absurd (interior_subset (hmem t i)) hi, ?_, by simp [LocalTerm.dots], ?_⟩,
      hF⟩⟩
    · rintro ⟨y, z⟩ ⟨⟨hy, -⟩, -⟩
      rw [Crossingless.emptyDiagram_resolution r₀] at hy
      obtain ⟨e, -⟩ := mem_iUnion.1 hy
      exact e.elim0
    · exact ⟨fun j => j.elim0, fun j => j.elim0, fun f => by
        rw [Finset.prod_eq_one fun j _ => j.elim0, hund r₀ f]; rfl⟩
  · refine LinearMap.ext fun x => funext fun s => ?_
    obtain ⟨s, hs⟩ := s
    obtain rfl := hr s
    obtain rfl := hs
    have hx : x = Pi.single ⟨r₀, rfl⟩ (x ⟨r₀, rfl⟩) := funext fun u => by
      obtain rfl : u = ⟨r₀, rfl⟩ := Subtype.ext (hr u.1)
      simp
    have h1 := LinearMap.congr_fun (hF.trans hzero) (x ⟨r₀, rfl⟩)
    rw [GradedChainMap.component, dif_pos rfl] at h1
    simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
      LinearMap.zero_apply] at h1
    rw [← hx] at h1
    exact h1
  · rw [← hW r₀]
    refine Subset.antisymm (iUnion₂_subset ?_) (iUnion_subset fun t => ?_)
    · rintro p ⟨t, r, -, h1, -⟩
      refine (convexHull_mono ?_).trans (subset_iUnion
        (fun t => convexHull ℝ (range ((W r₀).vertex t))) t)
      rw [h1]
      rintro _ ⟨i, rfl⟩
      exact ⟨i + r, rfl⟩
    · intro x hx
      exact mem_iUnion₂.2 ⟨(fun i => (W r₀).vertex t (i + 0),
        (W r₀).thickness ((W r₀).toFoam.facet t)),
        ⟨t, 0, fun i => interior_subset (hmem t i), rfl, rfl⟩, by simpa using hx⟩

/-- The data of a flat event of the round sphere over the empty link, with zero as its map and any
sign `s`. -/
theorem exists_flatPiece_sphere {N : ℕ} (hN : 2 ≤ N) (k : Type) [CommRing k] {X : DrawnLink}
    {E : LinkCobordism X.link X.link} {s : ℤˣ} (hX : X = RoundCircle.source := by rfl)
    (hE : E.carrier = RoundSphere.sphere.carrier := by rfl) :
    ∃ (U : Set (ℝ × ℝ)) (T : LocalTerm N) (d : ℤ) (F : GradedChainMap N X.diagram X.diagram d)
      (z₀ : ℝ) (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      IsFlatMap U T F ∧
      (0 : KhR N k X.diagram →ₗ[k] KhR N k X.diagram) = s • F.homologyMap k ∧
      Set.EqOn X.chart X.chart (interior U)ᶜ ∧
      Continuous (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.EqOn (H t) X.chart (interior U)ᶜ) ∧
      Set.EqOn (H 0) X.chart (diagramSupport X.diagram) ∧
      Set.EqOn (H 1) X.chart (diagramSupport X.diagram) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
        ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
        ((x, t) ∈ E.carrier ↔
          x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support) := by
  subst hX
  obtain ⟨T, F, hF, hF0, hT⟩ : ∃ (T : LocalTerm N)
      (F : GradedChainMap N source.diagram source.diagram (2 - 2 * (N : ℤ))),
      IsFlatMap (roundDisc 0 7) T F ∧ (∀ i, F.toFun i = 0) ∧
        T.support = {p | taxi p.1 + |4 * p.2 - 2| = 1} :=
    exists_flatMap_sphere hN (by norm_num)
  have hfar : ∀ q ∈ (interior (roundDisc 0 7))ᶜ, 6 ≤ taxi q := fun q hq => by
    by_contra h
    refine hq (lt_mem_interior ?_)
    have h1 := eucl_le_taxi q
    have h2 := eucl_sq q
    have h3 : 0 ≤ eucl q := Real.sqrt_nonneg _
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    nlinarith
  have hin : ∀ q t, taxi q + |4 * t - 2| = 1 → q ∈ roundDisc 0 7 := fun q t h => by
    by_contra hn
    have h1 := hfar q fun hi => hn (interior_subset hi)
    linarith [abs_nonneg (4 * t - 2)]
  have hnone : ∀ q ∈ diagramSupport RoundCircle.source.diagram, False := fun q hq => by
    obtain ⟨e, -⟩ := Set.mem_iUnion.1 hq
    exact e.elim0
  refine ⟨roundDisc 0 7, T, _, F, 0, RoundSphere.place, hF,
    by rw [homologyMap_eq_zero k F hF0, smul_zero], fun _ _ => rfl, RoundSphere.continuous_place,
    fun t _ q hq => RoundSphere.place_eq_of_le t (hfar q hq), fun q hq => (hnone q hq).elim,
    fun q hq => (hnone q hq).elim,
    fun t _ x hx => ⟨fun h => (hx ?_).elim, fun h => (notMem_carrier_of_fin_zero _ x h).elim⟩,
    fun t _ x _ => ?_⟩
  · obtain ⟨-, q, hq, hp⟩ := (RoundSphere.mem_sphere_iff x t).1 (hE ▸ h)
    refine ⟨roundChart.symm (planeProj x), ?_, roundChart.apply_symm_apply _⟩
    by_contra hn
    have h1 := hfar _ fun hi => hn (interior_subset hi)
    rw [← eucl_roundChart, roundChart.apply_symm_apply, ← hp] at h1
    have hl : taxi q = RoundSphere.diamondLevel t := by unfold RoundSphere.diamondLevel; linarith
    have h0 : 0 ≤ RoundSphere.diamondLevel t := hl ▸ taxi_nonneg q
    have hu : 1 / 2 ≤ RoundSphere.capTime t := by linarith [RoundSphere.two_mul_capTime t]
    rw [RoundSphere.eucl_place, hl, RoundSphere.spread_diamondLevel h0, profile_coneLevel hu] at h1
    have hu1 : RoundSphere.capTime t ≤ 1 := sub_le_self 1 (abs_nonneg _)
    have h3 : Real.sqrt (capProfile (RoundSphere.capTime t)) ≤ 2 :=
      Real.sqrt_le_iff.2 ⟨zero_le_two, (capProfile_le_two hu1).trans (by norm_num)⟩
    linarith
  · rw [hE, RoundSphere.mem_sphere_iff, hT]
    exact and_congr_right fun _ => ⟨fun ⟨q, hq, hp⟩ => ⟨q, hin q t hq, hp, hq⟩,
      fun ⟨q, _, hp, hq⟩ => ⟨q, hq, hp⟩⟩

end FoamCat

end
