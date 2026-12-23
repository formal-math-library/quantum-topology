/-
The map of the round sphere as one flat piece, for `N = 1`.
-/
import Canon.Lemmas.FoamCategories.Lasagna.SphereEvent
import Canon.Lemmas.FurtherNotions.RoundMaps
import Canon.Lemmas.FurtherNotions.RoundPieces

/-!
# The round sphere as one flat piece

The birth foam of the diamond with its death foam on top is a sphere between empty webs.  For
`N = 1` its map is minus the identity, the value that the evaluation of foams gives a sphere.  The
round sphere over the empty link has the levels of this foam, moved by homeomorphisms of the plane
that rest far out.

## Main results

* `FurtherNotions.SphereMap.exists_flatMap`: the map.
* `FurtherNotions.SphereMap.levels`: the levels.
-/

open GlFoam Knot Set
open FoamCat FoamCat.RoundCircle FoamCat.RoundSphere FurtherNotions.RoundPieces

namespace FurtherNotions.SphereMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The points of the birth foam with the death foam on top. -/
theorem union_halves {A B : Set ((ℝ × ℝ) × ℝ)}
    (hA : A = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧ taxi p.1 = coneLevel p.2})
    (hB : B = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ taxi p.1 = coneLevel (1 - p.2)}) :
    lowerHalf '' A ∪ upperHalf '' B =
      {p | 1 / 2 ≤ capTime p.2 ∧ taxi p.1 = coneLevel (capTime p.2)} := by
  subst hA hB
  ext ⟨q, t⟩
  constructor
  · rintro (⟨⟨q, s⟩, ⟨h, h', e⟩, e'⟩ | ⟨⟨q, s⟩, ⟨h, h', e⟩, e'⟩) <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e' <;> dsimp only at h h' e
    · show 1 / 2 ≤ capTime (s / 2) ∧ taxi q = coneLevel (capTime (s / 2))
      rw [capTime, abs_of_nonpos (by linarith), show 1 - -(2 * (s / 2) - 1) = s by ring]
      exact ⟨h, e⟩
    · show 1 / 2 ≤ capTime ((s + 1) / 2) ∧ taxi q = coneLevel (capTime ((s + 1) / 2))
      rw [capTime, abs_of_nonneg (by linarith), show 1 - (2 * ((s + 1) / 2) - 1) = 1 - s by ring]
      exact ⟨by linarith, e⟩
  · rintro ⟨h, e⟩
    dsimp only at h e
    rcases le_total t (1 / 2) with ht | ht
    · rw [capTime, abs_of_nonpos (by linarith), show 1 - -(2 * t - 1) = 2 * t by ring] at h e
      exact Or.inl ⟨(q, 2 * t), ⟨h, by dsimp only; linarith, e⟩,
        Prod.ext rfl (mul_div_cancel_left₀ t two_ne_zero)⟩
    · rw [capTime, abs_of_nonneg (by linarith)] at h e
      exact Or.inr ⟨(q, 2 * t - 1), ⟨by dsimp only; linarith, by dsimp only; linarith, e⟩,
        Prod.ext rfl (by simp only [upperHalf]; ring)⟩

/-- For `N = 1` the birth foam of the diamond with its death foam on top has minus the identity as
its map. -/
theorem exists_foam {Γ : PlaneWeb} (hΓ : Γ = PlaneWeb.empty) (hs : HasIntegralSplitting 1 Γ) :
    ∃ W : FoamBetween Γ Γ,
      foamSupport W = {p | 1 / 2 ≤ capTime p.2 ∧ taxi p.1 = coneLevel (capTime p.2)} ∧
      (∀ t, W.thickness (W.toFoam.facet t) = 1) ∧ IsUndecorated W ∧
      StateSpace.foamMap 1 ℤ W = -LinearMap.id := by
  subst hΓ
  let s₀ : (DrawnCurves.diamond true 1 one_pos).State := fun c => c.elim0
  have hΓ := isDiamondWeb_resolution s₀
  obtain ⟨B, hB, hth, hone, -, -, hm⟩ := exists_birthFoam (Γ₀ := PlaneWeb.empty) rfl hΓ
  refine ⟨B.stack hΓ.deathBetween, ?_, fun t => ?_, isUndecorated_stack hone fun _ => rfl, ?_⟩
  · rw [foamSupport_stack, union_halves hB hΓ.foamSupport_deathBetween]
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · exact (B.stack_thickness_castAdd _ t).trans (hth _)
    · exact (B.stack_thickness_natAdd _ t).trans (hΓ.deathBetween_thickness t)
  · rw [foamMap_stack, hΓ.foamMap_deathBetween 1, hm 1 Fin.isEmpty,
      show (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ) = dotPower 0 from
        Subtype.ext (pow_zero _).symm]
    exact hΓ.capMap_comp_cupMap Fin.isEmpty rfl hs
      ((DrawnCurves.diamond true 1 one_pos).hasIntegralSplitting_resolution 1 s₀)

/-- **For `N = 1` the sphere is a flat piece with minus the identity as its map.** -/
theorem exists_flatMap {D : DrawnDiagram} (hD : D = Witness.emptyDiagram) :
    ∃ (T : LocalTerm 1) (F : GradedChainMap 1 D D 0),
      IsFlatMap (roundDisc 0 7) T F ∧
      T.support = {p | 1 / 2 ≤ capTime p.2 ∧ taxi p.1 = coneLevel (capTime p.2)} ∧
      ∀ (k : Type) [CommRing k], F.homologyMap k = -LinearMap.id := by
  subst hD
  let E := Witness.emptyDiagram
  let r₀ : E.State := fun c => c.elim0
  have hE : E.resolution r₀ = PlaneWeb.empty := Crossingless.emptyDiagram_resolution r₀
  obtain ⟨W, hW, hth, hone, hmap⟩ := exists_foam hE (E.hasIntegralSplitting_resolution 1 r₀)
  have hmem : ∀ t i, (W.vertex t i).1 ∈ roundDisc 0 7 := fun t i => by
    have h : W.vertex t i ∈ foamSupport W := mem_iUnion.2 ⟨t, subset_convexHull ℝ _ ⟨i, rfl⟩⟩
    rw [hW] at h
    exact mem_roundDisc_of_taxi h.2
  have hagree : AgreeOutside E E (roundDisc 0 7) 0 :=
    have hfits : FitsDisc E (roundDisc 0 7) 0 :=
      ⟨Nat.zero_le _, fun e => e.elim0, fun c => c.elim0, fun c => c.elim0⟩
    ⟨strictConvex_roundDisc 0 7, isCompact_roundDisc 0 7, ⟨0, lt_mem_interior (by norm_num)⟩,
      fun e => e.elim0, fun e => e.elim0, hfits, hfits, rfl, fun c => c.elim0⟩
  have hwalls : IsWallsOutside (roundDisc 0 7) W :=
    ⟨fun t ⟨i, hi⟩ => absurd (hmem t i) hi, fun ⟨y, _⟩ ⟨⟨hy, _⟩, _⟩ => by
      rw [hE] at hy
      obtain ⟨e, -⟩ := mem_iUnion.1 hy
      exact e.elim0⟩
  refine ⟨(1, localPieces (roundDisc 0 7) W, []), scalarMap 1 E (-1),
    ⟨0, hagree, rfl, rfl, rfl, rfl, ?_, fun r s => ?_⟩, ?_,
    fun k _ => by rw [homologyMap_scalarMap, neg_one_zsmul]⟩
  · rintro p ⟨t, r, -, -, hp⟩
    rw [hp]
    exact hth t
  · obtain rfl : r = r₀ := funext fun c => c.elim0
    obtain rfl : s = r₀ := funext fun c => c.elim0
    refine ⟨fun h => absurd (fun c => c.elim0) h, fun _ => ⟨W,
      isRealizedBy_of_localPieces _ rfl rfl hwalls hone, ?_⟩⟩
    rw [GradedChainMap.component, dif_pos rfl, hmap]
    ext x
    simp [scalarMap]
  · rw [← hW]
    refine Subset.antisymm (iUnion₂_subset ?_) (iUnion_subset fun t => ?_)
    · rintro p ⟨t, r, -, h1, -⟩
      refine (convexHull_mono ?_).trans (subset_iUnion
        (fun t => convexHull ℝ (range (W.vertex t))) t)
      rw [h1]
      rintro _ ⟨i, rfl⟩
      exact ⟨i + r, rfl⟩
    · intro x hx
      exact mem_iUnion₂.2 ⟨(fun i => W.vertex t (i + 0), W.thickness (W.toFoam.facet t)),
        ⟨t, 0, hmem t, rfl, rfl⟩, by simpa using hx⟩

/-- The round sphere has the levels of this piece. -/
theorem levels {N : ℕ} {T : LocalTerm N}
    (hT : T.support = {p | 1 / 2 ≤ capTime p.2 ∧ taxi p.1 = coneLevel (capTime p.2)}) :
    EqOn source.chart source.chart (interior (roundDisc 0 7))ᶜ ∧
    Continuous (fun p : ℝ × (ℝ × ℝ) => level (capTime p.1) p.2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, EqOn (level (capTime t)) source.chart (interior (roundDisc 0 7))ᶜ) ∧
    EqOn (level (capTime 0)) source.chart (diagramSupport source.diagram) ∧
    EqOn (level (capTime 1)) source.chart (diagramSupport source.diagram) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ source.chart '' roundDisc 0 7 →
      ((x, t) ∈ sphere.carrier ↔ x ∈ source.link.carrier)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ source.chart '' roundDisc 0 7 →
      ((x, t) ∈ sphere.carrier ↔
        x 2 = 0 ∧ ∃ q ∈ roundDisc 0 7, level (capTime t) q = planeProj x ∧ (q, t) ∈ T.support) := by
  refine ⟨fun _ _ => rfl, ?_, fun t _ q hq => level_eq_of_le _ (le_taxi_of_notMem hq),
    fun q hq => (notMem_diagramSupport_source hq).elim,
    fun q hq => (notMem_diagramSupport_source hq).elim,
    fun t _ x hx => ⟨fun h => (hx (mem_image_of_mem_cap ((mem_sphere x t).1 h))).elim,
      fun h => (notMem_carrier_of_fin_zero _ x h).elim⟩, fun t _ x _ => ?_⟩
  · have h : ∀ L : ℝ → ℝ × ℝ → ℝ × ℝ, Continuous (fun p : ℝ × (ℝ × ℝ) => L p.1 p.2) →
        Continuous fun p : ℝ × (ℝ × ℝ) => L (capTime p.1) p.2 := fun L hL => by
      have : Continuous capTime := by
        unfold capTime
        fun_prop
      exact hL.comp ((this.comp continuous_fst).prodMk continuous_snd)
    exact h (fun t => ⇑(level t)) continuous_level
  · rw [mem_sphere, mem_cap_iff, hT]
    exact and_congr_right fun _ =>
      ⟨fun ⟨h, q, hq, hp⟩ => ⟨q, mem_roundDisc_of_taxi hq, hp, h, hq⟩,
        fun ⟨q, _, hp, h, hq⟩ => ⟨h, q, hq, hp⟩⟩

end FurtherNotions.SphereMap
