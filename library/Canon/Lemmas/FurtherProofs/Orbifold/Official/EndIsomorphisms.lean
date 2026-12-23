/-
Isomorphisms of bundles over bifolds with ends as isomorphisms over the orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CommonEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsBounds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsomorphicModels
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CarriedForms

/-!
# Isomorphic bundles over a bifold with ends

Two bundles over a bifold of dimension four which are the same on the cylindrical ends have models
over the orbifold.  These are isomorphic if and only if the bundles are, and far out on the ends the
isomorphisms are the same automorphisms of the slices.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.areIsomorphic_iff`: isomorphic bundles.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.areCarried_iff`: isomorphic connections.
-/

open scoped Manifold Quaternion
open Set InstantonWeb GaugeAnalysis
open FurtherProofs.InstantonKnot (formEquiv formEquiv_apply formMap formMap_formMap)
open FurtherProofs.InstantonKnot.Official (quaternionTurn)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P P' : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  {hP : ∀ e, IsPullBack P' (N e).bundle {t | ρ e < ε e * t} (D.index e)}
  (m : D.Model ho hA S δ) (m' : (D.withBundle hP).Model ho hA S δ)

/-- The slices of an isomorphism on the ends. -/
private theorem slice_eq_turn {τ : FrameZeroForm A} (hτ : P.IsBundleIso P' τ)
    {U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : Bifold A → PropertyP.FormSpace}
    (hU : m.bundle.IsBundleMap m'.bundle (.refl (Bifold A)) U (fun _ => 1) b)
    (h : ∀ p : Bifold A, (lift p : Over A) ∈ regular → ∀ v,
      turn τ p (m.turn p v) = m'.turn p (U p v)) {e : κ} {t : ℝ} (ht : 0 < ε e * t)
    (ht' : ρ e < ε e * D.time δ e t) : (fun y => U ((m.ends.endAt e).map (t, y))) =
      turn fun i x => τ (D.index e i) (timeCons (D.time δ e t) x) := by
  have h0 (p : ℝ × (N e).Slice) (hp : 0 < ε e * p.1) :
      (m.ends.endAt e).map p = (m'.ends.endAt e).map p :=
    (m.map_eq e p hp).trans (m'.map_eq e p hp).symm
  have hs : IsOpen {p : ℝ × (N e).Slice | 0 < ε e * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  obtain ⟨b', hb'⟩ : _ ∈ (N e).quaternions.automorphisms :=
    (m.ends.endAt e).slice_mem_automorphisms_of_eventuallyEq (e₂ := m'.ends.endAt e)
      (fun _ => Filter.mem_of_superset (hs.mem_nhds ht) h0) hU ht
  have h1 := (D.isPiece e).isBundleIso_slice (D.isPullBack e) (hP e) hτ ht'
  obtain ⟨C, hC, hCm⟩ := exists_isConnection_carries h1 (N e).isConnection
  refine hb'.ext_of_regular (isBundleMap_turn _ (N e).isOriented _ (N e).isConnection
    (N e).isConnection h1 hC hCm) fun z hz => LinearIsometryEquiv.ext fun v => ?_
  have hz' : proj z ∉ (N e).singular :=
    (lift_mem_regular_iff_notMem _).1 (lift_mem_regular_iff.2 hz)
  generalize proj z = y at hz' ⊢
  have h2 : (m.ends.endAt e).map (t, y) = (D.isPiece e).map (D.time δ e t, y) :=
    m.map_eq e (t, y) ht
  have h3 : (lift ((m.ends.endAt e).map (t, y)) : Over A) ∈ regular := by
    obtain ⟨i, x, hx, rfl⟩ := (N e).atlas.exists_chart y
    refine (lift_mem_regular_iff_notMem _).2 fun h3 => hz' (((N e).atlas.chart_mem_iff i x hx).2 ?_)
    have h4 := A.chart_mem_iff _ _ ((D.isPiece e).timeCons_mem ht' hx)
    exact (D.isPiece e).isFree_iff.not.1
      (h4.1 ((h2.trans ((D.isPiece e).chart_timeCons i ht' hx).symm) ▸ h3))
  have h4 : m'.turn ((m.ends.endAt e).map (t, y)) = pieceTurn P' (D.index e) (D.time δ e t, y) :=
    (congrArg m'.turn (h0 (t, y) ht)).trans (m'.turn_map ht ht' hz')
  refine (m'.turn ((m.ends.endAt e).map (t, y))).injective ?_
  rw [← h _ h3 v, h4, m.turn_map ht ht' hz', h2]
  exact (D.isPiece e).turn_pieceTurn hτ (q := (D.time δ e t, y)) ht' hz' v

/-- Isomorphisms over the orbifold belong to isomorphisms of the bifold bundles. -/
private theorem exists_isBundleIso {U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : Bifold A → PropertyP.FormSpace}
    (hU : m.bundle.IsBundleMap m'.bundle (.refl (Bifold A)) U (fun _ => 1) b) :
    ∃ τ, P.IsBundleIso P' τ ∧ ∀ p : Bifold A, (lift p : Over A) ∈ regular → ∀ v,
      turn τ p (m.turn p v) = m'.turn p (U p v) := by
  have h1 := ((m.isBundleMap.symm m.isIsometry.isPositive).trans hU).trans m'.isBundleMap
  obtain ⟨τ, hτ, hτU⟩ := exists_isIsoOver g ho hA m.isConnection m'.isConnection h1.map_mul
    (fun _ _ => rfl) h1.isCovered isOpen_univ
      fun _ _ => ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _⟩
  exact ⟨τ, ⟨fun i => (hτ.contDiffOn i).mono fun _ hx => ⟨hx, mem_univ _⟩,
    fun i x hx => hτ.isRotation hx (mem_univ _),
    fun i j x y hx hy e => hτ.transition_mul hx hy e (mem_univ _)⟩, fun p hp v => by
      rw [hτU p (mem_univ _) hp]
      simp⟩

/-- An isomorphism of the bifold bundles on the models. -/
private theorem isBundleMap_trans {τ : FrameZeroForm A} (hτ : P.IsBundleIso P' τ)
    {C : FrameOneForm A} (hC : P.IsConnection C) (hCm : Carries τ C m'.form) :
    m.bundle.IsBundleMap m'.bundle (.refl (Bifold A))
      (fun x => ((m.turn x).trans (turn τ x)).trans (m'.turn x).symm)
        (fun x => m.matrix x * (m'.matrix x)⁻¹) (m.read (C - m.form)) := by
  have h1 := (m.isBundleMap.trans (isBundleMap_turn g ho hA m.isConnection m'.isConnection hτ hC
    hCm)).trans (m'.isBundleMap.symm m'.isIsometry.isPositive)
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl, mul_one,
    Pi.zero_apply, map_zero, neg_zero, zero_add, add_zero] at h1
  exact h1

/-- Isomorphisms of the bifold bundles belong to isomorphisms over the orbifold. -/
private theorem exists_isBundleMap (hm : m.frame.IsIdentification m'.frame (.refl (Bifold A)))
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso P' τ) : ∃ U b,
      m.bundle.IsBundleMap m'.bundle (.refl (Bifold A)) U (fun _ => 1) b ∧
        ∀ p : Bifold A, (lift p : Over A) ∈ regular → ∀ v,
          turn τ p (m.turn p v) = m'.turn p (U p v) := by
  obtain ⟨C, hC, hCm⟩ := exists_isConnection_carries hτ m'.isConnection
  have h1 := isBundleMap_trans m m' hτ hC hCm
  obtain ⟨U, b, hU, hUτ⟩ := hm.exists_isBundleMap h1.map_mul h1.isCovered
  exact ⟨U, b, hU, fun p hp v => by
    rw [hUτ p (mem_univ _) hp]
    simp⟩

section

variable {τ : FrameZeroForm A} (hτ : P.IsBundleIso P' τ) {U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : Bifold A → PropertyP.FormSpace}
  (hU : m.bundle.IsBundleMap m'.bundle (.refl (Bifold A)) U (fun _ => 1) b)
  (h : ∀ p : Bifold A, (lift p : Over A) ∈ regular → ∀ v,
    turn τ p (m.turn p v) = m'.turn p (U p v))
include hτ hU h

/-- They carry the same connections to each other. -/
private theorem read_eq_iff {B B' : FrameOneForm A} (hB : P.IsConnection B)
    (hB' : P'.IsConnection B') : (∀ x, m.read (B - m.form) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (m'.read (B' - m'.form) x) + b x) ↔
        Carries τ B B' := by
  obtain ⟨C, hC, hCm⟩ := exists_isConnection_carries hτ m'.isConnection
  rw [toForm_sub_eq g hA hτ hC m'.isConnection hB' hCm hB (B := m.form), funext_iff]
  refine forall_congr' fun x => ?_
  have h1 := hU.formMap_add_eq (isBundleMap_trans m m' hτ hC hCm) (x := x) (fun p _ hp =>
    LinearIsometryEquiv.ext fun v => by
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, h p hp,
        LinearIsometryEquiv.symm_apply_apply]) (mem_univ x)
          ((m'.isConnection_read (isOneForm_sub hB' m'.isConnection)).1.isSmoothAt x)
  have h2 := (m.isBundleMap.det_pos m.isIsometry.isPositive (mem_univ x)).ne'.isUnit
  have h3 := (m'.isBundleMap.det_pos m'.isIsometry.isPositive (mem_univ x)).ne'.isUnit
  have h4 : formMap (m.matrix x * (m'.matrix x)⁻¹)
      ((((m.turn x).trans (turn τ x)).trans (m'.turn x).symm).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (m'.read (B' - m'.form) x) = formEquiv h2 (m.turn x).symm
          (formMap 1 ((turn τ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm g hA (B' - m'.form) x)) := by
    rw [formEquiv_apply, formMap_formMap, mul_one, Model.read, formMap_formMap,
      Matrix.nonsing_inv_mul_cancel_right _ _ h3]
    exact congrArg (fun L => formMap (m.matrix x) L _)
      (ContinuousLinearMap.ext fun q => by simp)
  refine .trans ?_ (formEquiv h2 (m.turn x).symm).injective.eq_iff
  rw [map_add, ← h4]
  exact (congrArg (m.read (B - m.form) x = ·) h1).to_iff

end

variable [Finite κ] {G : ∀ e, Subgroup ((N e).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {𝔗 : ∀ e, Set (FrameZeroForm (N e).atlas)}
  (h𝔗 : ∀ e, ∀ σ ∈ 𝔗 e, (N e).bundle.IsBundleIso (N e).bundle σ)
  (hG : ∀ e u, u ∈ G e ↔ ∃ σ ∈ 𝔗 e, Official.turn σ = u)
include h𝔗 hG

/-- The slices far out. -/
private theorem exists_slice_mem_iff {τ : FrameZeroForm A} (hτ : P.IsBundleIso P' τ)
    {U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : Bifold A → PropertyP.FormSpace}
    (hU : m.bundle.IsBundleMap m'.bundle (.refl (Bifold A)) U (fun _ => 1) b)
    (h : ∀ p : Bifold A, (lift p : Over A) ∈ regular → ∀ v,
      turn τ p (m.turn p v) = m'.turn p (U p v)) :
    (∃ r, ∀ e t, r < ε e * t → (∀ y, (m.ends.endAt e).map (t, y) = (m'.ends.endAt e).map (t, y)) ∧
      (fun y => U ((m.ends.endAt e).map (t, y))) ∈ G e) ↔ ∃ r, ∀ e t, r < ε e * t →
        ∃ σ ∈ 𝔗 e, ∀ i, ∀ x ∈ (N e).atlas.domain i, τ (D.index e i) (timeCons t x) = σ i x := by
  obtain ⟨c, hc⟩ := Finite.exists_le fun e => |ρ e| + |δ|
  have hc' (e : κ) : -c ≤ ρ e + δ ∧ ρ e + δ ≤ c ∧ ρ e ≤ c ∧ -c ≤ δ := by
    have h1 := hc e
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [neg_abs_le (ρ e), neg_abs_le δ, le_abs_self (ρ e), le_abs_self δ, abs_nonneg (ρ e),
        abs_nonneg δ]
  refine ⟨fun ⟨r, hr⟩ => ⟨|r| + c, fun e t ht => ?_⟩, fun ⟨r, hr⟩ => ⟨|r| + c, fun e t ht => ?_⟩⟩
  · obtain ⟨s, rfl, hs⟩ := D.exists_time_eq δ e t
    obtain ⟨-, h5, h6, -⟩ := hc' e
    have hs' : ρ e < ε e * D.time δ e s := by linarith [abs_nonneg r]
    have h7 := (hr e s (by linarith [le_abs_self r])).2
    rw [slice_eq_turn m m' hτ hU h (by linarith [abs_nonneg r]) hs'] at h7
    obtain ⟨σ, hσ, h8⟩ := (hG e _).1 h7
    exact ⟨σ, hσ, fun i x => eq_of_turn_eq ((D.isPiece e).isBundleIso_slice (D.isPullBack e)
      (hP e) hτ hs') (h𝔗 e σ hσ) h8.symm i⟩
  · obtain ⟨h4, h5, h6, h7⟩ := hc' e
    have hs := D.sign_mul_time δ e t
    have ht' : 0 < ε e * t := by linarith [abs_nonneg r]
    refine ⟨fun y => (m.map_eq e (t, y) ht').trans (m'.map_eq e (t, y) ht').symm, ?_⟩
    rw [slice_eq_turn m m' hτ hU h ht' (by linarith [abs_nonneg r])]
    obtain ⟨σ, hσ, h8⟩ := hr e (D.time δ e t) (by linarith [le_abs_self r])
    exact (hG e _).2 ⟨σ, hσ, funext fun p => congrArg quaternionTurn
      (h8 _ _ (Over.coord_mem _)).symm⟩

variable (hm : m.frame.IsIdentification m'.frame (.refl (Bifold A)))
include hm

/-- **Isomorphic bundles over a bifold with ends**: their models over the orbifold are isomorphic by
automorphisms in `G` far out if and only if the bundles are so by automorphisms in `𝔗`. -/
theorem Model.areIsomorphic_iff :
    m.ends.AreIsomorphic m'.ends G ↔ ∃ τ, P.IsBundleIso P' τ ∧ ∃ r, ∀ e t, r < ε e * t →
      ∃ σ ∈ 𝔗 e, ∀ i, ∀ x ∈ (N e).atlas.domain i, τ (D.index e i) (timeCons t x) = σ i x := by
  refine ⟨fun ⟨U, b, hU, hr⟩ => ?_, fun ⟨τ, hτ, hr⟩ => ?_⟩
  · obtain ⟨τ, hτ, h⟩ := exists_isBundleIso m m' hU
    exact ⟨τ, hτ, (exists_slice_mem_iff m m' h𝔗 hG hτ hU h).1 hr⟩
  · obtain ⟨U, b, hU, h⟩ := exists_isBundleMap m m' hm hτ
    exact ⟨U, b, hU, (exists_slice_mem_iff m m' h𝔗 hG hτ hU h).2 hr⟩

/-- **Isomorphic connections over a bifold with ends** are isomorphic over the orbifold. -/
theorem Model.areCarried_iff {B B' : FrameOneForm A} (hB : P.IsConnection B)
    (hB' : P'.IsConnection B') :
    m.ends.AreCarried m'.ends G (m.read (B - m.form)) (m'.read (B' - m'.form)) ↔
      ∃ τ, P.IsBundleIso P' τ ∧ Carries τ B B' ∧ ∃ r, ∀ e t, r < ε e * t →
        ∃ σ ∈ 𝔗 e, ∀ i, ∀ x ∈ (N e).atlas.domain i, τ (D.index e i) (timeCons t x) = σ i x := by
  refine ⟨fun ⟨U, b, hU, hr, hb⟩ => ?_, fun ⟨τ, hτ, hb, hr⟩ => ?_⟩
  · obtain ⟨τ, hτ, h⟩ := exists_isBundleIso m m' hU
    exact ⟨τ, hτ, (read_eq_iff m m' hτ hU h hB hB').1 hb,
      (exists_slice_mem_iff m m' h𝔗 hG hτ hU h).1 hr⟩
  · obtain ⟨U, b, hU, h⟩ := exists_isBundleMap m m' hm hτ
    exact ⟨U, b, hU, (exists_slice_mem_iff m m' h𝔗 hG hτ hU h).2 hr,
      (read_eq_iff m m' hτ hU h hB hB').2 hb⟩

end FurtherProofs.Orbifold.Official.BifoldEnds
