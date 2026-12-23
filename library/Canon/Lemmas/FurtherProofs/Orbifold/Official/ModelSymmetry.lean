/-
Automorphisms of bifold bundles as symmetries of orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ImTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.StaticIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnIso
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticEnds

/-!
# Automorphisms of bifold bundles as symmetries

The automorphisms of a bundle over a bifold with cylindrical ends are those of the bundle over the
orbifold with ends.  They carry connections to the same connections.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.symmetry`: automorphisms of the bifold bundle
  over the orbifold.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.turn_map`
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isBundleIso_of_isTurn`
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.symmetry_mem_symmetries_iff`
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.areSymmetric_read_iff`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb InstantonWeb.FlatModel GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.ParallelFrame
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot (formEquiv formEquiv_apply formMap formMap_formMap
  norm_formMap_one)
open FurtherProofs.InstantonKnot.Official (imTurn imTurn_quaternionTurn quaternionTurn
  quaternionTurn_imTurn quaternionTurn_mul_apply)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Turns

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M K}
  {P Q : BifoldBundle A} {τ σ : FrameZeroForm A}

/-- The isomorphisms of the fibres over the orbifold determine an isomorphism of bifold bundles on
the charts. -/
theorem eq_of_turn_eq (hτ : P.IsBundleIso Q τ) (hσ : P.IsBundleIso Q σ)
    (h : turn τ = turn σ) (i : A.Index) {x : Coord n} (hx : x ∈ A.domain i) : τ i x = σ i x := by
  refine eqOn_of_isFree (T := A.axes i) (A.isOpen_domain i) (hτ.1 i).continuousOn
    (hσ.1 i).continuousOn (fun r hr hf => ?_) hx
  have hc : A.IsRegularPoint (chosen i r).index (chosen i r).coord :=
    isRegularPoint_of_chart_eq ⟨hr, hf⟩ (chosen i r).coord_mem (chart_chosen i r).symm
  have h1 := hτ.2.2 i _ r _ ⟨hr, hf⟩ hc (chart_chosen i r).symm
  have h2 := hσ.2.2 i _ r _ ⟨hr, hf⟩ hc (chart_chosen i r).symm
  have h3 : τ (chosen i r).index (chosen i r).coord = σ (chosen i r).index (chosen i r).coord := by
    rw [← imTurn_quaternionTurn (hτ.2.1 _ _ hc.1), ← imTurn_quaternionTurn (hσ.2.1 _ _ hc.1)]
    exact congrArg (fun U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => imTurn U) (congrFun h (A.chart i r))
  have h4 := (Q.isRotation i _ r _ ⟨hr, hf⟩ hc (chart_chosen i r).symm).1
  rw [← one_mul (τ i r), ← h4, mul_assoc, h1, h3, ← h2, ← mul_assoc, h4, one_mul]

/-- The isomorphisms of the fibres determine the difference of the connections. -/
private theorem shift_unique {T : MetricFrame 𝓘(ℝ, Coord n) (Bifold A) n}
    {F : QuaternionBundle T} {U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b b' : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F.IsBundleMap F (.refl (Bifold A)) U (fun _ => 1) b)
    (h' : F.IsBundleMap F (.refl (Bifold A)) U (fun _ => 1) b') : b = b' := by
  have h1 {b : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
      (h : F.IsBundleMap F (.refl (Bifold A)) U (fun _ => 1) b) : F.forms.IsSmooth b :=
    MetricBundle.isSmooth_iff.2 fun x => h.isSmoothAt_shift (mem_univ x)
  refine (isOpenQuotientMap_proj 𝓘(ℝ, Coord n) (Bifold A)).surjective.injective_comp_right
    (InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (F := F.forms.cover) (h1 h) (h1 h')
      dense_regular fun y hy => ?_)
  exact (h.eq_of_regular trivial h' (lift_mem_regular_iff.2 hy) fun _ _ _ => rfl).2

/-- **The values of sections** at a regular point. -/
theorem exists_toSection_eq (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {C : FrameOneForm A} (hC : P.IsConnection C) {q : Bifold A}
    (hq : lift q ∈ (regular : Set (Over A))) {v : ℍ[ℝ]} (hv : v.re = 0) :
    ∃ σ, P.IsZeroForm σ ∧ toSection σ q = v := by
  obtain ⟨f, hf, h1⟩ := (quaternionBundle g ho hA hC).exists_read_eventuallyEq hq
    ((metricFrame g ho hA).cover.mem_source_index _)
    ((quaternionBundle g ho hA hC).cover.turn _ (lift q) v)
  have h2 : f q = v := by
    have h2 := ((quaternionBundle g ho hA hC).cover.turn _ _).injective h1.self_of_nhds
    rwa [Function.comp_apply, proj_lift] at h2
  refine ⟨ofSection P fun p => (f p).im, isZeroForm_ofSection g ho hA hC
    ((quaternionBundle g ho hA hC).isParallel_im.isSmooth hf), ?_⟩
  rw [toSection_ofSection P fun p => Quaternion.re_im _]
  beta_reduce
  conv_rhs => rw [← Quaternion.re_add_im v, hv, Quaternion.coe_zero, zero_add]
  rw [h2]

/-- Automorphisms of the quaternions which agree on the imaginary ones. -/
theorem eq_of_im {U V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q)
    (hV : ∀ p q, V (p * q) = V p * V q) (h : ∀ v : ℍ[ℝ], v.re = 0 → U v = V v) : U = V := by
  refine LinearIsometryEquiv.ext fun v => ?_
  rw [← quaternionTurn_imTurn hU, ← quaternionTurn_imTurn hV, show imTurn U = imTurn V from
    ContinuousLinearMap.ext fun w => congrArg vecPart (h _ (im_re w))]

end Turns

namespace BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {K : Set W} {A : BifoldAtlas 4 I W K} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ)

/-- An automorphism of the bifold bundle on the fibres over the orbifold with ends. -/
def symmetry (τ : FrameZeroForm A) (x : Bifold A) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  ((m.turn x).trans (Official.turn τ x)).trans (m.turn x).symm

section

variable {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ) {B B' C : FrameOneForm A}
include hτ

/-- It is an automorphism of the bundle over the orbifold. -/
private theorem isBundleMap_symmetry (hC : P.IsConnection C) (h : Carries τ C m.form) :
    m.bundle.IsBundleMap m.bundle (.refl (Bifold A)) (m.symmetry τ) (fun _ => 1)
      (m.read (C - m.form)) := by
  have h1 := m.isBundleMap.trans (isBundleMap_turn g ho hA m.isConnection m.isConnection hτ hC h)
  have h2 := h1.trans (m.isBundleMap.symm m.isIsometry.isPositive)
  have h3 (x : Bifold A) : m.matrix x * (m.matrix x)⁻¹ = 1 := Matrix.mul_nonsing_inv _
    (m.isBundleMap.det_pos m.isIsometry.isPositive trivial).ne'.isUnit
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl,
    OpenPartialHomeomorph.refl_apply, id_eq, mul_one, h3, Pi.zero_apply, map_zero, neg_zero,
    zero_add, add_zero] at h2
  exact h2

theorem symmetry_mem_automorphisms : m.symmetry τ ∈ m.bundle.automorphisms := by
  obtain ⟨C, hC, h⟩ := exists_isConnection_carries hτ m.isConnection
  exact ⟨_, m.isBundleMap_symmetry hτ hC h⟩

/-- It carries the same connections to each other. -/
private theorem carry_read_iff (hB : P.IsConnection B) (hB' : P.IsConnection B')
    {b : Bifold A → PropertyP.FormSpace}
    (h : m.bundle.IsBundleMap m.bundle (.refl (Bifold A)) (m.symmetry τ) (fun _ => 1) b) :
    (∀ x, formMap 1 ((m.symmetry τ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (m.read (B' - m.form) x) + b x =
      m.read (B - m.form) x) ↔ Carries τ B B' := by
  obtain ⟨C, hC, hCm⟩ := exists_isConnection_carries hτ m.isConnection
  obtain rfl := shift_unique h (m.isBundleMap_symmetry hτ hC hCm)
  rw [toForm_sub_eq g hA hτ hC m.isConnection hB' hCm hB (B := m.form), funext_iff]
  refine forall_congr' fun x => ?_
  have h1 := (m.isBundleMap.det_pos m.isIsometry.isPositive (mem_univ x)).ne'.isUnit
  refine (eq_comm.trans ?_).trans (formEquiv h1 (m.turn x).symm).injective.eq_iff
  have h2 : formMap 1 ((m.symmetry τ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (m.read (B' - m.form) x) =
      formEquiv h1 (m.turn x).symm (formMap 1 ((Official.turn τ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (toForm g hA (B' - m.form) x)) := by
    rw [formEquiv_apply, read, formMap_formMap, formMap_formMap, mul_one, one_mul]
    exact congrArg (fun L => formMap (m.matrix x) L _)
      (ContinuousLinearMap.ext fun q => by simp [symmetry])
  rw [h2, map_add]
  rfl

omit hτ in
/-- The regular points of the ends. -/
private theorem lift_map_mem_regular {e : κ} {t : ℝ} (ht : 0 < ε e * t)
    (ht' : ρ e < ε e * D.time δ e t) {y : (N e).Slice} (hy : y ∉ (N e).singular) :
    lift ((m.ends.endAt e).map (t, y)) ∈ (regular : Set (Over A)) := by
  obtain ⟨i, x, hx, rfl⟩ := (N e).atlas.exists_chart y
  have h1 := (D.isPiece e).timeCons_mem ht' hx
  have h2 := (m.map_eq e (t, (N e).atlas.chart i x) ht).trans
    ((D.isPiece e).chart_timeCons i ht' hx).symm
  refine (lift_mem_regular_iff_notMem _).2 fun h3 => (A.chart_mem_iff _ _ h1).1 (h2 ▸ h3)
    ((D.isPiece e).isFree_iff.2 (not_not.1 fun h4 => hy (((N e).atlas.chart_mem_iff i x hx).2 h4)))

omit hτ in
/-- At the regular points of the ends the fibres are those of the slices. -/
theorem turn_map {e : κ} {t : ℝ} (ht : 0 < ε e * t) (ht' : ρ e < ε e * D.time δ e t)
    {y : (N e).Slice} (hy : y ∉ (N e).singular) :
    m.turn ((m.ends.endAt e).map (t, y)) = pieceTurn P (D.index e) (D.time δ e t, y) := by
  refine eq_of_im (m.isBundleMap.map_mul _) (InstantonKnot.Official.quaternionTurn_mul _)
    fun v hv => ?_
  set q := (m.ends.endAt e).map (t, y)
  obtain ⟨σ, h3, h4⟩ := exists_toSection_eq g ho hA m.isConnection
    (m.lift_map_mem_regular ht ht' hy)
    ((InstantonKnot.re_apply_of_map_mul (m.isBundleMap.map_mul q) v).trans hv)
  have h5 := ((m.turn q).symm_apply_apply v).symm.trans
    ((congrArg (m.turn q).symm h4).symm.trans (m.turn_toSection e (t, y) h3 ht))
  have h6 := (D.isPiece e).toSection_eq (q := (D.time δ e t, y)) h3 ht'
  exact h4.symm.trans (((congrArg _ (m.map_eq e (t, y) ht)).trans h6).trans (congrArg _ h5.symm))

/-- Its slices at the regular points of the ends. -/
private theorem symmetry_map_of_notMem {e : κ} {t : ℝ} (ht : 0 < ε e * t)
    (ht' : ρ e < ε e * D.time δ e t) {y : (N e).Slice} (hy : y ∉ (N e).singular) :
    m.symmetry τ ((m.ends.endAt e).map (t, y)) =
      Official.turn (fun i x => τ (D.index e i) (timeCons (D.time δ e t) x)) y := by
  refine LinearIsometryEquiv.ext fun v => ?_
  show (m.turn _).symm (Official.turn τ _ (m.turn _ v)) = _
  rw [m.turn_map ht ht' hy, LinearIsometryEquiv.symm_apply_eq]
  set z : Over (N e).atlas := lift y
  have hz : (N e).atlas.IsRegularPoint z.index z.coord :=
    ⟨z.coord_mem, mem_regular_iff.1 ((lift_mem_regular_iff_notMem y).2 hy)⟩
  have h1 := (D.isPiece e).timeCons_mem ht' hz.1
  obtain ⟨U, k, hk, hU, hkx, hkr⟩ := exists_isFrameChange_toChosen P h1
  have h2 : A.IsRegularPoint (D.index e z.index) (timeCons (D.time δ e t) z.coord) :=
    ⟨h1, (D.isPiece e).isFree_iff.2 hz.2⟩
  have h3 : A.chart (D.index e z.index) (timeCons (D.time δ e t) z.coord) =
      (m.ends.endAt e).map (t, y) := ((D.isPiece e).chart_timeCons _ ht' hz.1).trans
    ((congrArg (fun y => D.collar e (_, y)) ((chart_coord z).trans (proj_lift y))).trans
      (m.map_eq e (t, y) ht).symm)
  have h4 := hτ.2.2 _ _ _ _ h2 (isRegularPoint_of_chart_eq h2 (Over.coord_mem _)
    (chart_chosen _ _).symm) (chart_chosen _ _).symm
  rw [← hkx, ← hk.apply_eq hU h2.2, hkx, hkr, chosen, h3] at h4
  have h5 := hkr ▸ hk.isRotation hU
  refine (quaternionTurn_mul_apply (hτ.2.1 _ _ (Over.coord_mem _)) h5 v).symm.trans
    (Eq.trans ?_ (quaternionTurn_mul_apply h5 (hτ.2.1 _ _ h1) v))
  exact congrArg (fun T => quaternionTurn T v) h4.symm

/-- Its slices on the ends. -/
private theorem symmetry_map {e : κ} {t : ℝ} (ht : 0 < ε e * t) (ht' : ρ e < ε e * D.time δ e t) :
    (fun y => m.symmetry τ ((m.ends.endAt e).map (t, y))) =
      Official.turn fun i x => τ (D.index e i) (timeCons (D.time δ e t) x) := by
  obtain ⟨b, hb⟩ : _ ∈ (N e).quaternions.automorphisms :=
    m.ends.slice_mem_automorphisms (m.symmetry_mem_automorphisms hτ) ht
  have h1 := (D.isPiece e).isBundleIso_slice (D.isPullBack e) (D.isPullBack e) hτ ht'
  obtain ⟨C, hC, hCm⟩ := exists_isConnection_carries h1 (N e).isConnection
  exact hb.ext_of_regular (isBundleMap_turn _ (N e).isOriented _ (N e).isConnection
    (N e).isConnection h1 hC hCm) fun z hz => m.symmetry_map_of_notMem hτ ht ht'
      ((lift_mem_regular_iff_notMem _).1 (lift_mem_regular_iff.2 hz))

end

/-- **Automorphisms of the bundle over the orbifold** are those of the bifold bundle. -/
theorem exists_symmetry_eq {U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : U ∈ m.bundle.automorphisms) :
    ∃ τ, P.IsBundleIso P τ ∧ m.symmetry τ = U := by
  obtain ⟨b, h⟩ := h
  have h1 := ((m.isBundleMap.symm m.isIsometry.isPositive).trans h).trans m.isBundleMap
  have h2 (x : Bifold A) : (m.matrix x)⁻¹ * m.matrix x = 1 := Matrix.nonsing_inv_mul _
    (m.isBundleMap.det_pos m.isIsometry.isPositive trivial).ne'.isUnit
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl,
    OpenPartialHomeomorph.refl_apply, id_eq, mul_one, h2] at h1
  obtain ⟨τ, hτ, hτU⟩ := exists_turn_eq ⟨_, h1⟩
  exact ⟨τ, hτ, funext fun x => LinearIsometryEquiv.ext fun v => by simp [symmetry, hτU]⟩

/-- The automorphisms carry the same connections to each other and have the same slices. -/
theorem exists_isBundleIso_of_isTurn {U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : Bifold A → PropertyP.FormSpace} (h : m.bundle.IsTurn m.bundle U b) :
    ∃ τ, P.IsBundleIso P τ ∧ (∀ {B B' : FrameOneForm A}, P.IsConnection B → P.IsConnection B' →
      (h.carry (m.read (B' - m.form)) = m.read (B - m.form) ↔ Carries τ B B')) ∧
        ∀ {e : κ} {t : ℝ}, 0 < ε e * t → ρ e < ε e * D.time δ e t →
          (fun y => U ((m.ends.endAt e).map (t, y))) =
            Official.turn fun i x => τ (D.index e i) (timeCons (D.time δ e t) x) := by
  obtain ⟨τ, hτ, rfl⟩ := m.exists_symmetry_eq ⟨b, h.isBundleMap⟩
  exact ⟨τ, hτ, fun hB hB' => funext_iff.trans (m.carry_read_iff hτ hB hB' h.isBundleMap),
    m.symmetry_map hτ⟩

/-- **Connections which are symmetric** over the orbifold are carried to each other by automorphisms
of the bifold bundle. -/
theorem areSymmetric_iff {G : ∀ e, Subgroup ((N e).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    {B B' : FrameOneForm A} (hB : P.IsConnection B) (hB' : P.IsConnection B')
    (h : ∃ C, ∀ x, ‖m.read (B - m.form) x‖ ≤ C) (h' : ∃ C, ∀ x, ‖m.read (B' - m.form) x‖ ≤ C) :
    m.bundle.AreSymmetric (m.ends.symmetries G) (m.read (B' - m.form)) (m.read (B - m.form)) ↔
      ∃ τ, P.IsBundleIso P τ ∧ Carries τ B B' ∧ m.symmetry τ ∈ m.ends.symmetries G := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, b, h1, h2⟩
    obtain ⟨τ, hτ, rfl⟩ := m.exists_symmetry_eq hU.1
    exact ⟨τ, hτ, (m.carry_read_iff hτ hB hB' h1.isBundleMap).1 (funext_iff.1 h2), hU⟩
  · rintro ⟨τ, hτ, h1, hU⟩
    obtain ⟨b, hb⟩ := hU.1
    have h2 := (m.carry_read_iff hτ hB hB' hb).2 h1
    refine ⟨_, hU, b, ⟨hb, ?_⟩, funext h2⟩
    obtain ⟨C, hC⟩ := h
    obtain ⟨C', hC'⟩ := h'
    refine ⟨C + C', fun x => ?_⟩
    rw [← sub_eq_iff_eq_add'.2 (h2 x).symm]
    refine (norm_sub_le _ _).trans (add_le_add (hC x) ?_)
    rw [norm_formMap_one]
    exact hC' x

section

variable [Finite κ] {G : ∀ e, Subgroup ((N e).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {𝔗 : ∀ e, Set (FrameZeroForm (N e).atlas)}
  (h𝔗 : ∀ e, ∀ σ ∈ 𝔗 e, (N e).bundle.IsBundleIso (N e).bundle σ)
  (hG : ∀ e u, u ∈ G e ↔ ∃ σ ∈ 𝔗 e, Official.turn σ = u)
include h𝔗 hG

/-- **Automorphisms of a bifold bundle** which far out on the ends belong to those in `𝔗` are the
symmetries of the orbifold. -/
theorem symmetry_mem_symmetries_iff {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ) :
    m.symmetry τ ∈ m.ends.symmetries G ↔ ∃ r, ∀ e t, r < ε e * t → ∃ σ ∈ 𝔗 e,
      ∀ i, ∀ x ∈ (N e).atlas.domain i, τ (D.index e i) (timeCons t x) = σ i x := by
  obtain ⟨c, hc⟩ := Finite.exists_le fun e => |ρ e| + |δ|
  have hc' (e : κ) : -c ≤ ρ e + δ ∧ ρ e + δ ≤ c ∧ ρ e ≤ c ∧ -c ≤ δ := by
    have h1 := hc e
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [neg_abs_le (ρ e), neg_abs_le δ, le_abs_self (ρ e), le_abs_self δ, abs_nonneg (ρ e),
        abs_nonneg δ]
  refine ⟨fun ⟨_, R, hR⟩ => ⟨|R| + c, fun e t ht => ?_⟩, fun ⟨r, hr⟩ =>
    ⟨m.symmetry_mem_automorphisms hτ, |r| + c, fun e t ht => ?_⟩⟩
  · obtain ⟨s, rfl, hs⟩ := D.exists_time_eq δ e t
    obtain ⟨-, h5, h6, -⟩ := hc' e
    have hs' : ρ e < ε e * D.time δ e s := by linarith [abs_nonneg R]
    have h7 := hR e s (by linarith [le_abs_self R])
    rw [m.symmetry_map hτ (by linarith [abs_nonneg R]) hs'] at h7
    obtain ⟨σ, hσ, h8⟩ := (hG e _).1 h7
    exact ⟨σ, hσ, fun i x => eq_of_turn_eq ((D.isPiece e).isBundleIso_slice (D.isPullBack e)
      (D.isPullBack e) hτ hs') (h𝔗 e σ hσ) h8.symm i⟩
  · obtain ⟨h4, h5, h6, h7⟩ := hc' e
    have hs := D.sign_mul_time δ e t
    rw [m.symmetry_map hτ (by linarith [abs_nonneg r]) (by linarith [abs_nonneg r])]
    obtain ⟨σ, hσ, h8⟩ := hr e (D.time δ e t) (by linarith [le_abs_self r])
    exact (hG e _).2 ⟨σ, hσ, funext fun p => congrArg quaternionTurn
      (h8 _ _ (Over.coord_mem _)).symm⟩

/-- **Connections which are symmetric** are carried to each other by automorphisms of the bifold
bundle which far out on the ends belong to those in `𝔗`. -/
theorem areSymmetric_read_iff {B B' : FrameOneForm A} (hB : P.IsConnection B)
    (hB' : P.IsConnection B') (h : ∃ C, ∀ x, ‖m.read (B - m.form) x‖ ≤ C)
    (h' : ∃ C, ∀ x, ‖m.read (B' - m.form) x‖ ≤ C) :
    m.bundle.AreSymmetric (m.ends.symmetries G) (m.read (B' - m.form)) (m.read (B - m.form)) ↔
      ∃ τ, P.IsBundleIso P τ ∧ Carries τ B B' ∧ ∃ r, ∀ e t, r < ε e * t → ∃ σ ∈ 𝔗 e,
        ∀ i, ∀ x ∈ (N e).atlas.domain i, τ (D.index e i) (timeCons t x) = σ i x :=
  (m.areSymmetric_iff hB hB' h h').trans (exists_congr fun _ => and_congr_right fun hτ =>
    and_congr_right fun _ => m.symmetry_mem_symmetries_iff h𝔗 hG hτ)

end

end BifoldEnds.Model

end FurtherProofs.Orbifold.Official
