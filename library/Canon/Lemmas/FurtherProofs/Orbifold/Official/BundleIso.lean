/-
Isomorphisms of bifold bundles over the orbifold of the atlas.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Transport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ChartMap
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Maps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Calculus

/-!
# Isomorphisms of bifold bundles

An isomorphism of two bifold bundles is one of the bundles of quaternion algebras over the orbifold.

## Main definition

* `turn τ`: the isomorphisms of the fibres.

## Main results

* `isBundleMap_turn`: they are a map of bundles.
* `turn_toSection`, `turn_toForm`: the sections and one-forms which correspond.
* `toForm_sub_eq`: the connections which correspond.
-/

open scoped Manifold ContDiff Topology Quaternion
open Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq)
open FurtherProofs.InstantonKnot.Official (frameCover quaternionTurn quaternionTurn_mul
  quaternionTurn_mul_apply quaternionTurn_one quaternionTurn_spinValue_of_mul star_formValue)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}

/-- An isomorphism of bifold bundles on the fibres over the points of the orbifold. -/
def turn (τ : FrameZeroForm A) (p : Bifold A) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  quaternionTurn (τ (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)))

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {P Q : BifoldBundle A} {τ : FrameZeroForm A} {B B' C C' : FrameOneForm A}

/-- On the manifold over the bifold an isomorphism which keeps the connections is a map of
bundles. -/
private theorem isBundleMap_over (hC : P.IsConnection C) (hB' : Q.IsConnection B')
    (hτ : P.IsBundleIso Q τ) (h : Carries τ C B') :
    (overQuaternions g hA hC).IsBundleMap (overQuaternions g hA hB') (.refl (Over A))
      (fun y => quaternionTurn (τ y.index y.coord)) (fun _ => 1) 0 := by
  have h0 (y : Over A) (i : Fin n) : mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (id : Over A → Over A) y
      ((overFrame g hA).frame i y) =
        ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • (overFrame g hA).frame l y := by
    rw [mfderiv_id]
    simp [Matrix.one_apply]
  refine InstantonKnot.Official.isBundleMap_of_isChartMap _ _ _ _ _ _ _ _
    ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun y _ => ⟨1, by simp, h0 y⟩⟩
    (fun _ => quaternionTurn_mul _) (fun y _ => h0 y) fun y _ => ?_
  let k := (frameCover (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
    fun i => hA i.1).first y
  have hk : k.1 = y.index := baseChart_over g hA y
  refine ⟨k, k, y.coord, id, τ y.index, ?_, ?_, fun μ => ?_⟩ <;> rw [hk]
  · exact y.mk_coord
  · have h1 : ∀ᶠ x in 𝓝 y.coord, x ∈ A.domain y.index :=
      (A.isOpen_domain y.index).mem_nhds y.coord_mem
    refine ⟨y.coord_mem, y.coord_mem, contDiffAt_id, (hτ.1 _).contDiffAt h1,
      .of_forall fun _ => rfl, h1.mono (hτ.2.1 _), h1.mono fun x hx q => ?_⟩
    refine (quaternionTurn_one _).trans (Eq.trans ?_
      (congrArg (quaternionTurn (τ y.index x)) (quaternionTurn_one q).symm))
    show quaternionTurn (τ (Over.mk y.index x).index (Over.mk y.index x).coord) q = _
    rw [Over.index_mk, Over.coord_mk hx]
  · rw [jacobian_id]
    refine (congrArg (· * τ y.index y.coord) ?_).trans (h y.index y.coord y.coord_mem μ)
    simp [Matrix.one_apply, overForm, zero_smul_end3]

/-- Isomorphisms commute with the changes of frames along moves. -/
private theorem mul_rotation (hτ : P.IsBundleIso Q τ) {m : Move 𝓘(ℝ, Coord n) (Bifold A)}
    {y : Over A} (hy : y ∈ (move m).source) :
    τ (Over.index (move m y)) (Over.coord (move m y)) * rotation P m y =
      rotation Q m y * τ y.index y.coord := by
  have h1 (y : Over A) : ContinuousAt (fun z : Over A => τ z.index z.coord) y := by
    have h1 : ContinuousAt (fun z : Over A => τ y.index z.coord) y :=
      ((hτ.1 _).continuousOn.continuousAt ((A.isOpen_domain _).mem_nhds y.coord_mem)).comp
        Over.contMDiff_coord.continuous.continuousAt
    refine h1.congr ?_
    filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl] with z hz
    rw [show z.index = y.index from hz]
  have h2 : (𝓝[regular] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dense_regular y)
  refine tendsto_nhds_unique ((((h1 (move m y)).comp ((move m).continuousAt hy)).tendsto.mono_left
    nhdsWithin_le_nhds).mul (tendsto_transition P hy)) (((tendsto_transition Q hy).mul
      ((h1 y).tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((move m).open_source.mem_nhds hy)]
    with z hz hz'
  have h3 {z : Over A} (hz : z ∈ regular) : A.IsRegularPoint z.index z.coord :=
    ⟨z.coord_mem, mem_regular_iff.1 hz⟩
  exact hτ.2.2 _ _ _ _ (h3 hz) (h3 ((move_mem_regular_iff m hz').2 hz)) (proj_move m hz').symm

/-- **An isomorphism of bifold bundles** is a map of the bundles over the orbifold.  The frames
agree, and the reference connections differ by a one-form. -/
theorem isBundleMap_turn (hB : P.IsConnection B) (hB' : Q.IsConnection B') (hτ : P.IsBundleIso Q τ)
    (hC : P.IsConnection C) (h : Carries τ C B') :
    (quaternionBundle g ho hA hB).IsBundleMap (quaternionBundle g ho hA hB') (.refl (Bifold A))
      (turn τ) (fun _ => 1) (toForm g hA (C - B)) := by
  have h1 := isBundleMap_over g hA hC hB' hτ h
  have h2 := pullForm_toForm g ho hA (isOneForm_sub hC hB)
  refine IsInvariant.isBundleMap_of_equivariant (isInvariant_overQuaternions g ho hA hB')
    (isInvariant_overQuaternions g ho hA hB) (fun _ _ => quaternionTurn_mul _)
    (fun _ _ => quaternionTurn_mul _) (W := fun y : Over A => quaternionTurn (τ y.index y.coord))
    (h2.symm ▸ { h1 with
      isCovered := ?_
      re_eq_zero := fun _ _ => FlatModel.spin_re _
      deriv_comp := fun {y φ} i hy hφ => ?_ }) fun m y v hy => ?_
  · intro k l y hy hk hl
    have h3 := h1.isCovered k l y hy hk hl
    unfold InstantonKnot.MetricBundle.readMap at h3 ⊢
    simpa only [turn_overQuaternions] using h3
  · have h3 := h1.deriv_comp i hy hφ
    have h4 := InstantonKnot.Official.deriv_quaternionBundle (I := 𝓘(ℝ, Coord n)) (overMetric g)
      (isOriented_overAtlas A) (fun i => hA i.1) (isConnection_overForm hB)
        (isConnection_overForm hC) i
    exact eq_sub_of_add_eq ((h4 _ y).symm.trans (h3.trans (by simp [Ring.lie_def])))
  · obtain ⟨U, ψ, k, hk, hU, -, hr, -⟩ := exists_isFrameChange_move P hy rfl
    obtain ⟨U', ψ', k', hk', hU', -, hr', -⟩ := exists_isFrameChange_move Q hy rfl
    have h3 := hτ.2.1 _ _ (Over.coord_mem y)
    have h4 := hτ.2.1 _ _ (Over.coord_mem (move m y))
    rw [← quaternionTurn_mul_apply h4 (hr ▸ hk.isRotation hU),
      ← quaternionTurn_mul_apply (hr' ▸ hk'.isRotation hU') h3, mul_rotation hτ hy]

/-- **Sections which correspond** under an isomorphism. -/
theorem turn_toSection (hτ : P.IsBundleIso Q τ) {γ γ' : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (h : ∀ i, ∀ x ∈ A.domain i, γ' i x * τ i x = τ i x * γ i x) (p : Bifold A) :
    turn τ p (toSection γ p) = toSection γ' p :=
  quaternionTurn_spinValue_of_mul (hτ.2.1 _ _ (Over.coord_mem (lift p : Over A)))
    (hγ.2.2.1 _ _) (h _ _ (Over.coord_mem (lift p : Over A)))

/-- **One-forms which correspond** under an isomorphism. -/
theorem turn_toForm (hτ : P.IsBundleIso Q τ) {b b' : FrameOneForm A} (hb : P.IsOneForm b)
    (h : ∀ i, ∀ x ∈ A.domain i, ∀ μ, b' i x μ * τ i x = τ i x * b i x μ) (p : Bifold A)
    (j : Fin n) : turn τ p (toForm g hA b p j) = toForm g hA b' p j := by
  set y : Over A := lift p
  refine (congrArg (turn τ p) (toForm_over g hA (overForm b) y j)).trans
    ((quaternionTurn_spinValue_of_mul (hτ.2.1 _ _ y.coord_mem) (star_formValue
      (b := overForm b) (fun i => hb.2.2.1 i.1) _ _ _) ?_).trans
        (toForm_over g hA (overForm b') y j).symm)
  refine (congrArg (· * τ y.index y.coord) (formValue_over (overForm b') y _)).trans
    (Eq.trans ?_ (congrArg (τ y.index y.coord * ·) (formValue_over (overForm b) y _)).symm)
  dsimp only
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by
    rw [smul_mul_end3, mul_smul_end3]
    exact congrArg _ (h _ _ y.coord_mem μ)

/-- **Connections which correspond** under an isomorphism. -/
theorem toForm_sub_eq (hτ : P.IsBundleIso Q τ) (hC : P.IsConnection C) (hB' : Q.IsConnection B')
    (hC' : Q.IsConnection C') (h : Carries τ C B') {D : FrameOneForm A} (hD : P.IsConnection D) :
    Carries τ D C' ↔ toForm g hA (D - B) = fun p =>
      formMap 1 ((turn τ p).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm g hA (C' - B') p) +
        toForm g hA (C - B) p := by
  have h1 (b' : FrameOneForm A) : (toForm g hA (D - B) = fun p =>
      formMap 1 ((turn τ p).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm g hA b' p) + toForm g hA (C - B) p) ↔
        ∀ p j, turn τ p (toForm g hA (D - C) p j) = toForm g hA b' p j := by
    rw [← sub_add_sub_cancel D C B, toForm_add, funext_iff]
    refine forall_congr' fun p => (add_left_inj _).trans (PiLp.ext_iff.trans
      (forall_congr' fun j => ?_))
    rw [formMap_apply_eq, LinearIsometryEquiv.eq_symm_apply]
    simp [Matrix.one_apply]
  have h2 {D' : FrameOneForm A} (h' : Carries τ D D') (p : Bifold A) (j : Fin n) :
      turn τ p (toForm g hA (D - C) p j) = toForm g hA (D' - B') p j := by
    refine turn_toForm g hA hτ (isOneForm_sub hD hC) (fun i x hx μ => ?_) p j
    exact (sub_mul _ _ _).trans ((congrArg₂ (· - ·) (h' i x hx μ) (h i x hx μ)).trans
      ((sub_sub_sub_cancel_right _ _ _).trans (mul_sub _ _ _).symm))
  rw [h1]
  refine ⟨h2, fun e => ?_⟩
  have h3 := carries_carriedForm (B := D) hτ
  have h4 := ofForm_toForm g hA (isOneForm_sub (isConnection_carriedForm hτ hD) hB')
  rw [show toForm g hA (carriedForm τ D - B') = toForm g hA (C' - B') from
    funext fun p => PiLp.ext fun j => (h2 h3 p j).symm.trans (e p j),
    ofForm_toForm g hA (isOneForm_sub hC' hB'), sub_left_inj] at h4
  exact h4 ▸ h3

end FurtherProofs.Orbifold.Official
