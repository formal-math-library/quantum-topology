/-
The walls of a cube of links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsPart
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeSheets
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeWalls
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.GivenWalls
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InCubeExists
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.NeckWalls
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Steps
import Canon.Lemmas.FurtherProofs.SplitCircles.EvenSlices

/-!
# The walls of a cube

There is one bundle over the orbifold of all changes of a cube of links which has the links and the
necks round two changes as walls.  Its metric is a product near each of them.  The walls of the last
links may be given, in a metric in which the time runs faster or slower.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_necks_of_speed`
* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_necks`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace SplitCircles

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}

private theorem isClopenOnStratumAt_of_remodel {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] (c : ModelChange I I')
    (F : QuaternionBundle T) {U : Set M} {x : M}
    (h : IsClopenOnStratumAt (X := Remodel c M) I' U x) : IsClopenOnStratumAt I U x :=
  let ⟨_, he⟩ := F.isIdentification_remodel c x trivial
  h.preimage he.toIsLift

/-- Walls do not depend on the perturbations of their slices. -/
private theorem exists_wall_of_eq [I.Boundaryless] {D N : SliceDatum (𝓡 3)}
    {T' : MetricFrame (𝓡 3) D.Slice 3} {B : QuaternionBundle T'}
    {S S' : letI := borel D.Slice; haveI : BorelSpace D.Slice := ⟨rfl⟩; SliceTerm B}
    (hN : N = { Slice := D.Slice, frame := T', bundle := B, term := S' })
    (w : Wall F { Slice := D.Slice, frame := T', bundle := B, term := S } r) :
    ∃ w' : Wall F N r, w'.metric = w.metric ∧ w'.core = w.core ∧ w'.place = w.place := by
  subst hN
  exact ⟨{ w with }, rfl, rfl, rfl⟩

end

section

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

/-- The inside of a wall is a part with this wall. -/
private theorem nonempty_wallPart {D : SliceDatum (𝓡 3)} [Nonempty D.Slice] (J : Wall F D r)
    (hr : 0 ≤ r) {κ : ℝ} (hκ : 0 < κ) {f : M → ℝ} (hJ : ∀ x, J.place x = κ * f x)
    (hf : IsCompact {x | f x ≤ 0}) (hV : ∀ V : Set M,
      (∀ x, f x < (r + 3) / κ → IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) V x) →
      (∃ x ∈ V, f x < (r + 3) / κ) → ∃ x ∈ V, |f x| < (r + 3) / κ) :
    Nonempty (WallPart (fun _ : Unit => J) fun _ => 1) := by
  have h1 (t : ℝ) (x : M) : (∀ _ : Unit, 1 * J.place x < t) ↔ f x < t / κ := by
    rw [forall_const, one_mul, hJ, lt_div_iff₀' hκ]
  refine WallPart.nonempty (fun _ : Unit => J) hr (fun _ => one_mul 1)
    (fun a b h => absurd (Subsingleton.elim a b) h)
    (fun a b _ h => absurd (Subsingleton.elim a b) h) ?_ fun U hU ⟨x, hxU, hx⟩ => ?_
  · have h2 : {x | ∀ _ : Unit, 1 * J.place x ≤ 0} = {x | f x ≤ 0} := by
      ext x
      show (∀ _ : Unit, 1 * J.place x ≤ 0) ↔ f x ≤ 0
      rw [forall_const, one_mul, hJ]
      exact ⟨fun h => nonpos_of_mul_nonpos_right h hκ, mul_nonpos_of_nonneg_of_nonpos hκ.le⟩
    exact h2 ▸ hf
  · obtain ⟨p, hp, hp'⟩ := hV U (fun p hp => hU p ((h1 _ p).2 hp)) ⟨x, hxU, (h1 _ x).1 hx⟩
    refine ⟨p, hp, (h1 _ p).2 ((le_abs_self _).trans_lt hp'), (), ?_⟩
    have h2 := (neg_le_abs (f p)).trans_lt hp'
    rw [lt_div_iff₀' hκ] at h2
    exact (by linarith : -(r + 3) < κ * f p).trans_eq ((hJ p).symm.trans (one_mul _).symm)

end

variable {N : ℕ} {X : SaddleCube N}
  (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))
  (R : X.Realization 5) {ε m : Fin N → ℝ} {c : Fin N → ZMod 3} {Ψ : Fin N → Circle × ℂ → S3}
  {ρ : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (hm : ∀ k, 1 ≤ m k)
  (hΨ : ∀ k v, IsHost (R.slice v).bundle sphereFrame (R.equations.cone v) (R.homeo v) (ε k) (m k)
    (Ψ k))
  (hρ : ∀ k, IsTongueEnd (X.ball k ∘ Knot.saddleTurn (c k)) (ε k) (m k) (Ψ k) (ρ k))
  (hd : ∀ k, ∀ l ≠ k, Disjoint (range (Ψ k)) (X.ball l '' closedBall 0 (3 / 2)))
  {O : Fin N → Set (Circle × ℂ)} (hO : ∀ k, IsOpen (O k)) (hO' : ∀ k, IsPreconnected (O k))
  (hO₀ : ∀ k, {x | x.2 = 0} ⊆ O k) (hO₁ : ∀ k, tonguePoint (ε k) '' closedBall 0 1 ⊆ O k)
include hm hΨ hρ hd hO hO' hO₀ hO₁

/-- **The walls of a cube with given walls of the last links.**  Let the time have the speed `κ` in
the metric `G₀`, and let the walls `w v` for this metric lie along the links of a set `B`, which
show the pictures `0` and `1`.  Then there is a bundle `F` with all links and necks as walls which
has changed only on a compact set `Q`, off these links, so that it has the given walls. -/
theorem SaddleCube.Realization.exists_necks_of_speed {κ : ℝ × S3 → ℝ} (hκ : X.IsSpeed 4 κ)
    {G₀ : R.frame.Stretch}
    (hG₀ : ∀ p : ℝ × S3, G₀.toFun p = 1 + (κ p - 1) • Matrix.single 0 0 1) :
    ∃ (s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯) (hs : X.AreSteps s), ∀ ⦃r : ℝ⦄, 0 ≤ r →
      ∀ ⦃B : Set (Fin N → Fin 6)⦄, (∀ v ∈ B, ∀ i, (v i : ℕ) ≤ 1) →
      ∀ w : ∀ v : B, Wall ((R.bundle.stretch G₀).remodel c₀) (R.slice (pictures v.1)).datum r,
      (∀ v (p : ℝ × S3), (w v).place p = 4 * (r + 4) * (p.1 - (R.withSteps hs).graph v.1 p.2)) →
      (∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (w v).map p =
        ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2)) →
      (∀ v (p : ℝ × S3), p ∈ (w v).core → |p.1 - (R.withSteps hs).graph v.1 p.2| < 1) →
      ∃ (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
          (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4)
        (F : QuaternionBundle T) (V : _) (K : ∀ v, Wall F (R.slice (pictures v)).datum r)
        (G : _) (C : _) (f : _) (Q : _), R.AreWalls hs (fun k => Ψ k '' O k) V K G C f ∧
          F.IsEquivalence ((R.bundle.stretch G₀).remodel c₀) (.refl _) (fun x => (V x).symm) Q ∧
          ∀ v : B, (K v).IsReplica (w v) (.refl _) Q := by
  choose U hU hXU hN using fun z : Fin N × Fin 4 => R.exists_isNeck (hm z.1) (hΨ z.1) (hρ z.1)
    (hd z.1) (hO z.1) (hO' z.1) (hO₀ z.1) (hO₁ z.1) z.2
  obtain ⟨s, hs, hsU⟩ := X.exists_areSteps (O := fun k => ⋂ j, U (k, j))
    (fun k => isOpen_iInter_of_finite fun j => hU (k, j)) fun k => subset_iInter fun j => hXU (k, j)
  obtain ⟨α, hα⟩ := exists_isNarrow N 5
  obtain ⟨G, φ, hG⟩ := R.exists_isTurned hs (half_pos hα.pos) hκ
  choose δ₀ hδ₀ hN using fun z => hN z (s z.1) (hs.mem_Icc z.1)
    (fun y hy => (hs.eventually_eq_one z.1).self_of_nhdsSet y hy) fun y hy => hsU z.1 y fun h =>
      hy (mem_iInter.1 h z.2)
  obtain ⟨δ, ⟨hδ'', hδ'⟩, hδ : 0 < δ⟩ := ((((Filter.eventually_all.2 fun z =>
    eventually_le_nhds (hδ₀ z)).and
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  choose D c n f h using fun z => hN z δ hδ (hδ'' z)
  choose T' B V' A n' W hT' hV' hB hW using fun z => (h z).exists_isSheeted hs hα.pos hG hδ
    (by linarith)
  have hH (z) {η : ℝ} (hη : 0 < η) : ∃ (H : FloerSlice)
      (S : letI := borel (D z).Slice; haveI : BorelSpace (D z).Slice := ⟨rfl⟩; SliceTerm (B z)),
      H.datum = { Slice := (D z).Slice, frame := T' z, bundle := B z, term := S } ∧
        H.datum.term.bound ≤ η ∧ H.IsEven := by
    obtain ⟨h1, h2, ⟨Q, a, b, q, U', hQ, hq⟩, h3, w, hw, hw0⟩ := (h z).isSplitSlice
    obtain ⟨H, S, h4, h5, h6, -⟩ := hq.exists_isEven hQ h3 hw hw0 (hT' z) (hV' z) (hB z) hη
    exact ⟨H, S, h4, h5, h6⟩
  choose _ S _ _ _ using fun z => hH z one_pos
  refine ⟨s, hs, fun r hr B hB w hwp hwm hwc => ?_⟩
  obtain ⟨T, F, V, Q, J, hF, hQ, hJc, hJp⟩ := R.exists_walls_of_necks (r := r) (S := S) hs hα hδ hδ'
    (fun z l hl => (hd z.1 l hl).mono_left (image_subset_range _ _)) h (fun z => hW z (S z))
      (by linarith)
  choose J' hJc' hJp' _ using fun z => (J z).exists_remodel c₀
  obtain ⟨Q', K, hF', hK, hKm, hKQ, hKw⟩ := hG.exists_walls c₀ hs hG₀ hF (fun p hp => (hQ p hp).1)
    (by linarith) hB (fun v => ⟨hwp v, fun {p} => hwc v p⟩) hwm
  have hT := (R.bundle.toMetricBundle.agreesAlong_stretch G).symm
  have hTF := QuaternionBundle.isPositive_isCovered_remodel c₀ (F := R.bundle) (F' := F) (V := V)
    (by simpa using hT.isPositive.trans hF.isPositive)
    (by simpa using hT.isCovered.trans hF.isCovered)
  -- the places of the necks
  have h0 (z : Fin N × Fin 4) : eventTime z.1 z.2.succ ≤ eventTime z.1 z.2.castSucc := by
    linarith [eventTime_add_period_le (i := z.1) z.2.castSucc_lt_succ, twenty_le_period 5 z.1]
  have h1 (z) {p : ℝ × S3} (hp : f z p < δ) : p.1 ∈ Ioo (eventTime z.1 z.2.succ - 4)
      (eventTime z.1 z.2.castSucc + 5) ∧ p.2 ∈ Ψ z.1 '' O z.1 := by
    have h2 := (h z).mem_Ioo hp
    have h3 := mul_le_of_le_one_left (sub_nonneg.2 (h0 z)) (hs.mem_Icc z.1 p.2).2
    exact ⟨⟨h2.1, h2.2.trans_le (by linarith)⟩, (h z).mem hp⟩
  have h2 (z) {x : ℝ × S3} (hx : x ∈ (J' z).core) : |f z x| < δ / 2 := hJc z x (hJc' z ▸ hx)
  choose κ hκ hJp using hJp
  have h3 (z) (x : ℝ × S3) : (J' z).place x = κ z * f z x := (congrFun (hJp' z) x).trans (hJp z x)
  have h4 (z) {p : ℝ × S3} (hp : p ∈ (J' z).core ∨ (J' z).place p ≤ 0) : f z p < δ :=
    hp.elim (fun hp => by linarith [le_abs_self (f z p), h2 z hp]) fun hp =>
      (nonpos_of_mul_nonpos_right (h3 z p ▸ hp) (hκ z)).trans_lt hδ
  refine ⟨T.remodel c₀, F.remodel c₀, V, K, fun z => (J' z).metric, fun z => (J' z).core,
    fun z => (J' z).place, Q', ⟨hTF.1, hF.map_mul, hTF.2,
      fun v x hx => hF.lift_eq (hKQ v x hx), fun p hp => ?_,
      fun v => (hK v).place_eq, hKm, fun v p => (hK v).abs_lt_one,
      fun v w hvw => (hK v).areApart (hK w) hr fun p => ?_, fun z p hp => h1 z (h4 z hp),
      fun z p hp hp' => ?_, fun η hη => ?_⟩, hF', hKw⟩
  · obtain ⟨z, hz⟩ := (hQ p (not_not.1 fun h => hp (hF.lift_eq h))).2
    exact ⟨z, h1 z (by linarith [le_abs_self (f z p)])⟩
  · linarith [(R.withSteps hs).graph_add_two_le v w hvw p.2]
  · have h6 := (h z).le_neg hp hp'
    refine ⟨fun h7 => ?_, (h3 z p).trans_lt (mul_neg_of_pos_of_neg (hκ z) (by linarith))⟩
    linarith [neg_abs_le (f z p), h2 z h7]
  choose H S' hHD hHη hHe using fun z => hH z hη
  choose J₀ hJ₀ hJ₀c hJ₀p using fun z => exists_wall_of_eq (hHD z) (J' z)
  have h5 (z) : (J₀ z).LiesIn {p : ℝ × S3 | p.1 ∈ Ioo (eventTime z.1 z.2.succ - 4)
      (eventTime z.1 z.2.castSucc + 5) ∧ p.2 ∈ Ψ z.1 '' O z.1} :=
    .of_place_nonpos fun p hp => h1 z (h4 z (by rwa [← hJ₀c, ← hJ₀p]))
  have h6 (z : Fin N × Fin 4) {y : S3} (hy : y ∈ Ψ z.1 '' O z.1) (l) (hl : l ≠ z.1) :
      y ∉ X.ball l '' Metric.ball 0 (3 / 2) := fun h => disjoint_left.1 (hd z.1 l hl)
    (image_subset_range _ _ hy) (image_mono ball_subset_closedBall h)
  refine ⟨H, J₀, fun z => ⟨hHe z, hHη z⟩, fun z => ⟨hJ₀ z, hJ₀c z, hJ₀p z⟩, fun z v hv =>
    (h5 z).areApart_of_isAlong (hK v) hr (by simp) fun p hp => ?_, fun z v hv hv' =>
    (h5 z).areApart_of_isAlong (hK v) hr abs_one fun p hp => ?_, fun z => ?_⟩
  · linarith [R.graph_add_one_le hs hp.1.1 (h6 z hp.2) hv]
  · linarith [R.add_one_le_graph hs hp.1.2 (h6 z hp.2) hv hv']
  -- the inside of a neck
  have h7 (z) (x : ℝ × S3) : (J₀ z).place x = κ z * f z x := (congrFun (hJ₀p z) x).trans (h3 z x)
  obtain ⟨u⟩ : Nonempty (H z).datum.Slice := (H z).connectedSpace.toNonempty
  have h10 : (r + 3) / κ z ≤ δ := by
    have h10 : (r + 3, u) ∈ (J₀ z).map.source := by
      rw [(J₀ z).source_eq]
      exact ⟨⟨by linarith, by linarith⟩, trivial⟩
    have h11 := h2 z (hJ₀c z ▸ (J₀ z).target_subset ((J₀ z).map.map_source h10))
    have h12 : r + 3 = κ z * _ := ((J₀ z).place_map h10).symm.trans (h7 z _)
    rw [div_le_iff₀' (hκ z), h12]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (f z ((J₀ z).map (r + 3, u)))])
      (hκ z).le
  have : Nonempty (H z).datum.Slice := ⟨u⟩
  exact nonempty_wallPart (J₀ z) hr (hκ z) (h7 z) (h z).isCompact fun U hU hx =>
    (h z).exists_abs_lt (δ' := (r + 3) / κ z) (V := U) (div_pos (by linarith) (hκ z)) h10
      (fun p hp => isClopenOnStratumAt_of_remodel c₀ F (hU p hp)) hx

/-- **The walls of a cube** exist. -/
theorem SaddleCube.Realization.exists_necks {r : ℝ} (hr : 0 ≤ r) :
    ∃ (s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯) (hs : X.AreSteps s)
      (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
        (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4)
      (F : QuaternionBundle T) (V : _) (K : ∀ v, Wall F (R.slice (pictures v)).datum r)
      (G : _) (C : _) (f : _), R.AreWalls hs (fun k => Ψ k '' O k) V K G C f := by
  obtain ⟨s, hs, h⟩ := R.exists_necks_of_speed c₀ hm hΨ hρ hd hO hO' hO₀ hO₁ (X.isSpeed_one 4)
    (G₀ := 1) fun p => by
      rw [sub_self, zero_smul, add_zero]
      rfl
  have h0 (v : (∅ : Set (Fin N → Fin 6))) : False := v.2
  obtain ⟨T, F, V, K, G, C, f, -, h, -⟩ := h hr (B := ∅) (fun v hv => (h0 ⟨v, hv⟩).elim)
    (fun v => (h0 v).elim) (fun v => (h0 v).elim) (fun v => (h0 v).elim) fun v => (h0 v).elim
  exact ⟨s, hs, T, F, V, K, G, C, f, h⟩

end FurtherProofs.SingularCube
