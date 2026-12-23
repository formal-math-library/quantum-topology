/-
Automorphisms over an orbifold as automorphisms of a bifold bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentityLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BundleIso
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Group

/-!
# Automorphisms over the orbifold

A bifold bundle with a connection is a bundle of quaternion algebras over the orbifold.  Each
automorphism of the latter consists of rotations of the frames in the charts.  They are smooth also
at the singular points, so they are an automorphism of the bifold bundle.

## Main results

* `exists_isConnection_carries`: isomorphisms carry the connections to all connections.
* `exists_turn_eq`: automorphisms over the orbifold are automorphisms of the bifold bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb InstantonWeb.FlatModel GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (imAction_apply isRotation_of_lifts quaternionTurn
  quaternionTurn_eq quaternionTurn_mul quaternionTurn_of_lifts)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- The automorphisms of the quaternions belong to rotations. -/
private theorem exists_quaternionTurn_eq {e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (he : ∀ p q, e (p * q) = e p * e q) : ∃ T, IsRotation T ∧ quaternionTurn T = e := by
  obtain ⟨g, -, hg⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
    (τ := fun _ => e) (fun _ => he) fun _ => contDiffOn_const
  obtain ⟨h1, h2⟩ := hg 0 trivial
  have h3 := liftsRotation_conjTurn h1
  have h4 := isRotation_of_lifts h3
  refine ⟨_, h4, LinearIsometryEquiv.ext fun p => ?_⟩
  rw [quaternionTurn_of_lifts h4 h3, h2, Quaternion.inv_def]
  simp [Quaternion.normSq_eq_norm_mul_self, h1]

/-- An endomorphism of the quaternions on the imaginary ones. -/
private def imPart (e : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : End3 := vecPartCLM ∘L e ∘L imQuaternionCLM

private theorem quaternionTurn_imQuaternion {T : End3} (hT : IsRotation T)
    (v : EuclideanSpace ℝ (Fin 3)) : quaternionTurn T (imQuaternion v) = imQuaternion (T v) := by
  rw [quaternionTurn_eq hT, imAction_apply, im_re, Quaternion.coe_zero, zero_add,
    imQuaternion_injective (imQuaternion_vecPart (im_re v))]

private theorem imPart_mul {e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {T R : End3} (hT : IsRotation T)
    (hR : IsRotation R)
    (he : ∀ p, e (quaternionTurn T p) = quaternionTurn T (quaternionTurn R p)) :
    imPart (e : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) * T = T * R := by
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  show imQuaternion (vecPart (e (imQuaternion (T v)))) = imQuaternion (T (R v))
  rw [← quaternionTurn_imQuaternion hT, he, quaternionTurn_imQuaternion hR,
    quaternionTurn_imQuaternion hT, imQuaternion_vecPart (im_re _)]

private theorem conj_mul {R S T U : End3} (hT : star T * T = 1) (h : S * T = T * R) :
    star (T * U) * S * (T * U) = star U * R * U := by
  rw [star_mul, mul_assoc, mul_assoc, ← mul_assoc S, h, mul_assoc T, ← mul_assoc (star T), hT,
    one_mul, ← mul_assoc]

/-- A function is smooth if near each point a smooth function has the same values at this point and
at the free points. -/
private theorem contDiffOn_of_isFree {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Finset (Fin n)} {D : Set (Coord n)} {f : Coord n → F}
    (h : ∀ x ∈ D, ∃ V G, IsOpen V ∧ x ∈ V ∧ V ⊆ D ∧ ContDiffOn ℝ ∞ G V ∧ G x = f x ∧
      ∀ r ∈ V, IsFree T r → G r = f r) : ContDiffOn ℝ ∞ f D := fun x hx => by
  obtain ⟨V, G, hV, hxV, hVD, hG, -, h1⟩ := h x hx
  refine ((hG.contDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hV.mem_nhds hxV] with y hy
  obtain ⟨V', G', hV', hyV', -, hG', h2, h3⟩ := h y (hVD hy)
  exact h2.symm.trans (eqOn_of_isFree (hV.inter hV') (hG'.continuousOn.mono inter_subset_right)
    (hG.continuousOn.mono inter_subset_left)
      (fun r hr hf => (h3 r hr.2 hf).trans (h1 r hr.1 hf).symm) ⟨hy, hyV'⟩)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M K}
  {P : BifoldBundle A} {i : A.Index} {x : Coord n}

omit [LindelofSpace M] [T2Space M] in
/-- Each connection is the image of one under an isomorphism. -/
theorem exists_isConnection_carries {Q : BifoldBundle A} {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ) {C : FrameOneForm A} (hC : Q.IsConnection C) :
    ∃ D, P.IsConnection D ∧ Carries τ D C := by
  have hσ := isBundleIso_star hτ
  have h1 := carries_symm hσ.1 hσ.2.1 (Marking.carries_carriedForm hσ (B := C))
  simp only [star_star] at h1
  exact ⟨_, Marking.isConnection_carriedForm hσ hC, h1⟩

private theorem isRotation_turnChosen (hx : x ∈ A.domain i) : IsRotation (turnChosen P i x) := by
  obtain ⟨V, t, ht, hV, -, htc⟩ := exists_isFrameChange_toChosen P hx
  exact htc ▸ ht.isRotation hV

private theorem turnChosen_of_isFree (hx : x ∈ A.domain i) (hf : IsFree (A.axes i) x) :
    turnChosen P i x = P.transition i (chosen i x).index x (chosen i x).coord := by
  obtain ⟨V, t, ht, hV, htx, htc⟩ := exists_isFrameChange_toChosen P hx
  rw [← htc, ht.apply_eq hV hf, htx]

private theorem isRotation_rotation (P : BifoldBundle A) (y : Over A) :
    IsRotation (rotation P (base y) (lift (proj y))) := by
  obtain ⟨U, ψ, k, hk, hU, -, hr, -⟩ := exists_isFrameChange_move P (lift_mem_source y) rfl
  exact hr ▸ hk.isRotation hU

variable {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {B : FrameOneForm A} {hB : P.IsConnection B} {U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {R : Bifold A → End3}

include g ho hA hB in
/-- The frames at a chosen point are not changed. -/
private theorem rotation_lift (p : Bifold A) :
    rotation P (base (lift p : Over A)) (lift (proj (lift p : Over A))) = 1 := by
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  rw [← quaternionTurn_imQuaternion (isRotation_rotation P _), proj_lift]
  exact (isInvariant_overQuaternions g ho hA hB).apply_lift p _

variable {b : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (hb : (quaternionBundle g ho hA hB).IsBundleMap (quaternionBundle g ho hA hB) (.refl (Bifold A))
    U (fun _ => 1) b) (hR : ∀ p, IsRotation (R p)) (hU : ∀ p, quaternionTurn (R p) = U p)
include hb hR hU

/-- The rotations of an automorphism on the manifold over the bifold. -/
private theorem exists_over (p : Bifold A) : ∃ S : Over A → End3,
    ∀ᶠ y in 𝓝 (lift p : Over A), ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, End3) ∞ S y ∧
      (y ∈ insert (lift p) regular → S y * rotation P (base y) (lift (proj y)) =
        rotation P (base y) (lift (proj y)) * R (proj y)) := by
  have hm := (isInvariant_overQuaternions g ho hA hB).isBundleMap fun _ _ => quaternionTurn_mul _
  obtain ⟨e, W, C, c, he⟩ := hb.exists_lift (x := p) trivial
  have h1 := ((hm.symm (isPositive_coverFrame _)).trans he.isBundleMap).trans hm
  let ρ (y : Over A) := quaternionTurn (rotation P (base y) (lift (proj y)))
  refine ⟨fun y => imPart (((ρ y).symm.trans (W y)).trans (ρ (e y)) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), ?_⟩
  filter_upwards [he.toIsLift.eventuallyEq_id he.derivMatrix_eq,
    e.open_source.mem_nhds he.lift_mem_source] with y hy hye
  have h2 := h1.isCovered _ _ y ⟨⟨trivial, hye⟩, trivial⟩ ((overFrame g hA).mem_source_index _)
    ((overFrame g hA).mem_source_index _)
  refine ⟨contMDiffAt_const.clm_comp ((h2.congr_of_eventuallyEq (.of_forall fun z => ?_)).clm_comp
    contMDiffAt_const), fun hr => imPart_mul (isRotation_rotation P y) (hR _) fun q => ?_⟩
  · rw [InstantonKnot.MetricBundle.readMap, turn_overQuaternions, turn_overQuaternions]
    rfl
  · show ρ (e y) (W y ((ρ y).symm (ρ y q))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, hy, (he.apply_eq hye hr).1, hU]
    rfl

/-- Near each point of a chart the rotations of an automorphism are smooth. -/
private theorem exists_eq_of_isFree (hx : x ∈ A.domain i) :
    ∃ V G, IsOpen V ∧ x ∈ V ∧ V ⊆ A.domain i ∧ ContDiffOn ℝ ∞ G V ∧
      G x = star (turnChosen P i x) * R (A.chart i x) * turnChosen P i x ∧
      ∀ r ∈ V, IsFree (A.axes i) r →
        G r = star (turnChosen P i r) * R (A.chart i r) * turnChosen P i r := by
  obtain ⟨p, hp⟩ : ∃ p : Bifold A, p = A.chart i x := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ := exists_over hb hR hU p
  obtain ⟨V, t, ht, hV, htx, htc⟩ := exists_isFrameChange_toChosen P hx
  let y (r : Coord n) : Over A := Over.mk (chosen i x).index (toChosen i x r)
  have hy : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ y V :=
    (Over.contMDiffOn_mk _).comp ht.isLift.2.2.2.1.contMDiffOn ht.isLift.2.2.1
  have hyx : y x = lift p := by
    show Over.mk _ (toChosen i x x) = _
    rw [htx, Over.mk_coord, hp]
    rfl
  have h1 := (hy.continuousOn.continuousAt (ht.isLift.1.mem_nhds hV)).tendsto
  rw [hyx] at h1
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1
    ((h1.eventually hS).and (ht.isLift.1.mem_nhds hV))
  refine ⟨O, fun r => star (t r) * S (y r) * t r, hOo, hxO,
    fun r hr => ht.isLift.2.1 (hO r hr).2, fun r hr => ?_, ?_, fun r hr hf => ?_⟩
  · have h2 := (hO r hr).1.1.comp r (hy.contMDiffAt (ht.isLift.1.mem_nhds (hO r hr).2))
    have h3 := ht.contDiffOn.contDiffAt (ht.isLift.1.mem_nhds (hO r hr).2)
    exact (((contDiff_star.contDiffAt.comp r h3).clm_comp h2.contDiffAt).clm_comp
      h3).contDiffWithinAt
  · have h2 := (hO x hxO).1.2 (.inl hyx)
    rw [hyx, rotation_lift (g := g) (ho := ho) (hA := hA) (hB := hB), mul_one, one_mul,
      proj_lift] at h2
    beta_reduce
    rw [hyx, h2, htc, hp]
  · obtain ⟨W, ψ, k, -, -, hk, -, hkt, -⟩ := exists_factor ht (hO r hr).2 hf
    have h2 : (proj (y r) : Bifold A) = A.chart i r := proj_mk_of_isLift ht.isLift (hO r hr).2
    have h3 := (hO r hr).1.2 (.inr (mem_regular_iff.2 ?_))
    · have h4 := (isRotation_rotation P (y r)).1
      rw [h2] at h3 h4
      rw [hk] at hkt
      beta_reduce
      rw [hkt]
      exact conj_mul h4 h3
    · rw [Over.index_mk, Over.coord_mk (ht.isLift.2.2.1 (hO r hr).2)]
      exact (isFree_iff_of_isLift ht.isLift (hO r hr).2).2 hf

omit hb hR hU

/-- **Automorphisms over the orbifold** are automorphisms of the bifold bundle. -/
theorem exists_turn_eq (hU : U ∈ (quaternionBundle g ho hA hB).automorphisms) :
    ∃ τ, P.IsBundleIso P τ ∧ turn τ = U := by
  obtain ⟨b, hb⟩ := hU
  choose R hR hRU using fun p => exists_quaternionTurn_eq (hb.map_mul p)
  refine ⟨fun i x => star (turnChosen P i x) * R (A.chart i x) * turnChosen P i x,
    ⟨fun i => contDiffOn_of_isFree fun x => exists_eq_of_isFree hb hR hRU, fun i x hx => ?_,
      fun i j x y hx hy e => ?_⟩, funext fun p => ?_⟩
  · have h1 := isRotation_turnChosen (P := P) hx
    exact isRotation_mul (isRotation_mul (isRotation_star h1) (hR _)) h1
  · have h1 : chosen j y = chosen i x := congrArg lift e.symm
    have h2 := P.transition_comp i j _ x y _ hx hy (isRegularPoint_of_chart_eq hx
      (chosen i x).coord_mem (chart_chosen i x).symm) e (e.symm.trans (chart_chosen i x).symm)
    rw [← turnChosen_of_isFree hx.1 hx.2, ← h1, ← turnChosen_of_isFree hy.1 hy.2] at h2
    have h3 := mul_star_of_isRotation (P.isRotation i j x y hx hy e)
    beta_reduce
    rw [← h2, star_mul, ← e]
    simp only [← mul_assoc, h3, one_mul]
  · rw [turn, turnChosen_index_coord, star_one, one_mul, mul_one, chart_coord, proj_lift]
    exact hRU p

end FurtherProofs.Orbifold.Official
