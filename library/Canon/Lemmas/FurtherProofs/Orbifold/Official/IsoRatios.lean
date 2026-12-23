/-
Ratios of isomorphisms of marked bifold bundles.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeLimitLift
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationRatio
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SectionValues
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement

/-!
# Ratios of isomorphisms of marked bundles

Two isomorphisms of bifold bundles differ by an automorphism, which is the conjugation by a unit
quaternion.  If both lift to the markings, then the ratio of the lifts is such a quaternion.  It is
a smooth section of the bundle of quaternion algebras, also at the points without markings if these
have codimension two.

## Main result

* `FurtherProofs.Orbifold.Official.exists_ratio`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.BifoldConnection (contDiff_star)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn isRotation_of_lifts
  liftsRotation_quaternionTurn quaternionTurn quaternionTurn_mul_apply quaternionTurn_of_lifts
  quaternionTurn_one)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] {S R : Set M} {A : BifoldAtlas n I M S}
  {P Q : BifoldBundle A} {L : SpinLift P R} {L' : SpinLift Q R}
  {τ σ : FrameZeroForm A} {O O' : Set M} (hτ : IsIsoOver P Q O τ) (hσ : IsIsoOver P Q O' σ)
  {v w : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
  (hv : IsLiftedIso L L' τ (O ∩ R) v) (hw : IsLiftedIso L L' σ (O' ∩ R) w)

omit [LindelofSpace M] [T2Space M] in
/-- The points of the pieces of a lift are regular. -/
theorem isRegularPoint_piece (L : SpinLift P R) {p : A.Index × Set (Coord n)}
    (hp : p ∈ L.pieces) {x : Coord n} (hx : x ∈ p.2) : A.IsRegularPoint p.1 x :=
  ((L.isOpen_piece p hp).2 x hx).1

/-- The ratios of quaternions over two isomorphisms in other frames. -/
private theorem mul_star_eq {a b a' b' l l' : ℍ[ℝ]} (hl : ‖l‖ = 1) (ha : a' * l = l' * a)
    (hb : b' * l = l' * b) : a' * star b' = l' * (a * star b) * star l' := by
  rw [← mul_one a', ← (unit_mul_star hl).1, ← mul_assoc, ha, mul_assoc, ← star_mul, hb, star_mul]
  simp only [mul_assoc]

include hv hw in
/-- The ratios of the lifts of two isomorphisms are the values of one section. -/
private theorem exists_sectionValue_eq : ∃ s : Bifold A → ℍ[ℝ], (∀ m, ‖s m‖ = 1) ∧
    ∀ {p q x y}, p ∈ L.pieces → q ∈ L'.pieces → x ∈ p.2 → y ∈ q.2 → A.chart p.1 x = A.chart q.1 y →
      A.chart p.1 x ∈ O ∩ O' ∩ R → sectionValue Q s q.1 y = v p q x y * star (w p q x y) := by
  have h1 (m : Bifold A) : ∃ s : ℍ[ℝ], ‖s‖ = 1 ∧ ∀ {p q x y}, p ∈ L.pieces → q ∈ L'.pieces →
      x ∈ p.2 → y ∈ q.2 → A.chart p.1 x = m → A.chart q.1 y = m → m ∈ O ∩ O' ∩ R →
        quaternionTurn (Q.transition q.1 (chosen q.1 y).index y (chosen q.1 y).coord)
          (v p q x y * star (w p q x y)) = s := by
    by_cases hm : m ∈ O ∩ O' ∩ R
    · obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece m hm.2
      obtain ⟨q, hq, y, hy, e'⟩ := L'.exists_piece m hm.2
      have hm' : A.chart p.1 x ∈ O ∩ O' ∩ R := e.symm ▸ hm
      refine ⟨quaternionTurn (Q.transition q.1 (chosen q.1 y).index y (chosen q.1 y).coord)
        (v p q x y * star (w p q x y)), ?_, fun {p' q' x' y'} hp' hq' hx' hy' e₁ e₁' _ => ?_⟩
      · rw [LinearIsometryEquiv.norm_map, norm_mul, norm_star,
          (hv.liftsRotation hp hq hx hy (e.trans e'.symm) ⟨hm'.1.1, hm'.2⟩).1,
          (hw.liftsRotation hp hq hx hy (e.trans e'.symm) ⟨hm'.1.2, hm'.2⟩).1, one_mul]
      · have e₂ := e'.trans e₁'.symm
        have h1 := hv.mul_eq hp hp' hq hq' hx hx' hy hy' (e.trans e₁.symm) (e.trans e'.symm)
          (e.trans e₁'.symm) ⟨hm'.1.1, hm'.2⟩
        have h2 := hw.mul_eq hp hp' hq hq' hx hx' hy hy' (e.trans e₁.symm) (e.trans e'.symm)
          (e.trans e₁'.symm) ⟨hm'.1.2, hm'.2⟩
        have h3 : chosen q'.1 y' = chosen q.1 y := congrArg lift e₂.symm
        have h4 := isRegularPoint_piece L' hq hy
        have h5 := isRegularPoint_piece L' hq' hy'
        have h6 := isRegularPoint_chosen h4
        have h7 := Q.isRotation _ _ _ _ h4 h5 e₂
        rw [mul_star_eq (L.liftsRotation p hp p' hp' x hx x' hx' (e.trans e₁.symm)).1 h1 h2,
          ← quaternionTurn_of_lifts h7 (L'.liftsRotation q hq q' hq' y hy y' hy' e₂), h3,
          ← quaternionTurn_mul_apply (Q.isRotation _ _ _ _ h5 h6
            (e₂.symm.trans (chart_chosen q.1 y).symm)) h7,
          Q.transition_comp _ _ _ _ _ _ h4 h5 h6 e₂ (e₂.symm.trans (chart_chosen q.1 y).symm)]
    · exact ⟨1, norm_one, fun _ _ _ _ _ _ h => absurd h hm⟩
  choose s hs hs' using h1
  refine ⟨s, hs, fun {p q x y} hp hq hx hy e hm => ?_⟩
  have h4 := isRegularPoint_piece L' hq hy
  have h6 := isRegularPoint_chosen h4
  rw [sectionValue, ← hs' (A.chart q.1 y) hp hq hx hy e rfl (e ▸ hm),
    ← quaternionTurn_mul_apply (Q.isRotation _ _ _ _ h6 h4 (chart_chosen q.1 y))
      (Q.isRotation _ _ _ _ h4 h6 (chart_chosen q.1 y).symm),
    Q.transition_comp _ _ _ _ _ _ h4 h6 h4 (chart_chosen q.1 y).symm (chart_chosen q.1 y),
    Q.transition_self _ _ h4, quaternionTurn_one]

include hτ hσ in
omit [LindelofSpace M] [T2Space M] in
/-- The ratio of two isomorphisms in other frames. -/
private theorem transition_mul_star {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
    (hy : A.IsRegularPoint j y) (e : A.chart i x = A.chart j y) (hm : A.chart i x ∈ O ∩ O') :
    Q.transition i j x y * τ i x * star (Q.transition i j x y * σ i x) = τ j y * star (σ j y) := by
  rw [hτ.transition_mul hx hy e hm.1, hσ.transition_mul hx hy e hm.2, star_mul, mul_assoc,
    ← mul_assoc (P.transition i j x y), mul_star_of_isRotation (P.isRotation _ _ _ _ hx hy e),
    one_mul]

variable {s : Bifold A → ℍ[ℝ]} (hs : ∀ {p q x y}, p ∈ L.pieces → q ∈ L'.pieces → x ∈ p.2 →
  y ∈ q.2 → A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ O ∩ O' ∩ R →
    sectionValue Q s q.1 y = v p q x y * star (w p q x y))
include hv hw hs

include hτ hσ in
/-- The section lies over the ratio of the isomorphisms. -/
private theorem liftsRotation_sectionValue {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    (hm : A.chart i x ∈ O ∩ O' ∩ R) :
    LiftsRotation (sectionValue Q s i x) (τ i x * star (σ i x)) := by
  obtain ⟨p, hp, z, hz, e⟩ := L.exists_piece _ hm.2
  obtain ⟨q, hq, y, hy, e'⟩ := L'.exists_piece _ hm.2
  have e₁ := e.trans e'.symm
  have h1 := isRegularPoint_piece L hp hz
  have h2 := isRegularPoint_piece L' hq hy
  have h3 := isRegularPoint_of_chart_eq h2 hx e'
  rw [← e] at hm
  have h4 := lifts_mul (hv.liftsRotation hp hq hz hy e₁ ⟨hm.1.1, hm.2⟩)
    (lifts_star (hw.liftsRotation hp hq hz hy e₁ ⟨hm.1.2, hm.2⟩)).1
  rw [← hs hp hq hz hy e₁ hm, transition_mul_star hτ hσ h1 h2 e₁ hm.1] at h4
  have h5 := liftsRotation_quaternionTurn (Q.isRotation _ _ _ _ h2 h3 e') h4
  rwa [turn_sectionValue h2 h3 e', ← mul_assoc, mul_assoc, ← star_mul,
    transition_mul_star hτ hσ h2 h3 e' (e₁ ▸ hm.1)] at h5

/-- The section is continuous. -/
private theorem continuousAt_sectionValue (hV : IsOpen (O ∩ O' ∩ R)) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) (hm : A.chart i x ∈ O ∩ O' ∩ R) :
    ContinuousAt (sectionValue Q s i) x := by
  obtain ⟨p, hp, z, hz, e⟩ := L.exists_piece _ hm.2
  obtain ⟨q, hq, y, hy, e'⟩ := L'.exists_piece _ hm.2
  have h1 := isRegularPoint_piece L hp hz
  have h2 := isRegularPoint_piece L' hq hy
  have h3 := isRegularPoint_of_chart_eq h1 hx e
  obtain ⟨U, ψ, hU, hxU, hUd, hψx, hψm, hψ, hψc⟩ := A.exists_lift i p.1 x hx z h1.1 e.symm
  obtain ⟨U', χ, hU', hzU', hUd', hχz, hχm, hχ, hχc⟩ :=
    A.exists_lift p.1 q.1 z h1.1 y h2.1 (e.trans e'.symm)
  obtain ⟨h, H⟩ := exists_isFrameChange Q ⟨hU, hUd, hψm, hψ, hψc⟩
  obtain ⟨k, K⟩ := exists_isFrameChange Q ⟨hU', hUd', hχm, hχ, hχc⟩
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  have H' := H.trans K
  have h4 : x ∈ U ∩ ψ ⁻¹' U' := ⟨hxU, by rwa [mem_preimage, hψx]⟩
  have h5 : ContinuousAt ψ x := hψ.continuousOn.continuousAt (hU.mem_nhds hxU)
  have h6 : ContinuousAt χ z := hχ.continuousOn.continuousAt (hU'.mem_nhds hzU')
  have h7 : ∀ᶠ r in 𝓝 z, r ∈ U' ∧ r ∈ p.2 ∧ χ r ∈ q.2 ∧ A.chart p.1 r ∈ O ∩ O' ∩ R := by
    filter_upwards [hU'.mem_nhds hzU', (L.isOpen_piece p hp).1.mem_nhds hz,
      h6.eventually_mem ((L'.isOpen_piece q hq).1.mem_nhds (hχz.symm ▸ hy)),
      ((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain _).mem_nhds h1.1)).eventually_mem
        (hV.mem_nhds (e.symm ▸ hm))] with r h8 h9 h10 h11 using ⟨h8, h9, h10, h11⟩
  have h8 : ContinuousAt (fun r => v p q r (χ r) * star (w p q r (χ r))) (ψ x) := by
    rw [hψx]
    exact ((hv.continuousOn hp hq K.isLift).continuousAt (h7.mono fun r hr =>
      ⟨⟨hr.1, hr.2.1⟩, hr.2.2.1, hr.2.2.2.1.1, hr.2.2.2.2⟩)).mul
        ((hw.continuousOn hp hq K.isLift).continuousAt (h7.mono fun r hr =>
          ⟨⟨hr.1, hr.2.1⟩, hr.2.2.1, hr.2.2.2.1.2, hr.2.2.2.2⟩)).star
  refine ((hΛ.continuous.continuousAt.comp (contDiff_star.continuous.continuousAt.comp
    (H'.contDiffOn.continuousOn.continuousAt (H'.isLift.1.mem_nhds h4)))).clm_apply
      (h8.comp h5)).congr ?_
  filter_upwards [H'.isLift.1.mem_nhds h4, (isOpen_setOf_isFree (A.axes i)).mem_nhds h3.2,
    h5.eventually (hψx.symm ▸ h7)] with r h9 h10 ⟨_, h11, h12, h13⟩
  have h14 := H'.isRotation h9
  have h15 := isRegularPoint_piece L' hq h12
  have e₁ := H'.isLift.2.2.2.2 r h9
  rw [Function.comp_apply, Function.comp_apply, hΛ' _ (isRotation_star h14), Function.comp_apply,
    ← hs hp hq h11 h12 (hχc _ h9.2).symm h13]
  have h16 : k (ψ r) * h r = Q.transition i q.1 r (χ (ψ r)) := H'.apply_eq h9 h10
  rw [← turn_sectionValue ⟨H'.isLift.2.1 h9, h10⟩ h15 e₁.symm, ← h16,
    ← quaternionTurn_mul_apply (isRotation_star h14) h14, h14.1, quaternionTurn_one]

omit hs

include hτ hσ in
/-- **The ratio of two isomorphisms** which lift to the markings is a smooth section of the bundle
of quaternion algebras. -/
theorem exists_ratio (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : Q.IsConnection B) (hO : IsOpen O)
    (hO' : IsOpen O') (hR : IsSlight 𝓘(ℝ, Coord n)
      (proj ⁻¹' (R : Set (Bifold A)) : Set (Cover 𝓘(ℝ, Coord n) (Bifold A)))ᶜ) :
    ∃ c : Bifold A → ℍ[ℝ], (∀ m ∈ O ∩ O', (quaternionBundle g ho hA hB).IsSmoothAt c m) ∧
      (∀ {p q x y}, p ∈ L.pieces → q ∈ L'.pieces → x ∈ p.2 → y ∈ q.2 →
        A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ O ∩ O' ∩ R →
          sectionValue Q c q.1 y = v p q x y * star (w p q x y)) ∧
      ∀ {i x}, A.IsRegularPoint i x → A.chart i x ∈ O ∩ O' →
        LiftsRotation (sectionValue Q c i x) (τ i x * star (σ i x)) := by
  obtain ⟨s, hs1, hs⟩ := exists_sectionValue_eq hv hw
  have hRo : IsOpen (R : Set (Bifold A)) :=
    (isOpenQuotientMap_proj 𝓘(ℝ, Coord n) (Bifold A)).isQuotientMap.isOpen_preimage.1
      (isClosed_compl_iff.1 hR.isClosed)
  have hV : IsOpen (O ∩ O' ∩ R) := (hO.inter hO').inter hRo
  have hD := hR.dense_compl
  rw [compl_compl] at hD
  have hr : (proj : Over A → Bifold A) ⁻¹' R ⊆ regular := fun (z : Over A) hz => by
    obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece _ hz
    exact mem_regular_iff.2 (isRegularPoint_of_chart_eq (isRegularPoint_piece L hp hx) z.coord_mem
      (e.trans (chart_coord z).symm)).2
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  -- the ratio extends near each point
  have h1 (m : Bifold A) (hm : m ∈ O ∩ O') : ∃ φ : Over A → ℍ[ℝ],
      ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ]) ∞ φ (lift m) ∧ ∀ᶠ z : Over A in 𝓝 (lift m),
        (proj z : Bifold A) ∈ R → φ z = sectionValue Q s z.index z.coord := by
    set y : Over A := lift m
    have h2 : ∀ᶠ z : Over A in 𝓝 y, A.chart z.index z.coord ∈ O ∩ O' := by
      have h3 : (proj y : Bifold A) ∈ O ∩ O' := by rwa [proj_lift]
      filter_upwards [continuous_proj.continuousAt.eventually_mem ((hO.inter hO').mem_nhds h3)]
        with z hz
      rwa [chart_coord]
    have h3 (z : Over A) : ‖sectionValue Q s z.index z.coord‖ = 1 :=
      (LinearIsometryEquiv.norm_map _ _).trans (hs1 _)
    have h4 := h2.self_of_nhds
    have h5 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
        (fun z : Over A => Λ (τ z.index z.coord * star (σ z.index z.coord))) y := by
      refine (((hΛ.contDiffAt.comp y.coord (((hτ.contDiffOn y.index).contDiffAt
        ((isOpen_inter_preimage_chart A _ hO).mem_nhds ⟨y.coord_mem, h4.1⟩)).clm_comp
          (contDiff_star.contDiffAt.comp _ ((hσ.contDiffOn y.index).contDiffAt
            ((isOpen_inter_preimage_chart A _ hO').mem_nhds
              ⟨y.coord_mem, h4.2⟩))))).contMDiffAt).comp y
                Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl] with z hz
      rw [show z.index = y.index from hz]
      rfl
    have h6 : ∀ᶠ z : Over A in 𝓝 y, (proj z : Bifold A) ∈ R →
        A.chart z.index z.coord ∈ O ∩ O' ∩ R :=
      h2.mono fun z hz hzR => ⟨hz, (chart_coord z).symm ▸ hzR⟩
    obtain ⟨u, hu, hu'⟩ := exists_contMDiffAt_of_dense h5 hD h3 (h6.mono fun z hz hzR q => by
      have h7 := liftsRotation_sectionValue hτ hσ hv hw hs z.coord_mem (hz hzR)
      rw [hΛ' _ (isRotation_of_lifts h7), quaternionTurn_of_lifts (isRotation_of_lifts h7) h7,
        eq_inv_of_mul_eq_one_left (unit_mul_star h7.1).2])
    obtain ⟨φ, hφ, hφ'⟩ := exists_contMDiffAt_eq hR.isNonseparating hu h3
      (h6.mono fun z hz hzR => by
        refine ((continuousAt_sectionValue hv hw hs hV z.coord_mem (hz hzR)).comp
          (Over.contMDiff_coord.continuous.continuousAt (x := z))).congr ?_ |>.continuousWithinAt
        filter_upwards [(Over.isOpen_index_eq z.index).mem_nhds rfl] with z' hz'
        rw [show z'.index = z.index from hz']
        rfl) hu'
    exact ⟨φ, hφ, hφ'.mono fun z hz hzR => (hz hzR).symm⟩
  obtain ⟨c, hc⟩ := exists_isSmoothAt_of_sectionValue g ho hA hB hD hr (hO.inter hO') h1
  have hcs {i x} (hm : A.chart i x ∈ O ∩ O' ∩ R) : sectionValue Q c i x = sectionValue Q s i x :=
    congrArg (quaternionTurn _) ((hc _ hm.1).2 hm.2)
  refine ⟨c, fun m hm => (hc m hm).1, fun {p q x y} hp hq hx hy e hm =>
    (hcs (e ▸ hm)).trans (hs hp hq hx hy e hm), fun {i x} hx hm => ?_⟩
  obtain ⟨G, hG, hcG⟩ := exists_contDiffAt_sectionValue g ho hA hB hx.1 (hc _ hm).1
  have h2 := isOpen_inter_preimage_chart A i (hO.inter hO')
  have h3 : ∃ᶠ r in 𝓝 x, A.chart i r ∈ R := by
    refine frequently_iff.2 fun {U} hU => ?_
    obtain ⟨N, hNU, hN, hxN⟩ := mem_nhds_iff.1 (inter_mem hU ((A.isOpen_domain i).mem_nhds hx.1))
    obtain ⟨_, ⟨r, hr, rfl⟩, hrR⟩ := (dense_of_isSlight hR).inter_open_nonempty _
      (A.isOpen_image i N hN fun r hr => (hNU hr).2) ⟨_, x, hxN, rfl⟩
    exact ⟨r, (hNU hr).1, hrR⟩
  have h4 : ContinuousAt (fun r => (G r, τ i r * star (σ i r))) x :=
    hG.continuousAt.prodMk ((((hτ.contDiffOn i).continuousOn.mono fun r hr =>
      ⟨hr.1, hr.2.1⟩).continuousAt (h2.mem_nhds ⟨hx.1, hm⟩)).mul
        (contDiff_star.continuous.continuousAt.comp (((hσ.contDiffOn i).continuousOn.mono
          fun r hr => ⟨hr.1, hr.2.2⟩).continuousAt (h2.mem_nhds ⟨hx.1, hm⟩))))
  rw [hcG.self_of_nhds hx.2]
  refine isClosed_setOf_liftsRotation.mem_of_frequently_of_tendsto (h3.mp ?_) h4.tendsto
  filter_upwards [hcG, h2.mem_nhds ⟨hx.1, hm⟩, (isOpen_setOf_isFree (A.axes i)).mem_nhds hx.2]
    with r h5 h6 h7 h8
  have h9 := liftsRotation_sectionValue hτ hσ hv hw hs h6.1 ⟨h6.2, h8⟩
  rwa [← hcs ⟨h6.2, h8⟩, h5 h7] at h9

end FurtherProofs.Orbifold.Official
