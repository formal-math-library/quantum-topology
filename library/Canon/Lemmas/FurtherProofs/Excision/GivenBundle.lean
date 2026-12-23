/-
Marked connections over a cobordism with given limits, from bundles which are products far out.
-/
import Canon.Lemmas.FurtherProofs.Excision.GivenLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.FibresPair
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarriedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Orientation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FramedBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ProductPiece

/-!
# Marked connections with given limits and their bundles

A bundle of quaternion algebras over the orbifold of a cobordism which far out on the ends comes
from the bundles of two marked connections is the bundle of a marked connection from one to the
other.  The isomorphism of the bundles does not depend on the time far out on the ends.

## Main definition

* `FurtherProofs.Orbifold.Official.frameTurn V`: the isomorphisms of the fibres given by frames in
  the charts.

## Main result

* `FarTopology.Excision.CobordismData.exists_isAsymptotic_isCovered`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isRotation_star)
open GaugeAnalysis (isRotation_mul)
open FurtherProofs.InstantonKnot.Official (quaternionTurn quaternionTurn_mul_apply)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- The frames `V` in the charts turn the fibres of the bundle of a bifold to those of another
bundle. -/
def frameTurn {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M]
    {A : BifoldAtlas n I M S} (V : FrameZeroForm A) (m : Bifold A) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  quaternionTurn (star (V (Over.index (OrbifoldSpace.lift m : Over A))
    (Over.coord (OrbifoldSpace.lift m : Over A))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  [LindelofSpace W] [T2Space W] {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] {S : Set M} [LindelofSpace M] [T2Space M] [Nonempty M]
  {A' : BifoldAtlas 3 J M S} {g : BifoldMetric A} {g' : BifoldMetric A'} {Θ : Set ℝ} {c : ℝ × M → W}
  {k : A'.Index → A.Index} {T : MetricFrame 𝓘(ℝ, Coord 4) (Bifold A) 4}
  {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold A') 3} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {κ μ : Type*} {O : κ → Set (Bifold A')} {p : κ → Bifold A' → ℍ[ℝ]} {N : μ → Set (Bifold A)}
  {m : μ → Bifold A → ℍ[ℝ]} {V : Set M} {V₄ : Set W}

/-- Bundles over product pieces are products, by conjugations which fit to the lifts. -/
private theorem IsPiece.exists_isCovered_conj (h : IsPiece g g' Θ c k) (hΘ : Convex ℝ Θ)
    {σ : ℝ} (hσ : σ * σ = 1) (hσΘ : ∀ t, 2 < σ * t → t ∈ Θ) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (hA' : ∀ i, Convex ℝ (A'.domain i))
    (ht : ∀ z ∈ R, F.IsTwistedAt z)
    (hF : F'.cylinder.AgreesAlong F.toMetricBundle (h.map.restrOpen {q | 2 < σ * q.1}
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst))))
    (hO : F'.IsUnitLift V O p) (hm : F.IsUnitLift V₄ N m)
    (hV : ∀ t ∈ Θ, ∀ y, c (t, y) ∈ V₄ ↔ y ∈ V)
    (hp : ∀ k l, ContinuousOn (fun q : ℝ × Bifold A' => (m l (c q))⁻¹ * p k q.2)
      {q | 2 < σ * q.1 ∧ q.2 ∈ O k ∧ c q ∈ N l}) :
    ∃ (U : ℝ × Bifold A' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (u : ℝ × Bifold A' → ℍ[ℝ]),
      (∀ q a b, U q (a * b) = U q a * U q b) ∧ F'.cylinder.IsCovered F.toMetricBundle h.map U ∧
        (∀ q : ℝ × Bifold A', 5 / 2 ≤ σ * q.1 → U q = .refl ℝ ℍ[ℝ]) ∧
        (∀ q, ‖u q‖ = 1) ∧
        (∀ q : ℝ × Bifold A', q.1 ∈ Θ → q.2 ∈ V → ∀ a, U q a = u q * a * (u q)⁻¹) ∧
        ∀ k l, ContinuousOn (fun q : ℝ × Bifold A' => (m l (c q))⁻¹ * u q * p k q.2)
          {q | q.1 ∈ Θ ∧ q.2 ∈ O k ∧ c q ∈ N l} := by
  obtain ⟨U, hUm, hU, hU1⟩ := h.exists_isCovered hΘ hσ hσΘ ho hA hA' ht hF
  obtain ⟨u, hu, hUu, huc, -⟩ := QuaternionBundle.exists_continuousOn_cylinder (r := 5 / 2) hO hm
    (j := h.map) h.source_map hΘ (fun q hq => hV q.1 hq.1 q.2) hUm hU hσ
    (fun t ht => hσΘ t (by linarith)) (fun q hq _ => hU1 q hq) fun k l =>
      (hp k l).mono fun q hq => ⟨by linarith [hq.1], hq.2⟩
  exact ⟨U, u, hUm, hU, hU1, hu, fun q hq => hUu q ⟨hq, trivial⟩, fun k l =>
    (huc k l).mono fun q hq => ⟨⟨hq.1, trivial⟩, hq.2⟩⟩

/-- A product piece keeps the orientation if it does so at some times. -/
private theorem IsPiece.isPositive [LocallyConnectedSpace M] (h : IsPiece g g' Θ c k)
    (hΘ : Convex ℝ Θ) {s : Set (ℝ × Bifold A')} (hs : IsOpen s) {t : ℝ} (ht : t ∈ Θ)
    (hts : ∀ y, (t, y) ∈ s) (hT : T'.cylinder.IsPositive T (h.map.restrOpen s hs)) :
    T'.cylinder.IsPositive T h.map := .of_forall fun q hq => by
  let U : Set M := connectedComponent q.2
  have hU : IsOpen (univ ×ˢ U : Set (ℝ × Bifold A')) := isOpen_univ.prod isOpen_connectedComponent
  have h1 : (h.map.restrOpen _ hU).source = Θ ×ˢ U := by
    ext r
    exact ⟨fun hr => ⟨hr.1.1, hr.2.2⟩, fun hr => ⟨⟨hr.1, trivial⟩, trivial, hr.2⟩⟩
  refine ⟨h.map.restrOpen _ hU, ⟨hq, trivial, mem_connectedComponent⟩, .rfl,
    MetricFrame.isPositive_of_isPreconnected (fun p hp => ?_) ?_ hs ?_ ?_⟩
  · obtain ⟨i, r, e, -, -, he, -⟩ := h.exists_isLift hp.1.1 p.2
    exact ⟨_, e, he, .rfl⟩
  · rw [h1]
    exact hΘ.isPreconnected.prod isPreconnected_connectedComponent
  · rw [h1]
    exact ⟨(t, q.2), ⟨ht, mem_connectedComponent⟩, hts _⟩
  · exact .of_forall fun p hp => ⟨h.map.restrOpen s hs, ⟨hp.1.1, hp.2⟩, .rfl, hT⟩

omit [Nonempty M] in
/-- The regular points of the cylinder are those of the bifold. -/
private theorem apply_eq_of_eqOnRegular {Z : Type*} {f f' : ℝ × Bifold A' → Z}
    {s : Set (ℝ × Bifold A')} (h : EqOnRegular (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) f f' s)
    {q : ℝ × Bifold A'} (hq : q ∈ s) (hS : (q.2 : M) ∉ S) : f q = f' q := by
  have h1 : OrbifoldSpace.proj (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3))
      (X := ℝ × Bifold A') (q.1, (OrbifoldSpace.lift q.2 : Over A')) = q :=
    Prod.ext rfl (OrbifoldSpace.proj_lift q.2)
  have h2 := h (q.1, (OrbifoldSpace.lift q.2 : Over A'))
    ⟨trivial, (lift_mem_regular_iff_notMem q.2).2 hS⟩ (h1.symm ▸ hq)
  rwa [h1] at h2

/-- On a piece the frames of the charts are those of the bundle over the slice. -/
private theorem IsPiece.pieceTurn_trans (h : IsPiece g g' Θ c k) {P : BifoldBundle A}
    {B : FrameZeroForm A} (hB : ∀ i, IsChartFrame F i (B i))
    (hP : P.transition = fun i j x y => B j y * star (B i x)) {q : ℝ × Bifold A'} (hq : q.1 ∈ Θ)
    (hS : (q.2 : M) ∉ S) : (pieceTurn P k q).trans (frameTurn B (h.map q)) =
      quaternionTurn (star (B (k (Over.index (OrbifoldSpace.lift q.2 : Over A')))
        (timeCons q.1 (Over.coord (OrbifoldSpace.lift q.2 : Over A'))))) := by
  have hx : A.IsRegularPoint (k (Over.index (OrbifoldSpace.lift q.2 : Over A')))
      (timeCons q.1 (Over.coord (OrbifoldSpace.lift q.2 : Over A'))) :=
    ⟨h.timeCons_mem hq (Over.coord_mem _), by
      rw [h.axes_eq, GaugeAnalysis.WebProductCylinder.isFree_map]
      exact mem_regular_iff.1 ((lift_mem_regular_iff_notMem q.2).2 hS)⟩
  obtain ⟨U, t, ht, hU, h1, h2⟩ := exists_isFrameChange_toChosen P hx.1
  refine LinearIsometryEquiv.ext fun v => ?_
  rw [LinearIsometryEquiv.trans_apply, pieceTurn, ← h2, ht.apply_eq hU hx.2, h1, hP, frameTurn,
    h.lift_map hq]
  have h3 := (hB (chosen (k (liftIndex q.2)) (timeCons q.1 (liftCoord q.2))).index).isRotation
    (chosen (k (liftIndex q.2)) (timeCons q.1 (liftCoord q.2))).coord
  have h4 := isRotation_star ((hB (k (liftIndex q.2))).isRotation (timeCons q.1 (liftCoord q.2)))
  refine (quaternionTurn_mul_apply (isRotation_star h3) (isRotation_mul h3 h4) v).symm.trans ?_
  rw [← mul_assoc, h3.1, one_mul]

end FurtherProofs.Orbifold.Official

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [LindelofSpace W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {κ ι μ : Type*} {T : MetricFrame 𝓘(ℝ, Coord 3) (Bifold a.atlas) 3}
  {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold b.atlas) 3} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {O : κ → Set (Bifold a.atlas)} {p : κ → Bifold a.atlas → ℍ[ℝ]}
  {O' : ι → Set (Bifold b.atlas)} {p' : ι → Bifold b.atlas → ℍ[ℝ]}

/-- **Marked connections with given limits** whose bundle is a given one. -/
theorem exists_isAsymptotic_isCovered (E : CobordismData a b left right S₄ w₄ φ₄)
    {α : MarkedConnection a.atlas univ X.curve} {A : FrameZeroForm a.atlas}
    {s : a.atlas.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]} (hα : IsFramedBy α F O p A s)
    {β : MarkedConnection b.atlas univ X'.curve} {A' : FrameZeroForm b.atlas}
    {s' : b.atlas.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]} (hβ : IsFramedBy β F' O' p' A' s')
    {T₄ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold E.atlas) 4} {F₄ : QuaternionBundle T₄}
    {N : μ → Set (Bifold E.atlas)} {m : μ → Bifold E.atlas → ℍ[ℝ]}
    (ht : ∀ z ∈ S₄, F₄.IsTwistedAt z) (hm : F₄.IsUnitLift (univ \ (S₄ ∪ w₄) : Set W) N m)
    (hw : ∀ z ∈ w₄ \ S₄, F₄.IsOddAt N m z) (hd : ∀ z ∈ w₄ \ S₄, IsCodimTwoAt 4 (univ \ S₄) w₄ z)
    (hF : F.cylinder.AgreesAlong F₄.toMetricBundle
      (E.leftEnd.isPiece.map.restrOpen {q | q.1 < -2} (isOpen_lt continuous_fst continuous_const)))
    (hF' : F'.cylinder.AgreesAlong F₄.toMetricBundle
      (E.rightEnd.isPiece.map.restrOpen {q | 2 < q.1} (isOpen_lt continuous_const continuous_fst)))
    (hO : F.IsUnitLift (univ \ (X.link ∪ X.curve) : Set X.Y) O p)
    (hO' : F'.IsUnitLift (univ \ (X'.link ∪ X'.curve) : Set X'.Y) O' p')
    (hp : ∀ k l, ContinuousOn (fun q : ℝ × Bifold a.atlas => (m l (left q))⁻¹ * p k q.2)
      {q | q.1 < -2 ∧ q.2 ∈ O k ∧ left q ∈ N l})
    (hp' : ∀ k l, ContinuousOn (fun q : ℝ × Bifold b.atlas => (m l (right q))⁻¹ * p' k q.2)
      {q | 2 < q.1 ∧ q.2 ∈ O' k ∧ right q ∈ N l}) :
    ∃ (c : MarkedConnection E.atlas univ w₄) (R : Bifold E.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      E.leftEnd.IsAsymptotic c α (Iic (-2)) ∧ E.rightEnd.IsAsymptotic c β (Ici 2) ∧
      (∀ x q r, R x (q * r) = R x q * R x r) ∧
      (quaternionBundle E.metric E.isOriented E.isConvex c.isConnection).IsCovered
        F₄.toMetricBundle (.refl _) R ∧
      (∀ q : ℝ × Bifold a.atlas, q.1 ≤ -5 / 2 → (q.2 : X.Y) ∉ X.link →
        (pieceTurn c.bundle E.leftEnd.index q).trans (R (left q)) = frameTurn A q.2) ∧
      ∀ q : ℝ × Bifold b.atlas, 5 / 2 ≤ q.1 → (q.2 : X'.Y) ∉ X'.link →
        (pieceTurn c.bundle E.rightEnd.index q).trans (R (right q)) = frameTurn A' q.2 := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.Y
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X'.Y
  obtain ⟨U, u, hUm, hU, hU1, hu, hUu, huc⟩ := E.leftEnd.isPiece.exists_isCovered_conj
    (convex_Iio (-1)) (σ := -1) (by norm_num) (fun t ht => show t < -1 by linarith) E.isOriented
    E.isConvex E.convex_left ht
    (hF.of_eqOn (fun q hq => ⟨hq.1, show q.1 < -2 by linarith [show 2 < -1 * q.1 from hq.2]⟩)
      fun _ _ => rfl) hO hm (fun t ht y => and_congr
        (iff_of_true trivial trivial) (not_congr (or_congr (E.leftEnd.isPiece.mem_iff ht)
          (E.meetsInCurves.1 t ht y)))) fun k l => (hp k l).mono
            fun q hq => ⟨by linarith [hq.1], hq.2⟩
  obtain ⟨U', u', hUm', hU', hU1', hu', hUu', huc'⟩ := E.rightEnd.isPiece.exists_isCovered_conj
    (convex_Ioi 1) (σ := 1) (by norm_num) (fun t ht => show 1 < t by linarith) E.isOriented
    E.isConvex E.convex_right ht
    (hF'.of_eqOn (fun q hq => ⟨hq.1, show 2 < q.1 by linarith [show 2 < 1 * q.1 from hq.2]⟩)
      fun _ _ => rfl) hO' hm (fun t ht y => and_congr
        (iff_of_true trivial trivial) (not_congr (or_congr (E.rightEnd.isPiece.mem_iff ht)
          (E.meetsInCurves.2 t ht y)))) fun k l => (hp' k l).mono
            fun q hq => ⟨by linarith [hq.1], hq.2⟩
  have hlr : Disjoint E.leftEnd.isPiece.map.target E.rightEnd.isPiece.map.target :=
    E.isEndPair.1
  obtain ⟨F₁, R, hR, hF₁, ⟨hG, hRU⟩, hG', hRU'⟩ := QuaternionBundle.exists_withFibres_pair F₄
    F.cylinder F'.cylinder
    (E.leftEnd.isPiece.isPositive (convex_Iio (-1)) (isOpen_lt continuous_fst continuous_const)
      (t := -3) (show (-3 : ℝ) < -1 by norm_num) (fun y => show (-3 : ℝ) < -2 by norm_num)
        hF.isPositive)
    (E.rightEnd.isPiece.isPositive (convex_Ioi 1) (isOpen_lt continuous_const continuous_fst)
      (t := 3) (show (1 : ℝ) < 3 by norm_num) (fun y => show (2 : ℝ) < 3 by norm_num)
        hF'.isPositive) hUm hUm' hU hU' hlr
  have hr (x : Bifold E.atlas) : ∃ r : ℍ[ℝ], ‖r‖ = 1 ∧ (∀ q, R x q = r * q * r⁻¹) ∧
      (∀ q : ℝ × Bifold a.atlas, q.1 < -1 → (q.2 : X.Y) ∉ X.link ∪ X.curve → left q = x → r = u q) ∧
      ∀ q : ℝ × Bifold b.atlas, 1 < q.1 → (q.2 : X'.Y) ∉ X'.link ∪ X'.curve →
        right q = x → r = u' q := by
    by_cases h1 : ∃ q : ℝ × Bifold a.atlas,
      q.1 < -1 ∧ (q.2 : X.Y) ∉ X.link ∪ X.curve ∧ left q = x
    · obtain ⟨q, hq, hqS, rfl⟩ := h1
      refine ⟨u q, hu q, fun y => ?_, fun q' hq' _ h => ?_, fun q' hq' _ h => ?_⟩
      · rw [← hUu q hq ⟨trivial, hqS⟩, ← apply_eq_of_eqOnRegular hRU ⟨hq, trivial⟩
          fun h => hqS (.inl h)]
        rfl
      · rw [E.leftEnd.injOn ⟨hq', trivial⟩ ⟨hq, trivial⟩ h]
      · exact (disjoint_left.1 E.isEndPair.1 ⟨q, ⟨hq, trivial⟩, rfl⟩ ⟨q', ⟨hq', trivial⟩, h⟩).elim
    by_cases h2 : ∃ q : ℝ × Bifold b.atlas,
      1 < q.1 ∧ (q.2 : X'.Y) ∉ X'.link ∪ X'.curve ∧ right q = x
    · obtain ⟨q, hq, hqS, rfl⟩ := h2
      refine ⟨u' q, hu' q, fun y => ?_, fun q' hq' hS h => (h1 ⟨q', hq', hS, h⟩).elim,
        fun q' hq' _ h => ?_⟩
      · rw [← hUu' q hq ⟨trivial, hqS⟩, ← apply_eq_of_eqOnRegular hRU' ⟨hq, trivial⟩
          fun h => hqS (.inl h)]
        rfl
      · rw [E.rightEnd.injOn ⟨hq', trivial⟩ ⟨hq, trivial⟩ h]
    · obtain ⟨v, -, hv⟩ := FurtherProofs.InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ
        convex_univ (τ := fun _ => R x) (fun _ => hR x) fun p => contDiffOn_const
      exact ⟨v 0, (hv 0 (mem_univ _)).1, (hv 0 (mem_univ _)).2, fun q hq hS h =>
        (h1 ⟨q, hq, hS, h⟩).elim, fun q hq hS h => (h2 ⟨q, hq, hS, h⟩).elim⟩
  choose r hr1 hRr hru hru' using hr
  obtain ⟨c, B, r', hc, hcα, hcβ, hB, hB'⟩ := E.exists_isAsymptotic hα hβ (F₄ := F₁) (N := N)
    (m := fun l x => (r x)⁻¹ * m l x) (fun z hz => hF₁.isTwistedAt (mem_univ z) (ht z hz))
    (hm.conj hF₁ hr1 hRr) (fun z hz => (hw z hz).conj hF₁ hr1 hRr) hd hG hG' hO hO'
    (fun k l => (huc k l).congr fun q hq => by
      have h1 : (q.2 : X.Y) ∉ X.link ∪ X.curve :=
        (hO.iUnion_eq.le (mem_iUnion.2 ⟨k, hq.2.1⟩) : q.2 ∈ univ \ (X.link ∪ X.curve)).2
      rw [mul_inv_rev, inv_inv, hru _ q hq.1 h1 rfl])
    (fun k l => (huc' k l).congr fun q hq => by
      have h1 : (q.2 : X'.Y) ∉ X'.link ∪ X'.curve :=
        (hO'.iUnion_eq.le (mem_iUnion.2 ⟨k, hq.2.1⟩) : q.2 ∈ univ \ (X'.link ∪ X'.curve)).2
      rw [mul_inv_rev, inv_inv, hru' _ q hq.1 h1 rfl])
  obtain ⟨R₂, hR₂, hcF, hRB⟩ := exists_isCovered_of_isChartFrame hc.isChartFrame hc.transition_eq
    E.metric E.isOriented E.isConvex c.isConnection
  refine ⟨c, fun x => (R₂ x).trans (R x), hcα, hcβ, fun x q q' => ?_, ?_, fun q hq hqS => ?_,
    fun q hq hqS => ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, hR₂, hR]
    rfl
  · have h1 := hcF.trans hF₁
    rwa [OpenPartialHomeomorph.refl_trans] at h1
  · have hq1 : q.1 < -1 := by linarith
    have h1 := (apply_eq_of_eqOnRegular hRU ⟨hq1, trivial⟩ hqS).trans (hU1 q (by linarith))
    have h2 := hRB (left q) ((lift_mem_regular_iff_notMem _).2
      (mt (E.leftEnd.isPiece.mem_iff hq1).1 hqS))
    refine (congrArg₂ (fun V V' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => (pieceTurn c.bundle E.leftEnd.index q).trans
      (V.trans V')) h2 h1).trans ?_
    exact (E.leftEnd.isPiece.pieceTurn_trans hc.isChartFrame hc.transition_eq hq1 hqS).trans
      (congrArg (fun v => quaternionTurn (star v)) (hB _ _))
  · have hq1 : 1 < q.1 := by linarith
    have h1 := (apply_eq_of_eqOnRegular hRU' ⟨hq1, trivial⟩ hqS).trans (hU1' q (by linarith))
    have h2 := hRB (right q) ((lift_mem_regular_iff_notMem _).2
      (mt (E.rightEnd.isPiece.mem_iff hq1).1 hqS))
    refine (congrArg₂ (fun V V' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => (pieceTurn c.bundle E.rightEnd.index q).trans
      (V.trans V')) h2 h1).trans ?_
    exact (E.rightEnd.isPiece.pieceTurn_trans hc.isChartFrame hc.transition_eq hq1 hqS).trans
      (congrArg (fun v => quaternionTurn (star v))
        (hB' _ _ (E.rightEnd.isPiece.timeCons_mem hq1 (Over.coord_mem _))))

end FarTopology.Excision.CobordismData
