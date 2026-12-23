/-
Marked connections over a cobordism with given limits.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Paths
import Canon.Lemmas.FurtherProofs.Excision.CobordismEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConstantEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LiftPullBack
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MarkedBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceFrames

/-!
# Marked connections over a cobordism with given limits

A bundle of quaternion algebras over the orbifold of a cobordism, which comes from bundles of two
marked connections on the ends, is the bundle of a marked connection from one to the other.

## Main result

* `FarTopology.Excision.CobordismData.exists_isAsymptotic`
-/

open scoped Manifold ContDiff Quaternion
open Set Function InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

/-- Functions may be prescribed on the values of two injective functions. -/
private theorem exists_eq_extend {ι κ K V : Type*} [Nonempty V] {f : ι → K} {g : κ → K}
    (hf : Injective f) (hg : Injective g) (u : ι → V) (v : κ → V) :
    ∃ w : K → V, (∀ i, w (f i) = u i) ∧ ∀ j, g j ∉ range f → w (g j) = v j :=
  ⟨extend f u (extend g v fun _ => Classical.arbitrary V), hf.extend_apply _ _, fun _ hj =>
    (extend_apply' _ _ _ hj).trans (hg.extend_apply _ _ _)⟩

private theorem mul_mul_inv_mul {a b c : ℍ[ℝ]} (h : c ≠ 0) : a * c * (b⁻¹ * c)⁻¹ = a * b := by
  rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc c, mul_inv_cancel₀ h, one_mul]

section

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W]
  [LindelofSpace W] {S₄ w₄ : Set W} {A₄ : BifoldAtlas 4 (𝓡 4) W S₄} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [LindelofSpace M] {S w : Set M}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g : BifoldMetric A₄} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W}
  {τ : Set ℝ} {k : A₃.Index → A₄.Index} {T : MetricFrame 𝓘(ℝ, Coord 3) (Bifold A₃) 3}
  {F : QuaternionBundle T} {T₄ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold A₄) 4} {F₄ : QuaternionBundle T₄}
  {κ μ : Type*} {O : κ → Set (Bifold A₃)} {p : κ → Bifold A₃ → ℍ[ℝ]} {N : μ → Set (Bifold A₄)}
  {m : μ → Bifold A₄ → ℍ[ℝ]}

/-- **The frames of a lift** on an end. -/
private theorem isFrameLift_pullPiece (h : IsPiece g g₃ τ collar k)
    {α : MarkedConnection A₃ univ w} {A : FrameZeroForm A₃}
    {s : A₃.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]} (hα : IsFramedBy α F O p A s)
    (hO : F.IsUnitLift (univ \ (S ∪ w) : Set M) O p)
    (hm : F₄.IsUnitLift (univ \ (S₄ ∪ w₄) : Set W) N m)
    (hw : ∀ t ∈ τ, ∀ y, collar (t, y) ∈ w₄ ↔ y ∈ w)
    (hp : ∀ j l, ContinuousOn (fun q : ℝ × Bifold A₃ => (m l (collar q))⁻¹ * p j q.2)
      {q | q.1 ∈ τ ∧ q.2 ∈ O j ∧ collar q ∈ N l})
    {P : A₃.Index × Set (Coord 3)} (hP : P ∈ α.spin.pieces) {B : FrameZeroForm A₄}
    (hB : ∀ z ∈ A₄.domain (k P.1), B (k P.1) z = A P.1 (spacePart z))
    {r : A₄.Index × Set (Coord 4) → Coord 4 → ℍ[ℝ]}
    (hr : ∀ z ∈ (pullPiece τ k P).2, r (pullPiece τ k P) z = s P (spacePart z)) :
    IsOpen (pullPiece τ k P).2 ∧
      (∀ z ∈ (pullPiece τ k P).2, A₄.IsRegularPoint (k P.1) z ∧
        A₄.chart (k P.1) z ∈ univ \ (S₄ ∪ w₄)) ∧
      (∀ z ∈ (pullPiece τ k P).2, LiftsRotation (r (pullPiece τ k P) z) (B (k P.1) z)) ∧
      ∀ l, ContinuousOn (fun z => r (pullPiece τ k P) z * m l (A₄.chart (k P.1) z))
        {z ∈ (pullPiece τ k P).2 | A₄.chart (k P.1) z ∈ N l} := by
  have hs : Continuous spacePart := continuous_snd.comp timeEquiv.symm.continuous
  have h0 : Continuous fun z : Coord 4 => z 0 := continuous_fst.comp timeEquiv.symm.continuous
  obtain ⟨hPo, hPr⟩ := α.spin.isOpen_piece P hP
  have hc {z : Coord 4} (hz : z ∈ (pullPiece τ k P).2) :
      A₄.chart (k P.1) z = collar (z 0, A₃.chart P.1 (spacePart z)) :=
    (congrArg _ (timeEquiv.apply_symm_apply z).symm).trans
      (h.chart_timeCons P.1 hz.1 (hPr _ hz.2).1.1)
  have hr' {z : Coord 4} (hz : z ∈ (pullPiece τ k P).2) : A₄.IsRegularPoint (k P.1) z :=
    h.isRegularPoint_iff.2 ⟨hz.1, (hPr _ hz.2).1⟩
  refine ⟨(h.isOpen.preimage h0).inter (hPo.preimage hs), fun z hz => ⟨hr' hz, trivial, ?_⟩,
    fun z hz => ?_, fun l z hz => ?_⟩
  · rintro (h1 | h1)
    · exact (A₄.chart_mem_iff _ _ (hr' hz).1).1 h1 (hr' hz).2
    · rw [hc hz, hw _ hz.1] at h1
      exact (hPr _ hz.2).2.2 (.inr h1)
  · rw [hr z hz, hB z (hr' hz).1]
    exact hα.liftsRotation hP _ hz.2
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hO.iUnion_eq.symm ▸ (hPr _ hz.1.2).2 :
      A₃.chart P.1 (spacePart z) ∈ ⋃ j, O j)
    have hG : IsOpen (P.2 ∩ A₃.chart P.1 ⁻¹' O j) :=
      ((A₃.continuousOn_chart P.1).mono fun x hx => (hPr x hx).1.1).isOpen_inter_preimage hPo
        (hO.isOpen j)
    have h1 := (hα.continuousOn hP j).comp hs.continuousOn
      (s := spacePart ⁻¹' (P.2 ∩ A₃.chart P.1 ⁻¹' O j)) fun z hz => hz
    have h2 := (hp j l).comp (h0.continuousOn.prodMk ((A₃.continuousOn_chart P.1).comp
      hs.continuousOn fun z hz => (hPr _ hz.1.1.2).1.1))
      (s := {z ∈ (pullPiece τ k P).2 | A₄.chart (k P.1) z ∈ N l} ∩
        spacePart ⁻¹' (P.2 ∩ A₃.chart P.1 ⁻¹' O j)) fun z hz =>
          ⟨hz.1.1.1, hz.2.2, hc hz.1.1 ▸ hz.1.2⟩
    have hn (x : Bifold A₃) : p j x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hO.isUnitFrame j).1 x])
    have hn' (x : Bifold A₄) : m l x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hm.isUnitFrame l).1 x])
    have h3 := ((h1.mono inter_subset_right).mul (h2.inv₀ fun z _ =>
      mul_ne_zero (inv_ne_zero (hn' _)) (hn _))).congr fun z hz =>
        (congrArg₂ (fun a q => a * m l q) (hr z hz.1.1) (hc hz.1.1)).trans
          (mul_mul_inv_mul (hn _)).symm
    exact (h3 z ⟨hz, hz.1.2, hj⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((hG.preimage hs).mem_nhds ⟨hz.1.2, hj⟩))

/-- The lift is a pull-back on an end if its frames are. -/
private theorem isLiftPullBack_of_isFramedBy (h : IsPiece g g₃ τ collar k)
    {α : MarkedConnection A₃ univ w} {A : FrameZeroForm A₃}
    {s : A₃.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]} (hα : IsFramedBy α F O p A s)
    {c : MarkedConnection A₄ univ w₄} {B : FrameZeroForm A₄}
    {r : A₄.Index × Set (Coord 4) → Coord 4 → ℍ[ℝ]} (hc : IsFramedBy c F₄ N m B r)
    (hr : ∀ P ∈ α.spin.pieces, pullPiece τ k P ∈ c.spin.pieces ∧
      ∀ z ∈ (pullPiece τ k P).2, r (pullPiece τ k P) z = s P (spacePart z)) :
    IsLiftPullBack c.spin α.spin τ k := by
  refine ⟨fun P hP => (hr P hP).1, fun P hP Q hQ x hx y hy e t ht => ?_⟩
  have h1 {P} (hP : P ∈ α.spin.pieces) {x} (hx : x ∈ P.2) := h.chart_timeCons P.1 ht
    ((α.spin.isOpen_piece P hP).2 x hx).1.1
  rw [hα.lift_eq hP hQ x hx y hy e]
  exact (hc.lift_eq (hr P hP).1 (hr Q hQ).1 (timeCons t x) ⟨ht, hx⟩ (timeCons t y) ⟨ht, hy⟩
    ((h1 hP hx).trans ((congrArg (fun m => collar (t, m)) e).trans (h1 hQ hy).symm))).trans
      (congrArg₂ (fun u v => u * star v) ((hr Q hQ).2 (timeCons t y) ⟨ht, hy⟩)
        ((hr P hP).2 (timeCons t x) ⟨ht, hx⟩))

omit [T2Space M] [LindelofSpace M] in
/-- Paths which vanish around the times in question are exponentially small. -/
private theorem isExpSmall_of_eq_zero {u : ℝ → FramePair A₃} {O T : Set ℝ} (hO : IsOpen O)
    (hT : T ⊆ O) (hu : ∀ t ∈ O, u t = 0) : IsExpSmall T u := by
  refine GaugeAnalysis.WebProductCylinder.isExpSmall_congr (u := fun _ => 0) hO hT
    (fun t ht i x _ => by simp [hu t ht]) ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ?_⟩⟩
  simp [show (fun _ : ℝ × Coord 3 => (0 : End3)) = 0 from rfl]

end

namespace CobordismData

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [LindelofSpace W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {κ ι μ : Type*} {T : MetricFrame 𝓘(ℝ, Coord 3) (Bifold a.atlas) 3}
  {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold b.atlas) 3} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {O : κ → Set (Bifold a.atlas)} {p : κ → Bifold a.atlas → ℍ[ℝ]}
  {O' : ι → Set (Bifold b.atlas)} {p' : ι → Bifold b.atlas → ℍ[ℝ]}

/-- **Marked connections with given limits**: the bundle `F₄` over the orbifold of a cobordism, with
the lift `m` off the surfaces, comes on the ends from bundles which belong to the marked connections
`α` and `β`.  The frames in the charts of the ends are those of `α` and `β`. -/
theorem exists_isAsymptotic (E : CobordismData a b left right S₄ w₄ φ₄)
    {α : MarkedConnection a.atlas univ X.curve} {A : FrameZeroForm a.atlas}
    {s : a.atlas.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]} (hα : IsFramedBy α F O p A s)
    {β : MarkedConnection b.atlas univ X'.curve} {A' : FrameZeroForm b.atlas}
    {s' : b.atlas.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]} (hβ : IsFramedBy β F' O' p' A' s')
    {T₄ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold E.atlas) 4} {F₄ : QuaternionBundle T₄}
    {N : μ → Set (Bifold E.atlas)} {m : μ → Bifold E.atlas → ℍ[ℝ]}
    (ht : ∀ z ∈ S₄, F₄.IsTwistedAt z) (hm : F₄.IsUnitLift (univ \ (S₄ ∪ w₄) : Set W) N m)
    (hw : ∀ z ∈ w₄ \ S₄, F₄.IsOddAt N m z) (hd : ∀ z ∈ w₄ \ S₄, IsCodimTwoAt 4 (univ \ S₄) w₄ z)
    (hF : F.cylinder.AgreesAlong F₄.toMetricBundle E.leftEnd.isPiece.map)
    (hF' : F'.cylinder.AgreesAlong F₄.toMetricBundle E.rightEnd.isPiece.map)
    (hO : F.IsUnitLift (univ \ (X.link ∪ X.curve) : Set X.Y) O p)
    (hO' : F'.IsUnitLift (univ \ (X'.link ∪ X'.curve) : Set X'.Y) O' p')
    (hp : ∀ k l, ContinuousOn (fun q : ℝ × Bifold a.atlas => (m l (left q))⁻¹ * p k q.2)
      {q | q.1 < -1 ∧ q.2 ∈ O k ∧ left q ∈ N l})
    (hp' : ∀ k l, ContinuousOn (fun q : ℝ × Bifold b.atlas => (m l (right q))⁻¹ * p' k q.2)
      {q | 1 < q.1 ∧ q.2 ∈ O' k ∧ right q ∈ N l}) :
    ∃ (c : MarkedConnection E.atlas univ w₄) (B : FrameZeroForm E.atlas)
      (r : E.atlas.Index × Set (Coord 4) → Coord 4 → ℍ[ℝ]), IsFramedBy c F₄ N m B r ∧
        E.leftEnd.IsAsymptotic c α (Iic (-2)) ∧ E.rightEnd.IsAsymptotic c β (Ici 2) ∧
        (∀ i z, B (E.leftEnd.index i) z = A i (spacePart z)) ∧
        ∀ i, ∀ z ∈ E.atlas.domain (E.rightEnd.index i),
          B (E.rightEnd.index i) z = A' i (spacePart z) := by
  have hi : Injective (pullPiece (Iio (-1)) E.leftEnd.index) := fun P Q h =>
    have h1 := eq_of_pullPiece_eq (show (-2 : ℝ) ∈ Iio (-1) by norm_num) h
    Prod.ext (E.leftEnd.index_injective h1.1) h1.2
  have hi' : Injective (pullPiece (Ioi 1) E.rightEnd.index) := fun P Q h =>
    have h1 := eq_of_pullPiece_eq (show (2 : ℝ) ∈ Ioi 1 by norm_num) h
    Prod.ext (E.rightEnd.index_injective h1.1) h1.2
  -- frames in the charts of the ends
  obtain ⟨B₀, hB₀, hB₀'⟩ := exists_eq_extend E.leftEnd.index_injective E.rightEnd.index_injective
    (fun i z => A i (spacePart z)) fun i z => A' i (spacePart z)
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_eq_extend hi hi' (fun P z => s P (spacePart z))
    fun P z => s' P (spacePart z)
  have h1 {j} {z : Coord 4} (hz : z ∈ E.atlas.domain (E.rightEnd.index j)) :
      B₀ (E.rightEnd.index j) z = A' j (spacePart z) := by
    refine congrFun (hB₀' j ?_) z
    rintro ⟨i, h⟩
    have h2 := hz
    rw [E.rightEnd.domain_index] at hz
    rw [← h, E.leftEnd.domain_index] at h2
    linarith [mem_Iio.1 h2.1, mem_Ioi.1 hz.1]
  have h2 {P} {z : Coord 4} (hz : z ∈ (pullPiece (Ioi 1) E.rightEnd.index P).2) :
      r₀ (pullPiece (Ioi 1) E.rightEnd.index P) z = s' P (spacePart z) := by
    refine congrFun (hr₀' P ?_) z
    rintro ⟨Q, h⟩
    have h2 : z ∈ (pullPiece (Iio (-1)) E.leftEnd.index Q).2 := h ▸ hz
    linarith [mem_Iio.1 h2.1, mem_Ioi.1 hz.1]
  have h3 (i) : IsChartFrame F₄ (E.leftEnd.index i) (B₀ (E.leftEnd.index i)) :=
    hB₀ i ▸ E.leftEnd.isPiece.isChartFrame hF (hα.isChartFrame i)
  obtain ⟨c, B, r, hc, hB, hQ, hrQ⟩ := exists_isFramedBy E.isConvex ht hm
    (fun z hz => hw z ⟨hz.1.1, hz.2⟩) (fun z hz => hd z ⟨hz.1.1, hz.2⟩)
    (J := range E.leftEnd.index ∪ range E.rightEnd.index) (W₀ := B₀)
    (𝒬 := pullPiece (Iio (-1)) E.leftEnd.index '' α.spin.pieces ∪
      pullPiece (Ioi 1) E.rightEnd.index '' β.spin.pieces) (s₀ := r₀) (by
        rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact h3 i
        · by_cases h : E.rightEnd.index j ∈ range E.leftEnd.index
          · obtain ⟨i, h⟩ := h
            exact h ▸ h3 i
          · exact hB₀' j h ▸ E.rightEnd.isPiece.isChartFrame hF' (hβ.isChartFrame j)) (by
        rintro _ (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
        · exact ⟨.inl ⟨P.1, rfl⟩, isFrameLift_pullPiece E.leftEnd.isPiece hα hO hm
            E.meetsInCurves.1 hp hP (fun z _ => congrFun (hB₀ P.1) z)
            fun z _ => congrFun (hr₀ P) z⟩
        · exact ⟨.inr ⟨P.1, rfl⟩, isFrameLift_pullPiece E.rightEnd.isPiece hβ hO' hm
            E.meetsInCurves.2 hp' hP (fun _ => h1) fun _ => h2⟩)
  have h4 (i z) : B (E.leftEnd.index i) z = A i (spacePart z) :=
    (congrFun (hB _ (.inl ⟨i, rfl⟩)) z).trans (congrFun (hB₀ i) z)
  have h5 {j} {z : Coord 4} (hz : z ∈ E.atlas.domain (E.rightEnd.index j)) :
      B (E.rightEnd.index j) z = A' j (spacePart z) :=
    (congrFun (hB _ (.inr ⟨j, rfl⟩)) z).trans (h1 hz)
  have h6 : IsPullBack c.bundle α.bundle (Iio (-1)) E.leftEnd.index := fun i j x y _ _ _ t _ => by
    rw [hc.transition_eq, hα.transition_eq]
    exact congrArg₂ (fun u v => u * star v) (h4 j _) (h4 i _)
  have h7 : IsPullBack c.bundle β.bundle (Ioi 1) E.rightEnd.index := fun i j x y hx hy _ t ht => by
    rw [hc.transition_eq, hβ.transition_eq]
    exact congrArg₂ (fun u v => u * star v) (h5 (E.rightEnd.isPiece.timeCons_mem ht hy.1))
      (h5 (E.rightEnd.isPiece.timeCons_mem ht hx.1))
  have h8 := isLiftPullBack_of_isFramedBy E.leftEnd.isPiece hα hc fun P hP =>
    ⟨hQ (.inl ⟨P, hP, rfl⟩), fun z hz =>
      (hrQ _ (.inl ⟨P, hP, rfl⟩) z hz).trans (congrFun (hr₀ P) z)⟩
  have h9 := isLiftPullBack_of_isFramedBy E.rightEnd.isPiece hβ hc fun P hP =>
    ⟨hQ (.inr ⟨P, hP, rfl⟩), fun z hz => (hrQ _ (.inr ⟨P, hP, rfl⟩) z hz).trans (h2 hz)⟩
  -- a connection which is constant on the ends
  obtain ⟨C, hC, hE⟩ := (E.bundleEnds h6 h7).exists_isConstantAfter E.isOriented E.isConvex
    c.isConnection (half_pos one_pos)
  refine ⟨{ c with form := C, isConnection := hC }, B, r, ⟨hc.1, hc.2, hc.3, hc.4, hc.5⟩,
    ⟨h6, h8.1, h8.2, ?_⟩, ⟨h7, h9.1, h9.2, ?_⟩, h4, fun _ _ => h5⟩
  · refine isExpSmall_of_eq_zero (O := Iio (-3 / 2)) isOpen_Iio (Iic_subset_Iio.2 (by norm_num))
      fun t ht => ?_
    obtain ⟨h10, h11⟩ := hE (.inl 0) t (show (1 : ℝ) + 1 / 2 < -1 * t by linarith [mem_Iio.1 ht])
    exact sub_eq_zero.2 (Prod.ext h10 h11)
  · refine isExpSmall_of_eq_zero (O := Ioi (3 / 2)) isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num))
      fun t ht => ?_
    obtain ⟨h10, h11⟩ := hE (.inr 0) t (show (1 : ℝ) + 1 / 2 < 1 * t by linarith [mem_Ioi.1 ht])
    exact sub_eq_zero.2 (Prod.ext h10 h11)

end CobordismData

end FarTopology.Excision
