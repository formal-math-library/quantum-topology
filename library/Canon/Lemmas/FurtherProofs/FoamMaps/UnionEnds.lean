/-
Marked connections with given ends in the charts of two atlases.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Paths
import Canon.Lemmas.FurtherProofs.FoamMaps.TurnedFrames
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionMarked
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LiftPullBack

/-!
# Marked connections with given ends over two atlases

A marked connection on a cobordism with cylindrical ends may be given in the charts of another
atlas.  Its frames and lifts on the ends may be kept, so it has the same limits.

## Main results

* `InstantonWeb.ProductEnd.isCopy_index`: the charts of the ends.
* `InstantonWeb.ProductEnd.fst_chart_index`: the times of the points of an end.
* `InstantonWeb.CylinderCobordism.exists_isAsymptotic_of_isPart`: the marked connection.
* `InstantonWeb.CylinderCobordism.exists_isAsymptotic`: the case of one cobordism.
-/

open scoped Manifold
open Set InstantonWeb GaugeAnalysis.WebProductCylinder FurtherProofs.Orbifold.Official

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {S₄ U₄ w₄ : Set (ℝ × M)}

section End

variable {A : BifoldAtlas 3 I M S} {B B' : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
  {g : BifoldMetric A} {g₁ : BifoldMetric B} {g₂ : BifoldMetric B'} {T T' : Set ℝ}
  (e : ProductEnd g₁ g T) (e' : ProductEnd g₂ g T)

/-- The charts of an end in two atlases. -/
theorem InstantonWeb.ProductEnd.isCopy_index (i : A.Index) :
    B.IsCopy B' (e.index i) (e'.index i) := by
  refine ⟨(e.axes_index i).trans (e'.axes_index i).symm,
    (e.domain_index i).trans (e'.domain_index i).symm, fun z hz => ?_⟩
  rw [e.domain_index] at hz
  rw [← show timeCons (z 0) (spacePart z) = z from timeEquiv.apply_symm_apply z,
    e.chart_index i _ hz.1 _ hz.2, e'.chart_index i _ hz.1 _ hz.2]

omit e' in
/-- The time of a point of an end. -/
theorem InstantonWeb.ProductEnd.fst_chart_index {i : A.Index} {z : Coord 4}
    (hz : z ∈ B.domain (e.index i)) : (B.chart (e.index i) z).1 = z 0 ∧ z 0 ∈ T := by
  rw [e.domain_index] at hz
  have h := e.chart_index i _ hz.1 _ hz.2
  rw [show timeCons (z 0) (spacePart z) = z from timeEquiv.apply_symm_apply z] at h
  exact ⟨congrArg Prod.fst h, hz.1⟩

variable {e e'} in
/-- The frames and lifts on an end are those of the limit, so they agree in copies of one chart. -/
private theorem eq_one_of_isReduced (hT : IsOpen T) {c : MarkedConnection B U₄ w₄}
    {α : MarkedConnection A U w} (hα : e.IsAsymptotic c α T') (hαr : α.IsReduced) {i j : A.Index}
    (hij : e'.index i = e'.index j) {z : Coord 4} :
    (B.IsRegularPoint (e.index i) z → c.bundle.transition (e.index i) (e.index j) z z = 1) ∧
      ∀ {V V' : Set (Coord 3)}, (i, V) ∈ α.spin.pieces → (j, V') ∈ α.spin.pieces →
        {z | z 0 ∈ T ∧ spacePart z ∈ V} = {z | z 0 ∈ T ∧ spacePart z ∈ V'} →
          z ∈ {z | z 0 ∈ T ∧ spacePart z ∈ V} → c.spin.lift
            (e.index i, {z | z 0 ∈ T ∧ spacePart z ∈ V})
              (e.index j, {z | z 0 ∈ T ∧ spacePart z ∈ V'}) z z = 1 := by
  have hz : timeCons (z 0) (spacePart z) = z := timeEquiv.apply_symm_apply z
  refine ⟨fun h => ?_, fun {V V'} hp hq h hV => ?_⟩
  · obtain ⟨h1, h2⟩ := (e.isPiece hT).isRegularPoint_iff.1 h
    have h3 := (e'.isPiece hT).isCopy h1 hij
    have h4 := hα.1 i j _ _ h2 (h3.isRegularPoint h2) (h3.eqOn_chart h2.1) _ h1
    rwa [hz, hαr.transition_eq_one h3 h2] at h4
  · have h3 := (e'.isPiece hT).isCopy hV.1 hij
    have h5 : V = V' := by
      ext x
      have h2 := congrArg (timeCons (z 0) x ∈ ·) h
      simpa [hV.1, timeCons, spacePart] using h2
    have h4 := hα.2.2.1 _ hp _ hq _ hV.2 _ (h5 ▸ hV.2)
      (h3.eqOn_chart ((α.spin.isOpen_piece _ hp).2 _ hV.2).1.1) _ hV.1
    rwa [hz, hαr.lift_eq_one hp hq h3 h5 hV.2] at h4

/-- A marked connection in the charts of another atlas tends to the same limit, if its frames and
lifts on the end are the same. -/
private theorem isAsymptotic_of_isPart {D : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
    {h : D.HasLifts B'} {h' : B'.HasLifts D} {s : A.Index → D.Index}
    (hs : ∀ i, B.IsCopy D (e.index i) (s i)) (hT : IsOpen T) {O : Set ℝ} (hO : IsOpen O)
    (hT' : T' ⊆ O) (hOT : O ⊆ T) {c : MarkedConnection B U₄ w₄} {d : MarkedConnection B' U₄ w₄}
    {R : MarkedConnection (D.union B' h h') U₄ w₄} (hc : ∀ i j,
      R.bundle.transition (.inl (s i)) (.inl (s j)) = c.bundle.transition (e.index i) (e.index j))
    (hcf : ∀ i, ∀ z ∈ B.domain (e.index i), z 0 ∈ O → R.form (.inl (s i)) z = c.form (e.index i) z)
    (hd : d.IsPart R .inr) {α : MarkedConnection A U w} (hα : e.IsAsymptotic c α T')
    (hR : ∀ i z, D.IsRegularPoint (s i) z →
      R.bundle.transition (.inl (s i)) (.inr (e'.index i)) z z = 1)
    (hp : ∀ p ∈ α.spin.pieces, pullPiece T e'.index p ∈ d.spin.pieces)
    (hl : ∀ p ∈ α.spin.pieces, ∀ q ∈ α.spin.pieces, ∀ z ∈ (pullPiece T e'.index p).2,
      ∀ z' ∈ (pullPiece T e'.index q).2, B'.chart (e'.index p.1) z = B'.chart (e'.index q.1) z' →
        d.spin.lift (pullPiece T e'.index p) (pullPiece T e'.index q) z z' =
          c.spin.lift (pullPiece T e.index p) (pullPiece T e.index q) z z') :
    e'.IsAsymptotic d α T' := by
  have hP := e.isPiece hT
  have hP' := e'.isPiece hT
  refine ⟨fun i j x y hx hy e₁ t ht => ?_, hp, fun p hp q hq x hx y hy e₁ t ht => ?_, ?_⟩
  · have h1 {i x} (hx : A.IsRegularPoint i x) : D.IsRegularPoint (s i) (timeCons t x) :=
      (hs i).isRegularPoint (hP.isRegularPoint_iff.2 ⟨ht, hx⟩)
    have h2 {i x} (hx : A.IsRegularPoint i x) : B'.IsRegularPoint (e'.index i) (timeCons t x) :=
      hP'.isRegularPoint_iff.2 ⟨ht, hx⟩
    have h0 {i x} (hx : x ∈ A.domain i) : B.chart (e.index i) (timeCons t x) =
        D.chart (s i) (timeCons t x) := (hs i).eqOn_chart (hP.timeCons_mem ht hx)
    have h3 : D.chart (s i) (timeCons t x) = D.chart (s j) (timeCons t y) := by
      rw [← h0 hx.1, ← h0 hy.1, e.chart_index i t ht x hx.1, e.chart_index j t ht y hy.1, e₁]
    have h4 {i x} (hx : x ∈ A.domain i) : D.chart (s i) (timeCons t x) =
        B'.chart (e'.index i) (timeCons t x) :=
      (h0 hx).symm.trans ((e.isCopy_index e' i).eqOn_chart (hP.timeCons_mem ht hx))
    rw [← hα.1 i j x y hx hy e₁ t ht, ← hc, ← hd.bundle]
    have h5 := R.bundle.transition_comp (.inl (s i)) (.inr (e'.index i)) (.inr (e'.index j))
      _ _ _ (h1 hx) (h2 hx) (h2 hy) (h4 hx.1) ((h4 hx.1).symm.trans (h3.trans (h4 hy.1)))
    have h6 := R.bundle.transition_comp (.inl (s i)) (.inl (s j)) (.inr (e'.index j))
      _ _ _ (h1 hx) (h1 hy) (h2 hy) h3 (h4 hy.1)
    rw [hR i _ (h1 hx), mul_one] at h5
    rw [hR j _ (h1 hy), one_mul] at h6
    exact h5.trans h6.symm
  · refine (hl p hp q hq (timeCons t x) ⟨ht, hx⟩ (timeCons t y) ⟨ht, hy⟩ ?_).trans
      (hα.2.2.1 p hp q hq x hx y hy e₁ t ht)
    rw [e'.chart_index _ t ht x ((α.spin.isOpen_piece p hp).2 x hx).1.1,
      e'.chart_index _ t ht y ((α.spin.isOpen_piece q hq).2 y hy).1.1, e₁]
  · have h1 (i) : IsFrameChange R.bundle (.inl (s i)) (.inr (e'.index i)) (D.domain (s i)) id
        fun _ => 1 := by
      have h2 := e.isCopy_index e' i
      have h3 := (hs i).domain_eq
      refine ⟨⟨D.isOpen_domain _, Subset.rfl, (h3.symm.trans h2.domain_eq) ▸ mapsTo_id _,
        contDiffOn_id, fun z hz => ?_⟩, contDiffOn_const, fun hz hf => (hR i _ ⟨hz, hf⟩).symm⟩
      exact ((h2.eqOn_chart (h3 ▸ hz)).symm.trans ((hs i).eqOn_chart (h3 ▸ hz)))
    have h2 (i z) (hz : z ∈ B.domain (e.index i)) (hz' : z 0 ∈ O) (μ) :
        d.form (e'.index i) z μ = c.form (e.index i) z μ := by
      have h3 := (h1 i).mul_connection R.isConnection ((hs i).domain_eq ▸ hz) μ
      have h4 (a : End3) : (0 : ℝ) • a = 0 := zero_smul ℝ a
      simp [jacobian, pderiv, h4] at h3
      rw [← hd.form_eq, h3, hcf i z hz hz']
    refine isExpSmall_congr hO hT' (fun t ht i x hx => ⟨?_, fun μ => ?_⟩) hα.2.2.2
    · exact congrArg (· - _) (h2 i _ (hP.timeCons_mem (hOT ht) hx) ht 0).symm
    · exact congrArg (· - _) (h2 i _ (hP.timeCons_mem (hOT ht) hx) ht μ.succ).symm

end End

namespace InstantonWeb.CylinderCobordism

variable {S' U' w' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {g : BifoldMetric A} {π : Perturbation A U w} {g' : BifoldMetric A'} {π' : Perturbation A' U' w'}
  {X Y : CylinderCobordism g π g' π' S₄ U₄ w₄}

/-- **Marked connections with given ends** in the charts of two atlases.  The first atlas `B` has
the charts of the ends of a cobordism, and on the ends its marked connection is a given one. -/
theorem exists_isAsymptotic_of_isPart {B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
    {f : X.atlas.Index → B.Index}
    (hf : ∀ i, X.atlas.IsCopy B (X.left.index i) (f (X.left.index i)))
    (hf' : ∀ i, X.atlas.IsCopy B (X.right.index i) (f (X.right.index i))) (h : B.HasLifts Y.atlas)
    (h' : Y.atlas.HasLifts B) (hY : ∀ i, Convex ℝ (Y.atlas.domain i))
    {c : MarkedConnection X.atlas U₄ w₄} {c' : MarkedConnection B U₄ w₄}
    (hc : c.bundle.IsPart c'.bundle f) (hcs : c.spin.IsPart c'.spin f)
    (hcf : ∀ i, ∀ x ∈ X.atlas.domain i, (X.atlas.chart i x).1 ∉ Icc (-1 / 2 : ℝ) (3 / 2) →
      c'.form (f i) x = c.form i x) {α : MarkedConnection A U w} {β : MarkedConnection A' U' w'}
    (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2))
    (hαr : α.IsReduced) (hβr : β.IsReduced) :
    ∃ (d : MarkedConnection Y.atlas U₄ w₄) (R : MarkedConnection (B.union Y.atlas h h') U₄ w₄),
      c'.IsPart R Sum.inl ∧ d.IsPart R Sum.inr ∧
      Y.left.IsAsymptotic d α (Iic (-1)) ∧ Y.right.IsAsymptotic d β (Ici 2) ∧
      (∀ i x t, A.IsRegularPoint i x → t < 0 → R.bundle.transition (.inl (f (X.left.index i)))
        (.inr (Y.left.index i)) (timeCons t x) (timeCons t x) = 1) ∧
      ∀ i x t, A'.IsRegularPoint i x → 1 < t → R.bundle.transition (.inl (f (X.right.index i)))
        (.inr (Y.right.index i)) (timeCons t x) (timeCons t x) = 1 := by
  let Q : Set ((A.Index ⊕ A'.Index) × Set (Coord 4)) :=
    {q | (∃ p ∈ α.spin.pieces, q = (.inl p.1, (pullPiece (Iio 0) X.left.index p).2)) ∨
      ∃ p ∈ β.spin.pieces, q = (.inr p.1, (pullPiece (Ioi 1) X.right.index p).2)}
  let s := Sum.elim X.left.index X.right.index
  have hl := isOpen_Iio (a := (0 : ℝ))
  have hr := isOpen_Ioi (a := (1 : ℝ))
  have hne {z : Coord 4} (hz : z 0 < 0) (hz' : 1 < z 0) : False :=
    lt_asymm (hz.trans zero_lt_one) hz'
  have hne' {i j} {z : Coord 4} (hz : z ∈ X.atlas.domain (X.left.index i))
      (hz' : z ∈ X.atlas.domain (X.right.index j)) : False :=
    hne ((X.left.domain_index i).le hz).1 ((X.right.domain_index j).le hz').1
  have hQ : ∀ q ∈ Q, (s q.1, q.2) ∈ c.spin.pieces := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [hα.2.1 p hp, hβ.2.1 p hp]
  have hs := Sum.rec (motive := fun k => X.atlas.IsCopy Y.atlas (s k)
    (Sum.elim Y.left.index Y.right.index k)) (X.left.isCopy_index Y.left)
      (X.right.isCopy_index Y.right)
  have hB : ∀ k, X.atlas.IsCopy B (s k) (f (s k)) := Sum.rec hf hf'
  have hBr {k z} (hz : B.IsRegularPoint (f (s k)) z) : X.atlas.IsRegularPoint (s k) z :=
    ⟨(hB k).domain_eq ▸ hz.1, (hB k).axes_eq ▸ hz.2⟩
  obtain ⟨d, R, hR, hd, h1, h2⟩ := c'.exists_isPart h h' hY (s := fun k => f (s k))
    (fun k => ⟨(hB k).axes_eq.symm.trans (hs k).axes_eq, (hB k).domain_eq.symm.trans
      (hs k).domain_eq, fun z hz => ((hB k).eqOn_chart ((hB k).domain_eq ▸ hz)).symm.trans
        ((hs k).eqOn_chart ((hB k).domain_eq ▸ hz))⟩) (fun k l z e hz => by
    rw [hc]
    replace hz := hBr hz
    have hz' : z ∈ X.atlas.domain (s l) := (hs l).domain_eq ▸ e ▸ (hs k).domain_eq ▸ hz.1
    rcases k with i | i <;> rcases l with j | j
    exacts [(eq_one_of_isReduced hl hα hαr e).1 hz, (hne' hz.1 hz').elim, (hne' hz' hz.1).elim,
      (eq_one_of_isReduced hr hβ hβr e).1 hz]) (fun q hq => hcs.mem_pieces (hQ q hq)) (by
    intro q hq r hr'
    rw [hcs.lift_eq (hQ q hq) (hQ r hr')]
    obtain ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ := hq <;> obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hr' <;>
      intro e e' z hz
    exacts [(eq_one_of_isReduced hl hα hαr e).2 hp hq e' hz, (hne hz.1 (e'.le hz).1).elim,
      (hne (e'.le hz).1 hz.1).elim, (eq_one_of_isReduced hr hβ hβr e).2 hp hq e' hz])
  have h3 {p q} (hp : p ∈ Q) (hq : q ∈ Q) {x} (hx : x ∈ p.2) {y} (hy : y ∈ q.2)
      (e : Y.atlas.chart _ x = Y.atlas.chart _ y) :=
    ((h2 p hp).2 q hq x hx y hy e).trans (congrFun₂ (hcs.lift_eq (hQ p hp) (hQ q hq)) x y)
  have h4 {p} (hp : p ∈ α.spin.pieces) :
      ((.inl p.1, (pullPiece (Iio 0) X.left.index p).2) : (A.Index ⊕ A'.Index) × Set (Coord 4)) ∈
        Q := .inl ⟨p, hp, rfl⟩
  have h5 {p} (hp : p ∈ β.spin.pieces) :
      ((.inr p.1, (pullPiece (Ioi 1) X.right.index p).2) : (A.Index ⊕ A'.Index) × Set (Coord 4)) ∈
        Q := .inr ⟨p, hp, rfl⟩
  refine ⟨d, R, hR, hd,
    isAsymptotic_of_isPart X.left Y.left hf hl (isOpen_Iio (a := (-1 / 2 : ℝ)))
      (Iic_subset_Iio.2 (by norm_num)) (Iio_subset_Iio (by norm_num))
      (fun i j => (hR.bundle _ _).trans (hc _ _)) (fun i z hz ht =>
        (congrFun (hR.form_eq _) z).trans (hcf _ z hz fun h => ?_)) hd hα
      (fun i => h1 (.inl i)) (fun p hp => (h2 _ (h4 hp)).1)
      fun p hp q hq z hz z' hz' => h3 (h4 hp) (h4 hq) hz hz',
    isAsymptotic_of_isPart X.right Y.right hf' hr (isOpen_Ioi (a := (3 / 2 : ℝ)))
      (Ici_subset_Ioi.2 (by norm_num)) (Ioi_subset_Ioi (by norm_num))
      (fun i j => (hR.bundle _ _).trans (hc _ _)) (fun i z hz ht =>
        (congrFun (hR.form_eq _) z).trans (hcf _ z hz fun h => ?_)) hd hβ
      (fun i => h1 (.inr i)) (fun p hp => (h2 _ (h5 hp)).1)
      fun p hp q hq z hz z' hz' => h3 (h5 hp) (h5 hq) hz hz',
    fun i x t hx ht => h1 (.inl i) _ ((hf i).isRegularPoint
      ((X.left.isPiece hl).isRegularPoint_iff.2 ⟨ht, hx⟩)),
    fun i x t hx ht => h1 (.inr i) _ ((hf' i).isRegularPoint
      ((X.right.isPiece hr).isRegularPoint_iff.2 ⟨ht, hx⟩))⟩
  · linarith [h.1, mem_Iio.1 ht, (X.left.fst_chart_index hz).1]
  · linarith [h.2, mem_Ioi.1 ht, (X.right.fst_chart_index hz).1]

/-- **Marked connections with given ends** in the charts of two atlases of one cobordism. -/
theorem exists_isAsymptotic (h : X.atlas.HasLifts Y.atlas) (h' : Y.atlas.HasLifts X.atlas)
    (hY : ∀ i, Convex ℝ (Y.atlas.domain i)) {c : MarkedConnection X.atlas U₄ w₄}
    {α : MarkedConnection A U w} {β : MarkedConnection A' U' w'}
    (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2))
    (hαr : α.IsReduced) (hβr : β.IsReduced) :
    ∃ (d : MarkedConnection Y.atlas U₄ w₄)
      (R : MarkedConnection (X.atlas.union Y.atlas h h') U₄ w₄),
      c.IsPart R Sum.inl ∧ d.IsPart R Sum.inr ∧
      Y.left.IsAsymptotic d α (Iic (-1)) ∧ Y.right.IsAsymptotic d β (Ici 2) ∧
      (∀ i x t, A.IsRegularPoint i x → t < 0 → R.bundle.transition (.inl (X.left.index i))
        (.inr (Y.left.index i)) (timeCons t x) (timeCons t x) = 1) ∧
      ∀ i x t, A'.IsRegularPoint i x → 1 < t → R.bundle.transition (.inl (X.right.index i))
        (.inr (Y.right.index i)) (timeCons t x) (timeCons t x) = 1 :=
  exists_isAsymptotic_of_isPart (f := id) (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩)
    (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩) h h' hY (fun _ _ => rfl)
    ⟨id, fun _ _ => rfl⟩ (fun _ _ _ _ => rfl) hα hβ hαr hβr

end InstantonWeb.CylinderCobordism
