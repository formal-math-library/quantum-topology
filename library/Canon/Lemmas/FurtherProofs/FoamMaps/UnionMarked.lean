/-
Marked bifold connections extend to more charts.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.FurtherProofs.FoamMaps.LiftParts
import Canon.Lemmas.FurtherProofs.FoamMaps.MoreCharts
import Canon.Lemmas.FurtherProofs.FoamMaps.MorePieces
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionBundle

/-!
# Marked connections in more charts

A marked connection in the charts of an atlas is a part of a marked connection in the charts of two
atlases.  In copies of charts it may have the same frames and the same lifts.

## Main results

* `InstantonWeb.SpinLift.IsPart.isMarking_iff`: markings in more charts.
* `InstantonWeb.MarkedConnection.exists_isPart`: the marked connection in the charts of two atlases.
-/

open scoped Manifold ContDiff Quaternion
open Set Function GaugeAnalysis GaugeAnalysis.BifoldConnection

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w N : Set M} {A B A' : BifoldAtlas n I M S} {f : A.Index → B.Index}

/-- The identity extends to the lifts in both directions. -/
private theorem isCompatible_symm' {R : BifoldBundle B} {N' T : Set M} {L : SpinLift R N}
    {L' : SpinLift R N'} (h : L.IsCompatible L' T fun _ _ => 1) :
    L'.IsCompatible L T fun _ _ => 1 := by
  simpa using isCompatible_symm (isBundleIso_refl R) h

private theorem isCompatible_trans' {R : BifoldBundle B} {N' N'' T : Set M} {L : SpinLift R N}
    {L' : SpinLift R N'} {L'' : SpinLift R N''} (hT : T ⊆ N')
    (h : L.IsCompatible L' T fun _ _ => 1) (h' : L'.IsCompatible L'' T fun _ _ => 1) :
    L.IsCompatible L'' T fun _ _ => 1 := by
  simpa using isCompatible_trans (isBundleIso_refl R) hT h h'

/-- **Markings in more charts** are the markings in fewer charts. -/
theorem SpinLift.IsPart.isMarking_iff {O : Set M} (hf : A.IsPart B f O) (hO : Sᶜ ⊆ O)
    (hi : Injective f) {P : BifoldBundle A} {R : BifoldBundle B} (h : P.IsPart R f)
    {L : SpinLift P N} {L' : SpinLift R N} (hL : L.IsPart L' f) :
    L.IsMarking U w ↔ L'.IsMarking U w := by
  refine and_congr_right fun hN => forall₂_congr fun m hm => and_congr_right fun _ =>
    forall_congr' fun V => forall₃_congr fun hV hmV hVU => ?_
  have h1 : V \ w ⊆ N := fun x hx => hN ▸ ⟨(hVU hx.1).1, fun h => h.elim (hVU hx.1).2 hx.2⟩
  have h2 {K : SpinLift P V} {K' : SpinLift R V} (hK : K.IsPart K' f) :=
    hL.isCompatible_iff hf hO h hK h1 sdiff_subset (isBundleIso_refl R) (τ := fun _ _ => 1)
      fun _ _ _ => rfl
  refine ⟨fun hK K' hK' => ?_, fun hK' K hK => ?_⟩
  · obtain ⟨K'', hK'', hJ⟩ := K'.exists_pieces (J := range f) fun m hm => by
      obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
      exact ⟨f i, ⟨i, rfl⟩, x, ((hf.domain_inter_eq i).ge ⟨hx, hO (hVU hm).2⟩).1,
        congrFun (hf.chart_eq i) x⟩
    obtain ⟨K, hKp, -⟩ := exists_part hf hO h K'' fun m hm => by
      obtain ⟨p, hp, x, hx, e⟩ := K''.exists_piece m hm
      obtain ⟨i, hi⟩ := hJ p hp
      exact ⟨i, p.2, hi ▸ hp, x, hx, by rw [← hf.chart_eq, hi, e]⟩
    exact hK K ((h2 hKp).2 (isCompatible_trans' sdiff_subset hK'
      (isCompatible_mono sdiff_subset (isCompatible_symm' hK''))))
  · obtain ⟨K', hKp, -⟩ := exists_isPart hf hO hi h K
    exact hK' K' ((h2 hKp).1 hK)

namespace SpinLift

variable {P : BifoldBundle B}

/-- Changes of copies of charts. -/
private theorem isLift_of_isCopy {i i' j j' : B.Index} (hi : B.IsCopy B i i')
    (hj : B.IsCopy B j j') {V : Set (Coord n)} {ψ : Coord n → Coord n} (hl : B.IsLift i' j' V ψ) :
    B.IsLift i j V ψ :=
  ⟨hl.1, hi.domain_eq ▸ hl.2.1, hj.domain_eq ▸ hl.2.2.1, hl.2.2.2.1, fun r hr => by
    rw [hi.eqOn_chart (hi.domain_eq ▸ hl.2.1 hr), hj.eqOn_chart (hj.domain_eq ▸ hl.2.2.1 hr),
      hl.2.2.2.2 r hr]⟩

/-- **Copies of pieces** of a lift, in copies of their charts with the same frames. -/
private theorem exists_copies (L : SpinLift P N) {ι : Type*} [Nonempty ι]
    {a : ι → B.Index × Set (Coord n)} {b : ι → B.Index} (ha : ∀ i, a i ∈ L.pieces)
    (hb : ∀ i, B.IsCopy B (a i).1 (b i))
    (hP : ∀ i, ∀ x ∈ (a i).2, P.transition (a i).1 (b i) x x = 1)
    (hL : ∀ i j, b i = b j → (a i).2 = (a j).2 → ∀ x ∈ (a i).2, L.lift (a i) (a j) x x = 1) :
    ∃ (N' : Set M) (L' : SpinLift P N'), N' ⊆ N ∧ L'.IsCompatible L N' (fun _ _ => 1) ∧
      ∀ i, (b i, (a i).2) ∈ L'.pieces ∧ ∀ j, ∀ x ∈ (a i).2, ∀ y ∈ (a j).2,
        B.chart (b i) x = B.chart (b j) y →
          L'.lift (b i, (a i).2) (b j, (a j).2) x y = L.lift (a i) (a j) x y := by
  let F (i : ι) : B.Index × Set (Coord n) := (b i, (a i).2)
  -- the piece of `L`
  let r : B.Index × Set (Coord n) → ι := invFun F
  have hr₁ {p} (hp : p ∈ range F) : b (r p) = p.1 := congrArg Prod.fst (invFun_eq hp)
  have hr₂ {p} (hp : p ∈ range F) : p.2 = (F (r p)).2 := congrArg Prod.snd (invFun_eq hp).symm
  have hreg (i) (x) (hx : x ∈ (a i).2) : B.IsRegularPoint (a i).1 x :=
    ((L.isOpen_piece _ (ha i)).2 x hx).1
  have hreg' (i) (x) (hx : x ∈ (a i).2) : B.IsRegularPoint (b i) x :=
    ⟨(hb i).domain_eq ▸ (hreg i x hx).1, (hb i).axes_eq ▸ (hreg i x hx).2⟩
  have hc (i) (x) (hx : x ∈ (a i).2) : B.chart (b i) x = B.chart (a i).1 x :=
    ((hb i).eqOn_chart (hreg i x hx).1).symm
  have hT (i) (x) (hx : x ∈ (a i).2) (o z) (hz : B.IsRegularPoint o z)
      (e : B.chart (b i) x = B.chart o z) :
      P.transition (b i) o x z = P.transition (a i).1 o x z := by
    rw [← P.transition_comp _ _ _ _ _ _ (hreg i x hx) (hreg' i x hx) hz (hc i x hx).symm e,
      hP i x hx, mul_one]
  have hT' (i) (x) (hx : x ∈ (a i).2) (o z) (hz : B.IsRegularPoint o z)
      (e : B.chart o z = B.chart (a i).1 x) :
      P.transition o (b i) z x = P.transition o (a i).1 z x := by
    rw [← P.transition_comp _ _ _ _ _ _ hz (hreg i x hx) (hreg' i x hx) e (hc i x hx).symm,
      hP i x hx, one_mul]
  have hcp {p} (hp : p ∈ range F) {x} (hx : x ∈ p.2) :
      x ∈ (a (r p)).2 ∧ B.chart p.1 x = B.chart (a (r p)).1 x := by
    have h1 := hr₂ hp ▸ hx
    exact ⟨h1, hr₁ hp ▸ hc _ x h1⟩
  refine ⟨⋃ i, B.chart (b i) '' (a i).2, {
    pieces := range F
    isOpen_piece := ?_
    exists_piece := fun m hm => ?_
    lift := fun p q => L.lift (a (r p)) (a (r q))
    liftsRotation := fun p hp q hq x hx y hy e => ?_
    lift_comp := fun p hp q hq o ho x hx y hy z hz e e' => ?_
    continuousOn_lift := fun p hp q hq U ψ hψ => ?_ }, ?_, ?_,
    fun i => ⟨⟨i, rfl⟩, fun j x hx y hy e => ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(L.isOpen_piece _ (ha i)).1, fun x hx => ⟨hreg' i x hx, mem_iUnion.2 ⟨i, x, hx, rfl⟩⟩⟩
  · obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 hm
    exact ⟨_, ⟨i, rfl⟩, x, hx, e⟩
  · obtain ⟨hx, ex⟩ := hcp hp hx
    obtain ⟨hy, ey⟩ := hcp hq hy
    have e' := ex.symm.trans (e.trans ey)
    rw [← hr₁ hp, ← hr₁ hq, hT _ x hx _ y (hreg' _ y hy) (by rw [hc _ x hx, hc _ y hy, e']),
      hT' _ y hy _ x (hreg _ x hx) e']
    exact L.liftsRotation _ (ha _) _ (ha _) x hx y hy e'
  · obtain ⟨hx, ex⟩ := hcp hp hx
    obtain ⟨hy, ey⟩ := hcp hq hy
    obtain ⟨hz, ez⟩ := hcp ho hz
    exact L.lift_comp _ (ha _) _ (ha _) _ (ha _) x hx y hy z hz (ex.symm.trans (e.trans ey))
      (ey.symm.trans (e'.trans ez))
  · rw [hr₂ hp, hr₂ hq]
    exact L.continuousOn_lift _ (ha _) _ (ha _) U ψ
      (isLift_of_isCopy (hb _) (hb _) (by rwa [hr₁ hp, hr₁ hq]))
  · refine iUnion_subset fun i => image_subset_iff.2 fun x hx => ?_
    rw [mem_preimage, hc i x hx]
    exact ((L.isOpen_piece _ (ha i)).2 x hx).2
  · refine ⟨fun p => L.lift (a (r p)), fun p hp o ho x hx z hz e _ => ?_,
      fun p hp p' hp' o ho o' ho' x hx x' hx' z hz z' hz' e e' e'' _ => ?_,
      fun p hp o ho U ψ hψ => ?_⟩
    · obtain ⟨hx, ex⟩ := hcp hp hx
      have hz' := ((L.isOpen_piece _ ho).2 z hz).1
      rw [mul_one, ← hr₁ hp, hT _ x hx _ z hz' (by rw [hc _ x hx, ← ex, e])]
      exact L.liftsRotation _ (ha _) _ ho x hx z hz (ex.symm.trans e)
    · obtain ⟨hx, ex⟩ := hcp hp hx
      obtain ⟨hx', ex'⟩ := hcp hp' hx'
      have h1 := ex.symm.trans (e.trans ex')
      rw [L.lift_comp _ (ha _) _ (ha _) _ ho' x hx x' hx' z' hz' h1
        (h1.symm.trans (ex.symm.trans e'')), L.lift_comp _ (ha _) _ ho _ ho' x hx z hz z' hz'
          (ex.symm.trans e') (e'.symm.trans e'')]
    · rw [hr₂ hp]
      exact (L.continuousOn_lift _ (ha _) _ ho U ψ (isLift_of_isCopy (hb _)
        ⟨rfl, rfl, fun _ _ => rfl⟩ (by rwa [hr₁ hp]))).mono fun ρ hρ => ⟨hρ.1, hρ.2.1⟩
  · have hi : F i ∈ range F := ⟨i, rfl⟩
    have hj : F j ∈ range F := ⟨j, rfl⟩
    obtain ⟨hx', ex⟩ := hcp hi hx
    obtain ⟨hy', ey⟩ := hcp hj hy
    rw [hc i x hx, hc j y hy] at e
    have h1 := L.lift_comp _ (ha _) _ (ha i) _ (ha j) x hx' x hx y hy
      (ex.symm.trans (hc i x hx)) e
    have h2 := L.lift_comp _ (ha _) _ (ha _) _ (ha j) x hx' y hy' y hy
      (ex.symm.trans ((hc i x hx).trans (e.trans ((hc j y hy).symm.trans ey))))
      (ey.symm.trans (hc j y hy))
    rw [hL _ i (hr₁ hi) (hr₂ hi).symm x hx', mul_one] at h1
    rw [hL _ j (hr₁ hj) (hr₂ hj).symm y hy', one_mul] at h2
    exact h2.trans h1.symm

end SpinLift

/-- **Marked connections extend to more charts** with convex domains.  Copies of charts may have the
same frames, and copies of pieces the same lifts. -/
theorem MarkedConnection.exists_isPart (c : MarkedConnection A U w) (h : A.HasLifts A')
    (h' : A'.HasLifts A) (hA' : ∀ j, Convex ℝ (A'.domain j)) {K : Type*} {s : K → A.Index}
    {s' : K → A'.Index} (hs : ∀ k, A.IsCopy A' (s k) (s' k)) (hc : ∀ k l x, s' k = s' l →
      A.IsRegularPoint (s k) x → c.bundle.transition (s k) (s l) x x = 1)
    {Q : Set (K × Set (Coord n))} (hQ : ∀ q ∈ Q, (s q.1, q.2) ∈ c.spin.pieces)
    (hQ' : ∀ q ∈ Q, ∀ r ∈ Q, s' q.1 = s' r.1 → q.2 = r.2 → ∀ x ∈ q.2,
      c.spin.lift (s q.1, q.2) (s r.1, r.2) x x = 1) :
    ∃ (c' : MarkedConnection A' U w) (R : MarkedConnection (A.union A' h h') U w),
      c.IsPart R Sum.inl ∧ c'.IsPart R Sum.inr ∧
      (∀ k x, A.IsRegularPoint (s k) x →
        R.bundle.transition (.inl (s k)) (.inr (s' k)) x x = 1) ∧
      ∀ q ∈ Q, (s' q.1, q.2) ∈ c'.spin.pieces ∧ ∀ r ∈ Q, ∀ x ∈ q.2, ∀ y ∈ r.2,
        A'.chart (s' q.1) x = A'.chart (s' r.1) y →
          c'.spin.lift (s' q.1, q.2) (s' r.1, r.2) x y =
            c.spin.lift (s q.1, q.2) (s r.1, r.2) x y := by
  have hA := BifoldAtlas.isPart_inl h h'
  have hB := BifoldAtlas.isPart_inr h h'
  obtain ⟨R, hR, hRs⟩ := c.bundle.exists_isPart_union h h' hA' hs hc
  obtain ⟨C, hC, hCc⟩ := hR.exists_isConnection hA c.isConnection
  obtain ⟨L₀, hL₀, hL₀i⟩ := SpinLift.exists_isPart hA (subset_univ _) Sum.inl_injective hR c.spin
  -- the pieces in the charts of the second atlas
  obtain ⟨L₁, hL₁, hL₁c, hL₁Q⟩ : ∃ L₁ : SpinLift R (U \ (S ∪ w)),
      L₀.IsCompatible L₁ (U \ (S ∪ w)) (fun _ _ => 1) ∧
      (∀ m ∈ U \ (S ∪ w), ∃ i V, (.inr i, V) ∈ L₁.pieces ∧ ∃ x ∈ V, A'.chart i x = m) ∧
      ∀ q ∈ Q, (.inr (s' q.1), q.2) ∈ L₁.pieces ∧ ∀ r ∈ Q, ∀ x ∈ q.2, ∀ y ∈ r.2,
        A'.chart (s' q.1) x = A'.chart (s' r.1) y →
          L₁.lift (.inr (s' q.1), q.2) (.inr (s' r.1), r.2) x y =
            c.spin.lift (s q.1, q.2) (s r.1, r.2) x y := by
    obtain ⟨L₁, hL₁, hJ⟩ := L₀.exists_pieces (J := range Sum.inr) fun m _ => by
      obtain ⟨j, x, hx, e⟩ := A'.exists_chart m
      exact ⟨.inr j, ⟨j, rfl⟩, x, hx, e⟩
    have h1 := isCompatible_symm' hL₁
    have h2 (m) (hm : m ∈ U \ (S ∪ w)) :
        ∃ i V, (.inr i, V) ∈ L₁.pieces ∧ ∃ x ∈ V, A'.chart i x = m := by
      obtain ⟨⟨b, V⟩, hp, x, hx, e⟩ := L₁.exists_piece m hm
      obtain ⟨j, rfl⟩ := hJ _ hp
      exact ⟨j, V, hp, x, hx, e⟩
    rcases isEmpty_or_nonempty Q with hQe | hQe
    · exact ⟨L₁, h1, h2, fun q hq => isEmptyElim (⟨q, hq⟩ : Q)⟩
    obtain ⟨N, L₂, hN, hL₂, hL₂Q⟩ := L₀.exists_copies (ι := Q)
      (a := fun q => (.inl (s q.1.1), q.1.2)) (b := fun q => .inr (s' q.1.1))
      (fun q => hL₀.mem_pieces (hQ q q.2))
      (fun q => ⟨(hs _).axes_eq, (hs _).domain_eq, (hs _).eqOn_chart⟩)
      (fun q x hx => hRs _ x ((c.spin.isOpen_piece _ (hQ q q.2)).2 x hx).1)
      (fun q r e e' x hx => (congrFun₂ (hL₀.lift_eq (hQ q q.2) (hQ r r.2)) x x).trans
        (hQ' q q.2 r r.2 (Sum.inr_injective e) e' x hx))
    obtain ⟨L₃, hL₃, h3, h4⟩ := SpinLift.exists_union hN
      (isCompatible_trans' hN hL₂ (isCompatible_mono hN h1))
    have h5 (p) (hp : p ∈ L₁.pieces) : p ∈ L₃.pieces := by
      by_cases hp' : p ∈ L₂.pieces
      exacts [(h3 p hp').1, (h4 p ⟨hp, hp'⟩).1]
    refine ⟨L₃, isCompatible_trans' subset_rfl h1 (isCompatible_symm' hL₃), fun m hm => ?_,
      fun q hq => ⟨(h3 _ (hL₂Q ⟨q, hq⟩).1).1, fun r hr x hx y hy e => ?_⟩⟩
    · obtain ⟨i, V, hV, hx⟩ := h2 m hm
      exact ⟨i, V, h5 _ hV, hx⟩
    · refine (congrFun₂ ((h3 _ (hL₂Q ⟨q, hq⟩).1).2 _ (hL₂Q ⟨r, hr⟩).1) x y).trans ?_
      exact ((hL₂Q ⟨q, hq⟩).2 ⟨r, hr⟩ x hx y hy e).trans
        (congrFun₂ (hL₀.lift_eq (hQ q hq) (hQ r hr)) x y)
  obtain ⟨L, -, hL, hL'⟩ := SpinLift.exists_union subset_rfl hL₁
  have hi {i V} (hV : (Sum.inr i, V) ∈ L₁.pieces) : (Sum.inr i, V) ∈ L₁.pieces \ L₀.pieces :=
    ⟨hV, fun h => (hL₀i _ h).elim fun _ => Sum.inl_ne_inr⟩
  have hcL : c.spin.IsPart L Sum.inl := ⟨fun hp => (hL _ (hL₀.mem_pieces hp)).1, fun hp hq =>
    ((hL _ (hL₀.mem_pieces hp)).2 _ (hL₀.mem_pieces hq)).trans (hL₀.lift_eq hp hq)⟩
  -- the part in the charts of the second atlas
  let P : BifoldBundle A' :=
    { transition := fun i j => R.transition (.inr i) (.inr j)
      isRotation := fun i j => R.isRotation (.inr i) (.inr j)
      transition_self := fun i => R.transition_self (.inr i)
      transition_comp := fun i j l => R.transition_comp (.inr i) (.inr j) (.inr l)
      exists_extension := fun i j => R.exists_extension (.inr i) (.inr j)
      nontrivial_action := fun i => R.nontrivial_action (.inr i) }
  obtain ⟨K, hK, hKp⟩ := SpinLift.exists_part (P := P) hB (subset_univ _) (fun _ _ => rfl) L
    fun m hm => by
      obtain ⟨i, V, hV, hx⟩ := hL₁c m hm
      exact ⟨i, V, (hL' _ (hi hV)).1, hx⟩
  have hLm := (hcL.isMarking_iff hA (subset_univ _) Sum.inl_injective hR).1 c.isMarking
  refine ⟨⟨P, fun i => C (.inr i), ⟨fun i => hC.1 (.inr i), fun i => hC.2.1 (.inr i),
    fun i => hC.2.2.1 (.inr i), fun i j => hC.2.2.2 (.inr i) (.inr j)⟩, K,
      (hK.isMarking_iff hB (subset_univ _) Sum.inr_injective fun _ _ => rfl).2 hLm⟩,
    ⟨R, C, hC, L, hLm⟩, ⟨hR, hCc, hcL.mem_pieces, hcL.lift_eq⟩,
    ⟨fun _ _ => rfl, fun _ => rfl, hK.mem_pieces, hK.lift_eq⟩, hRs, fun q hq => ?_⟩
  have h1 (q) (hq : q ∈ Q) := hL' _ (hi (hL₁Q q hq).1)
  refine ⟨hKp (s' q.1, q.2) (h1 q hq).1, fun r hr x hx y hy e => ?_⟩
  refine (congrFun₂ (hK.lift_eq (p := (s' q.1, q.2)) (q := (s' r.1, r.2)) (hKp _ (h1 q hq).1)
    (hKp _ (h1 r hr).1)) x y).symm.trans ?_
  exact (congrFun₂ ((h1 q hq).2 _ (hi (hL₁Q r hr).1)) x y).trans ((hL₁Q q hq).2 r hr x hx y hy e)

end InstantonWeb
