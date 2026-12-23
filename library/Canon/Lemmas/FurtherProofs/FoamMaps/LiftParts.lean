/-
Lifts of bifold bundles in the charts of a larger atlas.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionAtlas

/-!
# Lifts in more charts

A lift of a bifold bundle to the unit quaternions is given by pieces of charts.  In the charts of a
larger atlas it has the same pieces, and more.  An isomorphism of bundles extends to the lifts in
the charts of the larger atlas if and only if it does in those of the smaller one.

## Main definition

* `InstantonWeb.SpinLift.IsPart L L' f`: the lift `L` is a part of the lift `L'` in more charts.

## Main results

* `InstantonWeb.SpinLift.exists_isPart`: a lift in more charts.
* `InstantonWeb.SpinLift.exists_part`: a lift in fewer charts.
* `InstantonWeb.SpinLift.IsPart.isCompatible_iff`: isomorphisms.
-/

open scoped Manifold ContDiff Quaternion
open Set Function GaugeAnalysis GaugeAnalysis.BifoldConnection

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A B : BifoldAtlas n I M S} {f : A.Index → B.Index}

namespace BifoldAtlas.IsPart

variable {O : Set M} {i j : A.Index} {x : Coord n}

/-- The free points are the same. -/
theorem isRegularPoint_iff (hf : A.IsPart B f O) (hO : Sᶜ ⊆ O) :
    B.IsRegularPoint (f i) x ↔ A.IsRegularPoint i x := by
  have h1 (hx : A.chart i x ∉ S) : x ∈ B.domain (f i) ↔ x ∈ A.domain i := by
    simpa [hO hx] using congrArg (x ∈ ·) (hf.domain_inter_eq i)
  rw [IsRegularPoint, hf.axes_eq, IsRegularPoint]
  refine and_congr_left fun hx => ⟨fun h => (h1 ?_).1 h, fun h => (h1 ?_).2 h⟩
  · rw [← hf.chart_eq, B.chart_mem_iff _ x h, hf.axes_eq, not_not]
    exact hx
  · rw [A.chart_mem_iff i x h, not_not]
    exact hx

theorem isLift_iff (hf : A.IsPart B f) {U : Set (Coord n)} {ψ : Coord n → Coord n} :
    B.IsLift (f i) (f j) U ψ ↔ A.IsLift i j U ψ := by
  rw [IsLift, hf.domain_eq, hf.domain_eq, hf.chart_eq, hf.chart_eq, IsLift]

end BifoldAtlas.IsPart

variable {P P' : BifoldBundle A} {R R' : BifoldBundle B} {N N' N₁ N₁' T : Set M}

namespace SpinLift

/-- In the charts `f i` the lift `L'` has the pieces of the lift `L`. -/
structure IsPart (L : SpinLift P N) (L' : SpinLift R N') (f : A.Index → B.Index) : Prop where
  mem_pieces {p : A.Index × Set (Coord n)} : p ∈ L.pieces → (f p.1, p.2) ∈ L'.pieces
  lift_eq {p q : A.Index × Set (Coord n)} : p ∈ L.pieces → q ∈ L.pieces →
    L'.lift (f p.1, p.2) (f q.1, q.2) = L.lift p q

/-- Changes of charts between two pieces. -/
private theorem isLift_pieces {D : BifoldAtlas n I M S} {p q : D.Index × Set (Coord n)}
    {U : Set (Coord n)} {ψ : Coord n → Coord n} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hc : ∀ r ∈ U, D.chart q.1 (ψ r) = D.chart p.1 r)
    (hp : IsOpen p.2 ∧ ∀ x ∈ p.2, D.IsRegularPoint p.1 x ∧ D.chart p.1 x ∈ N)
    (hq : IsOpen q.2 ∧ ∀ x ∈ q.2, D.IsRegularPoint q.1 x ∧ D.chart q.1 x ∈ N') :
    D.IsLift p.1 q.1 (U ∩ p.2 ∩ ψ ⁻¹' q.2) ψ :=
  ⟨(hψ.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hU.inter hp.1) hq.1,
    fun r hr => (hp.2 r hr.1.2).1.1, fun _ hr => (hq.2 _ hr.2).1.1, hψ.mono fun _ hr => hr.1.1,
    fun r hr => hc r hr.1.1⟩

variable {O : Set M}

/-- **A lift in more charts.** -/
theorem exists_isPart (hf : A.IsPart B f O) (hO : Sᶜ ⊆ O) (hi : Injective f) (h : P.IsPart R f)
    (L : SpinLift P N) : ∃ L' : SpinLift R N, L.IsPart L' f ∧ ∀ p ∈ L'.pieces, p.1 ∈ range f := by
  let l (p q : B.Index × Set (Coord n)) : Coord n → Coord n → ℍ[ℝ] :=
    extend f (fun i => extend f (fun j => L.lift (i, p.2) (j, q.2)) 0 q.1) 0 p.1
  have hl (p q : A.Index × Set (Coord n)) : l (f p.1, p.2) (f q.1, q.2) = L.lift p q := by
    simp only [l, hi.extend_apply]
  refine ⟨{
    pieces := (fun p => (f p.1, p.2)) '' L.pieces
    isOpen_piece := ?_
    exists_piece := fun m hm => ?_
    lift := l
    liftsRotation := ?_
    lift_comp := ?_
    continuousOn_lift := ?_ }, ⟨mem_image_of_mem _, fun {p q} _ _ => hl p q⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine (L.isOpen_piece p hp).imp_right fun h x hx => ?_
    exact ⟨(hf.isRegularPoint_iff hO).2 (h x hx).1, (hf.chart_eq p.1).symm ▸ (h x hx).2⟩
  · obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece m hm
    exact ⟨_, ⟨p, hp, rfl⟩, x, hx, (hf.chart_eq p.1).symm ▸ e⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx y hy e
    simp only [hf.chart_eq] at e
    rw [hl, h p.1 q.1]
    exact L.liftsRotation p hp q hq x hx y hy e
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨o, ho, rfl⟩ x hx y hy z hz e e'
    simp only [hf.chart_eq] at e e'
    rw [hl, hl, hl]
    exact L.lift_comp p hp q hq o ho x hx y hy z hz e e'
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ U ψ hψ
    rw [hl]
    exact (L.continuousOn_lift p hp q hq _ ψ (isLift_pieces hψ.1 hψ.2.2.2.1
      (by simpa only [hf.chart_eq] using hψ.2.2.2.2) (L.isOpen_piece p hp)
        (L.isOpen_piece q hq))).mono fun r hr => ⟨⟨⟨hr.1, hr.2⟩, hr.1.2⟩, hr.2⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.1, rfl⟩

/-- **A lift in fewer charts**, if their pieces cover. -/
theorem exists_part (hf : A.IsPart B f O) (hO : Sᶜ ⊆ O) (h : P.IsPart R f) (L' : SpinLift R N)
    (hL : ∀ m ∈ N, ∃ i V, (f i, V) ∈ L'.pieces ∧ ∃ x ∈ V, A.chart i x = m) :
    ∃ L : SpinLift P N, L.IsPart L' f ∧ ∀ p, (f p.1, p.2) ∈ L'.pieces → p ∈ L.pieces := by
  refine ⟨{
    pieces := {p | (f p.1, p.2) ∈ L'.pieces}
    isOpen_piece := fun p hp => (L'.isOpen_piece _ hp).imp_right fun h x hx => ?_
    exists_piece := fun m hm => ?_
    lift := fun p q => L'.lift (f p.1, p.2) (f q.1, q.2)
    liftsRotation := fun p hp q hq x hx y hy e => ?_
    lift_comp := fun p hp q hq o ho x hx y hy z hz e e' => ?_
    continuousOn_lift := fun p hp q hq U ψ hl =>
      (L'.continuousOn_lift _ hp _ hq _ ψ (isLift_pieces hl.1 hl.2.2.2.1
        (by simpa only [hf.chart_eq] using hl.2.2.2.2) (L'.isOpen_piece _ hp)
          (L'.isOpen_piece _ hq))).mono fun r hr => ⟨⟨⟨hr.1, hr.2⟩, hr.1.2⟩, hr.2⟩ },
    ⟨id, fun _ _ => rfl⟩, fun _ => id⟩
  · exact ⟨(hf.isRegularPoint_iff hO).1 (h x hx).1, hf.chart_eq p.1 ▸ (h x hx).2⟩
  · obtain ⟨i, V, hV, x, hx, e⟩ := hL m hm
    exact ⟨(i, V), hV, x, hx, e⟩
  · rw [← h p.1 q.1]
    refine L'.liftsRotation _ hp _ hq x hx y hy ?_
    simpa only [hf.chart_eq] using e
  · refine L'.lift_comp _ hp _ hq _ ho x hx y hy z hz ?_ ?_
    all_goals simpa only [hf.chart_eq]

/-- The identity extends to lifts of which the first one is a part of the second one in the same
charts. -/
private theorem isCompatible_of_subset {L : SpinLift R N} {L' : SpinLift R N'}
    (hp : L.pieces ⊆ L'.pieces) (hl : ∀ p ∈ L.pieces, ∀ q ∈ L.pieces, L'.lift p q = L.lift p q) :
    L.IsCompatible L' T fun _ _ => 1 := by
  obtain ⟨u, hu1, hu2, hu3⟩ := isCompatible_refl (T := T) L'
  exact ⟨u, fun p h => hu1 p (hp h), fun p h p' h' q hq q' hq' => hl p h p' h' ▸
    hu2 p (hp h) p' (hp h') q hq q' hq', fun p h => hu3 p (hp h)⟩

/-- The pieces of the lift `L`, in the larger atlas. -/
private theorem IsPart.exists_image (hf : A.IsPart B f O) (hO : Sᶜ ⊆ O) {L : SpinLift P N}
    {L' : SpinLift R N'} (hL : L.IsPart L' f) : ∃ L'' : SpinLift R N,
      L''.pieces = (fun p => (f p.1, p.2)) '' L.pieces ∧ L''.lift = L'.lift := by
  have h1 : (fun p => (f p.1, p.2)) '' L.pieces ⊆ L'.pieces :=
    image_subset_iff.2 fun p => hL.mem_pieces
  refine ⟨{
    pieces := (fun p => (f p.1, p.2)) '' L.pieces
    isOpen_piece := ?_
    exists_piece := fun m hm => ?_
    lift := L'.lift
    liftsRotation := fun p hp q hq => L'.liftsRotation p (h1 hp) q (h1 hq)
    lift_comp := fun p hp q hq o ho => L'.lift_comp p (h1 hp) q (h1 hq) o (h1 ho)
    continuousOn_lift := fun p hp q hq => L'.continuousOn_lift p (h1 hp) q (h1 hq) }, rfl, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine (L.isOpen_piece p hp).imp_right fun h x hx => ?_
    exact ⟨(hf.isRegularPoint_iff hO).2 (h x hx).1, (hf.chart_eq p.1).symm ▸ (h x hx).2⟩
  · obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece m hm
    exact ⟨_, ⟨p, hp, rfl⟩, x, hx, (hf.chart_eq p.1).symm ▸ e⟩

/-- **Isomorphisms extend to the lifts** in more charts if and only if they do in fewer ones. -/
theorem IsPart.isCompatible_iff (hf : A.IsPart B f O) (hO : Sᶜ ⊆ O) (h : P'.IsPart R' f)
    {L : SpinLift P N} {L' : SpinLift R N'} (hL : L.IsPart L' f) {K : SpinLift P' N₁}
    {K' : SpinLift R' N₁'} (hK : K.IsPart K' f) (hN : T ⊆ N) (hN₁ : T ⊆ N₁) {τ : FrameZeroForm A}
    {σ : FrameZeroForm B} (hσ : R.IsBundleIso R' σ) (hτ : ∀ i, EqOn (σ (f i)) (τ i) (A.domain i)) :
    L.IsCompatible K T τ ↔ L'.IsCompatible K' T σ := by
  constructor
  · rintro ⟨u, hu1, hu2, hu3⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨m, -⟩
    · exact ⟨0, fun _ _ _ _ _ _ _ _ _ => False.elim, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        False.elim, fun _ _ _ _ _ _ _ _ hr => hr.2.2.elim⟩
    have : Nonempty A.Index := ⟨(A.exists_chart m).choose⟩
    obtain ⟨L₁, hL₁, hL₁'⟩ := hL.exists_image hf hO
    obtain ⟨K₁, hK₁, hK₁'⟩ := hK.exists_image hf hO
    choose! r hr hrp using fun p (hp : p ∈ L₁.pieces) => hL₁.le hp
    choose! t ht htp using fun p (hp : p ∈ K₁.pieces) => hK₁.le hp
    have hc (p) (hp : p ∈ L₁.pieces) : B.chart p.1 = A.chart (r p).1 :=
      (congrArg B.chart (congrArg Prod.fst (hrp p hp))).symm.trans (hf.chart_eq _)
    have hc' (p) (hp : p ∈ K₁.pieces) : B.chart p.1 = A.chart (t p).1 :=
      (congrArg B.chart (congrArg Prod.fst (htp p hp))).symm.trans (hf.chart_eq _)
    have hr2 (p) (hp : p ∈ L₁.pieces) : p.2 = (r p).2 := (congrArg Prod.snd (hrp p hp)).symm
    have ht2 (p) (hp : p ∈ K₁.pieces) : p.2 = (t p).2 := (congrArg Prod.snd (htp p hp)).symm
    have key : L₁.IsCompatible K₁ T σ := by
      refine ⟨fun p q => u (r p) (t q), fun p hp q hq x hx y hy e hm => ?_,
        fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm => ?_,
        fun p hp q hq U ψ hl => ?_⟩
      · rw [hr2 p hp] at hx
        rw [ht2 q hq] at hy
        rw [hc p hp] at e hm
        rw [hc' q hq] at e
        rw [← show f (r p).1 = p.1 from congrArg Prod.fst (hrp p hp),
          ← show f (t q).1 = q.1 from congrArg Prod.fst (htp q hq), h (r p).1 (t q).1,
          hτ _ ((L.isOpen_piece _ (hr p hp)).2 x hx).1.1]
        exact hu1 _ (hr p hp) _ (ht q hq) x hx y hy e hm
      · have h1 : L₁.lift p p' = L.lift (r p) (r p') := by
          rw [hL₁', ← hL.lift_eq (hr p hp) (hr p' hp')]
          exact congrArg₂ L'.lift (hrp p hp).symm (hrp p' hp').symm
        have h2 : K₁.lift q q' = K.lift (t q) (t q') := by
          rw [hK₁', ← hK.lift_eq (ht q hq) (ht q' hq')]
          exact congrArg₂ K'.lift (htp q hq).symm (htp q' hq').symm
        rw [hr2 p hp] at hx
        rw [hr2 p' hp'] at hx'
        rw [ht2 q hq] at hy
        rw [ht2 q' hq'] at hy'
        rw [hc p hp] at e e' e'' hm
        rw [hc p' hp'] at e
        rw [hc' q hq] at e'
        rw [hc' q' hq'] at e''
        rw [h1, h2]
        exact hu2 _ (hr p hp) _ (hr p' hp') _ (ht q hq) _ (ht q' hq') x hx x' hx' y hy y' hy' e e'
          e'' hm
      · rw [hr2 p hp, ht2 q hq, hc p hp]
        have h1 := hl.2.2.2.2
        rw [hc p hp, hc' q hq] at h1
        exact (hu3 _ (hr p hp) _ (ht q hq) _ ψ (isLift_pieces hl.1 hl.2.2.2.1 h1
          (L.isOpen_piece _ (hr p hp)) (K.isOpen_piece _ (ht q hq)))).mono
            fun ρ hρ => ⟨⟨⟨hρ.1, hρ.2.1⟩, hρ.1.2⟩, hρ.2⟩
    have h1 : L₁.IsCompatible L' T fun _ _ => 1 := isCompatible_of_subset
      (hL₁ ▸ image_subset_iff.2 fun p => hL.mem_pieces) fun p _ q _ => by rw [hL₁']
    have h2 : K₁.IsCompatible K' T fun _ _ => 1 := isCompatible_of_subset
      (hK₁ ▸ image_subset_iff.2 fun p => hK.mem_pieces) fun p _ q _ => by rw [hK₁']
    simpa using isCompatible_trans (isBundleIso_refl R') hN₁ (isCompatible_trans hσ hN
      (isCompatible_symm (isBundleIso_refl R) h1) key) h2
  · rintro ⟨u, hu1, hu2, hu3⟩
    refine ⟨fun p q => u (f p.1, p.2) (f q.1, q.2), fun p hp q hq x hx y hy e hm => ?_,
      fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm => ?_,
      fun p hp q hq U ψ hl => ?_⟩
    · rw [← h p.1 q.1, ← hτ p.1 ((L.isOpen_piece p hp).2 x hx).1.1]
      refine hu1 _ (hL.mem_pieces hp) _ (hK.mem_pieces hq) x hx y hy ?_ ?_
      all_goals simpa only [hf.chart_eq]
    · rw [← hL.lift_eq hp hp', ← hK.lift_eq hq hq']
      refine hu2 _ (hL.mem_pieces hp) _ (hL.mem_pieces hp') _ (hK.mem_pieces hq) _
        (hK.mem_pieces hq') x hx x' hx' y hy y' hy' ?_ ?_ ?_ ?_
      all_goals simpa only [hf.chart_eq]
    · have h1 := hu3 _ (hL.mem_pieces hp) _ (hK.mem_pieces hq) _ ψ (isLift_pieces hl.1 hl.2.2.2.1
        (by simpa only [hf.chart_eq] using hl.2.2.2.2) (L'.isOpen_piece _ (hL.mem_pieces hp))
          (K'.isOpen_piece _ (hK.mem_pieces hq)))
      rw [hf.chart_eq] at h1
      exact h1.mono fun ρ hρ => ⟨⟨⟨hρ.1, hρ.2.1⟩, hρ.1.2⟩, hρ.2⟩

end SpinLift

end InstantonWeb
