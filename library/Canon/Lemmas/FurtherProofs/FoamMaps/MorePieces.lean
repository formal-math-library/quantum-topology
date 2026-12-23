/-
Lifts of bifold bundles to the unit quaternions may be given more pieces.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible

/-!
# More pieces for a lift

A lift of a bifold bundle to the unit quaternions is given by pieces of charts.  The pieces of a
lift over a smaller set which is isomorphic to it may be added.

## Main results

* `InstantonWeb.SpinLift.exists_union`: the lift with the pieces of both.
-/

open scoped Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.ParallelFrame (unit_mul_star lifts_mul)

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A function of the pairs of points over one point is continuous along the changes of charts to
and fro. -/
private theorem continuousOn_flip {X : Type*} [TopologicalSpace X] {p q : A.Index × Set (Coord n)}
    (hp : IsOpen p.2) (hq : IsOpen q.2) (hr : ∀ x ∈ p.2, A.IsRegularPoint p.1 x)
    {F : Coord n → Coord n → X} (hF : ∀ U ψ, A.IsLift q.1 p.1 U ψ →
      ContinuousOn (fun r => F r (ψ r)) {r ∈ U ∩ q.2 | ψ r ∈ p.2})
    {U : Set (Coord n)} {ψ : Coord n → Coord n} (hl : A.IsLift p.1 q.1 U ψ) :
    ContinuousOn (fun r => F (ψ r) r) {r ∈ U ∩ p.2 | ψ r ∈ q.2} := by
  rintro r ⟨⟨hrU, hrp⟩, hψq⟩
  obtain ⟨V, φ, hV, hrV, hVd, hφ0, hφm, hφs, hφc⟩ := A.exists_lift q.1 p.1 (ψ r) (hl.2.2.1 hrU) r
    (hl.2.1 hrU) (hl.2.2.2.2 r hrU)
  have hψ : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hrU)
  have hφ : ContinuousAt φ (ψ r) := hφs.continuousOn.continuousAt (hV.mem_nhds hrV)
  have hev : (fun t => φ (ψ t)) =ᶠ[𝓝 r] id :=
    eventuallyEq_of_chart_eq continuousAt_id (hφ.comp hψ) (hr r hrp) hφ0 (by
      filter_upwards [hψ.eventually_mem (hV.mem_nhds hrV), hl.1.mem_nhds hrU] with t h1 h2
      exact ⟨hφm h1, (hφc _ h1).trans (hl.2.2.2.2 t h2)⟩)
  have hG : ContinuousAt (fun y => F y (φ y)) (ψ r) :=
    (hF V φ ⟨hV, hVd, hφm, hφs, hφc⟩).continuousAt (by
      filter_upwards [hV.mem_nhds hrV, hq.mem_nhds hψq,
        hφ.eventually_mem (hp.mem_nhds (hφ0.symm ▸ hrp :))] with y h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩)
  exact ((hG.comp hψ).congr (hev.mono fun t ht => congrArg (F (ψ t)) ht)).continuousWithinAt

/-- **Lifts may be given more pieces.** -/
theorem InstantonWeb.SpinLift.exists_union {P : BifoldBundle A} {R R' : Set M} {L : SpinLift P R}
    {L' : SpinLift P R'} (hR : R' ⊆ R) (h : L'.IsCompatible L R' fun _ _ => 1) :
    ∃ L'' : SpinLift P R, L''.IsCompatible L R (fun _ _ => 1) ∧
      (∀ p ∈ L'.pieces, p ∈ L''.pieces ∧ ∀ q ∈ L'.pieces, L''.lift p q = L'.lift p q) ∧
      ∀ p ∈ L.pieces \ L'.pieces, p ∈ L''.pieces ∧
        ∀ q ∈ L.pieces \ L'.pieces, L''.lift p q = L.lift p q := by
  classical
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  simp only [mul_one] at hu1
  have hR' (p) (hp : p ∈ L'.pieces) (x) (hx : x ∈ p.2) : A.chart p.1 x ∈ R' :=
    ((L'.isOpen_piece p hp).2 x hx).2
  let v (p o : A.Index × Set (Coord n)) (x z : Coord n) : ℍ[ℝ] :=
    if p ∈ L'.pieces then u p o x z else L.lift p o x z
  let l (p q : A.Index × Set (Coord n)) (x y : Coord n) : ℍ[ℝ] :=
    if p ∈ L'.pieces then if q ∈ L'.pieces then L'.lift p q x y else u p q x y
    else if q ∈ L'.pieces then star (u q p y x) else L.lift p q x y
  have hreg (p) (hp : p ∈ L'.pieces ∪ L.pieces) (x) (hx : x ∈ p.2) : A.IsRegularPoint p.1 x :=
    hp.elim (fun h => ((L'.isOpen_piece p h).2 x hx).1) fun h => ((L.isOpen_piece p h).2 x hx).1
  have hv (p) (hp : p ∈ L'.pieces ∪ L.pieces) (o) (ho : o ∈ L.pieces) (x) (hx : x ∈ p.2) (z)
      (hz : z ∈ o.2) (e : A.chart p.1 x = A.chart o.1 z) :
      LiftsRotation (v p o x z) (P.transition p.1 o.1 x z) := by
    by_cases hp' : p ∈ L'.pieces
    · simpa only [v, if_pos hp'] using hu1 p hp' o ho x hx z hz e (hR' p hp' x hx)
    · simpa only [v, if_neg hp'] using
        L.liftsRotation p (hp.resolve_left hp') o ho x hx z hz e
  have hvL (p) (hp : p ∈ L'.pieces ∪ L.pieces) (o) (ho : o ∈ L.pieces) (o') (ho' : o' ∈ L.pieces)
      (x) (hx : x ∈ p.2) (z) (hz : z ∈ o.2) (z') (hz' : z' ∈ o'.2)
      (e : A.chart p.1 x = A.chart o.1 z) (e' : A.chart p.1 x = A.chart o'.1 z') :
      L.lift o o' z z' * v p o x z = v p o' x z' := by
    by_cases hp' : p ∈ L'.pieces
    · have h1 := hu2 p hp' p hp' o ho o' ho' x hx x hx z hz z' hz' rfl e e' (hR' p hp' x hx)
      rw [lift_self L' hp' hx, mul_one] at h1
      simpa only [v, if_pos hp'] using h1.symm
    · simpa only [v, if_neg hp'] using
        L.lift_comp p (hp.resolve_left hp') o ho o' ho' x hx z hz z' hz' e (e.symm.trans e')
  have hl (p) (hp : p ∈ L'.pieces ∪ L.pieces) (q) (hq : q ∈ L'.pieces ∪ L.pieces) (o)
      (ho : o ∈ L.pieces) (x) (hx : x ∈ p.2) (y) (hy : y ∈ q.2) (z) (hz : z ∈ o.2)
      (e : A.chart p.1 x = A.chart q.1 y) (e' : A.chart q.1 y = A.chart o.1 z) :
      v q o y z * l p q x y = v p o x z := by
    by_cases hp' : p ∈ L'.pieces <;> by_cases hq' : q ∈ L'.pieces
    · have h1 := hu2 p hp' q hq' o ho o ho x hx y hy z hz z hz e (e.trans e') (e.trans e')
        (hR' p hp' x hx)
      rw [lift_self L ho hz, one_mul] at h1
      simpa only [v, l, if_pos hp', if_pos hq'] using h1
    · have h1 := hvL p hp q (hq.resolve_left hq') o ho x hx y hy z hz e (e.trans e')
      simpa only [v, l, if_pos hp', if_neg hq'] using h1
    · have h1 := hvL q hq p (hp.resolve_left hp') o ho y hy x hx z hz e.symm e'
      simp only [v, l, if_pos hq', if_neg hp'] at h1 ⊢
      rw [← h1, mul_assoc, (unit_mul_star (hu1 q hq' p (hp.resolve_left hp') y hy x hx e.symm
        (hR' q hq' y hy)).1).1, mul_one]
    · simpa only [v, l, if_neg hp', if_neg hq'] using
        L.lift_comp p (hp.resolve_left hp') q (hq.resolve_left hq') o ho x hx y hy z hz e e'
  have hcont (p) (hp : p ∈ L'.pieces) (o) (ho : o ∈ L.pieces) (U ψ) (hψ : A.IsLift p.1 o.1 U ψ) :
      ContinuousOn (fun r => u p o r (ψ r)) {r ∈ U ∩ p.2 | ψ r ∈ o.2} :=
    (hu3 p hp o ho U ψ hψ).mono fun r hr => ⟨hr.1, hr.2, hR' p hp r hr.1.2⟩
  have hex (p) (hp : p ∈ L'.pieces ∪ L.pieces) (x) (hx : x ∈ p.2) :
      ∃ o ∈ L.pieces, ∃ z ∈ o.2, A.chart p.1 x = A.chart o.1 z := by
    obtain ⟨o, ho, z, hz, e⟩ := L.exists_piece (A.chart p.1 x) (hp.elim
      (fun h => hR (hR' p h x hx)) fun h => ((L.isOpen_piece p h).2 x hx).2)
    exact ⟨o, ho, z, hz, e.symm⟩
  have hrot (p) (hp : p ∈ L'.pieces ∪ L.pieces) (q) (hq : q ∈ L'.pieces ∪ L.pieces)
      (x) (hx : x ∈ p.2) (y) (hy : y ∈ q.2) (e : A.chart p.1 x = A.chart q.1 y) :
      LiftsRotation (l p q x y) (P.transition p.1 q.1 x y) := by
    obtain ⟨o, ho, z, hz, e'⟩ := hex q hq y hy
    have h1 := hl p hp q hq o ho x hx y hy z hz e e'
    have h2 := hv q hq o ho y hy z hz e'
    have h3 := P.isRotation q.1 o.1 y z (hreg q hq y hy) (hreg o (.inr ho) z hz) e'
    have h4 := lifts_mul (liftsRotation_star h3 h2) (hv p hp o ho x hx z hz (e.trans e'))
    rwa [← h1, ← mul_assoc, (unit_mul_star h2.1).2, one_mul, ← P.transition_comp p.1 q.1 o.1 x y z
      (hreg p hp x hx) (hreg q hq y hy) (hreg o (.inr ho) z hz) e e', ← mul_assoc, h3.1,
      one_mul] at h4
  let L'' : SpinLift P R :=
    { pieces := L'.pieces ∪ L.pieces
      isOpen_piece := fun p hp => hp.elim (fun h => ⟨(L'.isOpen_piece p h).1, fun x hx =>
        ⟨((L'.isOpen_piece p h).2 x hx).1, hR ((L'.isOpen_piece p h).2 x hx).2⟩⟩)
        (L.isOpen_piece p)
      exists_piece := fun m hm => (L.exists_piece m hm).imp fun p hp => ⟨.inr hp.1, hp.2⟩
      lift := l
      liftsRotation := hrot
      lift_comp := fun p hp q hq r hr x hx y hy z hz e e' => by
        obtain ⟨o, ho, t, ht, e''⟩ := hex r hr z hz
        refine mul_left_cancel₀ (a := v r o z t) (fun h0 => by
          simpa [h0] using (hv r hr o ho z hz t ht e'').1) ?_
        rw [← mul_assoc, hl q hq r hr o ho y hy z hz t ht e' e'', hl p hp q hq o ho x hx y hy t ht e
          (e'.trans e''), hl p hp r hr o ho x hx z hz t ht (e.trans e') e'']
      continuousOn_lift := fun p hp q hq U ψ hψ => by
        by_cases hp' : p ∈ L'.pieces <;> by_cases hq' : q ∈ L'.pieces
        · simpa only [l, if_pos hp', if_pos hq'] using L'.continuousOn_lift p hp' q hq' U ψ hψ
        · simpa only [l, if_pos hp', if_neg hq'] using hcont p hp' q (hq.resolve_left hq') U ψ hψ
        · simpa only [l, if_neg hp', if_pos hq'] using continuousOn_flip
            (F := fun y x => star (u q p y x)) (L.isOpen_piece p (hp.resolve_left hp')).1
            (L'.isOpen_piece q hq').1 (hreg p hp) (fun U ψ hψ =>
              (hcont q hq' p (hp.resolve_left hp') U ψ hψ).star) hψ
        · simpa only [l, if_neg hp', if_neg hq'] using
            L.continuousOn_lift p (hp.resolve_left hp') q (hq.resolve_left hq') U ψ hψ }
  refine ⟨L'', ⟨v, fun p hp o ho x hx z hz e _ => ?_, fun p hp p' hp' o ho o' ho' x hx x' hx' z hz
    z' hz' e e' e'' _ => ?_, fun p hp o ho U ψ hψ => ?_⟩, fun p hp => ⟨.inl hp, fun q hq => ?_⟩,
    fun p hp => ⟨.inr hp.1, fun q hq => ?_⟩⟩
  · simpa using hv p hp o ho x hx z hz e
  · exact (hl p hp p' hp' o' ho' x hx x' hx' z' hz' e (e.symm.trans e'')).trans
      (hvL p hp o ho o' ho' x hx z hz z' hz' e' e'').symm
  · by_cases hp' : p ∈ L'.pieces
    · simpa only [v, if_pos hp'] using (hcont p hp' o ho U ψ hψ).mono fun r hr => ⟨hr.1, hr.2.1⟩
    · simpa only [v, if_neg hp'] using
        (L.continuousOn_lift p (hp.resolve_left hp') o ho U ψ hψ).mono fun r hr => ⟨hr.1, hr.2.1⟩
  · funext x y
    simp [L'', l, hp, hq]
  · funext x y
    simp [L'', l, hp.2, hq.2]
