/-
Isotopies of stacks of framed tangles.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Stacks

/-!
# Isotopies of stacks

## Main definitions

* `FurtherTheorems.FramedCurves.Runs`: vertical lines over given points.

## Main statements

* `FurtherTheorems.FramedCurves.exists_bend`: the upper ends of a family may be moved.
* `FurtherTheorems.FramedCurves.exists_isStack`: framed tangles can be stacked, up to isotopy.
* `FurtherTheorems.FramedCurves.IsStack.isIsotopic`: stacks of isotopic tangles are isotopic.
* `FurtherTheorems.FramedCurves.isIsotopic_raise`: a change of the heights is an isotopy.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b c d w : List Bool}

/-- At the heights in `s` the curves are the vertical lines over the points `p`, with the signs
`w`. -/
def Runs (S : Set (EuclideanSpace ℝ (Fin (k + 2))))
    (g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) (s : Set ℝ)
    (w : List Bool) (p : Fin w.length → ℝ) : Prop :=
  ∀ x, x height ∈ s → (x ∈ S ↔ ∃ i, x = place (p i) (x height)) ∧
    ∀ i, x = place (p i) (x height) → g x = signFrame (w.get i)

namespace Runs

variable {S S' : Set (EuclideanSpace ℝ (Fin (k + 2)))}
  {g g' : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
  {s s' : Set ℝ}
  {p p' : Fin w.length → ℝ}

theorem mono (h : Runs S g s w p) (hs : s' ⊆ s) : Runs S g s' w p := fun x hx => h x (hs hx)

theorem agree (h : Runs S g s w p) (h' : Runs S' g' s w p) {x : EuclideanSpace ℝ (Fin (k + 2))}
    (hx : x height ∈ s) : (x ∈ S ↔ x ∈ S') ∧ (x ∈ S → g x = g' x) := by
  refine ⟨(h x hx).1.trans (h' x hx).1.symm, fun hxS => ?_⟩
  obtain ⟨i, hi⟩ := (h x hx).1.1 hxS
  rw [(h x hx).2 i hi, (h' x hx).2 i hi]

theorem congr (h : Runs S g s w p)
    (hS : ∀ x, x height ∈ s → (x ∈ S' ↔ x ∈ S) ∧ (x ∈ S → g' x = g x)) :
    Runs S' g' s w p := fun x hx => by
  refine ⟨(hS x hx).1.trans (h x hx).1, fun i hi => ?_⟩
  rw [(hS x hx).2 ((h x hx).1.2 ⟨i, hi⟩), (h x hx).2 i hi]

theorem isStandard (h : Runs S g s w p) (hp : StrictMono p) : IsStandard S g s w := by
  refine ⟨List.ofFn fun i => (p i, w.get i), ?_, ?_, fun x hx => ⟨(h x hx).1.trans ?_, ?_⟩⟩
  · rw [List.map_ofFn]
    exact List.ofFn_get w
  · rw [List.pairwise_ofFn]
    exact fun i j hij => hp hij
  · simp [List.mem_ofFn']
  · rintro _ hp e
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
    exact (h x hx).2 i e

theorem raise (h : Runs S g s w p) {ψ : ℝ × ℝ → ℝ} {u : ℝ} (hs : ∀ t ∈ s', ψ (t, u) ∈ s) :
    Runs {x | FramedCurves.raise ψ (x, u) ∈ S}
      (fun x => raiseFrame ψ (x, u) (g (FramedCurves.raise ψ (x, u)))) s' w p := fun x hx => by
  obtain ⟨h1, h2⟩ := h (FramedCurves.raise ψ (x, u)) (by simpa using hs _ hx)
  refine ⟨h1.trans (exists_congr fun i => raise_eq_place (y := (x, u))), fun i hi => ?_⟩
  have h3 := h2 i (raise_eq_place.2 hi)
  change raiseFrame ψ (x, u) (g (FramedCurves.raise ψ (x, u))) = _
  rw [h3]
  exact raiseFrame_of_signFrame ⟨_, rfl⟩

theorem eq (h : Runs S g s w p) (h' : Runs S g s w p') (hp : StrictMono p) (hp' : StrictMono p')
    {t : ℝ}
    (ht : t ∈ s) : p = p' := by
  refine eq_of_range_subset hp hp' ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ :=
    (h' (place (p i) t) (by simpa using ht)).1.1 ((h _ (by simpa using ht)).1.2 ⟨i, by simp⟩)
  have := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) hj
  exact ⟨j, by simpa using this.symm⟩

end Runs

theorem IsStandard.exists_runs {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))} {s : Set ℝ}
    (h : IsStandard S g s w) : ∃ p : Fin w.length → ℝ, StrictMono p ∧ Runs S g s w p := by
  obtain ⟨l, rfl, hp, hl⟩ := h
  have hlen : (l.map Prod.snd).length = l.length := by simp
  refine ⟨fun i => (l.get (i.cast hlen)).1, fun i j hij => List.pairwise_iff_get.1 hp _ _ hij,
    fun x hx => ⟨(hl x hx).1.trans ⟨?_, ?_⟩, fun i hi => ?_⟩⟩
  · rintro ⟨q, hq, e⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hq
    exact ⟨i.cast hlen.symm, e⟩
  · rintro ⟨i, e⟩
    exact ⟨_, List.get_mem _ _, e⟩
  · rw [(hl x hx).2 _ (List.get_mem _ _) hi]
    simp

theorem fderiv_eq_zero_of_eventually {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {t u r : ℝ}
    (h : ∀ᶠ t' in 𝓝 t, q (t', u) = r) : fderiv ℝ q (t, u) (1, 0) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (t, u)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const _ _)
  have h2 := (hq.differentiable (by simp) (t, u)).hasFDerivAt.comp_hasDerivAt t h1
  exact h2.unique ((hasDerivAt_const t r).congr_of_eventuallyEq h)

theorem runs_braid {q : Fin w.length → ℝ × ℝ → ℝ} (hmono : ∀ z, StrictMono fun i => q i z)
    (hq : ∀ i, ContDiff ℝ ∞ (q i)) {s : Set ℝ} (hs : IsOpen s) {u : ℝ} {p : Fin w.length → ℝ}
    (h : ∀ i, ∀ t ∈ s, q i (t, u) = p i) :
    Runs {x : EuclideanSpace ℝ (Fin (k + 2)) | (x, u) ∈ braidSet q}
      (fun x => braidFrame w q (x, u)) s w p := by
  intro x hx
  refine ⟨exists_congr fun i => ?_, fun i hi => ?_⟩
  · change x = place (q i (x height, u)) (x height) ↔ _
    rw [h i _ hx]
  · have h1 := braidFrame_eq hmono (y := (x, u)) (i := i) (by
      change x = place (q i (x height, u)) (x height)
      rwa [h i _ hx])
    exact h1.trans (by
      rw [fderiv_eq_zero_of_eventually (hq i) (eventually_of_mem (hs.mem_nhds hx) (h i)),
        strandFrame_zero])

variable {T T' : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f f' : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
  {p r : Fin b.length → ℝ → ℝ}

theorem contDiff_lower : ContDiff ℝ ∞ lower := contDiff_const.mul contDiff_fst

theorem contDiff_upper : ContDiff ℝ ∞ upper := (contDiff_const.mul contDiff_fst).sub contDiff_const

theorem isFamily_lower (h : IsFamily a b T f) :
    IsFamily a b {y | (raise lower y, y.2) ∈ T}
      fun y => raiseFrame lower y (f (raise lower y, y.2)) :=
  h.raise contDiff_lower contDiff_id (fun t ht _ => by simp only [lower]; linarith)
    (fun t ht _ => by simp only [lower]; linarith) fun y _ hd => by
      rw [fderiv_lower] at hd
      norm_num at hd

theorem isFamily_upper (h : IsFamily a b T f) :
    IsFamily a b {y | (raise upper y, y.2) ∈ T}
      fun y => raiseFrame upper y (f (raise upper y, y.2)) :=
  h.raise contDiff_upper contDiff_id (fun t ht _ => by simp only [upper]; linarith)
    (fun t ht _ => by simp only [upper]; linarith) fun y _ hd => by
      rw [fderiv_upper] at hd
      norm_num at hd

theorem Runs.mem_Ioo (h : IsFamily a c T f) {s : Set ℝ} {u t : ℝ} {p : Fin b.length → ℝ}
    (hT : Runs {x | (x, u) ∈ T} (fun x => f (x, u)) s b p) (ht : t ∈ s) (i : Fin b.length) :
    p i ∈ Ioo (0 : ℝ) 1 := by
  have h1 := h.mem_Ioo _ ((hT (place (p i) t) (by simpa using ht)).1.2 ⟨i, by simp⟩) (Fin.last k)
  simpa using h1

/-- **Moving the upper ends.** -/
theorem exists_bend (h : IsFamily a b T f) (hp : ∀ i, ContDiff ℝ ∞ (p i))
    (hpm : ∀ u, StrictMono fun i => p i u)
    (hT : ∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Ici 1) b fun i => p i u)
    (hr : ∀ i, ContDiff ℝ ∞ (r i)) (hrm : ∀ u, StrictMono fun i => r i u)
    (hr01 : ∀ i u, r i u ∈ Ioo (0 : ℝ) 1) : ∃ J j, IsFamily a b J j ∧
      (∀ u, Runs {x | (x, u) ∈ J} (fun x => j (x, u)) (Ioi (5 / 9)) b fun i => r i u) ∧
      ∀ x u, (x height ≤ 7 / 18 ∨ ∀ i, r i u = p i u) → ((x, u) ∈ J ↔ (raise lower (x, u), u) ∈ T) ∧
        ((x, u) ∈ J → j (x, u) = raiseFrame lower (x, u) (f (raise lower (x, u), u))) := by
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, s u ≤ 1 := Real.smoothTransition.le_one
  have hp01 : ∀ i u, p i u ∈ Ioo (0 : ℝ) 1 := fun i u => (hT u).mem_Ioo h self_mem_Ici i
  let q : Fin b.length → ℝ × ℝ → ℝ := fun i z =>
    (1 - s (9 * z.1 - 4)) * p i z.2 + s (9 * z.1 - 4) * r i z.2
  have hsz : ContDiff ℝ ∞ fun z : ℝ × ℝ => s (9 * z.1 - 4) :=
    hs.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hq : ∀ i, ContDiff ℝ ∞ (q i) := fun i =>
    ((contDiff_const.sub hsz).mul ((hp i).comp contDiff_snd)).add
    (hsz.mul ((hr i).comp contDiff_snd))
  have hconv : ∀ {l m : ℝ} (z : ℝ), 0 < l → 0 < m → 0 < (1 - s z) * l + s z * m :=
    fun {l m} z hl hm => by
    rcases (hs0 z).eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hl
    · have := mul_nonneg (sub_nonneg.2 (hs1 z)) hl.le
      have := mul_pos h0 hm
      linarith
  have hqm : ∀ z, StrictMono fun i => q i z := fun z i j hij => by
    have := hconv (9 * z.1 - 4) (sub_pos.2 (hpm z.2 hij)) (sub_pos.2 (hrm z.2 hij))
    simp only [q]
    linarith
  have hlow : ∀ i u, ∀ t ∈ Iio (4 / 9 : ℝ), q i (t, u) = p i u := fun i u t ht => by
    have h1 : s (9 * t - 4) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [show t < 4 / 9 from ht])
    simp [q, h1]
  have hupp : ∀ i u, ∀ t ∈ Ioi (5 / 9 : ℝ), q i (t, u) = r i u := fun i u t ht => by
    have h1 : s (9 * t - 4) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [show 5 / 9 < t from ht])
    simp [q, h1]
  have hB : IsFamily b b (braidSet q : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ))
    (braidFrame b q) := by
    refine isFamily_braid hqm hq (fun i z => ⟨hconv _ (hp01 i z.2).1 (hr01 i z.2).1, ?_⟩)
      (fun i u t ht => ⟨?_, ?_⟩) fun i u t ht => ⟨?_, ?_⟩
    · have := hconv (9 * z.1 - 4) (sub_pos.2 (hp01 i z.2).2) (sub_pos.2 (hr01 i z.2).2)
      simp only [q]
      linarith
    · rw [hlow i u t (by simp only [mem_Iio]; linarith),
        hlow i u 0 (by simp only [mem_Iio]; norm_num)]
    · exact fderiv_eq_zero_of_eventually (hq i) (eventually_of_mem (isOpen_Iio.mem_nhds
        (by simp only [mem_Iio]; linarith)) (hlow i u))
    · rw [hupp i u t (by simp only [mem_Ioi]; linarith),
        hupp i u 1 (by simp only [mem_Ioi]; norm_num)]
    · exact fderiv_eq_zero_of_eventually (hq i) (eventually_of_mem (isOpen_Ioi.mem_nhds
        (by simp only [mem_Ioi]; linarith)) (hupp i u))
  set A := {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (raise lower y, y.2) ∈ T} with hA
  set m := fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ =>
    raiseFrame lower y (f (raise lower y, y.2)) with hm
  have hAr : ∀ u, Runs {x | (x, u) ∈ A} (fun x => m (x, u)) (Ici (1 / 3)) b fun i => p i u :=
    fun u =>
    (hT u).raise (s' := Ici (1 / 3)) fun t ht => by
      simp only [lower, mem_Ici] at ht ⊢
      linarith
  let g : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → ℝ := fun y => y.1 height - 7 / 18
  have hg : Continuous g := by fun_prop
  have hAB : AgreeNear g A (braidSet q) m (braidFrame b q) := by
    refine fun y hy =>
      ⟨{z | z.1 height ∈ Ioo (1 / 3) (4 / 9)}, isOpen_Ioo.preimage (by fun_prop), ?_,
      fun z hz => ?_⟩
    · rw [Set.mem_ofPred_eq, sub_eq_zero.1 hy]
      constructor <;> norm_num
    · exact ((hAr z.2).mono (fun t ht => ht.1.le)).agree (x := z.1) (s := Ioo (1 / 3) (4 / 9))
        ((runs_braid hqm hq isOpen_Iio fun i t ht => hlow i z.2 t ht).mono fun t ht => ht.2) hz
  have hlo : ∀ x u, x height ≤ 7 / 18 → ((x, u) ∈ glueSet g A (braidSet q) ↔ (x, u) ∈ A) ∧
      glueFrame g m (braidFrame b q) (x, u) = m (x, u) := fun x u hx =>
    hAB.of_nonpos (y := (x, u)) (sub_nonpos.2 hx)
  have hup : ∀ x u, 7 / 18 ≤ x height → ((x, u) ∈ glueSet g A (braidSet q) ↔ (x, u) ∈ braidSet q) ∧
      ((x, u) ∈ braidSet q → glueFrame g m (braidFrame b q) (x, u) = braidFrame b q (x, u)) :=
      fun x u hx =>
    hAB.of_nonneg (y := (x, u)) (sub_nonneg.2 hx)
  refine ⟨_, _, (isFamily_lower h).glue hB hg hAB
    (fun u => ((isFamily_lower h).bottom u).congr fun x hx =>
      ⟨(hlo x u ?_).1, fun _ => (hlo x u ?_).2⟩)
    (fun u => (hB.top u).congr fun x hx => hup x u ?_), fun u => ?_, fun x u hx => ?_⟩
  · linarith [show x height ≤ 0 from hx]
  · linarith [show x height ≤ 0 from hx]
  · linarith [show 1 ≤ x height from hx]
  · exact (runs_braid hqm hq isOpen_Ioi (hupp · u)).congr fun x hx => hup x u
      (by linarith [show 5 / 9 < x height from hx])
  · rcases le_total (x height) (7 / 18) with h1 | h1
    · exact ⟨(hlo x u h1).1, fun _ => (hlo x u h1).2⟩
    · rcases hx with hx | hx
      · exact ⟨(hlo x u hx).1, fun _ => (hlo x u hx).2⟩
      · obtain ⟨h2, h3⟩ := hup x u h1
        obtain ⟨h4, h5⟩ :=
          ((runs_braid hqm hq isOpen_univ (u := u) (p := fun i => p i u) fun i t _ => by
          simp only [q, hx]
          ring).mono (subset_univ _)).agree (hAr u) (x := x)
            (by simp only [mem_Ici]; linarith)
        exact ⟨h2.trans h4, fun h6 => (h3 (h2.1 h6)).trans (h5 (h2.1 h6))⟩

variable {M M' : FramedCurves k a b} {N N' : FramedCurves k b c} {L L' : FramedCurves k a c}

theorem IsFamily.curves_frameAt (h : IsFamily a b T f) {u : ℝ} {x : EuclideanSpace ℝ (Fin (k + 2))}
    (hx : (x, u) ∈ T) : (h.curves u).frameAt x = f (x, u) :=
  (h.curves u).frameAt_eq hx

/-- **Joining families.** -/
theorem exists_join (hF : IsFamily a b T f) (hG : IsFamily b c T' f') : ∃ J j, IsFamily a c J j ∧
    ∀ u, (∃ p : Fin b.length → ℝ, StrictMono p ∧
      Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Ici 1) b p ∧
      Runs {x | (x, u) ∈ T'} (fun x => f' (x, u)) (Iic 0) b p) →
      IsJoin {x | (x, u) ∈ J} (fun x => j (x, u)) (hF.curves u) (hG.curves u) := by
  obtain ⟨p, hp, hpm, hpT⟩ := hF.exists_positions (s := Ici 1) hF.top (t := 2) (by simp)
  have hpT' : ∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Ici 1) b fun i => p i u := hpT
  obtain ⟨r, hr, hrm, hrT⟩ := hG.exists_positions (s := Iic 0) hG.bottom (t := -1) (by simp)
  have hrT' : ∀ u, Runs {x | (x, u) ∈ T'} (fun x => f' (x, u)) (Iic 0) b fun i => r i u := hrT
  obtain ⟨J, j, hJ, hJr, hJT⟩ := exists_bend hF hp hpm hpT hr hrm fun i u =>
    (hrT' u).mem_Ioo hG self_mem_Iic i
  set C := {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (raise upper y, y.2) ∈ T'} with hC
  set m := fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ =>
    raiseFrame upper y (f' (raise upper y, y.2)) with hm
  have hCr : ∀ u, Runs {x | (x, u) ∈ C} (fun x => m (x, u)) (Iic (2 / 3)) b fun i => r i u :=
    fun u =>
    (hrT' u).raise (s' := Iic (2 / 3)) fun t ht => by
      simp only [upper, mem_Iic] at ht ⊢
      linarith
  let g : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → ℝ := fun y => y.1 height - 11 / 18
  have hg : Continuous g := by fun_prop
  have hAB : AgreeNear g J C j m := by
    refine fun y hy =>
      ⟨{z | z.1 height ∈ Ioo (5 / 9) (2 / 3)}, isOpen_Ioo.preimage (by fun_prop), ?_,
      fun z hz => ?_⟩
    · rw [Set.mem_ofPred_eq, sub_eq_zero.1 hy]
      constructor <;> norm_num
    · exact ((hJr z.2).mono (fun t ht => ht.1)).agree (x := z.1) (s := Ioo (5 / 9) (2 / 3))
        ((hCr z.2).mono fun t ht => ht.2.le) hz
  have hlo : ∀ x u, x height ≤ 11 / 18 → ((x, u) ∈ glueSet g J C ↔ (x, u) ∈ J) ∧
      glueFrame g j m (x, u) = j (x, u) := fun x u hx =>
    hAB.of_nonpos (y := (x, u)) (sub_nonpos.2 hx)
  have hup : ∀ x u, 11 / 18 ≤ x height → ((x, u) ∈ glueSet g J C ↔ (x, u) ∈ C) ∧
      ((x, u) ∈ C → glueFrame g j m (x, u) = m (x, u)) := fun x u hx =>
    hAB.of_nonneg (y := (x, u)) (sub_nonneg.2 hx)
  refine ⟨_, _, hJ.glue (isFamily_upper hG) hg hAB
    (fun u => (hJ.bottom u).congr fun x hx => ⟨(hlo x u ?_).1, fun _ => (hlo x u ?_).2⟩)
    (fun u => ((isFamily_upper hG).top u).congr fun x hx => hup x u ?_), fun u hu x => ?_⟩
  · linarith [show x height ≤ 0 from hx]
  · linarith [show x height ≤ 0 from hx]
  · linarith [show 1 ≤ x height from hx]
  obtain ⟨s, hs, hsT, hsT'⟩ := hu
  have hps : (fun i => p i u) = s := (hpT' u).eq hsT (hpm u) hs self_mem_Ici
  have hrs : (fun i => r i u) = s := (hrT' u).eq hsT' (hrm u) hs self_mem_Iic
  have hpr : ∀ i, r i u = p i u := fun i => congrFun (hrs.trans hps.symm) i
  have hM : ((x, u) ∈ J ↔ raise lower (x, 0) ∈ (hF.curves u).carrier) ∧ ((x, u) ∈ J → j (x, u) =
      raiseFrame lower (x, 0) ((hF.curves u).frameAt (raise lower (x, 0)))) := by
    have h1 : raise lower (x, u) = raise lower (x, 0) := raise_congr rfl
    obtain ⟨h2, h3⟩ := hJT x u (.inr hpr)
    rw [h1] at h2 h3
    refine ⟨h2, fun h4 => ?_⟩
    rw [h3 h4, hF.curves_frameAt (h2.1 h4)]
    exact raiseFrame_congr (by rw [fderiv_lower, fderiv_lower])
  have hN : ((x, u) ∈ C ↔ raise upper (x, 0) ∈ (hG.curves u).carrier) ∧ ((x, u) ∈ C → m (x, u) =
      raiseFrame upper (x, 0) ((hG.curves u).frameAt (raise upper (x, 0)))) := by
    have h1 : raise upper (x, u) = raise upper (x, 0) := raise_congr rfl
    refine ⟨by rw [← h1]; rfl, fun h4 => ?_⟩
    have h4' : (raise upper (x, 0), u) ∈ T' := by
      rw [← h1]
      exact h4
    rw [hG.curves_frameAt h4', ← h1]
    exact raiseFrame_congr (by rw [fderiv_upper, fderiv_upper])
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hlo x u (by linarith)
    exact ⟨h1.trans hM.1, fun h3 => h2.trans (hM.2 (h1.1 h3))⟩
  · rcases le_total (x height) (11 / 18) with h | h
    · obtain ⟨h1, h2⟩ := hlo x u h
      obtain ⟨h3, h4⟩ := hJT x u (.inr hpr)
      have hTr : Runs {x | raise lower (x, u) ∈ {x | (x, u) ∈ T}}
          (fun x => raiseFrame lower (x, u) (f (raise lower (x, u), u))) (Ici (1 / 3)) b fun i =>
          p i u :=
        (hpT' u).raise fun t ht => by
          simp only [lower, mem_Ici] at ht ⊢
          linarith
      have hCr' := hCr u
      simp only [hpr] at hCr'
      obtain ⟨h5, h6⟩ := (hTr.mono (s' := Icc (1 / 2) (2 / 3)) fun t ht => by
        simp only [mem_Ici]
        linarith [ht.1]).agree (hCr'.mono fun t ht => ht.2) (x := x) ⟨hx, by linarith⟩
      refine ⟨h1.trans (h3.trans (h5.trans hN.1)), fun h7 => ?_⟩
      have h8 := h3.1 (h1.1 h7)
      exact h2.trans ((h4 (h1.1 h7)).trans ((h6 h8).trans (hN.2 (h5.1 h8))))
    · obtain ⟨h1, h2⟩ := hup x u h
      exact ⟨h1.trans hN.1, fun h3 => (h2 (h1.1 h3)).trans (hN.2 (h1.1 h3))⟩

theorem IsStack.exists_runs (h : L.IsStack M N) : ∃ p : Fin b.length → ℝ, StrictMono p ∧
    Runs M.carrier M.frameAt (Ici 1) b p ∧ Runs N.carrier N.frameAt (Iic 0) b p := by
  obtain ⟨t, ht, hM, hN, hLM, hLN⟩ := h.exists_cut
  obtain ⟨p, hp, hMp⟩ := hM.exists_runs
  obtain ⟨q, hq, hNq⟩ := hN.exists_runs
  have hpq : p = q := by
    refine eq_of_range_subset hp hq ?_
    rintro _ ⟨i, rfl⟩
    have h1 : (place (p i) t : EuclideanSpace ℝ (Fin (k + 2))) ∈ L.carrier :=
      (hLM _ (by simp)).1.2 ((hMp _ (by simp)).1.2 ⟨i, by simp⟩)
    obtain ⟨j, hj⟩ := (hNq _ (by simp)).1.1 ((hLN _ (by simp)).1.1 h1)
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) hj
    exact ⟨j, by simpa using this.symm⟩
  exact ⟨p, hp, hMp.mono (Ici_subset_Ici.2 ht.2.le), (hpq ▸ hNq).mono (Iic_subset_Iic.2 ht.1.le)⟩

theorem IsFamily.curves_eq_of_has (h : IsFamily a b T f) {u : ℝ} (hM : Has T f u M) :
    h.curves u = M :=
  (h.has_curves u).eq hM

theorem Has.runs {d : ℝ} (h : Has T f d M) {s : Set ℝ} {p : Fin w.length → ℝ}
    (hM : Runs M.carrier M.frameAt s w p) :
    Runs {x | (x, d) ∈ T} (fun x => f (x, d)) s w p :=
  hM.congr fun x _ => ⟨h.1 x, fun hx => (h.2 x hx).trans (M.frameAt_eq hx).symm⟩

/-- **Stacks of isotopic tangles are isotopic.** -/
theorem IsStack.isIsotopic (h : L.IsStack M N) (h' : L'.IsStack M' N') (hM : M.IsIsotopic M')
    (hN : N.IsIsotopic N') : L.IsIsotopic L' := by
  obtain ⟨T, f, hT, hTj, hL⟩ := h.exists_isJoin
  obtain ⟨T', f', hT', hTj', hL'⟩ := h'.exists_isJoin
  obtain ⟨A, p, hA, hA0, hA1⟩ := hM.exists_isFamily
  obtain ⟨B, q, hB, hB0, hB1⟩ := hN.exists_isFamily
  obtain ⟨J, j, hJ, hJu⟩ := exists_join hA hB
  have h0 := hJu 0 (by
    obtain ⟨p, hp, h1, h2⟩ := h.exists_runs
    exact ⟨p, hp, hA0.runs h1, hB0.runs h2⟩)
  have h1 := hJu 1 (by
    obtain ⟨p, hp, h1, h2⟩ := h'.exists_runs
    exact ⟨p, hp, hA1.runs h1, hB1.runs h2⟩)
  rw [hA.curves_eq_of_has hA0, hB.curves_eq_of_has hB0] at h0
  rw [hA.curves_eq_of_has hA1, hB.curves_eq_of_has hB1] at h1
  refine hL.trans (.trans ?_ hL'.symm)
  rw [IsJoin.curves_eq hT hJ hTj h0, IsJoin.curves_eq hT' hJ hTj' h1]
  exact hJ.isIsotopic (hJ.has_curves 0) (hJ.has_curves 1)

/-- Changing the heights is an isotopy. -/
theorem isIsotopic_raise {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ t ≤ 0, θ (t, 0) ≤ 0)
    (h1 : ∀ t ≥ 1, 1 ≤ θ (t, 0)) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fderiv ℝ θ (t, 0) (1, 0))
    (hT : IsFamily a b T f) {u : ℝ}
    (h : ∀ x, ((x, u) ∈ T ↔ raise θ (x, 0) ∈ M.carrier) ∧
      ((x, u) ∈ T → f (x, u) = raiseFrame θ (x, 0) (M.frameAt (raise θ (x, 0))))) :
    M.IsIsotopic (hT.curves u) := by
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, s u ≤ 1 := Real.smoothTransition.le_one
  have e0 : s 0 = 0 := Real.smoothTransition.zero
  have e1 : s 1 = 1 := Real.smoothTransition.one
  have hθ' : ContDiff ℝ ∞ fun t => θ (t, 0) := hθ.comp (contDiff_id.prodMk contDiff_const)
  have hθd : ∀ t, deriv (fun t => θ (t, 0)) t = fderiv ℝ θ (t, 0) (1, 0) := fun t => by
    have h2 : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const _ _)
    exact ((hθ.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t h2).deriv
  let ψ : ℝ × ℝ → ℝ := fun q => (1 - s q.2) * q.1 + s q.2 * θ (q.1, 0)
  have hψ : ContDiff ℝ ∞ ψ := ((contDiff_const.sub (hs.comp contDiff_snd)).mul contDiff_fst).add
    ((hs.comp contDiff_snd).mul (hθ'.comp contDiff_fst))
  have hψd : ∀ z : ℝ × ℝ, fderiv ℝ ψ z (1, 0) = (1 - s z.2) + s z.2 * fderiv ℝ θ (z.1, 0) (1, 0) :=
    fun z => by
    have h2 := fderiv_lerp (contDiff_id : ContDiff ℝ ∞ fun h : ℝ => h) hθ' hs z
    rw [deriv_id, mul_one, hθd] at h2
    exact h2
  have hψ0 : ∀ t ≤ 0, ∀ u, ψ (t, u) ≤ 0 := fun t ht u => by
    have := mul_nonneg (sub_nonneg.2 (hs1 u)) (neg_nonneg.2 ht)
    have := mul_nonneg (hs0 u) (neg_nonneg.2 (h0 t ht))
    simp only [ψ]
    linarith
  have hψ1 : ∀ t ≥ 1, ∀ u, 1 ≤ ψ (t, u) := fun t ht u => by
    have := mul_nonneg (sub_nonneg.2 (hs1 u)) (sub_nonneg.2 ht)
    have := mul_nonneg (hs0 u) (sub_nonneg.2 (h1 t ht))
    simp only [ψ]
    linarith
  have hA := M.isFamily_still.raise' hψ hψ0 hψ1 fun y hy h3 => by
    by_cases ht : y.1 height ∈ Icc (0 : ℝ) 1
    · rw [hψd] at h3
      have h4 := mul_nonneg (hs0 y.2) (hd _ ht).le
      have h5 : s y.2 = 1 := le_antisymm (hs1 _) (by linarith)
      simp only at h3
      rw [h5] at h3
      have := hd _ ht
      linarith
    · rcases not_and_or.1 ht with ht | ht
      · exact ((M.isFamily_still.bottom y.2).sameRow (y := raise ψ y) (fun _ => rfl)
          (by simpa using hψ0 _ (not_le.1 ht).le _) (by simpa using hψ0 _ (not_le.1 ht).le _)).2 hy
          |>.2
      · exact ((M.isFamily_still.top y.2).sameRow (y := raise ψ y) (fun _ => rfl)
          (by simpa using hψ1 _ (not_le.1 ht).le _) (by simpa using hψ1 _ (not_le.1 ht).le _)).2 hy
          |>.2
  refine hA.isIsotopic ⟨fun x => ?_, fun x hx => ?_⟩ ⟨fun x => ?_, fun x hx => ?_⟩
  · change raise ψ (x, 0) ∈ M.carrier ↔ _
    rw [raise_eq_self (by simp [ψ, e0])]
  · change raiseFrame ψ (x, 0) (M.frameAt (raise ψ (x, 0))) = _
    rw [raise_eq_self (by simp [ψ, e0]), ← M.frameAt_eq hx]
    exact raiseFrame_eq_self (by simp [hψd, e0])
  · change raise ψ (x, 1) ∈ M.carrier ↔ (x, u) ∈ T
    rw [(h x).1, raise_congr (u := 1) (u' := 0) (ψ' := θ) (by simp [ψ, e1])]
  · change raiseFrame ψ (x, 1) (M.frameAt (raise ψ (x, 1))) = f (x, u)
    rw [(h x).2 hx, raise_congr (u := 1) (u' := 0) (ψ' := θ) (by simp [ψ, e1])]
    exact raiseFrame_congr (by simp [hψd, e1])

/-- **Stacks exist up to isotopy.** -/
theorem exists_isStack (M : FramedCurves k a b) (N : FramedCurves k b c) :
    ∃ (L : FramedCurves k a c) (M' : FramedCurves k a b) (N' : FramedCurves k b c),
      M.IsIsotopic M' ∧ N.IsIsotopic N' ∧ L.IsStack M' N' := by
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, s u ≤ 1 := Real.smoothTransition.le_one
  have e0 : s 0 = 0 := Real.smoothTransition.zero
  have e1 : s 1 = 1 := Real.smoothTransition.one
  obtain ⟨p, hp, hM⟩ := (M.isFamily_still.top 0).exists_runs
  obtain ⟨r, hr, hN⟩ := (N.isFamily_still.bottom 0).exists_runs
  have hp01 : ∀ i, p i ∈ Ioo (0 : ℝ) 1 := hM.mem_Ioo M.isFamily_still self_mem_Ici
  have hr01 : ∀ i, r i ∈ Ioo (0 : ℝ) 1 := hN.mem_Ioo N.isFamily_still self_mem_Iic
  have hconv : ∀ {l m : ℝ} (z : ℝ), 0 < l → 0 < m → 0 < (1 - s z) * l + s z * m :=
    fun {l m} z hl hm => by
    rcases (hs0 z).eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hl
    · have := mul_nonneg (sub_nonneg.2 (hs1 z)) hl.le
      have := mul_pos h0 hm
      linarith
  obtain ⟨J, j, hJ, hJr, hJM⟩ := exists_bend (p := fun i _ => p i)
    (r := fun i u => (1 - s u) * p i + s u * r i) M.isFamily_still (fun i => contDiff_const)
    (fun _ => hp)
    (fun _ => hM)
    (fun i => ((contDiff_const.sub hs).mul contDiff_const).add (hs.mul contDiff_const))
    (fun u i j hij => by
      have := hconv u (sub_pos.2 (hp hij)) (sub_pos.2 (hr hij))
      simp only
      linarith) fun i u => ⟨hconv u (hp01 i).1 (hr01 i).1, by
      have := hconv u (sub_pos.2 (hp01 i).2) (sub_pos.2 (hr01 i).2)
      linarith⟩
  -- the lower part at the time 1
  have hK := hJ.comp_time (σ := fun _ => 1) contDiff_const
  have hU := isFamily_upper N.isFamily_still
  set C := {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (raise upper y, y.2) ∈ N.still} with hC
  set m := fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ =>
    raiseFrame upper y (N.frameAt (raise upper y)) with hm
  have hKr :
    ∀ u, Runs
      {x : EuclideanSpace ℝ (Fin (k + 2)) | (x, u) ∈ {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ |
      (y.1, (1 : ℝ)) ∈ J}} (fun x => j (x, 1)) (Ioi (5 / 9)) b r := fun u => by
    have := hJr 1
    simpa [e1] using this
  have hCr : ∀ u, Runs {x | (x, u) ∈ C} (fun x => m (x, u)) (Iic (2 / 3)) b r := fun u =>
    hN.raise (s' := Iic (2 / 3)) (u := u) fun t ht => by
      simp only [upper, mem_Iic] at ht ⊢
      linarith
  let g : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → ℝ := fun y => y.1 height - 11 / 18
  have hg : Continuous g := by fun_prop
  have hAB : AgreeNear g {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (y.1, (1 : ℝ)) ∈ J} C
      (fun y => j (y.1, 1)) m := by
    refine fun y hy =>
      ⟨{z | z.1 height ∈ Ioo (5 / 9) (2 / 3)}, isOpen_Ioo.preimage (by fun_prop), ?_,
      fun z hz => ?_⟩
    · rw [Set.mem_ofPred_eq, sub_eq_zero.1 hy]
      constructor <;> norm_num
    · exact ((hKr z.2).mono (fun t ht => ht.1)).agree (x := z.1) (s := Ioo (5 / 9) (2 / 3))
        ((hCr z.2).mono fun t ht => ht.2.le) hz
  have hlo := fun (x : EuclideanSpace ℝ (Fin (k + 2))) (u : ℝ) (hx : x height ≤ 11 / 18) =>
    hAB.of_nonpos (y := (x, u)) (sub_nonpos.2 hx)
  have hup := fun (x : EuclideanSpace ℝ (Fin (k + 2))) (u : ℝ) (hx : 11 / 18 ≤ x height) =>
    hAB.of_nonneg (y := (x, u)) (sub_nonneg.2 hx)
  have hL := hK.glue hU hg hAB
    (fun u => (hK.bottom u).congr fun x hx =>
      ⟨(hlo x u (by linarith [show x height ≤ 0 from hx])).1,
      fun _ => (hlo x u (by linarith [show x height ≤ 0 from hx])).2⟩)
    fun u => (hU.top u).congr fun x hx => hup x u (by linarith [show 1 ≤ x height from hx])
  refine ⟨hL.curves 0, hJ.curves 1, hU.curves 0, ?_, ?_,
    11 / 18, by norm_num, ?_, ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · refine .trans ?_ (hJ.isIsotopic (hJ.has_curves 0) (hJ.has_curves 1))
    refine isIsotopic_raise contDiff_lower (fun t ht => by simp only [lower]; linarith)
      (fun t ht => by simp only [lower]; linarith) (fun t _ => by simp [fderiv_lower]) hJ fun x =>
        hJM x 0 (.inr fun i => by simp [e0])
  · exact isIsotopic_raise contDiff_upper (fun t ht => by simp only [upper]; linarith)
      (fun t ht => by simp only [upper]; linarith) (fun t _ => by simp [fderiv_upper]) hU fun x =>
        ⟨Iff.rfl, fun _ => rfl⟩
  · exact (((hKr 0).mono fun t ht => by
      simp only [mem_Ici, mem_Ioi] at ht ⊢
      linarith).isStandard hr).isUpright (s := Ici (11 / 18)) fun x hx => rfl
  · exact (((hCr 0).mono fun t ht => by
      simp only [mem_Iic] at ht ⊢
      linarith).isStandard hr).isUpright (s := Iic (11 / 18)) fun x hx => rfl
  · exact ⟨(hlo x 0 hx).1, fun _ _ => (hlo x 0 hx).2⟩
  · exact ⟨(hup x 0 hx).1, fun _ h => (hup x 0 hx).2 h⟩

end FurtherTheorems.FramedCurves
