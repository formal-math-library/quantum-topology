/-
Systems of upward arcs of the cylinder and ambient isotopies relative to the cylinder.
-/
import Canon.Lemmas.Knot.TangleClosure.Existence
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Upward arcs in the cylinder

An upward arc runs properly through the cylinder from the open bottom disc to the open top disc,
transversely to both.  An ambient isotopy relative to the cylinder keeps such arcs, and if it ends
with all arcs of an upward tangle rising, the tangle is isotopic relative to the boundary to a
braid.

## Main results

* `FloerLinks.GrigsbyNi.IsUpSystem.comp_isotopy`: ambient isotopies keep systems of upward arcs.
* `FloerLinks.GrigsbyNi.exists_braid_isotopicRelBoundary_of_rising`: rising arcs give a braid.
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Knot IsotopyExtension

/-- A smooth proper arc of the cylinder from the open bottom disc to the open top disc, immersed,
embedded and transverse to both discs; only `[0, 1]` matters. -/
structure IsUpArc (a : ℝ → ℂ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ a
  deriv_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, deriv a t ≠ 0
  injOn : InjOn a (Icc 0 1)
  mem_openCylinder : ∀ t ∈ Ioo (0 : ℝ) 1, a t ∈ openCylinder
  zero : ‖(a 0).1‖ < 1 ∧ (a 0).2 = 0
  one : ‖(a 1).1‖ < 1 ∧ (a 1).2 = 1
  transverse : ∀ t, t = 0 ∨ t = 1 → (deriv a t).2 ≠ 0

/-- Disjoint upward arcs. -/
structure IsUpSystem {ι : Type*} (a : ι → ℝ → ℂ × ℝ) : Prop where
  arc : ∀ i, IsUpArc (a i)
  disjoint : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, a i t = a j t' → i = j

/-- The height rises along the curve. -/
def IsRising (a : ℝ → ℂ × ℝ) : Prop := ∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv a t).2

/-- The open cylinder is the interior of the cylinder. -/
theorem interior_cylinder : interior cylinder = openCylinder := by
  rw [cylinder, openCylinder, interior_prod_eq, interior_closedBall (0 : ℂ) one_ne_zero,
    interior_Icc]

/-- The cylinder is closed. -/
theorem isClosed_cylinder : IsClosed cylinder := isClosed_closedBall.prod isClosed_Icc

/-- The frontier of the cylinder. -/
theorem frontier_cylinder : frontier cylinder = cylinder \ openCylinder := by
  rw [frontier, interior_cylinder, isClosed_cylinder.closure_eq]

/-- A point of a disc at an end height lies on the frontier of the cylinder. -/
theorem mem_frontier_of_end {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ 1) (h : p.2 = 0 ∨ p.2 = 1) :
    p ∈ frontier cylinder := by
  rw [frontier_cylinder]
  refine ⟨⟨mem_closedBall_zero_iff.2 hp, ?_⟩, fun ho => ?_⟩
  · rcases h with h | h <;> simp [h]
  · rcases h with h | h
    · exact ho.2.1.ne' h
    · exact ho.2.2.ne h

/-- The differential of a map with a differentiable left inverse is injective. -/
theorem injective_fderiv_of_leftInverse {Φ Ψ : ℂ × ℝ → ℂ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΨ : ContDiff ℝ ∞ Ψ) (h : Function.LeftInverse Ψ Φ) (p : ℂ × ℝ) :
    Function.Injective (fderiv ℝ Φ p) := by
  have h1 := (hΨ.differentiable (by simp) (Φ p)).hasFDerivAt.comp p
    (hΦ.differentiable (by simp) p).hasFDerivAt
  rw [h.comp_eq_id] at h1
  have h2 := h1.unique (hasFDerivAt_id p)
  intro v w hvw
  calc v = fderiv ℝ Ψ (Φ p) (fderiv ℝ Φ p v) := (DFunLike.congr_fun h2 v).symm
    _ = fderiv ℝ Ψ (Φ p) (fderiv ℝ Φ p w) := by rw [hvw]
    _ = w := DFunLike.congr_fun h2 w

/-- A smooth map that fixes an end disc fixes the horizontal vectors at its points. -/
theorem fderiv_horizontal {Φ : ℂ × ℝ → ℂ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hfix : ∀ x ∈ frontier cylinder, Φ x = x) {p : ℂ × ℝ} (hp : ‖p.1‖ < 1)
    (he : p.2 = 0 ∨ p.2 = 1) (w : ℂ) : fderiv ℝ Φ p (w, 0) = (w, 0) := by
  have hc : HasDerivAt (fun x : ℝ => (p.1 + x • w, p.2)) (w, (0 : ℝ)) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p.1).prodMk
      (hasDerivAt_const (0 : ℝ) p.2)
  have h1 := (hΦ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc
    (by simp)
  refine h1.unique (hc.congr_of_eventuallyEq ?_)
  have hcont : Continuous fun x : ℝ => ‖p.1 + x • w‖ := by fun_prop
  filter_upwards [(hcont.continuousAt (x := 0)).eventually
    (eventually_lt_nhds (show ‖p.1 + (0 : ℝ) • w‖ < 1 by simpa using hp))] with x hx
  exact hfix _ (mem_frontier_of_end hx.le he)

variable {H : ℝ → ℂ × ℝ → ℂ × ℝ}

/-- The stages of an ambient isotopy are smooth. -/
theorem contDiff_stage (hH : IsAmbientIsotopyRel cylinder H) (u : ℝ) : ContDiff ℝ ∞ (H u) :=
  hH.1.comp (contDiff_const.prodMk contDiff_id)

/-- An ambient isotopy relative to the cylinder keeps the open cylinder. -/
theorem mem_openCylinder_stage (hH : IsAmbientIsotopyRel cylinder H) (u : ℝ) {x : ℂ × ℝ}
    (hx : x ∈ openCylinder) : H u x ∈ openCylinder := by
  obtain ⟨⟨K, -, hl, -⟩, hfix, hB, -⟩ := hH.2.2 u
  have hxB : x ∈ cylinder := interior_subset (s := cylinder) (by rwa [interior_cylinder])
  by_contra hc
  have hfr : H u x ∈ frontier cylinder := by
    rw [frontier_cylinder]; exact ⟨hB hxB, hc⟩
  have he : H u x = x := hl.injective (hfix _ hfr)
  exact hc (by rwa [he])

/-- **An ambient isotopy relative to the cylinder keeps upward arcs.** -/
theorem IsUpArc.comp_isotopy {a : ℝ → ℂ × ℝ} (ha : IsUpArc a)
    (hH : IsAmbientIsotopyRel cylinder H) (u : ℝ) : IsUpArc fun t => H u (a t) := by
  obtain ⟨⟨K, hK, hl, -⟩, hfix, -, -⟩ := hH.2.2 u
  have hs := contDiff_stage hH u
  have hd : ∀ t, deriv (fun t => H u (a t)) t = fderiv ℝ (H u) (a t) (deriv a t) := fun t =>
    ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (ha.contDiff.differentiable (by simp) t).hasDerivAt).deriv
  have hinj := fun t => injective_fderiv_of_leftInverse hs hK hl (a t)
  have hend : ∀ t, t = 0 ∨ t = 1 →
      ‖(a t).1‖ < 1 ∧ ((a t).2 = 0 ∨ (a t).2 = 1) := by
    rintro t (rfl | rfl)
    exacts [⟨ha.zero.1, Or.inl ha.zero.2⟩, ⟨ha.one.1, Or.inr ha.one.2⟩]
  have hfixed : ∀ t, t = 0 ∨ t = 1 → H u (a t) = a t := fun t ht =>
    hfix _ (mem_frontier_of_end (hend t ht).1.le (hend t ht).2)
  refine ⟨hs.comp ha.contDiff, fun t ht => ?_, hl.injective.comp_injOn ha.injOn,
    fun t ht => mem_openCylinder_stage hH u (ha.mem_openCylinder t ht), ?_, ?_,
    fun t ht => ?_⟩
  · rw [hd]
    exact fun h0 => ha.deriv_ne_zero t ht (hinj t (h0.trans (map_zero _).symm))
  · rw [hfixed 0 (Or.inl rfl)]; exact ha.zero
  · rw [hfixed 1 (Or.inr rfl)]; exact ha.one
  · rw [hd]
    intro h0
    refine ha.transverse t ht ?_
    have hw := fderiv_horizontal hs hfix (hend t ht).1 (hend t ht).2
      (fderiv ℝ (H u) (a t) (deriv a t)).1
    exact (congrArg Prod.snd (hinj t ((Prod.ext (by rfl) h0 :
      fderiv ℝ (H u) (a t) (deriv a t) = ((fderiv ℝ (H u) (a t) (deriv a t)).1, 0)).trans hw.symm)))

/-- **An ambient isotopy relative to the cylinder keeps systems of upward arcs.** -/
theorem IsUpSystem.comp_isotopy {ι : Type*} {a : ι → ℝ → ℂ × ℝ} (ha : IsUpSystem a)
    (hH : IsAmbientIsotopyRel cylinder H) (u : ℝ) : IsUpSystem fun i t => H u (a i t) :=
  ⟨fun i => (ha.arc i).comp_isotopy hH u, fun i j t ht t' ht' he => by
    obtain ⟨⟨K, -, hl, -⟩, -⟩ := hH.2.2 u
    exact ha.disjoint i j t ht t' ht' (hl.injective he)⟩

/-- The arcs of an upward oriented tangle form a system of upward arcs. -/
theorem isUpSystem_arc {n c : ℕ} (T : BalancedTangle n c) (hT : T.IsUpwardOriented) :
    IsUpSystem T.arc := by
  refine ⟨fun i => ⟨T.arc_contDiff i, T.arc_deriv_ne_zero i,
    fun t ht t' ht' he => (T.arc_injective i i t ht t' ht' he).2, T.arc_mem_openCylinder i,
    ⟨mem_ball_zero_iff.1 (T.arc_zero_mem i).1, (hT i).1⟩,
    ⟨mem_ball_zero_iff.1 (T.arc_one_mem i).1, (hT i).2⟩, ?_⟩,
    fun i j t ht t' ht' he => (T.arc_injective i j t ht t' ht' he).1⟩
  rintro t (rfl | rfl)
  exacts [T.arc_zero_transverse i, T.arc_one_transverse i]

/-- A tangle with given upward arcs and without closed components. -/
def IsUpSystem.tangle {n : ℕ} {a : Fin n → ℝ → ℂ × ℝ} (ha : IsUpSystem a) :
    BalancedTangle n 0 where
  arc := a
  circle j := j.elim0
  arc_contDiff i := (ha.arc i).contDiff
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i := (ha.arc i).deriv_ne_zero
  circle_deriv_ne_zero j := j.elim0
  arc_injective i j t ht t' ht' he := by
    obtain rfl := ha.disjoint i j t ht t' ht' he
    exact ⟨rfl, (ha.arc i).injOn ht ht' he⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openCylinder i := (ha.arc i).mem_openCylinder
  circle_mem_openCylinder j := j.elim0
  arc_zero_mem i := ⟨mem_ball_zero_iff.2 (ha.arc i).zero.1, Or.inl (ha.arc i).zero.2⟩
  arc_one_mem i := ⟨mem_ball_zero_iff.2 (ha.arc i).one.1, Or.inr (ha.arc i).one.2⟩
  arc_zero_transverse i := (ha.arc i).transverse 0 (Or.inl rfl)
  arc_one_transverse i := (ha.arc i).transverse 1 (Or.inr rfl)
  balanced := by
    rw [show {p : Fin n × Bool | (a p.1 (bif p.2 then 1 else 0)).2 = 0} =
      range (fun i => (i, false)) from ?_]
    · rw [Set.ncard_range_of_injective fun i j h => (Prod.mk.inj h).1, Nat.card_fin]
    · ext ⟨i, b⟩
      cases b <;> simp [(ha.arc i).zero.2, (ha.arc i).one.2]

/-- The height increases along a rising arc. -/
theorem IsRising.strictMonoOn {a : ℝ → ℂ × ℝ} (ha : ContDiff ℝ ∞ a) (hr : IsRising a) :
    StrictMonoOn (fun t => (a t).2) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_snd.comp ha.continuous).continuousOn fun t ht => ?_
  have hd : HasDerivAt (fun t => (a t).2) (deriv a t).2 t :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
      (ha.differentiable (by simp) t).hasDerivAt
  rw [hd.deriv]
  exact hr t (interior_subset ht)

/-- Rising arcs form a braid. -/
theorem IsUpSystem.isBraid_tangle {n : ℕ} {a : Fin n → ℝ → ℂ × ℝ} (ha : IsUpSystem a)
    (hr : ∀ i, IsRising (a i)) : ha.tangle.IsBraid := by
  refine ⟨fun u hu => ?_, fun i t ht => (hr i t ht).ne', fun j => j.elim0⟩
  have hex : ∀ i, ∃ t ∈ Icc (0 : ℝ) 1, (a i t).2 = u := fun i =>
    intermediate_value_Icc zero_le_one
      (continuous_snd.comp (ha.arc i).contDiff.continuous).continuousOn
      (show u ∈ Icc (a i 0).2 (a i 1).2 by rwa [(ha.arc i).zero.2, (ha.arc i).one.2])
  choose τ hτ hτu using hex
  have hset : {p ∈ ha.tangle.carrier | p.2 = u} = range fun i => a i (τ i) := by
    ext p
    simp only [BalancedTangle.carrier, mem_ofPred_eq, mem_union, mem_iUnion, mem_range]
    constructor
    · rintro ⟨⟨i, t, ht, rfl⟩ | ⟨j, -⟩, hp⟩
      · exact ⟨i, congrArg (a i) (((hr i).strictMonoOn (ha.arc i).contDiff).injOn (hτ i) ht
          ((hτu i).trans hp.symm))⟩
      · exact j.elim0
    · rintro ⟨i, rfl⟩
      exact ⟨Or.inl ⟨i, τ i, hτ i, rfl⟩, hτu i⟩
  rw [hset, ← image_univ, Function.Injective.encard_image
    fun i j hij => ha.disjoint i j _ (hτ i) _ (hτ j) hij]
  simp

/-- **Rising arcs give a braid**: if an ambient isotopy relative to the cylinder ends with all
arcs of an upward tangle without closed components rising, the tangle is isotopic relative to the
boundary to a braid. -/
theorem exists_braid_isotopicRelBoundary_of_rising {n : ℕ} (T : BalancedTangle n 0)
    (hT : T.IsUpwardOriented) (hH : IsAmbientIsotopyRel cylinder H)
    (hr : ∀ i, IsRising fun t => H 1 (T.arc i t)) :
    ∃ B : BalancedTangle n 0, B.IsBraid ∧ T.IsotopicRelBoundary B := by
  set ha := (isUpSystem_arc T hT).comp_isotopy hH 1
  refine ⟨ha.tangle, ha.isBraid_tangle hr, fun q => H q.2 q.1,
    (hH.1.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn, fun u _ => ?_,
    fun x _ => hH.2.1 x, fun u _ x hx => (hH.2.2 u).2.1 x (by rwa [frontier_cylinder]), ?_⟩
  · obtain ⟨⟨K, hK, hl, hr'⟩, -, hB, hC⟩ := hH.2.2 u
    refine ⟨(contDiff_stage hH u).contDiffOn, hB, K, hK.contDiffOn, fun x hx => ?_,
      fun x _ => hl x, fun x _ => hr' x⟩
    by_contra hc
    have := hC hc
    rw [hr' x] at this
    exact this hx
  · simp only [BalancedTangle.carrier, IsUpSystem.tangle, image_union, image_iUnion, image_image]
    congr 1
    exact iUnion_congr fun j => j.elim0

end GrigsbyNi

end FloerLinks
