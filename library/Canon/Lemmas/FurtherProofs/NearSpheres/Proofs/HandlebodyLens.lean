/-
A handlebody with discs in its holes fills a box up to flattening.
-/
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Basic
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyBasic
import Canon.Lemmas.Export.Surgery.HoleCircles
import Canon.Lemmas.Topology.DiscCone

/-!
# Handlebodies with discs in their holes

The standard handlebody lies over the unit disc with holes, between the graphs of two functions
that vanish over the rims.  With a disc in each hole it is the part of space over the whole unit
disc between two graphs, which touch over the holes.  So is every embedded copy of it whose holes
are closed by disjoint discs, however wildly these lie, as a disc is the cone on its rim.

## Main results

* `FurtherProofs.NearSpheres.exists_lens_of_handlebody`: an embedded handlebody with discs in its
  holes is the injective image of the part of space over a square between two graphs.
-/

open Set Metric Function Topology TopManifold
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.NearSpheres

/-- Two continuous maps of a compact space with the same fibres differ by an injective map of the
image of the first. -/
theorem exists_continuousOn_injOn {P Y N : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace N] {u : P → Y} {v : P → N}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ p p', u p = u p' ↔ v p = v p') :
    ∃ F : Y → N, ContinuousOn F (range u) ∧ InjOn F (range u) ∧ ∀ p, F (u p) = v p := by
  have hF : ∀ p, extend u v (fun _ => v (Classical.arbitrary P)) (u p) = v p := fun p =>
    FactorsThrough.extend_apply (fun p p' hp => (h p p').1 hp) _ p
  refine ⟨_, ?_, ?_, hF⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hq : IsQuotientMap (rangeFactorization u) :=
      (hu.subtype_mk fun p => mem_range_self p).isClosedMap.isQuotientMap
        (hu.subtype_mk fun p => mem_range_self p) rangeFactorization_surjective
    exact hq.continuous_iff.2 (hv.congr fun p => (hF p).symm)
  · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ hp
    rw [hF, hF] at hp
    exact (h p p').2 hp

/-- Two points of the cone on the circle are equal or both the apex if their images in the disc are
equal. -/
theorem coneMap_eq_iff {p q : I × Circle} :
    Circle.coneMap p = Circle.coneMap q ↔ p = q ∨ p.1 = 1 ∧ q.1 = 1 := by
  refine ⟨Circle.eq_or_of_coneMap_eq, ?_⟩
  rintro (rfl | ⟨hp, hq⟩)
  · rfl
  · exact Subtype.ext (by simp [Circle.coneMap_coe, hp, hq])

/-- The parameters of two embedded circles with the same image differ by a homeomorphism. -/
theorem exists_homeomorph_circle {N : Type*} [TopologicalSpace N] [T2Space N] {c c' : C(Circle, N)}
    (hc : Injective c) (hc' : Injective c') (h : range c = range c') :
    ∃ β : Circle ≃ₜ Circle, ∀ w, c' (β w) = c w := by
  have e := (c.continuous.isClosedEmbedding hc).isEmbedding
  have e' := (c'.continuous.isClosedEmbedding hc').isEmbedding
  exact ⟨(e.toHomeomorph.trans (Homeomorph.setCongr h)).trans e'.toHomeomorph.symm, fun w =>
    congrArg (fun y : range c' => (y : N)) (e'.toHomeomorph.apply_symm_apply _)⟩

/-- The curve round a hole in the handlebody. -/
noncomputable def holeCurve (g : ℕ) (i : Fin g) : C(Circle, Manifold3.smoothHandlebody g) where
  toFun w := ⟨Surface.holeLoop g i w,
    Surface.StandardSolid.standard_subset_solid g (Surface.holeLoop g i w).2⟩
  continuous_toFun := (continuous_subtype_val.comp (Surface.holeLoop g i).continuous).subtype_mk _

/-- The curve round a hole is simple. -/
theorem injective_holeCurve (g : ℕ) (i : Fin g) : Injective (holeCurve g i) := fun _ _ h =>
  Surface.holeLoop_injective g i
    (Subtype.ext (congrArg (fun q : Manifold3.smoothHandlebody g => q.1) h))

/-- The curve round a hole, given by its equations. -/
theorem range_holeCurve {g : ℕ} (i : Fin g) : range (holeCurve g i) =
    {q | q.1 2 = 0 ∧ Surface.StandardModel.hole g i (q.1 0) (q.1 1) = 0} := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨w, rfl⟩
    exact (Export.HoleCircles.circle_eq_range i).superset ⟨w, rfl⟩
  · have hs : q.1 ∈ Surface.standard g := by
      show q.1 2 ^ 2 = Surface.StandardModel.profile g (q.1 0) (q.1 1)
      rw [hq.1, Surface.StandardModel.profile_eq_zero_iff.2 (.inr ⟨i, hq.2⟩), zero_pow two_ne_zero]
    obtain ⟨w, hw⟩ := (Export.HoleCircles.circle_eq_range i).subset
      (show (⟨q.1, hs⟩ : Surface.standard g) ∈ _ from hq)
    exact ⟨w, Subtype.ext (congrArg (fun s : Surface.standard g => s.1) hw)⟩

/-- The factor of a hole in polar coordinates about its centre. -/
theorem hole_centre_add {g : ℕ} (i : Fin g) (z : ℂ) :
    Surface.StandardModel.hole g i (Surface.holeCentre g i + Surface.holeRadius g * z.re)
      (Surface.holeRadius g * z.im) = Surface.holeRadius g ^ 2 * (‖z‖ ^ 2 - 1) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  show (Surface.holeCentre g i + Surface.holeRadius g * z.re - Surface.holeCentre g i) ^ 2 +
    (Surface.holeRadius g * z.im) ^ 2 - Surface.holeRadius g ^ 2 = _
  ring

/-- A handlebody with discs in its holes is the part of space over the unit disc between the
graphs of two functions. -/
theorem exists_lens_closedBall_of_handlebody {N : Type*} [TopologicalSpace N] [T2Space N] {g : ℕ}
    (x : C(Manifold3.smoothHandlebody g, N)) (hx : Injective x)
    (E : Fin g → C(closedBall (0 : ℂ) 1, N)) (hE : ∀ i, Injective (E i))
    (hdisj : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hEx : ∀ i z, E i z ∈ range x ↔ ‖(z : ℂ)‖ = 1)
    (hrim : ∀ i, E i '' {z | ‖(z : ℂ)‖ = 1} =
      x '' {q | q.1 2 = 0 ∧ Surface.StandardModel.hole g i (q.1 0) (q.1 1) = 0}) :
    ∃ (ρ : ℂ → ℝ) (F : ℂ × ℝ → N), Continuous ρ ∧ (∀ p, 0 ≤ ρ p) ∧
      ContinuousOn F (lens (closedBall 0 1) ρ) ∧ InjOn F (lens (closedBall 0 1) ρ) ∧
      F '' lens (closedBall 0 1) ρ = range x ∪ ⋃ i, range (E i) := by
  have := Surface.StandardSolid.compactSpace_solid g
  have : Nonempty (Manifold3.smoothHandlebody g) :=
    (Surface.StandardSolid.pathConnectedSpace_solid g).nonempty
  have hβ : ∀ i, ∃ β : Circle ≃ₜ Circle, ∀ w,
      E i (Circle.toClosedBall (β w)) = x (holeCurve g i w) := fun i => by
    refine exists_homeomorph_circle (c := x.comp (holeCurve g i)) (c' := (E i).comp _)
      (hx.comp (injective_holeCurve g i)) ((hE i).comp Circle.isEmbedding_toClosedBall.injective) ?_
    rw [ContinuousMap.coe_comp, range_comp, range_holeCurve, ← hrim, ContinuousMap.coe_comp,
      range_comp, Circle.range_toClosedBall]
  choose β hβ using hβ
  let u : Manifold3.smoothHandlebody g ⊕ Fin g × I × Circle → ℂ × ℝ :=
    Sum.elim (fun q => (⟨q.1 0, q.1 1⟩, q.1 2)) fun a =>
      (⟨Surface.holeCentre g a.1 + Surface.holeRadius g * (Circle.coneMap a.2 : ℂ).re,
        Surface.holeRadius g * (Circle.coneMap a.2 : ℂ).im⟩, 0)
  let v : Manifold3.smoothHandlebody g ⊕ Fin g × I × Circle → N :=
    Sum.elim x fun a => E a.1 (Circle.coneMap (a.2.1, β a.1 a.2.2))
  have hmk : ∀ {X : Type} [TopologicalSpace X] {a b : X → ℝ}, Continuous a → Continuous b →
      Continuous fun p => (⟨a p, b p⟩ : ℂ) := fun ha hb =>
    Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
  have hu : Continuous u := by
    refine Continuous.sumElim ((hmk (by fun_prop) (by fun_prop)).prodMk (by fun_prop))
      (continuous_prod_of_discrete_left.2 fun i => (hmk ?_ ?_).prodMk continuous_const)
    · fun_prop
    · fun_prop
  have hv : Continuous v := by
    refine x.continuous.sumElim (continuous_prod_of_discrete_left.2 fun i => ?_)
    exact (E i).continuous.comp (Circle.coneMap.continuous.comp
      (continuous_fst.prodMk ((β i).continuous.comp continuous_snd)))
  have hle : ∀ (i : Fin g) (z : closedBall (0 : ℂ) 1), Surface.StandardModel.hole g i
      (Surface.holeCentre g i + Surface.holeRadius g * (z : ℂ).re)
      (Surface.holeRadius g * (z : ℂ).im) ≤ 0 := fun i z => by
    rw [hole_centre_add]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (by nlinarith [norm_nonneg (z : ℂ), mem_closedBall_zero_iff.1 z.2])
  -- the points of the handlebody that lie over a closed hole
  have hin : ∀ q i t w, u (.inl q) = u (.inr (i, t, w)) ↔ t = 0 ∧ q = holeCurve g i w := by
    intro q i t w
    constructor
    · intro h
      have h0 := congrArg (fun p : ℂ × ℝ => p.1.re) h
      have h1 := congrArg (fun p : ℂ × ℝ => p.1.im) h
      have h2 := congrArg (fun p : ℂ × ℝ => p.2) h
      simp only [u, Sum.elim_inl, Sum.elim_inr] at h0 h1 h2
      have hq := (Surface.StandardModel.profile_nonneg_iff.1
        ((sq_nonneg (q.1 2)).trans (q.2 : q.1 2 ^ 2 ≤ _))).2 i
      rw [h0, h1, hole_centre_add, Circle.norm_coneMap] at hq
      have hr := Surface.holeRadius_pos i
      have ht : t = 0 := Subtype.ext (le_antisymm (by
        show (t : ℝ) ≤ 0
        by_contra! ht
        exact hq.not_gt (mul_neg_of_pos_of_neg (pow_pos hr 2) (by nlinarith [t.2.2]))) t.2.1)
      subst ht
      refine ⟨rfl, Subtype.ext (PiLp.ext fun k => ?_)⟩
      rw [Circle.coneMap_zero] at h0 h1
      fin_cases k
      exacts [h0, h1, h2]
    · rintro ⟨rfl, rfl⟩
      simp only [u, Sum.elim_inl, Sum.elim_inr, Circle.coneMap_zero]
      rfl
  have hin' : ∀ q i t w, v (.inl q) = v (.inr (i, t, w)) ↔ t = 0 ∧ q = holeCurve g i w := by
    intro q i t w
    constructor
    · intro (h : x q = E i _)
      have ht : t = 0 := by
        have := (hEx i _).1 ⟨q, h⟩
        rw [Circle.norm_coneMap, sub_eq_self] at this
        exact Subtype.ext this
      subst ht
      rw [Circle.coneMap_zero, hβ] at h
      exact ⟨rfl, hx h⟩
    · rintro ⟨rfl, rfl⟩
      show x _ = E i _
      rw [Circle.coneMap_zero, hβ]
  have hout : ∀ i p j p', u (.inr (i, p)) = u (.inr (j, p')) ↔
      i = j ∧ Circle.coneMap p = Circle.coneMap p' := by
    intro i p j p'
    constructor
    · intro h
      have h0 := congrArg (fun p : ℂ × ℝ => p.1.re) h
      have h1 := congrArg (fun p : ℂ × ℝ => p.1.im) h
      simp only [u, Sum.elim_inr] at h0 h1
      obtain rfl : i = j := by_contra fun hij => by
        have := Surface.StandardModel.hole_pos_of_hole_nonpos hij (hle i (Circle.coneMap p))
        rw [h0, h1] at this
        exact this.not_ge (hle j _)
      have hr := (Surface.holeRadius_pos i).ne'
      exact ⟨rfl, Subtype.ext (Complex.ext (mul_left_cancel₀ hr (add_left_cancel h0))
        (mul_left_cancel₀ hr h1))⟩
    · rintro ⟨rfl, h⟩
      simp only [u, Sum.elim_inr, h]
  have hfib : ∀ p p', u p = u p' ↔ v p = v p' := by
    rintro (q | ⟨i, t, w⟩) (q' | ⟨j, t', w'⟩)
    · constructor
      · intro h
        have h0 := congrArg (fun p : ℂ × ℝ => p.1.re) h
        have h1 := congrArg (fun p : ℂ × ℝ => p.1.im) h
        have h2 := congrArg (fun p : ℂ × ℝ => p.2) h
        refine congrArg x (Subtype.ext (PiLp.ext fun k => ?_))
        fin_cases k
        exacts [h0, h1, h2]
      · intro h
        rw [hx h]
    · rw [hin, hin']
    · exact eq_comm.trans ((hin ..).trans ((hin' ..).symm.trans eq_comm))
    · rw [hout]
      constructor
      · rintro ⟨rfl, h⟩
        refine congrArg (E i) (coneMap_eq_iff.2 ((coneMap_eq_iff.1 h).imp_left fun h => ?_))
        rw [Prod.ext_iff] at h ⊢
        exact ⟨h.1, congrArg (β i) h.2⟩
      · intro (h : E i _ = E j _)
        obtain rfl : i = j := by_contra fun hij =>
          disjoint_left.1 (hdisj hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
        refine ⟨rfl, coneMap_eq_iff.2 ((coneMap_eq_iff.1 (hE i h)).imp_left fun h => ?_)⟩
        rw [Prod.ext_iff] at h ⊢
        exact ⟨h.1, (β i).injective h.2⟩
  obtain ⟨F, hF, hFi, hFv⟩ := exists_continuousOn_injOn hu hv hfib
  have hdisc : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 ↔ 0 ≤ 1 - z.re ^ 2 - z.im ^ 2 := fun z => by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg z), Complex.sq_norm,
      Complex.normSq_apply]
    constructor <;> intro <;> linarith
  have hlens : range u = lens (closedBall 0 1)
      fun z => √(Surface.StandardModel.profile g z.re z.im) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q | ⟨i, p⟩, rfl⟩
      · have hq : q.1 2 ^ 2 ≤ Surface.StandardModel.profile g (q.1 0) (q.1 1) := q.2
        have h1 := (Surface.StandardModel.profile_nonneg_iff.1 ((sq_nonneg _).trans hq)).1
        exact ⟨(hdisc _).2 h1, Real.abs_le_sqrt hq⟩
      · exact ⟨(hdisc _).2 (Surface.StandardModel.disc_pos_of_hole_nonpos (hle i _)).le,
          abs_zero.trans_le (Real.sqrt_nonneg _)⟩
    · rintro ⟨z, t⟩ ⟨hz, ht⟩
      rcases le_or_gt 0 (Surface.StandardModel.profile g z.re z.im) with hp | hp
      · exact ⟨.inl ⟨!₂[z.re, z.im, t], (Real.sq_le hp).2 (abs_le.1 ht)⟩, rfl⟩
      · obtain rfl : t = 0 := by simpa [Real.sqrt_eq_zero_of_nonpos hp.le] using ht
        obtain ⟨i, hi⟩ : ∃ i, Surface.StandardModel.hole g i z.re z.im < 0 := by
          by_contra! hall
          exact hp.not_ge (Surface.StandardModel.profile_nonneg_iff.2 ⟨(hdisc z).1 hz, hall⟩)
        have hr := Surface.holeRadius_pos i
        let a : ℂ := ⟨(z.re - Surface.holeCentre g i) / Surface.holeRadius g,
          z.im / Surface.holeRadius g⟩
        have h0 : Surface.holeCentre g i + Surface.holeRadius g * a.re = z.re := by
          simp only [a]
          field_simp
          ring
        have h1 : Surface.holeRadius g * a.im = z.im := mul_div_cancel₀ _ hr.ne'
        rw [← h0, ← h1, hole_centre_add] at hi
        have ha : a ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg a)]
          exact (sub_neg.1 (neg_of_mul_neg_right hi (sq_nonneg _))).le
        obtain ⟨p, hp⟩ := Circle.surjective_coneMap ⟨a, ha⟩
        refine ⟨.inr (i, p), Prod.ext (Complex.ext ?_ ?_) rfl⟩
        · simp only [u, Sum.elim_inr, hp, h0]
        · simp only [u, Sum.elim_inr, hp, h1]
  refine ⟨fun z => √(Surface.StandardModel.profile g z.re z.im), F, ?_,
    fun _ => Real.sqrt_nonneg _, hlens ▸ hF, hlens ▸ hFi, ?_⟩
  · unfold Surface.StandardModel.profile
    fun_prop
  · rw [← hlens, ← range_comp, show F ∘ u = v from funext hFv, Sum.elim_range]
    refine congrArg _ (Subset.antisymm ?_ (iUnion_subset fun i => ?_))
    · rintro _ ⟨a, rfl⟩
      exact mem_iUnion.2 ⟨a.1, mem_range_self _⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨⟨t, w⟩, rfl⟩ := Circle.surjective_coneMap z
      exact ⟨(i, t, (β i).symm w), by simp⟩

/-- A handlebody with discs in its holes is the part of space over the unit square between the
graphs of two functions. -/
theorem exists_lens_of_handlebody {N : Type*} [TopologicalSpace N] [T2Space N] {g : ℕ}
    (x : C(Manifold3.smoothHandlebody g, N)) (hx : Injective x)
    (E : Fin g → C(closedBall (0 : ℂ) 1, N)) (hE : ∀ i, Injective (E i))
    (hdisj : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hEx : ∀ i z, E i z ∈ range x ↔ ‖(z : ℂ)‖ = 1)
    (hrim : ∀ i, E i '' {z | ‖(z : ℂ)‖ = 1} =
      x '' {q | q.1 2 = 0 ∧ Surface.StandardModel.hole g i (q.1 0) (q.1 1) = 0}) :
    ∃ (ρ : ℂ → ℝ) (F : ℂ × ℝ → N), Continuous ρ ∧ (∀ p, 0 ≤ ρ p) ∧
      ContinuousOn F (lens (Icc 0 1 ×ℂ Icc 0 1) ρ) ∧ InjOn F (lens (Icc 0 1 ×ℂ Icc 0 1) ρ) ∧
      F '' lens (Icc 0 1 ×ℂ Icc 0 1) ρ = range x ∪ ⋃ i, range (E i) := by
  obtain ⟨ρ, F, hρ, hρ0, hF, hFi, hFr⟩ :=
    exists_lens_closedBall_of_handlebody x hx E hE hdisj hEx hrim
  have hconv : Convex ℝ (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    ((convex_Icc 0 1).linear_preimage Complex.reLm).inter
      ((convex_Icc 0 1).linear_preimage Complex.imLm)
  obtain ⟨k, -, hk, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    (by
      rw [Complex.interior_reProdIm, interior_Icc]
      exact ⟨⟨1 / 2, 1 / 2⟩, by constructor <;> constructor <;> norm_num⟩)
    ((isBounded_Icc 0 1).reProdIm (isBounded_Icc 0 1))
  rw [(isClosed_Icc.reProdIm isClosed_Icc).closure_eq] at hk
  let K := k.prodCongr (Homeomorph.refl ℝ)
  have hK : K '' lens (Icc 0 1 ×ℂ Icc 0 1) (ρ ∘ k) = lens (closedBall 0 1) ρ := by
    rw [← hk]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨_, hq.1, rfl⟩, hq.2⟩
    · rintro ⟨_, t⟩ ⟨⟨z, hz, rfl⟩, ht⟩
      exact ⟨(z, t), ⟨hz, ht⟩, rfl⟩
  refine ⟨ρ ∘ k, F ∘ K, hρ.comp k.continuous, fun _ => hρ0 _,
    hF.comp K.continuous.continuousOn (mapsTo_iff_image_subset.2 hK.subset),
    hFi.comp K.injective.injOn (mapsTo_iff_image_subset.2 hK.subset), ?_⟩
  rw [image_comp, hK, hFr]

end FurtherProofs.NearSpheres
