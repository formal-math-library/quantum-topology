/-
The values of nested arches.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.Arch
import Canon.Lemmas.FurtherNotions.KirbyErase.NestedWord
import Canon.Lemmas.FurtherNotions.KirbyPlug.Plugs
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedValue

/-!
# The values of nested arches

A diagram of strands without coupons whose ribbons are arches (`FurtherNotions.KirbyCable.IsArch`)
consists of nested maxima or of nested minima, and these are its value, whatever the directions of
the strands are.  One such ribbon of the colour of `n` strands, run from
the right to the left, has the same value as `n` nested arches of one strand.

## Main results

* `FurtherNotions.KirbyCable.arrow_mk_presentedVal_maxima`,
  `FurtherNotions.KirbyCable.arrow_mk_presentedVal_minima`: the values of nested arches of strands.
* `FurtherNotions.KirbyCable.arrow_mk_presentedVal_maximum`,
  `FurtherNotions.KirbyCable.arrow_mk_presentedVal_minimum`: the values of one arch.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Kirby Kirby.KirbyTangleCat FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open TangleB TangleB.RibbonCat Autonomous.WordCat

noncomputable section

namespace FurtherNotions.KirbyCable

attribute [local instance] KirbyValue.rightRigidCategory

section

attribute [local instance] Undotted.pairing

/-- Nested minima turned upside down are nested maxima. -/
theorem turned_minima (n : ℕ) : turned (minima n) = maxima n := by
  refine (CenterInduction.eq_rightMate_of_coevaluation (bundle 0) (bundle 0)
    (bundle (n + n)) (bundle (n + n)) _ _ ?_).symm
  have h := Pivotal.coevaluation_rightMate (𝟙_ Undotted) (𝟙_ Undotted) (bundle n ⊗ bundle n)
    (bundle n ⊗ bundle n) (η_ (bundle n) (bundle n))
  rw [rightMate_coevaluation] at h
  change minima (n + n) ≫ (bundle n ⊗ bundle n) ◁ maxima n = (ρ_ (𝟙_ Undotted)).inv ≫ minima n ▷ _
  rw [minima_tensor, eqToHom_refl]
  erw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
  exact h

end

/-- The velocity of a curve turned by a half turn and run backwards. -/
theorem hasDerivAt_halfTurn {γ : ℝ → ℝ × ℝ × ℝ} (hd : Differentiable ℝ γ) (t : ℝ) :
    HasDerivAt (fun t => KirbyValue.halfTurn (γ (1 - t)))
      (-(deriv γ (1 - t)).1, (deriv γ (1 - t)).2.1, (deriv γ (1 - t)).2.2) t := by
  have h1 := (hd (1 - t)).hasDerivAt.comp_const_sub 1 t
  refine (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h1).prodMk
    (((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      ).comp_hasDerivAt t h1).const_sub 1 |>.prodMk
    (((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      ).comp_hasDerivAt t h1).const_sub 1))).congr_deriv ?_
  simp

/-- An arch turned by a half turn and run backwards is an arch on the other side. -/
theorem IsArch.halfTurn {γ : ℝ → ℝ × ℝ × ℝ} (hd : Differentiable ℝ γ) (h : IsArch false γ) :
    IsArch true fun t => KirbyValue.halfTurn (γ (1 - t)) := by
  have hy := hasDerivAt_halfTurn hd
  have hz : iteratedDeriv 2 (fun t => (KirbyValue.halfTurn (γ (1 - t))).2.2) (1 / 2) =
      -iteratedDeriv 2 (fun t => (γ t).2.2) (1 / 2) := by
    have e : (fun t => (KirbyValue.halfTurn (γ (1 - t))).2.2) = fun t => 1 - (γ (1 - t)).2.2 := rfl
    rw [e, iteratedDeriv_const_sub two_pos, iteratedDeriv_neg,
      iteratedDeriv_comp_const_sub (f := fun t => (γ t).2.2)]
    norm_num
  obtain ⟨m1, m2, m3, m4⟩ := h.middle
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h.right (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [(hy t).deriv]
    simp [KirbyValue.halfTurn, outward] at h1 h2 ⊢
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := h.left (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [(hy t).deriv]
    simp [KirbyValue.halfTurn, outward] at h1 h2 ⊢
    constructor <;> linarith
  · simp only [KirbyValue.halfTurn, sub_half, m1]
  · simpa only [(hy _).deriv, sub_half] using m2
  · simpa only [(hy _).deriv, sub_half] using m3
  · rw [hz]
    simpa [outward] using m4

/-- Arches of any directions in the middle plane, with their ends on the top face, are drawn by
nested minima. -/
theorem draws_minima {a c : ℕ} (hc : c = 0) {S : FramedTangleB a c} (hS : S.IsBlackboard)
    (hv : S.HasVerticalEnds) {γ : Fin a → ℝ → ℝ × ℝ × ℝ} (hd : ∀ i, Differentiable ℝ (γ i))
    (h : ∀ i, IsArch true (γ i)) (σ : Fin a → Bool)
    (hγ : ∀ i t, S.arc i t = toBox (γ i (revParam (σ i) t)))
    (hp : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (γ i t).1 = 1 / 2 ∧ (γ i t).2.2 ≠ 0) : Draws (minima a) S := by
  subst hc
  have harc : ∀ i, (S.toTangleB.reverse σ fun j => j.elim0).arc i = fun t => toBox (γ i t) :=
    fun i => funext fun t => by rw [reverse_arc, hγ, revParam_revParam]
  have hpos : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (γ i t).2.1 = 1 / 2 → t = 1 / 2 := fun i t ht e => by
    by_contra hne
    obtain hlt | hgt := lt_or_gt_of_ne hne
    · exact ((h i).left t ⟨ht.1, hlt⟩).1.ne e
    · exact ((h i).right t ⟨hgt, ht.2⟩).1.ne' e
  have hjets : ∀ j ∈ (S.toTangleB.reverse σ fun j => j.elim0).jets, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1,
      j = (toBox (γ i t), toBoxL (deriv (γ i) t)) := by
    rintro j (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · exact ⟨i, t, ht, by rw [harc, deriv_toBox_comp (hd i t)]⟩
    · exact k.elim0
  have hn : KirbyErase.IsNested (1 / 2) (S.toTangleB.reverse σ fun j => j.elim0) := by
    refine ⟨hv.reverse _ _, fun j hj => ?_, fun j hj hx => ?_, fun j hj hx => ?_,
      fun j hj hx => ?_, fun i t ht hx => ?_, fun p hq => ?_⟩
    · obtain ⟨i, t, ht, rfl⟩ := hjets j hj
      exact sub_eq_zero.2 (hp i t ht).1.symm
    · obtain ⟨i, t, ht, rfl⟩ := hjets j hj
      obtain hlt | rfl | hgt := lt_trichotomy t (1 / 2)
      · simpa [outward] using ((h i).left t ⟨ht.1, hlt⟩).2
      · exact absurd (h i).middle.1 hx.ne
      · exact absurd hx ((h i).right t ⟨hgt, ht.2⟩).1.not_gt
    · obtain ⟨i, t, ht, rfl⟩ := hjets j hj
      obtain hlt | rfl | hgt := lt_trichotomy t (1 / 2)
      · exact absurd hx ((h i).left t ⟨ht.1, hlt⟩).1.not_gt
      · exact absurd (h i).middle.1 hx.ne'
      · simpa [outward] using ((h i).right t ⟨hgt, ht.2⟩).2
    · obtain ⟨i, t, ht, rfl⟩ := hjets j hj
      obtain rfl := hpos i t ht hx
      exact ⟨(h i).middle.2.1, (h i).middle.2.2.1⟩
    · rw [harc] at hx ⊢
      obtain rfl := hpos i t ht hx
      have e : (fun t => (toBox (γ i t)).2.2) = fun t => (γ i t).2.2 := rfl
      simpa [e, outward] using (h i).middle.2.2.2
    · obtain ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩ | ⟨_, ⟨k, rfl⟩, -⟩ := hq
      · rw [harc]
        exact (hp i t ht).2
      · exact k.elim0
  have hd' := (hn.draws_minima (S := S.reverse σ fun j => j.elim0) (hS.reverse _ _)).reverse σ
    fun j => j.elim0
  convert hd' using 1
  exact FramedTangleB.ext_of (reverse_reverse _ _ _).symm
    (fun i t => congrArg (S.arcFrame i) (revParam_revParam _ _).symm) fun j => j.elim0

section Value

variable {N n : ℕ} {A B : Boundary (KirbyFeet N)} {D : Diagram A B}

/-- The strands of a diagram with no point on a face do not meet this face. -/
theorem snd_snd_ne {top : Bool} (h : (if top then B else A).pts = ∅) (r : Fin D.graph.ribbons)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (D.strand r t).2.2 ≠ level top := by
  intro e
  by_cases hfree : ∃ e, D.graph.IsFree (r, e) ∧ t = level e
  · obtain ⟨e', hf, rfl⟩ := hfree
    obtain ⟨top', a, ha, -, -, hv, -⟩ := D.free_end _ hf
    have : top' = top := by
      rw [hv] at e
      cases top <;> cases top' <;> simp [level] at e ⊢
    subst this
    exact (h ▸ ha : a ∈ (∅ : Set _))
  · have hm := (D.strand_mem_openCube r t ht fun e' hf h' => hfree ⟨e', hf, h'⟩).2
    rw [e] at hm
    cases top <;> simp [level] at hm

/-- A ribbon run against its direction is run backwards when its direction is `+`. -/
theorem dirParam_not (d : Bool) (t : ℝ) : dirParam (!d) t = revParam d t := by
  cases d <;> rfl

/-- A diagram whose ribbons have one colour. -/
theorem isColoured_of_forall {X : KirbyFeet N} (hX : ∀ r, D.colouring.ribbon r = X) :
    KirbyValue.IsColoured X D := by
  rintro _ ⟨r, s, -, a, -, b, -, c, rfl⟩
  exact hX r

/-- Without annuli the arcs are the ribbons. -/
theorem numArcs_eq (hann : ∀ r, D.graph.annular r = false) :
    D.graph.numArcs = D.graph.ribbons :=
  (Fintype.card_congr (Equiv.subtypeUnivEquiv hann)).trans (Fintype.card_fin _)

/-- **The value of nested minima of strands.** -/
theorem arrow_mk_presentedVal_minima (hA : A.IsCentred) {D : Diagram Boundary.empty A}
    (h0 : D.graph.coupons = 0) (hann : ∀ r, D.graph.annular r = false) (hD : D.InCentrePlane)
    (h : ∀ r, IsArch true (D.strand r))
    (hX : ∀ r, D.colouring.ribbon r = (KirbyPlug.strands 1 : KirbyFeet N)) :
    Arrow.mk (D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
      Boundary.isCentred_empty hA) = Arrow.mk (incl (cupAt (KirbyTangleCat.mk D.graph.ribbons)) :
        (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩) := by
  obtain ⟨S, hS, hiso, hb⟩ := hD.exists_isBlackboard h0 Boundary.isCentred_empty hA hann
  have hc : D.graph.numCircles = 0 := Fintype.card_eq_zero_iff.2
    ⟨fun r => Bool.false_ne_true ((hann r.1).symm.trans r.2)⟩
  have h1 : Draws (minima D.graph.numArcs) S := by
    refine draws_minima hc hb (hS ▸ D.hasVerticalEnds_tangleVia h0 _ hA _ _)
      (γ := fun i => D.strand (D.graph.arcEquiv i).1)
      (fun i => (D.strand_contDiff _).differentiable (by simp)) (fun i => h _)
      (fun i => D.graph.dir (D.graph.arcEquiv i).1) (fun i t => ?_)
      fun i t ht => ⟨(hD _ t ht).1, snd_snd_ne (top := false) rfl _ ht⟩
    rw [hS]
    exact congrArg (fun t => toBox (D.strand _ t)) (dirParam_not _ _)
  have h2 := (h1.of_freeEndIsotopic hiso.symm.isotopic.freeEndIsotopic).isReadAs
  refine (RelativeHandlebody.arrow_mk_presentedVal h0 (isColoured_of_forall hX) _ hA
    (D.isTangle_tangle h0 _ hA) h2).trans ?_
  rw [toKirby_minima, numArcs_eq hann]

/-- **The value of nested maxima of strands.** -/
theorem arrow_mk_presentedVal_maxima (hA : A.IsCentred) {D : Diagram A Boundary.empty}
    (h0 : D.graph.coupons = 0) (hann : ∀ r, D.graph.annular r = false) (hD : D.InCentrePlane)
    (h : ∀ r, IsArch false (D.strand r))
    (hX : ∀ r, D.colouring.ribbon r = (KirbyPlug.strands 1 : KirbyFeet N)) :
    Arrow.mk (D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA
      Boundary.isCentred_empty) = Arrow.mk (incl (capAt (KirbyTangleCat.mk D.graph.ribbons)) :
        (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩) := by
  obtain ⟨S, hS, hiso, hb⟩ := hD.exists_isBlackboard h0 hA Boundary.isCentred_empty hann
  have hc : D.graph.numCircles = 0 := Fintype.card_eq_zero_iff.2
    ⟨fun r => Bool.false_ne_true ((hann r.1).symm.trans r.2)⟩
  have hd r : Differentiable ℝ (D.strand r) := (D.strand_contDiff r).differentiable (by simp)
  have h1 : Draws (minima D.graph.numArcs) (S.flip true true) := by
    refine draws_minima hc (hb.flip _ _) (fun i => ?_)
      (γ := fun i t => KirbyValue.halfTurn (D.strand (D.graph.arcEquiv i).1 (1 - t)))
      (fun i => ?_) (fun i => (h _).halfTurn (hd _))
      (fun i => !D.graph.dir (D.graph.arcEquiv i).1) (fun i t => ?_)
      fun i t ht => ⟨?_, ?_⟩
    · obtain ⟨ε, hε, h⟩ := D.hasVerticalEnds_tangleVia h0 hA Boundary.isCentred_empty
        D.graph.arcEquiv D.graph.circleEquiv i
      refine ⟨ε, hε, fun t ht => ?_⟩
      rw [FramedTangleB.flip_toTangle, hS, deriv_flip_arc]
      have e := h t ht
      exact ⟨(congrArg Neg.neg e.1).trans neg_zero, e.2⟩
    · exact fun t => (hasDerivAt_halfTurn (hd _) t).differentiableAt
    · rw [FramedTangleB.flip_toTangle, hS]
      have e : 1 - revParam (!D.graph.dir (D.graph.arcEquiv i).1) t =
          dirParam (!D.graph.dir (D.graph.arcEquiv i).1) t := by
        cases D.graph.dir (D.graph.arcEquiv i).1 <;> simp [dirParam, revParam]
      rw [e]
      rfl
    · exact (hD _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).1
    · exact sub_ne_zero.2
        (snd_snd_ne (top := true) rfl _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).symm
  have h2 := ((h1.turned).of_freeEndIsotopic (S' := D.tangle h0 hA Boundary.isCentred_empty) (by
    rw [FramedTangleB.flip_flip]
    exact hiso.symm.isotopic.freeEndIsotopic)).isReadAs
  rw [turned_minima] at h2
  refine (RelativeHandlebody.arrow_mk_presentedVal h0 (isColoured_of_forall hX) hA _
    (D.isTangle_tangle h0 hA _) h2).trans ?_
  rw [toKirby_maxima, numArcs_eq hann]

/-- The turning point of an arch is the only point at its height. -/
theorem IsArch.snd_snd_ne {top : Bool} {γ : ℝ → ℝ × ℝ × ℝ} (h : IsArch top γ)
    (hd : Differentiable ℝ γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ≠ 1 / 2) :
    (γ t).2.2 ≠ (γ (1 / 2)).2.2 := by
  have hz : ∀ t, HasDerivAt (fun t => outward top * (γ t).2.2) (outward top * (deriv γ t).2.2) t :=
    fun t => ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      ).hasFDerivAt).comp_hasDerivAt t (hd t).hasDerivAt).const_mul _
  have hc s : ContinuousOn (fun t => outward top * (γ t).2.2) s :=
    fun t _ => (hz t).continuousAt.continuousWithinAt
  intro e
  obtain hlt | hgt := lt_or_gt_of_ne hne
  · refine (strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2)) (hc _) (fun s hs => ?_)
      ⟨ht.1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt).ne (congrArg (outward top * ·) e.symm)
    rw [interior_Icc] at hs
    rw [(hz s).deriv]
    exact (h.left s ⟨hs.1.le, hs.2⟩).2
  · refine (strictMonoOn_of_deriv_pos (convex_Icc (1 / 2) 1) (hc _) (fun s hs => ?_)
      ⟨le_rfl, by norm_num⟩ ⟨hgt.le, ht.2⟩ hgt).ne (congrArg (outward top * ·) e.symm)
    rw [interior_Icc] at hs
    rw [(hz s).deriv]
    exact (h.right s ⟨hs.1, hs.2.le⟩).2

/-- The word of one arch. -/
theorem isMorseWord_arch (hA : A.IsCentred) (hB : B.IsCentred) (h0 : D.graph.coupons = 0)
    (h1 : D.graph.ribbons = 1) (hann : ∀ r, D.graph.annular r = false) (hD : D.InCentrePlane)
    {top : Bool} (h : ∀ r, IsArch top (D.strand r)) (hdir : ∀ r, D.graph.dir r = false) :
    (D.tangle h0 hA hB).toTangleB.IsMorseWord
      [(⟨[], cond top (.cup true) (.cap true), []⟩ : Slab sig)] := by
  have hu (r r' : Fin D.graph.ribbons) : r = r' := Fin.ext (by omega)
  obtain ⟨r⟩ : Nonempty (Fin D.graph.ribbons) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i⟩ : Nonempty (Fin D.graph.numArcs) := ⟨D.graph.arcEquiv.symm ⟨r, hann r⟩⟩
  have hd := (D.strand_contDiff r).differentiable (by simp)
  set T := (D.tangle h0 hA hB).toTangleB with hT
  have harc : ∀ i, T.arc i = fun t => toBox (D.strand r t) := fun i => funext fun t => by
    change toBox (D.strand (D.graph.arcEquiv i).1
      (dirParam (!D.graph.dir (D.graph.arcEquiv i).1) t)) = _
    rw [hdir, hu (D.graph.arcEquiv i).1 r]
    rfl
  have hvel : ∀ i t, deriv (T.arc i) t = toBoxL (deriv (D.strand r) t) := fun i t => by
    rw [harc, deriv_toBox_comp (hd t)]
  have hjets : ∀ j ∈ T.jets, ∃ t ∈ Icc (0 : ℝ) 1,
      j = (toBox (D.strand r t), toBoxL (deriv (D.strand r) t)) := by
    rintro j (⟨i, t, ht, rfl⟩ | ⟨l, -⟩)
    · exact ⟨t, ht, by rw [hvel i, harc i]⟩
    · exact (Diagram.InCentrePlane.isEmpty_circles (D := D) hann).elim l
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, (D.strand r t).2.2 = (D.strand r (1 / 2)).2.2 → t = 1 / 2 :=
    fun t ht e => by_contra fun hne => (h r).snd_snd_ne hd ht hne e
  obtain ⟨m1, m2, m3, m4⟩ := (h r).middle
  have hm := (D.strand_mem_openCube r (1 / 2) (by norm_num) fun e _ => by
    cases e <;> norm_num [level]).2
  refine isMorseWord_singleton T (x := 1 / 2) (z₀ := (D.strand r (1 / 2)).2.2)
    ⟨by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩ hm ?_ (fun j hj hz => ?_) fun j hj hz => ?_
  · have hturn : T.IsTurn (1 / 2, (D.strand r (1 / 2)).2.2) (!top) true := by
      refine ⟨Sum.inl i, 1 / 2, by norm_num [familyDomain], ?_, ?_, ?_, ?_, ?_,
        fun j hj hq => ?_⟩
      · change proj (T.arc i (1 / 2)) = _
        rw [harc]
        exact Prod.ext m1 rfl
      · change (deriv (T.arc i) (1 / 2)).2.2 = 0
        rw [hvel]
        exact m3
      · change if (!top) = true then iteratedDeriv 2 (fun τ => (T.arc i τ).2.2) (1 / 2) < 0
          else 0 < iteratedDeriv 2 (fun τ => (T.arc i τ).2.2) (1 / 2)
        rw [harc]
        have e : (fun t => (toBox (D.strand r t)).2.2) = fun t => (D.strand r t).2.2 := rfl
        cases top <;> simpa [e, outward] using m4
      · change (deriv (T.arc i) (1 / 2)).1 ≠ 0
        rw [hvel]
        exact m2.ne'
      · change true = true ↔ 0 < (deriv (T.arc i) (1 / 2)).1
        rw [hvel]
        exact iff_of_true rfl m2
      · obtain ⟨t, ht, rfl⟩ := hjets j hj
        obtain rfl := heq t ht (Prod.ext_iff.1 hq).2
        exact (congrFun (harc i) _).symm
    cases top
    · exact hturn
    · exact hturn
  · obtain ⟨t, ht, rfl⟩ := hjets j hj
    obtain rfl := heq t ht hz
    exact m1
  · obtain ⟨t, ht, rfl⟩ := hjets j hj
    refine ⟨?_, fun j' hj' hp => eq_of_proj_eq_of_depth_eq hp
      ((hD.jets_snd_fst h0 hA hB hann hj').trans (hD.jets_snd_fst h0 hA hB hann hj).symm)⟩
    obtain hlt | rfl | hgt := lt_trichotomy t (1 / 2)
    · exact right_ne_zero_of_mul ((h r).left t ⟨ht.1, hlt⟩).2.ne
    · exact absurd rfl hz
    · exact right_ne_zero_of_mul ((h r).right t ⟨hgt, ht.2⟩).2.ne'

/-- The class of a word of one generator is the class of this generator. -/
theorem isClassOf_genClass {g : Gen sig} {v w : List Bool}
    {hp : IsPath v [(⟨[], g, []⟩ : Slab sig)] w} {a c : ℕ} {S : FramedTangleB a c}
    (h : (FramedHom.stacking.wordClass _ hp).IsClassOf S) :
    (genClass g).IsClassOf S := by
  have key : ∀ {v' w' v'' w'' : List Bool} (f : FramedHom v' w')
      (f' : FramedHom v'' w''), v' = v'' → w' = w'' → HEq f f' →
      f.IsClassOf S → f'.IsClassOf S := by
    intro v' w' v'' w'' f f' hv hw h
    subst hv hw
    rw [eq_of_heq h]
    exact id
  obtain ⟨rfl, h2⟩ := hp
  have h3 : (⟨[], g, []⟩ : Slab sig).tgt = w := h2
  subst h3
  have h4 : (FramedHom.stacking.tensor (FramedHom.strands [])
      (FramedHom.stacking.tensor (genClass g)
        (FramedHom.strands []))).IsClassOf S :=
    (congrArg (FramedHom.IsClassOf · S)
      (FramedHom.stacking.wordClass_singleton _ _)).mp h
  rw [FramedHom.stacking.strands_nil_tensor] at h4
  exact key _ _ (List.append_nil _) (List.append_nil _)
    (FramedHom.stacking.tensor_strands_nil _) h4

/-- The value of a diagram of one colour, as an arrow, is the value of its class. -/
theorem arrow_mk_presentedVal_of_isDrawnBy {X : KirbyFeet N} {v w : List Bool}
    {f : FramedHom v w} (hf : KirbyValue.IsDrawnBy X f D) (hA : A.IsCentred)
    (hB : B.IsCentred) :
    Arrow.mk (D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB) =
      Arrow.mk (KirbyValue.classVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) X f) := by
  obtain ⟨ha, hb⟩ := hf.colWord_eq hA hB
  have key {P : Boundary (KirbyFeet N)} {u : List Bool} (h : P.colWord = u.map (Prod.mk X)) :
      ∃ e, KirbyValue.wordIso X h = eqToIso e := by
    obtain ⟨h', e⟩ := KirbyValue.exists_tensorListIso_eq
      (signedObj (C := KirbyFeet N)) P.colWord
    exact ⟨_, by rw [KirbyValue.wordIso, Boundary.evalObjIso, e, eqToIso_trans, eqToIso_trans]⟩
  obtain ⟨h₁, e₁⟩ := key ha
  obtain ⟨h₂, e₂⟩ := key hb
  rw [hf.presentedVal_eq_classVal _ hA hB ha hb, e₁, e₂]
  exact (Arrow.mk_eq_mk_iff _ _).2 ⟨h₁, h₂, rfl⟩

/-- One arch run from the right to the left draws a minimum or a maximum. -/
theorem isDrawnBy_arch {X : KirbyFeet N} (hA : A.IsCentred) (hB : B.IsCentred)
    (h0 : D.graph.coupons = 0) (h1 : D.graph.ribbons = 1) (hann : ∀ r, D.graph.annular r = false)
    (hD : D.InCentrePlane) {top : Bool} (h : ∀ r, IsArch top (D.strand r))
    (hdir : ∀ r, D.graph.dir r = false) (hX : ∀ r, D.colouring.ribbon r = X) :
    KirbyValue.IsDrawnBy X (genClass (cond top (.cup true) (.cap true))) D := by
  obtain ⟨hp, e⟩ := hD.exists_tangleClass_eq_wordClass h0 hA hB hann
    (isMorseWord_arch hA hB h0 h1 hann hD h hdir)
  have hT := D.isTangle_tangle h0 hA hB
  exact ⟨h0, isColoured_of_forall hX, _, _, _, hT,
    isClassOf_genClass (hp := hp) (e ▸ hT.isClassOf h0 hA hB)⟩

/-- **The value of one maximum** of the colour of `n` strands, run from the right to the left. -/
theorem arrow_mk_presentedVal_maximum (hA : A.IsCentred) {D : Diagram A Boundary.empty}
    (h0 : D.graph.coupons = 0) (h1 : D.graph.ribbons = 1) (hann : ∀ r, D.graph.annular r = false)
    (hD : D.InCentrePlane) (h : ∀ r, IsArch false (D.strand r)) (hdir : ∀ r, D.graph.dir r = false)
    (hX : ∀ r, D.colouring.ribbon r = (KirbyPlug.strands n : KirbyFeet N)) :
    Arrow.mk (D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA
      Boundary.isCentred_empty) = Arrow.mk (incl (capAt (KirbyTangleCat.mk n)) :
        (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩) := by
  refine (arrow_mk_presentedVal_of_isDrawnBy
    (isDrawnBy_arch hA Boundary.isCentred_empty h0 h1 hann hD h hdir hX) hA _).trans ?_
  have e := (KirbyValue.classVal_cap (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
    (KirbyPlug.strands n : KirbyFeet N) true).trans
      (valuation_map_cap_true _ _)
  rw [KirbyValue.rightUnitor_hom_eq, whiskerLeft_eqToHom] at e
  exact (congrArg Arrow.mk e).trans ((Arrow.arrow_mk_eqToHom_comp _ _).trans
    (congrArg (fun f => Arrow.mk (incl f)) (bundlePairing_evaluation (KirbyTangleCat.mk n))))

/-- **The value of one minimum** of the colour of `n` strands, run from the right to the left. -/
theorem arrow_mk_presentedVal_minimum (hA : A.IsCentred) {D : Diagram Boundary.empty A}
    (h0 : D.graph.coupons = 0) (h1 : D.graph.ribbons = 1) (hann : ∀ r, D.graph.annular r = false)
    (hD : D.InCentrePlane) (h : ∀ r, IsArch true (D.strand r)) (hdir : ∀ r, D.graph.dir r = false)
    (hX : ∀ r, D.colouring.ribbon r = (KirbyPlug.strands n : KirbyFeet N)) :
    Arrow.mk (D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
      Boundary.isCentred_empty hA) = Arrow.mk (incl (cupAt (KirbyTangleCat.mk n)) :
        (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩) := by
  refine (arrow_mk_presentedVal_of_isDrawnBy
    (isDrawnBy_arch Boundary.isCentred_empty hA h0 h1 hann hD h hdir hX) _ hA).trans ?_
  have e := (KirbyValue.classVal_cup (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
    (KirbyPlug.strands n : KirbyFeet N) true).trans
      (valuation_map_cup_true _ _)
  rw [KirbyValue.rightUnitor_inv_eq, whiskerLeft_eqToHom] at e
  exact (congrArg Arrow.mk e).trans ((Arrow.arrow_mk_comp_eqToHom _ _).trans
    (congrArg (fun f => Arrow.mk (incl f)) (bundlePairing_coevaluation (KirbyTangleCat.mk n))))

end Value

end FurtherNotions.KirbyCable

end
