/-
The self-crossing sum of a generic immersion of every rotation number.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.SelfTurning
import Canon.Lemmas.GoldmanTuraev.Geometry.CrossingFormulas

/-!
# The cobracket of immersed free loops

The sum over the self-crossings of a generic immersion is the framed cobracket of its free class
plus the rotation number times `|α| ∧ 1`: it depends only on the regular homotopy class.

## Main results

* `FurtherTheory.GoldmanTuraev.selfCobracket_eq_gap_turning`: the sum read from a word.
* `FurtherTheory.GoldmanTuraev.selfCobracket_eq_framed_add_rotation`: the sum for every rotation
  number.
-/

open scoped Manifold ContDiff TensorProduct Real
open Set
open Diagram (planeDet)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev

variable (K : Type*) [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n}

/-- **The self-crossing sum from a word**: the gap formula plus the rotation number times
`|α| ∧ 1`. -/
theorem selfCobracket_eq_gap_turning {e : P.Pi ≃* FreeGroup (Fin n)} {lo hi : Fin n → ℝ}
    (hlh : ∀ k, lo k < hi k)
    (hrays : ∀ x : Fin n → ℝ, (∀ k, x k ∈ Ioo (lo k) (hi k)) →
      ∃ (R : Rays n) (φ : R.Pi →* P.Pi), (∀ k, R.foot k 0 = x k) ∧ P.carrier ⊆ R.space ∧
        (∀ z, φ (R.toPi z) = e.symm z) ∧ KeepsClasses φ)
    (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (h : IsGenericImmersion α) :
    ∃ (w : List (Gap.Letter n)) (r : ℤ),
      rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 (2 * π) = r ∧
      interiorClass ⟨α, α.contMDiff.continuous⟩ =
          classMap e.symm.toMonoidHom (Gap.wordClass w) ∧
      selfCobracket K α = classPairs K (classMap e.symm.toMonoidHom) (Gap.cobracket K w) +
        (r : K) • (loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩) ⊗ₜ[K] trivialLoop K P -
          trivialLoop K P ⊗ₜ[K] loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩)) := by
  classical
  obtain ⟨hne, hdet, hfin⟩ := isGenericImmersion_facts α h
  obtain ⟨R, φ, hR, hcomp, hkeep, hbad, hreg'⟩ := exists_regular_rays hlh hrays
    (fun _ : Unit => α) (hfin.image fun st => (α st.1 : EuclideanSpace ℝ (Fin 2)))
  have hreg := hreg' ()
  set X := rayCurve hR α hne hreg
  set cl := classMap (P := P) e.symm.toMonoidHom
  set Cα := interiorClass (P := P) ⟨α, α.contMDiff.continuous⟩
  obtain ⟨ψ, r, hψ, hturn, hrot⟩ : ∃ (ψ : ℝ → ℝ) (r : ℤ), IsAngleOn ψ X.vel univ ∧
      (∀ t, ψ (t + 2 * π) = ψ t + r * (2 * π)) ∧ rotationNumber X.vel 0 (2 * π) = r :=
    exists_global_angle X.continuous_vel X.vel_ne_zero X.periodic_vel
  have hcl : ∀ z, P.classOf (φ (R.toPi z)) = cl (ConjClasses.mk z) := fun z => by
    rw [hcomp]; rfl
  have hperiod : ∀ s, P.classOf (φ (R.hol X.path s (s + 2 * π))) = Cα :=
    fun s => hkeep.class_hol_period hR α hne hreg s
  have hsep : ∀ s t, X.pos s = X.pos t → X.pos s ∉ R.slit → Circle.exp s = Circle.exp t :=
    fun s t he hns => by_contra fun hst => hns (hbad ⟨(Circle.exp s, Circle.exp t),
      ⟨hst, Subtype.ext he⟩, rfl⟩)
  rcases X.forall_mem_slit_or_exists_crossings with hX | ⟨k, ⟨c⟩⟩
  · -- off the rays the loop is trivial and the sum is zero
    obtain ⟨w, hw, -, -⟩ := selfCobracket_eq_gap_cobracket K hlh hrays α h
    have h1 : Cα = P.classOf 1 := by rw [← hperiod 0, X.hol_eq_one_of_slit hX, map_one]
    have hc1 : cl (ConjClasses.mk 1) = P.classOf 1 := congrArg P.classOf (map_one _)
    have hword : Gap.wordClass w = ConjClasses.mk 1 :=
      (classMap_bijective e.symm.bijective P.classOf_surjective).1
        (hw.symm.trans (h1.trans hc1.symm))
    have hgap : Gap.cobracket K w = 0 := by
      rw [← Gap.classCobracket_wordClass, hword, Gap.classCobracket_mk, Gap.basedCobracket_one,
        map_zero]
    refine ⟨w, r, hrot, hw, ?_⟩
    have hcases : ∀ st : {st : Circle × Circle // st.1 ≠ st.2 ∧ α st.1 = α st.2},
        interiorClass (Goldman.circleMapOfLoop (arcLoop α st.1.1 st.1.2 st.2.2)) =
          P.classOf 1 ∧
        interiorClass (Goldman.circleMapOfLoop (arcLoop α st.1.2 st.1.1 st.2.2.symm)) =
          P.classOf 1 := by
      rintro ⟨⟨x, y⟩, hst⟩
      have harc : ∀ (x y : Circle) (he : α x = α y),
          interiorClass (Goldman.circleMapOfLoop (arcLoop α x y he)) = P.classOf 1 := by
        intro x y he
        obtain ⟨s, hs⟩ : ∃ s, Circle.exp s = x := Circle.exp_surjective x
        obtain ⟨t, ht, hmem⟩ : ∃ t, Circle.exp t = y ∧ t - s ∈ Ico 0 (2 * π) :=
          ⟨RayCurve.param s y, RayCurve.exp_param _ _, sub_nonneg.2 (RayCurve.param_mem s y).1,
            by linarith [(RayCurve.param_mem s y).2]⟩
        subst hs ht
        rw [← hkeep.class_hol_arc hR α hne hreg he hmem, X.hol_eq_one_of_slit hX, map_one]
      exact ⟨harc _ _ _, harc _ _ _⟩
    let A := trivialLoop K P ⊗ₜ[K] trivialLoop K P
    have hzero : selfCobracket K α = 0 := by
      let σ : Circle × Circle → ℤ := fun st =>
        Goldman.intersectionSign P.orientation α α st.1 st.2
      rw [selfCobracket_eq_sum K hfin.toFinset (fun st => hfin.mem_toFinset)
        (fun st => (σ st : K) • A)
        fun st hst => by rw [(hcases ⟨st, hst⟩).1, (hcases ⟨st, hst⟩).2]; rfl]
      refine RayCurve.sum_self_crossings_of_slit hfin.toFinset (fun z hz => ?_) σ (fun z _ => ?_) A
      · exact hfin.mem_toFinset.2
          ⟨(hfin.mem_toFinset.1 hz).1.symm, (hfin.mem_toFinset.1 hz).2.symm⟩
      · obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ :=
          (⟨Circle.exp_surjective z.1, Circle.exp_surjective z.2⟩ :
            (∃ s, Circle.exp s = z.1) ∧ ∃ t, Circle.exp t = z.2)
        simp only [σ, Prod.fst_swap, Prod.snd_swap, ← hs, ← ht, intersectionSign_eq_sign_planeDet]
        exact RayCurve.sign_planeDet_swap _ _
    rw [hzero, hgap, map_zero, h1, trivialLoop, sub_self, smul_zero, add_zero]
  let S := hfin.toFinset
  have hS : ∀ st, st ∈ S ↔ st.1 ≠ st.2 ∧ α st.1 = α st.2 := fun st => hfin.mem_toFinset
  have hS' : ∀ s t, (Circle.exp s, Circle.exp t) ∈ S ↔
      X.pos s = X.pos t ∧ Circle.exp s ≠ Circle.exp t := fun s t => by
    rw [hS, and_comm]
    exact and_congr_left' ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
  let f : Circle × Circle → LoopModule K P ⊗[K] LoopModule K P := fun st =>
    if h : st.1 ≠ st.2 ∧ α st.1 = α st.2 then
      (Goldman.intersectionSign P.orientation α α st.1 st.2 : K) •
        (Finsupp.single (interiorClass (Goldman.circleMapOfLoop (arcLoop α st.1 st.2 h.2))) 1
            ⊗ₜ[K]
          Finsupp.single
            (interiorClass (Goldman.circleMapOfLoop (arcLoop α st.2 st.1 h.2.symm))) 1)
    else 0
  have hsum : selfCobracket K α = ∑ st ∈ S, f st :=
    selfCobracket_eq_sum K S hS f fun st h => dif_pos h
  have hk := c.pos_length
  let pc : Fin k → Fin c.word.length := fun Q => Q.cast c.length_word.symm
  have hwc : Cα = cl (Gap.wordClass c.word) := by
    have hP := c.time_sub_one_lt ((0 : ℕ) : ℤ)
    rw [← hperiod ((c.time (((0 : ℕ) : ℤ) - 1) + c.time ((0 : ℕ) : ℤ)) / 2),
      c.hol_period ⟨0, hk⟩ ⟨by simp at hP ⊢; linarith, by simp at hP ⊢; linarith⟩, hcl]
    simp [Gap.wordClass]
  let Ψ : Fin k → Fin k → LoopModule K P ⊗[K] LoopModule K P := fun p q =>
    Finsupp.single (cl (Gap.wordClass (Gap.between c.word (pc p) (pc q)))) 1 ⊗ₜ[K]
      Finsupp.single (cl (Gap.wordClass (Gap.between c.word (pc q) (pc p)))) 1
  let A := trivialLoop K P ⊗ₜ[K] Finsupp.single Cα (1 : K)
  let B := Finsupp.single Cα (1 : K) ⊗ₜ[K] trivialLoop K P
  have hf : ∀ (p q : Fin k) (s t : ℝ),
      s ∈ Ioo (c.time ((p : ℕ) - 1)) (c.time (p : ℕ)) →
      t ∈ Ioo (c.time ((q : ℕ) - 1)) (c.time (q : ℕ)) → X.pos s = X.pos t → s ≠ t →
      f (Circle.exp s, Circle.exp t) =
        ((SignType.sign (planeDet (X.vel s) (X.vel t)) : ℤ) : K) •
          if p = q then (if s < t then A else B) else Ψ p q := by
    intro p q s t hs ht he hst
    have hs' := c.gap_subset_period hs
    have ht' := c.gap_subset_period ht
    have hexp : Circle.exp s ≠ Circle.exp t := fun e' => hst (by
      rw [← RayCurve.param_exp hs', e', RayCurve.param_exp ht'])
    -- an arc is a piece of the curve within one period from its first parameter
    have arc : ∀ (a b : ℝ) (he : α (Circle.exp a) = α (Circle.exp b)),
        a ∈ Ico (c.time (-1)) (c.time (-1) + 2 * π) → b ∈ Ico (c.time (-1)) (c.time (-1) + 2 * π) →
        a ≠ b →
        interiorClass (Goldman.circleMapOfLoop (arcLoop α (Circle.exp a) (Circle.exp b) he)) =
          P.classOf (φ (R.hol X.path a (if a < b then b else b + 2 * π))) := by
      intro a b he ha hb hab
      have key : ∀ (b' : ℝ) (z : Circle) (he : α (Circle.exp a) = α z), Circle.exp b' = z →
          b' - a ∈ Ico 0 (2 * π) →
          interiorClass (Goldman.circleMapOfLoop (arcLoop α (Circle.exp a) z he)) =
            P.classOf (φ (R.hol X.path a b')) := by
        rintro b' _ he rfl hm
        exact (hkeep.class_hol_arc hR α hne hreg he hm).symm
      rcases hab.lt_or_gt with hlt | hlt
      · rw [if_pos hlt]
        exact key b _ he rfl ⟨by linarith, by linarith [ha.1, hb.2]⟩
      · rw [if_neg hlt.not_gt]
        exact key (b + 2 * π) _ he (Circle.periodic_exp b)
          ⟨by linarith [ha.2, hb.1], by linarith⟩
    have hcond : Circle.exp s ≠ Circle.exp t ∧ α (Circle.exp s) = α (Circle.exp t) :=
      ⟨hexp, Subtype.ext he⟩
    simp only [f, dif_pos hcond, intersectionSign_eq_sign_planeDet]
    congr 1
    rw [arc s t hcond.2 hs' ht' hst, arc t s hcond.2.symm ht' hs' hst.symm]
    by_cases hpq : p = q
    · subst hpq
      have hone : ∀ a b, a ∈ Ioo (c.time ((p : ℕ) - 1)) (c.time (p : ℕ)) →
          b ∈ Ioo (c.time ((p : ℕ) - 1)) (c.time (p : ℕ)) → R.hol X.path a b = 1 :=
        fun a b ha hb => R.hol_eq_one _ fun τ hτ =>
          c.mem_slit_of_mem_gap (i := ((p : ℕ) : ℤ)) (ordConnected_Ioo.uIcc_subset ha hb hτ)
      have hround : ∀ a b, a ∈ Ioo (c.time ((p : ℕ) - 1)) (c.time (p : ℕ)) →
          b ∈ Ioo (c.time ((p : ℕ) - 1)) (c.time (p : ℕ)) →
          P.classOf (φ (R.hol X.path b (a + 2 * π))) = Cα := fun a b ha hb => by
        rw [← R.hol_trans X.path b a, hone b a hb ha, one_mul, hperiod]
      rw [if_pos rfl]
      rcases hst.lt_or_gt with hlt | hlt
      · rw [if_pos hlt, if_pos hlt, if_neg hlt.not_gt, hone s t hs ht, map_one, hround s t hs ht]
        rfl
      · rw [if_neg hlt.not_gt, if_neg hlt.not_gt, if_pos hlt, hone t s ht hs, map_one,
          hround t s ht hs]
        rfl
    · have hne' : pc p ≠ pc q := fun e' => hpq (Fin.ext (congrArg Fin.val e' :))
      rw [if_neg hpq, c.hol_between hne' hs ht, c.hol_between hne'.symm ht hs, hcl, hcl]
      rfl
  obtain ⟨N, hN, hcount⟩ :=
    sum_self_crossings_turning (X := X) c hsep hdet S hS' f Ψ A B hf hψ hturn
  -- the gap formula
  let M : ℤ := (∑ p : Fin k, endSign (c.lastEnd (p : ℕ)) (c.startEnd (p : ℕ))) -
    ∑ p : Fin k, if (c.letter (p : ℕ)).2 then 1 else -1
  have hgap : classPairs K cl (Gap.cobracket K c.word) = (∑ p : Fin k, ∑ q : Fin k,
      if p = q then 0 else ((endLinking (c.startEnd (p : ℕ)) (c.lastEnd (p : ℕ))
        (c.startEnd (q : ℕ)) (c.lastEnd (q : ℕ)) : K) / 2) • Ψ p q) + ((M : K) / 2) • (A - B) := by
    rw [← sum_endLinking_eq_cobracket K c.word fun j => c.height (j : ℕ)]
    simp only [c.startEnd_word, c.lastEnd_word, map_add, map_sum, map_smul, map_sub]
    congr 1
    · refine (Fintype.sum_equiv (finCongr c.length_word.symm) _ _ fun p => ?_).symm
      refine Fintype.sum_equiv (finCongr c.length_word.symm) _ _ fun q => ?_
      by_cases hpq : p = q
      · subst hpq
        simp
      · rw [if_neg hpq, if_neg fun e' => hpq ((finCongr c.length_word.symm).injective e')]
        simp [classPairs, Finsupp.linearCombination_single, Ψ, pc, cl]
    · congr 1
      · congr 2
        simp only [M]
        congr 1
        · exact Fintype.sum_equiv (finCongr c.length_word) _ _ fun p => by simp
        · rw [Gap.exponentSum, RayCurve.Crossings.word, List.map_ofFn, List.sum_ofFn]
          rfl
      · simp [classPairs, Finsupp.linearCombination_single, A, B, trivialLoop, hwc,
          show cl (ConjClasses.mk 1) = P.classOf 1 from congrArg P.classOf (map_one _)]
  refine ⟨c.word, r, hrot, hwc, ?_⟩
  rw [hsum, hN, hgap, show M = 2 * N + 2 * r by simp only [M]; linarith]
  push_cast
  rw [show loopGen K P Cα = Finsupp.single Cα (1 : K) from rfl]
  simp only [A, B]
  module

/-- **The cobracket of immersed loops of every rotation number.**  For a generic immersion `α`
the sum over the self-crossings is the framed cobracket of the free class plus the rotation
number times `|α| ∧ 1`. -/
theorem selfCobracket_eq_framed_add_rotation
    {δ : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P}
    (hδ : IsFramedTuraevCobracket K δ) (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯)
    (h : IsGenericImmersion α) :
    ∃ r : ℤ, rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 (2 * π) = r ∧
      selfCobracket K α = δ (loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩)) +
        (r : K) • (loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩) ⊗ₜ[K] trivialLoop K P -
          trivialLoop K P ⊗ₜ[K] loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩)) := by
  obtain ⟨-, e, lo, hi, -, -, hlh, hrays⟩ := exists_rayCoordinates P
  obtain ⟨w, r, hrot, hw, hsum⟩ := selfCobracket_eq_gap_turning K hlh hrays α h
  obtain ⟨β, hβ, hzero, hclass⟩ :=
    exists_isGenericImmersion_hasRotationNumberZero (interiorClass ⟨α, α.contMDiff.continuous⟩)
  obtain ⟨w', hw', -, hval⟩ := selfCobracket_eq_gap_cobracket K hlh hrays β hβ
  refine ⟨r, hrot, ?_⟩
  have hww : Gap.wordClass w' = Gap.wordClass w :=
    (classMap_bijective e.symm.bijective P.classOf_surjective).1 (by rw [← hw', hclass, hw])
  rw [hsum, ← hclass, hδ β hβ hzero, hval hzero, ← Gap.classCobracket_wordClass K w', hww,
    Gap.classCobracket_wordClass]

end FurtherTheory.GoldmanTuraev

end
