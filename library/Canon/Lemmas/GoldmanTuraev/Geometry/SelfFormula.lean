/-
The self-crossings of a generic immersion as the gap formula of its word.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.GapWords
import Canon.Lemmas.GoldmanTuraev.Geometry.RegularRays
import Canon.Lemmas.GoldmanTuraev.Geometry.SelfCrossings
import Canon.Lemmas.GoldmanTuraev.RotationNumber
import Canon.Lemmas.GoldmanTuraev.Surface.ClassMap

/-!
# The cobracket of a curve from its word

Read along rays in general position, a generic immersion has a word whose gap formula is its sum
over self-crossings up to pairs with a trivial loop, and exactly when the rotation number is zero.

## Main result

* `GoldmanTuraev.selfCobracket_eq_gap_cobracket`.
-/

open scoped Manifold ContDiff TensorProduct Real
open Set
open Diagram (planeDet)

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

variable (K : Type*) [Field K] {n : ℕ} {P : PlanarSurface n}

/-- A periodic angle of the velocity from rotation number zero. -/
theorem HasRotationNumberZero.exists_isAngleOn {α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯}
    (h : HasRotationNumberZero α) :
    ∃ φ : ℝ → ℝ, IsAngleOn φ (planeVel α) univ ∧ Function.Periodic φ (2 * π) := by
  obtain ⟨φ, hφ⟩ := GoldmanTuraev.exists_isAngleOn Real.two_pi_pos.le
    (continuous_planeVel α).continuousOn
    fun t _ => h.1 (Circle.exp t)
  exact exists_periodic_angle_of_zero h hφ

/-- The self-crossing sum as a sum over a finite set. -/
theorem selfCobracket_eq_sum {α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯} (S : Finset (Circle × Circle))
    (hS : ∀ st, st ∈ S ↔ st.1 ≠ st.2 ∧ α st.1 = α st.2)
    (f : Circle × Circle → LoopModule K P ⊗[K] LoopModule K P)
    (hf : ∀ (st : Circle × Circle) (h : st.1 ≠ st.2 ∧ α st.1 = α st.2),
      f st = (Goldman.intersectionSign P.orientation α α st.1 st.2 : K) •
        (Finsupp.single (interiorClass (Goldman.circleMapOfLoop (arcLoop α st.1 st.2 h.2))) 1
            ⊗ₜ[K]
          Finsupp.single
            (interiorClass (Goldman.circleMapOfLoop (arcLoop α st.2 st.1 h.2.symm))) 1)) :
    selfCobracket K α = ∑ st ∈ S, f st := by
  classical
  have : Fintype {st : Circle × Circle // st.1 ≠ st.2 ∧ α st.1 = α st.2} := Fintype.subtype S hS
  rw [selfCobracket, finsum_eq_sum_of_fintype, Finset.sum_subtype S hS f]
  exact Finset.sum_congr rfl fun st _ => (hf st.1 st.2).symm

/-- **The cobracket of a curve from its word.** -/
theorem selfCobracket_eq_gap_cobracket [CharZero K] {e : P.Pi ≃* FreeGroup (Fin n)}
    {lo hi : Fin n → ℝ}
    (hlh : ∀ k, lo k < hi k)
    (hrays : ∀ x : Fin n → ℝ, (∀ k, x k ∈ Ioo (lo k) (hi k)) →
      ∃ (R : Rays n) (φ : R.Pi →* P.Pi), (∀ k, R.foot k 0 = x k) ∧ P.carrier ⊆ R.space ∧
        (∀ z, φ (R.toPi z) = e.symm z) ∧ KeepsClasses φ)
    (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (h : IsGenericImmersion α) :
    ∃ w : List (Gap.Letter n),
      interiorClass ⟨α, α.contMDiff.continuous⟩ =
          classMap e.symm.toMonoidHom (Gap.wordClass w) ∧
      selfCobracket K α - classPairs K (classMap e.symm.toMonoidHom) (Gap.cobracket K w) ∈
          trivialPairs K P ∧
      (HasRotationNumberZero α →
        selfCobracket K α = classPairs K (classMap e.symm.toMonoidHom) (Gap.cobracket K w)) := by
  classical
  obtain ⟨hne, hdet, hfin⟩ := isGenericImmersion_facts α h
  obtain ⟨R, φ, hR, hcomp, hkeep, hbad, hreg'⟩ := exists_regular_rays hlh hrays
    (fun _ : Unit => α) (hfin.image fun st => (α st.1 : EuclideanSpace ℝ (Fin 2)))
  have hreg := hreg' ()
  set X := rayCurve hR α hne hreg
  set cl := classMap (P := P) e.symm.toMonoidHom
  set Cα := interiorClass (P := P) ⟨α, α.contMDiff.continuous⟩
  have hcl : ∀ z, P.classOf (φ (R.toPi z)) = cl (ConjClasses.mk z) := fun z => by
    rw [hcomp]; rfl
  have hperiod : ∀ s, P.classOf (φ (R.hol X.path s (s + 2 * π))) = Cα :=
    fun s => hkeep.class_hol_period hR α hne hreg s
  have hsep : ∀ s t, X.pos s = X.pos t → X.pos s ∉ R.slit → Circle.exp s = Circle.exp t :=
    fun s t he hns => by_contra fun hst => hns (hbad ⟨(Circle.exp s, Circle.exp t),
      ⟨hst, Subtype.ext he⟩, rfl⟩)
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
  -- the arcs as pieces
  have harc : ∀ (s t t' : ℝ) (he : α (Circle.exp s) = α (Circle.exp t)),
      Circle.exp t' = Circle.exp t → t' - s ∈ Ico 0 (2 * π) →
      interiorClass (Goldman.circleMapOfLoop (arcLoop α (Circle.exp s) (Circle.exp t) he)) =
        P.classOf (φ (R.hol X.path s t')) := by
    intro s t t' he hexp hmem
    have key : ∀ z, z = Circle.exp t' → ∀ he' : α (Circle.exp s) = α z,
        interiorClass (Goldman.circleMapOfLoop (arcLoop α (Circle.exp s) z he')) =
          P.classOf (φ (R.hol X.path s t')) := by
      rintro _ rfl he'
      exact (hkeep.class_hol_arc hR α hne hreg he' hmem).symm
    exact key _ hexp.symm he
  rcases X.forall_mem_slit_or_exists_crossings with hX | ⟨k, ⟨c⟩⟩
  · -- off the rays
    have h1 : ∀ s t, P.classOf (φ (R.hol X.path s t)) = P.classOf 1 := fun s t => by
      rw [X.hol_eq_one_of_slit hX, map_one]
    have hw : Gap.cobracket K ([] : List (Gap.Letter n)) = 0 := by
      simp [Gap.cobracket, Gap.exponentSum]
    let σ : Circle × Circle → ℤ := fun st =>
      (SignType.sign (planeDet (planeVel α (Complex.arg st.1)) (planeVel α (Complex.arg st.2))) : ℤ)
    let A := (trivialLoop K P) ⊗ₜ[K] (trivialLoop K P)
    have hf : ∀ st ∈ S, f st = (σ st : K) • A := by
      intro st hst
      obtain ⟨x, y⟩ := st
      obtain ⟨s, -, rfl⟩ : ∃ s, s = RayCurve.param 0 x ∧ Circle.exp s = x :=
        ⟨_, rfl, RayCurve.exp_param _ _⟩
      obtain ⟨t, -, rfl⟩ : ∃ t, t = RayCurve.param s y ∧ Circle.exp t = y :=
        ⟨_, rfl, RayCurve.exp_param _ _⟩
      have hcond := (hS _).1 hst
      have hloop : ∀ (a b : ℝ) (he : α (Circle.exp a) = α (Circle.exp b)),
          interiorClass (Goldman.circleMapOfLoop (arcLoop α (Circle.exp a) (Circle.exp b) he)) =
            P.classOf 1 := fun a b he => by
        rw [harc a b (RayCurve.param a (Circle.exp b)) he (RayCurve.exp_param _ _)
          ⟨sub_nonneg.2 (RayCurve.param_mem a _).1, by linarith [(RayCurve.param_mem a
            (Circle.exp b)).2]⟩, h1]
      simp only [f, dif_pos hcond, hloop, σ, A, trivialLoop]
      rw [← intersectionSign_eq_sign_planeDet, Circle.exp_arg, Circle.exp_arg]
    have hzero : selfCobracket K α = 0 := by
      rw [hsum, Finset.sum_congr rfl hf]
      refine RayCurve.sum_self_crossings_of_slit S (fun z hz => ?_) σ (fun z _ => ?_) A
      · exact (hS _).2 ⟨((hS z).1 hz).1.symm, ((hS z).1 hz).2.symm⟩
      · exact RayCurve.sign_planeDet_swap (planeVel α (Complex.arg z.1))
          (planeVel α (Complex.arg z.2))
    refine ⟨[], ?_, ?_, fun _ => by rw [hw, map_zero, hzero]⟩
    · rw [← hperiod 0, h1]
      exact (congrArg P.classOf (map_one e.symm.toMonoidHom)).symm
    · rw [hw, map_zero, hzero, sub_zero]
      exact zero_mem _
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
    obtain ⟨a1, a2⟩ := c.gap_subset_period hs
    obtain ⟨b1, b2⟩ := c.gap_subset_period ht
    have hexp : Circle.exp s ≠ Circle.exp t := fun e' => hst (by
      rw [← RayCurve.param_exp (c.gap_subset_period hs), e',
        RayCurve.param_exp (c.gap_subset_period ht)])
    have hcond : Circle.exp s ≠ Circle.exp t ∧ α (Circle.exp s) = α (Circle.exp t) :=
      ⟨hexp, Subtype.ext he⟩
    have arc1 : ∀ (a b : ℝ) (he : α (Circle.exp a) = α (Circle.exp b)),
        a ∈ Ico (c.time (-1)) (c.time (-1) + 2 * π) → b ∈ Ico (c.time (-1)) (c.time (-1) + 2 * π) →
        a ≠ b →
        interiorClass (Goldman.circleMapOfLoop (arcLoop α (Circle.exp a) (Circle.exp b) he)) =
          P.classOf (φ (R.hol X.path a (if a < b then b else b + 2 * π))) := by
      intro a b he ha hb hab
      refine harc a b _ he ?_ ?_
      · split_ifs
        · rfl
        · exact Circle.periodic_exp b
      · rcases hab.lt_or_gt with hlt | hlt
        · rw [if_pos hlt]; exact ⟨by linarith, by linarith [ha.1, hb.2]⟩
        · rw [if_neg hlt.not_gt]; exact ⟨by linarith [ha.2, hb.1], by linarith⟩
    simp only [f, dif_pos hcond, intersectionSign_eq_sign_planeDet]
    congr 1
    rw [arc1 s t hcond.2 ⟨a1, a2⟩ ⟨b1, b2⟩ hst, arc1 t s hcond.2.symm ⟨b1, b2⟩ ⟨a1, a2⟩ hst.symm]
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
  obtain ⟨N, hN, hrot⟩ := RayCurve.sum_self_crossings (X := X) c hsep hdet S hS' f Ψ A B hf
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
  refine ⟨c.word, hwc, ?_, fun hzero => ?_⟩
  · rw [hsum, hN, hgap, add_sub_add_left_eq_sub, ← sub_smul]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span (Or.inl ⟨_, rfl⟩)) (Submodule.subset_span (Or.inr ⟨_, rfl⟩)))
  · obtain ⟨ψ, hψ, hper⟩ := hzero.exists_isAngleOn
    have hM : M = 2 * N := (hrot ψ hψ hper).symm
    rw [hsum, hN, hgap, hM]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero]

end GoldmanTuraev

end
