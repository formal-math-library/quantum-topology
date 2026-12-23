import Canon.GaussDiagram.VirtualMoves
import Canon.Lemmas.Links3.Proofs.GaussDiagram.CarriedCrossings
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SmoothingRealisation

/-!
# Steps between times of a moving link and Reidemeister moves

The proof of Reidemeister's theorem describes what happens between two times of a moving link by
lists of the crossings (`Canon.CurveFamily.Step`): nothing, one more crossing that forms a loop, two
more that bound a bigon, or three strands that slide over a triangle. Officially these are the
virtual Reidemeister moves of Gauss diagrams (`GaussDiagramB.IsVirtualReidemeisterMove`). The two
agree for all Gauss diagrams of the projections at the two times. The steps may also carry marks of
the lower branches at the crossings; a step with marks is a step without marks
(`Published3.Links.MovingLinkSteps.step_of_marks`).

## Main results

* `Published3.Links.MovingLinkSteps.isLoopStep_agreement`: the first move.
* `Published3.Links.MovingLinkSteps.isBigonStep_agreement`: the second move.
* `Published3.Links.MovingLinkSteps.isTriangleStep_agreement`: the third move.
* `Published3.Links.MovingLinkSteps.step_agreement`: all steps.
-/

noncomputable section

open Set GaussDiagramB

namespace Published3.Links.MovingLinkSteps

variable {F : Canon.CurveFamily} {τ σ : ℝ} {hτ : τ ∈ Icc (0 : ℝ) 1} {hσ : σ ∈ Icc (0 : ℝ) 1}
  {G G' : GaussDiagramB F.numComponents} {K : Type*}

/-- **The first Reidemeister move.** -/
theorem isLoopStep_iff (hG : IsGaussDiagramOf (F.link hτ) G) (hG' : IsGaussDiagramOf (F.link hσ) G')
    (free : K) : F.IsLoopStep (fun _ => free) free hτ hσ ↔ VirtualEquiv.IsOmega1Move G' G := by
  constructor
  · rintro ⟨C, Q, P, b, hQ, hP, hc, -, hcomp, hgap⟩
    obtain ⟨e, r⟩ := exists_isReading hG hQ
    obtain ⟨e', r'⟩ := exists_isReading hG' hP
    let ι (a : Fin G'.arrows) : Fin G.arrows := e.symm (some (e' a))
    have hι : Function.Injective ι :=
      e.symm.injective.comp ((Option.some_injective C).comp e'.injective)
    refine ⟨e.symm none, ι, fun x => ?_, ?_, hι, fun i => ?_, fun a => ?_⟩
    · obtain ⟨o, rfl⟩ := e.symm.surjective x
      rcases o with _ | c
      · simp [ι]
      · exact iff_of_true ⟨e'.symm c, by simp [ι]⟩ (by simp)
    · have hnext : Canon.CurveFamily.IsNextVisit Q (none, b) (none, !b) := by
        refine ⟨hcomp, fun z hz hne => ?_⟩
        rcases z with ⟨_ | c, b'⟩
        · obtain rfl : b' = b := by
            cases b <;> cases b' <;> simp_all
          rw [Canon.circleGap_self]
          exact Canon.circleGap_lt_one fun ⟨k, hk⟩ => by
            simpa using hQ.eq_of_sameParam (none, !b') (none, b') ⟨hcomp, k, hk⟩
        · exact hgap (c, b') hz
      cases b
      · exact Or.inr ((next_eq_iff r).2 (by simpa [tail, head] using hnext))
      · exact Or.inl ((next_eq_iff r).2 (by simpa [tail, head] using hnext))
    · exact map_circle_of_carries r' r hc (hι.prodMap Function.injective_id) (fun x => by simp [ι])
        (fun y => by simp [Prod.ext_iff]) i
    · exact sign_eq_of_carries r' r hc (by simp [ι])
  · rintro ⟨a, ι, hι, hadj, hinj, hcirc, hsign⟩
    obtain ⟨P, Q, hP, hQ, -, r, hc⟩ := exists_carries hG' hG (hinj.prodMap Function.injective_id)
      hcirc hsign free
    have hg : Function.Bijective fun o : Option (Fin G'.arrows) => o.elim a ι := by
      refine ⟨fun o o' h => ?_, fun x => ?_⟩
      · rcases o with _ | c <;> rcases o' with _ | c'
        · rfl
        · exact absurd rfl ((hι a).1 ⟨c', h.symm⟩)
        · exact absurd rfl ((hι a).1 ⟨c, h⟩)
        · exact congrArg some (hinj h)
      · by_cases hx : x = a
        · exact ⟨none, hx.symm⟩
        · obtain ⟨c, hc⟩ := (hι x).2 hx
          exact ⟨some c, hc⟩
    obtain ⟨b, hb⟩ : ∃ b, Canon.CurveFamily.IsNextVisit Q (a, b) (a, !b) := by
      rcases hadj with h | h
      · exact ⟨true, (next_eq_iff r).1 h⟩
      · exact ⟨false, (next_eq_iff r).1 h⟩
    exact ⟨_, _, P, b, hQ.renumber (Equiv.ofBijective _ hg), hP,
      carries_comp hc (fun c => rfl) fun x => Prod.ext rfl (Bool.not_not _).symm, rfl, hb.1,
      fun y hy => hb.2 _ hy fun h => (hι a).1 ⟨y.1, (Prod.mk.inj h).1⟩ rfl⟩

/-- **The second Reidemeister move.** -/
theorem isBigonStep_iff (hG : IsGaussDiagramOf (F.link hτ) G)
    (hG' : IsGaussDiagramOf (F.link hσ) G') (free : K) :
    F.IsBigonStep (fun _ => free) free hτ hσ ↔ VirtualEquiv.IsOmega2Move G' G := by
  constructor
  · rintro ⟨C, Q, P, β, k, hQ, hP, hc, hsign, -, h₁, h₂⟩
    obtain ⟨e, r⟩ := exists_isReading hG hQ
    obtain ⟨e', r'⟩ := exists_isReading hG' hP
    let ι (a : Fin G'.arrows) : Fin G.arrows := e.symm (.inl (e' a))
    have hι : Function.Injective ι := e.symm.injective.comp (Sum.inl_injective.comp e'.injective)
    have hadj (b : Bool) : G.Adjacent (e.symm (.inr false), b) (e.symm (.inr true), b) := by
      unfold Adjacent
      rw [next_eq_iff r, next_eq_iff r]
      simp only [Equiv.apply_symm_apply]
      rcases Bool.eq_or_eq_not (!b) β with h | h <;> rw [h]
      · exact Or.inl h₁
      · cases k
        exacts [Or.inl h₂, Or.inr h₂]
    refine ⟨e.symm (.inr false), e.symm (.inr true), ι, by simp, fun x => ?_, ?_, hadj false,
      hadj true, hι, fun i => ?_, fun a => ?_⟩
    · obtain ⟨o, rfl⟩ := e.symm.surjective x
      rcases o with c | b
      · exact iff_of_true ⟨e'.symm c, by simp [ι]⟩ (by simp)
      · cases b <;> simp [ι]
    · have h₃ := sign_eq_one_iff r (e.symm (.inr false))
      have h₄ := sign_eq_one_iff r (e.symm (.inr true))
      rw [Equiv.apply_symm_apply] at h₃ h₄
      rw [← h₃, ← h₄] at hsign
      rcases Int.units_eq_one_or (G.sign (e.symm (.inr false))) with h | h <;>
        rcases Int.units_eq_one_or (G.sign (e.symm (.inr true))) with h' | h' <;>
        simp [h, h'] at hsign ⊢
    · exact map_circle_of_carries r' r hc (hι.prodMap Function.injective_id) (fun x => by simp [ι])
        (fun y => by simp [Prod.ext_iff]) i
    · exact sign_eq_of_carries r' r hc (by simp [ι])
  · rintro ⟨a, b, ι, hab, hι, hs, ht, hh, hinj, hcirc, hsign⟩
    obtain ⟨P, Q, hP, hQ, -, r, hc⟩ := exists_carries hG' hG (hinj.prodMap Function.injective_id)
      hcirc hsign free
    have key (a b : Fin G.arrows) (hab : a ≠ b) (hι : ∀ x, (∃ y, ι y = x) ↔ x ≠ a ∧ x ≠ b)
        (hs : G.sign a * G.sign b = -1) (ht : G.next (tail a) = tail b)
        (hh : G.Adjacent (head a) (head b)) : F.IsBigonStep (fun _ => free) free hτ hσ := by
      let g : Fin G'.arrows ⊕ Bool → Fin G.arrows := Sum.elim ι fun j => if j then b else a
      have hg : Function.Bijective g := by
        refine ⟨hinj.sumElim (fun j j' h => ?_) fun c j h => ?_, fun x => ?_⟩
        · cases j <;> cases j' <;> simp_all
        · cases j
          exacts [((hι _).1 ⟨c, h⟩).1 rfl, ((hι _).1 ⟨c, h⟩).2 rfl]
        · by_cases hx : x ≠ a ∧ x ≠ b
          · obtain ⟨c, hc⟩ := (hι x).2 hx
            exact ⟨.inl c, hc⟩
          · by_cases ha : x = a
            · exact ⟨.inr false, ha.symm⟩
            · exact ⟨.inr true, (not_not.1 fun hb => hx ⟨ha, Ne.symm hb⟩)⟩
      obtain ⟨k, hk⟩ : ∃ k, Canon.CurveFamily.IsNextVisit Q (g (.inr k), false)
          (g (.inr !k), false) := by
        rcases hh with h | h
        · exact ⟨false, (next_eq_iff r).1 h⟩
        · exact ⟨true, (next_eq_iff r).1 h⟩
      refine ⟨_, _, P, true, k, hQ.renumber (Equiv.ofBijective g hg), hP,
        carries_comp hc (fun c => rfl) fun x => Prod.ext rfl (Bool.not_not _).symm, ?_,
        fun _ => rfl, isNextVisit_comp hg.1 ((next_eq_iff r).1 ht), isNextVisit_comp hg.1 hk⟩
      intro h
      have h' := (sign_eq_one_iff r a).trans (h.trans (sign_eq_one_iff r b).symm)
      rcases Int.units_eq_one_or (G.sign a) with h1 | h1 <;>
        rcases Int.units_eq_one_or (G.sign b) with h2 | h2 <;> simp [h1, h2] at h' hs
    rcases ht with h | h
    · exact key a b hab hι hs h hh
    · exact key b a hab.symm (fun x => (hι x).trans and_comm) (by rw [mul_comm, hs]) h hh.symm

/-- A truth value as a sign. -/
def signOf (b : Bool) : ℤˣ := if b then 1 else -1

/-- Two ends are neighbours in the order given by a truth value. -/
theorem follows_signOf {n : ℕ} {D : GaussDiagramB n} {t : Bool} {x y : Fin D.arrows × Bool} :
    D.Follows (signOf t) x y ↔ if t then D.next x = y else D.next y = x := by
  cases t <;> simp [Follows, signOf]

/-- The order of the visits on the three strands of a triangle in the two conventions. -/
theorem triangle_orders : ∀ T M B p₁ p₂ p₃ : Bool,
    (M = ((T == p₂) == p₃) ∧ B = (T == (p₁ == p₃))) ↔
      (signOf B * signOf p₁ * signOf p₃ = signOf T ∧
        signOf B * signOf p₁ * signOf p₂ = signOf M) := by
  decide

/-- The exchange of the ends of the arrows of a triangle is the exchange of the visits of its
crossings. -/
theorem triangleVisits_apply {m : ℕ} {C : Type*} [DecidableEq C] (e : Fin m ≃ C) (a b c : Fin m)
    (x : Fin m × Bool) : Canon.LinkDiagram.triangleVisits (e a) (e b) (e c) (e x.1, !x.2) =
      (e (triangleSwap a b c x).1, !(triangleSwap a b c x).2) := by
  let E : Fin m × Bool ≃ C × Bool := e.prodCongr Equiv.boolNot
  change _ = E (Equiv.swap (tail a) (tail b) (Equiv.swap (head a) (tail c)
    (Equiv.swap (head b) (head c) x)))
  rw [E.injective.map_swap, E.injective.map_swap, E.injective.map_swap]
  rfl

/-- **The third Reidemeister move.** -/
theorem isTriangleStep_iff (hG : IsGaussDiagramOf (F.link hτ) G)
    (hG' : IsGaussDiagramOf (F.link hσ) G') (free : K) :
    F.IsTriangleStep (fun _ => free) free hτ hσ ↔ VirtualEquiv.IsOmega3Move G G' := by
  constructor
  · rintro ⟨C, _, P, P', c₁, c₂, c₃, hP, hP', hc, ⟨h₁₂, h₂₃, h₁₃⟩, hcomp, hnext, hM, hB, -⟩
    obtain ⟨e, r⟩ := exists_isReading hG hP
    obtain ⟨e', r'⟩ := exists_isReading hG' hP'
    obtain ⟨a, rfl⟩ := e.surjective c₁
    obtain ⟨b, rfl⟩ := e.surjective c₂
    obtain ⟨c, rfl⟩ := e.surjective c₃
    have hsign (a : Fin G.arrows) :
        G.sign a = signOf (decide (0 < F.cross τ (P (e a, true)) (P (e a, false)))) := by
      have := sign_eq_one_iff r a
      rcases Int.units_eq_one_or (G.sign a) with h | h <;> simp_all [signOf]
    obtain ⟨h₁, h₂⟩ := (triangle_orders _ _ _ _ _ _).1 ⟨hM, hB⟩
    rw [← hsign, ← hsign] at h₁ h₂
    have hv := Canon.LinkDiagram.triangleVisits_apply h₁₂ h₂₃ h₁₃
    have hfollows (x y : Fin G.arrows × Bool) (hne : x ≠ y)
        (hx : Canon.LinkDiagram.triangleVisits (e a) (e b) (e c) (e x.1, !x.2) = (e y.1, !y.2))
        (hy : Canon.LinkDiagram.triangleVisits (e a) (e b) (e c) (e y.1, !y.2) = (e x.1, !x.2)) :
        G.Follows (signOf (decide ((P (e x.1, !x.2)).2 < (P (e y.1, !y.2)).2))) x y := by
      have hne' : (e x.1, !x.2) ≠ (e y.1, !y.2) := fun h =>
        hne (Prod.ext (e.injective (Prod.mk.inj h).1) (Bool.not_inj (Prod.mk.inj h).2))
      rw [follows_signOf, next_eq_iff r, next_eq_iff r]
      split_ifs with h
      · rw [← hx]
        exact hnext _ (hx ▸ hne'.symm) (hx ▸ of_decide_eq_true h)
      · rw [← hy]
        refine hnext _ (hy ▸ hne') (hy ▸ lt_of_le_of_ne (not_lt.1 fun h' => h (decide_eq_true h'))
          fun h' => hne' (hP.eq_of_sameParam _ _ ⟨?_, 0, by simpa using h'⟩))
        exact ((hcomp _).symm.trans (hx ▸ hc.comp (e x.1, !x.2))).symm
    refine ⟨a, b, c, signOf (decide ((P (e b, false)).2 < (P (e c, false)).2)), e.trans e'.symm,
      fun h => h₁₂ (congrArg e h), fun h => h₁₃ (congrArg e h), fun h => h₂₃ (congrArg e h),
      h₁ ▸ ?_, h₂ ▸ ?_, ?_, fun i => ?_, fun x => ?_⟩
    · exact hfollows (tail a) (tail b) (fun h => h₁₂ (congrArg e (Prod.mk.inj h).1)) hv.1 hv.2.1
    · exact hfollows (head a) (tail c) (by simp [head, tail]) hv.2.2.1 hv.2.2.2.1
    · exact hfollows (head b) (head c) (fun h => h₂₃ (congrArg e (Prod.mk.inj h).1)) hv.2.2.2.2.1
        hv.2.2.2.2.2.1
    · refine ((map_circle_of_carries r r' hc (p := fun _ => true) ?_ (fun x => ?_) ?_ i).trans
        (filterCycle_true _)).symm
      · exact ((e.trans e'.symm).injective.prodMap Function.injective_id).comp
          (triangleSwap a b c).injective
      · simpa using (triangleVisits_apply e a b c x).symm
      · exact fun y => iff_of_true rfl (((e.trans e'.symm).surjective.prodMap
          Function.surjective_id).comp (triangleSwap a b c).surjective y)
    · exact (sign_eq_of_carries r r' hc (by simp)).symm
  · rintro ⟨a, b, c, o, s, hab, hac, hbc, hT, hM, hB, hcirc, hs⟩
    obtain ⟨P, Q, hP, hQ, r, -, hc⟩ := exists_carries hG hG' (p := fun _ => true) (j := s)
      ((s.injective.prodMap Function.injective_id).comp (triangleSwap a b c).injective)
      (fun i => ((filterCycle_true _).trans (hcirc i)).symm) (fun a => (hs a).symm) free
    have hunit (u : ℤˣ) : ∃ t, signOf t = u := by
      rcases Int.units_eq_one_or u with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨B, rfl⟩ := hunit o
    obtain ⟨p₁, hp₁⟩ := hunit (G.sign a)
    obtain ⟨p₂, hp₂⟩ := hunit (G.sign b)
    obtain ⟨p₃, hp₃⟩ := hunit (G.sign c)
    obtain ⟨T, hT'⟩ := hunit (signOf B * G.sign a * G.sign c)
    obtain ⟨M, hM'⟩ := hunit (signOf B * G.sign a * G.sign b)
    rw [← hT', follows_signOf, next_eq_iff r, next_eq_iff r] at hT
    rw [← hM', follows_signOf, next_eq_iff r, next_eq_iff r] at hM
    rw [follows_signOf, next_eq_iff r, next_eq_iff r] at hB
    obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := Canon.LinkDiagram.triangleVisits_apply hab hbc hac
    have hφ (x : Fin G.arrows × Bool) : Canon.LinkDiagram.triangleVisits a b c
        (Canon.LinkDiagram.triangleVisits a b c x) = x := by
      obtain ⟨d, β⟩ := x
      by_cases hx : d = a ∨ d = b ∨ d = c
      · rcases hx with rfl | rfl | rfl <;> cases β <;> simp only [r₁, r₂, r₃, r₄, r₅, r₆]
      · simp only [not_or] at hx
        have h := r₇ (d, β) hx.1 hx.2.1 hx.2.2
        rw [h, h]
    let first (x : Fin G.arrows × Bool) : Prop := x = (if T then (a, true) else (b, true)) ∨
      x = (if M then (a, false) else (c, true)) ∨ x = (if B then (b, false) else (c, false))
    have h1 (x : Fin G.arrows × Bool) (hx : first x) :
        Canon.LinkDiagram.triangleVisits a b c x ≠ x ∧
          ¬ first (Canon.LinkDiagram.triangleVisits a b c x) ∧
          Canon.CurveFamily.IsNextVisit P x (Canon.LinkDiagram.triangleVisits a b c x) := by
      rw [← and_assoc]
      constructor
      · rcases hx with rfl | rfl | rfl <;> cases T <;> cases M <;> cases B <;>
          simp [r₁, r₂, r₃, r₄, r₅, r₆, first, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
      · rcases hx with rfl | rfl | rfl
        · cases T
          exacts [r₂ ▸ hT, r₁ ▸ hT]
        · cases M
          exacts [r₄ ▸ hM, r₃ ▸ hM]
        · cases B
          exacts [r₆ ▸ hB, r₅ ▸ hB]
    have h2 (x : Fin G.arrows × Bool) (hx : Canon.LinkDiagram.triangleVisits a b c x ≠ x) :
        first x ∨ first (Canon.LinkDiagram.triangleVisits a b c x) := by
      obtain ⟨d, β⟩ := x
      by_cases hd : d = a ∨ d = b ∨ d = c
      · rcases hd with rfl | rfl | rfl <;> cases β <;> cases T <;> cases M <;> cases B <;>
          simp [r₁, r₂, r₃, r₄, r₅, r₆, first]
      · simp only [not_or] at hd
        exact absurd (r₇ (d, β) hd.1 hd.2.1 hd.2.2) hx
    have hren (x : Fin G.arrows × Bool) : Prod.map s id (Canon.LinkDiagram.triangleVisits a b c x) =
        (((Prod.map s id ∘ triangleSwap a b c) (x.1, !x.2)).1,
          !((Prod.map s id ∘ triangleSwap a b c) (x.1, !x.2)).2) := by
      have := triangleVisits_apply (Equiv.refl _) a b c (x.1, !x.2)
      simp only [Equiv.refl_apply, Bool.not_not] at this
      rw [this]
      rfl
    obtain ⟨P', Q', hP', hQ', hc', hPP', hcomp, hfirst⟩ := exists_ordered hP (hQ.renumber s) hφ
      (carries_comp hc (g := s) (j' := id) (fun _ => rfl) hren) first h1 h2
    have eT : decide ((P' (a, true)).2 < (P' (b, true)).2) = T := by
      have := hfirst (a, true) (by simp [r₁, hab.symm])
      rw [r₁] at this
      cases T <;> cases M <;> cases B <;> simp [this, first, hab, hac]
    have eM : decide ((P' (a, false)).2 < (P' (c, true)).2) = M := by
      have := hfirst (a, false) (by simp [r₃])
      rw [r₃] at this
      cases T <;> cases M <;> cases B <;> simp [this, first, hab, hac]
    have eB : decide ((P' (b, false)).2 < (P' (c, false)).2) = B := by
      have := hfirst (b, false) (by simp [r₅, hbc.symm])
      rw [r₅] at this
      cases T <;> cases M <;> cases B <;> simp [this, first, hab.symm, hbc]
    have hsign (d : Fin G.arrows) (p : Bool) (hp : signOf p = G.sign d) :
        decide (0 < F.cross τ (P' (d, true)) (P' (d, false))) = p := by
      have := sign_eq_one_iff (r.of_sameParam (e' := Equiv.refl _) hPP') d
      rw [← hp] at this
      refine Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (this.symm.trans ?_))
      cases p <;> simp [signOf]
    obtain ⟨e₁, e₂⟩ := (triangle_orders T M B p₁ p₂ p₃).2
      ⟨by rw [hp₁, hp₃, hT'], by rw [hp₁, hp₂, hM']⟩
    refine ⟨_, inferInstance, P', Q', a, b, c, hP', hQ', hc', ⟨hab, hbc, hac⟩, hcomp,
      fun x hx hlt => isNextVisit_of_sameParam hPP' (h1 x ((hfirst x hx).1 hlt)).2.2, ?_, ?_,
      rfl, rfl, rfl⟩
    · rw [eM, eT, hsign b p₂ hp₂, hsign c p₃ hp₃, e₁]
    · rw [eB, eT, hsign a p₁ hp₁, hsign c p₃ hp₃, e₂]

/-- The crossings of the two times are the same exactly when the Gauss diagrams differ by the
numbering of the arrows. -/
theorem isSameStep_iff (hG : IsGaussDiagramOf (F.link hτ) G) (hG' : IsGaussDiagramOf (F.link hσ) G')
    (free : K) : F.IsSameStep (fun _ => free) hτ hσ ↔ ∃ s : Fin G.arrows ≃ Fin G'.arrows,
      (∀ i, G'.circle i = (G.circle i).map (Prod.map s id)) ∧ ∀ a, G'.sign (s a) = G.sign a := by
  constructor
  · rintro ⟨C, P, Q, hP, hQ, hc⟩
    obtain ⟨e, r⟩ := exists_isReading hG hP
    obtain ⟨e', r'⟩ := exists_isReading hG' hQ
    refine ⟨e.trans e'.symm, fun i => ?_, fun a => (sign_eq_of_carries r r' hc (by simp)).symm⟩
    exact ((map_circle_of_carries r r' hc (p := fun _ => true)
      ((e.trans e'.symm).injective.prodMap Function.injective_id) (fun x => by simp)
      (fun y => iff_of_true rfl ((e.trans e'.symm).surjective.prodMap Function.surjective_id y))
      i).trans (filterCycle_true _)).symm
  · rintro ⟨s, hcirc, hs⟩
    obtain ⟨P, Q, hP, hQ, -, -, hc⟩ := exists_carries hG hG' (p := fun _ => true) (j := s)
      (s.injective.prodMap Function.injective_id)
      (fun i => ((filterCycle_true _).trans (hcirc i)).symm) (fun a => (hs a).symm) free
    exact ⟨_, P, _, hP, hQ.renumber s, carries_comp hc (g := s) (j' := id) (fun _ => rfl)
      fun x => Prod.ext rfl (Bool.not_not _).symm⟩

/-- The third move can be undone by a third move. -/
theorem isOmega3Move_symm {n : ℕ} {A B : GaussDiagramB n} (h : VirtualEquiv.IsOmega3Move A B) :
    VirtualEquiv.IsOmega3Move B A := by
  obtain ⟨a, b, c, o, s, hab, hac, hbc, hT, hM, hB, hcirc, hs⟩ := h
  let E : Fin A.arrows × Bool ≃ Fin B.arrows × Bool := s.prodCongr (Equiv.refl Bool)
  have hf : Function.Injective (E ∘ triangleSwap a b c) :=
    E.injective.comp (triangleSwap a b c).injective
  have hnext (x : Fin A.arrows × Bool) : B.next (E (triangleSwap a b c x)) =
      E (triangleSwap a b c (A.next x)) := by
    obtain ⟨i, hi⟩ := A.mem_iff x
    obtain ⟨m, hm⟩ := exists_list_eq_cycle (B.circle i)
    have hx : x ∈ A.circle i := (hi i).2 rfl
    have hnd : m.Nodup := by
      have := B.nodup i
      rwa [hm] at this
    have hmem : E (triangleSwap a b c x) ∈ m :=
      Cycle.mem_coe_iff.1 (hm ▸ hcirc i ▸ Cycle.mem_map.2 ⟨x, hx, rfl⟩)
    exact (B.next_apply_eq_formPerm hm hnd hmem).trans
      (A.map_next_eq_formPerm _ hf ((hcirc i).symm.trans hm) hx).symm
  have hfollows {u : ℤˣ} {x y : Fin A.arrows × Bool} (h : A.Follows u x y) :
      B.Follows (-u) (E (triangleSwap a b c y)) (E (triangleSwap a b c x)) := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, h ▸ hnext x⟩
    · exact Or.inl ⟨rfl, h ▸ hnext y⟩
  have hT' := hfollows hT
  have hM' := hfollows hM
  have hB' := hfollows hB
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩ : triangleSwap a b c (tail a) = tail b ∧
      triangleSwap a b c (tail b) = tail a ∧ triangleSwap a b c (head a) = tail c ∧
      triangleSwap a b c (tail c) = head a ∧ triangleSwap a b c (head b) = head c ∧
      triangleSwap a b c (head c) = head b := by
    simp [triangleSwap, tail, head, Equiv.swap_apply_def, hab, hac, hbc, hab.symm, hac.symm,
      hbc.symm]
  rw [v₁, v₂] at hT'
  rw [v₃, v₄] at hM'
  rw [v₅, v₆] at hB'
  have hE (x : Fin A.arrows × Bool) : triangleSwap (s a) (s b) (s c) (E x) =
      E (triangleSwap a b c x) := by
    simp only [triangleSwap, Equiv.Perm.mul_apply, E.injective.map_swap]
    rfl
  refine ⟨s a, s b, s c, -o, s.symm, s.injective.ne hab, s.injective.ne hac, s.injective.ne hbc,
    ?_, ?_, ?_, fun i => ?_, fun x => ?_⟩
  · rw [hs, hs, neg_mul, neg_mul]
    exact hT'
  · rw [hs, hs, neg_mul, neg_mul]
    exact hM'
  · exact hB'
  · obtain ⟨l, hl⟩ := exists_list_eq_cycle (A.circle i)
    rw [hcirc i, hl, Cycle.map_coe, Cycle.map_coe, List.map_map]
    refine congrArg _ ((List.map_id l).symm.trans (congrArg (List.map · l) (funext fun x => ?_)))
    exact ((congrArg (Prod.map s.symm id) ((hE _).trans (congrArg E
      (triangleSwap_triangleSwap hab hac hbc x)))).trans (E.symm_apply_apply x)).symm
  · rw [← hs, Equiv.apply_symm_apply]

/-- The moves that do not add arrows, by the numbers of arrows. -/
theorem isVirtualReidemeisterMove_and_le_iff {n : ℕ} {A B : GaussDiagramB n} :
    A.IsVirtualReidemeisterMove B ∧ B.arrows ≤ A.arrows ↔ VirtualEquiv.IsOmega1Move B A ∨
      VirtualEquiv.IsOmega2Move B A ∨ VirtualEquiv.IsOmega3Move A B := by
  constructor
  · rintro ⟨(h | h | h) | h | h | h, hle⟩
    · have := arrows_eq_of_isOmega1Move h
      omega
    · have := arrows_eq_of_isOmega2Move h
      omega
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (isOmega3Move_symm h))
  · rintro (h | h | h)
    · exact ⟨Or.inr (Or.inl h), (arrows_eq_of_isOmega1Move h).symm ▸ Nat.le_add_right _ _⟩
    · exact ⟨Or.inr (Or.inr (Or.inl h)),
        (arrows_eq_of_isOmega2Move h).symm ▸ Nat.le_add_right _ _⟩
    · exact ⟨Or.inl (Or.inr (Or.inr h)), (arrows_eq_of_isOmega3Move h).le⟩

/-- **The first Reidemeister move.** Without marks, the crossings of the time `τ` are those of `σ`
and one more that forms a loop exactly when the Gauss diagrams of the two projections differ by a
virtual Reidemeister move that takes away one arrow. -/
theorem isLoopStep_agreement (hG : IsGaussDiagramOf (F.link hτ) G)
    (hG' : IsGaussDiagramOf (F.link hσ) G') (free : K) :
    F.IsLoopStep (fun _ => free) free hτ hσ ↔
      G.IsVirtualReidemeisterMove G' ∧ G.arrows = G'.arrows + 1 := by
  rw [isLoopStep_iff hG hG' free]
  refine ⟨fun h => ⟨Or.inr (Or.inl h), arrows_eq_of_isOmega1Move h⟩, fun ⟨h, hn⟩ => ?_⟩
  rcases isVirtualReidemeisterMove_and_le_iff.1 ⟨h, by omega⟩ with h | h | h
  · exact h
  · have := arrows_eq_of_isOmega2Move h
    omega
  · have := arrows_eq_of_isOmega3Move h
    omega

/-- **The second Reidemeister move.** Without marks, the crossings of the time `τ` are those of `σ`
and two more that bound a bigon exactly when the Gauss diagrams of the two projections differ by a
virtual Reidemeister move that takes away two arrows. -/
theorem isBigonStep_agreement (hG : IsGaussDiagramOf (F.link hτ) G)
    (hG' : IsGaussDiagramOf (F.link hσ) G') (free : K) :
    F.IsBigonStep (fun _ => free) free hτ hσ ↔
      G.IsVirtualReidemeisterMove G' ∧ G.arrows = G'.arrows + 2 := by
  rw [isBigonStep_iff hG hG' free]
  refine ⟨fun h => ⟨Or.inr (Or.inr (Or.inl h)), arrows_eq_of_isOmega2Move h⟩, fun ⟨h, hn⟩ => ?_⟩
  rcases isVirtualReidemeisterMove_and_le_iff.1 ⟨h, by omega⟩ with h | h | h
  · have := arrows_eq_of_isOmega1Move h
    omega
  · exact h
  · have := arrows_eq_of_isOmega3Move h
    omega

/-- **The third Reidemeister move.** Without marks, the visits on the three sides of a triangle
change places between the two times exactly when the Gauss diagrams of the two projections differ by
a virtual Reidemeister move that keeps the number of arrows. -/
theorem isTriangleStep_agreement (hG : IsGaussDiagramOf (F.link hτ) G)
    (hG' : IsGaussDiagramOf (F.link hσ) G') (free : K) :
    F.IsTriangleStep (fun _ => free) free hτ hσ ↔
      G.IsVirtualReidemeisterMove G' ∧ G.arrows = G'.arrows := by
  rw [isTriangleStep_iff hG hG' free]
  refine ⟨fun h => ⟨Or.inl (Or.inr (Or.inr h)), (arrows_eq_of_isOmega3Move h).symm⟩,
    fun ⟨h, hn⟩ => ?_⟩
  rcases isVirtualReidemeisterMove_and_le_iff.1 ⟨h, by omega⟩ with h | h | h
  · have := arrows_eq_of_isOmega1Move h
    omega
  · have := arrows_eq_of_isOmega2Move h
    omega
  · exact h

/-- **Steps.** Without marks, there is a step from the time `τ` to the time `σ` exactly when the
Gauss diagrams of the two projections agree up to the numbering of the arrows or differ by a virtual
Reidemeister move that does not add arrows. -/
theorem step_agreement (hG : IsGaussDiagramOf (F.link hτ) G)
    (hG' : IsGaussDiagramOf (F.link hσ) G') (free : K) : F.Step (fun _ => free) free τ σ ↔
      (∃ s : Fin G.arrows ≃ Fin G'.arrows, (∀ i, G'.circle i = (G.circle i).map (Prod.map s id)) ∧
        ∀ a, G'.sign (s a) = G.sign a) ∨ G.IsVirtualReidemeisterMove G' ∧ G'.arrows ≤ G.arrows := by
  rw [isVirtualReidemeisterMove_and_le_iff, ← isSameStep_iff hG hG' free,
    ← isLoopStep_iff hG hG' free, ← isBigonStep_iff hG hG' free, ← isTriangleStep_iff hG hG' free]
  exact ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨hτ, hσ, hG.isGeneric, hG'.isGeneric, h⟩⟩

/-- A step that carries marks is a step without marks. -/
theorem step_of_marks {μ : Fin F.numComponents × ℝ → K} {free : K} (h : F.Step μ free τ σ) :
    F.Step (fun _ => free) free τ σ := by
  have key {C C' : Type} {α β : ℝ} {P : C × Bool → Fin F.numComponents × ℝ}
      {Q : C' × Bool → Fin F.numComponents × ℝ} {j : C → C'} {φ : C × Bool → C' × Bool}
      (hc : F.Carries μ α β P Q j φ) : F.Carries (fun _ => free) α β P Q j φ :=
    ⟨hc.comp, hc.sign, fun _ => rfl, hc.floor⟩
  obtain ⟨hτ, hσ, h₁, h₂, ⟨C, P, Q, h⟩ | ⟨C, Q, P, b, h⟩ | ⟨C, Q, P, β, k, h⟩ |
    ⟨C, _, P, P', c₁, c₂, c₃, h⟩⟩ := h
  · exact ⟨hτ, hσ, h₁, h₂, Or.inl ⟨C, P, Q, h.1, h.2.1, key h.2.2⟩⟩
  · exact ⟨hτ, hσ, h₁, h₂, Or.inr (Or.inl ⟨C, Q, P, b, h.1, h.2.1, key h.2.2.1, rfl, h.2.2.2.2⟩)⟩
  · exact ⟨hτ, hσ, h₁, h₂, Or.inr (Or.inr (Or.inl ⟨C, Q, P, β, k, h.1, h.2.1, key h.2.2.1,
      h.2.2.2.1, fun _ => rfl, h.2.2.2.2.2⟩))⟩
  · exact ⟨hτ, hσ, h₁, h₂, Or.inr (Or.inr (Or.inr ⟨C, _, P, P', c₁, c₂, c₃, h.1, h.2.1,
      key h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      rfl, rfl, rfl⟩))⟩

end Published3.Links.MovingLinkSteps

end
