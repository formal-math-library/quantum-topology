/-
Agreement of normal forms on one outside, and its dependence on the over strands outside.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Rising
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Visit

/-!
# Agreement of normal forms on one outside

Whether the normal forms with one pairing agree on an outside depends on the over strands outside
only up to outsides with fewer crossings.  For numbers of the exits in the order of the visits
they agree after a change of these over strands.  They agree for given numbers as soon as the
normal forms with one falling arc agree, and these agree if the rising ones agree.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.NormalAgree`: normal forms with one pairing agree on an outside.

## Main statements

* `LinkPoly.Mutation.MarkedCode.agreeAt_setOver_right`: changes of over strands outside.
* `LinkPoly.Mutation.MarkedCode.exists_normalAgree_visit`: agreement for the order of the visits.
* `LinkPoly.Mutation.MarkedCode.NormalAgree.agreeAt_falling`,
  `LinkPoly.Mutation.MarkedCode.normalAgree_of_falling`: rising and falling normal forms.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking)

namespace MarkedCode

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R} {N : ℕ} [NeZero N] {T T' U : MarkedCode N}

/-- **Changes of over strands outside keep agreement**, up to outsides with fewer crossings. -/
theorem agreeAt_setOver_right (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    {o o' : U.code.Crossing → Bool}
    (hsm : ∀ (o'' : U.code.Crossing → Bool) c (hc : U.OnSide false c),
      AgreeAt a z δ ((U.setOver false o'').smoothAt c hc.1) T T')
    (h : AgreeAt a z δ (U.setOver false o') T T') : AgreeAt a z δ (U.setOver false o) T T' := by
  classical
  induction hn : (Finset.univ.filter fun c => U.OnSide false c ∧ o c ≠ o' c).card
    generalizing o with
  | zero =>
    rwa [setOver_congr (o := o) (o' := o') fun c hc => by
      by_contra hne
      exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hn) c (by simp [hc, hne])]
  | succ n ih =>
    obtain ⟨c, hcm⟩ := Finset.card_pos.1 (by omega : 0 <
      (Finset.univ.filter fun c => U.OnSide false c ∧ o c ≠ o' c).card)
    have hc := (Finset.mem_filter.1 hcm).2
    have hn' : (Finset.univ.filter fun x => U.OnSide false x ∧
        Function.update o c (!o c) x ≠ o' x).card = n := by
      have : (Finset.univ.filter fun x => U.OnSide false x ∧
          Function.update o c (!o c) x ≠ o' x) =
          (Finset.univ.filter fun c => U.OnSide false c ∧ o c ≠ o' c).erase c := by
        ext x
        by_cases hx : x = c
        · subst hx
          simp [hc.2, Bool.eq_not_iff]
        · simp [hx]
      rw [this, Finset.card_erase_of_mem hcm, hn]
      rfl
    have h₁ := ih (o := Function.update o c (!o c)) hn'
    have h₂ := hsm o c hc.1
    unfold AgreeAt at h₁ h₂ ⊢
    rw [value_setOver_update_right hδ T o hc.1, value_setOver_update_right hδ T' o hc.1]
    linear_combination
      coeffSwitch a ((U.setOver false o).code.sign (U.setOver false o).ori c) * h₁ +
      coeffSmooth a z ((U.setOver false o).code.sign (U.setOver false o).ori c) * h₂

/-- The rising normal forms with one pairing and at most `n` crossings agree on `U`. -/
def NormalAgree (a : Rˣ) (z δ : R) (n : ℕ) (dir : ZMod N → Bool) (σ : ZMod N → ZMod N)
    (κ : ZMod N → ℕ) (U : MarkedCode N) : Prop :=
  ∀ (T T' : MarkedCode N) (f : T.code.Dart → ℕ) (f' : T'.code.Dart → ℕ),
    T.code.numCrossings ≤ n → T'.code.numCrossings ≤ n → T.HasPairing dir σ →
    T'.HasPairing dir σ → IsStacking T.code f → IsStacking T'.code f' →
    AgreeAt a z δ U (T.normalCode κ (fun _ => false) f) (T'.normalCode κ (fun _ => false) f')

variable {n : ℕ} {dir : ZMod N → Bool} {σ : ZMod N → ZMod N} {κ κ' : ZMod N → ℕ}

/-- Agreement of normal forms depends on the order of the numbers alone. -/
theorem NormalAgree.congr
    (hord : ∀ q q', dir q = false → dir q' = false → (κ q < κ q' ↔ κ' q < κ' q'))
    (h : NormalAgree a z δ n dir σ κ U) : NormalAgree a z δ n dir σ κ' U := by
  intro T T' f f' hT hT' hp hp' hf hf'
  have key := h T T' f f' hT hT' hp hp' hf hf'
  rwa [normalCode_congr (T := T) (fun q q' hq hq' =>
      hord q q' ((hp.dir_eq q).symm.trans hq) ((hp.dir_eq q').symm.trans hq')),
    normalCode_congr (T := T') (fun q q' hq hq' =>
      hord q q' ((hp'.dir_eq q).symm.trans hq) ((hp'.dir_eq q').symm.trans hq'))] at key

/-- **Agreement for the order of the visits**, if all smoothings outside have agreement. -/
theorem exists_normalAgree_visit (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {T₀ : MarkedCode N}
    (hT₀ : T₀.HasPairing dir σ) (h : T₀.Matches U)
    (hsm : ∀ (o : U.code.Crossing → Bool) c (hc : U.OnSide false c) (κ : ZMod N → ℕ),
      (∀ q q', dir q = false → dir q' = false → κ q = κ q' → q = q') →
      NormalAgree a z δ n dir σ κ ((U.setOver false o).smoothAt c hc.1)) :
    ∃ μ : ZMod N → ℕ, (∀ q q', dir q = false → dir q' = false → μ q = μ q' → q = q') ∧
      NormalAgree a z δ n dir σ μ U := by
  obtain ⟨f', hf'⟩ := KauffmanDescent.exists_isStacking U.flip.code
  obtain ⟨μ, hμ, hstack⟩ := exists_isStacked_visit h hf'
  have hinj : ∀ q q', dir q = false → dir q' = false → μ q = μ q' → q = q' :=
    fun q q' hq hq' => hμ q q' ((hT₀.dir_eq q).trans hq) ((hT₀.dir_eq q').trans hq')
  refine ⟨μ, hinj, fun T T' f g hT hT' hp hp' hf hg => ?_⟩
  have hs := fun (X : MarkedCode N) (hX : X.HasPairing dir σ) =>
    hstack X (fun p => (hX.dir_eq p).trans (hT₀.dir_eq p).symm)
      fun p => (hX.exit_eq p).trans (hT₀.exit_eq p).symm
  have hpair : ∀ p, (T.normalCode μ (fun _ => false) f).exitPoint
      ((T.normalCode μ (fun _ => false) f).mark p, 0) =
      (T'.normalCode μ (fun _ => false) g).exitPoint
        ((T'.normalCode μ (fun _ => false) g).mark p, 0) := by
    intro p
    rw [exitPoint_setOver, exitPoint_setOver]
    exact (hp.exit_eq p).trans (hp'.exit_eq p).symm
  have base : AgreeAt a z δ (U.setOver false (U.outerOver μ f'))
      (T.normalCode μ (fun _ => false) f) (T'.normalCode μ (fun _ => false) g) :=
    IsStacked.value_mul_pow (T := T.normalCode μ (fun _ => false) f)
      (T' := T'.normalCode μ (fun _ => false) g) hδ (hs T hp f hf) (hs T' hp' g hg) hpair
  have key := agreeAt_setOver_right (o := U.code.oddOver) hδ
    (fun o c hc => hsm o c hc μ hinj T T' f g hT hT' hp hp' hf hg) base
  rwa [U.setOver_self fun _ _ => rfl] at key

/-- **Falling normal forms agree if rising ones do.** -/
theorem NormalAgree.agreeAt_falling [IsDomain R] (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0)
    (hn : SmallAgree N a z δ n)
    (hκ : ∀ q q', dir q = false → dir q' = false → κ q = κ q' → q = q')
    (h : NormalAgree a z δ n dir σ κ U) {φ : ZMod N → Bool} {f : T.code.Dart → ℕ}
    (hT : T.code.numCrossings ≤ n) (hp : T.HasPairing dir σ) (hf : IsStacking T.code f) :
    AgreeAt a z δ U (T.normalCode κ φ f) (T.normalCode κ (fun _ => false) f) := by
  have hκT : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q' :=
    fun q q' hq hq' => hκ q q' ((hp.dir_eq q).symm.trans hq) ((hp.dir_eq q').symm.trans hq')
  exact IsShaped.agreeAt_normalCode hδ hδ0 (isShaped_normalCode (φ := φ) hκT hf) hn hT
    fun X hX hXp fX hfX => h X T fX f (by omega) hT
      ⟨fun p => (hXp.dir_eq p).trans (hp.dir_eq p),
        fun p => (hXp.exit_eq p).trans (hp.exit_eq p)⟩ hp hfX hf

/-- **Rising normal forms agree if falling ones do.** -/
theorem normalAgree_of_falling [IsDomain R] (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0)
    (hn : SmallAgree N a z δ n)
    (hκ : ∀ q q', dir q = false → dir q' = false → κ q = κ q' → q = q') {φ : ZMod N → Bool}
    (h : ∀ (T T' : MarkedCode N) (f : T.code.Dart → ℕ) (f' : T'.code.Dart → ℕ),
      T.code.numCrossings ≤ n → T'.code.numCrossings ≤ n → T.HasPairing dir σ →
      T'.HasPairing dir σ → IsStacking T.code f → IsStacking T'.code f' →
      AgreeAt a z δ U (T.normalCode κ φ f) (T'.normalCode κ φ f')) :
    NormalAgree a z δ n dir σ κ U := by
  have key : ∀ k (T : MarkedCode N) f, T.code.numCrossings = k → k ≤ n → T.HasPairing dir σ →
      IsStacking T.code f →
      AgreeAt a z δ U (T.normalCode κ (fun _ => false) f) (T.normalCode κ φ f) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro T f hk hkn hp hf
      refine agreeAt_rising hδ hδ0 hn (by omega)
        (fun q q' hq hq' => hκ q q' ((hp.dir_eq q).symm.trans hq)
          ((hp.dir_eq q').symm.trans hq')) hf fun X hX hXp fX hfX => ?_
      have hXp' : X.HasPairing dir σ :=
        ⟨fun p => (hXp.dir_eq p).trans (hp.dir_eq p),
          fun p => (hXp.exit_eq p).trans (hp.exit_eq p)⟩
      exact (h T X f fX (by omega) (by omega) hp hXp' hf hfX).trans hδ0
        (ih _ (by omega) X fX rfl (by omega) hXp' hfX).symm
  intro T T' f f' hT hT' hp hp' hf hf'
  exact ((key _ T f rfl hT hp hf).trans hδ0 (h T T' f f' hT hT' hp hp' hf hf')).trans hδ0
    (key _ T' f' rfl hT' hp' hf').symm

end MarkedCode

end Mutation

end LinkPoly
