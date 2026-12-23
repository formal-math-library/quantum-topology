/-
The words of discs with a chord from the origin to a thin knot on top.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.EnhancedCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedClasses

/-!
# The words of discs with a chord from the origin on top

For structures near the model the words of discs are those of buildings of discs of the model.  So a
disc with a chord from the origin to a strand of a thin knot at a wide slice on top has the word of
one of the terms in the relations of `KnotContact.Thin.HasMixedRelations`.

## Main results

* `KnotContact.Thin.AxisChoice.passageAt`: the classes of the ways to the narrow slices.
* `KnotContact.Thin.AxisKnot.eventually_mixed_words`: the words and the classes of discs.
-/

open Filter Set Topology Braid Multiplicative

noncomputable section

namespace KnotContact.Thin

open NgDGA

variable {n m M q : ℕ}

/-- The class of the way along the strand `i` to the narrow slice before the step `s`, or after
it. -/
def AxisChoice.passageAt (C : AxisChoice n m) (s : ZMod (2 * m)) (i : Fin n) :
    Bool → Multiplicative (ℤ × ℤ)
  | false => 1
  | true => C.passage s i

/-- The class of such a way, from its exponents. -/
theorem AxisKnot.ofAdd_eq_passageAt {A : AxisKnot n m} {β : Blocks n}
    {σ : ZMod (2 * m) → Fin n → ℤˣ} {s : ZMod (2 * m)} {i : Fin n} {v : Bool} {x y : ℤ}
    (hx : x = if v ∧ s = 1 ∧ i.val = 0 then 1 else 0) (hy : y = β.exponent * x) :
    ofAdd (x, y) = (A.choice β σ).passageAt s i v := by
  subst hx hy
  cases v with
  | false => simp [AxisChoice.passageAt]
  | true =>
    simp only [AxisChoice.passageAt, AxisKnot.choice, axisChoice, true_and]
    split_ifs <;> simp

/-- **The words of discs with a chord from the origin on top**, for structures near the model: there
is one short chord, from the outer strand of a letter to the inner one, or none. -/
theorem AxisKnot.eventually_mixed_words (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ β : Blocks n, β.IsClosed M → ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ coord F d, A.IsFramedBy coord F d →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ j, IsCylindrical (J j)) → ∀ᶠ j in atTop,
      ∀ E : LinkDisc A.knot 0 (J j), E.IsDifferentialShape →
      ∀ s i, E.top = A.axisName (.toWide s i) →
      ∀ (l : ℕ) (hl : l + 1 = E.arity) (γ : Fin (l + 1) → Multiplicative (ℤ × ℤ))
        (x : Fin l → {c : LinkChord A.knot 0 // c.IsPure}),
      E.HasKnotWord A.coordinates.normal coord 0 γ x → (∀ k, (x k).1.degree = 0) →
      (E.chord ⟨l, by omega⟩).IsToKnot → (E.chord ⟨l, by omega⟩).degree = 0 → ∀ σ,
      let way := (A.choice β σ).passageAt s
      (l = 0 ∧ ∃ v, E.chord ⟨l, by omega⟩ = A.axisName (β.toNarrow q s i v) ∧ γ 0 = way i v) ∨
      l = 1 ∧ ∃ f, β.letter q s = some f ∧ i = outer f ∧ ∃ v w,
        (∀ k, (x k).1 = (A.name (β.short q s (outward f, v))).toLinkChord 0) ∧
        E.chord ⟨l, by omega⟩ = A.axisName (β.toNarrow q s (inner f) w) ∧ γ 0 = way i v ∧
        γ (Fin.last l) = (way (inner f) v)⁻¹ * ofAdd (0, -d (β.short q s (outward f, v))) *
          way (inner f) w := by
  filter_upwards [eventually_mixed_classes n hM hδ b c] with q hq
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  filter_upwards [(eventually_all_finite hfin).2 fun β hβ => hq β hβ]
    with ε hε β hβ A hA hnd hR coord F d hF J hJ hJn
  have hR' : ∀ x ∈ conormalCone A.knot ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | ⟨hx, -⟩)
    · rw [← hs]
      linarith [hR s]
    · rw [hx, norm_zero]
      norm_num
  filter_upwards [hJ.eventually_isBuildingWord_negative hJn isCylindrical_modelStructure
    (fun x hx h => modelStructure_apply hx h.le) hR' (by norm_num) hnd
    fun c => (hF.isChordFraming c).2.1] with j hj E hE s i htop l hl γ x hw hdeg hlast hdeg' σ way
  obtain ⟨a, ha⟩ := (E.isFramedDisc hF.isChordFraming).exists_hasClasses E.puncture_strictMono
  have hto : (A.axisName (.toWide s i)).IsToKnot :=
    (hA.isAxisNaming.isToKnot (.toWide s i) trivial).1
  have hw' := E.hasKnotWord hF.isEndCoordinates hF.isChordFraming ha (lo := 0) (m := l) (by omega)
    (b := x) hw.2.1 (htop ▸ hto).2
  obtain ⟨hγ, -⟩ := hw.eq hw'
  have hframe : E.framedEnd F = fun i => F (E.chord i) := funext fun i => by
    rw [LinkDisc.framedEnd, hE i, cond_false]
  have hdisc := E.isDisc
  simp only [hE _] at hdisc
  rw [hframe] at ha
  obtain ⟨a', ha', hword⟩ := hj _ _ _ a ⟨_, _, hdisc, ha⟩
  have key {k : ℕ} (hk : l + 1 = k) (e : Fin k → LinkChord A.knot 0) (a : Fin (k + 1) → Fin 3 → ℤ)
      (h : IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (A.coordinates.IsNegativeClass modelStructure F) E.top
        (arcWord (wordClass _) a fun i => (chordLetter (e i), 1))) :
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (A.coordinates.IsNegativeClass modelStructure F) E.top
        (arcWord (wordClass _) (fun j => a (Fin.cast (congrArg (· + 1) hk) j))
          fun i => (chordLetter (e (Fin.cast hk i)), 1)) := by
    subst hk
    exact h
  have hx (k : Fin l) : E.chord (Fin.cast hl k.castSucc) = x k := by
    rw [← (hw.2.1 k).2]
    exact congrArg E.chord (Fin.ext (by simp))
  have hγ' (j : Fin (l + 1)) (j' : Fin (E.arity + 1)) (hj : (j' : ℕ) = j) :
      γ j = ofAdd (a' j' 0, a' j' 1) := by
    rw [hγ, (ha' j').1, (ha' j').2, show j' = ⟨0 + j, by omega⟩ from Fin.ext (by simp [hj])]
  have hpure (k : Fin l) : (E.chord (Fin.cast hl k.castSucc)).IsPure := hx k ▸ (x k).2
  have hdeg'' (k : Fin (l + 1)) : (E.chord (Fin.cast hl k)).degree = 0 := by
    induction k using Fin.lastCases with
    | last => exact hdeg'
    | cast k => exact hx k ▸ hdeg k
  have h1 := hε β hβ.length_eq A hA hβ hnd coord F d hF s i l _ _ (htop ▸ key hl _ _ hword)
    hpure hlast hdeg''
  obtain ⟨rfl, v, hv, h2, h3⟩ | ⟨rfl, f, hf, hi, v, w, h2, h3, h4, h5, h6, h7⟩ := h1
  · refine .inl ⟨rfl, v, hv, (hγ' 0 0 rfl).trans ?_⟩
    exact AxisKnot.ofAdd_eq_passageAt h2 h3
  · refine .inr ⟨rfl, f, hf, hi, v, w, fun k => ?_, h3, (hγ' 0 0 rfl).trans ?_,
      (hγ' 1 ⟨1, by omega⟩ rfl).trans ?_⟩
    · rw [Subsingleton.elim k 0, ← hx]
      exact h2
    · exact AxisKnot.ofAdd_eq_passageAt h4 h5
    · simp only [way, ← AxisKnot.ofAdd_eq_passageAt (σ := σ) (A := A) (β := β) (s := s)
        (i := inner f) rfl rfl, ← ofAdd_neg, ← ofAdd_add]
      refine congrArg ofAdd (Prod.ext (h6.trans ?_) (h7.trans ?_))
      · simp only [Prod.fst_add, Prod.fst_neg]
        ring
      · rw [h6]
        simp only [Prod.snd_add, Prod.snd_neg]
        ring

end KnotContact.Thin

end
