/-
The invariant in the parametrisation turned by half a turn.
-/
import Canon.BorderedFloer.ImmersedCurve.Proofs.Isotopy
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Words
import Canon.Lemmas.BorderedFloer.CurveUniqueness.EquivalenceClass

/-!
# The half turn of a parametrisation

Turning the parametrisation by half a turn replaces every step of the words of the invariant by
the opposite one.  No functor on type D structures is at hand for this, so the words are brought
to a simple family, where the homotopy type determines them, and the curves of the invariant give
the words of the turned parametrisation.

## Main results

* `FloerTheory.BorderedUniqueness.isHomotopyEquivalent_wordTypeD_add_two`: equivalent families of
  words stay equivalent when every step is turned round.
* `FloerTheory.BorderedUniqueness.isHomotopyEquivalent_halfTurn`: the invariant in the turned
  parametrisation.
-/

open BorderedFloer BorderedFloer.PuncturedTorus BorderedFloer.CurveUniqueness
open BorderedFloer.CurvePairing (isReducedWord_add_two)
open BorderedFloer.CurveExistence (isHomotopyEquivalent_symm isHomotopyEquivalent_trans)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {r r' : ℕ} {k rk : Fin r → ℕ} {k' rk' : Fin r' → ℕ}
  {w : ∀ c, Fin (k c + 1) → ZMod 4} {Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)}
  {w' : ∀ c, Fin (k' c + 1) → ZMod 4} {Φ' : ∀ c, GL (Fin (rk' c)) (ZMod 2)}

/-- A fold gives equivalent structures, also when every step is turned round. -/
theorem isHomotopyEquivalent_of_fold (F : WordFold w Φ w' Φ') (hw : ∀ c, IsReducedWord (w c))
    (hw' : ∀ c, IsReducedWord (w' c)) :
    (wordTypeD w hw Φ).IsHomotopyEquivalent (wordTypeD w' hw' Φ') ∧
      (wordTypeD (fun c i => w c i + 2) (fun c => isReducedWord_add_two (hw c))
        Φ).IsHomotopyEquivalent
        (wordTypeD (fun c i => w' c i + 2) (fun c => isReducedWord_add_two (hw' c)) Φ') := by
  let F₂ : WordFold (fun c i => w c i + 2) Φ (fun c i => w' c i + 2) Φ' :=
    { image := F.image
      dir := F.dir
      pos := F.pos
      letter := fun c i => by
        show w' (F.image c) (F.pos c i) + 2 = if F.dir c then w c i + 2 else w c i + 2 + 2
        rw [F.letter]
        split <;> rfl
      pos_add_one := F.pos_add_one
      mark := F.mark
      pos_mark := F.pos_mark
      sum := F.sum
      sum_single := F.sum_single }
  exact ⟨F.isHomotopyEquivalent hw hw' _ (fun _ => rfl) rfl _ (fun _ => rfl) rfl,
    F₂.isHomotopyEquivalent (fun c => isReducedWord_add_two (hw c))
      (fun c => isReducedWord_add_two (hw' c)) _ (fun _ => rfl) rfl _ (fun _ => rfl) rfl⟩

/-- Words parallel to distinct words of a second family, with conjugate local systems, fold onto
it when the other words of that family carry no rank. -/
theorem nonempty_wordFold (hw : ∀ c, IsReducedWord (w c)) (hw' : ∀ c, IsReducedWord (w' c))
    {f : Fin r → Fin r'} (hf : Function.Injective f) (hoff : ∀ b, (∀ c, f c ≠ b) → rk' b = 0)
    (d : Fin r → Bool)
    (hpar : ∀ c, if d c then IsFreelyHomotopic (wordCurve (w c)) (wordCurve (w' (f c)))
      else IsFreelyHomotopic (wordCurve (w c)) fun t => wordCurve (w' (f c)) (-t))
    (Λ : ∀ c, (Fin (rk c) → ZMod 2) ≃ₗ[ZMod 2] (Fin (rk' (f c)) → ZMod 2))
    (hΛ : ∀ c v, Λ c ((Φ c).1.mulVec v) = if d c then (Φ' (f c)).1.mulVec (Λ c v)
      else ((Φ' (f c))⁻¹).1.mulVec (Λ c v)) :
    Nonempty (WordFold w Φ w' Φ') := by
  classical
  choose pos hletter hpos using fun c =>
    exists_pos_of_parallel (hw c) (hw' (f c)) (d c) (hpar c)
  have hsum : ∀ b, ∃ e : ((c : {c // f c = b}) → Fin (rk c) → ZMod 2) ≃ₗ[ZMod 2]
      (Fin (rk' b) → ZMod 2), ∀ (c : {c // f c = b}) v,
      e (Pi.single c ((Φ c).1.mulVec v)) = if d c.1 then (Φ' b).1.mulVec (e (Pi.single c v))
        else ((Φ' b)⁻¹).1.mulVec (e (Pi.single c v)) := fun b => by
    by_cases hb : ∀ c, f c ≠ b
    · have : IsEmpty {c // f c = b} := ⟨fun c => hb c.1 c.2⟩
      have : IsEmpty (Fin (rk' b)) := by rw [hoff b hb]; infer_instance
      exact ⟨LinearEquiv.ofBijective 0 ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun y => ⟨0, Subsingleton.elim _ _⟩⟩, fun c => isEmptyElim c⟩
    · push Not at hb
      obtain ⟨c₀, rfl⟩ := hb
      have key : ∀ c : {c // f c = f c₀}, c = ⟨c₀, rfl⟩ := fun c => Subtype.ext (hf c.2)
      let p : ((c : {c // f c = f c₀}) → Fin (rk c) → ZMod 2) →ₗ[ZMod 2]
          (Fin (rk c₀) → ZMod 2) :=
        LinearMap.proj (⟨c₀, rfl⟩ : {c // f c = f c₀})
      have hp : Function.Bijective p := by
        refine ⟨fun g g' h => funext fun c => ?_,
          fun v => ⟨Pi.single ⟨c₀, rfl⟩ v, Pi.single_eq_same _ _⟩⟩
        obtain rfl := key c
        exact h
      refine ⟨(LinearEquiv.ofBijective p hp).trans (Λ c₀), fun c v => ?_⟩
      obtain rfl := key c
      simpa [p] using hΛ c₀ v
  choose e he using hsum
  exact ⟨{ image := f
           dir := d
           pos := pos
           letter := hletter
           pos_add_one := hpos
           mark := fun c => (pos c).symm (if d c then Fin.last _ else 0)
           pos_mark := fun c => (pos c).apply_symm_apply _
           sum := e
           sum_single := he }⟩

/-- Every family of words has the structure of a simple one with positive ranks, also when every
step is turned round. -/
theorem exists_isSimpleFamily (hw : ∀ c, IsReducedWord (w c)) :
    ∃ (r₁ : ℕ) (k₁ rk₁ : Fin r₁ → ℕ) (v : ∀ b, Fin (k₁ b + 1) → ZMod 4)
      (hv : ∀ b, IsReducedWord (v b)) (Ψ : ∀ b, GL (Fin (rk₁ b)) (ZMod 2)),
      IsSimpleFamily v ∧ (∀ b, 0 < rk₁ b) ∧
      (wordTypeD w hw Φ).IsHomotopyEquivalent (wordTypeD v hv Ψ) ∧
      (wordTypeD (fun c i => w c i + 2) (fun c => isReducedWord_add_two (hw c))
        Φ).IsHomotopyEquivalent
        (wordTypeD (fun b i => v b i + 2) (fun b => isReducedWord_add_two (hv b)) Ψ) := by
  classical
  -- the components that carry a local system
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card {c // 0 < rk c}) ≃ {c // 0 < rk c}) :=
    ⟨(Fintype.equivFin _).symm⟩
  let ι := fun c => (e c).1
  obtain ⟨F₁⟩ : Nonempty (WordFold (fun c => w (ι c)) (fun c => Φ (ι c)) w Φ) :=
    nonempty_wordFold (fun c => hw (ι c)) hw (f := ι)
      (fun a b h => e.injective (Subtype.ext h))
      (fun b hb => Nat.eq_zero_of_not_pos fun h => hb (e.symm ⟨b, h⟩) (by simp [ι]))
      (fun _ => true)
      (fun c => by simpa using isFreelyHomotopic_refl (isClosedCurve_wordCurve (w (ι c))))
      (fun _ => LinearEquiv.refl _ _) (fun _ _ => rfl)
  -- their primitive roots
  choose l u s hu hprim hroot using fun c => exists_root (hw (ι c))
  obtain ⟨F₂⟩ : Nonempty (WordFold (fun c => w (ι c)) (fun c => Φ (ι c))
      (fun c => repeatWord (u c) (s c)) fun c => Φ (ι c)) :=
    nonempty_wordFold (fun c => hw (ι c)) (fun c => isReducedWord_repeatWord (hu c) _)
      Function.injective_id (fun b hb => absurd rfl (hb b)) (fun _ => true)
      (fun c => by simpa using hroot c) (fun _ => LinearEquiv.refl _ _) (fun _ _ => rfl)
  -- one word for each class of parallel roots
  let S : Setoid (Fin (Fintype.card {c // 0 < rk c})) :=
    ⟨fun a b => IsParallel (wordCurve (u a)) (wordCurve (u b)),
      fun a => isParallel_refl (isClosedCurve_wordCurve (u a)), IsParallel.symm, IsParallel.trans⟩
  obtain ⟨r₁, ⟨q⟩⟩ := Finite.exists_equiv_fin (Quotient S)
  let f := fun c => q (Quotient.mk S c)
  let rep := fun b => (q.symm b).out
  have hrep : ∀ b, f (rep b) = b := fun b => by simp [f, rep]
  have hclass : ∀ c, IsParallel (wordCurve (u c)) (wordCurve (u (rep (f c)))) := fun c =>
    IsParallel.symm (Quotient.exact (s := S) (q.injective (hrep (f c))))
  let d := fun c =>
    decide (IsFreelyHomotopic (wordCurve (u c)) (wordCurve (u (rep (f c)))))
  have hd : ∀ c, if d c then IsFreelyHomotopic (wordCurve (u c)) (wordCurve (u (rep (f c))))
      else IsFreelyHomotopic (wordCurve (u c)) fun t => wordCurve (u (rep (f c))) (-t) :=
    fun c => by
    by_cases h : IsFreelyHomotopic (wordCurve (u c)) (wordCurve (u (rep (f c))))
    · simp [d, h]
    · simp [d, h, (hclass c).resolve_left h]
  choose rk₁ hrk₁ Ψ E hE using fun b => @exists_sum_localSystem {c // f c = b} _ _
    ⟨⟨rep b, hrep b⟩⟩ (fun c => (s c + 1) * rk (ι c))
    (fun c => Nat.mul_pos (Nat.succ_pos _) (e c.1).2)
    (fun c => windMatrix (s c) (Φ (ι c))) fun c => d c
  choose pos hletter hpos using fun c =>
    exists_pos_of_parallel (hu c) (hu (rep (f c))) (d c) (hd c)
  let F₃ : WordFold u (fun c => windMatrix (s c) (Φ (ι c))) (fun b => u (rep b)) Ψ :=
    { image := f
      dir := d
      pos := pos
      letter := hletter
      pos_add_one := hpos
      mark := fun c => (pos c).symm (if d c then Fin.last _ else 0)
      pos_mark := fun c => (pos c).apply_symm_apply _
      sum := E
      sum_single := hE }
  have h₁ := isHomotopyEquivalent_of_fold F₁ (fun c => hw (ι c)) hw
  have h₂ := isHomotopyEquivalent_of_fold F₂ (fun c => hw (ι c))
    fun c => isReducedWord_repeatWord (hu c) _
  have h₃ := isHomotopyEquivalent_of_fold F₃ hu fun b => hu (rep b)
  refine ⟨r₁, _, rk₁, fun b => u (rep b), fun b => hu (rep b), Ψ,
    isSimpleFamily_of_not_isFreelyHomotopic _ (fun b => hu (rep b))
      (fun b g n hn h => hprim (rep b) g n hn (by rw [holonomy_wordCurve, h]))
      (fun a b hab => ?_),
    hrk₁, ?_, ?_⟩
  · have key : IsParallel (wordCurve (u (rep a))) (wordCurve (u (rep b))) → False := fun h => by
      have hq : f (rep a) = f (rep b) := congrArg q (Quotient.sound (s := S) h)
      exact hab ((hrep a).symm.trans (hq.trans (hrep b)))
    exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩
  · exact isHomotopyEquivalent_trans (isHomotopyEquivalent_symm h₁.1)
      (isHomotopyEquivalent_trans h₂.1
        (isHomotopyEquivalent_trans (isHomotopyEquivalent_repeatWord s u hu _) h₃.1))
  · exact isHomotopyEquivalent_trans (isHomotopyEquivalent_symm h₁.2)
      (isHomotopyEquivalent_trans h₂.2
        (isHomotopyEquivalent_trans (isHomotopyEquivalent_repeatWord s (fun c i => u c i + 2)
          (fun c => isReducedWord_add_two (hu c)) _) h₃.2))

/-- **Equivalent families of words stay equivalent when every step is turned round.** -/
theorem isHomotopyEquivalent_wordTypeD_add_two {hw : ∀ c, IsReducedWord (w c)}
    {hw' : ∀ c, IsReducedWord (w' c)}
    (h : (wordTypeD w hw Φ).IsHomotopyEquivalent (wordTypeD w' hw' Φ')) :
    (wordTypeD (fun c i => w c i + 2) (fun c => isReducedWord_add_two (hw c))
      Φ).IsHomotopyEquivalent
      (wordTypeD (fun c i => w' c i + 2) (fun c => isReducedWord_add_two (hw' c)) Φ') := by
  classical
  obtain ⟨r₁, k₁, rk₁, v, hv, Ψ, hs, hpos, e₁, e₂⟩ := exists_isSimpleFamily (Φ := Φ) hw
  obtain ⟨r₁', k₁', rk₁', v', hv', Ψ', hs', hpos', e₁', e₂'⟩ :=
    exists_isSimpleFamily (Φ := Φ') hw'
  obtain ⟨σ, hσ⟩ := exists_equiv_of_isHomotopyEquivalent v Ψ (wordTypeD v hv Ψ) v' hv' Ψ'
    (wordTypeD v' hv' Ψ') (fun _ => rfl) rfl hs hs' hpos hpos' (fun _ => rfl) rfl hv
    (isHomotopyEquivalent_trans (isHomotopyEquivalent_symm e₁) (isHomotopyEquivalent_trans h e₁'))
  have key : ∀ c, ∃ (d : Bool) (Λ : (Fin (rk₁ c) → ZMod 2) ≃ₗ[ZMod 2]
      (Fin (rk₁' (σ c)) → ZMod 2)),
      (if d then IsFreelyHomotopic (wordCurve (v c)) (wordCurve (v' (σ c)))
        else IsFreelyHomotopic (wordCurve (v c)) fun t => wordCurve (v' (σ c)) (-t)) ∧
      ∀ z, Λ ((Ψ c).1.mulVec z) = if d then (Ψ' (σ c)).1.mulVec (Λ z)
        else ((Ψ' (σ c))⁻¹).1.mulVec (Λ z) := fun c => by
    obtain ⟨hk, i, Λ, ⟨hword, hconj⟩ | ⟨hword, hconj⟩⟩ := hσ c
    · exact ⟨true, Λ, isFreelyHomotopic_of_iterate_eq hk.symm hword, fun z => hconj z⟩
    · exact ⟨false, Λ, isFreelyHomotopic_of_iterate_eq_sub hk.symm hword, fun z => hconj z⟩
  choose d Λ hpar hΛ using key
  obtain ⟨F⟩ := nonempty_wordFold hv hv' σ.injective
    (fun b hb => absurd (σ.apply_symm_apply b) (hb (σ.symm b))) d hpar Λ hΛ
  exact isHomotopyEquivalent_trans e₂ (isHomotopyEquivalent_trans
    (isHomotopyEquivalent_of_fold F hv hv').2 (isHomotopyEquivalent_symm e₂'))

/-- The curve of the word with every step turned round is the point reflection of the curve. -/
theorem isFreelyHomotopic_neg_wordCurve {l : ℕ} (v : Fin (l + 1) → ZMod 4) :
    IsFreelyHomotopic (fun t => -wordCurve v t) (wordCurve fun i => v i + 2) := by
  have hstep : ∀ d : ZMod 4, stepVector (d + 2) = -stepVector d := fun d => by
    have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
    rcases hd with rfl | rfl | rfl | rfl <;>
      simp +decide [stepVector]
  have hcurve : ∀ t, -wordCurve v t = wordCurve (fun i => v i + 2) t + latticePoint (-1, -1) :=
    fun t => by
    simp only [wordCurve, wordVertex, hstep, Finset.sum_neg_distrib, smul_neg, latticePoint]
    ext <;> simp <;> ring
  obtain ⟨hcont, ⟨q, hq⟩, hmiss⟩ := isClosedCurve_wordCurve v
  refine ⟨fun _ t => -wordCurve v t, (-1, -1), hcont.neg.comp continuous_snd,
    fun _ _ => ⟨⟨-q, fun t => ?_⟩, fun t m e => hmiss t (-m) ?_⟩, rfl, hcurve⟩
  · simp [hq, latticePoint, add_comm]
  · rw [← neg_neg (wordCurve v t)]
    exact (congrArg Neg.neg e).trans (by simp [latticePoint])

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M}

/-- **The invariant in the parametrisation turned by half a turn** is that of the opposite
words. -/
theorem isHomotopyEquivalent_halfTurn
    (hex : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ ∘ K) N)
    (huniq : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n n' : ℕ) (N : TypeD (Fin n))
      (N' : TypeD (Fin n')), IsCFD bd (φ ∘ K) N → IsCFD bd (φ ∘ K) N' →
        N.IsHomotopyEquivalent N')
    (hext : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K →
      ∀ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ ∘ K) N → N.IsExtendable)
    (htwist : ∀ (ψ : ℝ × ℝ → M) (T : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange T →
      (∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) →
        ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')), IsCFD bd ψ N →
          IsCFD bd (ψ ∘ T.symm) N' → N'.IsHomotopyEquivalent (CurveTwist.twist N))
    {n n' : ℕ} {N : TypeD (Fin n)} {N' : TypeD (Fin n')} (hN : IsCFD bd φ N)
    (hN' : IsCFD bd (φ ∘ Neg.neg) N') {hw : ∀ c, IsReducedWord (w c)}
    (h : N.IsHomotopyEquivalent (wordTypeD w hw Φ)) :
    N'.IsHomotopyEquivalent
      (wordTypeD (fun c i => w c i + 2) (fun c => isReducedWord_add_two (hw c)) Φ) := by
  have hrefl : IsTorusChange (Homeomorph.refl (ℝ × ℝ)) :=
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
  have hneg : IsTorusChange (Homeomorph.neg (ℝ × ℝ)) := by
    refine ⟨by simp, -1, 0, 0, -1, by norm_num, fun x i j => ?_⟩
    ext <;> simp [latticePoint] <;> ring
  obtain ⟨r₀, C, hred, himage, hC⟩ :=
    exists_isReducedCollection_of_isExtendable N (hext _ hrefl n N hN)
  have ht : ∀ c, (C c).IsPulledTight := fun c => (himage c).1
  have hall : HasCurves bd φ C (Homeomorph.neg (ℝ × ℝ)) := hasCurves_of_twist hex
    (fun K K' hK hK' e n n' N N' hN hN' =>
      huniq K' hK' n n' N N' (isCFD_comp_torusChange hK hK' e hN) hN')
    hext (fun K T _ hT hlat n n' N N' hN hN' => htwist (φ ∘ K) T hT hlat n n' N N' hN hN')
    (fun K T _ hT hlat n n' N N' hN hN' =>
      LoopExchange.isHomotopyEquivalent_twistDual_of_twist htwist hT hlat hN hN')
    (CurvePosition.not_isProperPower_of_isReducedCollection hred ht)
    (pairwise_not_isParallel hred ht)
    (fun n₁ N₁ hN₁ => isTypeDOfCurves_of_isHomotopyEquivalent
      (huniq _ hrefl n₁ n N₁ N hN₁ hN) hC) hneg
  obtain ⟨l, v, hv, hvC, hNv⟩ := exists_wordTypeD hC
  obtain ⟨l', u, hu, huC, hN'u⟩ := exists_wordTypeD (hall n' N' hN')
  obtain ⟨F⟩ : Nonempty (WordFold u (fun c => (C c).monodromy) (fun c i => v c i + 2)
      fun c => (C c).monodromy) := by
    refine nonempty_wordFold hu (fun c => isReducedWord_add_two (hv c)) Function.injective_id
      (fun b hb => absurd rfl (hb b)) (fun _ => true) (fun c => ?_)
      (fun _ => LinearEquiv.refl _ _) (fun _ _ => rfl)
    have h₁ := isFreelyHomotopic_torusChange hneg (hvC c)
    simp only [if_true]
    exact isFreelyHomotopic_trans (isFreelyHomotopic_symm (huC c))
      (isFreelyHomotopic_trans h₁ (isFreelyHomotopic_neg_wordCurve (v c)))
  exact isHomotopyEquivalent_trans hN'u (isHomotopyEquivalent_trans
    (isHomotopyEquivalent_of_fold F hu fun c => isReducedWord_add_two (hv c)).1
    (isHomotopyEquivalent_wordTypeD_add_two
      (isHomotopyEquivalent_trans (isHomotopyEquivalent_symm hNv) h)))

end FloerTheory.BorderedUniqueness
