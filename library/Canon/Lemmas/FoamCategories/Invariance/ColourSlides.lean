/-
Slides of the letters of one colour onto those of another.
-/
import Canon.Lemmas.FoamCategories.Complexes.SlideCancellation
import Canon.Lemmas.FoamCategories.Invariance.KilledAdjunction
import Canon.Lemmas.FoamCategories.Invariance.RungSlide
import Canon.Lemmas.FoamCategories.Invariance.ShiftCentral
import Canon.Lemmas.FoamCategories.Invariance.SlideAdjoint
import Canon.Lemmas.FoamCategories.Invariance.ThreeSlide
import Canon.Lemmas.FoamCategories.Invariance.WebTerms

/-!
# Sliding one colour onto another

Let `σ` be a map of weights that turns the root of the node `a` into that of the node `b`, and
`P ν` complexes from `ν` to `σ ν`, invertible on a set `S` of weights that the letters of `a` keep,
along which the letters `E_a` slide into `E_b`.  Then
the letters `F_a` slide into `F_b`, as adjoints do, and the divided powers of `E_a` and `F_a`, with
any shift, into those of `E_b` and `F_b`, as multiples cancel in slides.

## Main results

* `FoamCat.SlidesLetters`: the letters of the colour slide.
* `FoamCat.slidesLetters_of_raising`: it is enough that `E_a` does.
* `FoamCat.nonempty_slide_colourBlocks`: two blocks of divided powers slide.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup
  LaurentPolynomial Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ} {a b : Fin (m - 1)}
  {σ : (Fin m → ℤ) → (Fin m → ℤ)}
  {P : ∀ nu : Fin m → ℤ, BoundedHomComplex (killedWeight (k := k) n nu) (killedWeight n (σ nu))}

variable {S : Set (Fin m → ℤ)}

variable (a b P S) in
/-- At the weights of `S` both letters of the colour `a` slide through the complexes onto those of
the colour `b`. -/
def SlidesLetters : Prop :=
  ∀ (e : ℤˣ) (nu nu' : Fin m → ℤ), nu ∈ S → ∀ (hl : wordAct (act (glRoot m)) [(e, a)] nu = nu')
    (hl' : wordAct (act (glRoot m)) [(e, b)] (σ nu) = σ nu'),
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex (killedWord (k := k) n [(e, a)] nu nu' hl 0)) (P nu')).1
      (hcompComplex (P nu) (singleComplex (killedWord n [(e, b)] (σ nu) (σ nu') hl' 0))).1)

/-- The empty words slide through any complex. -/
theorem nonempty_slide_killedUnit {lam mu : Fin m → ℤ}
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)) (t : ℤ) :
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex (killedWord (k := k) n [] lam lam rfl t)) K).1
      (hcompComplex K (singleComplex (killedWord n [] mu mu rfl t))).1) :=
  (nonempty_hcompComplex_killedUnitComplex K t).map HomotopyEquiv.ofIso

/-- **The lowering letter slides when the raising one does.** -/
theorem slidesLetters_of_raising
    (hinv : ∀ nu ∈ S, ∃ P' : BoundedHomComplex (killedWeight (k := k) n (σ nu)) (killedWeight n nu),
      Nonempty (HomotopyEquiv (hcompComplex (P nu) P').1 (identityComplex _).1) ∧
        Nonempty (HomotopyEquiv (hcompComplex P' (P nu)).1 (identityComplex _).1))
    (hS : ∀ (e : ℤˣ) (nu : Fin m → ℤ), nu ∈ S → act (glRoot m) (e, a) nu ∈ S)
    (hcor : ∀ nu, (ReductiveDatum.gl m).coroot b (σ nu) = (ReductiveDatum.gl m).coroot a nu)
    (hE : ∀ (nu nu' : Fin m → ℤ), nu ∈ S →
        ∀ (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), a)] nu = nu')
      (hl' : wordAct (act (glRoot m)) [((1 : ℤˣ), b)] (σ nu) = σ nu'),
      Nonempty (HomotopyEquiv
        (hcompComplex (singleComplex (killedWord (k := k) n [((1 : ℤˣ), a)] nu nu' hl 0)) (P nu')).1
        (hcompComplex (P nu)
          (singleComplex (killedWord n [((1 : ℤˣ), b)] (σ nu) (σ nu') hl' 0))).1)) :
    SlidesLetters a b P S := by
  intro e nu nu' hnu hl hl'
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact hE nu nu' hnu hl hl'
  have hnu' : nu' ∈ S := hl ▸ hS (-1) nu hnu
  have hr : ∀ {i : Fin (m - 1)} {x y : Fin m → ℤ},
      wordAct (act (glRoot m)) [((-1 : ℤˣ), i)] x = y →
        wordAct (act (glRoot m)) [((1 : ℤˣ), i)] y = x := fun h => by
    subst h; simp [wordAct, act]
  set t := 1 - (ReductiveDatum.gl m).coroot a nu with ht
  obtain ⟨adj⟩ := nonempty_adjunction_killedWord (k := k) (n := n) a nu' nu (hr hl) hl
  obtain ⟨adj'⟩ := nonempty_adjunction_killedWord (k := k) (n := n) b (σ nu') (σ nu) (hr hl') hl'
  rw [hcor nu, ← ht] at adj'
  obtain ⟨P₁, h₁, h₁'⟩ := hinv nu' hnu'
  obtain ⟨P₂, h₂, h₂'⟩ := hinv nu hnu
  have hF := nonempty_slide_of_adjunction adj adj' h₁ h₁' h₂ h₂' (hE nu' nu hnu' (hr hl) (hr hl'))
  obtain ⟨i⟩ := nonempty_killedWord_comp (k := k) (n := n) [((-1 : ℤˣ), a)] [] nu nu' nu' hl rfl hl
    t (-t)
  obtain ⟨i'⟩ := nonempty_killedWord_comp (k := k) (n := n) [((-1 : ℤˣ), b)] [] (σ nu) (σ nu')
    (σ nu') hl' rfl hl' t (-t)
  exact nonempty_slide_of_iso (i ≪≫ eqToIso (by rw [add_neg_cancel]; rfl))
    (i' ≪≫ eqToIso (by rw [add_neg_cancel]; rfl))
    (nonempty_slide_comp hF (nonempty_slide_killedUnit (P nu') (-t)))

/-- A run of equal letters slides. -/
theorem nonempty_slide_replicate (hP : SlidesLetters a b P S)
    (hσ : ∀ (e : ℤˣ) (nu : Fin m → ℤ),
      σ (act (glRoot m) (e, a) nu) = act (glRoot m) (e, b) (σ nu))
    (hS : ∀ (e : ℤˣ) (nu : Fin m → ℤ), nu ∈ S → act (glRoot m) (e, a) nu ∈ S)
    (e : ℤˣ) : ∀ (r : ℕ) (nu nu' : Fin m → ℤ), nu ∈ S → ∀
      (hw : wordAct (act (glRoot m)) (List.replicate r (e, a)) nu = nu')
      (hw' : wordAct (act (glRoot m)) (List.replicate r (e, b)) (σ nu) = σ nu') (t : ℤ),
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex (killedWord (k := k) n (List.replicate r (e, a)) nu nu' hw t))
        (P nu')).1
      (hcompComplex (P nu)
        (singleComplex (killedWord n (List.replicate r (e, b)) (σ nu) (σ nu') hw' t))).1)
  | 0, nu, nu', _, hw, hw', t => by
    obtain rfl : nu = nu' := hw
    exact nonempty_slide_killedUnit (P nu) t
  | r + 1, nu, nu', hnu, hw, hw', t => by
    set nu₁ := wordAct (act (glRoot m)) (List.replicate r (e, a)) nu with hnu₁
    have hS₁ : nu₁ ∈ S := by
      clear hw hw'
      rw [hnu₁]
      clear hnu₁ nu₁
      induction r with
      | zero => exact hnu
      | succ r ih => exact hS e _ ih
    have hl : wordAct (act (glRoot m)) [(e, a)] nu₁ = nu' := by
      rw [← hw]; rfl
    have hl' : wordAct (act (glRoot m)) [(e, b)] (σ nu₁) = σ nu' := by
      rw [← hl]; exact (hσ e nu₁).symm
    have hw₁ : wordAct (act (glRoot m)) (List.replicate r (e, b)) (σ nu) = σ nu₁ := by
      clear hl hl' hw hw' hS₁
      rw [hnu₁]
      clear hnu₁ nu₁
      induction r with
      | zero => rfl
      | succ r ih => exact (congrArg _ ih).trans (hσ e _).symm
    obtain ⟨i⟩ := nonempty_killedWord_comp (k := k) (n := n) (List.replicate r (e, a)) [(e, a)]
      nu nu₁ nu' hnu₁.symm hl hw t 0
    obtain ⟨i'⟩ := nonempty_killedWord_comp (k := k) (n := n) (List.replicate r (e, b)) [(e, b)]
      (σ nu) (σ nu₁) (σ nu') hw₁ hl' hw' t 0
    exact nonempty_slide_of_iso (i ≪≫ eqToIso (by rw [add_zero]; rfl))
      (i' ≪≫ eqToIso (by rw [add_zero]; rfl))
      (nonempty_slide_comp (nonempty_slide_replicate hP hσ hS e r nu nu₁ hnu hnu₁.symm hw₁ t)
        (hP e nu₁ nu' hS₁ hl hl'))

/-- The block of the colour `i` followed by a shifted identity is the shifted block. -/
theorem nonempty_killed_divPow_comp_unit (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + Udot.wtDiv (glRoot m) w = mu) (s t : ℤ) :
    Nonempty ((toKilled (k := k) n lam mu).obj (glDivPowObj w lam mu hw t) ≫
        killedWord n [] mu mu rfl s ≅
      (toKilled (k := k) n lam mu).obj (glDivPowObj w lam mu hw (s + t))) := by
  obtain ⟨e⟩ := nonempty_glShift_glDivPowObj (k := k) w lam mu hw t s
  exact ⟨((killedShiftFunctorIso (k := k) (n := n) lam mu s).app _).symm ≪≫
    (toKilled (k := k) n lam mu).mapIso e ≪≫ eqToIso (by rw [add_comm t s])⟩

/-- The run of `r` letters is the sum of the shifts of the block, as many at each shift as in the
quantum factorial of `r`. -/
theorem hasMultiplicity_replicate (e : ℤˣ) (i : Fin (m - 1)) (r : ℕ) (lam mu : Fin m → ℤ)
    (hw : lam + Udot.wtDiv (glRoot m) [(e, i, r)] = mu)
    (hx : wordAct (act (glRoot m)) (List.replicate r (e, i)) lam = mu) :
    HasMultiplicity (fun t => (toKilled (k := k) n lam mu).obj
        (glDivPowObj [(e, i, r)] lam mu hw t))
      (killedWord n (List.replicate r (e, i)) lam mu hx 0) (qFactorial ((isUnit_T 1).unit) r) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  have h := wordMultiplicityIn_plainWord (C := glCartan m) (c := glBubble k m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) (killedFunctor (k := k) (α := glRoot m)
        (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
      (c := glBubble k m) {nu | ¬ IsBounded n nu} lam mu) [(e, i, r)] hw
  have hP : plainWord [(e, i, r)] = List.replicate r (e, i) := by simp [plainWord]
  rw [hP] at h
  have h₀ := h hx 0
  simp only [T_zero, one_mul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, colourVar, show ((glCartan m).d i) = 1 from rfl, pow_one] at h₀
  exact h₀

/-- A sum with given multiplicity, indexed by a given family of levels. -/
theorem exists_decomposition_of_hasMultiplicity {C : Type*} [Category C] [Preadditive C]
    {Y : ℤ → C} {W : C} {M : Type} [Fintype M] [DecidableEq M] (d : M → ℤ)
    (hW : HasMultiplicity Y W (∑ j, T (d j))) :
    Nonempty (Decomposition Finset.univ (fun j => Y (d j)) (𝟙 W)) := by
  classical
  obtain ⟨M', _, _, d', ⟨D⟩, hd⟩ := hW
  have hcard : ∀ t, Fintype.card {x // d x = t} = Fintype.card {y // d' y = t} := fun t => by
    have := congrArg (fun R : LaurentPolynomial ℤ => R.coeff t) hd
    simp only [sum_T_apply, Nat.cast_inj] at this
    simpa [Fintype.card_subtype] using this.symm
  let e : M ≃ M' := Equiv.ofFiberEquiv fun t => Fintype.equivOfCardEq (hcard t)
  have he : ∀ j, d' (e j) = d j := Equiv.ofFiberEquiv_map _
  exact ⟨{
    incl := fun j => eqToHom (congrArg Y (he j).symm) ≫ D.incl (e j)
    proj := fun j => D.proj (e j) ≫ eqToHom (congrArg Y (he j))
    incl_proj_self := fun j _ => by
      simp [reassoc_of% (D.incl_proj_self (e j) (Finset.mem_univ _))]
    incl_proj_of_ne := fun x _ y _ hxy => by
      simp [reassoc_of% (D.incl_proj_of_ne (e x) (Finset.mem_univ _) (e y) (Finset.mem_univ _)
        fun he' => hxy (e.injective he'))]
    sum_proj_incl := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact (e.sum_comp fun y => D.proj y ≫ D.incl y).trans D.sum_proj_incl }⟩

/-- **A divided power slides.** -/
theorem nonempty_slide_block (hP : SlidesLetters a b P S)
    (hσ : ∀ (e : ℤˣ) (nu : Fin m → ℤ),
      σ (act (glRoot m) (e, a) nu) = act (glRoot m) (e, b) (σ nu))
    (hS : ∀ (e : ℤˣ) (nu : Fin m → ℤ), nu ∈ S → act (glRoot m) (e, a) nu ∈ S)
    (hinv : ∀ nu ∈ S, ∃ P' : BoundedHomComplex (killedWeight (k := k) n (σ nu)) (killedWeight n nu),
      Nonempty (HomotopyEquiv (hcompComplex (P nu) P').1 (identityComplex _).1) ∧
        Nonempty (HomotopyEquiv (hcompComplex P' (P nu)).1 (identityComplex _).1))
    (e : ℤˣ) (r : ℕ) (nu nu' : Fin m → ℤ) (hnu : nu ∈ S)
    (hw : nu + Udot.wtDiv (glRoot m) [(e, a, r)] = nu')
    (hw' : σ nu + Udot.wtDiv (glRoot m) [(e, b, r)] = σ nu') (s : ℤ) :
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex ((toKilled (k := k) n nu nu').obj
        (glDivPowObj [(e, a, r)] nu nu' hw s))) (P nu')).1
      (hcompComplex (P nu) (singleComplex ((toKilled (k := k) n (σ nu) (σ nu')).obj
        (glDivPowObj [(e, b, r)] (σ nu) (σ nu') hw' s)))).1) := by
  have hx : ∀ {i : Fin (m - 1)} {x y : Fin m → ℤ}, x + Udot.wtDiv (glRoot m) [(e, i, r)] = y →
      wordAct (act (glRoot m)) (List.replicate r (e, i)) x = y := fun h => by
    rw [← h, ← wordAct_plainWord]; simp [plainWord]
  let Za : ℤ → (killedWeight (k := k) n nu ⟶ killedWeight n nu') := fun t =>
    (toKilled (k := k) n nu nu').obj (glDivPowObj [(e, a, r)] nu nu' hw t)
  let Zb : ℤ → (killedWeight (k := k) n (σ nu) ⟶ killedWeight n (σ nu')) := fun t =>
    (toKilled (k := k) n (σ nu) (σ nu')).obj (glDivPowObj [(e, b, r)] (σ nu) (σ nu') hw' t)
  obtain ⟨M, _, _, d, ⟨D⟩, hd⟩ :=
    hasMultiplicity_replicate (k := k) (n := n) e a r nu nu' hw (hx hw)
  obtain ⟨D'⟩ := exists_decomposition_of_hasMultiplicity (Y := Zb) d
    (hd ▸ hasMultiplicity_replicate (k := k) (n := n) e b r (σ nu) (σ nu') hw' (hx hw'))
  have : Nonempty M := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    rw [Fintype.sum_empty] at hd
    have := prod_qFactorial_ne_zero (m := m) [(e, a, r)]
    simp [colourVar, glCartan, CartanDatum.typeA, CartanDatum.ofSymm] at this
    exact this hd.symm
  obtain ⟨Q, hQ₁, hQ₂⟩ := hinv nu hnu
  have h₀ : Nonempty (HomotopyEquiv (hcompComplex (singleComplex (Za 0)) (P nu')).1
      (hcompComplex (P nu) (singleComplex (Zb 0))).1) :=
    nonempty_slide_of_multiples (k := k) hQ₁ hQ₂ (nonempty_slide_killedUnit (P nu'))
      (fun x y => (nonempty_killedWord_comp [] [] _ _ _ rfl rfl rfl y x).some ≪≫
        eqToIso (by rw [add_comm y x]; rfl))
      (eqToIso (killedWord_nil (σ nu')))
      (Z' := Zb)
      (isTriangular_killed_block (k := k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
        (isUnit_coeff_glQ k) e b r (σ nu) (σ nu') hw')
      (fun x y => (nonempty_killed_divPow_comp_unit [(e, b, r)] (σ nu) (σ nu') hw' x y).some)
      d
      (D.congrObj fun j => eqToIso (by rw [add_zero]) ≪≫
        (nonempty_killed_divPow_comp_unit [(e, a, r)] nu nu' hw (d j) 0).some.symm)
      D' (nonempty_slide_replicate hP hσ hS e r nu nu' hnu (hx hw) (hx hw') 0)
  obtain ⟨i⟩ := nonempty_killed_divPow_comp_unit (k := k) (n := n) [(e, a, r)] nu nu' hw s 0
  obtain ⟨i'⟩ := nonempty_killed_divPow_comp_unit (k := k) (n := n) [(e, b, r)] (σ nu)
    (σ nu') hw' s 0
  exact nonempty_slide_of_iso (i ≪≫ eqToIso (by rw [add_zero]))
    (i' ≪≫ eqToIso (by rw [add_zero]))
    (nonempty_slide_comp h₀ (nonempty_slide_killedUnit (P nu') s))

/-- **Two blocks slide.** -/
theorem nonempty_slide_colourBlocks (hP : SlidesLetters a b P S)
    (hσ : ∀ (e : ℤˣ) (nu : Fin m → ℤ),
      σ (act (glRoot m) (e, a) nu) = act (glRoot m) (e, b) (σ nu))
    (hS : ∀ (e : ℤˣ) (nu : Fin m → ℤ), nu ∈ S → act (glRoot m) (e, a) nu ∈ S)
    (hinv : ∀ nu ∈ S, ∃ P' : BoundedHomComplex (killedWeight (k := k) n (σ nu)) (killedWeight n nu),
      Nonempty (HomotopyEquiv (hcompComplex (P nu) P').1 (identityComplex _).1) ∧
        Nonempty (HomotopyEquiv (hcompComplex P' (P nu)).1 (identityComplex _).1))
    (e : ℤˣ) (p q : ℕ) (nu nu' : Fin m → ℤ) (hnu : nu ∈ S)
    (hw : nu + Udot.wtDiv (glRoot m) (twoBlock e a p q) = nu')
    (hw' : σ nu + Udot.wtDiv (glRoot m) (twoBlock e b p q) = σ nu') (s : ℤ) :
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex ((toKilled (k := k) n nu nu').obj
        (glDivPowObj (twoBlock e a p q) nu nu' hw s))) (P nu')).1
      (hcompComplex (P nu) (singleComplex ((toKilled (k := k) n (σ nu) (σ nu')).obj
        (glDivPowObj (twoBlock e b p q) (σ nu) (σ nu') hw' s)))).1) := by
  set nu₁ := nu + Udot.wtDiv (glRoot m) [(-e, a, q)] with hnu₁
  have hp : nu₁ + Udot.wtDiv (glRoot m) [(e, a, p)] = nu' := by
    rw [← hw, hnu₁]; simp [Udot.wtDiv, twoBlock]; abel
  have hq' : σ nu + Udot.wtDiv (glRoot m) [(-e, b, q)] = σ nu₁ := by
    have hx : ∀ (r : ℕ) (x : Fin m → ℤ), σ (wordAct (act (glRoot m)) (List.replicate r (-e, a)) x) =
        wordAct (act (glRoot m)) (List.replicate r (-e, b)) (σ x) := fun r x => by
      induction r with
      | zero => rfl
      | succ r ih => exact (hσ _ _).trans (congrArg _ ih)
    have h₁ := wordAct_plainWord (glRoot m) [(-e, a, q)] nu
    have h₂ := wordAct_plainWord (glRoot m) [(-e, b, q)] (σ nu)
    simp [plainWord] at h₁ h₂
    rw [hnu₁, ← h₁, hx, h₂]
  have hS₁ : nu₁ ∈ S := by
    have h₁ := wordAct_plainWord (glRoot m) [(-e, a, q)] nu
    simp [plainWord] at h₁
    rw [hnu₁, ← h₁]
    clear hw hw' hp hq' hnu₁ nu₁ h₁
    induction q with
    | zero => exact hnu
    | succ q ih => exact hS (-e) _ ih
  have hp' : σ nu₁ + Udot.wtDiv (glRoot m) [(e, b, p)] = σ nu' := by
    rw [← hw', ← hq']; simp [Udot.wtDiv, twoBlock]; abel
  obtain ⟨i⟩ := nonempty_glDivPowObj_comp (k := k) [(e, a, p)] [(-e, a, q)] hnu₁.symm hp hw s 0
  obtain ⟨i'⟩ := nonempty_glDivPowObj_comp (k := k) [(e, b, p)] [(-e, b, q)] hq' hp' hw' s 0
  exact nonempty_slide_of_iso
    ((toKilled (k := k) n nu nu').mapIso (i ≪≫ eqToIso (by rw [add_zero]; rfl)))
    ((toKilled (k := k) n (σ nu) (σ nu')).mapIso (i' ≪≫ eqToIso (by rw [add_zero]; rfl)))
    (nonempty_slide_comp (nonempty_slide_block hP hσ hS hinv (-e) q nu nu₁ hnu hnu₁.symm hq' s)
      (nonempty_slide_block hP hσ hS hinv e p nu₁ nu' hS₁ hp hp' 0))

end FoamCat

end
