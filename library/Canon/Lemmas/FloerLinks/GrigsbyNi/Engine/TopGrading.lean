/-
Lemmas only: a layered presentation of a link reads the greatest total Alexander grading.
-/
import Canon.Lemmas.FloerLinks.Detection.Layers.Presentation
import Canon.Lemmas.FloerLinks.GrigsbyNi.Engine.TildeTop
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.MinusHatInvariant
import Canon.Lemmas.Grid.SignedTensorV

/-!
# The top total grading of a link with a layered presentation

Tilde homology and hat homology of a link diagram have the same greatest total Alexander grading,
and that of hat homology is an invariant of the link.  A layered presentation and its half turn
therefore have one top, and as their top states differ by the number of squares of level `0` this
top is half the double grading: in it homology over any field is not zero on any diagram of the
link, and above it there is none.  In particular the double grading is an invariant.

## Main definitions

* `Grid.Diagram.IsTopTotalGrading`

## Main results

* `Grid.Diagram.isTopTotalGrading_univ_iff`: tilde and hat homology have one top.
* `Grid.Diagram.IsTopTotalGrading.of_presents`: invariance.
* `FloerLinks.Detection.LayeredPresentation.exists_isTopTotalGrading`: the engine.
* `FloerLinks.Detection.LayeredPresentation.doubleGrading_congr`
-/

open scoped Manifold
open Metric

namespace Grid.Diagram

variable {n : ℕ}

/-- The greatest total Alexander grading in which homology with the variables of `Z` set to zero
is not zero is `g`. -/
def IsTopTotalGrading (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (g : ℤ) : Prop :=
  (∀ d s, (g : ℚ) < ∑ c, s c → Subsingleton (G.gridHomology k S Z d s)) ∧
    ∃ d s, ∑ c, s c = (g : ℚ) ∧ Nontrivial (G.gridHomology k S Z d s)

variable {G : Diagram n} {k : Type*} [CommRing k] {S : EmptyRectB n → ℤˣ} {g g' : ℤ}

/-- The top is unique. -/
theorem IsTopTotalGrading.unique {Z : Finset (Fin n)} (h : G.IsTopTotalGrading k S Z g)
    (h' : G.IsTopTotalGrading k S Z g') : g = g' := by
  have key : ∀ {a b : ℤ}, G.IsTopTotalGrading k S Z a → G.IsTopTotalGrading k S Z b → b ≤ a :=
    fun {a b} ha hb => by
      obtain ⟨d, s, hs, hne⟩ := hb.2
      by_contra! hlt
      exact not_subsingleton_iff_nontrivial.2 hne (ha.1 d s (by rw [hs]; exact_mod_cast hlt))
  exact le_antisymm (key h' h) (key h h')

/-- **Tilde and hat homology have the same top.** -/
theorem isTopTotalGrading_univ_iff (hS : IsSignFunction k S)
    (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) :
    G.IsTopTotalGrading k S Finset.univ g ↔
      G.IsTopTotalGrading k S (Finset.univ.image u) g := by
  classical
  set Z := Finset.univ.image u
  have hsum : ∀ (s : G.Component → ℚ) (T : Finset (Fin n)),
      ∑ c, (s + ∑ i ∈ T, Pi.single (G.comp i) 1 : G.Component → ℚ) c = ∑ c, s c + T.card := by
    intro s T
    simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp
  -- the hat group in a bidegree is a factor of the tilde group there
  have hfactor : ∀ d s, Subsingleton (G.gridHomology k S Finset.univ d s) →
      Subsingleton (G.gridHomology k S Z d s) := fun d s h => by
    obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction k hS u hu d s
    have h0 : (G.gridHomology k S Z (d + (∅ : Finset (Fin n)).card)
        (s + ∑ i ∈ (∅ : Finset (Fin n)), Pi.single (G.comp i) 1)) =
        G.gridHomology k S Z d s := by simp
    rw [← h0]
    exact subsingleton_factor e.symm.toEquiv.subsingleton ⟨∅, Finset.empty_subset _⟩
  have hzero : ∀ d s, (∀ T : Finset (Fin n), Subsingleton (G.gridHomology k S Z (d + T.card)
      (s + ∑ i ∈ T, Pi.single (G.comp i) 1))) →
        Subsingleton (G.gridHomology k S Finset.univ d s) := fun d s h => by
    obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction k hS u hu d s
    exact @Equiv.subsingleton _ _ e.toEquiv ⟨fun a b => funext fun T => (h T.1).elim _ _⟩
  constructor
  · rintro ⟨h, d, s, hs, hne⟩
    refine ⟨fun d s hlt => hfactor d s (h d s hlt), ?_⟩
    by_contra! hc
    refine not_subsingleton_iff_nontrivial.2 hne (hzero d s fun T => ?_)
    rcases Nat.eq_zero_or_pos T.card with hT | hT
    · exact hc _ _ (by rw [hsum, hs, hT, Nat.cast_zero, add_zero])
    · refine hfactor _ _ (h _ _ ?_)
      rw [hsum, hs]
      exact lt_add_of_pos_right _ (by exact_mod_cast hT)
  · rintro ⟨h, d, s, hs, hne⟩
    refine ⟨fun d s hlt => hzero d s fun T => h _ _ ?_, d, s, hs,
      not_subsingleton_iff_nontrivial.1 fun hc =>
        not_subsingleton_iff_nontrivial.2 hne (hfactor d s hc)⟩
    rw [hsum]
    exact hlt.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- **The top is an invariant of the link.** -/
theorem IsTopTotalGrading.of_presents {l m : ℕ} {G' : Diagram m}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} (hG : G.Presents L)
    (hG' : G'.Presents L) {S₀ : SignAssignment n} (h : G.IsTopTotalGrading k S₀.sign Finset.univ g)
    (S' : SignAssignment m) : G'.IsTopTotalGrading k S'.sign Finset.univ g := by
  classical
  obtain ⟨u, L₁, hL, hLK⟩ := presents_iff_exists_presentsAt.1 hG
  obtain ⟨u', L₁', hL', hLK'⟩ := presents_iff_exists_presentsAt.1 hG'
  let e := (Equiv.ofBijective _ hL.1).symm
  let e' := (Equiv.ofBijective _ hL'.1).symm
  have he : ∀ i, e (G.comp (u i)) = i := (Equiv.ofBijective _ hL.1).symm_apply_apply
  have he' : ∀ i, e' (G'.comp (u' i)) = i := (Equiv.ofBijective _ hL'.1).symm_apply_apply
  have hnext : ∀ {p : ℕ} (D : Diagram p) (i : Fin p), D.comp (D.next i) = D.comp i :=
    fun D i => Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)
  have hmove := lMoveEquiv_of_presentsAt L G G' u u' ⟨L₁, hL, hLK⟩ ⟨L₁', hL', hLK'⟩
    (fun i => e (G.comp i)) (fun i => e' (G'.comp i))
    (fun i => by rw [hnext]) he (fun i => by rw [hnext]) he'
  obtain ⟨-, hhat⟩ := (isMoveInvariant_minusHatEquiv k).of_lMoveEquiv hmove e
    (fun _ => rfl) e' (fun _ => rfl) u he u' he' (S₀.isSignFunction k) (S'.isSignFunction k)
  have himage : ∀ {p : ℕ} (D : Diagram p) (f : D.Component ≃ Fin l) (v : Fin l → Fin p),
      Finset.univ.image (fun c => v (f c)) = Finset.univ.image v := fun D f v => by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hc⟩ => ⟨f c, hc⟩, fun ⟨j, hj⟩ => ⟨f.symm j, by simpa using hj⟩⟩
  rw [isTopTotalGrading_univ_iff (S₀.isSignFunction k) (fun c => u (e c))
    (fun c => e.injective (he (e c))), himage] at h
  rw [isTopTotalGrading_univ_iff (S'.isSignFunction k) (fun c => u' (e' c))
    (fun c => e'.injective (he' (e' c))), himage]
  obtain ⟨h, d, s, hs, hne⟩ := h
  refine ⟨fun d s' hlt => ?_, d, fun c => s (e.symm (e' c)), ?_, ?_⟩
  · obtain ⟨f⟩ := hhat d fun i => s' (e'.symm i)
    rw [show (fun c => s' (e'.symm (e' c))) = s' from
      funext fun c => congrArg s' (e'.symm_apply_apply c)] at f
    have := h d (fun c => s' (e'.symm (e c))) (by
      exact hlt.trans_eq (Equiv.sum_comp (e.trans e'.symm) s').symm)
    exact f.symm.toEquiv.subsingleton
  · rw [← hs]
    exact Equiv.sum_comp (e'.trans e.symm) s
  · obtain ⟨f⟩ := hhat d fun i => s (e.symm i)
    rw [show (fun c => s (e.symm (e c))) = s from
      funext fun c => congrArg s (e.symm_apply_apply c)] at f
    exact f.symm.toEquiv.nontrivial

end Grid.Diagram

namespace FloerLinks.Detection

open Grid Grid.Cubical Grid.Diagram

variable {l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

open Classical in
/-- **The engine.**  A layered presentation has an even double grading `2 g`, and on every diagram
of the link tilde homology over a field is not zero in the total Alexander grading `g` and zero
above it. -/
theorem LayeredPresentation.exists_isTopTotalGrading (P : LayeredPresentation L) (k : Type*)
    [Field k] : ∃ g : ℤ, P.doubleGrading = 2 * g ∧ ∀ {m : ℕ} (G : Grid.Diagram m), G.Presents L →
      ∀ S : SignAssignment m, G.IsTopTotalGrading k S.sign Finset.univ g := by
  obtain ⟨T, σ, a, hT, hσ, h⟩ := P.records.exists_isLayeredSystem P.isCurve P.chain
  have hpos := P.records.sum_sign_ne_zero_of_isExactSide P.injective P.solid P.mem_box P.inner
    P.used hT hσ P.exact_neg
  have hneg := P.records.sum_sign_ne_zero_of_isExactSide (σ := fun t => -σ t) P.injective P.solid
    P.mem_box P.inner P.used hT (fun t p => by simp only [Units.val_neg, neg_mul, hσ t p])
    P.exact_pos
  obtain ⟨start, hstart⟩ := presents_iff_exists_presentsAt.mp P.presents
  have hH : P.diagram.halfTurn.Presents L := presents_iff_exists_presentsAt.mpr ⟨_, hstart.halfTurn⟩
  have hflip : ∀ y : Equiv.Perm (Fin P.size),
      y⁻¹ ∈ topStates T (fun t => -σ t) Set.univ ↔
        y ∈ topStates (fun t => (T t).flipTile) (fun t => -σ t) Set.univ := fun y => by
    simp only [topStates, Set.mem_ofPred_eq, card_tileColumns_flipTile, Set.mem_univ]
  have hneg' : ∑ y ∈ Finset.univ.filter (fun y => y ∈ topStates (fun t => (T t).flipTile)
      (fun t => -σ t) Set.univ), (Equiv.Perm.sign y : ℤ) ≠ 0 := by
    refine fun e => hneg (Eq.trans ?_ e)
    exact Finset.sum_bij' (fun x _ => x⁻¹) (fun x _ => x⁻¹)
      (fun x hx => by simpa [← hflip] using hx) (fun x hx => by simpa [hflip] using hx)
      (fun x _ => inv_inv x) (fun x _ => inv_inv x) fun x _ => by rw [Equiv.Perm.sign_inv]
  obtain ⟨x, hx⟩ := Finset.nonempty_of_sum_ne_zero hpos
  obtain ⟨y, hy⟩ := Finset.nonempty_of_sum_ne_zero hneg'
  replace hx := (Finset.mem_filter.1 hx).2
  replace hy := (Finset.mem_filter.1 hy).2
  obtain ⟨S₀⟩ := nonempty_signAssignment P.size
  have htop : ∀ {m : ℕ} (G : Grid.Diagram m), G.Presents L → ∀ S : SignAssignment m,
      G.IsTopTotalGrading k S.sign Finset.univ (P.diagram.totalAlexander x) :=
    fun G hG S => IsTopTotalGrading.of_presents P.presents hG
      (h.tilde_top hpos hx k S₀) S
  refine ⟨P.diagram.totalAlexander x, ?_, htop⟩
  -- the turned diagram has the same top
  have htopH : P.diagram.halfTurn.IsTopTotalGrading k S₀.sign Finset.univ
      (P.diagram.halfTurn.totalAlexander y) := h.halfTurn.tilde_top hneg' hy k S₀
  have heq := htopH.unique (htop _ hH S₀)
  rw [← inv_inv y, halfTurn_totalAlexander_inv, P.presents.card_eq] at heq
  obtain ⟨c, hc⟩ := h.isTiling.exists_totalAlexander_eq_tiles
  have hdiff : P.diagram.totalAlexander x - P.diagram.totalAlexander y⁻¹ =
      Fintype.card {t // P.level t = 0} := by
    have hy'' := ((hflip y).2 hy).2
    rw [hc, hc, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun t _ => by
        rw [hx.2 t, hy'' t]
        rcases Int.units_eq_one_or (σ t) with e | e <;> simp [e]]
    simp
  rw [Fintype.card_subtype] at hdiff
  simp only [LayeredPresentation.doubleGrading]
  omega

/-- **The double grading is an invariant**: all layered presentations of a link have one. -/
theorem LayeredPresentation.doubleGrading_congr (P P' : LayeredPresentation L) :
    P.doubleGrading = P'.doubleGrading := by
  obtain ⟨g, hg, htop⟩ := P.exists_isTopTotalGrading ℚ
  obtain ⟨g', hg', htop'⟩ := P'.exists_isTopTotalGrading ℚ
  obtain ⟨S⟩ := nonempty_signAssignment P.size
  rw [hg, hg', (htop P.diagram P.presents S).unique (htop' P.diagram P.presents S)]

end FloerLinks.Detection
