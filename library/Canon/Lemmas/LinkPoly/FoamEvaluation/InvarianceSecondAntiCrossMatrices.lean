/-
The matrices from the straight strands to the turnbacks of an antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCross
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiPaths
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeRoundTrip
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceStepRows

/-!
# From the straight strands to the turnbacks, on matrices

The step from the straight strands to the square, the steps down at the two crossings and the
circle with dots taken out make a matrix whose entries are sums over the pigment of the circle.
The same steps backwards give such sums too.  The weights of the two ways square to known numbers
times the quotient of the numbers of the two ends, and the products of the sums are eigenvalues,
hence polynomials.  So with fewer dots than pigments minus two the matrix is zero.

* `GlFoam.DrawnDiagram.membrane_fourth_power`: the weight of a step at a crossing.
* `GlFoam.DrawnDiagram.IsAntiBigon.exists_trace_entries`: the weights on one way.
* `GlFoam.DrawnDiagram.IsAntiBigon.straight_fall_cap_eq_zero`: the vanishing.
-/

namespace GlFoam

open LinkPoly.FoamEvaluation

/-- A product of two matrices twice, as a sum over the three indices between. -/
theorem mul₄_apply {R α β γ δ ε : Type*} [CommRing R] [Fintype β] [Fintype γ] [Fintype δ]
    (A : Matrix α β R) (B : Matrix β γ R) (C : Matrix γ δ R) (E : Matrix δ ε R) (i : α) (j : ε) :
    (A * B * (C * E)) i j =
      ∑ z : β × γ × δ, A i z.1 * B z.1 z.2.1 * C z.2.1 z.2.2 * E z.2.2 j := by
  rw [Matrix.mul_assoc A]
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_congr rfl fun d _ => by ring

/-- Squares of weights on a way multiply. -/
theorem fourth_power_chain {K : Type*} [CommRing K] {x y a b c s t : K}
    (h₁ : (x ^ 2 * a) ^ 2 = s * b ^ 2) (h₂ : (y ^ 2 * b) ^ 2 = t * c ^ 2) :
    ((x * y) ^ 2 * a) ^ 2 = s * t * c ^ 2 := by
  linear_combination y ^ 4 * h₁ + s * h₂

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ}

open Classical in
/-- **The weight of a step at a crossing**, with `a` and `e` on the strands that come in. -/
theorem membrane_fourth_power {r r' : D.State} {x : Fin D.numCrossings} {l : Bool}
    {P : Fin 4 → ℝ × ℝ} (hD : ∀ e, D.colour e = 1)
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
    (hP : P = ![D.node x 5, D.node x 4, D.node x 7, D.node x 6] ∨
      P = ![D.node x 6, D.node x 7, D.node x 4, D.node x 5])
    (hc : (r x : ℕ) = 0 ∧ (r' x : ℕ) = 1 ∨ (r x : ℕ) = 1 ∧ (r' x : ℕ) = 0)
    {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin (D.resolution r').numEdges → Finset (Fin N)}
    (hγ : (D.resolution r).IsColouring γ) (hγ' : (D.resolution r').IsColouring γ') {p : Fin N}
    (hch : D.IsPigmentChange p (D.pieceThickness r) (D.pieceThickness r') (D.pieceColour r γ)
      (D.pieceColour r' γ'))
    {a e : Fin N} (hae : a ≠ e) (ha : D.pieceColour r γ (.inr (x, bigonEntry !l)) = {a})
    (he : D.pieceColour r γ (.inr (x, bigonEntry l)) = {e}) :
    (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab γ γ' ^ 2 *
        FoamBetween.webSquare γ) ^ 2 =
      diagonal ℤ a e ^ 2 * FoamBetween.webSquare γ' ^ 2 := by
  have hr := D.isThinning_pieceThickness r
  have hr' := D.isThinning_pieceThickness r'
  have hne : D.pieceThickness r' (.inr (x, 4)) ≠ D.pieceThickness r (.inr (x, 4)) := by
    rcases hc with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;>
      simp [pieceThickness_smooth hD h0, pieceThickness_crossing hD h1]
  have hW := isPieceStep_membrane (N := N) hs hne
  obtain ⟨cW, hb, ht, -⟩ :=
    D.exists_stepColouring (hs := hs) hγ hγ' (isPigmentChange_pieceThickness_iff.1 hch)
  have hb' : (FoamBetween.membrane hs).toSlab.bottomPigments cW = γ := hb
  have ht' : (FoamBetween.membrane hs).toSlab.topPigments cW = γ' := ht
  have hfb : FoamBetween.IsFillable γ := hr.isFillable γ hγ
  have hft : FoamBetween.IsFillable γ' := hr'.isFillable γ' hγ'
  have k := SlabFoam.transferWeight_sq (FoamBetween.membrane hs).toSlab cW
    (hb'.symm ▸ hfb) (ht'.symm ▸ hft)
  have hval : SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab γ γ' =
      SlabFoam.transferWeight (FoamBetween.membrane hs).toSlab cW := by
    rw [← hb', ← ht']
    exact hW.colourMatrix_eq cW
  rw [hb', ht', ← hval] at k
  have sq : ∀ p q : Fin N, algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ)
      (MvPolynomial.X (min p q) - MvPolynomial.X (max p q)) ^ 2 = diagonal ℤ p q ^ 2 := by
    intro p q
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
      rfl
    · rw [min_eq_right h, max_eq_left h, diagonal, ← neg_sub (MvPolynomial.X p) (MvPolynomial.X q),
        map_neg, neg_sq]
  have hw : Colouring.squareWeight (F := membraneFoam hs) cW ^ 2 = diagonal ℤ a e ^ 2 := by
    cases l
    · rw [squareWeight_membrane hD hs hP hc cW hae.symm (by rw [hb]; exact he)
        (by rw [hb]; exact ha), sq]
      simp only [diagonal]
      rw [← neg_sub (MvPolynomial.X a) (MvPolynomial.X e), map_neg, neg_sq]
    · rw [squareWeight_membrane hD hs hP hc cW hae (by rw [hb]; exact ha)
        (by rw [hb]; exact he), sq]
  rw [k, mul_pow]
  exact congrArg (· * _) hw

namespace IsAntiBigon

variable {A B : Fin D.numCrossings} {l : Bool} (h : D.IsAntiBigon A B l)
  (hD : ∀ e, D.colour e = 1) {r₁ r r₀ : D.State} (hA : (r₁ A : ℕ) = 1)
  (hB : (r₁ B : ℕ) = 1) (hneB : ∀ d, d ≠ B → r d = r₁ d) (hB' : (r B : ℕ) = 0)
  (hneA : ∀ d, d ≠ A → r₀ d = r d) (hA' : (r₀ A : ℕ) = 0)
  {Γ W : PlaneWeb} {left left' : Bool}
  (hs : IsCycleStep Γ (D.resolution r₁) 2 (D.bigonLoop l true A B) left)
  (h0 : IsCycleStep W (D.resolution r₀) 1 (D.bigonLoop l false A B) left')
  {P₁ P₂ Q₁ Q₂ : Fin 4 → ℝ × ℝ}
  (hfB : IsSquareStep (D.resolution r₁) (D.resolution r) P₁)
  (hrB : IsSquareStep (D.resolution r) (D.resolution r₁) P₂)
  (hfA : IsSquareStep (D.resolution r) (D.resolution r₀) Q₁)
  (hrA : IsSquareStep (D.resolution r₀) (D.resolution r) Q₂)
  (hP₁ : P₁ = ![D.node B 5, D.node B 4, D.node B 7, D.node B 6] ∨
    P₁ = ![D.node B 6, D.node B 7, D.node B 4, D.node B 5])
  (hP₂ : P₂ = ![D.node B 5, D.node B 4, D.node B 7, D.node B 6] ∨
    P₂ = ![D.node B 6, D.node B 7, D.node B 4, D.node B 5])
  (hQ₁ : Q₁ = ![D.node A 5, D.node A 4, D.node A 7, D.node A 6] ∨
    Q₁ = ![D.node A 6, D.node A 7, D.node A 4, D.node A 5])
  (hQ₂ : Q₂ = ![D.node A 5, D.node A 4, D.node A 7, D.node A 6] ∨
    Q₂ = ![D.node A 6, D.node A 7, D.node A 4, D.node A 5])
  (hfΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ)
  (hfW : ∀ γ : Fin W.numEdges → Finset (Fin N), W.IsColouring γ → FoamBetween.IsFillable γ)

include h hD hA hB hneB hB' hneA hA' hP₁ hP₂ hQ₁ hQ₂ hfΓ hfW in
open Classical in
/-- **The weights on one way**, there with `k` dots on the circle and back with `k` dots. -/
theorem exists_trace_entries {v : Fin Γ.numEdges → Finset (Fin N)}
    {g : Fin W.numEdges → Finset (Fin N)} {a e : Fin N} {κ₁ κ : D.Piece → Finset (Fin N)}
    (t : CircleTrace (r := r) hs h0 κ₁ κ v g e)
    (ha : κ₁ (.inr (A, bigonEntry !l)) = {a}) :
    ∃ (m₁ : Fin (D.resolution r₁).numEdges → Finset (Fin N))
      (m : Fin (D.resolution r).numEdges → Finset (Fin N))
      (m₀ : Fin (D.resolution r₀).numEdges → Finset (Fin N))
      (u w : RatFun (Fin N) ℤ),
      D.pieceColour r₁ m₁ = κ₁ ∧ D.pieceColour r m = κ ∧
      (∀ x ∈ D.bigonPieces l false A B, D.pieceColour r₀ m₀ x = {e}) ∧
      (∀ k, SlabFoam.colourMatrix N (hs.slab 1) v m₁ *
          SlabFoam.colourMatrix N (FoamBetween.membrane hfB).toSlab m₁ m *
          SlabFoam.colourMatrix N (FoamBetween.membrane hfA).toSlab m m₀ *
          SlabFoam.colourMatrix N (h0.symm.slab (dotPower k)) m₀ g =
        u * algebraMap _ (RatFun (Fin N) ℤ) (MvPolynomial.X e : MvPolynomial (Fin N) ℤ) ^ k) ∧
      (∀ k, SlabFoam.colourMatrix N (h0.slab (dotPower k)) g m₀ *
          SlabFoam.colourMatrix N (FoamBetween.membrane hrA).toSlab m₀ m *
          SlabFoam.colourMatrix N (FoamBetween.membrane hrB).toSlab m m₁ *
          SlabFoam.colourMatrix N (hs.symm.slab 1) m₁ v =
        w * algebraMap _ (RatFun (Fin N) ℤ) (MvPolynomial.X e : MvPolynomial (Fin N) ℤ) ^ k) ∧
      (u * ∏ j ∈ ((Finset.univ : Finset (Fin N)).erase a).erase e, diagonal ℤ e j) ^ 4 =
        (∏ j ∈ (Finset.univ : Finset (Fin N)).erase a, diagonal ℤ a j) ^ 2 *
          (FoamBetween.webSquare g ^ 2 / FoamBetween.webSquare v ^ 2) ∧
      (u * w * (∏ j ∈ ((Finset.univ : Finset (Fin N)).erase a).erase e, diagonal ℤ e j) ^ 2) ^ 2 =
        (∏ j ∈ (Finset.univ : Finset (Fin N)).erase a, diagonal ℤ a j) ^ 2 := by
  obtain ⟨a', hae, wa, -, we, we', wb⟩ :=
    h.trace_sides hD hA hB hneB hB' hneA hA' hs h0 t
  obtain rfl : a = a' := Finset.singleton_injective (ha.symm.trans wa)
  obtain ⟨c, y, p, q, rfl, rfl, hy, rfl, hκ, h₁, h₂⟩ := t
  obtain ⟨⟨hrA₁, hrB₁⟩, hrA', hrB'⟩ := rung_descent hD hA hB hA' (h.smoothed_other hB' hneA)
  have hr₁ := D.isThinning_pieceThickness r₁
  have hr := D.isThinning_pieceThickness r
  have hr₀ := D.isThinning_pieceThickness r₀
  have hrA₂ : (r A : ℕ) = 1 := by
    rw [hneB A h.ne]
    exact hA
  set m₁ := (hs.slab 1).topPigments c
  set m₀ := (h0.slab 1).topPigments y
  set v := (hs.slab 1).bottomPigments c
  set g := (h0.slab 1).bottomPigments y
  set m : Fin (D.resolution r).numEdges → Finset (Fin N) := fun k => κ (D.pieceAt r k)
  have hm : (D.resolution r).IsColouring m :=
    (D.isColouring_pieces_iff hκ.card).2 hκ.flow
  have em : D.pieceColour r m = κ := D.pieceColour_comp hκ.card
  rw [← em] at h₁ h₂
  have hm₁ : (D.resolution r₁).IsColouring m₁ := (hs.slab 1).isColouring_topPigments c
  have hm₀ : (D.resolution r₀).IsColouring m₀ := (h0.slab 1).isColouring_topPigments y
  have hv : Γ.IsColouring v := (hs.slab 1).isColouring_bottomPigments c
  have hg : W.IsColouring g := (h0.slab 1).isColouring_bottomPigments y
  -- the pigments at the crossings
  obtain ⟨a'', e'', -, hS, ha'', -, -, he'', -, hσ⟩ := h.straight_square hD hA hB hs c
    (straightAt_of_change hD hB hB' hκ (em ▸ h₁))
  obtain rfl : a = a'' := Finset.singleton_injective (wa.symm.trans ha'')
  obtain rfl : e = e'' := Finset.singleton_injective (we.symm.trans he'')
  obtain ⟨e₀, he₀, hall, hσ₀⟩ := h.smoothed_colouring hD hrA' hrB' h0 1 y
  obtain rfl : e = e₀ := Finset.singleton_injective (hy.symm.trans he₀)
  have keep : ∀ {s s' : D.State} {x : Fin D.numCrossings} {j : Fin 8} {p : Fin N}
      {α β : D.Piece → Finset (Fin N)},
      D.IsPigmentChange p (D.pieceThickness s) (D.pieceThickness s') α β →
      ((s x : ℕ) = 1 ∧ (s' x : ℕ) = 0 ∨ s x = s' x) → (j = 0 ∨ j = 1) →
      β (.inr (x, j)) = α (.inr (x, j)) := by
    intro s s' x j p α β hch hx hj
    refine hch.eq_of_eq ?_
    rcases hx with ⟨hx, hx'⟩ | hx
    · rcases hj with rfl | rfl <;>
        simp [pieceThickness_crossing hD hx, pieceThickness_smooth hD hx']
    · simp [pieceThickness, rung, hx]
  have entry : ∀ l : Bool, bigonEntry l = 0 ∨ bigonEntry l = 1 := by decide
  have wA : ∀ l', D.pieceColour r m (.inr (A, bigonEntry l')) =
      D.pieceColour r₁ m₁ (.inr (A, bigonEntry l')) := fun l' =>
    keep h₁ (.inr (hneB A h.ne).symm) (entry l')
  have wB : ∀ l', D.pieceColour r m (.inr (B, bigonEntry l')) =
      D.pieceColour r₁ m₁ (.inr (B, bigonEntry l')) := fun l' =>
    keep h₁ (.inl ⟨hB, hB'⟩) (entry l')
  have wA₀ : ∀ l', D.pieceColour r₀ m₀ (.inr (A, bigonEntry l')) =
      D.pieceColour r₁ m₁ (.inr (A, bigonEntry l')) := fun l' =>
    (keep h₂ (.inl ⟨hrA₂, hA'⟩) (entry l')).trans (wA l')
  -- the step from the straight strands
  obtain ⟨c', hb', ht', -⟩ := hs.symm.exists_colouring 1 hm₁ hv (hs.card_membrane c)
    (hs.isPigmentStep 1 c).rev
  have eX := hs.colourMatrix_eq 1 c
  have eX' := hs.symm.colourMatrix_eq 1 c'
  rw [hb', ht'] at eX'
  simp only [OneMemClass.coe_one, map_one, one_mul] at eX eX'
  have kX := SlabFoam.transferWeight_sq (hs.slab 1) c (hfΓ v hv) (hr₁.isFillable m₁ hm₁)
  have kX' := SlabFoam.transferWeight_sq (hs.symm.slab 1) c'
    (hb' ▸ hr₁.isFillable m₁ hm₁) (ht' ▸ hfΓ v hv)
  rw [hb', ht'] at kX'
  erw [hs.squareWeight_symm 1 1 hb' ht'] at kX'
  rw [← eX] at kX
  rw [← eX'] at kX'
  replace kX := (congrArg (· ^ 2) kX).trans (mul_pow _ _ 2)
  replace kX' := (congrArg (· ^ 2) kX').trans (mul_pow _ _ 2)
  erw [hσ] at kX kX'
  -- the circle
  obtain ⟨y₁, hy₁b, hy₁t, hy₁m, eC⟩ := h0.exists_colourMatrix_eq hg hm₀ (hfW g hg)
    (hr₀.isFillable m₀ hm₀) (hy ▸ h0.isPigmentStep 1 y)
  obtain rfl : y = y₁ := h0.colouring_eq_of_bottom 1 hy₁b.symm (hy.trans hy₁m.symm)
  obtain ⟨y', hy'b, hy't, -, eC'⟩ := h0.symm.exists_colourMatrix_eq hm₀ hg
    (hr₀.isFillable m₀ hm₀) (hfW g hg) (a := e) (hy ▸ h0.isPigmentStep 1 y).rev
  have kC := SlabFoam.transferWeight_sq (h0.slab 1) y (hfW g hg) (hr₀.isFillable m₀ hm₀)
  have kC' := SlabFoam.transferWeight_sq (h0.symm.slab 1) y'
    (hy'b ▸ hr₀.isFillable m₀ hm₀) (hy't ▸ hfW g hg)
  rw [hy'b, hy't] at kC'
  erw [h0.squareWeight_symm 1 1 hy'b hy't] at kC'
  replace kC := (congrArg (· ^ 2) kC).trans (mul_pow _ _ 2)
  replace kC' := (congrArg (· ^ 2) kC').trans (mul_pow _ _ 2)
  erw [hσ₀] at kC kC'
  -- the crossings
  have kF := membrane_fourth_power (l := l) hD hfB hP₁ (.inr ⟨hB, hB'⟩) hm₁ hm h₁ hae wb we'
  have kF' := membrane_fourth_power (l := l) hD hrB hP₂ (.inl ⟨hB', hB⟩) hm hm₁ h₁.symm hae
    ((wB _).trans wb) ((wB _).trans we')
  have kG := membrane_fourth_power (l := l) hD hfA hQ₁ (.inr ⟨hrA₂, hA'⟩) hm hm₀ h₂ hae
    ((wA _).trans wa) ((wA _).trans we)
  have kG' := membrane_fourth_power (l := l) hD hrA hQ₂ (.inl ⟨hA', hrA₂⟩) hm₀ hm h₂.symm hae
    ((wA₀ _).trans wa) ((wA₀ _).trans we)
  have hu := fourth_power_chain (fourth_power_chain (fourth_power_chain kX kF) kG) kC'
  have hw := fourth_power_chain (fourth_power_chain (fourth_power_chain kC kG') kF') kX'
  refine ⟨m₁, m, m₀, SlabFoam.colourMatrix N (hs.slab 1) v m₁ *
      SlabFoam.colourMatrix N (FoamBetween.membrane hfB).toSlab m₁ m *
      SlabFoam.colourMatrix N (FoamBetween.membrane hfA).toSlab m m₀ *
      SlabFoam.transferWeight (h0.symm.slab 1) y',
    SlabFoam.transferWeight (h0.slab 1) y *
      SlabFoam.colourMatrix N (FoamBetween.membrane hrA).toSlab m₀ m *
      SlabFoam.colourMatrix N (FoamBetween.membrane hrB).toSlab m m₁ *
      SlabFoam.colourMatrix N (hs.symm.slab 1) m₁ v,
    rfl, em, hall, fun k => ?_, fun k => ?_, ?_⟩
  · rw [eC' (dotPower k), rename_dotPower, map_pow, mul_comm (_ ^ k), ← mul_assoc]
  · rw [eC (dotPower k), rename_dotPower, map_pow]
    ring!
  -- the numbers
  set u := SlabFoam.colourMatrix N (hs.slab 1) v m₁ *
    SlabFoam.colourMatrix N (FoamBetween.membrane hfB).toSlab m₁ m *
    SlabFoam.colourMatrix N (FoamBetween.membrane hfA).toSlab m m₀ *
    SlabFoam.transferWeight (h0.symm.slab 1) y'
  set w := SlabFoam.transferWeight (h0.slab 1) y *
    SlabFoam.colourMatrix N (FoamBetween.membrane hrA).toSlab m₀ m *
    SlabFoam.colourMatrix N (FoamBetween.membrane hrB).toSlab m m₁ *
    SlabFoam.colourMatrix N (hs.symm.slab 1) m₁ v
  have hv0 := (FoamBetween.webSquare_ne_zero_iff v).2 (hfΓ v hv)
  have hg0 := (FoamBetween.webSquare_ne_zero_iff g).2 (hfW g hg)
  set S := (Finset.univ : Finset (Fin N)).erase a with hSdef
  have hmem : e ∈ S := Finset.mem_erase.2 ⟨hae.symm, Finset.mem_univ e⟩
  have hpair : ({a, e} : Finset (Fin N))ᶜ = S.erase e := by
    ext j
    simp [hSdef, and_comm]
  have hcircle : ({e} : Finset (Fin N))ᶜ = insert a (S.erase e) := by
    ext j
    by_cases hj : j = a
    · simp [hj, hae]
    · simp [hSdef, hj]
  have hna : a ∉ S.erase e := by simp [hSdef]
  rw [hpair, hcircle, Finset.prod_insert hna, Finset.prod_div_distrib] at hu hw
  have hD' : (∏ j ∈ S, diagonal ℤ a j) = diagonal ℤ a e * ∏ j ∈ S.erase e, diagonal ℤ a j :=
    (Finset.mul_prod_erase S _ hmem).symm
  have hswap : diagonal ℤ e a ^ 2 = diagonal ℤ a e ^ 2 := by
    simp only [diagonal]
    rw [← neg_sub (MvPolynomial.X a) (MvPolynomial.X e), map_neg, neg_sq]
  set E := ∏ j ∈ S.erase e, diagonal ℤ e j with hE
  set Q := ∏ j ∈ S.erase e, diagonal ℤ a j
  set d := diagonal ℤ a e
  have hE0 : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj =>
    diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hj).1.symm
  have hd0 : d ≠ 0 := diagonal_ne_zero (R := ℤ) hae
  simp only [inv_pow, div_pow, mul_pow (diagonal ℤ e a) E 2, hswap] at hu hw
  have h4 : (u * E) ^ 4 * FoamBetween.webSquare v ^ 2 =
      (∏ j ∈ S, diagonal ℤ a j) ^ 2 * FoamBetween.webSquare g ^ 2 := by
    rw [hD']
    field_simp at hu ⊢
    linear_combination hu
  have h4' : (w * E) ^ 4 * FoamBetween.webSquare g ^ 2 =
      (∏ j ∈ S, diagonal ℤ a j) ^ 2 * FoamBetween.webSquare v ^ 2 := by
    rw [hD']
    field_simp at hw ⊢
    linear_combination hw
  refine ⟨?_, sq_eq_of_pow_four_eq ?_⟩
  · rw [← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hv0)]
    exact h4
  · refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hv0) (pow_ne_zero 2 hg0)) ?_
    linear_combination ((w * E) ^ 4 * FoamBetween.webSquare g ^ 2) * h4 +
      ((∏ j ∈ S, diagonal ℤ a j) ^ 2 * FoamBetween.webSquare g ^ 2) * h4'

include h hD hA hB hB' hneA hA' in
/-- A way down gives colourings on it. -/
theorem exists_trace_of_steps {v : Fin Γ.numEdges → Finset (Fin N)}
    {g : Fin W.numEdges → Finset (Fin N)} {m₁ : Fin (D.resolution r₁).numEdges → Finset (Fin N)}
    {m : Fin (D.resolution r).numEdges → Finset (Fin N)}
    {m₀ : Fin (D.resolution r₀).numEdges → Finset (Fin N)}
    (hm : (D.resolution r).IsColouring m) {p q : Fin N}
    (h₁ : D.IsPigmentChange p (D.pieceThickness r₁) (D.pieceThickness r) (D.pieceColour r₁ m₁)
      (D.pieceColour r m))
    (h₂ : D.IsPigmentChange q (D.pieceThickness r) (D.pieceThickness r₀) (D.pieceColour r m)
      (D.pieceColour r₀ m₀))
    (hc : ∃ c : Colouring N hs.foam,
      (hs.slab 1).bottomPigments c = v ∧ (hs.slab 1).topPigments c = m₁)
    (hy : ∃ y : Colouring N h0.foam,
      (h0.slab 1).bottomPigments y = g ∧ (h0.slab 1).topPigments y = m₀) :
    ∃ e, CircleTrace (r := r) hs h0 (D.pieceColour r₁ m₁) (D.pieceColour r m) v g e ∧
      ∀ x ∈ D.bigonPieces l false A B, D.pieceColour r₀ m₀ x = {e} := by
  obtain ⟨c, hcb, rfl⟩ := hc
  obtain ⟨y, hyb, rfl⟩ := hy
  obtain ⟨e, he, hall, -⟩ := h.smoothed_colouring hD
    (rung_descent hD hA hB hA' (h.smoothed_other hB' hneA)).2.1
    (rung_descent hD hA hB hA' (h.smoothed_other hB' hneA)).2.2 h0 1 y
  exact ⟨e, ⟨c, y, p, q, hcb, hyb, he, rfl, isPieceColouring_of_isColouring hm, h₁, h₂⟩, hall⟩

open Classical in
omit hP₁ hP₂ hQ₁ hQ₂ hfΓ hfW in
/-- An entry of a cycle step comes from a colouring of it. -/
theorem exists_colouring_of_ne_zero {n m : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ}
    {left : Bool} (hc : IsCycleStep Γ Γ' m P left) {Q : MvPolynomial.symmetricSubalgebra (Fin m) ℤ}
    {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (hne : SlabFoam.colourMatrix N (hc.slab Q) γ γ' ≠ 0) :
    ∃ c : Colouring N hc.foam, (hc.slab 1).bottomPigments c = γ ∧
      (hc.slab 1).topPigments c = γ' := by
  obtain ⟨c, hc', -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hc').2
  exact ⟨c, rfl, rfl⟩

open Classical in
omit hP₁ hP₂ hQ₁ hQ₂ hfΓ hfW in
/-- An entry of the step back comes from a colouring of the step. -/
theorem exists_colouring_of_symm_ne_zero {n m : ℕ} [NeZero n] {Γ Γ' : PlaneWeb}
    {P : Fin n → ℝ × ℝ} {left : Bool} (hc : IsCycleStep Γ Γ' m P left)
    {Q : MvPolynomial.symmetricSubalgebra (Fin m) ℤ}
    {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (hne : SlabFoam.colourMatrix N (hc.symm.slab Q) γ' γ ≠ 0) :
    ∃ c : Colouring N hc.foam, (hc.slab 1).bottomPigments c = γ ∧
      (hc.slab 1).topPigments c = γ' := by
  obtain ⟨c', rfl, rfl⟩ := exists_colouring_of_ne_zero hc.symm hne
  obtain ⟨c, hb, ht, -⟩ := hc.exists_colouring 1 ((hc.symm.slab 1).isColouring_topPigments c')
    ((hc.symm.slab 1).isColouring_bottomPigments c') (hc.symm.card_membrane c')
    (isPigmentStep_rev_iff.1 (hc.symm.isPigmentStep 1 c'))
  exact ⟨c, hb, ht⟩

include h hD hA hB hneB hB' hneA hA' hP₁ hP₂ hQ₁ hQ₂ hfW hrA hrB in
open Classical in
/-- **From the straight strands to the turnbacks nothing is left below the top.** -/
theorem straight_fall_cap_eq_zero (hspl : HasIntegralSplitting N Γ) {d d' : ℤ} {δ δ' : ℕ → ℤ}
    (hd : SlabFoam.HasWeightDegree N (hs.slab 1) d)
    (hd' : SlabFoam.HasWeightDegree N (hs.symm.slab 1) d')
    (hδ : ∀ j, SlabFoam.HasWeightDegree N (h0.slab (dotPower j)) (δ j))
    (hδ' : ∀ j, SlabFoam.HasWeightDegree N (h0.symm.slab (dotPower j)) (δ' j))
    {k : ℕ} (hk : k + 2 < N) :
    colourBlock (SlabFoam.colourMatrix N (hs.slab 1)) *
        colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hfB).toSlab) *
      (colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hfA).toSlab) *
        colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower k)))) = 0 := by
  have hfΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ :=
    fun γ hγ => hspl.isFillable hγ
  have hr₁ : ∀ γ : Fin (D.resolution r₁).numEdges → Finset (Fin N),
      (D.resolution r₁).IsColouring γ → FoamBetween.IsFillable γ :=
    (D.isThinning_pieceThickness r₁).isFillable
  have hr : ∀ γ : Fin (D.resolution r).numEdges → Finset (Fin N),
      (D.resolution r).IsColouring γ → FoamBetween.IsFillable γ :=
    (D.isThinning_pieceThickness r).isFillable
  have hr₀ : ∀ γ : Fin (D.resolution r₀).numEdges → Finset (Fin N),
      (D.resolution r₀).IsColouring γ → FoamBetween.IsFillable γ :=
    (D.isThinning_pieceThickness r₀).isFillable
  have hB₄ : D.pieceThickness r (.inr (B, 4)) ≠ D.pieceThickness r₁ (.inr (B, 4)) := by
    simp [pieceThickness_smooth hD hB', pieceThickness_crossing hD hB]
  have hrA₂ : (r A : ℕ) = 1 := by
    rw [hneB A h.ne]
    exact hA
  have hA₄ : D.pieceThickness r₀ (.inr (A, 4)) ≠ D.pieceThickness r (.inr (A, 4)) := by
    simp [pieceThickness_smooth hD hA', pieceThickness_crossing hD hrA₂]
  -- the entries as sums
  set L : ℕ → (Fin Γ.numEdges → Finset (Fin N)) → (Fin W.numEdges → Finset (Fin N)) →
      RatFun (Fin N) ℤ := fun j v g => (SlabFoam.colourMatrix N (hs.slab 1) *
        SlabFoam.colourMatrix N (FoamBetween.membrane hfB).toSlab *
      (SlabFoam.colourMatrix N (FoamBetween.membrane hfA).toSlab *
        SlabFoam.colourMatrix N (h0.symm.slab (dotPower j)))) v g with hL
  set U : ℕ → (Fin W.numEdges → Finset (Fin N)) → (Fin Γ.numEdges → Finset (Fin N)) →
      RatFun (Fin N) ℤ := fun j g v => (SlabFoam.colourMatrix N (h0.slab (dotPower j)) *
        SlabFoam.colourMatrix N (FoamBetween.membrane hrA).toSlab *
      (SlabFoam.colourMatrix N (FoamBetween.membrane hrB).toSlab *
        SlabFoam.colourMatrix N (hs.symm.slab 1))) g v with hU
  have path : ∀ {v g} {m₁ : Fin (D.resolution r₁).numEdges → Finset (Fin N)}
      {m : Fin (D.resolution r).numEdges → Finset (Fin N)}
      {m₀ : Fin (D.resolution r₀).numEdges → Finset (Fin N)} {j : ℕ},
      SlabFoam.colourMatrix N (hs.slab 1) v m₁ *
          SlabFoam.colourMatrix N (FoamBetween.membrane hfB).toSlab m₁ m *
          SlabFoam.colourMatrix N (FoamBetween.membrane hfA).toSlab m m₀ *
          SlabFoam.colourMatrix N (h0.symm.slab (dotPower j)) m₀ g ≠ 0 ∨
        SlabFoam.colourMatrix N (h0.slab (dotPower j)) g m₀ *
          SlabFoam.colourMatrix N (FoamBetween.membrane hrA).toSlab m₀ m *
          SlabFoam.colourMatrix N (FoamBetween.membrane hrB).toSlab m m₁ *
          SlabFoam.colourMatrix N (hs.symm.slab 1) m₁ v ≠ 0 →
      ∃ e, CircleTrace (r := r) hs h0 (D.pieceColour r₁ m₁) (D.pieceColour r m) v g e ∧
        ∀ x ∈ D.bigonPieces l false A B, D.pieceColour r₀ m₀ x = {e} := by
    intro v g m₁ m m₀ j hne
    rcases hne with hne | hne <;> simp only [mul_ne_zero_iff] at hne <;>
      obtain ⟨⟨⟨n₁, n₂⟩, n₃⟩, n₄⟩ := hne
    · obtain ⟨-, hm, p, hp⟩ := (isPieceStep_membrane (N := N) hfB hB₄).exists_of_ne_zero n₂
      obtain ⟨-, -, q, hq⟩ := (isPieceStep_membrane (N := N) hfA hA₄).exists_of_ne_zero n₃
      erw [webColour_pieceThickness, webColour_pieceThickness] at hp hq
      exact h.exists_trace_of_steps hD hA hB hB' hneA hA' hs h0 hm hp hq
        (exists_colouring_of_ne_zero hs n₁) (exists_colouring_of_symm_ne_zero h0 n₄)
    · obtain ⟨hm, -, p, hp⟩ := (isPieceStep_membrane (N := N) hrB hB₄.symm).exists_of_ne_zero n₃
      obtain ⟨-, -, q, hq⟩ := (isPieceStep_membrane (N := N) hrA hA₄.symm).exists_of_ne_zero n₂
      erw [webColour_pieceThickness, webColour_pieceThickness] at hp hq
      exact h.exists_trace_of_steps hD hA hB hB' hneA hA' hs h0 hm hp.symm hq.symm
        (exists_colouring_of_symm_ne_zero hs n₄) (exists_colouring_of_ne_zero h0 n₁)
  have none : ∀ (v : Fin Γ.numEdges → Finset (Fin N)) (g : Fin W.numEdges → Finset (Fin N)),
      (∀ κ₁ κ e, ¬ CircleTrace (r := r) hs h0 κ₁ κ v g e) →
      ∀ j, L j v g = 0 ∧ U j g v = 0 := by
    intro v g hno j
    constructor
    · simp only [hL, mul₄_apply]
      exact Finset.sum_eq_zero fun z _ => by_contra fun hne => by
        obtain ⟨e, t, -⟩ := path (.inl hne)
        exact hno _ _ e t
    · simp only [hU, mul₄_apply]
      exact Finset.sum_eq_zero fun z _ => by_contra fun hne => by
        obtain ⟨e, t, -⟩ := path (.inr hne)
        exact hno _ _ e t
  have some' : ∀ (v : Fin Γ.numEdges → Finset (Fin N)) (g : Fin W.numEdges → Finset (Fin N))
      (κ₁ κ : D.Piece → Finset (Fin N)) (e₁ : Fin N), CircleTrace (r := r) hs h0 κ₁ κ v g e₁ →
      ∃ (a : Fin N) (u w : Fin N → RatFun (Fin N) ℤ),
        (∀ j, L j v g = ∑ e ∈ (Finset.univ : Finset (Fin N)).erase a,
          u e * algebraMap _ (RatFun (Fin N) ℤ) (MvPolynomial.X e : MvPolynomial (Fin N) ℤ) ^ j) ∧
        (∀ j, U j g v = ∑ e ∈ (Finset.univ : Finset (Fin N)).erase a,
          w e * algebraMap _ (RatFun (Fin N) ℤ) (MvPolynomial.X e : MvPolynomial (Fin N) ℤ) ^ j) ∧
        ∀ e ∈ (Finset.univ : Finset (Fin N)).erase a,
          (u e * ∏ j ∈ ((Finset.univ : Finset (Fin N)).erase a).erase e, diagonal ℤ e j) ^ 4 =
            (∏ j ∈ (Finset.univ : Finset (Fin N)).erase a, diagonal ℤ a j) ^ 2 *
              (FoamBetween.webSquare g ^ 2 / FoamBetween.webSquare v ^ 2) ∧
          (u e * w e *
              (∏ j ∈ ((Finset.univ : Finset (Fin N)).erase a).erase e, diagonal ℤ e j) ^ 2) ^ 2 =
            (∏ j ∈ (Finset.univ : Finset (Fin N)).erase a, diagonal ℤ a j) ^ 2 := by
    intro v g κ₁ κ e₁ t
    obtain ⟨a, wa, hiff⟩ := h.exists_trace_pigment hD hA hB hneB hB' hneA hA' hs h0 t
    have each : ∀ e ∈ (Finset.univ : Finset (Fin N)).erase a, ∃ κ₁' κ',
        CircleTrace (r := r) hs h0 κ₁' κ' v g e := fun e he =>
      (hiff e).1 (Finset.mem_erase.1 he).1
    choose! K₁ K ht using each
    have outer : ∀ e ∈ (Finset.univ : Finset (Fin N)).erase a,
        K₁ e (.inr (A, bigonEntry !l)) = {a} := by
      intro e he
      obtain ⟨a', wa', hiff'⟩ :=
        h.exists_trace_pigment hD hA hB hneB hB' hneA hA' hs h0 (ht e he)
      rw [wa', Finset.singleton_inj]
      by_contra hne
      exact (hiff a).2 ((hiff' a).1 (Ne.symm hne)) rfl
    choose! M₁ M M₀ u w e₁' e₂' eM₀ eu ew hnum using fun e he =>
      h.exists_trace_entries hD hA hB hneB hB' hneA hA' hs h0 hfB hrB hfA hrA hP₁ hP₂ hQ₁ hQ₂
        hfΓ hfW (ht e he) (outer e he)
    refine ⟨a, u, w, fun j => ?_, fun j => ?_, hnum⟩
    · simp only [hL, mul₄_apply]
      refine (Finset.sum_bij_ne_zero (fun e _ _ => (M₁ e, M e, M₀ e))
        (fun _ _ _ => Finset.mem_univ _) (fun e he _ e' he' _ hh => ?_) (fun z _ hne => ?_)
        fun e he _ => (eu e he j).symm).symm
      · have h' := congrArg (fun z => D.pieceColour r₀ z.2.2 (.inr (A, bigonEntry l))) hh
        simp only [eM₀ e he (.inr (A, bigonEntry l)) (by simp [bigonPieces, bigonSide]),
          eM₀ e' he' (.inr (A, bigonEntry l)) (by simp [bigonPieces, bigonSide])] at h'
        exact Finset.singleton_injective h'
      · obtain ⟨e, t', hall⟩ := path (.inl hne)
        have he : e ∈ (Finset.univ : Finset (Fin N)).erase a :=
          Finset.mem_erase.2 ⟨(hiff e).2 ⟨_, _, t'⟩, Finset.mem_univ e⟩
        obtain ⟨m₁, m, m₀⟩ := z
        obtain ⟨-, f₁, f₂⟩ := h.trace_injective hD hA hB hneB hB' hneA hA' hs h0 (ht e he) t'
        have g₁ : M₁ e = m₁ := D.pieceColour_injective ((e₁' e he).trans f₁)
        have g₂ : M e = m := D.pieceColour_injective ((e₂' e he).trans f₂)
        have hall' : ∀ x ∈ D.bigonPieces l false A B,
            D.pieceColour r₀ (M₀ e) x = {e} := eM₀ e he
        have g₀ : M₀ e = m₀ := by
          simp only [mul_ne_zero_iff] at hne
          obtain ⟨⟨⟨-, -⟩, n₃⟩, -⟩ := hne
          have hn : SlabFoam.colourMatrix N (FoamBetween.membrane hfA).toSlab (M e) (M₀ e)
              ≠ 0 := fun h0' => by
            have := eu e he j
            rw [h0', mul_zero, zero_mul] at this
            rcases mul_eq_zero.1 this.symm with hu0 | hx0
            · have := (hnum e he).2
              rw [hu0, zero_mul, zero_mul, zero_pow two_ne_zero] at this
              exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.2 fun i hi =>
                diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hi).1.symm) this.symm
            · exact pow_ne_zero j ((map_ne_zero_iff _ (IsFractionRing.injective
                (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ))).2 (MvPolynomial.X_ne_zero e)) hx0
          exact (isPieceStep_membrane (N := N) hfA hA₄).eq_of_row
            (x := .inr (A, 4)) (by simp [pieceThickness_crossing hD hrA₂])
            (by simp [pieceThickness_smooth hD hA']) hn (g₂ ▸ n₃)
        refine ⟨e, he, ?_, by rw [g₁, g₂, g₀]⟩
        rw [← eu e he j, g₁, g₂, g₀]
        exact hne
    · simp only [hU, mul₄_apply]
      refine (Finset.sum_bij_ne_zero (fun e _ _ => (M₀ e, M e, M₁ e))
        (fun _ _ _ => Finset.mem_univ _) (fun e he _ e' he' _ hh => ?_) (fun z _ hne => ?_)
        fun e he _ => (ew e he j).symm).symm
      · have h' := congrArg (fun z => D.pieceColour r₀ z.1 (.inr (A, bigonEntry l))) hh
        simp only [eM₀ e he (.inr (A, bigonEntry l)) (by simp [bigonPieces, bigonSide]),
          eM₀ e' he' (.inr (A, bigonEntry l)) (by simp [bigonPieces, bigonSide])] at h'
        exact Finset.singleton_injective h'
      · obtain ⟨m₀, m, m₁⟩ := z
        obtain ⟨e, t', hall⟩ := path (m₁ := m₁) (m := m) (m₀ := m₀) (.inr hne)
        have he : e ∈ (Finset.univ : Finset (Fin N)).erase a :=
          Finset.mem_erase.2 ⟨(hiff e).2 ⟨_, _, t'⟩, Finset.mem_univ e⟩
        obtain ⟨-, f₁, f₂⟩ := h.trace_injective hD hA hB hneB hB' hneA hA' hs h0 (ht e he) t'
        have g₁ : M₁ e = m₁ := D.pieceColour_injective ((e₁' e he).trans f₁)
        have g₂ : M e = m := D.pieceColour_injective ((e₂' e he).trans f₂)
        have g₀ : M₀ e = m₀ := by
          simp only [mul_ne_zero_iff] at hne
          obtain ⟨⟨⟨-, n₂⟩, -⟩, -⟩ := hne
          have hn : SlabFoam.colourMatrix N (FoamBetween.membrane hrA).toSlab (M₀ e) (M e)
              ≠ 0 := fun h0' => by
            have := ew e he j
            rw [h0', mul_zero, zero_mul, zero_mul] at this
            rcases mul_eq_zero.1 this.symm with hu0 | hx0
            · have := (hnum e he).2
              rw [hu0, mul_zero, zero_mul, zero_pow two_ne_zero] at this
              exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.2 fun i hi =>
                diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hi).1.symm) this.symm
            · exact pow_ne_zero j ((map_ne_zero_iff _ (IsFractionRing.injective
                (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ))).2 (MvPolynomial.X_ne_zero e)) hx0
          exact (isPieceStep_membrane (N := N) hrA hA₄.symm).eq_of_column
            (x := .inr (A, 4)) (by simp [pieceThickness_smooth hD hA'])
            (by simp [pieceThickness_crossing hD hrA₂]) hn (g₂ ▸ n₂)
        refine ⟨e, he, ?_, by rw [g₁, g₂, g₀]⟩
        rw [← ew e he j, g₁, g₂, g₀]
        exact hne
  -- the products are polynomials
  have hN : 3 ≤ N := by omega
  have inj : ∀ {v v' : Fin Γ.numEdges → Finset (Fin N)} {g : Fin W.numEdges → Finset (Fin N)}
      {κ₁ κ κ₁' κ' : D.Piece → Finset (Fin N)} {e e' : Fin N},
      CircleTrace (r := r) hs h0 κ₁ κ v g e →
      CircleTrace (r := r) hs h0 κ₁' κ' v' g e' → v = v' := by
    intro v v' g κ₁ κ e κ₁' κ' e' t t'
    obtain ⟨a, -, hi⟩ := h.exists_trace_pigment hD hA hB hneB hB' hneA hA' hs h0 t
    obtain ⟨a', -, hi'⟩ := h.exists_trace_pigment hD hA hB hneB hB' hneA hA' hs h0 t'
    obtain ⟨f, hf⟩ : ∃ f, f ∉ ({a, a'} : Finset (Fin N)) := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      have := Finset.card_le_card (fun x _ => hall x : (Finset.univ : Finset (Fin N)) ⊆ {a, a'})
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact absurd (this.trans Finset.card_le_two) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
    obtain ⟨_, _, tf⟩ := (hi f).1 hf.1
    obtain ⟨_, _, tf'⟩ := (hi' f).1 hf.2
    exact (h.trace_injective hD hA hB hneB hB' hneA hA' hs h0 tf tf').1
  have zX : ∀ γ γ', Γ.IsColouring γ → ¬ (D.resolution r₁).IsColouring γ' →
      SlabFoam.colourMatrix N (hs.slab 1) γ γ' = 0 :=
    fun γ γ' _ hγ' => SlabFoam.colourMatrix_eq_zero _ fun hh => hγ' hh.2
  have hblock : ∀ j, colourBlock (SlabFoam.colourMatrix N (hs.slab 1)) *
        colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hfB).toSlab) *
      (colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hfA).toSlab) *
        colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower j)))) =
      Matrix.of fun v g => L j v.1 g.1 := by
    intro j
    rw [← SlabFoam.colourBlock_stack _ _ hr₁, ← SlabFoam.colourBlock_stack _ _ hr₀,
      ← SlabFoam.colourBlock_stack _ _ hr,
      SlabFoam.colourMatrix_stack _ _ hr, SlabFoam.colourMatrix_stack _ _ hr₁,
      SlabFoam.colourMatrix_stack _ _ hr₀]
    rfl
  have hblock' : ∀ j, colourBlock (SlabFoam.colourMatrix N (h0.slab (dotPower j))) *
        colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hrA).toSlab) *
      (colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hrB).toSlab) *
        colourBlock (SlabFoam.colourMatrix N (hs.symm.slab 1))) =
      Matrix.of fun g v => U j g.1 v.1 := by
    intro j
    rw [← SlabFoam.colourBlock_stack _ _ hr₀, ← SlabFoam.colourBlock_stack _ _ hr₁,
      ← SlabFoam.colourBlock_stack _ _ hr,
      SlabFoam.colourMatrix_stack _ _ hr, SlabFoam.colourMatrix_stack _ _ hr₀,
      SlabFoam.colourMatrix_stack _ _ hr₁]
    rfl
  have poly : ∀ (i j : ℕ) (v : Fin Γ.numEdges → Finset (Fin N))
      (g : Fin W.numEdges → Finset (Fin N)) (κ₁ κ : D.Piece → Finset (Fin N)) (e : Fin N),
      CircleTrace (r := r) hs h0 κ₁ κ v g e →
      L i v g * U j g v ∈
        (algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ)).range := by
    intro i j v g κ₁ κ e t
    obtain ⟨c, y, -, -, hcv, hyg, -, -, -, -, -⟩ := id t
    have hv : v ∈ Γ.colourings N :=
      mem_of_isColouring (hcv ▸ (hs.slab 1).isColouring_bottomPigments c)
    have hg : g ∈ W.colourings N :=
      mem_of_isColouring (hyg ▸ (h0.slab 1).isColouring_bottomPigments y)
    have mB := fun {P} (hq : IsSquareStep (D.resolution r₁) (D.resolution r) P)
      hP => hasWeightDegree_membrane (N := N) (c := B) hq hP (.inr (by omega))
    have mB' := fun {P} (hq : IsSquareStep (D.resolution r) (D.resolution r₁) P)
      hP => hasWeightDegree_membrane (N := N) (c := B) hq hP (.inl (by omega))
    have mA := fun {P} (hq : IsSquareStep (D.resolution r) (D.resolution r₀) P)
      hP => hasWeightDegree_membrane (N := N) (c := A) hq hP (.inr (by omega))
    have mA' := fun {P} (hq : IsSquareStep (D.resolution r₀) (D.resolution r) P)
      hP => hasWeightDegree_membrane (N := N) (c := A) hq hP (.inl (by omega))
    have hpair := SlabFoam.pairsInDegree_colourBlock
      (((hd.stack (mB hfB hP₁)).stack ((mA hfA hQ₁).stack (hδ' i))).stack
        (((hδ j).stack (mA' hrA hQ₂)).stack ((mB' hrB hP₂).stack hd'))) hfΓ hfΓ
    simp only [SlabFoam.colourBlock_stack _ _ hfW, SlabFoam.colourBlock_stack _ _ hr,
      SlabFoam.colourBlock_stack _ _ hr₀, SlabFoam.colourBlock_stack _ _ hr₁, hblock,
      hblock'] at hpair
    have hrow : ∀ v', ((Matrix.of fun (v : {γ // γ ∈ Γ.colourings N})
        (g : {γ // γ ∈ W.colourings N}) => L i v.1 g.1) *
        Matrix.of fun (g : {γ // γ ∈ W.colourings N}) (v : {γ // γ ∈ Γ.colourings N}) =>
          U j g.1 v.1 : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ.colourings N}
            (RatFun (Fin N) ℤ))
          ⟨v, hv⟩ v' = if v' = ⟨v, hv⟩ then L i v g * U j g v else 0 := by
      intro v'
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply]
      split_ifs with hv'
      · subst hv'
        refine Finset.sum_eq_single (⟨g, hg⟩ : {γ // γ ∈ W.colourings N}) (fun g' _ hg' => ?_)
          fun hh => absurd (Finset.mem_univ _) hh
        rw [(none v g'.1 (fun κ₁' κ' e' t' => hg' (Subtype.ext
          (h.trace_unique hD hA hB hneB hB' hneA hA' hs h0 t' t))) i).1, zero_mul]
      · refine Finset.sum_eq_zero fun g' _ => ?_
        by_cases hg' : g'.1 = g
        · rw [(none v'.1 g'.1 (fun κ₁' κ' e' t' => hv' (Subtype.ext
            (inj t' (hg'.symm ▸ t)))) j).2, mul_zero]
        · rw [(none v g'.1 (fun κ₁' κ' e' t' => hg'
            (h.trace_unique hD hA hB hneB hB' hneA hA' hs h0 t' t)) i).1, zero_mul]
    refine hpair.eigenvalue_mem_range hspl (v := Pi.single ⟨v, hv⟩ 1)
      (fun h' => one_ne_zero (α := RatFun (Fin N) ℤ) (by simpa using congrFun h' ⟨v, hv⟩))
      (funext fun v' => ?_)
    rw [Matrix.single_one_vecMul]
    refine (hrow v').trans ?_
    by_cases hv' : v' = ⟨v, hv⟩ <;> simp [hv']
  rw [hblock k]
  ext v g
  simp only [Matrix.of_apply, Matrix.zero_apply]
  by_cases ht : ∃ κ₁ κ e, CircleTrace (r := r) hs h0 κ₁ κ v.1 g.1 e
  · obtain ⟨κ₁, κ, e, t⟩ := ht
    obtain ⟨a, u, w, hLk, hUk, hnum⟩ := some' v.1 g.1 κ₁ κ e t
    rw [hLk]
    refine sum_mul_pow_eq_zero (v := w) (Finset.notMem_erase a _) (fun f hf => (hnum f hf).2)
      (fun f hf => (hnum f hf).1) (fun i j => ?_) ?_
    · rw [← hLk, ← hUk]
      exact poly i j _ _ κ₁ κ e t
    · rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega
  · simp only [not_exists] at ht
    exact (none v.1 g.1 ht k).1

end IsAntiBigon

end DrawnDiagram

end GlFoam
