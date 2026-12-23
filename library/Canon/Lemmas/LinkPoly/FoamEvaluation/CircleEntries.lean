/-
The colour matrices of a circle next to a crossing.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CrossingRoundTrip
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepTurns
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstPigments
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution

/-!
# A circle next to a crossing

A step of thickness one round a cycle along which the second web has the flow one puts a circle in
and carries the pigment of its membrane.  If the circle comes in at one lower end of a smoothed
crossing and another strand at the other, the maps that put the circle with dots in or take it out
and the membranes at the crossing are monomial in a colouring without the circle and a pigment
for it: the membranes lead to the colourings with the crossing thick, which are those where the
two pigments differ.  These are the entries that the algebra of a curl needs.

* `GlFoam.IsCycleStep.isPigmentStep_iff_of_equiv`: the step in these indices.
* `GlFoam.IsCycleStep.hasWeightDegree_plain`: its degree, and that of the step back.
* `GlFoam.DrawnDiagram.exists_curlEntries_of_circle`: the entries.
-/

namespace GlFoam

open LinkPoly.FoamEvaluation MvPolynomial

set_option maxSynthPendingDepth 3

variable {N : ℕ}

namespace IsCycleStep

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {left : Bool}
  {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  (h : IsCycleStep Γ Γ' 1 P left)

/-- **The step in the indices of the circle.**  If colourings of the second web are numbered by
those of the first and the pigment of the membrane, these are the colourings the step connects. -/
theorem isPigmentStep_iff_of_equiv (Q : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
    (E : {γ // γ ∈ Γ.colourings N} × Fin N ≃ {γ // γ ∈ Γ'.colourings N})
    (hE : ∀ y, ∃ c : Colouring N h.foam, (h.slab Q).bottomPigments c = y.1.1 ∧
      c.1 h.membraneFacet = {y.2} ∧ (h.slab Q).topPigments c = (E y).1)
    (g : {γ // γ ∈ Γ.colourings N}) (p : {γ // γ ∈ Γ.colourings N} × Fin N) (b : Fin N) :
    IsPigmentStep g.1 (E p).1 {b} P ↔ p = (g, b) := by
  have step : ∀ y : {γ // γ ∈ Γ.colourings N} × Fin N,
      IsPigmentStep y.1.1 (E y).1 {y.2} P := fun y => by
    obtain ⟨c, hb, hS, ht⟩ := hE y
    have hs := h.isPigmentStep Q c
    rwa [hb, hS, ht] at hs
  refine ⟨fun hs => E.injective (Subtype.ext
    (exchanged_colouring_unique hs (step (g, b)))), ?_⟩
  rintro rfl
  exact step (g, b)

/-- **The degree of putting a circle in or taking it out** with a decoration of degree `e`. -/
theorem hasWeightDegree_plain (hflow : ∀ k, Γ'.netFlow (P k) (P (k + 1)) = 1) {e : ℕ}
    {Q : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ} (hQ : Q.1.IsHomogeneous e) :
    SlabFoam.HasWeightDegree N (h.slab Q) (2 * (e : ℤ) - ((N : ℤ) - 1)) ∧
      SlabFoam.HasWeightDegree N (h.symm.slab Q) (2 * (e : ℤ) - ((N : ℤ) - 1)) := by
  have hz : ∀ k, Γ.netFlow (P k) (P (k + 1)) = 0 := fun k => by
    have e := h.netFlow_side k
    rw [hflow k] at e
    omega
  have hd : 2 * (2 * (e : ℤ) - ((N : ℤ) - 1)) = 4 * (e : ℤ) - 2 * (((1 : ℕ) : ℤ) *
      ((N : ℤ) - (1 : ℕ))) + ∑ k, legWeight N 1 (Γ.netFlow (P (k - 1)) (P k))
        (Γ.netFlow (P k) (P (k + 1))) := by
    rw [Finset.sum_eq_zero fun k _ => ?_]
    · push_cast
      ring
    have e := hz (k - 1)
    rw [sub_add_cancel] at e
    rw [e, hz k]
    simp [legWeight]
  exact ⟨h.hasWeightDegree _ hQ hd, h.hasWeightDegree_symm hQ hd⟩

end IsCycleStep

namespace DrawnDiagram

variable {D : DrawnDiagram}

open Classical in
/-- **The entries of a circle next to a crossing.**  The circle enters at the side `l` of the
crossing `c`, and `strand` is the pigment of the strand that enters at the other side. -/
theorem exists_curlEntries_of_circle (hD : ∀ e, D.colour e = 1) {c : Fin D.numCrossings}
    {R₀ R₁ : D.State} (hne : ∀ d, d ≠ c → R₁ d = R₀ d) (hR₀ : (R₀ c : ℕ) = 0)
    (hc : (R₁ c : ℕ) = R₀ c + 1) {W : PlaneWeb} (hW : HasIntegralSplitting N W) {n : ℕ} [NeZero n]
    {P : Fin n → ℝ × ℝ} {left : Bool} (h0 : IsCycleStep W (D.resolution R₀) 1 P left)
    (hflow : ∀ k, (D.resolution R₀).netFlow (P k) (P (k + 1)) = 1)
    (join : {γ // γ ∈ W.colourings N} × Fin N ≃ {γ // γ ∈ (D.resolution R₀).colourings N})
    (hjoin : ∀ g p b, IsPigmentStep g.1 (join p).1 {b} P ↔ p = (g, b))
    (strand : {γ // γ ∈ W.colourings N} → Fin N) {l : Bool}
    (hends : ∀ p, D.pieceColour R₀ (join p).1 (.inr (c, bigonEntry l)) = {p.2} ∧
      D.pieceColour R₀ (join p).1 (.inr (c, bigonEntry !l)) = {strand p.1})
    (hstr : ∀ κ : D.Piece → Finset (Fin N),
      D.IsPieceColouring (D.pieceThickness R₁) κ → D.IsStraightAt c κ) :
    ∃ T : CurlEntries N {γ // γ ∈ W.colourings N} {γ // γ ∈ (D.resolution R₀).colourings N}
        {γ // γ ∈ (D.resolution R₁).colourings N},
      T.join = join ∧ T.strand = strand ∧
      (∀ j, T.cup j = colourBlock (SlabFoam.colourMatrix N (h0.slab (dotPower j)))) ∧
      (∀ j, T.cap j = colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower j)))) ∧
      T.up = colourBlock (SlabFoam.colourMatrix N
        (FoamBetween.membrane (D.isSquareStep_resolution hne hc)).toSlab) ∧
      T.down = colourBlock (SlabFoam.colourMatrix N
        (FoamBetween.membrane (D.isSquareStep_resolution_symm hne hc)).toSlab) := by
  have hR₁ : (R₁ c : ℕ) = 1 := by rw [hc, hR₀]
  set hs := D.isSquareStep_resolution hne hc
  set hs' := D.isSquareStep_resolution_symm hne hc
  have fW : ∀ γ : Fin W.numEdges → Finset (Fin N), W.IsColouring γ → FoamBetween.IsFillable γ :=
    fun γ h => hW.isFillable h
  have fill : ∀ (R : D.State) (γ : Fin (D.resolution R).numEdges → Finset (Fin N)),
      (D.resolution R).IsColouring γ → FoamBetween.IsFillable γ :=
    fun R γ h => (D.hasIntegralSplitting_resolution N R).isFillable h
  have isc : ∀ {Γ : PlaneWeb} (γ : {γ // γ ∈ Γ.colourings N}), Γ.IsColouring γ.1 :=
    fun γ => (Finset.mem_filter.1 γ.2).2
  have hth : D.pieceThickness R₁ (.inr (c, 4)) ≠ D.pieceThickness R₀ (.inr (c, 4)) := by
    simp [pieceThickness_smooth hD hR₀, pieceThickness_crossing hD hR₁]
  have hUp := isPieceStep_membrane (N := N) hs hth
  have hDown := isPieceStep_membrane (N := N) hs' (Ne.symm hth)
  obtain ⟨et, het⟩ := exists_thick (N := N) hD hne hR₀ hR₁ hstr
  have parted : ∀ p, p.2 ≠ strand p.1 ↔
      D.pieceColour R₀ (join p).1 (.inr (c, 0)) ≠ D.pieceColour R₀ (join p).1 (.inr (c, 1)) :=
    fun p => by
    obtain ⟨e₁, e₂⟩ := hends p
    cases l <;> simp only [bigonEntry, Bool.not_true, Bool.not_false, cond_true, cond_false]
      at e₁ e₂ <;> simp [e₁, e₂, eq_comm]
  set thick : {p : {γ // γ ∈ W.colourings N} × Fin N // p.2 ≠ strand p.1} ≃
      {γ // γ ∈ (D.resolution R₁).colourings N} :=
    ((Equiv.subtypeEquiv (join.trans (colouringsEquiv D N R₀)) parted).trans et).trans
      (colouringsEquiv D N R₁).symm with hthick
  have change : ∀ p q, (∃ a, D.IsPigmentChange a (D.pieceThickness R₀) (D.pieceThickness R₁)
      (D.pieceColour R₀ (join p).1) (D.pieceColour R₁ (thick q).1)) ↔ q.1 = p := by
    intro p q
    refine (het (colouringsEquiv D N R₀ (join p)) (colouringsEquiv D N R₁ (thick q))).trans ?_
    simp only [hthick, Equiv.trans_apply, Equiv.apply_symm_apply, et.injective.eq_iff]
    refine ⟨fun e => join.injective ((colouringsEquiv D N R₀).injective
      (congrArg Subtype.val e.2).symm), fun e => ?_⟩
    subst e
    exact ⟨(parted q.1).1 q.2, rfl⟩
  -- the supports
  have cup0 : ∀ j g p, colourBlock (SlabFoam.colourMatrix N (h0.slab (dotPower j)))
      g (join p) ≠ 0 → p.1 = g := fun j g p hn => by
    obtain ⟨b, hb⟩ := h0.exists_pigment_of_ne_zero _ hn
    rw [(hjoin g p b).1 hb]
  have cap0 : ∀ j g p, colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower j)))
      (join p) g ≠ 0 → p.1 = g := fun j g p hn => by
    obtain ⟨b, hb⟩ := h0.symm.exists_pigment_of_ne_zero _ hn
    rw [(hjoin g p b).1 (isPigmentStep_rev_iff.1 hb)]
  have up0 : ∀ p q, colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab)
      (join p) (thick q) ≠ 0 → q.1 = p := fun p q hn => by
    obtain ⟨-, -, a, ha⟩ := hUp.exists_of_ne_zero hn
    erw [webColour_pieceThickness, webColour_pieceThickness] at ha
    exact (change p q).1 ⟨a, ha⟩
  have down0 : ∀ p q, colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hs').toSlab)
      (thick q) (join p) ≠ 0 → q.1 = p := fun p q hn => by
    obtain ⟨-, -, a, ha⟩ := hDown.exists_of_ne_zero hn
    erw [webColour_pieceThickness, webColour_pieceThickness] at ha
    exact (change p q).1 ⟨a, ha.symm⟩
  refine ⟨{
    join := join
    strand := strand
    thick := thick
    cupWeight := fun g a =>
      colourBlock (SlabFoam.colourMatrix N (h0.slab 1)) g (join (g, a))
    capWeight := fun g a =>
      colourBlock (SlabFoam.colourMatrix N (h0.symm.slab 1)) (join (g, a)) g
    upWeight := fun g a => if h : a ≠ strand g then
      colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab) (join (g, a))
        (thick ⟨(g, a), h⟩) else 0
    downWeight := fun g a => if h : a ≠ strand g then
      colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hs').toSlab)
        (thick ⟨(g, a), h⟩) (join (g, a)) else 0
    cup := fun j => colourBlock (SlabFoam.colourMatrix N (h0.slab (dotPower j)))
    cap := fun j => colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower j)))
    up := colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab)
    down := colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hs').toSlab)
    cup_join := fun j g p => ?_
    cap_join := fun j g p => ?_
    up_join := fun p q => ?_
    down_join := fun p q => ?_
    sq_cup_cap := fun g a => ?_
    sq_up_down := fun g a ha => ?_
    cup_mul_cap_eq_zero := fun g j k hjk => ?_
    cup_quad_cap_eq_zero := fun g j k hjk => ?_ }, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  · split_ifs with hp
    · obtain ⟨g', a⟩ := p
      subst hp
      obtain ⟨y, -, -, -, e⟩ := h0.exists_colourMatrix_eq (isc g') (isc (join (g', a)))
        (fW _ (isc _)) (fill _ _ (isc _)) ((hjoin g' (g', a) a).2 rfl)
      simp only [colourBlock, Matrix.submatrix_apply, e, rename_dotPower]
      simp [varFun]
    · exact not_not.1 fun hn => hp (cup0 j g p hn)
  · split_ifs with hp
    · obtain ⟨g', a⟩ := p
      subst hp
      obtain ⟨y, -, -, -, e⟩ := h0.symm.exists_colourMatrix_eq (isc (join (g', a))) (isc g')
        (fill _ _ (isc _)) (fW _ (isc _)) ((hjoin g' (g', a) a).2 rfl).rev
      simp only [colourBlock, Matrix.submatrix_apply, e, rename_dotPower]
      simp [varFun]
    · exact not_not.1 fun hn => hp (cap0 j g p hn)
  · by_cases hp : q.1 = p
    · subst hp
      rw [if_pos rfl, dif_pos q.2]
    · rw [if_neg hp]
      exact not_not.1 fun hn => hp (up0 p q hn)
  · by_cases hp : q.1 = p
    · subst hp
      rw [if_pos rfl, dif_pos q.2]
    · rw [if_neg hp]
      exact not_not.1 fun hn => hp (down0 p q hn)
  · obtain ⟨y, hb, ht, hS, e₁⟩ := h0.exists_colourMatrix_eq (isc g) (isc (join (g, a)))
      (fW _ (isc _)) (fill _ _ (isc _)) ((hjoin g (g, a) a).2 rfl)
    obtain ⟨y', hb', ht', -, e₂⟩ := h0.symm.exists_colourMatrix_eq (isc (join (g, a))) (isc g)
      (fill _ _ (isc _)) (fW _ (isc _)) ((hjoin g (g, a) a).2 rfl).rev
    obtain ⟨a', ha', -, hsq⟩ := h0.squareWeight_sq_of_plain 1 hflow rfl y
    obtain rfl : a = a' := Finset.singleton_injective (hS.symm.trans ha')
    simp only [colourBlock, Matrix.submatrix_apply]
    rw [e₁ 1, e₂ 1, mul_pow, OneMemClass.coe_one, map_one, map_one, one_mul, one_mul]
    erw [h0.transferWeight_mul_sq 1 1 (hb'.trans ht.symm) (ht'.trans hb.symm)
      (hb.symm ▸ fW _ (isc g)) (ht.symm ▸ fill _ _ (isc _)), hsq]
    rw [show ({a} : Finset (Fin N))ᶜ = Finset.univ.erase a by ext; simp, ← mul_pow,
      inv_mul_cancel₀, one_pow]
    exact Finset.prod_ne_zero_iff.2 fun i hi =>
      diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hi).1.symm
  · rw [dif_pos ha, dif_pos ha]
    set q : {p : {γ // γ ∈ W.colourings N} × Fin N // p.2 ≠ strand p.1} := ⟨(g, a), ha⟩
    obtain ⟨b, hb⟩ := (change (g, a) q).2 rfl
    have n₁ : SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab (join (g, a)).1
        (thick q).1 ≠ 0 := by
      refine (hUp.colourMatrix_ne_zero_iff (fill _ _ (isc _)) (fill _ _ (isc _))).2
        ⟨isc (join (g, a)), isc (thick q), b, ?_⟩
      erw [webColour_pieceThickness, webColour_pieceThickness]
      exact hb
    have n₂ : SlabFoam.colourMatrix N (FoamBetween.membrane hs').toSlab (thick q).1
        (join (g, a)).1 ≠ 0 := by
      refine (hDown.colourMatrix_ne_zero_iff (fill _ _ (isc _)) (fill _ _ (isc _))).2
        ⟨isc (thick q), isc (join (g, a)), b, ?_⟩
      erw [webColour_pieceThickness, webColour_pieceThickness]
      exact hb.symm
    obtain ⟨e₁, e₂⟩ := hends (g, a)
    simp only [colourBlock, Matrix.submatrix_apply]
    cases l <;>
      simp only [bigonEntry, Bool.not_true, Bool.not_false, cond_true, cond_false] at e₁ e₂
    · rw [roundTrip_membrane_sq hD hs hs' (.inl rfl) (.inr rfl) hR₀ hR₁ n₁ n₂ e₁ e₂]
      rfl
    · rw [roundTrip_membrane_sq hD hs hs' (.inl rfl) (.inr rfl) hR₀ hR₁ n₁ n₂ e₂ e₁,
        LinkPoly.FoamEvaluation.diagonal, ← neg_sub (X a) (X (strand g)), map_neg, neg_sq]
  · set M := colourBlock (SlabFoam.colourMatrix N (h0.slab (dotPower j))) *
      colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower k)))
    have hd : Matrix.diagonal (fun g => M g g) = M := by
      ext u v
      by_cases huv : u = v
      · subst huv
        simp
      rw [Matrix.diagonal_apply_ne _ huv]
      refine Eq.symm (not_not.1 fun hn => huv ?_)
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      obtain ⟨p, rfl⟩ := join.surjective w
      exact (cup0 j u p (left_ne_zero_of_mul hw)).symm.trans (cap0 k v p (right_ne_zero_of_mul hw))
    have deg := fun i => h0.hasWeightDegree_plain (N := N) hflow
      (Q := dotPower i) (e := i) (by simpa [dotPower] using (isHomogeneous_X ℤ (0 : Fin 1)).pow i)
    have hdeg := SlabFoam.pairsInDegree_colourBlock ((deg j).1.stack (deg k).2) fW fW
    rw [SlabFoam.colourBlock_stack _ _ (fill R₀)] at hdeg
    change PairsInDegree M _ at hdeg
    rw [← hd] at hdeg
    exact congrFun (hdeg.diagonal_eq_zero hW (by omega)) g
  · set M := colourBlock (SlabFoam.colourMatrix N (h0.slab (dotPower j))) *
      colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab) *
      colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hs').toSlab) *
      colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower k)))
    have hd : Matrix.diagonal (fun g => M g g) = M := by
      ext u v
      by_cases huv : u = v
      · subst huv
        simp
      rw [Matrix.diagonal_apply_ne _ huv]
      refine Eq.symm (not_not.1 fun hn => huv ?_)
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      obtain ⟨p', rfl⟩ := join.surjective w
      obtain ⟨w, -, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hw)
      obtain ⟨q, rfl⟩ := thick.surjective w
      obtain ⟨w, -, hw''⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hw')
      obtain ⟨p, rfl⟩ := join.surjective w
      have e₁ := cup0 j u p (left_ne_zero_of_mul hw'')
      have e₂ := up0 p q (right_ne_zero_of_mul hw'')
      have e₃ := down0 p' q (right_ne_zero_of_mul hw')
      have e₄ := cap0 k v p' (right_ne_zero_of_mul hw)
      rw [← e₁, ← e₄, ← e₂, ← e₃]
    have deg := fun i => h0.hasWeightDegree_plain (N := N) hflow
      (Q := dotPower i) (e := i) (by simpa [dotPower] using (isHomogeneous_X ℤ (0 : Fin 1)).pow i)
    have hdeg := SlabFoam.pairsInDegree_colourBlock ((((deg j).1.stack
      (hasWeightDegree_membrane (N := N) hs (.inl rfl) (.inl hc))).stack
      (hasWeightDegree_membrane (N := N) hs' (.inr rfl) (.inr hc))).stack (deg k).2) fW fW
    rw [SlabFoam.colourBlock_stack _ _ (fill R₀),
      SlabFoam.colourBlock_stack _ _ (fill R₁),
      SlabFoam.colourBlock_stack _ _ (fill R₀)] at hdeg
    change PairsInDegree M _ at hdeg
    rw [← hd] at hdeg
    exact congrFun (hdeg.diagonal_eq_zero hW (by omega)) g

end DrawnDiagram

end GlFoam
