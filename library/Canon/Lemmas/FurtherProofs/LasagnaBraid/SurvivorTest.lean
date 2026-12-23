/-
Twin maps are told apart at surviving colourings.
-/
import Canon.Lemmas.FloerLinks.Sweep.MarkedStep

/-!
# The test at a surviving colouring

A coloured resolution survives when at every crossing each strand keeps its pigment.  No step
enters or leaves one, so between two of them the entries of homotopic maps agree, and a map that
carries a dot to a dot of another value has no entry.  Every colouring of the segments that
follows the strands gives one.

Two maps are twins when, up to homotopy, they are one map plus multiples of a second.  If both
have no entry at a pair of survivors where the first part has one, the multiples agree and the
maps are homotopic.

## Main definitions

* `FurtherProofs.LasagnaBraid.IsSurvivor`: the surviving coloured resolutions.

## Main results

* `FurtherProofs.LasagnaBraid.exists_isSurvivor`: colours along the strands give a survivor.
* `FurtherProofs.LasagnaBraid.componentEntries_eq_of_isHomotopic`: homotopic maps agree there.
* `FurtherProofs.LasagnaBraid.componentEntries_eq_zero_of_isCarried`: the dots decide there.
* `FurtherProofs.LasagnaBraid.isHomotopic_of_twins`: **twins with no entry at one such pair**.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ}

/-- Every strand keeps its pigment at every crossing. -/
def IsSurvivor (x : Coloured N D) : Prop :=
  ∀ c, slideWeight c x = 0

/-- No step leaves or enters a survivor. -/
theorem IsSurvivor.stepEntries_eq_zero (hD : D.IsUncoloured) {x : Coloured N D}
    (hx : IsSurvivor x) (c : Fin D.numCrossings) (y : Coloured N D) :
    stepEntries N D c x y = 0 ∧ stepEntries N D c y x = 0 :=
  ⟨by_contra fun h => ((exists_step_from_iff hD).1 ⟨y, h⟩).2 (hx c),
    by_contra fun h => ((exists_step_to_iff hD).1 ⟨y, h⟩).2 (hx c)⟩

/-- The rows and columns of the steps at a survivor are zero. -/
theorem IsSurvivor.sum_stepEntries_eq_zero (hD : D.IsUncoloured) {x : Coloured N D}
    (hx : IsSurvivor x) (y : Coloured N D) :
    (∑ c, stepEntries N D c) x y = 0 ∧ (∑ c, stepEntries N D c) y x = 0 := by
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact ⟨Finset.sum_eq_zero fun c _ => (hx.stepEntries_eq_zero hD c y).1,
    Finset.sum_eq_zero fun c _ => (hx.stepEntries_eq_zero hD c y).2⟩

/-- **Colours along the strands give a survivor**, whose dots are these colours. -/
theorem exists_isSurvivor (hD : D.IsUncoloured) (col : Fin D.numEdges → Fin N)
    (hcol : ∀ e e', D.tail e' = D.head e → col e' = col e) :
    ∃ x : Coloured N D, IsSurvivor x ∧
      (∀ e, D.IsPlain e → pigments x (.inl e) = {col e}) ∧
      ∀ c, pigments x (.inr (c, 0)) = {col (D.leftStrand c)} ∧
        pigments x (.inr (c, 1)) = {col (D.rightStrand c)} := by
  classical
  let l := fun c => col (D.leftStrand c)
  let r := fun c => col (D.rightStrand c)
  let s : D.State := fun c => ⟨if l c = r c then 0 else 1, by
    simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _]
    split_ifs <;> omega⟩
  let κ : D.Piece → Finset (Fin N) := Sum.elim (fun e => if D.IsPlain e then {col e} else ∅)
    fun z => if l z.1 = r z.1 then ![{l z.1}, {r z.1}, {l z.1}, {r z.1}, ∅, ∅, {l z.1}, {r z.1}] z.2
      else ![{l z.1}, {r z.1}, {l z.1, r z.1}, ∅, {r z.1}, {l z.1}, {l z.1}, {r z.1}] z.2
  have hκ : D.IsPieceColouring (D.pieceThickness s) κ := by
    refine ⟨?_, fun p i => ?_⟩
    · rintro (e | ⟨c, k⟩)
      · by_cases he : D.IsPlain e <;>
          simp [κ, DrawnDiagram.pieceThickness, he, hD e]
      · by_cases hc : l c = r c
        · rw [pieceThickness_smooth hD (show (s c : ℕ) = 0 by simp [s, hc])]
          fin_cases k <;> simp [κ, hc]
        · rw [pieceThickness_crossing hD (show (s c : ℕ) = 1 by simp [s, hc])]
          fin_cases k <;> simp [κ, hc]
    · set δ : ℝ × ℝ → ℤ := fun q => if q = p then 1 else 0
      set w : Fin D.numEdges → ℤ := fun e => if i = col e then 1 else 0
      have hc : ∀ c : Fin D.numCrossings, (∑ k : Fin 8, (if i ∈ κ (.inr (c, k)) then (1 : ℤ) else 0) *
          (δ (D.pieceHead (.inr (c, k))) - δ (D.pieceTail (.inr (c, k))))) =
          w (D.leftStrand c) * (δ (D.head (D.leftStrand c)) - δ (D.tail (D.leftStrand c))) +
          w (D.rightStrand c) * (δ (D.head (D.rightStrand c)) - δ (D.tail (D.rightStrand c))) := by
        intro c
        have h0 : D.node c 0 = D.tail (D.leftStrand c) := rfl
        have h1 : D.node c 1 = D.tail (D.rightStrand c) := rfl
        have h2 : D.node c 2 = D.head (D.leftStrand c) := rfl
        have h3 : D.node c 3 = D.head (D.rightStrand c) := rfl
        rw [← h0, ← h1, ← h2, ← h3, Fin.sum_univ_eight]
        show _ = (if i = l c then (1 : ℤ) else 0) * _ + (if i = r c then (1 : ℤ) else 0) * _
        by_cases hlr : l c = r c
        · by_cases hil : i = l c <;>
            simp [κ, ← hlr, hil, DrawnDiagram.pieceHead, DrawnDiagram.pieceTail, ladderSource,
              ladderTarget]
          ring
        · by_cases hil : i = l c
          · subst hil
            simp [κ, hlr, DrawnDiagram.pieceHead, DrawnDiagram.pieceTail, ladderSource,
              ladderTarget]
          · by_cases hir : i = r c
            · subst hir
              simp [κ, hlr, Ne.symm hlr, DrawnDiagram.pieceHead, DrawnDiagram.pieceTail,
                ladderSource, ladderTarget]
              ring
            · simp [κ, hlr, hil, hir, DrawnDiagram.pieceHead, DrawnDiagram.pieceTail, ladderSource,
                ladderTarget]
      have hsplit : ∀ F : Fin D.numEdges → ℤ, ∑ e, F e = (∑ e, if D.IsPlain e then F e else 0) +
          ∑ c, (F (D.leftStrand c) + F (D.rightStrand c)) := by
        intro F
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ D.IsPlain F, Finset.sum_filter,
          Finset.sum_add_distrib, show ∑ c, F (D.leftStrand c) + ∑ c, F (D.rightStrand c) =
            ∑ x, F (Sum.elim D.leftStrand D.rightStrand x) by simp [Fintype.sum_sum_type]]
        congr 1
        refine (Finset.sum_bij (fun x _ => Sum.elim D.leftStrand D.rightStrand x) ?_ ?_ ?_ ?_).symm
        · intro x _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.isPlain_iff]
          exact fun h => h x rfl
        · exact fun x _ y _ h => D.strands_injective h
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.isPlain_iff, not_forall,
            not_not] at he
          obtain ⟨x, hx⟩ := he
          exact ⟨x, Finset.mem_univ _, hx⟩
        · exact fun _ _ => rfl
      have hnext : ∑ e, w e * δ (D.head e) = ∑ e, w e * δ (D.tail e) := by
        rw [← Equiv.sum_comp D.succEdge fun e => w e * δ (D.tail e)]
        exact Finset.sum_congr rfl fun e _ => by
          simp only [w, D.tail_succEdge, hcol e _ (D.tail_succEdge e)]
      calc ∑ x, (if i ∈ κ x then (1 : ℤ) else 0) * (δ (D.pieceHead x) - δ (D.pieceTail x))
          = ∑ e, w e * (δ (D.head e) - δ (D.tail e)) := by
            rw [hsplit, Fintype.sum_sum_type, Fintype.sum_prod_type]
            congr 1
            · refine Finset.sum_congr rfl fun e _ => ?_
              by_cases he : D.IsPlain e <;>
                simp [κ, w, he, DrawnDiagram.pieceHead, DrawnDiagram.pieceTail]
            · exact Finset.sum_congr rfl fun c _ => hc c
        _ = 0 := by simp only [mul_sub, Finset.sum_sub_distrib, hnext, sub_self]
  obtain ⟨γ, hγ⟩ := exists_pigments_eq hκ
  refine ⟨⟨s, γ⟩, fun c => (slideWeight_eq_zero_iff hD).2 ?_, fun e he => ?_, fun c => ?_⟩
  · rw [hγ]
    by_cases h : l c = r c <;> simp [κ, h]
  · simp [hγ, κ, he]
  · rw [hγ]
    by_cases h : l c = r c <;> simp [κ, h, l, r]

set_option maxHeartbeats 400000 in
-- the components of a homotopy are compared through the chains of both diagrams
/-- **Homotopic maps have the same entries between survivors.** -/
theorem componentEntries_eq_of_isHomotopic (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) {d' : ℤ}
    {f : GradedChainMap N D D' d} {g : GradedChainMap N D D' d'}
    (h : FoamKom.IsHomotopic f g) {x : Coloured N D} {y : Coloured N D'} (hx : IsSurvivor x)
    (hy : IsSurvivor y) : componentEntries f x y = componentEntries g x y := by
  classical
  obtain ⟨rfl, h, -, -, he⟩ := h
  obtain ⟨r, γ⟩ := x
  obtain ⟨r', γ'⟩ := y
  by_cases hdeg : D'.stateDegree r' = D.stateDegree r
  swap
  · simp [componentEntries, component_eq_zero _ hdeg, mapEntries_zero]
  set i := D.stateDegree r
  let A : {s : D'.State // D'.stateDegree s = i - 1} →
      (StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r')) :=
    fun s => (D'.transition N ℤ s.1 r').comp ((LinearMap.proj s).comp ((h i (i - 1)).comp
      (LinearMap.single (SymPoly N ℤ) (fun t : {t : D.State // D.stateDegree t = i} =>
        StateSpace N ℤ (D.resolution t.1)) ⟨r, rfl⟩)))
  let B : {s : D.State // D.stateDegree s = i + 1} →
      (StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r')) :=
    fun s => ((LinearMap.proj (⟨r', hdeg⟩ : {t : D'.State // D'.stateDegree t = i})).comp
      ((h (i + 1) i).comp (LinearMap.single (SymPoly N ℤ)
        (fun t : {t : D.State // D.stateDegree t = i + 1} =>
          StateSpace N ℤ (D.resolution t.1)) s))).comp (D.transition N ℤ r s.1)
  have key : ∀ v, g.component r r' v = f.component r r' v + ((∑ s, A s) v + (∑ s, B s) v) := by
    intro v
    rw [component_apply g rfl hdeg, component_apply f rfl hdeg, ← sub_eq_iff_eq_add']
    refine (congrFun (LinearMap.congr_fun (he i) (Pi.single ⟨r, rfl⟩ v)) ⟨r', hdeg⟩).trans ?_
    rw [LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    congr 1
    · simp only [LinearMap.comp_apply, DrawnDiagram.differential, LinearMap.pi_apply,
        LinearMap.sum_apply, LinearMap.proj_apply, A, LinearMap.single_apply]
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, B]
      rw [← Finset.univ_sum_single (D.differential N ℤ i (i + 1) (Pi.single ⟨r, rfl⟩ v)), map_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [LinearMap.single_apply, DrawnDiagram.differential, LinearMap.pi_apply,
        LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single ⟨r, rfl⟩ (fun t _ ht => by rw [Pi.single_eq_of_ne ht, map_zero])
        (by simp), Pi.single_eq_same]
  have hsum : g.component r r' = ∑ j : Option
      ({s : D'.State // D'.stateDegree s = i - 1} ⊕ {s : D.State // D.stateDegree s = i + 1}),
      j.elim (f.component r r') (Sum.elim A B) := LinearMap.ext fun v => by
    rw [key, Fintype.sum_option, Fintype.sum_sum_type]
    rfl
  show mapEntries (f.component r r') γ γ' = mapEntries (g.component r r') γ γ'
  rw [hsum, mapEntries_sum, Matrix.sum_apply, Fintype.sum_option]
  refine (add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)).symm
  rcases j with s | s <;> show mapEntries _ γ γ' = 0
  · refine (congrFun (congrFun (mapEntries_comp _ _) γ) γ').trans
      ((Matrix.mul_apply).trans (Finset.sum_eq_zero fun δ _ => ?_))
    rw [← sum_stepEntries_apply (⟨s.1, δ⟩ : Coloured N D') ⟨r', γ'⟩,
      (hy.sum_stepEntries_eq_zero hD' _).2, mul_zero]
  · refine (congrFun (congrFun (mapEntries_comp _ _) γ) γ').trans
      ((Matrix.mul_apply).trans (Finset.sum_eq_zero fun δ _ => ?_))
    rw [← sum_stepEntries_apply (⟨r, γ⟩ : Coloured N D) ⟨s.1, δ⟩,
      (hx.sum_stepEntries_eq_zero hD _).1, zero_mul]

/-- **A carried map has no entry between survivors whose dots differ.** -/
theorem componentEntries_eq_zero_of_isCarried (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {α P : Type*} {m : α → Fin D.numCrossings} {m' : α → Fin D'.numCrossings}
    {π : P → D.Piece} {π' : P → D'.Piece} {f : GradedChainMap N D D' d}
    (h : IsCarried f m m' π π') {x : Coloured N D} {y : Coloured N D'} (hx : IsSurvivor x)
    (hy : IsSurvivor y) {p : P} (hp : dotValue x (π p) ≠ dotValue y (π' p)) :
    componentEntries f x y = 0 := by
  obtain ⟨g, hfg, -, hslide⟩ := h
  rw [componentEntries_eq_of_isHomotopic hD hD' hfg hx hy]
  obtain ⟨H, -, e⟩ := hslide p
  have hl : ((markedDiagram N D m).boundary * H) x y = 0 := Finset.sum_eq_zero fun z _ =>
    mul_eq_zero_of_left (hx.sum_stepEntries_eq_zero hD z).1 _
  have hr : (H * (markedDiagram N D' m').boundary) x y = 0 := Finset.sum_eq_zero fun z _ =>
    mul_eq_zero_of_right _ (hy.sum_stepEntries_eq_zero hD' z).2
  have exy := congrFun (congrFun e x) y
  rw [Matrix.add_apply, Matrix.add_apply, hl, hr, add_zero, add_zero, Matrix.diagonal_mul,
    Matrix.mul_diagonal, mul_comm (componentEntries g x y)] at exy
  by_contra hne
  exact hp (mul_right_cancel₀ hne exy)

/-- **Twins.**  Two maps that are, up to homotopy, `e + p` and `e + z • p` are homotopic if both
have no entry at a pair of survivors where `e` has one. -/
theorem isHomotopic_of_twins (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {f g f' g' e p : GradedChainMap N D D' d} {z : ℤ}
    (hf : FoamKom.IsHomotopic f f') (hg : FoamKom.IsHomotopic g g')
    (hf' : ∀ i, f'.toFun i = e.toFun i + p.toFun i)
    (hg' : ∀ i, g'.toFun i = e.toFun i + z • p.toFun i)
    {x : Coloured N D} {y : Coloured N D'} (hx : IsSurvivor x) (hy : IsSurvivor y)
    (hfx : componentEntries f x y = 0) (hgx : componentEntries g x y = 0)
    (hex : componentEntries e x y ≠ 0) : FoamKom.IsHomotopic f g := by
  classical
  have split : ∀ (F : GradedChainMap N D D' d) (n : ℤ),
      (∀ i, F.toFun i = e.toFun i + n • p.toFun i) →
      componentEntries F x y = componentEntries e x y + (n : RatFunInt N) * componentEntries p x y :=
    fun F n hF => by
    have hc : F.component x.1 y.1 =
        ∑ b : Bool, bif b then e.component x.1 y.1 else n • p.component x.1 y.1 := by
      rw [Fintype.sum_bool]
      by_cases hdeg : D'.stateDegree y.1 = D.stateDegree x.1
      · refine LinearMap.ext fun v => ?_
        simp only [cond_true, cond_false, LinearMap.add_apply, LinearMap.smul_apply]
        rw [component_apply F rfl hdeg, component_apply e rfl hdeg, component_apply p rfl hdeg,
          hF]
        rfl
      · simp [component_eq_zero _ hdeg]
    show mapEntries _ x.2 y.2 = _
    rw [hc, mapEntries_sum, Matrix.sum_apply, Fintype.sum_bool]
    simp only [cond_true, cond_false, mapEntries_zsmul, Matrix.smul_apply, zsmul_eq_mul]
    rfl
  have h₁ := split f' 1 fun i => by rw [hf' i, one_smul]
  have h₂ := split g' z hg'
  rw [← componentEntries_eq_of_isHomotopic hD hD' hf hx hy, hfx, Int.cast_one, one_mul] at h₁
  rw [← componentEntries_eq_of_isHomotopic hD hD' hg hx hy, hgx] at h₂
  have hp : componentEntries p x y ≠ 0 := fun h0 => hex (by rw [h0, add_zero] at h₁; exact h₁.symm)
  have hz : z = 1 := by
    have : ((z : RatFunInt N) - 1) * componentEntries p x y = 0 := by linear_combination h₁ - h₂
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hp)
  subst hz
  exact hf.trans ((FoamKom.isHomotopic_of_eq rfl fun i => by
    rw [hf' i, hg' i, one_smul]).trans hg.symm)

end FurtherProofs.LasagnaBraid
