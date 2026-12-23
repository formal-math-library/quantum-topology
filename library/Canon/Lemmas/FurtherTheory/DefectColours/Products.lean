import Canon.Lemmas.DefectTQFT.Gray.ZorroDrawing
import Canon.Lemmas.FurtherTheory.DefectColours.Values

/-!
# Colourings of the balls of the two products and of the crossing

The balls of horizontal composition and of the Gray product put the colours of the lines side by
side, those of the first factor first, and the crossing exchanges the two groups.

## Main results

* `FurtherTheory.DefectColours.bilin_hcomp`, `bilin_box`, `vec_crossing`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorProduct Finset DefectTQFT
  DefectTQFT.StratifiedComplex DefectTQFT.ColourModel DefectTQFT.TensorValue

noncomputable section

universe u

namespace FurtherTheory.DefectColours

variable {D : DefectTQFT.DefectData.{u} 3} {Γ : Type} [Inhabited Γ] [Finite Γ] {k : Type}
  [Field k] {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} [DrawsLines glyph] (P : Presentation glyph)

section Pairs

variable {a b a₁ b₁ a₂ b₂ : D.Label 3} {f g : SurfaceWord A.data a b}
  {f₁ g₁ : SurfaceWord A.data a₁ b₁} {f₂ g₂ : SurfaceWord A.data a₂ b₂}
  {X X' : StepSequence G f g} {Y Y' : StepSequence G f₁ g₁}
  {U U' : StepSequence G f₂ g₂}

omit [Inhabited Γ] [Finite Γ] in
/-- The `j`-th colour of two groups. -/
theorem joined_apply {n : ℕ} (s t : ℕ → Γ) :
    (∀ i < n, joined n s t i = s i) ∧ ∀ i, joined n s t (n + i) = t i :=
  ⟨fun i hi => if_pos hi, fun i => by simp [joined]⟩

/-- A ball with two cells beside each other puts the colours of the first before those of the
second. -/
theorem bilin_two_cells (W : DefectBordism ((P.sphere X X').tensor (P.sphere Y Y')) (P.sphere U U'))
    {size : Fin 3 → ℝ} {μ : (Fin 3 → ℝ) → Mark D.Label} {o : Fin 3 → ℝ} {p : ℝ}
    (ho : o 0 = p ∧ o 1 = 1 ∧ o 2 = 0) (hs : ∀ i, 0 < size i) (hz : size 2 = 1)
    (hW : W.IsBallWithHoles μ size (P.sphereChart U U') (P.sphereChart X X') o
      (P.sphereChart Y Y') 0)
    (hR : IsRods (lineSet (boxWithHoles size [o, 0]) μ)
      (Sum.elim (Sum.elim (fun j : Fin X.gens.length => stubAt X p 1 j 0)
          fun j : Fin X'.gens.length => stubAt X' p 1 j (3 / 4))
        (Sum.elim (fun j : Fin Y.gens.length => stubAt Y 0 0 j 0)
          fun j : Fin Y'.gens.length => stubAt Y' 0 0 j (3 / 4)))
      (Sum.elim (Sum.elim (fun j : Fin X.gens.length => stubAt X p 1 j (1 / 4))
          fun j : Fin X'.gens.length => stubAt X' p 1 j 1)
        (Sum.elim (fun j : Fin Y.gens.length => stubAt Y 0 0 j (1 / 4))
          fun j : Fin Y'.gens.length => stubAt Y' 0 0 j 1)))
    (hU : U.gens.length = X.gens.length + Y.gens.length)
    (hU' : U'.gens.length = X'.gens.length + Y'.gens.length) (s s' t t' : ℕ → Γ) :
    bilin (colours D Γ k) (A := P.sphere X X') (B := P.sphere Y Y') W.toHom
        (lineVector (k := k) P X X' s s') (lineVector (k := k) P Y Y' t t') =
      lineVector P U U' (joined X.gens.length s t) (joined X'.gens.length s' t') := by
  classical
  obtain ⟨φ, hφ, hX, hY⟩ := hW
  obtain ⟨e, he⟩ := exists_rodEquiv (Γ := Γ) φ W.frontier hR
  refine ext_coeff fun σ => ?_
  obtain ⟨d, d', rfl⟩ := exists_lineState P U U' σ
  refine (coeff_bilin_single _ _ _ _).trans ?_
  have hholeX := sitsAt_hole P φ X X' hX
  have hholeY := sitsAt_hole P φ Y Y' hY
  obtain ⟨ho0, ho1, ho2⟩ := ho
  have hsx := fun (F : Colouring W.complex Γ) =>
    state_of_ports P X X' φ he hR (fun v => W.inMap (firstSummand v))
      (fun j => .inl (.inl j)) (fun j => .inl (.inr j))
      (fun j => ⟨_, hholeX.1 j, by
        simp only [Sum.elim_inl, ho0, ho1, ho2, zero_add]
        exact right_mem_segment ℝ _ _⟩)
      (fun j => ⟨_, hholeX.2 j, by
        simp only [Sum.elim_inl, Sum.elim_inr, ho0, ho1, ho2, zero_add]
        exact left_mem_segment ℝ _ _⟩) F s s'
  have hsy := fun (F : Colouring W.complex Γ) =>
    state_of_ports P Y Y' φ he hR (fun v => W.inMap (secondSummand v))
      (fun j => .inr (.inl j)) (fun j => .inr (.inr j))
      (fun j => ⟨_, hholeY.1 j, by
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_add]
        exact right_mem_segment ℝ _ _⟩)
      (fun j => ⟨_, hholeY.2 j, by
        simp only [Sum.elim_inr, Pi.zero_apply, zero_add]
        exact left_mem_segment ℝ _ _⟩) F t t'
  -- the stubs on the two horizontal faces of the box
  set lo : Fin X.gens.length ⊕ Fin Y.gens.length → Fin 3 → ℝ :=
    Sum.elim (fun i => stubAt X p 1 i 0) fun i => stubAt Y 0 0 i 0 with hlo
  set up : Fin X'.gens.length ⊕ Fin Y'.gens.length → Fin 3 → ℝ :=
    Sum.elim (fun i => stubAt X' p 1 i 1) fun i => stubAt Y' 0 0 i 1 with hup
  have hanti : ∀ j, lo j 1 = Sum.elim (fun i : Fin X.gens.length =>
      (1 : ℝ) + inward (lineY X.gens.length i))
        (fun i : Fin Y.gens.length => 0 + inward (lineY Y.gens.length i)) j := by
    rintro (j | j) <;> rfl
  have hanti' : ∀ j, up j 1 = Sum.elim (fun i : Fin X'.gens.length =>
      (1 : ℝ) + inward (lineY X'.gens.length i))
        (fun i : Fin Y'.gens.length => 0 + inward (lineY Y'.gens.length i)) j := by
    rintro (j | j) <;> rfl
  have honly : ∀ r ∈ lineSet (boxWithHoles size [o, 0]) μ,
      (r 2 = 0 → ∃ j, r = lo j) ∧ (r 2 = 1 → ∃ j, r = up j) := by
    intro r hr
    obtain ⟨i, hi⟩ := (hR.mem_iff r).1 hr
    rcases i with (i | i) | (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] at hi <;>
      rw [mem_stub (by norm_num)] at hi <;> obtain ⟨h₀, h₁, h₂, h₃⟩ := hi <;>
      refine ⟨fun hr2 => ?_, fun hr2 => ?_⟩
    · exact ⟨.inl i, funext fun l => by fin_cases l <;> simp [lo, stubAt, h₀, h₁, hr2]⟩
    · linarith
    · linarith
    · exact ⟨.inl i, funext fun l => by fin_cases l <;> simp [up, stubAt, h₀, h₁, hr2]⟩
    · exact ⟨.inr i, funext fun l => by fin_cases l <;> simp [lo, stubAt, h₀, h₁, hr2]⟩
    · linarith
    · linarith
    · exact ⟨.inr i, funext fun l => by fin_cases l <;> simp [up, stubAt, h₀, h₁, hr2]⟩
  have hout := fun (F : Colouring W.complex Γ) =>
    state_of_ports P U U' φ he hR W.outMap
      (fun j => Sum.map (fun i => Sum.inl i) (fun i => Sum.inl i) (blockOf hU j))
      (fun j => Sum.map (fun i => Sum.inr i) (fun i => Sum.inr i) (blockOf hU' j))
      (fun j => ⟨_, sitsAt_outer hφ hs false (fun j => linePoint P U U' (.inl j))
        (fun j => lo (blockOf hU j)) (fun j => by simp [chart_linePoint, lineAt])
        (fun j => isLow_linePoint P U U' _) (strictAnti_linePoint P U U').1
        (fun i j hij => by simp only [hanti]; exact strictAnti_blockOf hU hij)
        (fun r hr h0 => by
          obtain ⟨l, hl⟩ := (honly r hr).1 (by simpa using h0)
          exact ⟨Fin.cast hU.symm (finSumFinEquiv l), by simp [blockOf, hl]⟩) j, by
        rcases blockOf hU j with i | i <;>
          simp only [lo, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr] <;>
          exact left_mem_segment ℝ _ _⟩)
      (fun j => ⟨_, sitsAt_outer hφ hs true (fun j => linePoint P U U' (.inr j))
        (fun j => up (blockOf hU' j)) (fun j => by simp [chart_linePoint, lineAt])
        (fun j => isLow_linePoint P U U' _) (strictAnti_linePoint P U U').2
        (fun i j hij => by simp only [hanti']; exact strictAnti_blockOf hU' hij)
        (fun r hr h0 => by
          obtain ⟨l, hl⟩ := (honly r hr).2 (by simpa [hz] using h0)
          exact ⟨Fin.cast hU'.symm (finSumFinEquiv l), by simp [blockOf, hl]⟩) j, by
        rcases blockOf hU' j with i | i <;>
          simp only [up, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr] <;>
          exact right_mem_segment ℝ _ _⟩) F d d'
  rw [Nat.card_congr (e.subtypeEquiv (q := fun col =>
    (((∀ j : Fin X.gens.length, col (.inl (.inl j)) = s j) ∧
        ∀ j : Fin X'.gens.length, col (.inl (.inr j)) = s' j) ∧
      ((∀ j : Fin Y.gens.length, col (.inr (.inl j)) = t j) ∧
        ∀ j : Fin Y'.gens.length, col (.inr (.inr j)) = t' j)) ∧
    (∀ j : Fin U.gens.length,
      col (Sum.map (fun i => Sum.inl i) (fun i => Sum.inl i) (blockOf hU j)) = d j) ∧
      ∀ j : Fin U'.gens.length,
        col (Sum.map (fun i => Sum.inr i) (fun i => Sum.inr i) (blockOf hU' j)) = d' j)
    fun F => and_congr (and_congr (hsx F) (hsy F)) (hout F))]
  set c₀ :
      (Fin X.gens.length ⊕ Fin X'.gens.length) ⊕ (Fin Y.gens.length ⊕ Fin Y'.gens.length) → Γ :=
    Sum.elim (Sum.elim (fun j => s j) fun j => s' j) (Sum.elim (fun j => t j) fun j => t' j)
      with hc₀
  rw [card_le_one_solution (c₀ := c₀) fun col hcol => by
      funext i
      rcases i with (i | i) | (i | i)
      exacts [hcol.1.1.1 i, hcol.1.1.2 i, hcol.1.2.1 i, hcol.1.2.2 i]]
  have hb : ∀ j : Fin U.gens.length,
      c₀ (Sum.map (fun i => Sum.inl i) (fun i => Sum.inl i) (blockOf hU j)) =
        joined X.gens.length s t j :=
    (forall_blockOf hU (fun i => c₀ (Sum.map (fun i => Sum.inl i) (fun i => Sum.inl i) i)) _).2
      ⟨fun i => ((joined_apply s t).1 i i.isLt).symm, fun i => ((joined_apply s t).2 i).symm⟩
  have hb' : ∀ j : Fin U'.gens.length,
      c₀ (Sum.map (fun i => Sum.inr i) (fun i => Sum.inr i) (blockOf hU' j)) =
        joined X'.gens.length s' t' j :=
    (forall_blockOf hU' (fun i => c₀ (Sum.map (fun i => Sum.inr i) (fun i => Sum.inr i) i)) _).2
      ⟨fun i => ((joined_apply s' t').1 i i.isLt).symm, fun i => ((joined_apply s' t').2 i).symm⟩
  rw [coeff_lineVector]
  by_cases hd : lineState P U U' d d' =
      lineState P U U' (joined X.gens.length s t) (joined X'.gens.length s' t')
  · obtain ⟨h₁, h₂⟩ := (lineState_eq_iff P U U' _ _ _ _).1 hd
    rw [if_pos hd, if_pos, Nat.cast_one]
    exact ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩,
      fun j => (hb j).trans (h₁ j j.isLt).symm, fun j => (hb' j).trans (h₂ j j.isLt).symm⟩
  · rw [if_neg hd, if_neg, Nat.cast_zero]
    rintro ⟨-, h₁, h₂⟩
    exact hd ((lineState_eq_iff P U U' _ _ _ _).2
      ⟨fun j hj => (h₁ ⟨j, hj⟩).symm.trans (hb _), fun j hj => (h₂ ⟨j, hj⟩).symm.trans (hb' _)⟩)

end Pairs

variable {a b c : D.Label 3}

omit P in
/-- The Gray product has the lines of both factors. -/
theorem length_box {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X : StepSequence G f f') (Y : StepSequence G g g') :
    (X.box Y).gens.length = X.gens.length + Y.gens.length := by
  show ((X.whiskerRight g).comp (StepSequence.whiskerLeft f' Y)).gens.length = _
  rw [StepSequence.length_gens_comp]
  exact congrArg₂ (· + ·) (StepSequence.length_gens_whiskerRight (D := A.data) g X)
    (StepSequence.length_gens_whiskerLeft (D := A.data) f' Y)

/-- Horizontal composition puts the colours of the first factor first. -/
theorem bilin_hcomp {f g h : SurfaceWord A.data a b} (X X' : StepSequence G f g)
    (Y Y' : StepSequence G g h) (s s' t t' : ℕ → Γ) :
    bilin (colours D Γ k) (A := P.sphere X X') (B := P.sphere Y Y') (P.hcomp X X' Y Y').toHom
        (lineVector (k := k) P X X' s s') (lineVector (k := k) P Y Y' t t') =
      lineVector P (X.comp Y) (X'.comp Y') (joined X.gens.length s t)
        (joined X'.gens.length s' t') :=
  bilin_two_cells P (P.hcomp X X' Y Y') (p := 0) ⟨by simp, by simp, by simp⟩
    (fun i => by fin_cases i <;> simp) rfl (P.hcomp_isBall X X' Y Y') (isRods_hcomp X X' Y Y')
    (StepSequence.length_gens_comp X Y) (StepSequence.length_gens_comp X' Y') s s' t t'

/-- The Gray product puts the colours of the front factor first. -/
theorem bilin_box {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X X' : StepSequence G f f') (Y Y' : StepSequence G g g') (s s' t t' : ℕ → Γ) :
    bilin (colours D Γ k) (A := P.sphere X X') (B := P.sphere Y Y') (P.box X X' Y Y').toHom
        (lineVector (k := k) P X X' s s') (lineVector (k := k) P Y Y' t t') =
      lineVector P (X.box Y) (X'.box Y') (joined X.gens.length s t)
        (joined X'.gens.length s' t') :=
  bilin_two_cells P (P.box X X' Y Y') (p := 1) ⟨by simp, by simp, by simp⟩
    (fun i => by fin_cases i <;> simp) rfl (P.box_isBall X X' Y Y') (isRods_box X X' Y Y')
    (length_box X Y) (length_box X' Y') s s' t t'

/-- The crossing takes the colours of `X`, then `Y` to those of `Y`, then `X`. -/
theorem vec_crossing {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X : StepSequence G f f') (Y : StepSequence G g g') (s t t' s' : ℕ → Γ)
    [Decidable ((∀ j < X.gens.length, s j = s' j) ∧ ∀ j < Y.gens.length, t j = t' j)] :
    coeff (vec (colours D Γ k) (P.crossing X Y).toHom) (lineState P _ _
        (joined X.gens.length s t) (joined Y.gens.length t' s')) =
      if (∀ j < X.gens.length, s j = s' j) ∧ ∀ j < Y.gens.length, t j = t' j then 1 else 0 := by
  classical
  set U := (X.box (StepSequence.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y) with hUdef
  set U' := (StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g'))) with hU'def
  have hU : U.gens.length = X.gens.length + Y.gens.length := by
    rw [hUdef, StepSequence.length_gens_comp, length_box, length_box]
    simp [StepSequence.gens]
  have hU' : U'.gens.length = Y.gens.length + X.gens.length := by
    rw [hU'def, StepSequence.length_gens_comp, length_box, length_box]
    simp [StepSequence.gens]
  obtain ⟨φ, hφ⟩ := P.crossing_isBall X Y
  obtain ⟨e, he⟩ := exists_rodEquiv (Γ := Γ) φ (P.crossing X Y).frontier (isRods_crossing X Y)
  have hs : ∀ i, 0 < (![2, 2, 1] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> simp
  set lo : Fin X.gens.length ⊕ Fin Y.gens.length → Fin 3 → ℝ :=
    Sum.elim (fun i => stubAt X 1 1 i 0) fun i => stubAt Y 0 0 i 0 with hlo
  set up : Fin Y.gens.length ⊕ Fin X.gens.length → Fin 3 → ℝ :=
    Sum.elim (fun i => stubAt Y 0 1 i 1) fun i => stubAt X 1 0 i 1 with hup
  have hanti : ∀ j, lo j 1 = Sum.elim (fun i : Fin X.gens.length =>
      (1 : ℝ) + inward (lineY X.gens.length i))
        (fun i : Fin Y.gens.length => 0 + inward (lineY Y.gens.length i)) j := by
    rintro (j | j) <;> rfl
  have hanti' : ∀ j, up j 1 = Sum.elim (fun i : Fin Y.gens.length =>
      (1 : ℝ) + inward (lineY Y.gens.length i))
        (fun i : Fin X.gens.length => 0 + inward (lineY X.gens.length i)) j := by
    rintro (j | j) <;> rfl
  have honly : ∀ r ∈ lineSet (boxWithHoles ![2, 2, 1] []) (crossingMark glyph X Y),
      (r 2 = 0 → ∃ j, r = lo j) ∧ (r 2 = 1 → ∃ j, r = up j) := by
    intro r hr
    obtain ⟨i, hi⟩ := ((isRods_crossing X Y).mem_iff r).1 hr
    rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] at hi <;>
      rw [segment_eq_image'] at hi <;> obtain ⟨θ, -, rfl⟩ := hi <;>
      refine ⟨fun hr2 => ?_, fun hr2 => ?_⟩
    · obtain rfl : θ = 0 := by simpa [stubAt] using hr2
      exact ⟨.inl i, by simp [lo]⟩
    · obtain rfl : θ = 1 := by simpa [stubAt] using hr2
      exact ⟨.inr i, by simp [up]⟩
    · obtain rfl : θ = 0 := by simpa [stubAt] using hr2
      exact ⟨.inr i, by simp [lo]⟩
    · obtain rfl : θ = 1 := by simpa [stubAt] using hr2
      exact ⟨.inl i, by simp [up]⟩
  have key := fun (F : Colouring (P.crossing X Y).complex Γ) =>
    state_of_ports P U U' φ he (isRods_crossing X Y) (P.crossing X Y).outMap
      (fun j => blockOf hU j) (fun j => (blockOf hU' j).swap)
      (fun j => ⟨_, sitsAt_outer hφ hs false (fun j => linePoint P U U' (.inl j))
        (fun j => lo (blockOf hU j))
        (fun j => (congrFun (chart_linePoint P U U' (.inl j)) 2).trans rfl)
        (fun j => isLow_linePoint P U U' _) (strictAnti_linePoint P U U').1
        (fun i j hij => by simp only [hanti]; exact strictAnti_blockOf hU hij)
        (fun r hr h0 => by
          obtain ⟨l, hl⟩ := (honly r hr).1 (by simpa using h0)
          exact ⟨Fin.cast hU.symm (finSumFinEquiv l), by simp [blockOf, hl]⟩) j, by
        rcases blockOf hU j with i | i <;>
          simp only [lo, Sum.elim_inl, Sum.elim_inr] <;>
          exact left_mem_segment ℝ _ _⟩)
      (fun j => ⟨_, sitsAt_outer hφ hs true (fun j => linePoint P U U' (.inr j))
        (fun j => up (blockOf hU' j))
        (fun j => (congrFun (chart_linePoint P U U' (.inr j)) 2).trans rfl)
        (fun j => isLow_linePoint P U U' _) (strictAnti_linePoint P U U').2
        (fun i j hij => by simp only [hanti']; exact strictAnti_blockOf hU' hij)
        (fun r hr h0 => by
          obtain ⟨l, hl⟩ := (honly r hr).2 (by simpa using h0)
          exact ⟨Fin.cast hU'.symm (finSumFinEquiv l), by simp [blockOf, hl]⟩) j, by
        rcases blockOf hU' j with i | i <;>
          simp only [up, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr] <;>
          exact right_mem_segment ℝ _ _⟩) F
      (joined X.gens.length s t) (joined Y.gens.length t' s')
  rw [coeff_vec, Nat.card_congr (e.subtypeEquiv (q := fun col =>
    (∀ j : Fin U.gens.length, col (blockOf hU j) = joined X.gens.length s t j) ∧
      ∀ j : Fin U'.gens.length,
        col (blockOf hU' j).swap = joined Y.gens.length t' s' j) key)]
  have h₁ := fun col : Fin X.gens.length ⊕ Fin Y.gens.length → Γ =>
    forall_blockOf hU col (joined X.gens.length s t)
  have h₂ := fun col : Fin X.gens.length ⊕ Fin Y.gens.length → Γ =>
    forall_blockOf hU' (fun i => col i.swap) (joined Y.gens.length t' s')
  simp only [h₁, h₂, Sum.swap_inl, Sum.swap_inr, (joined_apply s t).2, (joined_apply t' s').2,
    fun (i : Fin X.gens.length) => (joined_apply s t).1 i i.isLt,
    fun (i : Fin Y.gens.length) => (joined_apply t' s').1 i i.isLt]
  rw [card_le_one_solution (c₀ := Sum.elim (fun j : Fin X.gens.length => s j)
    fun j : Fin Y.gens.length => t j) fun col hcol => by
      funext i
      rcases i with i | i
      exacts [hcol.1.1 i, hcol.1.2 i]]
  by_cases hm : (∀ j < X.gens.length, s j = s' j) ∧ ∀ j < Y.gens.length, t j = t' j
  · rw [if_pos hm, if_pos, Nat.cast_one]
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun j => hm.2 j j.isLt, fun j => hm.1 j j.isLt⟩
  · rw [if_neg hm, if_neg, Nat.cast_zero]
    rintro ⟨-, h₃, h₄⟩
    exact hm ⟨fun j hj => h₄ ⟨j, hj⟩, fun j hj => h₃ ⟨j, hj⟩⟩

end FurtherTheory.DefectColours

end
