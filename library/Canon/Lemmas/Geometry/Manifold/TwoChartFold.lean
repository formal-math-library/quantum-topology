import Canon.Lemmas.Geometry.Manifold.PlanarDiagramExamples

/-!
# A fold line in two charts

The plane with one vertical fold line is covered by the two half planes `y₁ < 1` and `-1 < y₁`,
which both contain a piece of the line. Over the two sides of the line the sheets of the first chart
are glued to those of the second by any two bijections. The gluing has arc data exactly when the two
bijections come from fold gluing data, an isomorphism of the pairs `(S, T)` of the two charts, and
these gluings are sheet data of the graphic. -/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace GenericMap.TwoChartFold

/-! ### The fold line and the two charts -/

/-- The vertical line `y₀ = 0` of the plane. -/
def line : Set (Fin 2 → ℝ) := {q | q 0 = 0}

theorem isClosed_line : IsClosed line := isClosed_eq (continuous_apply 0) continuous_const

theorem convex_line : Convex ℝ line := convex_hyperplane ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _

/-- The graphic in the plane with one fold curve of index `+1`, the line `y₀ = 0`, and no points. -/
def graphic : Graphic2D (univ : Set (Fin 2 → ℝ)) where
  Curve := Unit
  curve := fun _ => line
  foldIndex := fun _ => 1
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := subset_univ _
  isPreconnected := fun _ => convex_line.isPreconnected
  isLocalGraph := fun _ p _ => ⟨fun _ => 0, contDiffAt_const, univ, univ_mem, by
    simp only [inter_univ]; rfl⟩
  closure_subset := fun _ => by
    rw [isClosed_line.closure_eq]
    exact inter_subset_left.trans (subset_union_left.trans subset_union_left)
  disjoint := fun _ => by simp
  disjoint_morse_cusp := by simp
  transverse := fun c c' h => (h (Subsingleton.elim c c')).elim
  no_triple := fun c p _ => absurd (c.injective (Subsingleton.elim (c 0) (c 1))) (by decide)
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

theorem graphic_locus : graphic.locus = line := by
  show (⋃ _ : Unit, line) ∪ ↑(∅ : Finset (Fin 2 → ℝ)) ∪ ↑(∅ : Finset (Fin 2 → ℝ)) = line
  rw [iUnion_const, Finset.coe_empty, union_empty, union_empty]

theorem graphic_smoothFold (c : graphic.Curve) : graphic.smoothFold c = line := by
  have h : (⋃ (c' : graphic.Curve) (_ : c' ≠ c), graphic.curve c') = ∅ := by
    simp only [iUnion_eq_empty]
    exact fun c' h => absurd (Subsingleton.elim (α := Unit) c' c) h
  rw [Graphic2D.smoothFold, h, sdiff_empty]
  rfl

theorem graphic_foldLocus (ε : ℤˣ) : graphic.foldLocus ε = {q | q ∈ line ∧ ε = 1} := by
  ext q
  simp only [Graphic2D.foldLocus, mem_iUnion, exists_prop, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, hq⟩ => ⟨hq, h.symm⟩, fun ⟨hq, h⟩ => ⟨(), h.symm, hq⟩⟩

/-- The half plane `y₁ < 1` (`false`) and the half plane `-1 < y₁` (`true`). -/
def chart (i : Bool) : Set (Fin 2 → ℝ) := if i then {q | -1 < q 1} else {q | q 1 < 1}

theorem isOpen_chart (i : Bool) : IsOpen (chart i) := by
  cases i
  · exact isOpen_lt (continuous_apply 1) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply 1)

theorem convex_chart (i : Bool) : Convex ℝ (chart i) := by
  cases i
  · exact convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
  · exact convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _

/-- The horizontal axis lies in both charts. -/
theorem mem_chart {q : Fin 2 → ℝ} (h : q 1 = 0) (i : Bool) : q ∈ chart i := by
  cases i
  · show q 1 < 1
    rw [h]
    exact zero_lt_one
  · show -1 < q 1
    rw [h]
    exact neg_one_lt_zero

theorem iUnion_chart : ⋃ i, chart i = univ := by
  refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
  rcases lt_or_ge (q 1) 1 with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, show -1 < q 1 by linarith⟩

/-- A set that meets the line is a chart of fold type. -/
theorem kindIn_eq {V : Set (Fin 2 → ℝ)} (h : (V ∩ line).Nonempty) :
    graphic.kindIn V = .folds 1 := by
  classical
  unfold Graphic2D.kindIn
  rw [if_neg, if_neg, if_pos]
  · rwa [graphic_locus]
  · rintro ⟨c, c', h, -⟩
    exact h (Subsingleton.elim (α := Unit) c c')
  · simp [graphic]

theorem kindIn_chart (i : Bool) : graphic.kindIn (chart i) = .folds 1 :=
  kindIn_eq ⟨0, mem_chart rfl i, rfl⟩

/-! ### The two sides of the line -/

variable {V : Set (Fin 2 → ℝ)}

/-- The side of the line on which a point lies: `true` on the right. -/
def side (q : ↥(V \ graphic.locus)) : Bool := decide (0 < q.1 0)

theorem coord_ne (q : ↥(V \ graphic.locus)) : q.1 0 ≠ 0 := fun h =>
  q.2.2 (graphic_locus.symm.subset h)

theorem continuous_side : Continuous (side (V := V)) := by
  have hc : Continuous fun q : ↥(V \ graphic.locus) => q.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
  · have h : side ⁻¹' {true} = {q : ↥(V \ graphic.locus) | 0 ≤ q.1 0} := by
      ext q
      simp only [side, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (coord_ne q).symm⟩
    rw [h]
    exact isClosed_le continuous_const hc
  · have h : side ⁻¹' {true} = {q : ↥(V \ graphic.locus) | 0 < q.1 0} := by
      ext q
      simp [side]
    rw [h]
    exact isOpen_lt continuous_const hc

/-- The side of the line on which a component lies. -/
def sideOf : ConnectedComponents ↥(V \ graphic.locus) → Bool :=
  continuous_side.connectedComponentsLift

/-- The point `(1, 0)` on the right of the line, `(-1, 0)` on its left. -/
def base (b : Bool) : Fin 2 → ℝ := ![if b then 1 else -1, 0]

theorem base_notMem (b : Bool) : base b ∉ graphic.locus := by
  rw [graphic_locus]
  intro h
  have h : base b 0 = 0 := h
  cases b <;> simp [base] at h

/-- In a convex set the components off the line are told apart by their sides. -/
theorem sideOf_injective (hV : Convex ℝ V) : Function.Injective (sideOf (V := V)) := by
  intro C C' h
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨q', rfl⟩ := ConnectedComponents.surjective_coe C'
  have h : decide (0 < q.1 0) = decide (0 < q'.1 0) := h
  rcases lt_or_gt_of_ne (coord_ne q) with hq | hq
  · have hq' : q'.1 0 < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) (coord_ne q')
      rw [decide_eq_true h', decide_eq_false hq.not_gt] at h
      exact Bool.false_ne_true h
    refine FoldLine.mk_eq_mk_of_mem (K := V \ graphic.locus) (A := V ∩ {q | q 0 < 0})
      (hV.inter (convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)).isPreconnected
      (fun r hr => ⟨hr.1, fun hl => ?_⟩) ⟨q.2.1, hq⟩ ⟨q'.2.1, hq'⟩
    exact hr.2.ne (graphic_locus.subset hl)
  · have hq' : 0 < q'.1 0 := by
      rw [decide_eq_true hq] at h
      exact of_decide_eq_true h.symm
    refine FoldLine.mk_eq_mk_of_mem (K := V \ graphic.locus) (A := V ∩ {q | 0 < q 0})
      (hV.inter (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)).isPreconnected
      (fun r hr => ⟨hr.1, fun hl => ?_⟩) ⟨q.2.1, hq⟩ ⟨q'.2.1, hq'⟩
    exact hr.2.ne' (graphic_locus.subset hl)

/-- The two components of a chart without the line. -/
def sideEquiv (i : Bool) : ConnectedComponents ↥(chart i \ graphic.locus) ≃ (Fin 1 → Bool) where
  toFun := fun C _ => sideOf C
  invFun := fun r => .mk ⟨base (r 0), mem_chart rfl i, base_notMem _⟩
  left_inv := fun C => sideOf_injective (convex_chart i) <| by
    show decide (0 < base (sideOf C) 0) = sideOf C
    cases sideOf C <;> simp [base]
  right_inv := fun r => by
    funext k
    rw [Subsingleton.elim k 0]
    show decide (0 < base (r 0) 0) = r 0
    cases r 0 <;> simp [base]

/-- The component next to a point of the line on its side `σ` lies on the side `σ`. -/
theorem sideOf_of_isSideAt {C : ConnectedComponents ↥(V \ graphic.locus)} {p : Fin 2 → ℝ}
    (hp : p ∈ line) {σ : ℤˣ} (hC : IsSideAt C p σ) : sideOf C = decide (σ = 1) := by
  obtain ⟨s, ⟨h, rfl⟩, hs⟩ := (hC.and self_mem_nhdsWithin).exists
  have hs' : (0 : ℝ) < s := hs
  have hp0 : p 0 = 0 := hp
  show decide (0 < (p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 0) = _
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp [hp0, hs']
  · simp [hp0, hs'.le]

/-! ### The sheets -/

variable (S : Type) [Finite S]

/-- The gluing of the charts over a side of the line, given that of the first to the second. -/
def glueSide (γ : ∀ b : Bool, Equiv.Perm ((FoldLine.foldSheets S).Region fun _ => b)) :
    Bool → Bool → ∀ b : Bool, Equiv.Perm ((FoldLine.foldSheets S).Region fun _ => b)
  | false, true => γ
  | true, false => fun b => (γ b).symm
  | _, _ => fun _ => Equiv.refl _

variable {S} in
theorem glueSide_trans (γ : ∀ b : Bool, Equiv.Perm ((FoldLine.foldSheets S).Region fun _ => b))
    (i j k b : Bool) : (glueSide S γ i j b).trans (glueSide S γ j k b) = glueSide S γ i k b := by
  cases i <;> cases j <;> cases k <;> first | rfl | exact Equiv.self_trans_symm _

/-- Both charts have the sheets `S` on the left of the line, and `S` with a pair on its right; over
the side `b` of the line the sheets of the first chart are glued to those of the second by `γ b`. -/
def sheetData (γ : ∀ b : Bool, Equiv.Perm ((FoldLine.foldSheets S).Region fun _ => b)) :
    SheetData graphic.locus graphic.kindIn chart where
  loc := fun _ => .folds (FoldLine.foldSheets S)
  kind_loc := fun i => (kindIn_chart i).symm
  region := sideEquiv
  glue := fun i j C =>
    have h : ∀ k (hk : chart i ∩ chart j ⊆ chart k),
        sideEquiv k (componentsIncl (sdiff_subset_sdiff_left hk) C) = fun _ => sideOf C :=
      fun k hk => by obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C; rfl
    (Equiv.cast (congrArg (FoldLine.foldSheets S).Region (h i inter_subset_left))).trans
      ((glueSide S γ i j (sideOf C)).trans
        (Equiv.cast (congrArg (FoldLine.foldSheets S).Region (h j inter_subset_right))).symm)
  cocycle := fun i j k y h => Equiv.ext fun s =>
    DFunLike.congr_fun (glueSide_trans γ i j k (decide (0 < y 0))) s

variable {S}

theorem glue_mk (γ : ∀ b : Bool, Equiv.Perm ((FoldLine.foldSheets S).Region fun _ => b))
    (i j : Bool) (q : ↥((chart i ∩ chart j) \ graphic.locus)) :
    (sheetData S γ).glue i j (.mk q) = glueSide S γ i j (side q) :=
  Equiv.ext fun _ => rfl

/-! ### Fold gluing data -/

/-- The gluing of the sheets over the side `b` of the line given by fold gluing data `(φ, ψ)`: `φ`
on the left, `φ` on the sheets `S` and `ψ` on the pair on the right. -/
def glueOf (g : FoldGluingData (FoldLine.foldSheets S) (FoldLine.foldSheets S)) (b : Bool) :
    Equiv.Perm ((FoldLine.foldSheets S).Region fun _ => b) :=
  Equiv.sumCongr g.1 (Equiv.sigmaCongrRight fun _ => g.2)

/-- The sheets of `S`, kept from one region to another. -/
def keep {r r' : Fin 1 → Bool} (h : r 0 = false) :
    (FoldLine.foldSheets S).Region r → (FoldLine.foldSheets S).Region r'
  | .inl s => .inl s
  | .inr ⟨⟨k, hk⟩, _⟩ => absurd (h.symm.trans (Subsingleton.elim k 0 ▸ hk)) Bool.false_ne_true

/-- The inclusion at the wall of a fold chart keeps the sheets of `S`. -/
theorem isInclAt_keep (w : (LocalSheetData.folds (FoldLine.foldSheets S)).Wall)
    {r r' : Fin 1 → Bool} (h : r 0 = false) (h' : r' 0 = true) :
    (LocalSheetData.folds (FoldLine.foldSheets S)).IsInclAt w
      (keep h : _ → (FoldLine.foldSheets S).Region r') := by
  obtain ⟨k, b, hb⟩ := w
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have h₁ : b = r := funext fun k => by rw [Subsingleton.elim k 0, hb, h]
  have h₂ : (fun k => b k || decide (k = 0)) = r' := funext fun k => by
    rw [Subsingleton.elim k 0, h']
    simp
  refine ⟨h₁, h₂, ?_⟩
  subst h₁ h₂
  rintro (s | ⟨⟨k, hk⟩, t⟩)
  · rfl
  · exact absurd (h.symm.trans (Subsingleton.elim k 0 ▸ hk)) Bool.false_ne_true

/-- The point `(1, 0)` or `(-1, 0)` of the overlap of two charts. -/
def overlapPoint (i j b : Bool) : ↥((chart i ∩ chart j) \ graphic.locus) :=
  ⟨base b, ⟨mem_chart rfl i, mem_chart rfl j⟩, base_notMem b⟩

theorem side_overlapPoint (i j b : Bool) : side (overlapPoint i j b) = b := by
  show decide (0 < base b 0) = b
  cases b <;> simp [base]

/-- The component of `(±1, 0)` in the overlap lies on the side `±1` of the origin. -/
theorem isSideAt_overlapPoint (i j b : Bool) :
    IsSideAt (.mk (overlapPoint i j b) : ConnectedComponents ↥((chart i ∩ chart j) \ graphic.locus))
      0 (if b then 1 else -1) := by
  refine eventually_nhdsWithin_of_forall fun s hs => ?_
  have hs : (0 : ℝ) < s := hs
  have e : ((0 : Fin 2 → ℝ) + ((((if b then 1 else -1 : ℤˣ) : ℤ) : ℝ) * s) •
      (Pi.single 0 1 : Fin 2 → ℝ)) 0 = if b then s else -s := by
    cases b <;> simp
  have hb : decide ((0 : ℝ) < ((0 : Fin 2 → ℝ) + ((((if b then 1 else -1 : ℤˣ) : ℤ) : ℝ) * s) •
      (Pi.single 0 1 : Fin 2 → ℝ)) 0) = b := by
    rw [e]
    cases b
    · simp [hs.le]
    · simp [hs]
  refine ⟨⟨⟨mem_chart (by simp) i, mem_chart (by simp) j⟩, fun h => ?_⟩,
    sideOf_injective ((convex_chart i).inter (convex_chart j))
      (hb.trans (side_overlapPoint i j b).symm)⟩
  have h := e.symm.trans (graphic_locus.subset h)
  cases b
  · exact hs.ne' (neg_eq_zero.1 h)
  · exact hs.ne' h

/-- Permutations of `A` and of `A ⊕ P`, the second of which extends the first, are given by a
permutation of `A` and one of `P`. -/
theorem exists_sumCongr {A E P : Type} [Finite A] [IsEmpty E] [Finite P] (α : Equiv.Perm (A ⊕ E))
    (β : Equiv.Perm (A ⊕ P)) (h : ∀ a a', α (.inl a) = .inl a' → β (.inl a) = .inl a') :
    ∃ (φ : Equiv.Perm A) (ψ : Equiv.Perm P),
      (∀ a, α (.inl a) = .inl (φ a)) ∧ β = Equiv.sumCongr φ ψ := by
  let φ : Equiv.Perm A := (Equiv.sumEmpty A E).symm.trans (α.trans (Equiv.sumEmpty A E))
  have hφ (a : A) : α (.inl a) = .inl (φ a) :=
    ((Equiv.sumEmpty A E).symm_apply_apply (α (.inl a))).symm
  have hβ (a : A) : β (.inl a) = .inl (φ a) := h a _ (hφ a)
  obtain ⟨⟨φ', ψ⟩, hψ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    (σ := β) (by rintro _ ⟨a, rfl⟩; exact ⟨φ a, (hβ a).symm⟩)
  have hφ' : φ = φ' := Equiv.ext fun a => Sum.inl_injective <| by
    rw [← hβ, ← hψ]
    rfl
  exact ⟨φ, ψ, hφ, by rw [← hψ, hφ']; rfl⟩

/-- The gluing over the two sides of the line is given by fold gluing data exactly when it takes
each sheet of `S` on the right to the sheet that it has on the left. -/
theorem exists_eq_glueOf_iff
    (γ : ∀ b : Bool, Equiv.Perm ((FoldLine.foldSheets S).Region fun _ => b)) :
    (∃ g : FoldGluingData (FoldLine.foldSheets S) (FoldLine.foldSheets S), γ = glueOf g) ↔
      ∀ s : S, γ true (.inl s) = keep rfl (γ false (.inl s)) := by
  constructor
  · rintro ⟨g, rfl⟩ s
    rfl
  · intro h
    have : IsEmpty (Σ k : {k : Fin 1 // (fun _ : Fin 1 => false) k = true},
        (FoldLine.foldSheets S).T k.1) := ⟨fun t => Bool.false_ne_true t.1.2⟩
    have : Finite (Σ k : {k : Fin 1 // (fun _ : Fin 1 => true) k = true},
        (FoldLine.foldSheets S).T k.1) :=
      inferInstanceAs (Finite (Σ _ : {k : Fin 1 // (fun _ : Fin 1 => true) k = true}, Bool))
    obtain ⟨φ, ψ, hφ, hψ⟩ := exists_sumCongr (A := S) (γ false) (γ true) fun s s' hs =>
      (h s).trans (congrArg (keep rfl) hs)
    let u : Unique {k : Fin 1 // (fun _ : Fin 1 => true) k = true} :=
      ⟨⟨⟨0, rfl⟩⟩, fun _ => Subsingleton.elim _ _⟩
    let e := Equiv.uniqueSigma fun _ : {k : Fin 1 // (fun _ : Fin 1 => true) k = true} => Bool
    refine ⟨(φ, e.permCongr ψ), funext fun b => ?_⟩
    cases b
    · refine Equiv.ext ?_
      rintro (s | t)
      · exact hφ s
      · exact absurd t.1.2 Bool.false_ne_true
    · refine hψ.trans (congrArg (Equiv.sumCongr φ) (Equiv.ext fun t => ?_))
      obtain ⟨k, t⟩ := t
      obtain rfl : k = ⟨0, rfl⟩ := Subsingleton.elim _ _
      exact (e.symm_apply_apply _).symm

/-- Gluing by fold gluing data commutes with the inclusion across the line. -/
theorem glueSide_incl (g : FoldGluingData (FoldLine.foldSheets S) (FoldLine.foldSheets S))
    (i j : Bool) {b b' : Bool} (hb : b = false) (hb' : b' = true)
    {w : (LocalSheetData.folds (FoldLine.foldSheets S)).Wall}
    {e e' : (FoldLine.foldSheets S).Region (fun _ => b) →
      (FoldLine.foldSheets S).Region fun _ => b'}
    (he : (LocalSheetData.folds (FoldLine.foldSheets S)).IsInclAt w e)
    (he' : (LocalSheetData.folds (FoldLine.foldSheets S)).IsInclAt w e')
    (s : (FoldLine.foldSheets S).Region fun _ => b) :
    glueSide S (glueOf g) i j b' (e s) = e' (glueSide S (glueOf g) i j b s) := by
  subst hb hb'
  obtain rfl := FoldLine.isInclAt_unique he (isInclAt_keep w rfl rfl)
  obtain rfl := FoldLine.isInclAt_unique he' (isInclAt_keep w rfl rfl)
  rcases s with s | t
  · cases i <;> cases j <;> rfl
  · exact absurd t.1.2 Bool.false_ne_true

/-- The arcs of the two charts, glued by fold gluing data: the line is the one wall of each chart.
-/
def arcData (g : FoldGluingData (FoldLine.foldSheets S) (FoldLine.foldSheets S)) :
    (sheetData S (glueOf g)).ArcData graphic.smoothFold graphic.foldIndex where
  wall := fun _ _ _ => ⟨0, fun _ => false, rfl⟩
  lower_side := fun _ a p hp C hC => funext fun _ =>
    (sideOf_of_isSideAt (graphic_smoothFold a ▸ hp.2) hC).trans
      (decide_eq_false (show ¬ (-1 : ℤˣ) = 1 by decide))
  upper_side := fun _ a p hp C hC => funext fun k =>
    (sideOf_of_isSideAt (graphic_smoothFold a ▸ hp.2) hC).trans (by
      rw [Subsingleton.elim k 0]
      rfl)
  glue_incl := fun i j a p hi hj D D' hD hD' e e' he he' s => by
    have hb := (sideOf_of_isSideAt (graphic_smoothFold a ▸ hi.2) hD).trans
      (decide_eq_false (show ¬ (-1 : ℤˣ) = 1 by decide))
    have hb' := (sideOf_of_isSideAt (graphic_smoothFold a ▸ hi.2) hD').trans (decide_eq_true rfl)
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe D
    obtain ⟨q', rfl⟩ := ConnectedComponents.surjective_coe D'
    exact glueSide_incl g i j hb hb' he he' s
  wall_injOn := fun _ x hx => hx.elim

/-- Arc data of the two charts exist exactly when the gluing over the two sides of the line is given
by fold gluing data. -/
theorem nonempty_arcData_iff
    (γ : ∀ b : Bool, Equiv.Perm ((FoldLine.foldSheets S).Region fun _ => b)) :
    Nonempty ((sheetData S γ).ArcData graphic.smoothFold graphic.foldIndex) ↔
      ∃ g : FoldGluingData (FoldLine.foldSheets S) (FoldLine.foldSheets S), γ = glueOf g := by
  have h0 (c : graphic.Curve) : (0 : Fin 2 → ℝ) ∈ graphic.smoothFold c := by
    rw [graphic_smoothFold]
    rfl
  constructor
  · rintro ⟨A⟩
    have key : ∀ (s : S) (b b' : Bool), side (overlapPoint false true false) = b →
        side (overlapPoint false true true) = b' → ∀ h : b = false,
        γ b' (.inl s) = keep h (γ b (.inl s)) := by
      rintro s _ _ rfl rfl h
      exact A.glue_incl false true () 0 ⟨mem_chart rfl _, h0 _⟩ ⟨mem_chart rfl _, h0 _⟩
        (.mk (overlapPoint false true false)) (.mk (overlapPoint false true true))
        (isSideAt_overlapPoint false true false) (isSideAt_overlapPoint false true true)
        (keep h) (keep h) (isInclAt_keep _ h (side_overlapPoint false true true))
        (isInclAt_keep _ h (side_overlapPoint false true true)) (.inl s)
    exact (exists_eq_glueOf_iff γ).2 fun s =>
      key s false true (side_overlapPoint _ _ _) (side_overlapPoint _ _ _) rfl
  · rintro ⟨g, rfl⟩
    exact ⟨arcData g⟩

/-! ### The charts -/

/-- The prism over a chart is a normal-coordinate neighbourhood of the fold normal form. -/
theorem isModelNbhd (i : Bool) :
    IsModelNbhd (prism graphic.locus univ) (fun ε => prism (graphic.foldLocus ε) univ)
      (prism (chart i) univ) [SingularityType.fold.normalForm 1] := by
  have hσ : (((1 : ℤˣ) : ℤ) : ℝ) ≠ 0 := by norm_num
  refine ⟨0, ⟨mem_chart rfl i, mem_univ _⟩, id, SwapCharts.isFlagChartAt_id 0, rfl, contDiffOn_id,
    injOn_id _, ?_, fun ε => ?_⟩
  · rw [image_id, image_id, FoldLine.iUnion_mem_singleton, FoldLine.normalForm_fold,
      FoldLine.graphic_foldF hσ, graphic_locus]
    ext y
    exact and_congr_left fun _ => ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  · beta_reduce
    rw [image_id, image_id, FoldLine.iUnion_mem_singleton, FoldLine.normalForm_fold,
      FoldLine.foldGraphic_foldF hσ, graphic_foldLocus]
    ext y
    exact and_congr_left fun _ => ⟨fun h => ⟨h.1.1, (FoldLine.pos_iff_eq_one ε).2 h.1.2⟩,
      fun h => ⟨⟨h.1, (FoldLine.pos_iff_eq_one ε).1 h.2⟩, mem_univ _⟩⟩

/-- The sheet data of the graphic for the cover by the two half planes, glued by fold gluing data.
-/
def sheetData2D (g : FoldGluingData (FoldLine.foldSheets S) (FoldLine.foldSheets S)) :
    SheetData2D graphic chart :=
  { toSheetData := sheetData S (glueOf g)
    isOpen := fun i => ⟨chart i, isOpen_chart i, (inter_univ _).symm⟩
    iUnion_eq := iUnion_chart
    no_quadruple := fun e => absurd (Fintype.card_le_of_embedding e) (by simp)
    triple := fun e => absurd (Fintype.card_le_of_embedding e) (by simp)
    double := fun i j _ => ⟨by simp [graphic], by
      rw [graphic_locus]
      exact (((convex_chart i).inter (convex_chart j)).inter convex_line).isPreconnected,
      fun c c' h => absurd (Subsingleton.elim (α := Unit) c c') h⟩
    contractible := fun i => (convex_chart i).contractibleSpace ⟨0, mem_chart rfl i⟩
    model := fun i => ⟨[SingularityType.fold.normalForm 1], by
      rw [kindIn_chart]
      exact Or.inl ⟨1, rfl⟩, isModelNbhd i⟩
    arcs := arcData g }

end GenericMap.TwoChartFold
