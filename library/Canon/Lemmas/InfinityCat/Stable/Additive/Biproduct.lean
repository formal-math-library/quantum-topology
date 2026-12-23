import Canon.Lemmas.InfinityCat.Stable.Additive.Product
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Biproducts in the homotopy category of a stable ∞-category

The pushout `Z` of a span `x ← 0 → y` is a coproduct in the homotopy category.  The cofibres of
`y ⟶ Z` and `x ⟶ Z` are `x` and `y` again, by pasting, and the square of the two projections is
a pullback square with zero last corner, so `Z` is a product as well.  By cancellation the fibre
of a retraction of `x ⟶ Z` is a complement of `x`, whence the sum has inverses.

## Main results

* `InfinityCat.hasBinaryBiproducts_hoFunctor`: biproducts.
* `InfinityCat.exists_complement`: the section behind the inverses.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated.HomotopyCategory (homMk homMk_comp_homMk)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

omit [Quasicategory C] in
/-- The row `j` of the outer square of a rectangle is the composite of those of the two small
squares. -/
theorem exists_outerRow (D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (j : Fin 2) {u v w : C _⦋0⦌}
    (a : Edge u v) (b : Edge v w)
    (ha : (stdSimplex.δ 2 ▷ Δ[1] ≫ D).app _ (unitSquareEdge 0 j 1 j (Fin.zero_le _) le_rfl).edge = a.edge)
    (hb : (stdSimplex.δ 0 ▷ Δ[1] ≫ D).app _ (unitSquareEdge 0 j 1 j (Fin.zero_le _) le_rfl).edge = b.edge) :
    ∃ c : Edge u w,
      (stdSimplex.δ 1 ▷ Δ[1] ≫ D).app _ (unitSquareEdge 0 j 1 j (Fin.zero_le _) le_rfl).edge = c.edge ∧
        homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated := by
  let s : ((Δ[2] : SSet.{u}) ⊗ Δ[1]) _⦋2⦌ :=
    (stdSimplex.triangle 0 1 2 (by decide) (by decide), stdSimplex.triangle j j j le_rfl le_rfl)
  have h : ∀ i : Fin 3, C.δ i (D.app _ s) =
      (stdSimplex.δ i ▷ Δ[1] ≫ D).app _ (unitSquareEdge 0 j 1 j (Fin.zero_le _) le_rfl).edge := fun i => by
    refine (SSet.δ_naturality_apply D i s).symm.trans (congrArg (D.app _) (Prod.ext ?_ ?_)) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases i <;> fin_cases l <;> rfl
  have h₂ : C.δ 2 (D.app _ s) = a.edge := (h 2).trans ha
  have h₀ : C.δ 0 (D.app _ s) = b.edge := (h 0).trans hb
  have hsrc : C.δ 1 (C.δ 1 (D.app _ s)) = u := by
    rw [← a.src_eq, ← h₂]
    exact (ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl)
      (D.app _ s)).symm
  have htgt : C.δ 0 (C.δ 1 (D.app _ s)) = w := by
    rw [← b.tgt_eq, ← h₀]
    exact ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl) (D.app _ s)
  exact ⟨Edge.mk (C.δ 1 (D.app _ s)) hsrc htgt, (h 1).symm,
    homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := a) (e₁₂ := b) (D.app _ s) h₂ h₀ rfl).toTruncated⟩

omit [Quasicategory C] in
/-- Two squares share the column along which they are pasted when they agree on its edge. -/
theorem column_eq (z r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : z.app _ (unitSquareEdge 1 0 1 1).edge = r.app _ (unitSquareEdge 0 0 0 1).edge) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ r := by
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ (h.trans ?_))
  · rw [SSet.yonedaEquiv_comp]
    refine congrArg (z.app (op ⦋1⦌)) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · rw [SSet.yonedaEquiv_comp]
    refine congrArg (r.app (op ⦋1⦌)) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

omit [Quasicategory C] in
/-- A transposed square on an edge. -/
theorem transposition_app_edge (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j k l : Fin 2)
    (h₁ : i ≤ k) (h₂ : j ≤ l) :
    (squareTransposition ≫ z).app _ (unitSquareEdge i j k l h₁ h₂).edge =
      z.app _ (unitSquareEdge j i l k h₂ h₁).edge :=
  rfl

variable (hC : IsStableCategory C) [HasZeroMorphisms (hoFunctor.obj C)]

include hC

/-- Two vertices are the middle corners of a pushout square on a zero vertex. -/
theorem exists_coproductSquare (x y : C _⦋0⦌) :
    ∃ (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (Z : C _⦋0⦌) (a : Edge x Z) (b : Edge y Z),
      IsZeroVertex C (z.app _ (unitSquareVertex 0 0)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      z.app _ (unitSquareEdge 1 0 1 1).edge = a.edge ∧
      z.app _ (unitSquareEdge 0 1 1 1).edge = b.edge := by
  obtain ⟨o, ho⟩ := hC.exists_zero
  have ho' := isZero_hoObj ho
  obtain ⟨e, -⟩ := TwoCells.exists_homMk_eq (0 : hoObj o ⟶ hoObj x)
  obtain ⟨e', -⟩ := TwoCells.exists_homMk_eq (0 : hoObj o ⟶ hoObj y)
  obtain ⟨f, -⟩ := TwoCells.exists_homMk_eq (0 : hoObj x ⟶ hoObj o)
  obtain ⟨f', -⟩ := TwoCells.exists_homMk_eq (0 : hoObj y ⟶ hoObj o)
  obtain ⟨w, he, -, he', -⟩ := exists_square_of_homMk_eq e f e' f' (ho'.eq_of_src _ _)
  obtain ⟨z, hz, hpo⟩ := exists_pushoutSquare_of_stable hC (squareSpan.ι ≫ w)
  have h10 : z.app _ (unitSquareEdge 0 0 1 0).edge = e.edge :=
    (congrArg (fun φ : (squareSpan : SSet.{u}) ⟶ C => φ.app (op ⦋1⦌)
      ⟨(unitSquareEdge 0 0 1 0).edge, Or.inr fun l => by fin_cases l <;> rfl⟩) hz).trans he
  have h01 : z.app _ (unitSquareEdge 0 0 0 1).edge = e'.edge :=
    (congrArg (fun φ : (squareSpan : SSet.{u}) ⟶ C => φ.app (op ⦋1⦌)
      ⟨(unitSquareEdge 0 0 0 1).edge, Or.inl fun l => by fin_cases l <;> rfl⟩) hz).trans he'
  refine ⟨z, z.app _ (unitSquareVertex 1 1), ((unitSquareEdge 1 0 1 1).map z).ofEq ?_ rfl,
    ((unitSquareEdge 0 1 1 1).map z).ofEq ?_ rfl, ?_, hpo, rfl, rfl⟩
  · exact ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans
      ((congrArg (C.δ 0) h10).trans e.tgt_eq)
  · exact ((unitSquareEdge 0 0 0 1).map z).tgt_eq.symm.trans
      ((congrArg (C.δ 0) h01).trans e'.tgt_eq)
  · rw [show z.app (op ⦋0⦌) (unitSquareVertex 0 0) = o from
      ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans ((congrArg (C.δ 1) h10).trans e.src_eq)]
    exact ho

/-- The cofibre of one summand projects onto the other. -/
theorem exists_projection (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsZeroVertex C (z.app _ (unitSquareVertex 0 0)))
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    {x y Z : C _⦋0⦌} (a : Edge x Z) (b : Edge y Z)
    (ha : z.app _ (unitSquareEdge 1 0 1 1).edge = a.edge)
    (hb : z.app _ (unitSquareEdge 0 1 1 1).edge = b.edge) :
    ∃ (r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (x' : C _⦋0⦌) (p : Edge Z x'),
      IsZeroVertex C (r.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map r) ((unitSquareTriangle 1 0).map r) ∧
      r.app _ (unitSquareEdge 0 0 1 0).edge = b.edge ∧
      r.app _ (unitSquareEdge 1 0 1 1).edge = p.edge ∧
      IsIso (homMk a.toTruncated ≫ homMk p.toTruncated) ∧
      (homMk b.toTruncated ≫ homMk p.toTruncated : hoObj y ⟶ hoObj x') = 0 := by
  obtain ⟨r, hr, hzero, hpo⟩ := exists_nullPushout hC b
  have hZ : r.app _ (unitSquareVertex 1 0) = Z :=
    ((unitSquareEdge 0 0 1 0).map r).tgt_eq.symm.trans ((congrArg (C.δ 0) hr).trans b.tgt_eq)
  let p : Edge Z (r.app _ (unitSquareVertex 1 1)) :=
    ((unitSquareEdge 1 0 1 1).map r).ofEq hZ rfl
  refine ⟨r, _, p, hzero, hpo, hr, rfl, ?_, ?_⟩
  · obtain ⟨D, hD₂, hD₀⟩ := exists_rectangle (squareTransposition ≫ z) (squareTransposition ≫ r)
      (column_eq _ _ ((transposition_app_edge z 1 0 1 1 _ _).trans (hb.trans (hr.symm.trans
        (transposition_app_edge r 0 0 0 1 _ _).symm))))
    obtain ⟨c, hc, hac⟩ := exists_outerRow D 1 a p
      ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋1⦌)
        (unitSquareEdge 0 1 1 1).edge) hD₂).trans ha)
      (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋1⦌)
        (unitSquareEdge 0 1 1 1).edge) hD₀)
    have ho : IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D))
        ((unitSquareTriangle 1 0).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D)) :=
      isPushoutSquare_outer (by rw [hD₂, isPushoutSquare_transposition_iff]; exact h)
        (by rw [hD₀, isPushoutSquare_transposition_iff]; exact hpo)
    have hbot := isIso_homMk_bottom _ ho (by
      refine IsZero.isIso (isZero_hoObj ?_) (isZero_hoObj ?_) _
      · refine cast (congrArg (IsZeroVertex C) ?_) h₀
        exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋0⦌)
          (unitSquareVertex 0 0)) hD₂).symm.trans (congrArg (D.app (op ⦋0⦌))
            (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl))
      · refine cast (congrArg (IsZeroVertex C) ?_) hzero
        exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋0⦌)
          (unitSquareVertex 1 0)) hD₀).symm.trans (congrArg (D.app (op ⦋0⦌))
            (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)))
    rw [hac, ← SSet.isInvertibleEdge_iff_isIso_homMk, ← hc]
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).2 hbot
  · have h0 := isZero_hoObj hzero
    let t : Edge y (r.app _ (unitSquareVertex 1 1)) :=
      ((unitSquareEdge 0 0 1 1).map r).ofEq
        (((unitSquareEdge 0 0 1 0).map r).src_eq.symm.trans ((congrArg (C.δ 1) hr).trans b.src_eq))
        rfl
    let l : Edge y (r.app _ (unitSquareVertex 0 1)) :=
      ((unitSquareEdge 0 0 0 1).map r).ofEq
        (((unitSquareEdge 0 0 1 0).map r).src_eq.symm.trans ((congrArg (C.δ 1) hr).trans b.src_eq))
        rfl
    let s := (unitSquareTriangle 1 0).map r
    let s' := (unitSquareTriangle 0 1).map r
    refine ((homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := b) (e₁₂ := p) (e₀₂ := t) s.simplex
      (s.d₂.trans hr) s.d₀ s.d₁).toTruncated).trans (homMk_comp_homMk (Edge.CompStruct.mk
        (e₀₁ := l) (e₁₂ := (unitSquareEdge 0 1 1 1).map r) (e₀₂ := t)
        s'.simplex s'.d₂ s'.d₀ s'.d₁).toTruncated).symm).trans ?_
    let l' : hoObj y ⟶ hoObj (r.app _ (unitSquareVertex 0 1)) := homMk l.toTruncated
    exact (congrArg (fun k : hoObj y ⟶ hoObj (r.app _ (unitSquareVertex 0 1)) =>
      k ≫ (homMk ((unitSquareEdge 0 1 1 1).map r).toTruncated :
        hoObj (r.app _ (unitSquareVertex 0 1)) ⟶ hoObj (r.app _ (unitSquareVertex 1 1))))
      (h0.eq_of_tgt l'
      (0 : hoObj y ⟶ hoObj (r.app _ (unitSquareVertex 0 1))))).trans zero_comp

/-- **The homotopy category of a stable ∞-category has binary biproducts.** -/
theorem hasBinaryBiproducts_hoFunctor : HasBinaryBiproducts (hoFunctor.obj C) := by
  refine ⟨fun X Y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, hoObj x = X := ⟨X.as.as, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y, hoObj y = Y := ⟨Y.as.as, rfl⟩
  obtain ⟨z, Z, a, b, h₀, hpo, ha, hb⟩ := exists_coproductSquare hC x y
  obtain ⟨-, x', p, -, -, -, -, hφ, hbp⟩ := exists_projection hC z h₀ hpo a b ha hb
  obtain ⟨r, y', q, hr₀, hr, hra, hrq, hψ, haq⟩ := exists_projection hC (squareTransposition ≫ z)
    h₀ ((isPushoutSquare_transposition_iff z).2 hpo) b a hb ha
  obtain ⟨o, ho⟩ := hC.exists_zero
  have ho' := isZero_hoObj ho
  obtain ⟨f, -⟩ := TwoCells.exists_homMk_eq (0 : hoObj x' ⟶ hoObj o)
  obtain ⟨f', -⟩ := TwoCells.exists_homMk_eq (0 : hoObj y' ⟶ hoObj o)
  obtain ⟨R, hp, hf, hq, -⟩ := exists_square_of_homMk_eq p f q f' (ho'.eq_of_tgt _ _)
  have hR₁ : IsZeroVertex C (R.app _ (unitSquareVertex 1 1)) := by
    rw [show R.app (op ⦋0⦌) (unitSquareVertex 1 1) = o from
      ((unitSquareEdge 1 0 1 1).map R).tgt_eq.symm.trans ((congrArg (C.δ 0) hf).trans f.tgt_eq)]
    exact ho
  obtain ⟨D, hD₂, hD₀⟩ := exists_rectangle r R (column_eq _ _ (hrq.trans hq.symm))
  obtain ⟨c, hc, hac⟩ := exists_outerRow D 0 a p
    ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋1⦌)
      (unitSquareEdge 0 0 1 0).edge) hD₂).trans hra)
    ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋1⦌)
      (unitSquareEdge 0 0 1 0).edge) hD₀).trans hp)
  have hO := isPushoutSquare_of_isIso_horizontal hC (stdSimplex.δ 1 ▷ Δ[1] ≫ D) (by
      rw [← SSet.isInvertibleEdge_iff_isIso_homMk]
      exact cast (congrArg C.IsInvertibleEdge hc.symm)
        ((SSet.isInvertibleEdge_iff_isIso_homMk c).2 (hac ▸ hφ))) (by
      refine IsZero.isIso (isZero_hoObj ?_) (isZero_hoObj ?_) _
      · refine cast (congrArg (IsZeroVertex C) ?_) hr₀
        exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋0⦌)
          (unitSquareVertex 0 1)) hD₂).symm.trans (congrArg (D.app (op ⦋0⦌))
            (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl))
      · refine cast (congrArg (IsZeroVertex C) ?_) hR₁
        exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋0⦌)
          (unitSquareVertex 1 1)) hD₀).symm.trans (congrArg (D.app (op ⦋0⦌))
            (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)))
  have hRpb := (isPullbackSquare_iff_isPushoutSquare_of_stable hC R).2
    (hD₀ ▸ isPushoutSquare_right (D := D) (hD₂.symm ▸ hr) hO)
  let i : hoObj x ⟶ hoObj Z := homMk a.toTruncated
  let j : hoObj y ⟶ hoObj Z := homMk b.toTruncated
  let P : hoObj Z ⟶ hoObj x' := homMk p.toTruncated
  let Q : hoObj Z ⟶ hoObj y' := homMk q.toTruncated
  have : IsIso (i ≫ P) := hφ
  have : IsIso (j ≫ Q) := hψ
  let B : BinaryBicone (hoObj x) (hoObj y) :=
    { pt := hoObj Z
      fst := P ≫ inv (i ≫ P)
      snd := Q ≫ inv (j ≫ Q)
      inl := i
      inr := j
      inl_fst := (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id (i ≫ P))
      inl_snd := by
        rw [← Category.assoc, show i ≫ Q = 0 from haq, zero_comp]
      inr_fst := by
        rw [← Category.assoc, show j ≫ P = 0 from hbp, zero_comp]
      inr_snd := (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id (j ≫ Q)) }
  have hcol : ∀ (T : hoFunctor.obj C) (u : hoObj x ⟶ T) (v : hoObj y ⟶ T),
      ∃! m : hoObj Z ⟶ T, i ≫ m = u ∧ j ≫ m = v := fun T u v => by
    obtain ⟨t, rfl⟩ : ∃ t, hoObj t = T := ⟨T.as.as, rfl⟩
    exact existsUnique_desc z h₀ hpo a b ha hb u v
  have hlim : ∀ (T : hoFunctor.obj C) (u : T ⟶ hoObj x) (v : T ⟶ hoObj y),
      ∃! m : T ⟶ hoObj Z, m ≫ B.fst = u ∧ m ≫ B.snd = v := fun T u v => by
    obtain ⟨t, rfl⟩ : ∃ t, hoObj t = T := ⟨T.as.as, rfl⟩
    obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ := existsUnique_lift R hR₁ hRpb p q hp hq (u ≫ i ≫ P) (v ≫ j ≫ Q)
    have key : ∀ n : hoObj t ⟶ hoObj Z, n ≫ B.fst = u ∧ n ≫ B.snd = v ↔
        n ≫ P = u ≫ i ≫ P ∧ n ≫ Q = v ≫ j ≫ Q := fun n =>
      and_congr ((Category.assoc _ _ _).symm.congr_left.trans (IsIso.comp_inv_eq _))
        ((Category.assoc _ _ _).symm.congr_left.trans (IsIso.comp_inv_eq _))
    exact ⟨m, (key m).2 ⟨hm₁, hm₂⟩, fun n hn => hu n ((key n).1 hn)⟩
  exact ⟨⟨⟨B,
    ⟨BinaryFan.IsLimit.mk _ (fun u v => (hlim _ u v).choose)
        (fun u v => (hlim _ u v).choose_spec.1.1) (fun u v => (hlim _ u v).choose_spec.1.2)
        (fun u v m h₁ h₂ => (hlim _ u v).choose_spec.2 m ⟨h₁, h₂⟩),
      BinaryCofan.IsColimit.mk _ (fun u v => (hcol _ u v).choose)
        (fun u v => (hcol _ u v).choose_spec.1.1) (fun u v => (hcol _ u v).choose_spec.1.2)
        (fun u v m h₁ h₂ => (hcol _ u v).choose_spec.2 m ⟨h₁, h₂⟩)⟩⟩⟩⟩

/-- **A retraction of a summand has a complement**: if `V` retracts `i` and `Q` kills `i` and
retracts `j`, some `w` is a section of `Q` killed by `V`. -/
theorem exists_complement {x Z y : C _⦋0⦌} (i : hoObj x ⟶ hoObj Z) (j : hoObj y ⟶ hoObj Z)
    (V : hoObj Z ⟶ hoObj x) (Q : hoObj Z ⟶ hoObj y) (hV : i ≫ V = 𝟙 _) (hiQ : i ≫ Q = 0)
    (hjQ : j ≫ Q = 𝟙 _) :
    ∃ w : hoObj y ⟶ hoObj Z, w ≫ Q = 𝟙 _ ∧ w ≫ V = 0 := by
  obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq V
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq i
  obtain ⟨K, y'', f'', g, k, d, τ₁, τ₂, hy, hpb⟩ := hC.exists_fiber v
  obtain ⟨N, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨-, hw, -⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map N) (τ₂ := (unitSquareTriangle 1 0).map N) h₁ h₂
  have hN₀ : IsZeroVertex C (N.app _ (unitSquareVertex 0 1)) := hw.symm ▸ hy
  have hN : IsPullbackSquare ((unitSquareTriangle 0 1).map N) ((unitSquareTriangle 1 0).map N) :=
    (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map N)
      (τ₂ := (unitSquareTriangle 1 0).map N) h₁ h₂).2 hpb
  have hNk : N.app _ (unitSquareEdge 0 0 1 0).edge = k.edge :=
    ((unitSquareTriangle 1 0).map N).d₂.symm.trans ((congrArg (C.δ 2) h₂).trans τ₂.d₂)
  have hNv : N.app _ (unitSquareEdge 1 0 1 1).edge = v.edge :=
    ((unitSquareTriangle 1 0).map N).d₀.symm.trans ((congrArg (C.δ 0) h₂).trans τ₂.d₀)
  have hkV : homMk k.toTruncated ≫ homMk v.toTruncated = (0 : hoObj K ⟶ hoObj x) :=
    ((homMk_comp_homMk τ₂.toTruncated).trans (homMk_comp_homMk τ₁.toTruncated).symm).trans
      ((congrArg (fun l : hoObj K ⟶ hoObj y'' =>
        l ≫ (homMk g.toTruncated : hoObj y'' ⟶ hoObj x))
        ((isZero_hoObj hy).eq_of_tgt _ (0 : hoObj K ⟶ hoObj y''))).trans zero_comp)
  obtain ⟨o, ho⟩ := hC.exists_zero
  obtain ⟨e, -⟩ := TwoCells.exists_homMk_eq (0 : hoObj o ⟶ hoObj K)
  obtain ⟨e', -⟩ := TwoCells.exists_homMk_eq (0 : hoObj o ⟶ hoObj x)
  obtain ⟨L, he, hLk, -, hLa⟩ :=
    exists_square_of_homMk_eq e k e' a ((isZero_hoObj ho).eq_of_src _ _)
  have hL₀ : IsZeroVertex C (L.app _ (unitSquareVertex 0 0)) := by
    rw [show L.app (op ⦋0⦌) (unitSquareVertex 0 0) = o from
      ((unitSquareEdge 0 0 1 0).map L).src_eq.symm.trans ((congrArg (C.δ 1) he).trans e.src_eq)]
    exact ho
  obtain ⟨D, hD₂, hD₀⟩ := exists_rectangle L (squareTransposition ≫ N)
    (column_eq _ _ (hLk.trans (hNk.symm.trans (transposition_app_edge N 0 0 0 1 _ _).symm)))
  obtain ⟨c, hc, hac⟩ := exists_outerRow D 1 a v
    ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋1⦌)
      (unitSquareEdge 0 1 1 1).edge) hD₂).trans hLa)
    ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋1⦌)
      (unitSquareEdge 0 1 1 1).edge) hD₀).trans hNv)
  have hO := isPushoutSquare_of_isIso_horizontal hC (stdSimplex.δ 1 ▷ Δ[1] ≫ D) (by
      refine IsZero.isIso (isZero_hoObj ?_) (isZero_hoObj ?_) _
      · refine cast (congrArg (IsZeroVertex C) ?_) hL₀
        exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋0⦌)
          (unitSquareVertex 0 0)) hD₂).symm.trans (congrArg (D.app (op ⦋0⦌))
            (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl))
      · refine cast (congrArg (IsZeroVertex C) ?_) hN₀
        exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋0⦌)
          (unitSquareVertex 1 0)) hD₀).symm.trans (congrArg (D.app (op ⦋0⦌))
            (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl))) (by
      rw [← SSet.isInvertibleEdge_iff_isIso_homMk]
      refine cast (congrArg C.IsInvertibleEdge hc.symm)
        ((SSet.isInvertibleEdge_iff_isIso_homMk c).2 ?_)
      exact (hac.symm.trans hV).symm ▸ IsIso.id (hoObj x))
  have hLpo := (isPullbackSquare_iff_isPushoutSquare_of_stable hC L).1 (hD₂ ▸ isPullbackSquare_left
    (D := D) (hD₀.symm ▸ (isPullbackSquare_transposition_iff N).2 hN)
    ((isPullbackSquare_iff_isPushoutSquare_of_stable hC _).2 hO))
  obtain ⟨m, ⟨hkm, ham⟩, -⟩ := existsUnique_desc L hL₀ hLpo k a hLk hLa (𝟙 (hoObj K))
    (0 : hoObj x ⟶ hoObj K)
  refine ⟨j ≫ m ≫ homMk k.toTruncated, ?_, ?_⟩
  · obtain ⟨_, -, huniq⟩ := existsUnique_desc L hL₀ hLpo k a hLk hLa
      (homMk k.toTruncated ≫ Q) (0 : hoObj x ⟶ hoObj y)
    have e : m ≫ homMk k.toTruncated ≫ Q = Q :=
      (huniq _ ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hkm).trans (Category.id_comp _)),
        (Category.assoc _ _ _).symm.trans ((congrArg (fun l : hoObj x ⟶ hoObj K =>
          l ≫ ((homMk k.toTruncated : hoObj K ⟶ hoObj Z) ≫ Q)) ham).trans zero_comp)⟩).trans
        (huniq _ ⟨rfl, hiQ⟩).symm
    exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·)
      ((Category.assoc _ _ _).trans e)).trans hjQ)
  · exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (m ≫ ·) hkV).trans comp_zero))).trans comp_zero)

end InfinityCat
