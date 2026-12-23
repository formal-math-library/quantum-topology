/-
The membrane of a square step as a cycle step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepFar
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMapsMembrane

/-!
# Square steps as cycle steps

The membrane foam of a square step and the slab foam of a cycle step round the same quadrilateral
differ in the centre of the membrane only.  They have the same colourings, surfaces and circles,
hence the same colour matrix, so what holds for cycle steps, far commutation for example, holds
for the steps of the complex of a diagram.

* `GlFoam.IsSquareStep.hasArcs_membrane`: the circles of a membrane foam as arcs of a step.
* `GlFoam.isArcExchange_stepArc`: circles round a cycle with exits reach the planes.
* `GlFoam.IsCycleStep.colourMatrix_membrane`: the same colour matrix.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} {Q : Fin n → ℝ × ℝ}
  {left : Bool}

/-- The pigments of the triangles of a membrane foam are those of the two webs and the membrane. -/
theorem IsSquareStep.pigments_membrane (hs : IsSquareStep Γ Γ' P)
    (y : Colouring N (membraneFoam hs)) (t : Fin (polygonSize Γ Γ' 4)) :
    y.pigments t = polygonPigments ((FoamBetween.membrane hs).bottomPigments y)
      ((FoamBetween.membrane hs).topPigments y)
      (y.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0)) 4 t := by
  obtain ⟨f, k, rfl⟩ := membraneFan_surjective t
  refine (pigments_membraneFan hs y f k).trans ?_
  rcases f with e | e | u
  · exact (bottomPigments_membrane hs y e).symm.trans
      (polygonPigments_lower _ _ _ (n := 4) (e, k)).symm
  · exact (topPigments_membrane hs y e).symm.trans
      (polygonPigments_upper _ _ _ (n := 4) (e, k)).symm
  · exact (polygonPigments_membrane _ _ _ k).symm

/-- The circles of a coloured membrane foam are the arcs of a step. -/
theorem IsSquareStep.hasArcs_membrane (hs : IsSquareStep Γ Γ' P)
    (y : Colouring N (FoamBetween.membrane hs).toSlab.toFoam) (i j : Fin N) :
    SlabFoam.HasArcs y i j (SlabFoam.StepArc
      (fun p => Parted (Γ.coloursAt ((FoamBetween.membrane hs).bottomPigments y) p) i j)
      (fun p => Parted (Γ'.coloursAt ((FoamBetween.membrane hs).topPigments y) p) i j)
      fun p q => Parted (rimColours P ((FoamBetween.membrane hs).bottomPigments y)
        ((FoamBetween.membrane hs).topPigments y)
        (y.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0)) p q) i j) :=
  SlabFoam.hasArcs_cycleStep (W := (FoamBetween.membrane hs).toSlab) (Equiv.refl _)
    (fun _ => rfl) hs.isPolygonStep.toFlowStep.isFanTriangulation y (hs.pigments_membrane y) i j

/-- Two cycles with different points that turn alike have the same sides. -/
theorem exists_side_iff_of_polygonTurns_eq {k : ℕ} [NeZero k] {R : Fin k → ℝ × ℝ}
    (hQ : Function.Injective Q) (hn : 3 ≤ n) (hR : Function.Injective R) (hk : 3 ≤ k)
    (h : ∀ p q, polygonTurns Q p q = polygonTurns R p q) (p q : ℝ × ℝ) :
    (∃ i, s(Q i, Q (i + 1)) = s(p, q)) ↔ ∃ i, s(R i, R (i + 1)) = s(p, q) := by
  have key : ∀ {n : ℕ} [NeZero n] {Q : Fin n → ℝ × ℝ}, Function.Injective Q → 3 ≤ n →
      ((∃ i, s(Q i, Q (i + 1)) = s(p, q)) ↔ polygonTurns Q p q ≠ 0) := by
    intro n _ Q hQ hn
    refine ⟨?_, fun h0 => ?_⟩
    · rintro ⟨i, hi⟩
      rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [polygonTurns_side hQ hn]
      · rw [show polygonTurns Q (Q (i + 1)) (Q i) = -polygonTurns Q (Q i) (Q (i + 1)) by
          simp only [polygonTurns, ← Finset.sum_neg_distrib, neg_sub], polygonTurns_side hQ hn]
        decide
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (not_not.1 (mt polygonTurns_eq_zero h0))
      exact ⟨i, hi⟩
  rw [key hQ hn, key hR hk, h]

/-- The arcs of a coloured step round a cycle with exits are exchanged by the identity. -/
theorem isArcExchange_stepArc (hQ : Function.Injective Q) (hn : 3 ≤ n)
    {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    {S : Finset (Fin N)} (hγ : Γ.IsColouring γ) (hγ' : Γ'.IsColouring γ')
    (hy : IsPigmentStep γ γ' S Q) (ex : HasExits Γ Γ' Q) (i j : Fin N) :
    SlabFoam.IsArcExchange
      (SlabFoam.StepArc (fun p => Parted (Γ.coloursAt γ p) i j)
        (fun p => Parted (Γ'.coloursAt γ' p) i j)
        fun p q => Parted (rimColours Q γ γ' S p q) i j)
      (SlabFoam.StepArc (fun p => Parted (Γ.coloursAt γ p) i j)
        (fun p => Parted (Γ'.coloursAt γ' p) i j)
        fun p q => Parted (rimColours Q γ γ' S p q) i j) id id := by
  set A := fun p => Parted (Γ.coloursAt γ p) i j
  set A' := fun p => Parted (Γ'.coloursAt γ' p) i j
  set B := fun p q => Parted (rimColours Q γ γ' S p q) i j
  have unique : ∀ a b a' b' v, SlabFoam.StepArc A A' B a b → SlabFoam.StepArc A A' B a' b' →
      (v.2 ≤ 0 ∨ 1 ≤ v.2) → (v = a ∨ v = b) → (v = a' ∨ v = b') → a = a' ∧ b = b' := by
    intro a b a' b' v hab hab' hv hva hva'
    cases hab <;> cases hab' <;> rcases hva with rfl | rfl <;> rcases hva' with e | e <;>
      simp only [Prod.mk.injEq] at e hv ⊢ <;>
      first | (norm_num at hv; done) | (norm_num at e; done) | tauto
  have exit : ∀ a b, SlabFoam.StepArc A A' B a b →
      ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧
        Relation.EqvGen (SlabFoam.StepArc A A' B) a w := by
    intro a b hab
    cases hab with
    | lower p hp => exact ⟨_, Or.inl le_rfl, .refl _⟩
    | upper p hp => exact ⟨(p, 1), Or.inr le_rfl, .rel _ _ (.upper p hp)⟩
    | side p q hp =>
      obtain ⟨x, hx, hpx⟩ := exists_exit_of_parted_rimColours hQ hn hγ hγ' hy ex.first ex.second
        ex.both hp
      have lift : ∀ {u v : ℝ × ℝ}, Relation.EqvGen B u v →
          Relation.EqvGen (SlabFoam.StepArc A A' B) (u, 1 / 2) (v, 1 / 2) := by
        intro u v huv
        induction huv with
        | rel u v huv => exact .rel _ _ (.side u v huv)
        | refl u => exact .refl _
        | symm u v _ ih => exact ih.symm _ _
        | trans u v w _ _ ih ih' => exact ih.trans _ _ _ ih'
      rcases hx with hx | hx
      · exact ⟨(x, 0), Or.inl le_rfl,
          (lift hpx).trans _ _ _ (Relation.EqvGen.symm _ _ (.rel _ _ (.lower x hx)))⟩
      · exact ⟨(x, 1), Or.inr le_rfl, (lift hpx).trans _ _ _ (.rel _ _ (.upper x hx))⟩
  exact ⟨unique, unique, exit, exit, fun a b hab => .rel a b hab, fun a b hab => .rel a b hab⟩

/-- **Square steps as cycle steps.**  The membrane foam of a square step has the colour matrix of
an undecorated cycle step round a cycle that turns alike, if circles along it have exits. -/
theorem IsCycleStep.colourMatrix_membrane (h : IsCycleStep Γ Γ' 1 Q left)
    (hs : IsSquareStep Γ Γ' P) (hturn : ∀ p q, polygonTurns Q p q = polygonTurns P p q)
    (ex : HasExits Γ Γ' Q) :
    SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab =
      SlabFoam.colourMatrix N (h.slab 1) := by
  classical
  set W := (FoamBetween.membrane hs).toSlab
  set V := h.slab 1
  have hR : Function.Injective P := hs.isPolygonStep.toFlowStep.injective
  have hside := exists_side_iff_of_polygonTurns_eq h.injective h.three_le hR (by norm_num) hturn
  have hsides : polygonSides Q = polygonSides P := by
    ext e
    induction e using Sym2.ind with
    | h p q => simpa [polygonSides] using hside p q
  have hstep : ∀ {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
      {S : Finset (Fin N)}, IsPigmentStep γ γ' S Q ↔ IsPigmentStep γ γ' S P := by
    intro γ γ' S
    simp only [IsPigmentStep, hturn]
  let Rel : Colouring N W.toFoam → Colouring N V.toFoam → Prop := fun y c =>
    V.bottomPigments c = (FoamBetween.membrane hs).bottomPigments y ∧
      V.topPigments c = (FoamBetween.membrane hs).topPigments y ∧
      c.1 h.membraneFacet = y.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0)
  have forth : ∀ y, ∃ c, Rel y c := fun y => by
    obtain ⟨a, ha⟩ := exists_membranePigment hs y
    obtain ⟨c, hb, ht, hS⟩ := h.exists_colouring 1
      ((FoamBetween.membrane hs).isColouring_bottomPigments y)
      ((FoamBetween.membrane hs).isColouring_topPigments y) (by rw [ha]; simp)
      (hstep.2 (isPigmentStep_membrane hs y))
    exact ⟨c, hb, ht, hS⟩
  have back : ∀ c, ∃ y, Rel y c := fun c => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h.card_membrane c)
    have hc := hstep.1 (h.isPigmentStep 1 c)
    rw [ha] at hc
    obtain ⟨y, hb, ht, hS⟩ := exists_membraneColouring hs
      (V.isColouring_bottomPigments c) (V.isColouring_topPigments c) hc
    exact ⟨y, hb.symm, ht.symm, ha.trans hS.symm⟩
  choose f hf using forth
  choose g hg using back
  have hgf : ∀ y, g (f y) = y := fun y =>
    membraneColouring_ext hs ((hg _).1.symm.trans (hf y).1) ((hg _).2.1.symm.trans (hf y).2.1)
      ((hg _).2.2.symm.trans (hf y).2.2)
  have hfg : ∀ c, f (g c) = c := fun c =>
    h.colouring_ext 1 ((hf _).1.trans (hg c).1.symm) ((hf _).2.1.trans (hg c).2.1.symm)
  have euler : ∀ y (Sel : Finset (Fin N) → Prop),
      eulerChar V.vertex (Finset.univ.filter fun t => Sel ((f y).pigments t)) =
        eulerChar W.vertex (Finset.univ.filter fun t => Sel (y.pigments t)) := by
    intro y Sel
    obtain ⟨a, ha⟩ := exists_membranePigment hs y
    obtain ⟨e₀, e₁, e₂⟩ := hf y
    refine (h.eulerChar_selection 1 (f y) Sel).trans ?_
    refine Eq.trans ?_ (eulerChar_membrane_select hs y ha Sel).symm
    rw [e₀, e₁, e₂]
    erw [ha]
    unfold middleGraph PlaneWeb.selectedPairs
    rw [hsides, polygonSides]
  refine SlabFoam.colourMatrix_eq_of_arcs ⟨f, g, hgf, hfg⟩
    (fun y => (hf y).1.trans (SlabFoam.bottomPigments_toSlab _ _).symm)
    (fun y => (hf y).2.1.trans (SlabFoam.topPigments_toSlab _ _).symm) (fun y => ?_)
    (fun y i => ?_) (fun y i j => ?_) id id (fun _ _ => rfl) (fun _ _ => rfl) fun y i j => ?_
  · refine (h.numerator_slab 1 (f y)).trans ?_
    rw [show ((1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ) : MvPolynomial (Fin 1) ℤ) = 1
      from rfl, map_one]
    exact (numerator_membrane hs y).symm
  · convert euler y (fun s => i ∈ s)
    all_goals (unfold Colouring.monochrome; congr!)
  · convert euler y (fun s => ¬ (i ∈ s ↔ j ∈ s))
    all_goals (unfold Colouring.bichrome; congr!)
  · set γ := (FoamBetween.membrane hs).bottomPigments y
    set γ' := (FoamBetween.membrane hs).topPigments y
    set S := y.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0)
    have hy : IsPigmentStep γ γ' S Q := hstep.2 (isPigmentStep_membrane hs y)
    have hB : (fun p q => Parted (rimColours P γ γ' S p q) i j) =
        fun p q => Parted (rimColours Q γ γ' S p q) i j := by
      funext p q
      simp only [rimColours, hside p q]
    have hc : ∀ t, (f y).pigments t = polygonPigments γ γ' S n t := fun t => by
      have e := congrFun (h.pigments_eq 1 (f y)) t
      rwa [(hf y).1, (hf y).2.1, (hf y).2.2] at e
    refine ⟨_, _, hB ▸ hs.hasArcs_membrane y i j,
      SlabFoam.hasArcs_cycleStep (W := V) (Equiv.refl _) (fun _ => rfl)
        h.flowStep.isFanTriangulation (f y) hc i j, ?_⟩
    exact isArcExchange_stepArc h.injective h.three_le
      ((FoamBetween.membrane hs).isColouring_bottomPigments y)
      ((FoamBetween.membrane hs).isColouring_topPigments y) hy ex i j

end GlFoam
