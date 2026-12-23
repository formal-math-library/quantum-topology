/-
The simplices of the nerve of a categorical 2-group whose edges are all the unit.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.TensorCat.Picard.Nerve.Kan
import Canon.Lemmas.TensorCat.Picard.Nerve.Spheres

/-!
# Subcomplexes cut out by a condition on edges

* `FurtherTheory.kanComplex_of_edges`: in a Kan complex the simplices whose edges lie in a class
  that contains, with two sides of a triangle, the third form a Kan complex.
* `FurtherTheory.subsingleton_pi_one_of_classOf_eq_one`: in the nerve of a categorical 2-group
  the simplices whose edges have trivial class form a complex with trivial fundamental group.
* `FurtherTheory.subsingleton_pi_one_unitEdges`: so do the simplices of the nerve of the
  Brauer–Picard 2-group whose edges are all equivalent to `C`.
-/

noncomputable section

universe u w

namespace FurtherTheory

open CategoryTheory Simplicial Opposite

open scoped Topology

/-- **A Kan subcomplex from a class of edges** that contains, with two sides of a triangle, the
third. -/
theorem kanComplex_of_edges {X : SSet.{u}} [SSet.KanComplex X] (A : X.Subcomplex)
    (E : X _⦋1⦌ → Prop) (hA : ∀ (n : ℕ) (x : X _⦋n⦌),
      x ∈ A.obj (op ⦋n⦌) ↔ ∀ f : ⦋1⦌ ⟶ ⦋n⦌, E (X.map f.op x))
    (ht : ∀ (t : X _⦋2⦌) (i : Fin 3), (∀ j ≠ i, E (X.δ j t)) → E (X.δ i t)) :
    SSet.KanComplex (A : SSet.{u}) := by
  refine SSet.KanComplex.iff.2 fun n i f hf => ?_
  match n, i, f, hf with
  | 0, i, f, _ =>
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨SSet.stdSimplex.σ 0 ≫ f j hj, fun j' hj' => ?_⟩
    obtain rfl : j' = j := by omega
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  | n + 1, i, f, hf =>
    have hg : SSet.horn.IsCompatible (X := X) (i := i) fun j hj => f j hj ≫ A.ι := by
      rw [SSet.horn.isCompatible_iff]
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf.δ_pred_comp j k hj hk hjk]
    obtain ⟨φ, hφ⟩ := hg.exists_lift_of_kanComplex
    let y : X _⦋n + 2⦌ := SSet.yonedaEquiv φ
    have hE : ∀ j, j ≠ i → ∀ g : ⦋1⦌ ⟶ ⦋n + 1⦌, E (X.map (g ≫ SimplexCategory.δ j).op y) := by
      intro j hj g
      have hy : X.δ j y = (SSet.yonedaEquiv (f j hj)).1 := by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ j hj, SSet.yonedaEquiv_comp]
        rfl
      rw [op_comp, Functor.map_comp_apply]
      exact (hA _ _).1 (hy ▸ (SSet.yonedaEquiv (f j hj)).2) g
    have hy : y ∈ A.obj (op ⦋n + 2⦌) := by
      refine (hA _ _).2 fun g => ?_
      by_cases h : ∃ j, j ≠ i ∧ ∀ s, g.toOrderHom s ≠ j
      · obtain ⟨j, hj, hg⟩ := h
        obtain ⟨g, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' g j hg
        exact hE j hj g
      · push Not at h
        have hn : n = 0 := by
          have h3 : (Finset.univ : Finset (Fin (n + 3))) ⊆ {i, g.toOrderHom 0, g.toOrderHom 1} := by
            intro j _
            by_cases hj : j = i
            · simp [hj]
            · obtain ⟨s, rfl⟩ := h j hj
              fin_cases s <;> simp
          have := (Finset.card_le_card h3).trans Finset.card_le_three
          simpa using this
        subst hn
        have key : ∀ i a b : Fin 3, a ≤ b → (∀ j, j ≠ i → a = j ∨ b = j) →
            a = i.succAbove 0 ∧ b = i.succAbove 1 := by decide
        obtain ⟨h0, h1⟩ := key i (g.toOrderHom 0) (g.toOrderHom 1)
          (g.toOrderHom.monotone (Fin.zero_le 1)) fun j hj => by
            obtain ⟨s, hs⟩ := h j hj
            fin_cases s
            exacts [Or.inl hs, Or.inr hs]
        have hg : g = SimplexCategory.δ i := by
          ext s : 3
          fin_cases s
          exacts [h0, h1]
        rw [hg]
        refine ht y i fun j hj => ?_
        have := hE j hj (𝟙 _)
        rwa [Category.id_comp] at this
    refine ⟨SSet.Subcomplex.lift φ ?_, fun j hj => ?_⟩
    · rwa [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
    · rw [← cancel_mono A.ι, Category.assoc, SSet.Subcomplex.lift_ι, hφ j hj]

section

open MonoidalCategory TensorCat TensorCat.BimodClass

universe t v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- **The simplices of the nerve whose edges have trivial class have trivial fundamental
group.** -/
theorem subsingleton_pi_one_of_classOf_eq_one [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    {S : BimodClass.{w, w, w + 1, t} k C} [SSet.KanComplex S.sSet]
    {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]
    (pres : S.GroupPresentation P)
    (A : S.sSet.Subcomplex) (hA : ∀ (n : ℕ) (x : S.Simplex (Fin (n + 1))),
      x ∈ A.obj (op ⦋n⦌) ↔ ∀ i j h, pres.classOf (x.edge i j h) = 1)
    (v : (A : SSet) _⦋0⦌) :
    Subsingleton (π_ 1 (SSet.toTop.obj (A : SSet)) (SSet.realizationPoint v)) := by
  have hA' : ∀ (n : ℕ) (x : S.sSet _⦋n⦌), x ∈ A.obj (op ⦋n⦌) ↔
      ∀ f : ⦋1⦌ ⟶ ⦋n⦌, edgeValue pres (S.sSet.map f.op x) = 1 := fun n x =>
    (hA n x).trans ⟨fun h f => h _ _ _, fun h i j hij => h (SimplexCategory.mkOfLe i j hij)⟩
  have : SSet.KanComplex (A : SSet) := by
    refine kanComplex_of_edges A (fun e => edgeValue pres e = 1) hA' fun t i h => ?_
    replace h : ∀ j ≠ i, edgeValue pres (Simplex.face t j) = 1 := h
    change edgeValue pres (Simplex.face t i) = 1
    have hm := edgeValue_mul pres t
    match i, h with
    | 0, h => rwa [h 1 (by decide), h 2 (by decide), one_mul] at hm
    | 1, h => rw [← hm, h 0 (by decide), h 2 (by decide), one_mul]
    | 2, h => rwa [h 0 (by decide), h 1 (by decide), mul_one] at hm
  suffices hker : ∀ s : {s : (A : SSet) _⦋1⦌ // SSet.IsSphere v s}, ∃ y : (A : SSet) _⦋2⦌,
      (A : SSet).δ (Fin.last 2) y = s.1 ∧
        ∀ i, i ≠ Fin.last 2 → (A : SSet).δ i y = SSet.constSimplex v 1 by
    obtain ⟨e⟩ := SSet.nonempty_pi_mulEquiv (n := 0) (v := v) (Γ := PUnit.{1})
      (fun _ => 1) (fun _ => ⟨⟨_, SSet.isSphere_constSimplex v 0⟩, rfl⟩)
      (fun _ _ _ _ _ _ _ _ => rfl) fun s _ => hker s
    exact e.toEquiv.subsingleton
  rintro ⟨s, hs⟩
  obtain ⟨y, hy, hy'⟩ := exists_face_eq_of_edgeValue_eq_one pres (x := s.1) (v := v.1)
    (fun i => congrArg Subtype.val (hs i)) ((hA 1 s.1).1 s.2 0 1 (by decide))
  have hyA : (y : S.sSet _⦋2⦌) ∈ A.obj (op ⦋2⦌) := (hA' 2 y).2 fun f => by
    obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f fun h =>
      absurd (Fintype.card_le_of_surjective _ h) (by decide)
    have hi : (y.face i : S.sSet _⦋1⦌) ∈ A.obj (op ⦋1⦌) := by
      by_cases h : i = 2
      · exact h ▸ hy ▸ s.2
      · exact hy' i h ▸ (SSet.constSimplex v 1).2
    exact (hA' 1 _).1 hi g
  exact ⟨⟨y, hyA⟩, Subtype.ext hy, fun i hi => Subtype.ext (hy' i hi)⟩

/-- An invertible bimodule category has trivial class exactly when it is `C`. -/
theorem classOf_eq_one_iff (M : (brauerPicardClass k C).Obj) :
    (brauerPicardPresentation C).classOf M = 1 ↔ M.1.IsEquivalent (FinBimodCat.regular C) := by
  let X : (EquivClassCat.invertible C).FullSubcategory := ⟨⟨M.1⟩, M.2⟩
  rw [GroupPresentation.classOf_eq (X := X) (F := 𝟙 M.1) (IsEquiv.refl M), Skeleton.one_eq]
  constructor
  · intro h
    obtain ⟨e⟩ := _root_.Quotient.exact h
    exact ⟨_, ((brauerPicardPresentation C).map_isEquiv e.hom).2⟩
  · rintro ⟨F, hF⟩
    obtain ⟨f, -⟩ := (brauerPicardPresentation C).map_surjective (X := X) (Y := 𝟙_ _) F ⟨hF, hF⟩
    exact _root_.Quotient.sound ⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso f)⟩

/-- **The nerve of the unit component has trivial fundamental group**: the simplices of the nerve of
the Brauer–Picard 2-group whose edges are all equivalent to `C`. -/
theorem subsingleton_pi_one_unitEdges [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (A : (brauerPicardSSet C).Subcomplex)
    (hA : ∀ (n : ℕ) (x : (brauerPicardClass k C).Simplex (Fin (n + 1))), x ∈ A.obj (op ⦋n⦌) ↔
      ∀ i j h, (x.edge i j h).1.IsEquivalent (FinBimodCat.regular C)) (v : (A : SSet) _⦋0⦌) :
    Subsingleton (π_ 1 (SSet.toTop.obj (A : SSet)) (SSet.realizationPoint v)) :=
  haveI : SSet.KanComplex (brauerPicardClass k C).sSet := kanComplex_brauerPicardSSet C
  subsingleton_pi_one_of_classOf_eq_one (brauerPicardPresentation C) A
    (fun n x => (hA n x).trans (forall₃_congr fun _ _ _ => (classOf_eq_one_iff _).symm)) v

end

end FurtherTheory

end
