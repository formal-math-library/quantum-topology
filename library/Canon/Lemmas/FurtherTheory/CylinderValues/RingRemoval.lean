/-
Removing a twisted circle keeps the surgery values.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.ClaspRing
import Canon.Lemmas.FurtherTheory.CylinderValues.StandardPlaces
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.StandardRealised

/-!
# Removing a twisted circle from a tangle with standard ends

A tangle with standard ends whose morphism in the presented ribbon category has a twisted circle
round some strands has the surgery values of a tangle with standard ends without this circle.

## Main results

* `FurtherTheory.CylinderValues.exists_admitsValue_of_shedsRing`.
-/

open Set TangleB FiniteTypeFoundations CategoryTheory MonoidalCategory StrandChord

noncomputable section

namespace FurtherTheory.CylinderValues

variable {g f k : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)} {tw bw : NonAssocWord Bool}
  {z : JacobiSeries ℚ (ArcIndex g f)}

/-- When a diagram of a tangle with standard ends loses a circle, its arcs can be named by the ends
where they start. -/
theorem exists_diagram_without_circle {n : ℕ} {S : FramedTangleB (g + f) (k + 1)}
    (hS : HasStandardEnds S) {D₁ : QTangleDecomposition (Fin n ⊕ Fin 1)}
    {D₀ : QTangleDecomposition (Fin n)} (hc : D₁.closed = Sum.elim D₀.closed fun _ => true)
    (hends : SameEnds D₁ D₀) {π : Fin n ⊕ Fin 1 ≃ Fin (g + f) ⊕ Fin (k + 1)}
    (hπ : D₁.Presents π S) :
    ∃ φ : Fin n ≃ ArcIndex g f ⊕ Fin k, HasStandardPlaces (D₀.renamed φ) := by
  classical
  have hcl : ∀ y, D₀.closed y = (π (.inl y)).isRight := fun y => by
    rw [← hπ.closed_eq, hc]
    rfl
  have hm : ∀ a : ArcIndex g f, ∃ y, π (.inl y) = .inl (finSumFinEquiv a) := fun a => by
    obtain ⟨y | y, hy⟩ := π.surjective (.inl (finSumFinEquiv a))
    · exact ⟨y, hy⟩
    · have h := hπ.closed_eq (.inr y)
      rw [hc, hy] at h
      simp at h
  choose m hm using hm
  have hinj : Function.Injective m := fun a b hab => by
    have h := hm a
    rw [hab, hm b] at h
    simpa using h.symm
  have hopen : ∀ y, D₀.closed y = false → y ∈ range m := fun y hy => by
    rw [hcl] at hy
    rcases hp : π (.inl y) with i | i
    · refine ⟨finSumFinEquiv.symm i, ?_⟩
      have h := hm (finSumFinEquiv.symm i)
      rw [Equiv.apply_symm_apply, ← hp] at h
      exact Sum.inl_injective (π.injective h)
    · simp [hp] at hy
  have hcard : Fintype.card ↥(range m)ᶜ = k := by
    have h1 := Fintype.card_congr π
    have h2 : Fintype.card ↥(range m) = g + f := by
      rw [← Fintype.card_congr (Equiv.ofInjective m hinj)]
      simp
    have h3 := Fintype.card_congr (Equiv.Set.sumCompl (range m))
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h3
    omega
  let φ : ArcIndex g f ⊕ Fin k ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective m hinj) (Fintype.equivFinOfCardEq hcard).symm).trans
      (Equiv.Set.sumCompl (range m))
  have hφ : ∀ a, φ (.inl a) = m a := fun a => rfl
  have hopen' : ∀ a, D₀.closed (m a) = false := fun a => by rw [hcl, hm]; rfl
  refine ⟨φ.symm, ⟨fun x => ?_, fun i => ?_, fun i => ?_⟩⟩
  · rcases x with a | i
    · exact hopen' a
    · refine Bool.eq_true_of_not_eq_false fun h => ?_
      obtain ⟨a, ha⟩ := hopen _ h
      have := φ.injective ((hφ a).trans ha)
      simp at this
  · have h := D₀.renamed_places φ.symm (m i)
    rw [← hφ, Equiv.symm_apply_apply] at h
    rw [h.1, hφ, ← (hends _ (hopen' i)).1]
    exact hS.entryPlace_eq hπ (hm i)
  · have h := D₀.renamed_places φ.symm (m i)
    rw [← hφ, Equiv.symm_apply_apply] at h
    rw [h.2, hφ, ← (hends _ (hopen' i)).2]
    exact hS.exitPlace_eq hπ (hm i)

/-- **A twisted circle round some strands** can be removed from a tangle with standard ends: a
tangle with standard ends without it has the same surgery value. -/
theorem exists_admitsValue_of_shedsRing (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hB : IntegratesTwistedCircle Φ ε) {v t : List Bool}
    {F F' : RibbonCat.ofList v ⟶ RibbonCat.ofList t} (hF : ShedsRing ε F F')
    {S : FramedTangleB (g + f) (k + 1)} (hS : HasStandardEnds S)
    (hFS : (FramedHom.stacking.real F).IsClassOf S) (h : AdmitsValue Φ tw bw S z) :
    ∃ S' : FramedTangleB (g + f) k, HasStandardEnds S' ∧
      (FramedHom.stacking.real F').IsClassOf S' ∧ AdmitsValue Φ tw bw S' z := by
  obtain ⟨w, p, L, U, rfl, rfl⟩ := hF
  obtain ⟨D, e, hD, hc, ht, hb, hp, -⟩ := id h
  obtain ⟨hbv, htt⟩ := hD.signs_eq hFS
  obtain ⟨n, E₁, E₀, hshed, hends, hE₁t, hE₁b, hE₀t, hE₀b, ⟨p₁, hw₁⟩, ⟨p₀, hw₀⟩⟩ :=
    exists_shedsCircle_factorisation hG hB L U hbv htt
  obtain ⟨π, hπ⟩ := exists_renamed_presents_of_isClassOf hw₁
    ((congrArg boundarySigns hE₁b).trans hbv) ((congrArg boundarySigns hE₁t).trans htt) hFS
  obtain ⟨φ, hφ⟩ := exists_diagram_without_circle hS hshed.closed hends hπ
  obtain ⟨S₀, hS₀, hP⟩ := QTangleDecomposition.exists_presents_standard hφ.closed hφ.entry hφ.exit
  obtain ⟨S', hi, hS', hW, hH⟩ := exists_standardEnds_box hS₀ S.width_pos S.height_pos
  have key : ∀ {x y : List Bool} (_ : boundarySigns E₀.bottom = x) (_ : boundarySigns E₀.top = y)
      (q : Autonomous.WordCat.IsPath x E₀.slabWord y),
      (FramedHom.stacking.wordClass E₀.slabWord q).IsClassOf S₀ := by
    rintro _ _ rfl rfl q
    exact hP.isClassOf_slabWord
  have hcls : (FramedHom.stacking.real (L ≫ U)).IsClassOf S' := by
    rw [← hw₀, FramedHom.Stacking.real_ofWord]
    exact (key ((congrArg boundarySigns hE₀b).trans hbv)
      ((congrArg boundarySigns hE₀t).trans htt) p₀).of_freeEndIsotopic hi.freeEndIsotopic
  exact ⟨S', hS', hcls, (admitsValue_iff_of_factorisation hΦ hG hε hB hH.symm
    (endPoint_eq_of_hasStandardEnds hS hS' hW.symm hH.symm) L U hFS hcls).mp h⟩

end FurtherTheory.CylinderValues

end
