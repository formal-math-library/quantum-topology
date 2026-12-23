/-
The change of level and of domain along a class of discs.
-/
import Canon.HeegaardFloer.PlusHomology
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs

/-!
# The shift of a class

A class of discs moves the triples of the totally twisted complex: it lowers the level by its
multiplicity at the basepoint and adds its domain, normalised to vanish there.

## Main definitions and results

* `HeegaardFloer.classShift z φ`: this change.
* `HeegaardFloer.classShift_juxtapose`, `HeegaardFloer.exists_classShift_eq_neg`: shifts of classes
  add, and there are inverses.
* `HeegaardFloer.isCounted_and_carriesDomain_iff`: the classes that count in the twisted complex.
-/

open Set FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {z : S} {x y : Gen α β}

open Classical in
/-- The multiplicity of a class at a point, zero on the circles. -/
def classMultiplicity (φ : Cls α β x y) (p : S) : ℤ :=
  if h : p ∈ offCurves (range ∘ α) (range ∘ β) then (existsUnique_mult φ h).choose else 0

theorem isDomain_classMultiplicity (φ : Cls α β x y) :
    FloerAnalysis.IsDomain (range ∘ α) (range ∘ β) φ (classMultiplicity φ) := fun p hp n => by
  have h := (existsUnique_mult φ hp).choose_spec
  rw [classMultiplicity, dif_pos hp]
  exact ⟨fun hn => h.2 n hn, fun hn => hn ▸ h.1⟩

theorem classMultiplicity_eq {φ : Cls α β x y} {f : S → ℤ}
    (h : FloerAnalysis.IsDomain (range ∘ α) (range ∘ β) φ f) {p : S}
    (hp : p ∈ offCurves (range ∘ α) (range ∘ β)) : classMultiplicity φ p = f p :=
  (h p hp _).1 ((isDomain_classMultiplicity φ p hp _).2 rfl)

open Classical in
/-- The change of the level and of the normalised domain along a class. -/
def classShift (z : S) (φ : Cls α β x y) : ℤ × (S → ℤ) :=
  (-classMultiplicity φ z, fun p => if p ∈ offCurves (range ∘ α) (range ∘ β) then
    classMultiplicity φ p - classMultiplicity φ z else 0)

/-- Shifts of classes add. -/
theorem classShift_juxtapose (hz : z ∈ offCurves (range ∘ α) (range ∘ β)) {v : Gen α β}
    (φ : Cls α β x y) (ψ : Cls α β y v) :
    classShift z (juxtapose φ ψ : Cls α β x v) = classShift z φ + classShift z ψ := by
  have h : ∀ p ∈ offCurves (range ∘ α) (range ∘ β),
      classMultiplicity (juxtapose φ ψ : Cls α β x v) p =
        classMultiplicity φ p + classMultiplicity ψ p := fun p hp =>
    classMultiplicity_eq (isDomain_juxtapose x.2 y.2 v.2 (isDomain_classMultiplicity φ)
      (isDomain_classMultiplicity ψ)) hp
  refine Prod.ext ?_ (funext fun p => ?_)
  · simp only [classShift, Prod.fst_add, h z hz]
    ring
  · simp only [classShift, Prod.snd_add, Pi.add_apply]
    split_ifs with hp
    · rw [h z hz, h p hp]
      ring
    · rfl

/-- A class has an inverse with the opposite shift. -/
theorem exists_classShift_eq_neg (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (hz : z ∈ offCurves (range ∘ α) (range ∘ β)) (φ : Cls α β x y) :
    ∃ ψ : Cls α β y x, classShift z ψ = -classShift z φ := by
  obtain ⟨ψ, -, -, h, -⟩ := exists_inverse_class hα hβ hαβ x.2 y.2 φ
  have h1 : FloerAnalysis.IsDomain (range ∘ α) (range ∘ β) ψ (-classMultiplicity φ) :=
    h _ (isDomain_classMultiplicity φ)
  refine ⟨ψ, Prod.ext ?_ (funext fun p => ?_)⟩
  · simp only [classShift, Prod.fst_neg, classMultiplicity_eq h1 hz, Pi.neg_apply]
  · simp only [classShift, Prod.snd_neg, Pi.neg_apply]
    split_ifs with hp
    · rw [classMultiplicity_eq h1 hp, classMultiplicity_eq h1 hz, Pi.neg_apply, Pi.neg_apply]
      ring
    · rw [neg_zero]

/-- The classes that count from one triple to another. -/
theorem isCounted_and_carriesDomain_iff (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (hz : z ∈ offCurves (range ∘ α) (range ∘ β)) (φ : Cls α β x y) (t u : ℤ × (S → ℤ)) :
    AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z φ
        (t.1 - u.1) ∧
      AnalyticDiagram.twistedInfinityDifferential.CarriesDomain SymmetricProductSpace.mk (range ∘ α)
        (range ∘ β) φ t u ↔
      IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧ u = t + classShift z φ := by
  have hd := isDomain_classMultiplicity φ
  have hoff (p : S) : p ∉ (⋃ i, (range ∘ α) i) ∪ ⋃ i, (range ∘ β) i ↔
      p ∈ offCurves (range ∘ α) (range ∘ β) := Iff.rfl
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have e1 : classMultiplicity φ z = t.1 - u.1 := (h2 _).1 ((hd z hz _).2 rfl)
    refine ⟨(h1 1).2 rfl, Prod.ext ?_ (funext fun p => ?_)⟩
    · simp only [classShift, Prod.fst_add, e1]
      ring
    · simp only [classShift, Prod.snd_add, Pi.add_apply]
      split_ifs with hp
      · have := (h3 p hp _).1 ((hd p hp _).2 rfl)
        rw [this, e1]
        ring
      · rw [add_zero]
        exact h4 p (not_not.1 hp)
  · rintro ⟨h1, rfl⟩
    refine ⟨⟨fun μ => ⟨fun h => ?_, fun h => h ▸ h1⟩, fun k => ?_⟩, fun p hp n => ?_,
      fun p hp => ?_⟩
    · exact (DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ).unique h h1
    · refine (hd z hz k).trans ?_
      simp [classShift]
    · refine (hd p hp n).trans ?_
      have hp' := (hoff p).1 hp
      simp [classShift, hp']
    · have hp' : p ∉ offCurves (range ∘ α) (range ∘ β) := not_not.2 hp
      simp [classShift, hp']

end HeegaardFloer

end
