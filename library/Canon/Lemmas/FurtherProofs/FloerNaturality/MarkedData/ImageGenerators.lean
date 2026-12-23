/-
The generators of two records of one embedded diagram.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching

/-!
# Generators of one embedded diagram

Two diagrams with analytic data may present one embedded diagram, with different complex structures
and with the circles in another order.  The identity of the embedded surface matches their
generators, and matched generators have the same `Spin^c` structure.

## Main results

* `FurtherProofs.FloerNaturality.exists_equiv_circles`: the circles.
* `FurtherProofs.FloerNaturality.exists_equiv_spinGenerators`: the generators of a structure.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {D E : AnalyticDiagram X.orientation}
  {h : D.Surface ≃ₜ E.Surface}

/-- The identity of the embedded surface can be read backwards. -/
theorem isImageDiagram_symm (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h) :
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) E D h.symm := by
  have hid : ∀ s : Set X.carrier, (Diffeomorph.refl (𝓡 3) X.carrier ∞) '' s = s := image_id
  obtain ⟨hg, hlow, hup, hinc, hα, hβ, hz⟩ := hI
  simp only [hid] at hlow hup hα hβ
  refine ⟨hg.symm, (hid _).trans hlow.symm, (hid _).trans hup.symm, funext fun p => ?_,
    (congrArg range (funext fun i => hid _)).trans hα.symm,
    (congrArg range (funext fun i => hid _)).trans hβ.symm, h.symm_apply_eq.2 hz.symm⟩
  exact (congrArg D.inclusion rfl).trans ((congrFun hinc (h.symm p)).symm.trans
    (congrArg E.inclusion (h.apply_symm_apply p)))

/-- The circles are those of `D` in another order. -/
theorem exists_equiv_circles (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h) :
    ∃ π ρ : Fin (E.genus + 1 - 1) ≃ Fin (D.genus + 1 - 1),
      (∀ k, range (E.lower k) = range (h ∘ D.lower (π k))) ∧
        ∀ k, range (E.upper k) = range (h ∘ D.upper (ρ k)) := by
  obtain ⟨-, -, -, hinc, hlow, hup, -⟩ := hI
  have hid : ∀ s : Set X.carrier, (Diffeomorph.refl (𝓡 3) X.carrier ∞) '' s = s := image_id
  have hinj := E.isDiagram.complexStructure.isEmbedding.injective
  have key : ∀ {c : Circle → D.Surface} {c' : Circle → E.Surface},
      range (E.inclusion ∘ c') = range (D.inclusion ∘ c) → range c' = range (h ∘ c) := by
    intro c c' hcc
    refine image_injective.2 hinj ?_
    rw [← range_comp, ← range_comp, hcc, ← comp_assoc, hinc]
    rfl
  obtain ⟨π, hπ⟩ := IsConjugateDiagram.exists_equiv_of_range_eq D.isDiagram.isPointed.lower_disjoint
    E.isDiagram.isPointed.lower_disjoint (fun _ => range_nonempty _) (fun _ => range_nonempty _)
    (hlow.symm.trans (congrArg range (funext fun i => hid _)))
  obtain ⟨ρ, hρ⟩ := IsConjugateDiagram.exists_equiv_of_range_eq D.isDiagram.isPointed.upper_disjoint
    E.isDiagram.isPointed.upper_disjoint (fun _ => range_nonempty _) (fun _ => range_nonempty _)
    (hup.symm.trans (congrArg range (funext fun i => hid _)))
  exact ⟨π, ρ, fun k => key (hπ k), fun k => key (hρ k)⟩

/-- The structure of a generator does not depend on the order of the circles and points. -/
theorem isGeneratorSpinClass_of_equiv {M : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace.MetrizableSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {g g' : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {α' β' : Fin g' → Circle → M} (π ρ σ : Fin g' ≃ Fin g)
    (hα : ∀ i, range (α' i) = range (α (π i))) (hβ : ∀ j, range (β' j) = range (β (ρ j))) {z : M}
    {x : Fin g → M} {x' : Fin g' → M} (hx : ∀ k, x' k = x (σ k))
    {s : Manifold.VectorFieldClass (𝓡 3) M} (h : IsGeneratorSpinClass H₁ H₂ α β z x s) :
    IsGeneratorSpinClass H₁ H₂ α' β' z x' s := by
  have h1 := (h.conjugate (α' := β) (β' := α) (x' := x) (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) fun _ => rfl).conjugate π ρ σ hα hβ hx
  rwa [Conjugation.conj_conj_class] at h1

/-- The tuples of `D` on both tori go to such tuples. -/
theorem exists_carries (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h)
    (x : D.Generator) : ∃ y : E.Generator, Carries h x.1 y.1 := by
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_circles hI
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  have mem : ∀ {c : Circle → D.Surface} {c' : Circle → E.Surface} {u : D.Surface},
      range c' = range (h ∘ c) → u ∈ range c → h u ∈ range c' := by
    rintro c c' _ e ⟨t, rfl⟩
    exact e ▸ mem_range_self t
  have hpq : SymmetricProductSpace.mk (h ∘ q ∘ ρ) = SymmetricProductSpace.mk (h ∘ p ∘ π) := by
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π.trans (σ.symm.trans ρ.symm), ?_⟩
    funext i
    simp
  exact ⟨⟨SymmetricProductSpace.mk (h ∘ p ∘ π), ⟨h ∘ p ∘ π, fun i => mem (hπ i) (hp (π i)), rfl⟩,
    ⟨h ∘ q ∘ ρ, fun i => mem (hρ i) (hq (ρ i)), hpq⟩⟩, p, π, hpx, rfl⟩

/-- **The `Spin^c` structures of the generators** are the same. -/
theorem mem_spinGenerators_of_carries {s : X.SpinClass}
    (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h) {x : D.Generator}
    {y : E.Generator} (hxy : Carries h x.1 y.1) (hx : x ∈ D.spinGenerators s) :
    y ∈ E.spinGenerators s := by
  obtain ⟨p, hpx, hs⟩ := hx
  obtain ⟨p', σ, hp'x, hy⟩ := hxy
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_circles hI
  obtain ⟨-, hlow, hup, hinc, -, -, hbp⟩ := hI
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 (hpx.trans hp'x.symm)
  have key : ∀ {c : Circle → D.Surface} {c' : Circle → E.Surface}, range c' = range (h ∘ c) →
      range (E.inclusion ∘ c') = range (D.inclusion ∘ c) := by
    intro c c' hcc
    rw [range_comp, hcc, ← range_comp, ← comp_assoc, hinc]
    rfl
  refine ⟨_, hy, ?_⟩
  rw [← hlow, ← hup, ← hbp]
  have h1 := isGeneratorSpinClass_of_equiv π ρ (σ.trans τ) (fun i => key (hπ i))
    (fun i => key (hρ i)) (fun k => congrFun hinc (p (τ (σ k)))) hs
  convert! h1 using 1
  · exact image_id _
  · exact image_id _
  · exact congrFun hinc _

/-- **The generators of a structure** are matched by the identity of the embedded surface. -/
theorem exists_equiv_spinGenerators (s : X.SpinClass)
    (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h) :
    ∃ e : D.spinGenerators s ≃ E.spinGenerators s, ∀ x y, Carries h x.1.1 y.1.1 ↔ y = e x := by
  choose u hu using exists_carries hI
  choose v hv using exists_carries (isImageDiagram_symm hI)
  have hvu : ∀ x, v (u x) = x := fun x => Subtype.ext (Carries.unique (hv (u x)) (hu x).symm)
  have huv : ∀ y, u (v y) = y := fun y => by
    refine Subtype.ext (Carries.unique (hu (v y)) ?_)
    simpa using (hv y).symm
  refine ⟨⟨fun x => ⟨u x.1, mem_spinGenerators_of_carries hI (hu x.1) x.2⟩,
    fun y => ⟨v y.1, mem_spinGenerators_of_carries (isImageDiagram_symm hI) (hv y.1) y.2⟩,
    fun x => Subtype.ext (hvu x.1), fun y => Subtype.ext (huv y.1)⟩, fun x y => ?_⟩
  refine ⟨fun hxy => Subtype.ext (Subtype.ext (Carries.unique hxy (hu x.1))), ?_⟩
  rintro rfl
  exact hu x.1

end FurtherProofs.FloerNaturality
