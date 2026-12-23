/-
Lemmas only: the ratio of two systems of orientations over the classes of discs.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.Torsor
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.ClassShift

/-!
# The ratio of two systems of orientations

Over a class of discs one system of orientations of a diagram is a sign times another.  The signs of
juxtaposed classes multiply, and the sign depends only on the normalised domain of the class.

## Main results

* `HeegaardFloer.exists_classRatio`: these signs.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- The signs of a system of orientations over another: they multiply, depend on the normalised
domain, change the signs of discs and tell whether the systems are equivalent. -/
theorem exists_classRatio (hg : 0 < D.genus) (or or' : D.Orientations)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ ρ : ∀ ⦃x y : D.Generator⦄, Cls D.lower D.upper x y → ℤˣ,
      (∀ (x y v : D.Generator) (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y v),
        ρ (x := x) (y := v) (juxtapose φ ψ) = ρ φ * ρ ψ) ∧
      (∀ (x y : D.Generator) (φ φ' : Cls D.lower D.upper x y),
        (classShift D.basepoint φ).2 = (classShift D.basepoint φ').2 → ρ φ = ρ φ') ∧
      (∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y) J O,
        CoherentOrientation.diskSign or' J φ O = ρ φ * CoherentOrientation.diskSign or J φ O) ∧
      ∀ x ∈ D.spinGenerators s, (∀ φ : Cls D.lower D.upper x x, ρ φ = 1) ↔
        D.AreEquivalent or or' (D.spinGenerators s) := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hz := basepoint_mem_offCurves D
  choose ρ hρ using fun (x y : D.Generator) (φ : Cls D.lower D.upper x y) =>
    exists_hasSignRatio_of_analyticDiagram D hg or or' φ
  have huniq {x y : D.Generator} {φ : Cls D.lower D.upper x y} {ε : ℤˣ}
      (h : HasSignRatio or or' φ ε) : ρ x y φ = ε :=
    hasSignRatio_unique D (fun _ _ φ => exists_framed_operator D hg φ) (hρ x y φ) h
  have hmul (x y v : D.Generator) (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y v) :
      ρ x v (juxtapose φ ψ) = ρ x y φ * ρ y v ψ :=
    huniq (hasSignRatio_juxtapose_of_analyticDiagram D hg or or' (hρ x y φ) (hρ y v ψ))
  have hone (x : D.Generator) (φ : Cls D.lower D.upper x x)
      (h : (classShift D.basepoint φ).2 = 0) : ρ x x φ = 1 := by
    refine huniq (hasSignRatio_one_of_constant_domain D hg or or' φ _
      (classMultiplicity φ D.basepoint) (isDomain_classMultiplicity φ) fun p hp => ?_)
    have := congrFun h p
    simp only [classShift, if_pos hp, Pi.zero_apply] at this
    omega
  have hinv (x y : D.Generator) (φ : Cls D.lower D.upper x y) :
      ∃ φ' : Cls D.lower D.upper y x, (classShift D.basepoint φ').2 =
        -(classShift D.basepoint φ).2 :=
    (exists_classShift_eq_neg ha hb hab hz φ).imp fun _ h => congrArg Prod.snd h
  have hshift (x y v : D.Generator) (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y v) :
      (classShift D.basepoint (juxtapose φ ψ : Cls D.lower D.upper x v)).2 =
        (classShift D.basepoint φ).2 + (classShift D.basepoint ψ).2 := by
    rw [classShift_juxtapose hz, Prod.snd_add]
  refine ⟨ρ, hmul, fun x y φ φ' h => ?_, fun x y φ J O => (hρ x y φ).diskSign_eq J O,
    fun x hx => ⟨fun h => ?_, fun h φ => ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := hinv x y φ
    have h1 := hone x (juxtapose φ ψ) (by rw [hshift, hψ, add_neg_cancel])
    have h2 := hone x (juxtapose φ' ψ) (by rw [hshift, hψ, h, add_neg_cancel])
    rw [hmul] at h1 h2
    exact mul_right_cancel (h1.trans h2.symm)
  · intro y hy φ J r b hφ hJ hr hfr
    obtain ⟨η⟩ := SpinClass.joined_of_mem_spinGenerators D hx hy
    obtain ⟨η', -⟩ := hinv x y η
    have h1 := h (juxtapose η η')
    have h2 := h (juxtapose (juxtapose η φ) η')
    rw [hmul] at h1 h2
    rw [hmul, mul_right_comm, h1, one_mul] at h2
    have h3 := hρ y y φ J r hJ hr b hfr
    rw [h2, Units.val_one, one_mul] at h3
    exact h3.symm
  · exact hasSignRatio_eq_one_of_areEquivalent D (fun _ _ φ => exists_framed_operator D hg φ)
      (fun or or₂ _ _ φ => exists_hasSignRatio_of_analyticDiagram D hg or or₂ φ)
      (fun or or₂ _ _ _ _ _ _ _ h h' => hasSignRatio_juxtapose_of_analyticDiagram D hg or or₂ h h')
      (fun or or₂ _ φ f c hf hc => hasSignRatio_one_of_constant_domain D hg or or₂ φ f c hf hc)
      h hx (hρ x x φ)

end HeegaardFloer

end
