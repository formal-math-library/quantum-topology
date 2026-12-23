/-
Presented means of two framings: diffeomorphisms and an example of genus one.
-/
import Canon.Lemmas.Kuperberg.FramedDiagramDiffeomorph
import Canon.Lemmas.Kuperberg.PresentedDiffeomorph
import Canon.Lemmas.Kuperberg.PresentedPair
import Canon.Lemmas.Kuperberg.SphereCircle.Code

/-!
# Presented means of two framings

* `Kuperberg.IsPresentedFraming.isHeegaardDiagram`: a diagram which presents a mean of two framings
  is a Heegaard diagram of the manifold.
* `Kuperberg.IsPresentedFraming.map_diffeomorph`: diffeomorphisms carry presented means along.
* `Kuperberg.IsPresentedFraming.exists_sphereCircle`: the frame `Kuperberg.SphereCircle.frame` of
  the product of the 2-sphere and the circle is the first framing of a presented mean.
-/

open scoped Manifold ContDiff

namespace Kuperberg.IsPresentedFraming

section

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M}

/-- A diagram which presents a mean of two framings is a Heegaard diagram of the manifold. -/
theorem isHeegaardDiagram (h : IsPresentedFraming o F G H₁ H₂ α β) :
    Manifold3.IsHeegaardDiagram g H₁ H₂ α β :=
  let ⟨_, _, ⟨_, _, _, _, _, hcode⟩, _⟩ := h
  hcode.2.1

/-- A diffeomorphism which preserves orientation and carries two framings to two others carries a
diagram which presents their mean to one which presents the mean of the others. -/
theorem map_diffeomorph {B' : Type*} [TopologicalSpace B']
    {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'} {M' : Type*} [TopologicalSpace M']
    [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M'] (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    {o' : Manifold.Orientation I' M'} (hφ : o.Preserves o' φ)
    {F' G' : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hF : ∀ p v, F' (φ p) v = mfderiv I I' φ p (F p v))
    (hG : ∀ p v, G' (φ p) v = mfderiv I I' φ p (G p v)) (h : IsPresentedFraming o F G H₁ H₂ α β) :
    IsPresentedFraming o' F' G' (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z))
      fun i z => φ (β i z) := by
  let ⟨_, _, ⟨_, _, _, _, _, hcode⟩, _, _, hp, hG'⟩ := h
  exact isPresentedFraming_of_isPartner (hcode.map_diffeomorph φ hφ hF)
    (hp.map_diffeomorph φ hφ hF) (hG'.map_diffeomorph φ hφ hF hG hp.1)

end

/-- The diagram of genus one of the product of the 2-sphere and the circle presents a mean whose
first framing is `Kuperberg.SphereCircle.frame`. -/
theorem exists_sphereCircle :
    ∃ G, IsPresentedFraming SphereCircle.orientation SphereCircle.frame G
      {p | (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} {p | 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2}
      SphereCircle.lowerCircle SphereCircle.upperCircle :=
  isPresentedFraming_iff.2 ⟨⟨0, _, _, Fin.elim0, Fin.elim0,
    SphereCircle.isFramedHeegaardCode Fin.elim0 Fin.elim0⟩, SphereCircle.isPresented⟩

end Kuperberg.IsPresentedFraming
