/-
Values of framed 3-manifolds for integrals of any type: homotopies and diffeomorphisms.
-/
import Canon.Kuperberg.FramedObject
import Canon.Lemmas.Hennings.SignOrder.Moves
import Canon.Lemmas.Kuperberg.FramedDiagramDiffeomorph
import Canon.Lemmas.Kuperberg.PresentedDiffeomorph
import Canon.Lemmas.Kuperberg.PresentedPair
import Canon.Lemmas.Manifold.FramingHomotopy
import Canon.Lemmas.Manifold.FramingHomotopyDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.HeegaardCodeDiffeomorph

/-!
# Values for integrals of any type under homotopies and diffeomorphisms

The values of Kuperberg's invariant of framed 3-manifolds for integrals of any type depend on the
diffeomorphism class and on the homotopy class of the framing only. A diffeomorphism carries a
framed Heegaard diagram to its image. The canonical sign-ordering of the circles is carried along,
since it is read from the crossings and from the circle-valued functions on the Heegaard surface.

## Main results

* `AdditionalLemmas.Hennings.isFramedValue_congr`: homotopic framings have the same values.
* `AdditionalLemmas.Hennings.isFramedValue_iff_of_diffeomorph`: diffeomorphic framed manifolds have the
  same values.
-/

open CategoryTheory MonoidalCategory Kuperberg
open scoped Manifold ContDiff

universe v u

namespace AdditionalLemmas.Hennings

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H]
  {P : TypedIntegrals H L} {k : Type*} [Field k] [Linear k C]
  {F F₁ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {G F' : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q} {z : k}

/-- Homotopic framings have the same values. -/
theorem isFramedValue_congr (hF : Manifold.FramingHomotopic o F F₁) :
    P.IsFramedValue k o F z ↔ P.IsFramedValue k o F₁ z :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_left fun _ => ⟨hF.symm.trans, hF.trans⟩

/-- An orientation preserving diffeomorphism which carries the frame field `F` to `G` carries the
values of `F` to values of `G`. -/
theorem isFramedValue_map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (h : P.IsFramedValue k o F z) :
    P.IsFramedValue k o' G z := by
  obtain ⟨F₀, E₀, g, H₁, H₂, α, β, hhom, hpres, hc, hb, -, c, lower, upper, n, t, σ, hcode, hσ,
    hval⟩ := h
  obtain ⟨G₀, hG₀⟩ := Manifold.exists_frame_map_diffeomorph φ F₀
  have hcode' := hcode.map_diffeomorph φ hφ hG₀
  obtain ⟨-, -, -, χ, -, hχ, -⟩ := hpres
  obtain ⟨E, hE⟩ := isPresentedFraming_iff.2 ⟨⟨c, lower, upper, n, t, hcode'⟩,
    Integrals.IsFramedValue.IsPresented.map_diffeomorph φ hφ hG₀ ⟨χ, hχ⟩⟩
  refine ⟨G₀, E, g, φ '' H₁, φ '' H₂, _, _, hhom.map_diffeomorph φ hφ hG hG₀, hE,
    φ.toHomeomorph.compactSpace, φ.boundarylessManifold (by simp), hcode'.1, c, lower, upper, n, t,
    σ, hcode', hσ, ?_⟩
  convert hval using 2
  exact SignOrder.isSignOrdered_map_iff φ hφ

/-- **Diffeomorphic framed manifolds have the same values**: an orientation preserving
diffeomorphism carries the framing `F` to a frame field which is homotopic to `F'`. -/
theorem isFramedValue_iff_of_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v))
    (hF' : Manifold.FramingHomotopic o' G F') :
    P.IsFramedValue k o F z ↔ P.IsFramedValue k o' F' z :=
  ⟨fun h => (isFramedValue_congr hF').1 (isFramedValue_map_diffeomorph φ hφ hG h),
    fun h => isFramedValue_map_diffeomorph φ.symm hφ.diffeomorph_symm
      (Manifold.frame_map_diffeomorph_symm φ hG) ((isFramedValue_congr hF').2 h)⟩

end AdditionalLemmas.Hennings
