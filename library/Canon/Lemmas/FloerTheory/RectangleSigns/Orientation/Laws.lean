/-
The orientation of rectangles is an orientation.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ReadingChange
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Tangent
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Transport

/-!
# The laws of the orientation

Along a space of rectangles of heights at least one fifth the orientation that gauges define signs
framings, changes by relative signs and is transported.  Two readings correspond with the factor
one, so it gives one sign to the height alone and to two coordinates that are positive on a
tangent.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.rectangleOrientation_height_eq`: one sign of the
  height.
* `FloerTheory.RectangleSigns.IsRectangleSpace.rectangleOrientation_tangent_eq`: one sign on a
  tangent.
* `FloerTheory.RectangleSigns.IsRectangleSpace.isRectangleOrientation_rectangleOrientation`:
  **the orientation**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A vector that an injective pair of an operator and an equation kills with the first component
of another such kernel vector is that one. -/
theorem kernel_eq_of_fst_eq {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ × W →L[ℝ] E} {α : ℝ} {g : W →L[ℝ] ℝ}
    (hb : Function.Injective fun z : ℝ × W => (D z, α * z.1 + g z.2)) {t : ℝ} {u u' : W}
    (hu : D (t, u) = 0) (hu' : D (t, u') = 0) (hne : α * t + g u ≠ 0) (ht : t ≠ 0) : u' = u := by
  have e : (t, u') = ((α * t + g u') / (α * t + g u)) • (t, u) := by
    refine hb (Prod.ext ?_ ?_)
    · show D (t, u') = D (_ • (t, u))
      rw [map_smul, hu, hu', smul_zero]
    · show α * t + g u' = α * (_ • (t, u)).1 + g (_ • (t, u)).2
      rw [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, smul_eq_mul]
      field_simp
  have h1 : (α * t + g u') / (α * t + g u) = 1 := mul_right_cancel₀ ht
    (((congrArg Prod.fst e).symm.trans (one_mul t).symm) :)
  rw [h1, one_smul] at e
  exact congrArg Prod.snd e

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P₀ : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P₀ σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  (hM : ∀ q ∈ M, 1 / 5 ≤ q.1)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ k, IsRectangleSignSystem (F.angles x y z v k) (sgn (F.angles x y z v k)))
  (hφ : ∀ k, IsGenericEnds (F.angles x y z v k))
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ M) {h h' : ℝ}
  {hh : 1 / 5 ≤ h} {hh' : 1 / 5 ≤ h'}
  {Φ Φ' : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ} {δ δ' : ℝ}
  {ξ : RectangleW D.d hh} {ξ' : RectangleW D.d hh'}
  (hr : IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh Φ Ψ δ ξ)
  (hr' : IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh' Φ' Ψ' δ' ξ')

include Δ hij hjl hlo hio hP hJ hS hM hF hsgn hφ hq hr hr' in
/-- **One sign of the height alone.** -/
theorem IsRectangleSpace.rectangleOrientation_height_eq
    (hf' : IsRectangleFraming (heightBorder (heightLinearization J hh' Φ' δ' ξ'))
      (sliceLinearization J hh' Φ' δ' ξ')) :
    rectangleOrientation J F sgn x y z v h' hh' Φ' δ' ξ'
        (heightBorder (heightLinearization J hh' Φ' δ' ξ')) =
      rectangleOrientation J F sgn x y z v h hh Φ δ ξ
        (heightBorder (heightLinearization J hh Φ δ ξ)) := by
  obtain ⟨P, Q, w, hcor, -, hval⟩ :=
    hS.exists_readingCorrespondence Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hq hr hr'
  have key := sign_heightBorder_of_correspondence (κ := 1) (η := 1) (Δ := w)
    (s := rectangleOrientation J F sgn x y z v h' hh' Φ' δ' ξ')
    (s' := rectangleOrientation J F sgn x y z v h hh Φ δ ξ)
    (fun t u => by rw [one_mul]; exact hcor t u)
    (fun f g hf hg =>
      (hS.rectangleOrientation_laws Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hq hr' hf).2 hg)
    (fun g hg => by rw [one_mul]; exact hval g hg) one_ne_zero
    ((isFraming_heightBorder_iff (heightLinearization J hh' Φ' δ' ξ')).1 hf')
  simpa using key

include Δ hij hjl hlo hio hP hJ hS hM hF hsgn hφ hq hr hr' in
/-- **One sign of two coordinates positive on one tangent.** -/
theorem IsRectangleSpace.rectangleOrientation_tangent_eq {γ : ℝ → ℝ × RectangleW D.d hh}
    {γ' : ℝ → ℝ × RectangleW D.d hh'} {t : ℝ} {η : RectangleW D.d hh} {η' : RectangleW D.d hh'}
    {α α' : ℝ} {g : RectangleW D.d hh →L[ℝ] ℝ} {g' : RectangleW D.d hh' →L[ℝ] ℝ}
    (hγ₀ : γ 0 = (δ, ξ)) (hγ₀' : γ' 0 = (δ', ξ')) (hγ : HasDerivAt γ (t, η) 0)
    (hγ' : HasDerivAt γ' (t, η') 0)
    (hev : ∀ᶠ s in 𝓝 0, ∃ w ∈ M,
      IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J w hh Φ Ψ (γ s).1
        (γ s).2 ∧
      IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J w hh' Φ' Ψ' (γ' s).1
        (γ' s).2)
    (hf : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α g)
      (sliceLinearization J hh Φ δ ξ))
    (hf' : IsRectangleFraming (coordinateBorder (heightLinearization J hh' Φ' δ' ξ') α' g')
      (sliceLinearization J hh' Φ' δ' ξ'))
    (hpos : 0 < α * t + g η) (hpos' : 0 < α' * t + g' η') :
    rectangleOrientation J F sgn x y z v h' hh' Φ' δ' ξ'
        (coordinateBorder (heightLinearization J hh' Φ' δ' ξ') α' g') =
      rectangleOrientation J F sgn x y z v h hh Φ δ ξ
        (coordinateBorder (heightLinearization J hh Φ δ ξ) α g) := by
  obtain ⟨P, Q, w, hcor, hrep, hval⟩ :=
    hS.exists_readingCorrespondence Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hq hr hr'
  have hk := hS.heightLinearization_tangent hr hγ₀ hγ
    (hev.mono fun s ⟨u, hu, h₁, _⟩ => ⟨u, hu, h₁⟩)
  have hk' := hS.heightLinearization_tangent hr' hγ₀' hγ'
    (hev.mono fun s ⟨u, hu, _, h₂⟩ => ⟨u, hu, h₂⟩)
  have hη : P η + t • w = η' := by
    by_cases ht : t = 0
    · subst ht
      obtain ⟨_, _, _, _, _, hξ⟩ : ∃ V W ρ R, (IsRectangleChart (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h
          x y z v Φ Ψ V W ρ R) ∧ IsDecayingSection hh ρ ξ := by
        obtain ⟨V, W, ρ, R, hc, -, hξ⟩ := hS.isDecayingSection Δ hij hjl hlo hio hP hJ hq hr (by
          obtain ⟨_, _, _, _, _, _, _, _, -, -, e, -⟩ := id hr
          exact e ▸ hM q hq)
        exact ⟨V, W, ρ, R, hc, hξ⟩
      refine eq_of_rep_eqOn_interior fun p hp => ?_
      rw [zero_smul, add_zero, hrep η p hp,
        rep_tangent_of_static hr hr' hξ.smooth hγ₀ hγ₀' hγ hγ' hev hp]
    · exact kernel_eq_of_fst_eq ((isFraming_coordinateBorder_iff _).1 hf').1 hk'
        (by rw [← hcor, hk, map_zero]) hpos'.ne' ht
  have key := sign_coordinateBorder_of_correspondence (κ := 1) (η := 1) (Δ := w)
    (s := rectangleOrientation J F sgn x y z v h' hh' Φ' δ' ξ')
    (s' := rectangleOrientation J F sgn x y z v h hh Φ δ ξ)
    (fun t u => by rw [one_mul]; exact hcor t u)
    (fun f₁ g₁ hf₁ hg₁ =>
      (hS.rectangleOrientation_laws Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hq hr' hf₁).2 hg₁)
    (fun b hb => by rw [one_mul]; exact hval b hb) one_ne_zero hf' hf hk hpos.ne'
  rw [one_mul, one_mul, hη, sign_pos (mul_pos hpos hpos')] at key
  simpa using key

omit hφ in
include Δ hij hjl hlo hio hP hJ hS hM hF hsgn in
/-- **The orientation**: the values of gauges orient the rectangles of a space. -/
theorem IsRectangleSpace.isRectangleOrientation_rectangleOrientation
    (hx : x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))
    (hy : y ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))
    (hz : z ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o))
    (hv : v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o)) :
    IsRectangleOrientation (D.curve i) (D.curve j) (D.curve l) (D.curve o) J M
      (rectangleOrientation J F sgn x y z v) := by
  have hφ : ∀ k, IsGenericEnds (F.angles x y z v k) :=
    fun k => FramedQuadruple.isGenericEnds_angles F hx hy hz hv k
  constructor
  · intro q hq h hh Φ Ψ δ ξ f hr hf
    exact (hS.rectangleOrientation_laws Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hq hr
      (g := f) hf).1
  · intro q hq h hh Φ Ψ δ ξ f g hr hf hg
    exact (hS.rectangleOrientation_laws Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hq hr hf).2 hg
  · intro h hh Φ Ψ δ ξ q f g s hr hδ hξ hD hf hg hs
    exact hS.rectangleOrientation_transport Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hr hδ hξ hD hf
      hg hs
  · intro q hq h h' hh hh' Φ Φ' Ψ Ψ' δ δ' ξ ξ' hr hr' _ hf'
    exact hS.rectangleOrientation_height_eq Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hq hr hr' hf'
  · intro q hq h h' hh hh' Φ Φ' Ψ Ψ' δ δ' ξ ξ' γ γ' t η η' α α' g g' hr hr' h₀ h₀' hγ hγ' hev hf
      hf' hpos hpos'
    exact hS.rectangleOrientation_tangent_eq Δ hij hjl hlo hio hP hJ hM hF hsgn hφ hq hr hr' h₀ h₀'
      hγ hγ' hev hf hf' hpos hpos'

end FloerTheory.RectangleSigns

end
