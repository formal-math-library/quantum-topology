/-
The Floer differential over a ring is that of the spin structures up to signs of the generators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexStructure
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.TamedStructure
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.ComplexModel
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.GeneratorRatio
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.LowDimension
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.SpinOrientation
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Transport
import Canon.Lemmas.HeegaardFloer.PointOrientation

/-!
# The signs of the spin structures

Let the two Lagrangian submanifolds of Floer data have spin structures.  Then one of the coherent
systems of orientations gives the Floer differential with the signs of the spin structures.  If the
submanifolds are simply connected, every system gives this differential, up to signs of the
generators.

## Main results

* `SpinFloer.exists_forall_differentialOver_eq`: **the system of the spin structures.**
* `SpinFloer.exists_hasConstantRatio`: the signs of the framings.
* `SpinFloer.exists_differentialOver_eq`: **the differentials over all rings.**
* `SpinFloer.nonempty_cohomologyOver_equiv`: the cohomology.
-/

open Set Function EmbeddedKahler SeidelSmith HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer.ModuliTransport HeegaardFloer.NearlySymmetricTransport
open SeidelSmith.StripIndex (IsPhasedPair)
open FurtherNotions.KahlerFloer FarFloer.Sutured SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

section StraightPair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {T₀ T₁ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (h : IsStraightPair (d := d) T₀ T₁)
  (hJ : IsTamedPath T₀ T₁ J) {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁}
  (c : Caps A₀ A₁) {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  (hd : 2 ≤ d)
include h hJ hd

omit [T2Space X] in
/-- A system for a tamed path has the ratio to the signs of the spin structures that a system for
the complex structure has to the signs in spin frames, if the deformation of the path carries the
one to the other. -/
theorem hasConstantRatio_of_sign_eq {o : CoherentOrientation {J} T₀ T₁}
    {o' : CoherentOrientation {complexPath d X} T₀ T₁} {x y : ↥(T₀ ∩ T₁)} {e : ℤˣ}
    (ho : ∀ {φ : WhitneyClass T₀ T₁ (x : X) y} {r : StripRep d X} {f b : StripBorder d} {σ : ℤ},
      r.IsOver φ → f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
        (stripForms d) →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d) f b σ →
        o.sign φ J r b = σ * o'.sign φ (complexPath d X) r f)
    (hs : ∀ (φ : WhitneyClass T₀ T₁ (x : X) y) (r : StripRep d X) (k : ℤ)
      (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d), r.IsOver φ →
      IsSpinFrame c r x y k G → f.IsFraming (r.operator (complexPath d X)) (stripSections d)
        (stripTargets d) (stripForms d) → o'.sign φ (complexPath d X) r f =
          e * sgn (gaugePotential r G) (changeBorder G (fun p => Ring.inverse (G p)) f)) :
    HasConstantRatio c sgn o x y e := by
  refine fun φ r b hr hb ε => ⟨?_, fun hε => ?_⟩
  · rintro ⟨k, G, f, σ, hG, hf, hσ, rfl⟩
    rw [ho hr hf hb hσ, hs φ r k G f hr hG hf, mul_left_comm]
  · obtain ⟨k, G, hG, -⟩ := exists_isSpinFrame hJ c hd hr
    obtain ⟨f, hf⟩ := h.exists_framing hJ.complex.1 hJ.complex hr
    obtain ⟨σ, hσ⟩ := exists_transportSign_scaled h hJ hr f b
    refine ⟨k, G, f, σ, hG, hf, hσ, ?_⟩
    rw [ho hr hf hb hσ, hs φ r k G f hr hG hf, mul_left_comm] at hε
    exact (mul_left_cancel₀ (Units.ne_zero e) hε).symm

/-- On a complex manifold the signs of the framings for a tamed path are those of the spin
structures up to signs of the common points. -/
theorem exists_hasConstantRatio_of_isStraightPair [SimplyConnectedSpace T₀]
    [SimplyConnectedSpace T₁] (h₀ : IsClosed T₀) (h₁ : IsClosed T₁)
    {ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ g₁ : X → ℝ} (hν : IsPhasedPair ν T₀ T₁ g₀ g₁)
    (hsgn : Published5.IsCoherentOrientation (Links5.diagonalEnds d) sgn)
    (o : CoherentOrientation {J} T₀ T₁) :
    ∃ f : ↥(T₀ ∩ T₁) → ℤˣ, ∀ x y, HasConstantRatio c sgn o x y (f x * f y) := by
  obtain ⟨o', ho⟩ := exists_orientation_complexPath h hJ o
  obtain ⟨f, hf⟩ := exists_sign_eq (o := o') (c := c) hd h h₀ h₁ hJ.complex rfl hν
    (Links5.isSignSystem_of_isCoherentOrientation hsgn).1
  exact ⟨f, fun x y => hasConstantRatio_of_sign_eq h hJ c hd ho fun φ r k G b hr hG hb =>
    (hf φ r k G b hr hG hb).trans (by rw [Units.val_mul])⟩

/-- On a complex manifold some system for a tamed path gives the framings the signs of the spin
structures. -/
theorem exists_hasConstantRatio_one
    (hsgn : Published5.IsCoherentOrientation (Links5.diagonalEnds d) sgn) :
    ∃ o : CoherentOrientation {J} T₀ T₁, ∀ x y, HasConstantRatio c sgn o x y 1 := by
  obtain ⟨o', hs⟩ := exists_spinOrientation hd h hJ.complex c hsgn
  obtain ⟨o, ho⟩ := exists_orientation_of_complexPath (P := {J}) h (fun _ hK => hK ▸ hJ) o'
  exact ⟨o, fun x y => hasConstantRatio_of_sign_eq h hJ c hd (fun hr hf _ hσ => ho rfl hr hf hσ)
    fun φ r k G f hr hG hf => (hs φ r k G f hr hG hf).trans (one_mul _).symm⟩

end StraightPair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} {D : FloerData Y η L₀ θ₀ L₁ θ₁}
  {A₀ : SpinSubmanifold d D.firstSet} {A₁ : SpinSubmanifold d D.secondSet}

/-- **One system of orientations is that of the spin structures**: its differentials over all rings
are those with the signs of the spin structures.  Curves are left out, and they are never simply
connected (`eq_zero_or_two_le`). -/
theorem exists_forall_differentialOver_eq (c : Caps A₀ A₁)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsgn : Published5.IsCoherentOrientation (Links5.diagonalEnds d) sgn) (hd : d ≠ 1) :
    ∃ o : CoherentOrientation {D.J} D.firstSet D.secondSet, ∀ (R : Type) [CommRing R],
      D.differentialOver R o = differential c sgn D.J R := by
  obtain rfl | hd : d = 0 ∨ 2 ≤ d := by omega
  · obtain ⟨o⟩ := PointOrientation.nonempty_coherentOrientation_zeroDim rfl {D.J} D.firstSet
      D.secondSet
    exact ⟨o, fun R _ => by
      simp only [FloerData.differentialOver, differential, signedCount_eq_zero, stripCount_eq_zero]⟩
  obtain ⟨N, _, _, _, _, e, J, -, -, -, hI, hJ, hs, -, -, ht, -⟩ := exists_straightModel D
  obtain ⟨o', h⟩ := exists_hasConstantRatio_one hs ht (c.pullback hI) hd hsgn
  obtain ⟨o, ho⟩ := exists_hasConstantRatio_of_pullback hI c hJ o' h
  refine ⟨o, fun R _ => ?_⟩
  simp only [FloerData.differentialOver, differential, (ho _ _).signedCount_eq, Units.val_one,
    one_mul]

variable [SimplyConnectedSpace L₀] [SimplyConnectedSpace L₁]

omit [SimplyConnectedSpace L₁] in
/-- The submanifolds of Floer data have dimension zero or at least two if they are simply
connected. -/
theorem eq_zero_or_two_le (A₀ : SpinSubmanifold d D.firstSet) : d = 0 ∨ 2 ≤ d := by
  have hι := D.isKahlerEmbedding.1.isEmbedding
  have hL : L₀ ⊆ range D.ι := D.isGradedLagrangian_fst.1.trans_eq D.range_eq.symm
  have := hι.t2Space
  have := simplyConnectedSpace_preimage hι hL
  exact A₀.eq_zero_or_two_le ((hι.isInducing.isCompact_preimage_iff hL).2 D.isCompact_fst)

variable (c : Caps A₀ A₁)
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  (hsgn : Published5.IsCoherentOrientation (Links5.diagonalEnds d) sgn)
  (o : CoherentOrientation {D.J} D.firstSet D.secondSet)
include hsgn

/-- The signs of the framings along strips are those of the spin structures up to signs of the
generators. -/
theorem exists_hasConstantRatio (hd : 2 ≤ d) :
    ∃ f : D.Generator → ℤˣ, ∀ x y, HasConstantRatio c sgn o x y (f x * f y) := by
  obtain ⟨N, _, _, _, _, e, J, ν, g₀, g₁, hI, hJ, hs, h₀, h₁, ht, hν⟩ := exists_straightModel D
  have := simplyConnectedSpace_flow D
  have hι := D.isKahlerEmbedding.1.isEmbedding.comp e.toHomeomorph.isEmbedding
  have hc (L : Set E) (hL : L ⊆ range D.ι) [SimplyConnectedSpace L] :
      SimplyConnectedSpace (e ⁻¹' (D.ι ⁻¹' L)) :=
    simplyConnectedSpace_preimage hι (L := L) (hL.trans_eq (e.surjective.range_comp D.ι).symm)
  have := hc L₀ (D.isGradedLagrangian_fst.1.trans_eq D.range_eq.symm)
  have := hc _ (exists_isGradedLagrangian D).2.choose_spec.1.1
  obtain ⟨f, hf⟩ := exists_hasConstantRatio_of_isStraightPair hs ht (c.pullback hI) hd h₀ h₁ hν hsgn
    (pullbackOrientation (e.surjective.image_preimage D.firstSet)
      (e.surjective.image_preimage D.secondSet) (𝒥' := {D.J}) (P := fun _ => D.J) (fun _ _ => rfl)
      continuousOn_const (fun _ hK => hK ▸ hJ) o)
  have hx (x : D.Generator) : ∃ x' : ↥(e ⁻¹' D.firstSet ∩ e ⁻¹' D.secondSet), imagePoint x' = x :=
    ⟨⟨e.symm x, by simp [x.2.1], by simp [x.2.2]⟩, Subtype.ext (e.apply_symm_apply _)⟩
  choose g hg using hx
  refine ⟨f ∘ g, fun x y => ?_⟩
  have h := hasConstantRatio_of_pullback hI c hJ o (hf (g x) (g y))
  rwa [hg, hg] at h

/-- The signed numbers of the rigid strips are those of the spin structures up to signs of the
generators. -/
theorem exists_signedCount_eq : ∃ f : D.Generator → ℤˣ, ∀ x y,
    o.signedCount D.J x y (fun _ => True) = (f x * f y : ℤˣ) * stripCount c sgn D.J x y := by
  obtain rfl | hd := eq_zero_or_two_le A₀
  · exact ⟨1, fun x y => by rw [signedCount_eq_zero, stripCount_eq_zero, mul_zero]⟩
  · exact (exists_hasConstantRatio c hsgn o hd).imp fun _ hf x y => (hf x y).signedCount_eq

/-- **The Floer differentials over all rings are those of the spin structures** up to signs of the
generators. -/
theorem exists_differentialOver_eq : ∃ f : D.Generator → ℤˣ, ∀ (R : Type) [CommRing R],
    ∃ e : (D.Generator →₀ R) ≃ₗ[R] (D.Generator →₀ R), (∀ v x, e v x = (f x : ℤ) * v x) ∧
      ∀ v, D.differentialOver R o (e v) = e (differential c sgn D.J R v) := by
  obtain ⟨f, hf⟩ := exists_signedCount_eq c hsgn o
  refine ⟨f, fun R _ => ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_mul_sign R f
  exact ⟨e, he, countMap_mul_sign he hf⟩

/-- **The Floer cohomology is that of the spin structures**, for every system of orientations. -/
theorem nonempty_cohomologyOver_equiv (R : Type) [CommRing R] (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] gradedCohomology (differential c sgn D.J R)
      (fun i => Finsupp.supported R R {x | D.HasDegree x i}) k) := by
  obtain ⟨f, hf⟩ := exists_differentialOver_eq c hsgn o
  obtain ⟨e, he, h⟩ := hf R
  refine (nonempty_gradedCohomology_equiv e h (fun i v => ?_) k).map LinearEquiv.symm
  simp only [Finsupp.mem_supported', he]
  refine forall₂_congr fun x _ => ?_
  rcases Int.units_eq_one_or (f x) with h | h <;> simp [h]

end SpinFloer
