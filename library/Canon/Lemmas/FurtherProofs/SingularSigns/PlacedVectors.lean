/-
Vectors of borders over the ends of a cobordism of singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BifoldOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FasterForms
import Canon.Lemmas.FurtherProofs.SingularSigns.DecayingPairs
import Canon.Lemmas.FurtherProofs.SingularSigns.PlacedPairs

/-!
# Vectors which are placed on the ends

Slow paths of pairs are moved far out on the ends of a cobordism with data of singular instanton
homology.  Over the orbifold with its ends they approach sections over the cylinder over the end, up
to a positive factor.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldSlice.exists_decayingForm`: slow paths over a bifold as
  forms over the cylinder.
* `FarTopology.Excision.CobordismData.IsWeighted.exists_placed`: **vectors which are placed on an
  end.**
-/

open scoped Manifold ContDiff Topology Quaternion
open Filter Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm consForm fasterPart fasterPart_le)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldSlice

variable {N : BifoldSlice} {S : SliceTerm N.quaternions} {w : Set N.Space}
  {π : InstantonWeb.Perturbation N.atlas univ w}
  {L : SpinLift N.bundle (univ \ (N.singular ∪ w))} {η : ℝ}
  (ξ : FarTopology.Excision.OrbifoldField N.metric)

/-- **Faster paths** over a bifold are forms over the cylinder after the weight. -/
theorem exists_decayingForm (hη : 0 < η)
    (hS : Official.IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
    (v : fasterPart (N.datum S).solvableOperator (slowOperators ξ hS).path η) :
    ∃ w : (N.datum S).cylinder.decayingForms,
      (∀ p, w.1 p = Real.exp (η * p.1) • consForm 3 ℍ[ℝ] (WithLp.toLp 2
        (toSection (v.1 p.1).1 p.2, toForm N.metric N.convex_domain (v.1 p.1).2 p.2))) ∧
      (toPairs _).symm (((slowOperators ξ hS).fasterSpaces hη).value v) =
        (N.datum S).bundle.cylinder.imaginaryForms.jetValue ((N.datum S).cylinder.formJet w) :=
  ((slowOperators ξ hS).exists_toPairs_symm_value hη v).imp fun _ hw =>
    ⟨fun p => (hw.1 p).trans (map_smul (consForm 3 ℍ[ℝ]) (Real.exp (η * p.1)) (WithLp.toLp 2
      (toSection (v.1 p.1).1 p.2, toForm N.metric N.convex_domain (v.1 p.1).2 p.2))), hw.2⟩

end FurtherProofs.Orbifold.Official.BifoldSlice

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
  {e : Fin 1 ⊕ Fin 1}

/-- Smooth pairs which decay faster than the weight, up to a positive factor. -/
private theorem IsWeighted.exists_smul_tgt_eq (hR : IsWeighted m η R) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right))
    {u : FrameZeroForm E.atlas × FrameTwoForm E.atlas} (hu : u ∈ selfDualPairs E.metric c.bundle)
    {K : ℝ} (hK : 0 < K) {w : m.ends.decayingValues}
    (hw : ∀ x, w.1 x = K • Real.exp (η * time left right x) •
      m.readValue (-u.1, (2 : ℝ)⁻¹ • u.2) x) :
    ∃ h : u ∈ V, K • R.tgt ⟨u, h⟩ = m.ends.valueClass w ∧
      K * hR.valueSize ⟨u, h⟩ ≤ m.ends.valueSize 4 w := by
  obtain ⟨h, h1, h2⟩ := hR.exists_tgt_eq hδ hτ (Submodule.smul_mem _ K hu) (w := w) fun x => by
    have h2 : (-(K • u).1, (2 : ℝ)⁻¹ • (K • u).2) = K • (-u.1, (2 : ℝ)⁻¹ • u.2) :=
      Prod.ext (smul_neg _ _).symm (smul_comm _ _ _)
    rw [hw, h2, m.readValue_smul, Pi.smul_apply, smul_comm]
  refine ⟨(V.smul_mem_iff hK.ne').1 h, (map_smul R.tgt K _).symm.trans h1, ?_⟩
  have h3 := map_smul_eq_mul hR.valueSize K ⟨u, (V.smul_mem_iff hK.ne').1 h⟩
  rw [Real.norm_of_nonneg hK.le] at h3
  exact h3.symm.trans_le h2

/-- Smooth pairs which are placed on an end are in the weighted space and approach the one-form
which is glued to the end. -/
theorem IsWeighted.tendsto_of_isPlaced (hR : IsWeighted m η R) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right))
    {w : ((E.slices α β e).datum (S e)).cylinder.decayingForms}
    {f : Lp (ImaginaryForm 4) 2 ((E.slices α β e).datum (S e)).frame.cylinder.volume}
    (hf : f = ((E.slices α β e).datum (S e)).bundle.cylinder.imaginaryForms.jetValue
      (((E.slices α β e).datum (S e)).cylinder.formJet w)) {K : Ioi (0 : ℝ) → ℝ}
    (hK : ∀ r, 0 < K r) {u : Ioi (0 : ℝ) → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hu : ∀ r, u r ∈ selfDualPairs E.metric c.bundle)
    (h : m.ends.IsPlaced e w fun r x => K r • Real.exp (η * time left right x) •
      m.readValue (-(u r).1, (2 : ℝ)⁻¹ • (u r).2) x) :
    ∃ hv : ∀ r, u r ∈ V, Tendsto (fun r => K r • R.tgt ⟨u r, hv r⟩ -
      (m.ends.pieces e r).glueF (0, f)) atTop (𝓝 0) ∧
        ∃ C, ∀ r, K r * hR.valueSize ⟨u r, hv r⟩ ≤ C := by
  subst hf
  choose hv h1 h2 using fun r => hR.exists_smul_tgt_eq hδ hτ (hu r) (hK r)
    (w := ⟨_, h.mem_decayingValues r⟩) fun _ => rfl
  obtain ⟨C, hC⟩ := h.exists_valueSize_le 4
  exact ⟨hv, h.tendsto_valueClass.congr fun r => congrArg (· - _) (h1 r).symm, C,
    fun r => (h2 r).trans (hC r)⟩

variable {ξ : OrbifoldField (E.slices α β e).metric} {w : Set (E.slices α β e).Space}
  {π : InstantonWeb.Perturbation (E.slices α β e).atlas univ w}
  {L : SpinLift (E.slices α β e).bundle (univ \ ((E.slices α β e).singular ∪ w))}

/-- **Vectors which are placed on an end** are in the weighted space.  They approach the section
over the cylinder which is glued to the end, and their norms are bounded. -/
theorem IsWeighted.exists_placed (hR : IsWeighted m η R) (hη : 0 < η) (hδ : δ = 1)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right))
    (hS : IsTermOf (E.slices α β e).metric (E.slices α β e).isOriented
      (E.slices α β e).convex_domain π L (E.slices α β e).isConnection (S e))
    (v : fasterPart ((E.slices α β e).datum (S e)).solvableOperator
      (BifoldSlice.slowOperators ξ hS).path η) :
    ∃ hv : ∀ r : Ioi (0 : ℝ), E.placed α β c e (2 * r + 4 + δ) v ∈ V,
      Tendsto (fun r : Ioi (0 : ℝ) => moveFactor η e (2 * r + 4 + δ) • R.tgt ⟨_, hv r⟩ -
        (m.ends.pieces e r).glueF (0, (toPairs _).symm
          (((BifoldSlice.slowOperators ξ hS).fasterSpaces hη).value v)))
          atTop (𝓝 0) ∧ ∃ C, ∀ r : Ioi (0 : ℝ),
            moveFactor η e (2 * r + 4 + δ) * hR.valueSize ⟨_, hv r⟩ ≤ C := by
  have h := BifoldSlice.exists_decayingForm ξ hη hS v
  exact hR.tendsto_of_isPlaced (by linarith) hτ h.choose_spec.2 (fun r => Real.exp_pos _)
    (fun r => E.placed_mem hα hβ _ (fasterPart_le v.2))
    (E.isPlaced_readValue m hδ hτ (fasterPart_le v.2) η h.choose_spec.1)

end FarTopology.Excision.CobordismData
