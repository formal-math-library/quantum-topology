/-
The two discs of `J` are different.
-/
import Canon.Lemmas.KhovanovStudies.BallSurface.Values
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.BandBottom
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.BandValue
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.CappingMovie
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.DiscImage
import Canon.Lemmas.FurtherProofs.HaydenSundberg.SurfacePoints

/-!
# The two discs of `J` are different

Every cobordism of the band move `b` followed by a capping movie sends the cycle of `discCycle` to
a class that is not zero, and every one of the band move `b'` sends it to zero.  Isotopic
cobordisms have the same value, so no disc described by `b` is isotopic to one described by `b'`.
In particular the two are different sets of points, as a surface without closed components has one
orientation that agrees with that of the knot.

## Main results

* `FurtherProofs.HaydenSundberg.exists_value_of_bandMovie`.
* `FurtherProofs.HaydenSundberg.not_isotopicB_of_bandMovie`.
* `FurtherProofs.HaydenSundberg.ne_of_isDiscPair`.
-/

noncomputable section

open CategoryTheory
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology
open Canon.LinkCobordism (drawnBracket)
open FarFloer.HaydenSundberg (codeChain codeChain_eq_zero khovanovDifferential_codeChain_eq)
open Knot (Frame LinkCobordism)
open Knot.HaydenSundberg
open TopologicalFour.BallSurfaces
open scoped Manifold

attribute [local instance] Mat_.linear

namespace FurtherProofs.HaydenSundberg

/-- The first band sends the cycle to a lasting one. -/
theorem isLastingCycle_saddleChains_discCycle :
    IsLastingCycle (discDiagram.saddle (discBand 0)) (saddleChains GaussianInt 0 0 (discBand 0)
      (codeChain GaussianInt discDiagram.toUnorientedDiagram discCycle)) := by
  have e := saddleChains_discCycle GaussianInt 0
  rw [if_pos rfl] at e
  rw [e]
  refine ⟨?_, discImage_notMem_range, pointDot_discImage_mem_range GaussianInt⟩
  rw [khovanovDifferential_codeChain_eq (readsEdges_discEdges' 0) (T := []) (by decide +kernel)]
  exact codeChain_eq_zero rfl

/-- The second band kills the cycle. -/
theorem saddleChains_discCycle_eq_zero :
    saddleChains (D := discDiagram) GaussianInt 0 0 (discBand 1)
      (codeChain GaussianInt discDiagram.toUnorientedDiagram discCycle) = 0 := by
  have e := saddleChains_discCycle GaussianInt 1
  rw [if_neg one_ne_zero] at e
  rw [e]
  exact codeChain_eq_zero rfl

/-- A map that factors through a relabelling and a map that keeps lasting cycles. -/
theorem lasting_of_comp {D D₁ D₂ D₃ : Canon.LinkDiagram} (N : D₁.Relabelling D₂)
    (hN : (Canon.VirtualTangleDiagram.ofLinkDiagram D₂).IsPlanar)
    {f : Chains GaussianInt D →ₗ[GaussianInt] Chains GaussianInt D₁}
    {g : Chains GaussianInt D₂ →ₗ[GaussianInt] Chains GaussianInt D₃}
    (hg : ∀ z, IsLastingCycle D₂ z → IsLastingCycle D₃ (g z))
    {h : Chains GaussianInt D →ₗ[GaussianInt] Chains GaussianInt D₃}
    (hh : h = g ∘ₗ relabelChains GaussianInt N ∘ₗ f) (z : Chains GaussianInt D) :
    (IsLastingCycle D₁ (f z) → IsLastingCycle D₃ (h z)) ∧ (f z = 0 → h z = 0) := by
  subst hh
  exact ⟨fun hz => hg _ (hz.relabelChains N hN), fun hz => by simp [hz]⟩

variable {i : Fin 2} {F : Frame knotCode} {Z : Frame emptyCode}
  {J : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)}
  {m : Knot.Movie (bandCode i) emptyCode} {S : LinkCobordism F.link Z.link}

/-- **The values of the discs**: a cycle that the band makes lasting stays lasting, one that it
kills stays zero. -/
theorem exists_value_of_bandMovie (hm : IsCappingMovie m)
    (h : (bandMovie i m).Represents F J Z S) :
    ∃ ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket Z.drawnDiagram,
      S.toSlab.IsFormalValue F.toDrawing Z.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
        ∀ z : Chains GaussianInt discDiagram,
          (IsLastingCycle (discDiagram.saddle (discBand i))
              (saddleChains GaussianInt 0 0 (discBand i) z) →
            IsLastingCycle Z.drawnDiagram.diagram (formalChains GaussianInt ψ z)) ∧
          (saddleChains GaussianInt 0 0 (discBand i) z = 0 → formalChains GaussianInt ψ z = 0) := by
  obtain ⟨J₁, J₂, G, S₁, S₂, h₁, h₂, hiso⟩ := exists_of_represents_comp m h
  obtain ⟨ψ₁, N, hψ₁, hN⟩ :=
    exists_value_of_bandStep ((Knot.Movie.represents_single _ F J₁ G S₁).1 h₁).2
  obtain ⟨ψ₂, hψ₂, hkeep⟩ := keepsLastingCycles_of_isCappingMovie hm h₂
  refine ⟨ψ₁ ≫ ψ₂, (isFormalValue_stack_map hψ₁ hψ₂).of_isotopic
    (LinkCobordism.isIsotopicRelBoundary_toSlab hiso),
    lasting_of_comp N G.toDrawing.isPlanar_ofLinkDiagram hkeep ?_⟩
  rw [formalChains_comp, hN]

/-- A cobordism with the points of one to the empty link ends at a frame without components. -/
theorem frame_n_eq_zero
    {E : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    {C : LinkCobordism F.link E} (h : C.carrier = S.carrier) : Z.n = 0 := by
  obtain ⟨ε, hε, ht⟩ := S.top'
  by_contra h0
  have h1 := ((ht 1 (by linarith)).1 (Z.link ⟨0, Nat.pos_of_ne_zero h0⟩ 0)).2
    (Set.mem_iUnion.2 ⟨_, 0, rfl⟩)
  exact C.notMem_carrier_one _ (h ▸ h1)

/-- The frames of the empty diagram without components are equal. -/
theorem frame_emptyCode_eq {Z Z' : Frame emptyCode} (h : Z.n = 0) (h' : Z'.n = 0) : Z = Z' := by
  obtain ⟨n, L, D, hD, c, p, hm, l⟩ := Z
  obtain ⟨n', L', D', hD', c', p', hm', l'⟩ := Z'
  obtain rfl : n = 0 := h
  obtain rfl : n' = 0 := h'
  obtain rfl : L = L' := Knot.Link.ext fun i => i.elim0
  obtain rfl : D = D' := Diagram.PlaneDiagram.ext (fun i => i.elim0) fun i => i.elim0
  obtain rfl : c = c' := funext fun d => d.1.elim0
  obtain rfl : p = p' := funext fun d => d.1.elim0
  obtain rfl : l = l' := Equiv.ext fun i => i.elim0
  rfl

/-- **The two discs are never isotopic**, as cobordisms relative to the boundary. -/
theorem not_isotopicB_of_bandMovie {m : Knot.Movie (bandCode 0) emptyCode}
    {m' : Knot.Movie (bandCode 1) emptyCode}
    {J' : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)}
    {S' : LinkCobordism F.link Z.link} (hm : IsCappingMovie m) (hm' : IsCappingMovie m')
    (h : (bandMovie 0 m).Represents F J Z S) (h' : (bandMovie 1 m').Represents F J' Z S') :
    ¬ S.IsotopicB S' := fun hS => by
  obtain ⟨ψ, hψ, hz⟩ := exists_value_of_bandMovie hm h
  obtain ⟨ψ', hψ', hz'⟩ := exists_value_of_bandMovie hm' h'
  obtain ⟨σ, hσ⟩ := exists_eqOnHomology_of_toKobUpToSign_map_eq GaussianInt (φ := ψ) (φ' := ψ')
    (Canon.LinkCobordism.IsFormalValue.eq hψ
      (hψ'.of_isotopic (LinkCobordism.isIsotopicRelBoundary_toSlab hS)))
  have hlast := (hz _).1 isLastingCycle_saddleChains_discCycle
  have hzero := (hz' _).2 saddleChains_discCycle_eq_zero
  refine hlast.notMem_range ?_
  have e := hσ _ (khovanovDifferential_discCycle GaussianInt)
  rwa [LinearMap.smul_apply, hzero, smul_zero, sub_zero] at e

/-- **The discs `D` and `D'` are different.** -/
theorem ne_of_isDiscPair
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D D' : Set (EuclideanSpace ℝ (Fin 4))} (h : IsDiscPair K D D') : D ≠ D' := by
  obtain ⟨F, -, ⟨Z, J, m, S, E, C, hm, hS, hC, rfl⟩,
    ⟨Z', J', m', S', E', C', hm', hS', hC', rfl⟩⟩ := h
  intro hD
  obtain rfl : E = E' := Knot.Link.ext fun i => i.elim0
  obtain rfl := frame_emptyCode_eq (frame_n_eq_zero hC) (frame_n_eq_zero hC')
  have hcar : S'.carrier = S.carrier :=
    hC'.symm.trans ((carrier_eq_of_surface_eq ((C.ballSurface_eq_iff C').1 hD)).symm.trans hC)
  exact not_isotopicB_of_bandMovie hm hm' hS hS'
    (isotopicB_of_carrier_eq hcar (exists_snd_eq_zero_of_bandMovie hm hS))

end FurtherProofs.HaydenSundberg

end
