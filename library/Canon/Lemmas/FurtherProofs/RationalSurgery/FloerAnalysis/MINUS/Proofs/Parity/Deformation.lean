/-
The degeneration parity along a deformation of the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.Persistence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.ParityPath

/-!
# The parity along a deformation

At parameters near a given one some regular path has as many pairs that cover the surface once in
each two classes as a path given there, so the same parity.  The parity does not depend on the
data and the path, so it is locally constant in the parameter, hence constant.

## Main results

* `FloerAnalysis.Beltrami.Deformation.eventually_exists_parity_eq`: nearby parameters.
* `FloerAnalysis.Beltrami.Deformation.parity_eq_at`: any two parameters.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  FloerAnalysis.SymFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The regular paths of a diagram with one basepoint are generic. -/
theorem PointedDiagram.holdsForGenericPath_isMinusRegular [Fact (1 ≤ (3 : ℝ≥0∞))]
    (D : PointedDiagram) (hk : D.k = 1) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => A.IsPath J ∧ D.IsMinusRegular 3 J :=
  DoublyPointed.holdsForGenericPath_isGood ⟨D, ⟨0, by omega⟩, hk, D.w ⟨0, by omega⟩⟩ A

namespace Beltrami.Deformation

open _root_.FloerAnalysis.Beltrami

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D₀ : PointedDiagram} {S' : Type*} [TopologicalSpace S']
  [ChartedSpace ℂ S'] [RiemannSurface S'] (F : Deformation D₀.Surface S') (A₀ : AnalyticData D₀)
  (hk : D₀.k = 1)

/-- The generator at a parameter. -/
@[reducible] def generatorAt (t : ℝ) (x : D₀.Generator) : (F.diagramAt t).Generator :=
  D₀.pushGenerator (F.toBase t).symm (F.isOrientationPreservingOn_fromBase t) x

include hk

/-- **Near a parameter** some regular path has the parity of a given one there. -/
theorem eventually_exists_parity_eq {t₀ : ℝ}
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀) (hreg : (F.diagramAt t₀).IsMinusRegular 3 J₀) :
    ∀ᶠ t in 𝓝 t₀, ∃ J, (F.dataAt A₀ t).IsPath J ∧ (F.diagramAt t).IsMinusRegular 3 J ∧
      ∀ x : D₀.Generator,
        Degeneration.parity (F.diagramAt t).lower (F.diagramAt t).upper J (F.generatorAt t x) =
          Degeneration.parity (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀
            (F.generatorAt t₀ x) := by
  classical
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsmooth⟩ :=
    F.exists_product_family (d := D₀.d) t₀ (F.dataAt A₀ t₀).isOpen_nearDiagonal
      (F.dataAt A₀ t₀).diagonal_subset
  have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
  have hF := F.isTrivialisedFamily A₀ Φ hW hτ₀ hid hbase hmk hsmooth
  set D := F.diagramAt t₀ with hD
  let Q : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop :=
    fun K => ∀ (x y : D.Generator) (φ : Degeneration.Cls D.lower D.upper x y)
      (ψ : Degeneration.Cls D.lower D.upper y x),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 →
      Degeneration.IsFull D.lower D.upper (juxtapose φ ψ) →
      (Degeneration.Orbits D.lower D.upper K φ).ncard *
          (Degeneration.Orbits D.lower D.upper K ψ).ncard =
        (Degeneration.Orbits D.lower D.upper J₀ φ).ncard *
          (Degeneration.Orbits D.lower D.upper J₀ ψ).ncard
  have hgen := F.eventually_exists_generic_pullback A₀ hW hWV hτ₀ hid hcont hbase h₀ hsmooth hJ₀
    (fun t J => (F.dataAt A₀ t).IsPath J ∧ (F.diagramAt t).IsMinusRegular 3 J)
    (fun t => (F.diagramAt t).holdsForGenericPath_isMinusRegular hk (F.dataAt A₀ t)) (Q := Q)
    ((Filter.eventually_inf_principal.1
      (F.eventually_ncard_mul_nearbyPullbacks A₀ hWV hid hF hJ₀ hk hp hp' hreg)).mono
        fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩)
  filter_upwards [hgen, Metric.ball_mem_nhds t₀ hε] with a ha hab
  suffices h : ∃ J, (F.dataAt A₀ (τ a)).IsPath J ∧ (F.diagramAt (τ a)).IsMinusRegular 3 J ∧
      ∀ x : D₀.Generator, Degeneration.parity (F.diagramAt (τ a)).lower (F.diagramAt (τ a)).upper J
        (F.generatorAt (τ a) x) =
        Degeneration.parity D.lower D.upper J₀ (F.generatorAt t₀ x) by
    rwa [hτ a hab] at h
  obtain ⟨K, hK, ⟨-, hKreg⟩, hQ, htori, hhom⟩ := ha
  refine ⟨K, hK, hKreg, fun x => ?_⟩
  set h := F.identify t₀ (τ a)
  have hh := F.isOrientationPreservingOn_identify t₀ (τ a)
  have hmatch := D.matchesDisks_pushforward_of_intertwines h hh (fun s hs => htori s (Or.inl hs))
    (fun s hs => htori s (Or.inr hs)) hhom (intertwines_pullbackPath (Φ a) K)
  have hfin : ∀ {t : ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ)
      (SymmetricProductSpace (F.At t) D₀.d)}, (F.dataAt A₀ t).IsPath J →
      (F.diagramAt t).IsMinusRegular 3 J → ∀ (a b : (F.diagramAt t).Generator)
        (φ : Degeneration.Cls (F.diagramAt t).lower (F.diagramAt t).upper a b),
        IsMaslovIndex (range ∘ (F.diagramAt t).lower) (range ∘ (F.diagramAt t).upper) φ 1 →
        (Degeneration.Orbits (F.diagramAt t).lower (F.diagramAt t).upper J φ).Finite := by
    intro t J hJ hr a b φ hφ
    obtain ⟨G, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := (F.dataAt A₀ t).exists_isNearlySymmetric
    obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
    exact ((F.dataAt A₀ t).squareInputs hp hp' hJ hr hk hw).finite_orbits hφ
  have key := Degeneration.parity_eq_of_matches (J := J₀) (J' := K) (D.pushGenerator h hh)
    (fun x y => D.pushClass h hh x.1 y.1) (h := h) h.surjective
    (fun p => ?_) (fun x y φ => D.isMaslovIndex_pushClass_iff h hh x y φ 1)
    (fun p _ x y φ n => D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ p n)
    (hfin hJ₀ hreg) (hfin hK hKreg) (fun x y φ ψ hφ hψ hfull => ?_) (F.generatorAt t₀ x)
  · refine Eq.trans (congrArg _ (Subtype.ext ?_)) key
    show SymmetricProductSpace.map (F.toBase (τ a)).symm x.1 =
      SymmetricProductSpace.map h (SymmetricProductSpace.map (F.toBase t₀).symm x.1)
    rw [SymmetricProductSpace.map_map]
    rfl
  · rw [show range ∘ (D.pushforward h hh).lower =
        fun k => h.toHomeomorph '' (range ∘ D.lower) k from funext fun k => range_comp h
          (D.lower k),
      show range ∘ (D.pushforward h hh).upper =
        fun k => h.toHomeomorph '' (range ∘ D.upper) k from funext fun k => range_comp h
          (D.upper k),
      offCurves_image]
    exact h.injective.mem_set_image
  · exact (congrArg₂ (· * ·) (hmatch x y φ).2 (hmatch y x ψ).2).trans (hQ x y φ ψ hφ hψ hfull)

include A₀ in
/-- **Along a deformation** the parity is constant, for any data and regular paths. -/
theorem parity_eq_at {t t' : ℝ} (A : AnalyticData (F.diagramAt t))
    (A' : AnalyticData (F.diagramAt t'))
    {J : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t) D₀.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t') D₀.d)}
    (hJ : A.IsPath J) (hr : (F.diagramAt t).IsMinusRegular 3 J)
    (hJ' : A'.IsPath J') (hr' : (F.diagramAt t').IsMinusRegular 3 J') (x : D₀.Generator) :
    Degeneration.parity (F.diagramAt t).lower (F.diagramAt t).upper J (F.generatorAt t x) =
      Degeneration.parity (F.diagramAt t').lower (F.diagramAt t').upper J'
        (F.generatorAt t' x) := by
  classical
  have hex : ∀ s, ∃ L, (F.dataAt A₀ s).IsPath L ∧ (F.diagramAt s).IsMinusRegular 3 L := fun s =>
    let h := (F.diagramAt s).holdsForGenericPath_isMinusRegular hk (F.dataAt A₀ s)
    let ⟨L, hL, _⟩ := (F.dataAt A₀ s).toNearlySymmetricData.exists_of_holdsForGenericPath h h
    ⟨L, hL⟩
  choose L hL hLr using hex
  set v : ℝ → ZMod 2 := fun s =>
    Degeneration.parity (F.diagramAt s).lower (F.diagramAt s).upper (L s) (F.generatorAt s x)
    with hv
  have hlc : IsLocallyConstant v := (IsLocallyConstant.iff_eventually_eq v).2 fun s => by
    filter_upwards [F.eventually_exists_parity_eq A₀ hk (hL s) (hLr s)] with s' ⟨K, hK, hKr, hKx⟩
    exact (Degeneration.parity_eq_of_two_data (D := F.diagramAt s') hk (F.dataAt A₀ s')
      (F.dataAt A₀ s') (hL s') (hLr s')
      hK hKr _).trans (hKx x)
  exact ((Degeneration.parity_eq_of_two_data (D := F.diagramAt t) hk A (F.dataAt A₀ t) hJ hr (hL t)
    (hLr t) _).trans
    (hlc.apply_eq_of_preconnectedSpace t t')).trans
    (Degeneration.parity_eq_of_two_data (D := F.diagramAt t') hk A' (F.dataAt A₀ t') hJ' hr' (hL t')
      (hLr t') _).symm

end Beltrami.Deformation

end FurtherProofs.RationalSurgery.FloerAnalysis

end
