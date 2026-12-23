/-
The complex of a reading does not move along regular choices.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Perturbation
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Copies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ExistsReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.MarkedThrough
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ReadingMap

/-!
# Readings along regular choices

Vertices may be joined by a smooth path of complex structures and of paths that are regular in low
index.  Read on the surface of one diagram it is a continuous curve of paths over
marked surfaces, so the identification of the complexes at its ends is the identity of the chains.

## Main result

* `FurtherProofs.FloerNaturality.transport_eq_homMk_id_of_joined`: the readings of
  both ends have the same complex.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A path is carried to itself, read with two other names for the number of points. -/
theorem intertwinesPaths_castPath_castPath {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {n n' n'' : ℕ} (e : n' = n) (e' : n'' = n')
    (K : EndomorphismPath 𝓘(ℝ, Fin n'' → ℂ) (SymmetricProductSpace S n'')) :
    IntertwinesPaths (id : S → S) (castPath e (castPath e' K)) K := by
  subst e
  exact intertwinesPaths_castPath_self e' K

section Vertices

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}
  {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface} [Fact (1 ≤ (3 : ℝ≥0∞))] {h : IsPair hd a b}
  {n n' : FloerVertex X f s} {Z Z' : MarkedSurface B.Surface} {r : PathDatum (h.generators s) Z}
  {r' : PathDatum (h.generators s) Z'} {k : Z.Carrier ≃ₜ n.diagram.Surface}
  {k' : Z'.Carrier ≃ₜ n'.diagram.Surface}
  (hS : FlavourLevels.IsClassClosed h.diagram (h.generators s))
  (hord : HasDomainOrder h.diagram (h.generators s))

/-- Paths over two marked surfaces that are the path of one diagram have the same complex. -/
theorem transport_eq_homMk_id_of_inclusion {D : AnalyticDiagram X.orientation}
    {J : D.StructurePath} (e : D.genus + 1 - 1 = B.genus + 1 - 1) {k : Z.Carrier ≃ₜ D.Surface}
    {k' : Z'.Carrier ≃ₜ D.Surface}
    (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm)
    (hk' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k' ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k'.symm)
    (hι : D.inclusion ∘ k ∘ Z.map = B.inclusion) (hι' : D.inclusion ∘ k' ∘ Z'.map = B.inclusion)
    (hJ : IntertwinesPaths k r.2.1 J) (hJ' : IntertwinesPaths k' r'.2.1 J) :
    ∃ hid, (transport 0 f rfl hS hord r r').hom = VariableComplex.homMk
      (LinearMap.id : (h.generators s × f.levels →₀ ZMod 2) →ₗ[ZMod 2] _) hid :=
  transport_eq_homMk_id_of_intertwinesPaths (D := h.diagram) 0 f rfl hS hord (κ := k.trans k'.symm)
    ⟨hk'.2.comp hk.1, hk.2.comp hk'.1⟩ (fun p => k'.symm_apply_eq.2
      (D.isDiagram.complexStructure.isEmbedding.injective
        ((congrFun hι p).trans (congrFun hι' p).symm)))
    (hJ.comp (hJ'.symm (exists_diffeomorph_carries_of_mdifferentiable hk'.1 hk'.2 e))
      (exists_diffeomorph_carries_of_mdifferentiable hk.1 hk.2 e)
      (exists_diffeomorph_carries_of_mdifferentiable (h := k'.symm) hk'.2 hk'.1 e.symm))

/-- **Regular choices do not move the complex**: the readings of both ends have the same complex. -/
theorem transport_eq_homMk_id_of_joined
    (hp : AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path)
    (H : IsReading s h n Z r k) (H' : IsReading s h n' Z' r' k') :
    ∃ hid, (transport 0 f rfl hS hord r r').hom = VariableComplex.homMk
      (LinearMap.id : (h.generators s × f.levels →₀ ZMod 2) →ₗ[ZMod 2] _) hid := by
  obtain ⟨-, E, K, g, F, h0, h1, hall, -, hs, hsK⟩ := hp
  obtain ⟨Φ, hΦ, hι⟩ := exists_marking hd H.bodies.1 H.bodies.2
  obtain ⟨π, -⟩ := H.exists_equiv_circles
  obtain ⟨ρ, -⟩ := H'.exists_equiv_circles
  have he := Fin.equiv_iff_eq.1 ⟨π⟩
  have hΦk : ⇑Φ = k ∘ Z.map := funext fun p =>
    n.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hι p).trans (congrFun H.inclusion p).symm)
  have hg : 0 < n.diagram.genus + 1 - 1 := he ▸ hd
  have hl : (range fun i => range (Φ ∘ a i)) = range (range ∘ n.diagram.lower) := hΦk ▸ H.lower
  have hu : (range fun i => range (Φ ∘ b i)) = range (range ∘ n.diagram.upper) := hΦk ▸ H.upper
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, AgreeUpToStructure n.diagram (E t) (g t) (F t) :=
    fun t ht => (hall t ht).1
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, IsNearlySymmetricPathFor SymmetricProductSpace.mk
    (E t).nearDiagonal (E t).metric (K t) := fun t ht => (hall t ht).2.1
  obtain ⟨A, hpath, hcurve⟩ := exists_data_through (P := h.diagram)
    (Q := AnalyticBridge.pointed n.diagram hg) hΦ he hl hu
    (fun _ => ⟨0, H.basepoint.symm.trans (congrFun hΦk B.basepoint).symm⟩)
    (AnalyticBridge.data n.diagram hg)
  have hgen : ∀ x ∈ h.generators s, ∃ y ∈ n.diagram.spinGenerators s, Carries Φ x.1 y.1 :=
    fun x hx => by
      obtain ⟨e, he⟩ := H.exists_equiv
      exact ⟨_, (e.symm ⟨x, hx⟩).2, hΦk ▸ (he _ ⟨x, hx⟩).2 (e.apply_symm_apply _).symm⟩
  let c : ℝ → MarkedSurface B.Surface := fun t =>
    markedThrough ⟨n.diagram.Surface, Φ, hΦ⟩ (perturbedSurface hA t)
  let q : ∀ t, LowPath A 3 (h.generators s) (c t) := fun t =>
    ⟨castPath (S := (perturbedSurface hA t).Carrier) he (perturbedPath hA K t),
      hpath _ _ (isPath_markedPath hg _ (hK _ (smoothTransition_mem t))),
      isLowRegular_through (P := h.diagram) (Q := AnalyticBridge.pointed n.diagram hg) hΦ he
        hl hu hgen (isLowRegular_markedPath hg (by norm_num) ENNReal.ofNat_ne_top _
          (hK _ (smoothTransition_mem t)) (hall _ (smoothTransition_mem t)).2.2)⟩
  obtain ⟨hid, hq⟩ := transport_eq_homMk_id (D := h.diagram) 0 f rfl hS hord
    (r := fun t => ⟨A, q t⟩) (fun t₀ => ⟨A, fun t => q (t₀ + t), rfl,
      hcurve _ _ (isContinuousCurve_perturbed hA K hg hK hs hsK t₀)⟩) 0 1
  have hend : ∀ t r, Real.smoothTransition t = r →
      ∀ C : (C : AnalyticDiagram X.orientation) × C.StructurePath, ⟨E r, K r⟩ = C →
        ∃ κ : (c t).Carrier ≃ₜ C.1.Surface,
          (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm) ∧
          C.1.inclusion ∘ κ ∘ (c t).map = B.inclusion ∧ IntertwinesPaths κ (q t).1 C.2 := by
    rintro t _ rfl _ rfl
    exact ⟨Homeomorph.refl _, ⟨mdifferentiable_id, mdifferentiable_id⟩, funext fun p =>
      (congrFun (hA _ (smoothTransition_mem t)).1.2.2.2.1 (Φ p)).trans (congrFun hι p),
      intertwinesPaths_castPath_castPath he _ (K _)⟩
  obtain ⟨κ₀, hκ₀, hι₀, hJ₀⟩ := hend 0 0 (Real.smoothTransition.zero_of_nonpos le_rfl) _ h0
  obtain ⟨κ₁, hκ₁, hι₁, hJ₁⟩ := hend 1 1 (Real.smoothTransition.one_of_one_le le_rfl) _ h1
  obtain ⟨h₀, hq₀⟩ := transport_eq_homMk_id_of_inclusion (f := f) hS hord (r' := ⟨A, q 0⟩) he
    H.holomorphic hκ₀ H.inclusion hι₀ H.path hJ₀
  obtain ⟨h₁, hq₁⟩ := transport_eq_homMk_id_of_inclusion (f := f) hS hord (r := ⟨A, q 1⟩)
    (Fin.equiv_iff_eq.1 ⟨ρ⟩)
    hκ₁ H'.holomorphic hι₁ H'.inclusion hJ₁ H'.path
  refine ⟨h₁.comp (hid.comp h₀), ?_⟩
  rw [← transport_trans (D := h.diagram) 0 f rfl hS hord r ⟨A, q 1⟩ r',
    ← transport_trans (D := h.diagram) 0 f rfl hS hord r ⟨A, q 0⟩ ⟨A, q 1⟩, Iso.trans_hom,
    Iso.trans_hom, hq₀, hq₁]
  exact congrArg (fun φ => (VariableComplex.homMk _ h₀ ≫ φ) ≫ VariableComplex.homMk _ h₁) hq

end Vertices

end FurtherProofs.FloerNaturality
