/-
The diagrams of the three manifolds of the twisted surgery triangle with analytic data.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingKnot
import Canon.Lemmas.KnotFloer.SurgeryFormula.AnalyticOfData
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SystemTransport
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.TwistedQuadruple

/-!
# The diagrams of a twisted system

On the surface of a twisted system the lower circles with the first family, with the second family
and with the cores are diagrams of the surgery with coefficient `n / q`, of the one with
`(n + q m) / q` and of the manifold itself, about any basepoint off the four families.  The first
two are admissible when their coefficients do not vanish and the knot lies in a simply connected
manifold.  With analytic data on a complex structure that is generic for the crossings, which can
always be chosen, the first is then an admissible diagram with analytic data of the surgery.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.isDiagramOf_first`, `isDiagramOf_second`,
  `isDiagramOf_cores`.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isAdmissible_first`, `isAdmissible_second`.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_generic`: the complex structure.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_surgeryDiagram`: the diagram with data.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace KnotFloer.SurgeryFormula

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φT : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ}
  {ε b c η φ : ℝ} {γ δ : Circle → S}
  (D : IsTwistedSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (h : SurfaceCollar oY T φT oX C) (hφ : IsTunnelCharts T.closedTube φT)
  (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φT))
  (hoS : ∀ x, oS.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
  (hΦ : oS.Preserves oX Φ) {p : S}
  (hp : ∀ i, p ∉ circleSet (IsTwistedSystem.families F φ γ δ i))
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

namespace IsTwistedSystem

include h hφ hH hoS hΦ

/-- **The first diagram** is one of the surgery with coefficient `n / q`. -/
theorem isDiagramOf_first
    (hM : IsOrientedDehnSurgery oY T (fun _ => n) (fun _ => (q : ℤ)) oM) :
    ((D.quadruple p hp).pair 0 1 (by decide)).IsDiagramOf oM :=
  let ⟨H₁, H₂, j, hd⟩ := D.first.exists_complexDiagram h hφ hH hoS hΦ hM
    (shiftHeight_spec φ).1.continuous (shiftHeight_spec φ).2.1 D.isSmoothEmbedding_first
    D.isCurveFamily_first D.preconnected D.crosses_lower_first (p := p)
    fun hm => hm.elim (hp 0) (hp 1)
  ⟨H₁, H₂, j, hd⟩

/-- **The second diagram** is one of the surgery with coefficient `(n + q m) / q`. -/
theorem isDiagramOf_second
    (hM : IsOrientedDehnSurgery oY T (fun _ => n + q * m) (fun _ => (q : ℤ)) oM) :
    ((D.quadruple p hp).pair 0 2 (by decide)).IsDiagramOf oM := by
  have e := fractionalFamily_eq_update F δ
  obtain ⟨H₁, H₂, j, hd⟩ := D.second.exists_complexDiagram h hφ hH hoS hΦ hM
    translateHeight_spec.1.continuous translateHeight_spec.2.1
    (fun k => e ▸ D.second.curve.isSmoothEmbedding_family k)
    (e ▸ D.second.curve.isCurveFamily D.second.strands D.second.frame D.second.injective
      D.second.gap D.second.slots) (e ▸ D.second.preconnected)
    (e ▸ D.second.curve.crosses_lower_family D.second.strands D.second.frame D.second.injective
      D.second.gap D.second.slots D.second.steep)
    (p := p) (e ▸ fun hm => hm.elim (hp 0) (hp 2))
  rw [← e] at hd
  exact ⟨H₁, H₂, j, hd⟩

variable [CompactSpace Y] [SimplyConnectedSpace Y] (hz : T.IsZeroFramed)

include hz

/-- The first diagram is admissible for `n ≠ 0`. -/
theorem isAdmissible_first (hn : n ≠ 0)
    (hM : IsOrientedDehnSurgery oY T (fun _ => n) (fun _ => (q : ℤ)) oM) :
    ((D.quadruple p hp).pair 0 1 (by decide)).IsAdmissible :=
  (D.isDiagramOf_first h hφ hH hoS hΦ hp hM).isAdmissible_of_isRationalHomologySphere rfl
    (hM.isRationalHomologySphere hz hn)

/-- The second diagram is admissible. -/
theorem isAdmissible_second
    (hM : IsOrientedDehnSurgery oY T (fun _ => n + q * m) (fun _ => (q : ℤ)) oM) :
    ((D.quadruple p hp).pair 0 2 (by decide)).IsAdmissible := by
  refine (D.isDiagramOf_second h hφ hH hoS hΦ hp hM).isAdmissible_of_isRationalHomologySphere rfl
    (hM.isRationalHomologySphere hz fun e => ?_)
  have := abs_lt.1 D.slope_lt
  omega

/-- **The diagram of the surgery with analytic data.**  Analytic data of the first diagram and a
complex structure without spheres through its generators make it an admissible diagram with
analytic data of the surgery with coefficient `n / q ≠ 0`. -/
theorem exists_surgeryDiagram (hn : n ≠ 0)
    (hM : IsOrientedDehnSurgery oY T (fun _ => n) (fun _ => (q : ℤ)) oM)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ shiftedFamily F φ γ) → ∀ z, u z = u 0)
    (A : AnalyticData ((D.quadruple p hp).pair 0 1 (by decide))) :
    ∃ (H₁ H₂ : Set M) (j : S → M)
      (hc : IsComplexHeegaardDiagram oM (t + 1) 1 H₁ H₂
        (fun i : Fin (t + 1 + 1 - 1) => j ∘ F.lower i)
        (fun i : Fin (t + 1 + 1 - 1) => j ∘ shiftedFamily F φ γ i) (fun _ => j p) j),
      (analyticDiagramOfData (w := p) hc hs A.exists_isNearlySymmetric A.meetsEveryRegion
        (A.w_mem (0 : Fin 1)) A.disjoint_closure).IsAdmissible := by
  obtain ⟨H₁, H₂, j, hc⟩ := D.isDiagramOf_first h hφ hH hoS hΦ hp hM
  refine ⟨H₁, H₂, j, hc, (isAdmissible_analyticDiagramOfData_iff ..).2 ?_⟩
  have e : ({p} : Set S) = range (fun _ : Fin 1 => p) := range_const.symm
  rw [e]
  exact D.isAdmissible_first h hφ hH hoS hΦ hp hz hn hM

end IsTwistedSystem

/-- **The cores present the manifold itself** about any basepoint off them and the lower circles:
the third diagram of a twisted system on the three-sphere. -/
theorem IsTwistedSystem.isDiagramOf_cores
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {φT : Fin t → E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {C : X × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (D : IsTwistedSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (h : SurfaceCollar (Manifold.sphereOrientation 3) T φT oX C)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hφ : IsTunnelCharts T.closedTube φT)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φT))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {p : S}
    (hp : ∀ i, p ∉ circleSet (IsTwistedSystem.families F φ γ δ i)) :
    ((D.quadruple p hp).pair 0 3 (by decide)).IsDiagramOf (Manifold.sphereOrientation 3) := by
  have hd := (D.first.frame.isSmoothDiagram_core h ho hφ hH (p := p)
    fun hm => hm.elim (hp 0) (hp 3)).isComplexHeegaardDiagram hoS hΦ
  rw [show level C ∘ ![Φ p] = fun _ : Fin 1 => level C (Φ p) from
    funext fun i => by rw [Subsingleton.elim i 0]; rfl] at hd
  exact ⟨tunnelExterior T φT, tunnelBody T φT,
    (level (IsSmoothDiagram.pullCollar (S := S) Φ C) :
      S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), hd⟩

omit [CompactSpace X] [Nonempty S] in
/-- **A generic complex structure for a twisted system.**  On a surface diffeomorphic over the
collar's, with positive Jacobian, the system is one on which no non-constant holomorphic sphere
passes through a generator of two of the families. -/
theorem IsTwistedSystem.exists_generic {oY : Manifold.Orientation (𝓡 3) Y}
    (D : IsTwistedSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (h : SurfaceCollar oY T φT oX C) (hX : _root_.Surface.IsOfType X (t + 1) 0 0)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) :
    ∃ (S₁ : Type) (_ : TopologicalSpace S₁) (_ : ChartedSpace ℂ S₁) (_ : RiemannSurface S₁)
      (_ : Nonempty S₁) (o₁ : Manifold.Orientation 𝓘(ℝ, ℂ) S₁)
      (Φ₁ : S₁ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₁)
      (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det),
      (∀ x, o₁.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      o₁.Preserves oX Φ₁ ∧ (∀ x, Φ₁ (e x) = Φ x) ∧
      IsTwistedSystem T φT (level C ∘ Φ₁) (F.transport e hpos) a₀ δ₀ σ q n m a ε b c η φ
        (e ∘ γ) (e ∘ δ) ∧
      (∀ i, IsTwistedSystem.families (F.transport e hpos) φ (e ∘ γ) (e ∘ δ) i =
        fun k => e ∘ IsTwistedSystem.families F φ γ δ i k) ∧
      ∀ i j : Fin 4, i ≠ j → ∀ u v : ℂ → SymmetricProductSpace S₁ (t + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ IsTwistedSystem.families (F.transport e hpos) φ (e ∘ γ) (e ∘ δ) i) ∩
            torus (range ∘ IsTwistedSystem.families (F.transport e hpos) φ (e ∘ γ) (e ∘ δ) j) →
          ∀ z, u z = u 0 := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  set fam := IsTwistedSystem.families F φ γ δ
  set P : Set S := ⋃ (i) (j), ⋃ (_ : i ≠ j),
    (⋃ k, range (fam i k)) ∩ ⋃ l, range (fam j l) with hPdef
  have hP : P.Finite := finite_iUnion fun i => finite_iUnion fun j => finite_iUnion fun hij =>
    finite_curves_inter (D.isCurveFamily i) (D.isCurveFamily j) (D.crosses i j hij)
  obtain ⟨S₁, _, _, _, _, o₁, Φ₁, e, ho₁, hΦ₁, hpos, hΦe, hgen⟩ :=
    exists_generic_surface (g := t + 1) hX hoS Φ hΦ hP
  have hfam : ∀ i, IsTwistedSystem.families (F.transport e hpos) φ (e ∘ γ) (e ∘ δ) i =
      fun k => e ∘ fam i k := fun i => by
    fin_cases i
    exacts [rfl, shiftedFamily_transport e hpos F φ γ, fractionalFamily_transport e hpos F δ,
      F.core_transport e hpos]
  refine ⟨S₁, ‹_›, ‹_›, ‹_›, ‹_›, o₁, Φ₁, e, hpos, ho₁, hΦ₁, hΦe,
    D.transport (ι' := level C ∘ Φ₁) e hpos (fun x => congrArg (level C) (hΦe x))
      (fun x y hxy => Φ₁.injective (congrArg Prod.fst (h.injective hxy))),
    hfam, fun i j hij => ?_⟩
  rw [hfam i, hfam j]
  refine hgen (fam i) (fam j) (D.isCurveFamily i).disjoint fun k l x hx => ?_
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij,
    mem_iUnion.2 ⟨k, hx.1⟩, mem_iUnion.2 ⟨l, hx.2⟩⟩⟩⟩

end KnotFloer.SurgeryFormula

end
