/-
The official maps between two vertices of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.CubeOfPairs
import Canon.Lemmas.FurtherProofs.SingularCube.EdgeNumbers
import Canon.Lemmas.FurtherProofs.SingularCube.OfMatrices
import Canon.Lemmas.FurtherProofs.SingularCube.PairNumbers
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyMap
import Canon.Lemmas.FurtherProofs.SingularSigns.OfficialSigns

/-!
# The official maps between two vertices

The official map between two vertices of a cube of resolutions counts isolated solutions over the
family of cobordisms between them, with signs. We compare it with the numbers of solutions of the
equations on a part of the orbifold of all changes.

## Main result

* `FurtherProofs.SingularCube.pairMap_apply`: the official map and these numbers.
-/

open Set SingularInstanton TranslationFamily Manifold
open scoped Quaternion Manifold
open Metric (sphere)
open FurtherProofs.InstantonKnot (lineSign frameSign)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {v u : P.Crossing → Fin 2} {K₁ K₀ : FloerSlice} {S₁ : VertexSlice X K₁ v}
  {S₀ : VertexSlice X K₀ u} {h : u < v} {f : PairFunctions P.numCrossings}
  {χ : P.Crossing → ℍ[ℝ] → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit)}
  {Q : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  {D₁ : S₁.datum.NormalSigns} {D₀ : S₀.datum.NormalSigns}
  {σ : ∀ x, Q.Signs (W.withLimits x)} {cls₁ : Form → K₁.Generator} {cls₀ : Form → K₀.Generator}
  {σ₀₁ σ₀₀ : Border PairPath PairPath → ℤ} {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ}
  {e₁ : FloerChain (X.aux v) (X.field v) ≃+ K₁.Chain}
  {e₀ : FloerChain (X.aux u) (X.field u) ≃+ K₀.Chain}

/-- Multiples of a matrix. -/
private theorem ofMatrix_mul {G G' : Type*} [Finite G'] (c : ℤ) (K : G → G' → ℤ) (x : G →₀ ℤ) :
    ofMatrix (fun s t => c * K s t) x = c • ofMatrix K x := by
  have := Fintype.ofFinite G'
  ext z
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, smul_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
  | single a b =>
    simp [ofMatrix]
    ring

/-- A base framing is a framing. -/
private theorem isFraming_base (X : ResolutionCubeData P o) (v : P.Crossing → Fin 2) :
    (cylinderData (X.ball v).arcLink.complement (X.aux v).metric).IsFraming (endOperator
      (X.ball v).arcLink.complement (X.aux v).metric (X.aux v).perturbation
      (unitField (X.aux v).metric (X.field v).toFun) (X.aux v).basepoint) (X.base v) := by
  obtain ⟨o, ⟨⟨b, -, rfl⟩, -⟩, hb, -⟩ := X.base_isFraming v
  exact hb

/-- The sign of the framing of the base point of a vertex. -/
theorem VertexSlice.HasFramedChains.isUnit_base
    (h : S₁.HasFramedChains e₁ D₁ cls₁ σ₀₁ σ₁) : IsUnit (σ₀₁ (X.base v)) :=
  h.isCarriedComplexOf.isOriented.isUnit_base (isFraming_base X v)

/-- **The official map between two vertices** is given by the numbers of solutions. -/
theorem pairMap_apply
    (hψ : IsPartition (pieceBall X) (differing v u) (completion (differing v u) χ))
    (hf : IsFamilyBetween (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u (f v u)) (movedModel X h (completion (differing v u) χ)) (X.aux v) (X.aux u))
    (hfe : (differing v u).card = 1 → ∀ t, ∀ B ∈ sliceConnections
      (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) X.model v u 0 t,
        pairTerms X v u (f v u) 0 t B = (X.cobordism v u h.le).perturbation t B)
    (hm : ∀ τ : parameterSpace (differing v u),
      ∃ m : PairMember S₁ S₀ h (f v u) χ (completion (differing v u) χ) W Q τ,
        m.IsOrientedBy D₁ D₀ σ)
    (hQ : ∀ x, (Q.problem fun _ _ => ()).IsCounted {z | z.2 ∈ W.withLimits x}
      fun z => (σ x).sgn z ((Q.problem fun _ _ => ()).linearization z))
    (hD₁ : D₁.Gives (fun s => K₁.degree (S₁.classes s)) S₁.signs)
    (hD₀ : D₀.Gives (fun s => K₀.degree (S₀.classes s)) S₀.signs)
    (h₁ : S₁.HasFramedChains e₁ D₁ cls₁ σ₀₁ σ₁) (h₀ : S₀.HasFramedChains e₀ D₀ cls₀ σ₀₀ σ₀)
    {d : ℕ} (hd : d + 1 = (differing v u).card) (x : FloerChain (X.aux v) (X.field v)) :
    e₀ (pairMap X f χ v u h x) = ((-lineSign) ^ d * (σ₀₁ (X.base v) * σ₀₀ (X.base u)) *
      (quotientSign d * (-1) ^ (d * (d - 1) / 2)) * frameSign (timesBasis h) : ℤ) •
        ofMatrix (fun s t => (Q.problem fun _ _ => ()).number
          {z | z.2 ∈ W.withLimits (limits (fun _ => s) fun _ => t)}
            (σ (limits (fun _ => s) fun _ => t)).sgn) (e₁ x) := by
  have t₁ := AuxData.tame_eq (X.isTame v)
  have t₀ := AuxData.tame_eq (X.isTame u)
  by_cases h1 : (differing v u).card = 1
  · obtain rfl : d = 0 := by omega
    obtain ⟨m, hm⟩ := hm 0
    obtain ⟨ε, hε⟩ := exists_hasSolutionSigns_pair h1 hm (hfe h1) hQ hD₁ hD₀
      h₁.isCarriedComplexOf.cls_eq h₀.isCarriedComplexOf.cls_eq h₁.isFramedBy h₀.isFramedBy
    have k₁ := h₁.isCarriedComplexOf.isOriented
    have k₀ := h₀.isCarriedComplexOf.isOriented
    obtain ⟨ρ, hρ⟩ := (X.cobordism v u h.le).exists_hasBaseSigns_of_isTame
      (X.cobordism_isTame v u h.le).1 (X.cobordism_isTame v u h.le).2 (X.isTame v) (X.isTame u)
      (X.complex v u h.le) (X.complex_isOrthogonal v u h.le).isOrthogonalPart
      ⟨k₁.isUnit_base, k₁.hasRelSign_base⟩ ⟨k₀.isUnit_base, k₀.hasRelSign_base⟩
    have h2 : pairMap X f χ v u h x = _ := DFunLike.congr_fun (if_pos h1) x
    refine (congrArg e₀ h2).trans ((hε.cobordismChainMap_apply hρ k₁ k₀ h₁.apply_single
      h₀.apply_single (X.isTame v) (X.isTame u) _ _ _ _ x).trans
        ((congrArg _ (ofMatrix_mul _ _ _)).trans ?_))
    simp [smul_smul, quotientSign]
  · obtain ⟨ε, hε⟩ := exists_hasFamilySigns_pair hψ hf hm hQ hD₁ hD₀
      h₁.isCarriedComplexOf.cls_eq h₀.isCarriedComplexOf.cls_eq h₁.isFramedBy h₀.isFramedBy hd
    have h2 := HasFamilySigns.chainMap_apply (a₁ := X.aux v) (a₀ := X.aux u) (J₁ := X.field v)
      (J₀ := X.field u) (by rw [t₁, t₀]; exact hε)
      (by rw [t₁]; exact h₁.isCarriedComplexOf.isOriented)
      (by rw [t₀]; exact h₀.isCarriedComplexOf.isOriented) (e₁ := e₁) (e₀ := e₀)
      h₁.apply_single h₀.apply_single (τ₁ := X.base v) (τ₀ := X.base u)
      (by rw [t₁]; exact isFraming_base X v) (by rw [t₀]; exact isFraming_base X u) x
    have h3 : pairMap X f χ v u h x = _ := DFunLike.congr_fun ((if_neg h1).trans
      (chainMap_congr (movedModel_completion h χ) _ _).symm) x
    rw [h3, h2]
    refine (congrArg _ (ofMatrix_mul _ _ _)).trans ?_
    rw [smul_smul]
    congr 1
    ring

end FurtherProofs.SingularCube
