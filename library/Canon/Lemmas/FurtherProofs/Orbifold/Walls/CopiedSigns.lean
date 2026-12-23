/-
The signs of copies of families of equations on the parts between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CopiedParts

/-!
# The signs of copies

Two four-orbifolds are the same up to a compact set, and families of equations on a part of the one
have copies on the part of the other one.  Sections over both parts correspond.  They are carried
over by isomorphisms of the fibres, which are the same for all parts.  The signs of the linearised
equations correspond, up to one common sign, and so do the numbers of solutions.

## Main definition

* `FurtherProofs.Orbifold.pullImaginary`: one-forms which are carried back.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsReplica.exists_isBundleMap`: the derivative in the
  frames.
* `FurtherProofs.Orbifold.WallPart.IsReplica.exists_areCarried`: **the signs of copies**.
-/

open scoped Manifold Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (Cover lift lift_mem_regular_iff regular)
open InstantonKnot (ImaginaryForm formMap formMap_one_id imaginaryPart imaginaryPart_toForm toForm)
open QuaternionBundle.Ends

/-- One-forms with imaginary values which are carried back by the matrix `D` and the isomorphism `V`
of the fibres. -/
def pullImaginary (D : Matrix (Fin 4) (Fin 4) ℝ) (V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L formMap D (V.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L toForm.toContinuousLinearMap

theorem pullImaginary_one : pullImaginary 1 (.refl ℝ _) = .id ℝ _ := by
  ext1 a
  refine Eq.trans (congrArg imaginaryPart ?_) (imaginaryPart_toForm a)
  exact congrArg (fun L : _ →L[ℝ] _ => L (toForm a)) formMap_one_id

section Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {M' : Type*} [TopologicalSpace M'] [T2Space M']
  [OrbifoldSpace I M'] {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {i : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set M'} {G : T'.Stretch}

/-- The correspondence is a map of bundles.  Its derivative in the frames is one off `K`. -/
theorem QuaternionBundle.IsReplica.exists_isBundleMap (hF : F'.IsReplica F i U K G) :
    ∃ D b, F'.IsBundleMap F i U D b ∧ ∀ x ∈ i.source, x ∉ K → D x = 1 := by
  have h1 := (F'.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive.stretch
    G).symm.trans hF.isIsometry.isPositive
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h1
  obtain ⟨D, b, h2, h3⟩ := QuaternionBundle.exists_isBundleMap h1 hF.map_mul hF.isCovered
  exact ⟨D, b, h2, fun x hx hxK => (h3 (interior Kᶜ) isOpen_interior hF.isIdentification
    (fun x hx => hF.lift_eq (interior_subset hx)) x
      ⟨hx, hF.isCompact.isClosed.isOpen_compl.interior_eq.symm ▸ hxK⟩).1⟩

end Matrix

namespace WallPart

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {M' : Type} [TopologicalSpace M'] [T2Space M'] [MeasurableSpace M']
  [BorelSpace M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'} {r : ℝ}
  {i : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M'} {G : T'.Stretch}
  {κ : Type} [Finite κ] {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {w : ∀ k, Wall F (N k) r}
  {w' : ∀ k, Wall F' (N k) r} {X : WallPart w ε} {X' : WallPart w' ε} {D b}

/-- The derivative of the correspondence of two parts in their frames. -/
private theorem IsReplica.matrix_eq (hX : X'.IsReplica X i K) (hr : 0 ≤ r)
    (hD : F'.IsBundleMap F i U D b) (hD₁ : ∀ x ∈ i.source, x ∉ K → D x = 1)
    {j : OpenPartialHomeomorph X'.part X.part} (hj : ∀ x, (j x : M) = i x)
    (h : X'.bundle.IsEquivalence X.bundle j (fun x => U x) {x | (x : M') ∈ K}) {x : X'.part}
    (hx : lift x ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X'.part))) :
    h.matrix x = D x := by
  by_cases hxK : (x : M') ∈ K
  swap
  · rw [h.matrix_eq_one hxK, hD₁ x (hX.mem_source x) hxK]
  have h1 (k : κ) : (x : M') ∉ (w' k).core :=
    disjoint_left.1 (hX.isReplica k).disjoint_core hxK
  obtain ⟨l', h2, h3, h4⟩ := X'.isPiece.exists_isIdentification_subtype hr h1
  obtain ⟨l, h5, h6, h7⟩ := X.isPiece.exists_isIdentification_subtype hr (x := j x) fun k hk =>
    h1 k (((hX.isReplica k).mem_core_iff (hX.mem_source x)).1 (hj x ▸ hk))
  obtain ⟨d, _, _, _, hd⟩ := h.isBundleMap.exists_lift (h.mem_source x)
  obtain ⟨e, _, _, _, he⟩ := hD.exists_lift (x := l' x) (h3 x h2 ▸ hX.mem_source x)
  rw [← hd.derivMatrix_eq, ← h3 x h2, ← he.derivMatrix_eq]
  refine (h4.toIsIdentification.derivMatrix_eq h7.toIsIdentification hd.toIsLift he.toIsLift h2 h5
    ?_ hx).symm
  filter_upwards [l'.open_source.mem_nhds h2,
    h.continuous.continuousAt.preimage_mem_nhds (l.open_source.mem_nhds h5)] with z hz hz'
  rw [Function.comp_apply, Function.comp_apply, h3 z hz, h6 _ hz', hj]

variable {O : Set M} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family X.bundle Λ} {P' : Family X'.bundle Λ}

/-- **The signs of copies** correspond, up to one common sign. -/
theorem IsReplica.exists_areCarried (hX : X'.IsReplica X i K) (hF : F'.IsReplica F i U K G)
    (hr : 0 ≤ r) (hO : IsOpen O) (hKO : ∀ x ∈ K, x ∈ X'.part → i x ∈ O)
    (hP : ∀ l, (P.metric l, P.term l) ∈ X.dataOff O)
    (hPP' : ∀ {j : X'.part → X.part}, (∀ x, (j x : M) = i x) →
      ∀ l, P'.IsCopyAt l P l j {x | (x : M) ∉ O} fun x => G.toFun x) (hN : ∀ k, (N k).IsMorse)
    {ρ : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o : ∀ k, (N k).Signs}
    (σ : X.ends.SignSystem X.late ρ d o) (σ' : X'.ends.SignSystem X'.late ρ d o)
    (hP₀ : P.IsOver X.ends X.late) (hP₀' : P'.IsOver X'.ends X'.late)
    (hD : F'.IsBundleMap F i U D b) (hD₁ : ∀ x ∈ i.source, x ∉ K → D x = 1) :
    ∃ e : ℤˣ, (∀ {j : X'.part → X.part}, (∀ x, (j x : M) = i x) → σ'.AreCarried hP₀' σ hP₀ j
        (fun x => pullImaginary (D x) (U x))
        (fun x => pullImaginary (valueTurn (G.toFun x * D x)) (U x)) e) ∧
      ∀ (V : Set Λ) x, σ'.number hP₀' V x = e * σ.number hP₀ V x := by
  obtain ⟨j, G', h, hji, hG', hG, hj⟩ := X'.exists_isEquivalence X hF hX.isReplica hX.mem_source
    hX.mem_target hr
  have hO' : IsOpen {x : X.part | (x : M) ∈ O} := hO.preimage continuous_subtype_val
  have hK (x : X'.part) (hx : (x : M') ∈ K) : (j x : M) ∈ O := (hji x).symm ▸ hKO x hx x.2
  have h1 : (fun x : X'.part => G.toFun x) = G'.toFun := funext fun x => (hG' x).symm
  have hGK (x : X'.part) (hx : x ∉ {x : X'.part | (x : M') ∈ K}) : G'.toFun x = 1 :=
    (hG' x).trans (hF.metric_eq_one hx)
  have hG₁ (x : X'.part) (hx : (x : M') ∈ K) : ∀ᶠ y in 𝓝 (j x), ∀ l, (P.metric l).toFun y = 1 :=
    mem_of_superset (hO'.mem_nhds (hK x hx)) fun y hy l => (hP l).1.2 y (.inr hy)
  have hI := h.isImage_of_isCopyAt hG hGK hG₁ (fun l => h1 ▸ hPP' hji l)
    fun x hx => not_not.2 (hK x hx)
  have h2 (l) := h.turn_eq_of_isCopyAt hGK (fun x hx => (hG₁ x hx).self_of_nhds l)
    (h1 ▸ hPP' hji l)
  obtain ⟨e, h3, h4⟩ := hI.exists_isCarried hj (fun l l' x => (h2 l x).trans (h2 l' x).symm)
    (fun k => (hN k).isRegular) σ σ' hP₀ hP₀'
  refine ⟨e, fun {j'} hj' => ?_, h4⟩
  obtain rfl : j' = j := funext fun x => Subtype.ext ((hj' x).trans (hji x).symm)
  have h5 : ∀ᵐ x ∂X'.frame.volume, h.matrix x = D x := by
    refine X'.frame.ae_volume_iff.2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 X'.frame.volume_cover_compl_regular] with y hy
    exact hX.matrix_eq hr hD hD₁ hji h (lift_mem_regular_iff.2 (not_not.1 hy))
  refine ⟨_, _, ⟨fun s hs => (h.ae_iff (· ∈ s)).2 hs, fun u => ?_, fun f => ?_⟩, h3⟩
  · filter_upwards [hI.jetValue_jets P.continuous_metric P'.continuous_metric u, h5] with x h6 h7
    exact h6.trans (congrArg (fun D => pullImaginary D (U x) _) h7)
  · filter_upwards [hI.coeFn_values P.continuous_metric P'.continuous_metric 0 f, h5] with x h6 h7
    refine h6.trans (congrArg (fun D => pullImaginary (valueTurn D) (U x) _) ((h2 0 x).trans ?_))
    rw [h7, hG']

end WallPart

end FurtherProofs.Orbifold
