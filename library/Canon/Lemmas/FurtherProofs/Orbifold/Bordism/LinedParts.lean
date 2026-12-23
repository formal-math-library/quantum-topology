/-
Copies of closed bordisms with a line as parts of four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Lined
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Window

/-!
# Copies of bordisms with a line

The bundle of a closed bordism may be given by a line on a manifold which contains it.  If this
manifold with the bundle of the line is an open part of a four-orbifold, then each copy of the
bordism over orbifolds is a part of the four-orbifold.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_of_isLineBy`: bundles of one line.
* `FurtherProofs.Orbifold.Bordism.exists_isPart_of_isLined`: bordisms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I X'] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H M'] [IsManifold I ∞ M'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I X' n}
  {S : InstantonKnot.MetricFrame I M n} {S' : InstantonKnot.MetricFrame I M' n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {G : InstantonKnot.QuaternionBundle S}
  {G' : InstantonKnot.QuaternionBundle S'} {m : ℕ} {P : M → Matrix (Fin m) (Fin m) ℂ}
  {P' : M' → Matrix (Fin m) (Fin m) ℂ} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U' : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {e : M → X} {e' : M' → X'}

/-- **Bundles of one line** over open parts of two orbifolds are isomorphic. -/
theorem QuaternionBundle.exists_isCovered_of_isLineBy [Nonempty M]
    (hF : F.IsWindow G.toMetricBundle e) (hF' : F'.IsWindow G'.toMetricBundle e')
    (hr : (proj : Cover I X → X) ⁻¹' range e ⊆ regular)
    (hr' : (proj : Cover I X' → X') ⁻¹' range e' ⊆ regular) (hG : G.IsLineBy P U)
    (hG' : G'.IsLineBy P' U') {j : OpenPartialHomeomorph M M'} (hj : S.IsPositive S' j)
    (hP : ∀ x ∈ j.source, P' (j x) = P x) :
    ∃ (J : OpenPartialHomeomorph X X') (W : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), J.source = e '' j.source ∧
      (∀ x ∈ j.source, J (e x) = e' (j x) ∧ W (e x) = (U x).symm.trans (U' (j x))) ∧
      T.IsPositive T' J ∧ (∀ x p q, W x (p * q) = W x p * W x q) ∧
        F.IsCovered F'.toMetricBundle J W := by
  have : Nonempty M' := ⟨j (Classical.arbitrary M)⟩
  let a := hF.isOpenEmbedding.toOpenPartialHomeomorph e
  let a' := hF'.isOpenEmbedding.toOpenPartialHomeomorph e'
  have ha (x : M) : a.symm (e x) = x := a.left_inv (mem_univ x)
  let J : OpenPartialHomeomorph X X' := (a.symm.trans j).trans a'
  let W : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := fun y => (U (a.symm y)).symm.trans (U' (j (a.symm y)))
  have hJ (x : M) : J (e x) = e' (j x) := congrArg (fun z => e' (j z)) (ha x)
  have hW (x : M) : W (e x) = (U x).symm.trans (U' (j x)) := by simp only [W, ha]
  have hJs : J.source = e '' j.source := by
    ext y
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨a.symm y, h2, a.right_inv h1⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨a.map_source (mem_univ x), ?_⟩, mem_univ _⟩
      rw [mem_preimage]
      exact (ha x).symm ▸ hx
  -- lifts
  have key (x) (hx : x ∈ j.source) : ∃ d, OrbifoldSpace.IsLift J (e x) d ∧
      T.cover.IsPositive T'.cover d ∧ F.IsCoveredLift F'.toMetricBundle J W (e x) d
        fun y => W (proj y) := by
    obtain ⟨s, h1, h2, h3, h4⟩ := hF.exists_sheet (proj_lift (e x))
    obtain ⟨s', h1', h2', h3', h4'⟩ := hF'.exists_sheet (proj_lift (e' (j x)))
    have h5 := h4.isPositive.symm.trans (hj.trans h4'.isPositive)
    have h6 := (h4.isCovered.symm h4.isPositive.symm.contMDiffOn).trans
      ((hG.isCovered hG' hj.contMDiffOn fun x hx => (hP x hx).symm).trans h4'.isCovered
        hj.contMDiffOn) h4.isPositive.symm.contMDiffOn
    let d := s.symm.trans (j.trans s')
    have h7 (y) (hy : y ∈ d.source) : proj y = e (s.symm y) := by
      rw [← h3 _ (s.map_target hy.1), s.right_inv hy.1]
    have h8 (y) (hy : y ∈ d.source) : proj (d y) = e' (j (s.symm y)) := h3' _ hy.2.2
    have h9 : s.symm (s x) ∈ (j.trans s').source := by
      rw [s.left_inv h1]
      exact ⟨hx, h1'⟩
    have h10 : OrbifoldSpace.IsLift J (e x) d := by
      refine ⟨h5.contMDiffOn, h5.contMDiffOn_symm, h2 ▸ ⟨s.map_source h1, h9⟩, ?_,
        fun {y} hy => ?_, fun {y} hy => ?_, fun {y} hy => iff_of_true (hr' ?_) (hr ?_)⟩
      · rw [← h2, hJ, ← h2']
        exact congrArg (fun z => s' (j z)) (s.left_inv h1)
      · exact hJs ▸ h7 y hy ▸ mem_image_of_mem e hy.2.1
      · rw [h7 y hy, h8 y hy, hJ]
      · exact ⟨_, (h8 y hy).symm⟩
      · exact ⟨_, (h7 y hy).symm⟩
    exact ⟨d, h10, h5, h10, h6.congr fun y hy => (congrArg W (h7 y hy)).trans (hW _),
      fun _ _ => rfl⟩
  refine ⟨J, W, hJs, fun x _ => ⟨hJ x, hW x⟩, fun y hy => ?_, fun y p q => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hJs ▸ hy
    exact (key x hx).imp fun d hd => ⟨hd.1, hd.2.1⟩
  · obtain ⟨p, rfl⟩ := (U (a.symm y)).surjective p
    obtain ⟨q, rfl⟩ := (U (a.symm y)).surjective q
    simp only [W, ← hG.map_mul, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, hG'.map_mul]
  · obtain ⟨x, hx, rfl⟩ := hJs ▸ hy
    exact (key x hx).imp fun d hd => ⟨_, hd.2.2⟩

end Bundle

variable {ι κ : Type} {A : ι → InstantonKnot.FloerSlice} {A' : κ → InstantonKnot.FloerSlice}
  {X₀ : InstantonKnot.Bordism A A'} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}
  {φ : ∀ i, (A i).Space ≃ₜ (N i).Space} {φ' : ∀ k, (A' k).Space ≃ₜ (N' k).Space}
  {Φ : X₀.Space ≃ₜ X.Space} {M₀ : Type} [TopologicalSpace M₀]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M₀]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M₀]
  {T₀ T₁ : InstantonKnot.MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₀ 4}
  {G : InstantonKnot.QuaternionBundle T₁} {P : M₀ → Matrix (Fin 2) (Fin 2) ℂ}
  {W : M₀ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {V : Set M₀} {e : ∀ i, ℝ × (A i).Space → M₀}
  {e' : ∀ k, ℝ × (A' k).Space → M₀} {a R} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {b : M₀ → M}

/-- **A copy of a closed bordism with a line** is a part of each four-orbifold which contains this
part of the manifold with the bundle of the line. -/
theorem Bordism.exists_isPart_of_isLined [Nonempty X₀.Space]
    (hΦ : X.bundle.IsWindow X₀.bundle.toMetricBundle Φ)
    (hX : (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space)) = univ)
    (hin : ∀ i p, p.1 < 0 → X.incoming i (p.1, φ i p.2) = Φ (X₀.incoming i p))
    (hout : ∀ k p, 0 < p.1 → X.outgoing k (p.1, φ' k p.2) = Φ (X₀.outgoing k p))
    (h : X₀.IsLined T₀ P V e e' a R) (hT : T₀.IsPositive T₁ (.refl M₀)) (hG : G.IsLineBy P W)
    (hF : F.IsWindow G.toMetricBundle b)
    (hr : (proj : Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) M → M) ⁻¹' range b ⊆ regular) :
    ∃ c S, X.IsPart F (b '' V) (fun i p => b (e i (p.1, (φ i).symm p.2)))
      (fun k p => b (e' k (p.1, (φ' k).symm p.2)))
      (fun i p => ((A i).turn (fun y => P (e i (p.1, y))) ((φ i).symm p.2)).symm.trans
        (W (e i (p.1, (φ i).symm p.2))))
      (fun k p => ((A' k).turn (fun y => P (e' k (p.1, y))) ((φ' k).symm p.2)).symm.trans
        (W (e' k (p.1, (φ' k).symm p.2)))) c S := by
  have h1 := h.isPositive.trans hT
  rw [OpenPartialHomeomorph.trans_refl] at h1
  obtain ⟨J, S, hJs, hJ, h2, h3, h4⟩ := QuaternionBundle.exists_isCovered_of_isLineBy hΦ hF
    (hX ▸ subset_univ _) hr h.isLineBy hG h1 fun _ _ => rfl
  have h5 (x : X₀.Space) := hJ x (h.source_eq ▸ mem_univ x)
  have hji (i) (p : ℝ × (N i).Space) (hp : p.1 < -1) :
      X.incoming i p = Φ (X₀.incoming i (p.1, (φ i).symm p.2)) := by
    rw [← hin i _ (by linarith), (φ i).apply_symm_apply]
    rfl
  have hjk (k) (p : ℝ × (N' k).Space) (hp : 1 < p.1) :
      X.outgoing k p = Φ (X₀.outgoing k (p.1, (φ' k).symm p.2)) := by
    rw [← hout k _ (by linarith), (φ' k).apply_symm_apply]
    rfl
  refine ⟨J, S, ?_, ?_, h2, h3, h4, fun i p hp => ?_, fun k p hp => ?_, fun i z _ hz => ?_,
    fun k z _ hz => ?_⟩
  · rw [hJs, h.source_eq, image_univ, Φ.range_coe]
  · rw [← J.image_source_eq_target, hJs, image_image, ← h.target_eq, ← a.image_source_eq_target,
      image_image]
    exact image_congr fun x _ => (h5 x).1
  · rw [hji i p hp, (h5 _).1, h.incoming i _ hp]
  · rw [hjk k p hp, (h5 _).1, h.outgoing k _ hp]
  · refine (congrArg S (hji i _ hz)).trans ?_
    rw [(h5 _).2, h.incoming i (_, _) hz, h.turn_incoming i (_, _) hz]
  · refine (congrArg S (hjk k _ hz)).trans ?_
    rw [(h5 _).2, h.outgoing k (_, _) hz, h.turn_outgoing k (_, _) hz]

end FurtherProofs.Orbifold
