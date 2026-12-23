/-
Kuperberg's invariant for the exterior algebra of a line is the order of the first homology group.
-/
import Canon.Kuperberg.FramedObject.Witnesses.ExteriorLineDeterminant
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.RealisationHomology
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.Hennings.Proofs.TypedFramedValue

/-!
# The exterior algebra of a line and the first homology group

The exterior algebra of a line is a Hopf algebra of super vector spaces with odd integrals. For it
Kuperberg's rule gives a framed Heegaard diagram the determinant of the intersection matrix of its
circles, up to a sign, and the canonical order of the circles makes this number positive. The
determinant presents the first homology group. So the invariant of every closed connected framed
three-manifold `M` is the order of `H₁(M; ℤ)`, and zero if this group is infinite.

See more: Kuperberg, *Non-involutory Hopf algebras and 3-manifold invariants*, p. 34.

## Main results

* `AdditionalLemmas.Hennings.abs_det_intersectionMatrix`: the determinant of a diagram is the order of
  the first homology group.
* `AdditionalLemmas.Hennings.isDiagramValue_exteriorLine_iff`: the scalar of a diagram.
* `AdditionalLemmas.Hennings.isFramedValue_exteriorLine_iff`: the invariant of a framed three-manifold.
-/

open Kuperberg Manifold3 AdditionalLemmas.SignOrder FurtherProofs.KuperbergFramed
open Supplements.ExteriorDeterminant
open FloerAnalysis hiding intersectionMatrix
open scoped Manifold ContDiff Matrix

namespace AdditionalLemmas.Hennings

section Determinant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g c : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}

/-- **The determinant of a Heegaard diagram is the order of the first homology group**, or zero if
this group is infinite. -/
theorem abs_det_intersectionMatrix (h : HasSmoothCode o H₁ H₂ α β lower upper ε) :
    |(intersectionMatrix lower upper ε).det| = firstHomologyOrder M := by
  obtain ⟨⟨S, _, _, _, ι, hι⟩, a, b, ha, hb, -, -, hc⟩ := h
  obtain ⟨a', b', z, z', ha', hb', rfl, rfl, hab, hA⟩ := exists_isAttachingFamily_pair hc hι ha hb
  have hS := isOfType_of_isSurfaceComplexStructure hι
  have := hS.compactSpace
  have := hS.t2Space
  have : Nonempty S := ⟨z⟩
  obtain ⟨w, hwa, hwb⟩ := ((dense_compl_iUnion_range ha'.isCurveFamily).inter_of_isOpen_left
    (dense_compl_iUnion_range hb'.isCurveFamily) (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (ha'.1 i).isEmbedding.continuous).isClosed).isOpen_compl).nonempty
  have : ConnectedSpace M := hc.1.isHeegaardSplitting.connectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have h1 := FloerTheory.GradingAgreement.natCard_abelianization_eq_natAbs_det (z := w) hc.1
    hι.isEmbedding hι.range_eq ⟨ha'.1, ha'.2.1, ha'.2.2.1, hwa⟩ ⟨hb'.1, hb'.2.1, hb'.2.2.1, hwb⟩ hab
    (fun _ => rfl) (fun _ => rfl) x
  have h2 : firstHomologyOrder M = Nat.card (Abelianization (FundamentalGroup M x)) :=
    (Nat.card_congr (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x).toEquiv).symm.trans
      (Nat.card_congr Additive.toMul)
  have h3 : intersectionMatrix lower upper ε =
      (Matrix.of fun i j => algebraicIntersection (a' i) (b' j)).map (Int.cast : ℤ → ℝ) := by
    ext i j
    rw [intersectionMatrix, Matrix.of_apply, Matrix.map_apply, Matrix.of_apply, ← hA,
      Int.cast_sum]
  have h4 := (Int.castRingHom ℝ).map_det
    (Matrix.of fun i j => algebraicIntersection (a' i) (b' j))
  simp only [Int.coe_castRingHom, RingHom.mapMatrix_apply] at h4
  rw [h2, h1, h3, ← h4, Nat.cast_natAbs, Int.cast_abs]

/-- If the determinant of a diagram is negative, the order of its circles is not canonical. -/
theorem not_isSignOrdered_of_det_neg (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (hs : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (hd : (intersectionMatrix lower upper ε).det < 0) : ¬IsSignOrdered o H₁ H₂ α β := by
  rw [isSignOrdered_iff_isPositivePair h hs, hs.isPositivePair_iff]
  obtain ⟨N, hN, e⟩ := hs.exists_matchesKernels
  rw [e]
  rintro ⟨K, U, V, hUV, hK, hdet⟩
  have hK0 : ∀ i, i ∉ K := fun i hi => by
    have h1 : U i ᵥ* intersectionMatrix lower upper ε = 0 := hN.vecMul_fst _ (hK i hi)
    rw [Matrix.det_eq_zero_of_row_eq_zero i
      (congrFun (Matrix.eq_zero_of_vecMul_eq_zero hd.ne h1))] at hUV
    simp at hUV
  rw [det_toSquareBlockProp_of_forall _ hK0, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose] at hdet
  nlinarith

end Determinant

section Value

attribute [local instance] ExteriorPlane.symmetric ExteriorLine.hopfObj

open CategoryTheory MonoidalCategory TensorCat ExteriorPlane in
/-- The endomorphisms of the unit of the super vector spaces are the scalars. -/
theorem bijective_smul_id : Function.Bijective fun a : ℚ => a • 𝟙 (𝟙_ (Super ℚ)) := by
  have h : ∀ (a : ℚ) i j, VecG.mat (a • 𝟙 (𝟙_ (Super ℚ))) i j = a := fun a i j => by
    obtain rfl : i = j := rfl
    rw [VecG.mat_smul, Matrix.smul_apply, intMono_id (𝟙_ (Super ℚ))]
    simp
  refine ⟨fun a b hab => ?_, fun f =>
    ⟨VecG.mat f PUnit.unit PUnit.unit, VecG.hom_ext fun i j => h _ i j⟩⟩
  rw [← h a PUnit.unit PUnit.unit, ← h b PUnit.unit PUnit.unit]
  exact congrArg (VecG.mat · _ _) hab

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {g c : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {lower upper : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ}

/-- The scalar of a framed diagram whose circles turn like smooth ones. -/
theorem isDiagramValue_iff_of_hasSmoothCode [CompactSpace M]
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hs : HasSmoothCode o H₁ H₂ α β (fun i => (lower i).2) (fun i => (upper i).2)
      fun x => (n x + 1).negOnePow) (z : ℚ) :
    Integrals.IsDiagramValue ExteriorLine.oddSystem ℚ o F H₁ H₂ α β z ↔
      z = firstHomologyOrder M := by
  rw [isDiagramValue_oddSystem_iff_abs h
    (not_isSignOrdered_of_det_neg (isHeegaardCode_negOnePow h) hs), abs_det_intersectionMatrix hs]
  exact_mod_cast Iff.rfl

/-- **The exterior algebra of a line and a framed diagram.** If the circles of a framed Heegaard
diagram of `M` are smooth, Kuperberg's rule gives it one scalar: the order of the first homology
group of `M`, or zero if this group is infinite. -/
theorem isDiagramValue_exteriorLine_iff [CompactSpace M]
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i))
    (hβ : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) (z : ℚ) :
    Integrals.IsDiagramValue ExteriorLine.oddSystem ℚ o F H₁ H₂ α β z ↔
      z = firstHomologyOrder M := by
  refine isDiagramValue_iff_of_hasSmoothCode h ⟨?_, α, β, hα, hβ, fun i => .refl _ _,
    fun j => .refl _ _, isHeegaardCode_negOnePow h⟩ z
  obtain ⟨-, hD, f, hf, rfl, rfl, hreg, -⟩ := h
  obtain ⟨S, _, _, _, -, ι, hι⟩ := exists_isSurfaceComplexStructure o hf (fun p hp h0 => by
    obtain ⟨i, hi⟩ := hreg p hp
    rw [frameGradient, h0] at hi
    exact hi rfl) hD.isHeegaardSplitting
  exact ⟨S, inferInstance, inferInstance, inferInstance, ι, hι⟩

/-- The scalar of a diagram which presents its framing. -/
theorem eq_of_isDiagramValue {χ : EuclideanSpace ℝ (Fin 3) → M} {z : ℚ}
    (hz : Integrals.IsDiagramValue ExteriorLine.oddSystem ℚ o F H₁ H₂ α β z)
    (hp : IsPresentedFraming.IsPresentedIn o F H₁ H₂ α β χ) : z = firstHomologyOrder M := by
  classical
  have := hz.1
  obtain ⟨h, θl, ϑl, ψl, θu, ϑu, ψu, hc, -, ⟨_, _, _, n, _, hcode, hread⟩, χ', hχ', hmem⟩ :=
    exists_isCombed_of_isDiagramValue hz
  obtain rfl := hc.eq_lower
  obtain rfl := hc.eq_upper
  refine (isDiagramValue_iff_of_hasSmoothCode hcode ?_ z).1 hz
  have hn : (fun x => (n x + 1).negOnePow) = fun x => paritySign (n x) := funext fun x => by
    rw [paritySign]
    split_ifs with hx
    · rw [Int.negOnePow_odd _ hx.add_one]
    · rw [Int.negOnePow_even _ (Int.not_even_iff_odd.1 hx).add_one]
  exact hn ▸ hasSmoothCode_of_isReading (isLooselyPresented_of_isPresentedIn hc hχ' hmem hp) hc
    hread

/-- **Kuperberg's invariant for the exterior algebra of a line.** Every framing of a closed
connected oriented three-manifold `M` has exactly one value: the order of the first homology group
of `M`, or zero if this group is infinite. -/
theorem isFramedValue_exteriorLine_iff {B : Type} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [ConnectedSpace M] {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} (hF : Manifold.IsFraming o F)
    (z : ℚ) : ExteriorLine.oddSystem.IsFramedValue ℚ o F z ↔ z = firstHomologyOrder M := by
  have key : ∀ z, ExteriorLine.oddSystem.IsFramedValue ℚ o F z → z = firstHomologyOrder M := by
    intro z hz
    obtain ⟨Y, _, _, _, _, _, o', Φ, hΦ⟩ := Skein.OtherBridge.exists_euclidean_model (I := I)
      (M := M) (by simp) o
    have : ConnectedSpace Y := Φ.surjective.connectedSpace Φ.continuous
    obtain ⟨G, hG⟩ := Manifold.exists_frame_map_diffeomorph Φ F
    obtain ⟨F', -, g, H₁, H₂, α, β, -, ⟨-, -, -, χ, -, hχ, -⟩, hz'⟩ :=
      (isFramedValue_iff_of_diffeomorph Φ hΦ hG (.refl (hF.map_diffeomorph Φ hΦ hG))).1 hz
    rw [eq_of_isDiagramValue hz' hχ]
    exact congrArg Nat.cast (Nat.card_congr (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift ℤ))).mapIso
        (TopCat.isoOfHomeo Φ.toHomeomorph)).toLinearEquiv.toEquiv).symm
  refine ⟨key z, ?_⟩
  rintro rfl
  obtain ⟨z, hz, -⟩ := existsUnique_isFramedValue bijective_smul_id ExteriorLine.oddSystem hF
  exact key z hz ▸ hz

end Value

end AdditionalLemmas.Hennings
