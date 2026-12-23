/-
Vectors of 3-manifolds are independent where the values of the 3-sphere are not unique.
-/
import Canon.Lemmas.Bordism.GluingRegroup
import Canon.Lemmas.Checks.PointStateSpace.DisjointUnion
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SphereValue
import Canon.Lemmas.LinkPoly.BracketLoopOne
import Canon.Lemmas.WRT.PairDiagramExamples
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing
import Canon.Lemmas.WRT.SphereLinkPairValue
import Canon.WRT.BandedPoints

/-!
# Independent vectors

The space `V_p` of a surface divides by the combinations of 3-manifolds that vanish for every choice
of values on the gluings with a test manifold.  If the 3-sphere has two values, as it may outside
the roots of unity of the theory, then a test manifold with an extra sphere gives each 3-manifold a
coordinate of its own.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_coordinate`: the coordinate of a 3-manifold with two values.
* `FurtherTheorems.GraphLikeBasis.exists_coordinate_sphere`: those of the links in a piece of the
  3-sphere, at `p = 4` and `A = exp (π i / 3)`.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace Function Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- **Coordinates.**  If a 3-manifold without turnbacks has two values on its gluings with one test
manifold, then some functional sends its vector to one and those of all others to zero. -/
theorem exists_coordinate {p : ℕ} {A : ℂˣ} {S E' : ExtendedSurface}
    [hE : IsEmpty E'.surface.carrier] {P : BandedPoints S} {N : ExtendedBordismB S E'}
    {K : Set N.toBordismB.carrier} (hK : P.IsTangle N.toBordismB.inCollar K) {F : PointFilling P}
    (hF : ¬ F.HasTurnback) {x y : ℂ} (hxy : x ≠ y) (hx : F.IsGluedValue p A N K x)
    (hy : F.IsGluedValue p A N K y) :
    ∃ φ : PointStateSpace p A P →ₗ[ℂ] ℂ, φ (mk p A F) = 1 ∧ ∀ G, G ≠ F → φ (mk p A G) = 0 := by
  classical
  let f : PointFilling P → ℂ := fun G => if h : ∃ w, G.IsGluedValue p A N K w then h.choose else 0
  have hf : ∀ v, F.IsGluedValue p A N K v → ∀ G, G.IsGluedValue p A N K (update f F v G) ∨
      ((¬ ∃ w, G.IsGluedValue p A N K w) ∧ update f F v G = 0) := fun v hv G => by
    rcases eq_or_ne G F with rfl | hG
    · exact Or.inl (by rwa [update_self])
    rw [update_of_ne hG]
    by_cases h : ∃ w, G.IsGluedValue p A N K w
    · exact Or.inl (by simpa only [f, dif_pos h] using h.choose_spec)
    · exact Or.inr ⟨h, dif_neg h⟩
  let ℓ : ℂ → (PointFilling P →₀ ℂ) →ₗ[ℂ] ℂ := fun v => Finsupp.linearCombination ℂ (update f F v)
  have hℓ : ∀ v G, ℓ v (Finsupp.single G 1) = update f F v G := fun v G =>
    (Finsupp.linearCombination_single ℂ 1 G).trans (one_smul _ _)
  have hle : pointKernel p A P ⊔ turnbackSpan P ≤ LinearMap.ker (ℓ x - ℓ y) := by
    refine sup_le (fun a ha => ?_) ?_
    · simp only [pointKernel, Submodule.mem_iInf] at ha
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mem_ker.1 (ha ⟨E', hE⟩ N ⟨K, hK⟩
        ⟨_, hf x hx⟩), LinearMap.mem_ker.1 (ha ⟨E', hE⟩ N ⟨K, hK⟩ ⟨_, hf y hy⟩), sub_zero]
    · rw [turnbackSpan, Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨G, hG, rfl⟩
      have hGF : G ≠ F := fun h => hF (h ▸ hG)
      simp [hℓ, hGF]
  let φ : PointStateSpace p A P →ₗ[ℂ] ℂ :=
    (pointKernel p A P ⊔ turnbackSpan P).liftQ (ℓ x - ℓ y) hle
  have hφ : ∀ G, φ (mk p A G) = update f F x G - update f F y G := fun G => by
    rw [← hℓ, ← hℓ]
    rfl
  refine ⟨(x - y)⁻¹ • φ, ?_, fun G hG => ?_⟩
  · rw [LinearMap.smul_apply, hφ, update_self, update_self, smul_eq_mul,
      inv_mul_cancel₀ (sub_ne_zero.2 hxy)]
  · rw [LinearMap.smul_apply, hφ, update_of_ne hG, update_of_ne hG, sub_self, smul_zero]

section Four

variable {A : ℂˣ} (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
include hA

/-- The constants at `p = 4` and `A = exp (π i / 3)`. -/
theorem constants_four : (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) = 1 ∧ twistFactor A 1 = 1 ∧
    (∀ k, twistedColor A (levelColours 4) k = 1) ∧ kappa 4 A = eta 4 A ∧ eta 4 A ^ 2 = 3 / 4 := by
  have h1 : (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
    have hc := congrArg Complex.ofReal Real.cos_pi_div_three
    push_cast at hc
    rw [Units.val_inv_eq_inv_val, hA, ← Complex.exp_neg, mul_div_right_comm, ← neg_mul,
      ← Complex.two_cos, hc, mul_one_div_cancel two_ne_zero]
  have h2 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
  have h3 : (A : ℂ) ^ 3 = -1 := by
    linear_combination (A : ℂ) * ((A : ℂ) + 1) * h1 - ((A : ℂ) + 1) * h2
  have hl : levelColours 4 = {0} := by decide
  have hc : ∀ k, twistedColor A (levelColours 4) k = 1 := fun k => by
    simp [hl, twistedColor, twistFactor]
  refine ⟨h1, by ext; simp [twistFactor, h3], hc, ?_, ?_⟩
  · rw [kappa, colouredStabilizer, hc, Polynomial.eval_one, mul_one]
  · have h4 : ((Real.sqrt (4 : ℕ) : ℝ) : ℂ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
      norm_num
    rw [eta, h4, div_pow, mul_pow, Complex.I_sq]
    generalize (A : ℂ) = a at *
    generalize ((A⁻¹ : ℂˣ) : ℂ) = b at *
    obtain rfl : b = 1 - a := by linear_combination h1
    have h5 : a ^ 2 = a - 1 := by linear_combination -h2
    have h6 : (a ^ 2 - (1 - a) ^ 2) ^ 2 = -3 := by linear_combination 4 * h5
    rw [h6]
    norm_num

/-- There the values of diagrams are powers of `η`. -/
theorem pairDiagramValue_four (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (c : D.Component → Bool) :
    pairDiagramValue 4 A D o f c = eta 4 A ^ (1 + Fintype.card {a // c a = true}) *
      eta 4 A ^ (-(((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
        Subtype.val).map (Int.cast : ℤ → ℝ)).signature) := by
  obtain ⟨h1, ht, hc, hκ, -⟩ := constants_four hA
  rw [pairDiagramValue, hκ, LinkPoly.multiBracketAt_eq_prod_eval_one A h1, Finset.prod_eq_one,
    mul_one]
  intro a _
  split <;> simp [hc, ht]

/-- **Two values.**  There the 3-sphere has the value `η ^ 3` beside `η`, as surgery on an unknot
with framing `-1`. -/
theorem isPairValue_four_pow : IsPairValue 4 A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (Manifold.sphereOrientation 3) ∅ (eta 4 A ^ 3) := by
  let D : Diagram.PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, 1⟩
  obtain ⟨o⟩ := D.nonempty_orientation
  refine ⟨D, o, _, _, isPairDiagram_sphere_circle (Or.inr rfl) o, ?_⟩
  let I := {a : D.Component // (fun _ => true) a = true}
  have h1 : Fintype.card I = 1 := (Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans
    (D.card_component_of_numCrossings_eq_zero rfl)
  have hM : (framedLinkingMatrix D o fun _ => -1).submatrix (Subtype.val : I → _) Subtype.val =
      Matrix.of fun a b : I => if a = b then -1 else 0 := by
    ext a b
    have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.1 h1.le
    obtain rfl := Subsingleton.elim a b
    simp [framedLinkingMatrix]
  rw [pairDiagramValue_four hA, hM, Matrix.signature, Matrix.posInertia_map_intCast_of_diag,
    Matrix.negInertia_map_intCast_of_diag]
  have h2 : Fintype.card {_a : I // (0 : ℤ) < -1} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by norm_num)⟩
  have h3 : Fintype.card {_a : I // (-1 : ℤ) < 0} = 1 :=
    (Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => by norm_num)).trans h1
  rw [h2, h3, h1]
  norm_num
  ring

/-- There every framed link in the 3-sphere has a value that is not zero. -/
theorem exists_isExtendedValue_four
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier) :
    ∃ v, v ≠ 0 ∧ IsExtendedValue 4 A (⟨BordismB.sphere 2, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L v := by
  let ψ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞
  have hη : eta 4 A ≠ 0 := fun h => by
    have := (constants_four hA).2.2.2.2
    norm_num [h] at this
  have ho : (Manifold.OverHalfSpace.orientation (2 + 1)
      (Manifold.sphereOrientation (2 + 1))).Preserves (Manifold.sphereOrientation (2 + 1))
      ψ.symm :=
    Manifold.ModelChange.preserves_equiv_symm _ _ _
  let φ : (BordismB.sphere 2).carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ψ.symm
  have hL : ((L.map φ : Skein.FramedLink (𝓡 3) _) : Set _) =
      φ '' (L : Set (BordismB.sphere 2).carrier) :=
    Skein.FramedLink.coe_map ψ.symm.contMDiff ψ.symm.injective ho L
  obtain ⟨v, D, o, f, c, h, rfl⟩ := exists_isPairValue_sphere 4 A (L.map φ)
  obtain ⟨L', hL', hv⟩ := FurtherTheory.TwistEigenvalue.exists_isExtendedValue_sphere
    ⟨D, o, f, c, h, rfl⟩ 0
  obtain rfl : L' = L := Skein.FramedLink.ext (hL'.trans (by
    rw [hL, image_image]
    exact (image_congr fun x _ => ψ.apply_symm_apply x).trans (image_id' _)))
  refine ⟨_, ?_, hv⟩
  rw [pairDiagramValue_four hA]
  exact mul_ne_zero (zpow_ne_zero _ ((constants_four hA).2.2.2.1.symm ▸ hη))
    (mul_ne_zero (pow_ne_zero _ hη) (zpow_ne_zero _ hη))

/-- **Coordinates of links.**  There each framed link in one piece of the 3-sphere has a coordinate:
with a sphere next to it the other piece is a test manifold with two values. -/
theorem exists_coordinate_sphere {S : ExtendedSurface}
    {H : ExtendedBordismB ExtendedSurface.empty S} {N : ExtendedBordismB S ExtendedSurface.empty}
    {j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier}
    {j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier}
    (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂) {T : Set H.toBordismB.carrier}
    (hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T) :
    ∃ φ : PointStateSpace 4 A (BandedPoints.empty S) →ₗ[ℂ] ℂ,
      φ (mk 4 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 1 ∧
      ∀ T' hT', T' ≠ T → φ (mk 4 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T', hT'⟩) = 0 := by
  have hη := (constants_four hA).2.2.2.2
  have hη0 : eta 4 A ≠ 0 := fun h => by norm_num [h] at hη
  let Y : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty := ⟨BordismB.sphere 2, 0⟩
  obtain ⟨N', l₁, l₂, hN⟩ := ExtendedBordismB.exists_extendedGluing N Y
  obtain ⟨Z, k₁, k₂, hZ⟩ := ExtendedBordismB.exists_extendedGluing Y Y
  have hH := hG.assoc hN hZ
  have hK : (BandedPoints.empty S).IsTangle N.toBordismB.inCollar ∅ :=
    (PointStateSpace.isTangle_empty_inCollar_iff N _).2 ⟨∅, Skein.FramedLink.coe_empty⟩
  have hK' : (BandedPoints.empty S).IsTangle N'.toBordismB.inCollar ∅ :=
    (PointStateSpace.isTangle_empty_inCollar_iff N' _).2 ⟨∅, Skein.FramedLink.coe_empty⟩
  obtain ⟨L, hL⟩ := BandedPoints.IsTangle.exists_framedLink_union hG.1 hT hK
  obtain ⟨LZ, hLZ⟩ := BandedPoints.IsTangle.exists_framedLink_union hH.1 hT hK'
  obtain ⟨v, hv, hL'⟩ := exists_isExtendedValue_four hA L
  have hval : ∀ w, IsExtendedValue 4 A Y ∅ w → PointFilling.IsGluedValue
      ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩ 4 A N' ∅ (v * w) := fun w hw =>
    ⟨Z, LZ, _, _, hH, hLZ, (Checks.PointVectors.isExtendedValue_iff_of_isGluing
      ((constants_four hA).2.2.2.1.symm ▸ hη0) hZ (by
        rw [hLZ, hL, Skein.FramedLink.coe_empty, image_empty, image_empty, image_empty, union_empty,
          union_empty, union_empty, image_comp]) _).2 ⟨v, w, hL', hw, rfl⟩⟩
  have h₁ := FurtherTheory.TwistEigenvalue.isExtendedValue_sphere_empty 4 A 0
  obtain ⟨L₃, hL₃, h₃⟩ := FurtherTheory.TwistEigenvalue.exists_isExtendedValue_sphere
    (isPairValue_four_pow hA) 0
  rw [show L₃ = ∅ from Skein.FramedLink.ext (hL₃.trans (image_empty _))] at h₃
  rw [zpow_zero, one_mul] at h₁ h₃
  have hne : v * eta 4 A ≠ v * eta 4 A ^ 3 := fun h => by
    have h' := mul_left_cancel₀ hη0 (mul_left_cancel₀ hv (h.trans (by ring : _ = v *
      (eta 4 A * eta 4 A ^ 2))) |>.symm.trans (mul_one _).symm)
    norm_num [h'] at hη
  obtain ⟨φ, hφ, hφ'⟩ := exists_coordinate hK' (fun ⟨i, _⟩ => i.elim0) hne (hval _ h₁) (hval _ h₃)
  exact ⟨φ, hφ, fun T' hT' hne => hφ' _ fun h => hne (by cases h; rfl)⟩

end Four

end FurtherTheorems.GraphLikeBasis
