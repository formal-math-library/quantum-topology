/-
Graded vector spaces over the cyclic group of order three, and surgeries that give the 3-sphere.
-/
import Canon.Lemmas.FurtherTheory.SpinRefinable.Ninth
import Canon.Lemmas.FurtherTheory.SpinRefinable.SurgeryClass
import Canon.Lemmas.Kirby.SurgeryUnique
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.ShortProofs.SurgeryInvariant.TernaryGaussSum

/-!
# A pointed category of order three, and the 3-sphere

The simple objects are those of degree `x ∈ ℤ/3`, with the twist `ω ^ (x²)` for the cube root of
unity `ω = (-1 + i√3) / 2`, and all are put in one degree.  The evaluation of a framed link is the
Gauss sum of its linking matrix, which for a link that presents the 3-sphere has determinant `±1`.

* `Kirby.IsSurgeryExterior.isUnit_det_linkingMatrix`: surgery that gives a simply connected manifold
  has a unimodular linking matrix.
* `Kirby.exists_isSurgeryExterior_greatCircle`: the great circle with framing `1` gives the sphere.
* `FurtherTheory.Ternary.isGradedEvaluation_iff`: the evaluation of a link with such a matrix.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat
open groupCohomology groupCohomology.mulAbelianCocycles₃
open ReshetikhinTuraev (IsSpinRefinable)
open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- The linking matrix of a framed link with simply connected surgery has determinant `±1`. -/
theorem IsSurgeryExterior.isUnit_det_linkingMatrix {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L.toLink} {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : IsSurgeryExterior L T M o g) : IsUnit (L.toLink.linkingMatrix L.framing).det := by
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hd
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hd
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((Int.castRingHom (ZMod p)).mapMatrix (L.toLink.linkingMatrix L.framing)).det = 0 := by
    rw [← RingHom.map_det, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.2 hdvd
  obtain ⟨β, hβ0, hβ⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨M', _, _, _, _, o', T', g', hT', hcl⟩ := exists_isSurgeryExterior_isMeridianClassValue L
  obtain ⟨x₀⟩ := ‹ConnectedSpace M'›.toNonempty
  obtain ⟨c, hc⟩ := hcl x₀ (fun i => Multiplicative.ofAdd (β i)) fun j => by
    simpa [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, ← ofAdd_zsmul, ← ofAdd_sum,
      zsmul_eq_mul] using congrArg Multiplicative.ofAdd (congrFun hβ j)
  obtain ⟨e⟩ := IsSurgery.nonempty_homeomorph (L := L)
    ⟨inferInstance, T, h.1, h.2.1.choose, g, h.2.1.choose_spec, h.2.2⟩
    ⟨inferInstance, T', hT'.1, hT'.2.1.choose, g', hT'.2.1.choose_spec, hT'.2.2⟩
  have : SimplyConnectedSpace M' := e.symm.toHomotopyEquiv.simplyConnectedSpace
  refine hβ0 (funext fun i => ?_)
  obtain ⟨-, u, -, -, hu⟩ := hc i
  rw [Subsingleton.elim u 1, map_one] at hu
  exact (congrArg Multiplicative.toAdd hu).symm

open Knot.SphereTube Manifold3.UnknotSurgery in
/-- Surgery on the great circle with framing `1` gives the 3-sphere, on which every class of the
trivial group has its value on the meridian. -/
theorem exists_isSurgeryExterior_greatCircle {x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →* PUnit.{1}) :
    ∃ (T : Knot.Tube greatCircle)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSurgeryExterior ⟨greatCircle, fun _ => 1⟩ T (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) g ∧ ∀ i, IsMeridianClassValue h g T i 1 := by
  obtain ⟨e, he⟩ := Trace.exists_homeomorph_boundary_tube_fullTwistSphere (ε := 1) (Or.inl rfl)
  have hg : ∀ x, x ∉ (tube 1).closedTube → ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fullTwistSphere (-1)) x :=
    fun x hx => contMDiffAt_fullTwistSphere (-1) (mem_complement_of_notMem_closedTube 1 hx)
  refine ⟨tube 1, fullTwistSphere (-1), ⟨fun i => ?_, ⟨e, he⟩, fun x hx => (hg x hx).contMDiffWithinAt,
    fun x hx => preservesAt_fullTwistSphere (-1) _ (mem_complement_of_notMem_closedTube 1 hx)⟩,
    fun i => ?_⟩
  · rw [Fin.fin_one_eq_zero i, sphereLinkingNumber_corePair_tube 1]
  · have key : ∀ w : ℂ, ‖w‖ = 2 → tube 1 i (0, w) ∉ (tube 1).closedTube := fun w hw hm => by
      obtain ⟨j, ⟨t, v⟩, ⟨-, hv⟩, he⟩ := Set.mem_iUnion.1 hm
      rw [mem_closedBall_zero_iff, ((tube 1).injective he).2.1, hw] at hv
      norm_num at hv
    have hm : ∀ z, (tube 1).positiveMeridian i z ∉ (tube 1).closedTube := fun z => by
      simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk]
      split_ifs <;> exact key _ (by simp [Circle.norm_coe])
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    let γ : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      ⟨fun z => fullTwistSphere (-1) ((tube 1).positiveMeridian i z),
        continuous_iff_continuousAt.2 fun z => (hg _ (hm z)).continuousAt.comp
          ((tube 1).positiveMeridian i).continuous.continuousAt⟩
    obtain ⟨u, hu⟩ := FundamentalGroup.exists_representsLoop x₀ γ
    exact ⟨γ, u, fun _ => rfl, hu, rfl⟩

end Kirby

namespace FurtherTheory.Ternary

open ShortProofs.SurgeryTernary

/-- The abelian 3-cocycle on the cyclic group of order three with the twists `ω ^ (x²)`. -/
abbrev cocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  cyclic (n := 3) omegaUnit (by rw [mul_comm, pow_mul, omegaUnit_cube, one_pow])
    (by rw [pow_mul, omegaUnit_cube, one_pow])

/-- In one degree the category is refinable. -/
theorem exists_isSpinRefinable :
    ∃ γ : FusionGrading ℂ PUnit.{1} (VecG ℂ (toCocycle cocycle)),
      γ.deg = (fun _ => 1) ∧ IsSpinRefinable ℂ (VecG.twist cocycle) γ 1 := by
  have hχ : ∀ (χ : PUnit.{1} →* ℂˣ) x, χ x = 1 := fun χ _ => map_one χ
  refine (exists_isSpinRefinable_vecG_iff cocycle (1 : _ →* PUnit.{1}) 1).2
    ⟨?_, ⟨rfl, fun _ _ => rfl⟩, fun χ => ⟨1, rfl, fun h => ?_, ?_⟩⟩
  · refine (cyclicBraid_radical_trivial_iff omegaUnit ?_).2 ?_
    · rw [mul_comm, pow_mul, omegaUnit_cube, one_pow]
    · refine orderOf_eq_prime (by rw [← pow_mul, mul_comm, pow_mul, omegaUnit_cube, one_pow])
        fun h => omega_ne_one ?_
      have h1 : omega ^ 2 = 1 := congrArg Units.val h
      have h3 := omega_cube
      rwa [pow_succ, h1, one_mul] at h3
  · rw [hχ]
    revert h
    show ∀ h, cyclicBraid omegaUnit 1 h * cyclicBraid omegaUnit h 1 = 1
    simp [cyclicBraid]
  · rw [hχ]
    show cyclicBraid omegaUnit 1 1 = 1
    simp [cyclicBraid]

/-- The Gauss sums of the category are `i√3` and `-i√3`. -/
theorem gaussSum_eq : gaussSum ℂ (VecG.twist cocycle) 1 = Complex.I * root ∧
    gaussSum ℂ (VecG.twist cocycle) (-1) = -(Complex.I * root) := by
  have key : ∀ x : ZMod 3, omega ^ (x.val * x.val) = char (1 * x ^ 2) := fun x => by
    rw [coe_char, pow_eq_pow_mod _ omega_cube, one_mul]
    congr 1
    revert x
    decide
  rw [VecG.gaussSum_twist, VecG.gaussSum_twist]
  constructor
  · refine (Fintype.sum_equiv Multiplicative.toAdd _ (fun x => (char (1 * x ^ 2) : ℂ))
      fun g => ?_).trans ((sum_char_sq 1 (by decide)).trans ?_)
    · rw [Units.val_one, zpow_one, ← key]
      exact Units.val_pow_eq_pow_val _ _
    · rw [show (1 : ZMod 3).valMinAbs = 1 from rfl, Int.cast_one, mul_one]
  · refine (Fintype.sum_equiv Multiplicative.toAdd _ (fun x => (char (-1 * x ^ 2) : ℂ))
      fun g => ?_).trans ((sum_char_sq (-1) (by decide)).trans ?_)
    · rw [Units.val_neg, Units.val_one, zpow_neg_one, neg_mul, AddChar.map_neg_eq_inv,
        Units.val_inv_eq_inv_val, ← key]
      exact congrArg (·⁻¹) (Units.val_pow_eq_pow_val _ _)
    · rw [show (-1 : ZMod 3).valMinAbs = -1 from rfl, Int.cast_neg, Int.cast_one, mul_neg_one]

/-- The dimension of the category is three. -/
theorem premodularDim_eq : premodularDim ℂ (VecG.twist cocycle) = root ^ 2 := by
  rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card, root_sq]
  norm_num

/-- The evaluation of a link whose linking matrix is unimodular, with `b₊` positive and `b₋` negative
eigenvalues, is `Δ₊ ^ b₊ * Δ₋ ^ b₋`. -/
theorem isGradedEvaluation_iff {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (hL : IsUnit (L.toLink.linkingMatrix L.framing).det) (d : Fin m → PUnit.{1}) (F : ℂ) :
    ReshetikhinTuraev.IsGradedEvaluation ℂ (VecG.twist cocycle) (fun _ => (1 : PUnit.{1})) L d F ↔
      F = gaussSum ℂ (VecG.twist cocycle) 1 ^
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        gaussSum ℂ (VecG.twist cocycle) (-1) ^
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia := by
  classical
  refine (isGradedEvaluation_vecG_cyclic_iff _ _ (fun _ => (1 : PUnit.{1})) L d F).trans
    (Eq.to_iff (congrArg (F = ·) ?_))
  set A := L.toLink.linkingMatrix L.framing
  have hA : A.IsSymm := Knot.Link.linkingMatrix_isSymm _ _
  obtain ⟨hdet, hcard⟩ := det_eq_neg_one_pow_negInertia hA hL
  set q := (A.map (Int.cast : ℤ → ℝ)).negInertia
  have hB : (A.map (Int.cast : ℤ → ZMod 3)).det = (-1) ^ q := by
    rw [← Int.cast_det, hdet]
    push_cast
    rfl
  have h := sum_char_dotProduct (hA.map (Int.cast : ℤ → ZMod 3))
    (hB ▸ pow_ne_zero _ (by decide))
  rw [hB, ← hcard] at h
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (h.trans ?_)
  · have hz : ∀ z : ℤ, (omegaUnit : ℂ) ^ z = char z := fun z => by
      rw [← zsmul_one, AddChar.map_zsmul_eq_zpow, Units.val_zpow_eq_zpow_val, char_one']
      rfl
    rw [if_pos fun _ => rfl, hz]
    congr 2
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  · have h1 : ShortProofs.SurgeryTernary.signHom (-1) = -1 := by
      show (((-1 : ZMod 3).valMinAbs : ℤ) : ℂ) = -1
      rw [show (-1 : ZMod 3).valMinAbs = -1 from rfl, Int.cast_neg, Int.cast_one]
    rw [gaussSum_eq.1, gaussSum_eq.2, pow_add, mul_assoc, ← mul_neg_one (Complex.I * root),
      mul_pow (Complex.I * root) (-1), ← h1, ← map_pow]
    rfl

end FurtherTheory.Ternary

end
