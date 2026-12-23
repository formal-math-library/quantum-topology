/-
Straight closed curves of slope `0` and slope `p` on the torus of two angles.
-/
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.TorusModel
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A meridian and a curve of slope `p` on the torus

On the torus of two angles the meridian `u ↦ (u, 1)` and the curve `u ↦ (u, u^p)` meet at the
`p` points `(ζ, 1)`, `ζ^p = 1`.  They are the curves of the genus one diagram of the lens space
`L(p, 1)`.  The tangent lines of both are constant in the translation invariant frame, so every
class of Whitney disks between the two tori has Maslov index zero.

## Main results

* `HeegaardFloer.TorusSlopes.isCurveFamily_and_crosses`: the two curves are crossing families.
* `HeegaardFloer.TorusSlopes.hasClassMaslovIndex_iff`: the index of every class is zero.
* `HeegaardFloer.TorusSlopes.card_inter`: the two tori meet in `p` points.
-/

noncomputable section

namespace HeegaardFloer

namespace TorusSlopes

open Complex Metric Set ModelDisk PlaneModel
open scoped Manifold ContDiff Real

/-- The meridian `u ↦ (u, 1)` of the torus, as a family of one curve. -/
def flat : Fin 1 → Circle → AngleTorus := fun _ u => AngleTorus.mk u 1

/-- The curve `u ↦ (u, u^p)` of slope `p` on the torus, as a family of one curve. -/
def sloped (p : ℕ) : Fin 1 → Circle → AngleTorus := fun _ u => AngleTorus.mk u (u ^ p)

/-- The projection of a straight line. -/
theorem mk_eq_proj (p : ℕ) (s : Circle) (θ : ℝ) :
    AngleTorus.mk (s * Circle.exp θ) ((s * Circle.exp θ) ^ p) =
      AngleTorus.proj ((((s : ℂ).arg + 1 * θ : ℝ) : ℂ) +
        (((p : ℝ) * (s : ℂ).arg + (p : ℝ) * θ : ℝ) : ℂ) * I) := by
  rw [AngleTorus.proj_ofReal_add, one_mul, ← mul_add, show ((p : ℝ) * ((s : ℂ).arg + θ)) =
    (p : ℕ) • ((s : ℂ).arg + θ) from (nsmul_eq_mul _ _).symm, Circle.exp_nsmul, Circle.exp_add,
    Circle.exp_arg]

/-- The velocity of the sloped curve is `1 + p i`. -/
theorem velocity_sloped (p : ℕ) (k : Fin 1) (s : Circle) :
    velocity (sloped p k) s = 1 + (p : ℂ) * I := by
  have h := AngleTorus.deriv_chartAt_of_eq_proj (c := sloped p k) (fun θ => mk_eq_proj p s θ)
    (AngleTorus.hasDerivAt_affine _ _ 1 p 0)
  unfold velocity
  simpa using h

/-- The meridian is the curve of slope zero. -/
theorem flat_eq : flat = sloped 0 := funext fun _ => funext fun u => by simp [flat, sloped]

/-- The velocity of the meridian is `1`. -/
theorem velocity_flat (k : Fin 1) (s : Circle) : velocity (flat k) s = 1 := by
  simp [flat_eq, velocity_sloped]

/-- A straight closed curve is one smooth simple closed curve. -/
theorem isCurveFamily_sloped (p : ℕ) : CurveFamily.IsCurveFamily (sloped p) where
  injective _ u v h := congrArg Prod.fst h
  disjoint i j h := absurd (Subsingleton.elim i j) h
  contMDiff k := by
    refine (AngleTorus.contMDiff_of_eq_proj (c := sloped p k) (fun θ => ?_)
      (AngleTorus.contDiff_affine ((1 : Circle) : ℂ).arg ((p : ℝ) * ((1 : Circle) : ℂ).arg)
        1 p)).of_le
      (WithTop.coe_le_coe.2 le_top)
    have := mk_eq_proj p 1 θ
    rwa [one_mul] at this
  velocity_ne_zero k s h := by
    have := congrArg Complex.re ((velocity_sloped p k s).symm.trans h)
    simp at this

/-- The two curves are crossing families. -/
theorem isCurveFamily_and_crosses {p : ℕ} (hp : p ≠ 0) :
    CurveFamily.IsCurveFamily flat ∧ CurveFamily.IsCurveFamily (sloped p) ∧
      CurveFamily.Crosses flat (sloped p) := by
  refine ⟨flat_eq ▸ isCurveFamily_sloped 0, isCurveFamily_sloped p, fun i j s t _ => ?_⟩
  simp [velocity_flat, velocity_sloped, hp]

/-- The meridian and the sloped curve, as sets. -/
theorem range_flat_and_sloped (p : ℕ) :
    (fun k => range (flat k)) = (fun _ => {x : AngleTorus | x.2 = 1}) ∧
      (fun k => range (sloped p k)) = fun _ => {x : AngleTorus | x.2 = x.1 ^ p} := by
  refine ⟨funext fun _ => Set.ext fun x => ⟨?_, fun h => ⟨x.1, Prod.ext rfl h.symm⟩⟩,
    funext fun _ => Set.ext fun x => ⟨?_, fun h => ⟨x.1, Prod.ext rfl h.symm⟩⟩⟩ <;>
  · rintro ⟨u, rfl⟩
    rfl

/-- In the first power of the torus a disk between the two curves has Maslov index zero. -/
theorem hasMaslovIndex_zero {p : ℕ} {x y : Fin 1 → AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)}
    (hu : IsWhitneyDisk (torus.model (fun p : Fin 1 → AngleTorus => p) fun k => range (flat k))
      (torus.model (fun p : Fin 1 → AngleTorus => p) fun k => range (sloped p k)) x y u) :
    HasMaslovIndex (fun p : Fin 1 → AngleTorus => p) (fun k => range (flat k))
      (fun k => range (sloped p k)) x y u 0 := by
  set v : ℂ := 1 + (p : ℂ) * I with hv
  have hv0 : v ≠ 0 := fun h => by simpa [hv] using congrArg Complex.re h
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv0
  have hext : ∀ t : ℝ, diskExtension u (Complex.exp (t * I)) = u (circlePt t) := by
    intro t
    have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  have htan : ∀ (q : ℕ) (k : Fin 1) (z : AngleTorus), z ∈ range (sloped q k) →
      IsTangentVector (range (sloped q k)) z (1 + (q : ℂ) * I) := by
    rintro q k z ⟨s, rfl⟩
    have := CurveFamily.isTangentVector_range_real_mul ((isCurveFamily_sloped q).contMDiff k) s 1
    simpa [velocity_sloped] using this
  have htan₀ : ∀ (k : Fin 1) (z : AngleTorus), z ∈ range (flat k) →
      IsTangentVector (range (flat k)) z 1 := fun k z hz => by
    rw [flat_eq] at hz ⊢
    simpa using htan 0 k z hz
  have hcorner : ∀ z : Fin 1 → AngleTorus,
      z ∈ torus.model (fun p : Fin 1 → AngleTorus => p) (fun k => range (flat k)) ∩
        torus.model (fun p : Fin 1 → AngleTorus => p) (fun k => range (sloped p k)) →
      IsCornerAngle (fun p : Fin 1 → AngleTorus => p) (fun k => range (flat k))
        (fun k => range (sloped p k)) z (lineAngle 1 v) := by
    rintro z ⟨⟨z', ha, rfl⟩, ⟨z'', hb, he⟩⟩
    simp only at he
    rw [he] at hb
    refine ⟨z', fun _ => 1, fun _ => v, rfl, fun k => ⟨ha k, htan₀ k _ (ha k), one_ne_zero,
      MaslovUnique.isTangentVector_of_subset (Set.subset_iUnion (fun k => range (sloped p k)) k)
        (htan p k _ (hb k)), hv0⟩, by simp⟩
  have hzm : (⟨-I, by simp⟩ : closedBall (0 : ℂ) 1).1 = -I := rfl
  have hzp : (⟨I, by simp⟩ : closedBall (0 : ℂ) 1).1 = I := rfl
  have hxT : x ∈ torus.model (fun p : Fin 1 → AngleTorus => p) (fun k => range (flat k)) ∩
      torus.model (fun p : Fin 1 → AngleTorus => p) (fun k => range (sloped p k)) :=
    hu.1 _ hzm ▸ ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  have hyT : y ∈ torus.model (fun p : Fin 1 → AngleTorus => p) (fun k => range (flat k)) ∩
      torus.model (fun p : Fin 1 → AngleTorus => p) (fun k => range (sloped p k)) :=
    hu.2.1 _ hzp ▸ ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  refine ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun _ => 0, fun _ => 2 * v.arg,
    lineAngle 1 v, lineAngle 1 v,
    (TorusModel.isTrivialization_iff _ _).2 fun _ _ =>
      ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
    ⟨continuousOn_const, fun t => u (circlePt t), fun _ _ => 1, fun _ => 1, fun t ht => ?_⟩,
    ⟨continuousOn_const, fun t => u (circlePt t), fun _ _ => v, fun _ => v, fun t ht => ?_⟩,
    hcorner x hxT, hcorner y hyT, by simp⟩
  · refine ⟨(hext t).symm, fun k => ?_, ?_, one_ne_zero, by simp⟩
    · obtain ⟨z, hz, he⟩ := hu.2.2.1 (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
      have he' : z = u (circlePt t) := he
      simp only [← he']
      exact ⟨hz k, htan₀ k _ (hz k)⟩
    · exact ((TorusModel.det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (Complex.exp (t * I)) (u (circlePt t)) (fun _ => 1)).trans (by simp [scalar])).symm
  · refine ⟨(hext t).symm, fun k => ?_, ?_, hv0, ?_⟩
    · obtain ⟨z, hz, he⟩ := hu.2.2.2 (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
      have he' : z = u (circlePt t) := he
      simp only [← he']
      exact ⟨hz k, htan p k _ (hz k)⟩
    · exact ((TorusModel.det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (Complex.exp (t * I)) (u (circlePt t)) (fun _ => v)).trans (by simp [scalar])).symm
    · conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf

/-- **Every class between the two tori has Maslov index zero and no other.** -/
theorem hasClassMaslovIndex_iff {p : ℕ} (hp : p ≠ 0) {x y : SymmetricProductSpace AngleTorus 1}
    (φ : WhitneyClass (torus fun k => range (flat k)) (torus fun k => range (sloped p k)) x y)
    (μ : ℤ) :
    HasClassMaslovIndex SymmetricProductSpace.mk (fun k => range (flat k))
      (fun k => range (sloped p k)) φ μ ↔ μ = 0 := by
  obtain ⟨ha, hb, hab⟩ := isCurveFamily_and_crosses hp
  have huniq := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  suffices h0 : HasClassMaslovIndex SymmetricProductSpace.mk (fun k => range (flat k))
      (fun k => range (sloped p k)) φ 0 from
    ⟨fun h => huniq.unique h h0, fun h => h ▸ h0⟩
  set Φ : (Fin 1 → AngleTorus) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
      SymmetricProductSpace AngleTorus 1 :=
    ⟨TorusModel.symmDiffeomorph.toEquiv, TorusModel.symmDiffeomorph.contMDiff.of_le le_top,
      TorusModel.symmDiffeomorph.symm.contMDiff.of_le le_top⟩
  obtain ⟨x₁, rfl⟩ := Φ.surjective x
  obtain ⟨y₁, rfl⟩ := Φ.surjective y
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv (q := fun p : Fin 1 → AngleTorus => p)
    (q' := SymmetricProductSpace.mk) Φ.toHomeomorph (fun _ => rfl) (fun k => range (flat k))
    (fun k => range (sloped p k)) x₁ y₁).surjective φ
  refine (MaslovTransport.hasClassMaslovIndex_classEquiv_iff Φ (fun _ => rfl) _ _ ψ 0).2 ?_
  induction ψ using Quot.ind with
  | _ uh => exact ⟨uh.1, uh.2, rfl, hasMaslovIndex_zero uh.2⟩

/-- The meridian and the curve of slope `p` have `p` common points in the first symmetric
product. -/
theorem card_inter {p : ℕ} (hp : p ≠ 0) :
    Nat.card ↥(torus (fun k => range (flat k)) ∩ torus (fun k => range (sloped p k))) = p := by
  have : NeZero p := ⟨hp⟩
  have hset : torus (fun k => range (flat k)) ∩ torus (fun k => range (sloped p k)) =
      range fun ζ : rootsOfUnity p Circle =>
        SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk ((ζ : Circleˣ) : Circle) 1 := by
    obtain ⟨e1, e2⟩ := range_flat_and_sloped p
    rw [e1, e2]
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, ⟨z', hz', he⟩⟩
      rw [TorusModel.mk_injective he] at hz'
      have h1 : (z 0).1 ^ p = 1 := (hz' 0).symm.trans (hz 0)
      refine ⟨rootsOfUnity.mkOfPowEq ((z 0).1) h1, congrArg _ (funext fun k => ?_)⟩
      rw [Subsingleton.elim k 0]
      exact Prod.ext rfl (hz 0).symm
    · rintro ⟨ζ, rfl⟩
      refine ⟨⟨_, fun k => rfl, rfl⟩, ⟨_, fun k => ?_, rfl⟩⟩
      exact ((congrArg Units.val ((_root_.mem_rootsOfUnity p (ζ : Circleˣ)).1 ζ.2)).trans
        Units.val_one).symm
  rw [hset, Nat.card_congr (Equiv.ofInjective (fun ζ : rootsOfUnity p Circle =>
    SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk ((ζ : Circleˣ) : Circle) 1)
    fun ζ ζ' h => Subtype.ext (Units.ext
    (congrArg Prod.fst (congrFun (TorusModel.mk_injective h) 0)))).symm, Nat.card_congr
    (rootsOfUnityCircleEquiv p).toEquiv, Complex.card_rootsOfUnity]

end TorusSlopes

end HeegaardFloer
