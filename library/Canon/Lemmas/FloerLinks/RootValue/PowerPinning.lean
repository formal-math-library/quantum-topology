/-
Lemmas only: the quantum degree of a root normal map fixes the power.
-/
import Canon.Lemmas.FloerLinks.RootValue.Scaling
import Canon.Lemmas.FloerLinks.TangleMaps.Basic
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelFitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading

/-!
# The power of a root value

When the roots are scaled, the value of a map of degree `e` at a pigment is scaled by `e`, the
shifts of the oriented resolutions and the numbers of the monochrome colourings, while the factor
of a web is scaled by that number and the circles.  So for two or more pigments the power of a
root normal map is half of the degree with the growths of circles and writhe.

## Main results

* `FloerLinks.RootValue.scaling_rootGauge`: the factor of the oriented resolution.
* `FloerLinks.RootValue.scaling_monochromeValue`: the value of a map.
* `FloerLinks.RootValue.two_mul_eq_of_isRootNormal`: **the power**.
-/

namespace FloerLinks.RootValue

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.Monochrome TensorProduct

set_option maxSynthPendingDepth 3

variable {N : ℕ} {φ : RatFunInt N →+* RatFunInt N}

/-- One pigment is in `N - 1` pairs. -/
theorem card_pigmentPairs_mem (a : Fin N) :
    ((pigmentPairs N).filter fun p => p.1 = a ∨ p.2 = a).card = N - 1 := by
  refine Eq.trans ?_ ((Finset.card_erase_of_mem (Finset.mem_univ a)).trans
    (by rw [Finset.card_univ, Fintype.card_fin]))
  refine Finset.card_bij' (fun p _ => if p.1 = a then p.2 else p.1)
    (fun j _ => if j < a then (j, a) else (a, j)) (fun p hp => ?_) (fun j hj => ?_)
    (fun p hp => ?_) fun j hj => ?_
  all_goals simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    pigmentPairs, true_and] at *
  · rcases hp with ⟨h, rfl | rfl⟩
    · simp [h.ne']
    · simp [h.ne]
  · split_ifs with h
    · exact ⟨h, Or.inr rfl⟩
    · exact ⟨lt_of_le_of_ne (not_lt.1 h) (Ne.symm hj), Or.inl rfl⟩
  · rcases hp with ⟨h, rfl | rfl⟩
    · simp [h.not_gt]
    · simp [h.ne, h]
  · by_cases h : j < a <;> simp [h, hj]

/-- A product of powers of two. -/
theorem prod_two_zpow {ι : Type*} (s : Finset ι) (n : ι → ℤ) :
    ∏ i ∈ s, (2 : RatFunInt N) ^ n i = 2 ^ ∑ i ∈ s, n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ two_ne_zero_ratFun]

variable {Γ : PlaneWeb} {a : Fin N}

/-- A monochrome colouring has no splits or merges. -/
theorem crossings_monochrome {i j : Fin N} (hij : i < j) :
    Γ.upCrossings (monochrome a) i j = ∅ ∧ Γ.downCrossings (monochrome a) i j = ∅ := by
  constructor <;> refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_ <;>
    obtain ⟨x, y, w, -, -, -, hi, hj, -⟩ := hp <;>
    simp only [monochrome, Finset.mem_singleton] at hi hj <;>
    exact hij.ne (hi.trans hj.symm)

open Classical in
/-- **The factor of a monochrome web** is scaled by the number of the colouring and the
circles. -/
theorem scaling_rootGauge (hφ : ∀ x m, HasDegree x m → φ x = 2 ^ (2 * m) * x)
    (hγ : IsFillable (monochrome (Γ := Γ) a)) {κ : ℤ}
    (hκ : ∀ (F : FoamBetween PlaneWeb.empty Γ) (x : Colouring N F.toFoam),
      F.topPigments x = monochrome a →
        φ (lowerWeight F x) = 2 ^ (F.toFoam.degree N + κ) * lowerWeight F x) :
    φ (rootGauge Γ a) =
      2 ^ (κ + ((N : ℤ) - 1) * (Γ.circlesOf Finset.univ : ℤ)) * rootGauge Γ a := by
  have h2 := two_ne_zero_ratFun (N := N)
  obtain ⟨F, G, c₀, hc⟩ := id hγ
  set x := F.lowerColouring G c₀
  set L := rootLevel a (Γ.circlesOf Finset.univ : ℤ)
  have hP : L.HasParity (monochrome (Γ := Γ) a) := hasParity_rootLevel a
  have href : ∀ i j, i < j →
      IsLevelReference (L.refs i j) (x.endsAt i j 1) (x.startsAt i j 1) := fun i j hij => by
    obtain ⟨e₀, e₁⟩ := F.toSlab.endsAt_startsAt_top x (i := i) (j := j)
    obtain ⟨u, d⟩ := crossings_monochrome (Γ := Γ) (a := a) hij
    rw [show F.toSlab.topPigments x = monochrome a from
      (SlabFoam.topPigments_toSlab F x).trans hc, u] at e₀
    rw [show F.toSlab.topPigments x = monochrome a from
      (SlabFoam.topPigments_toSlab F x).trans hc, d] at e₁
    erw [e₀, e₁]
    exact SlabFoam.isLevelReference_empty
  have key := SlabFoam.lowerWeight_eq_levelGauge_mul (L := L) F x hc hγ hP href
  have heven := SlabFoam.hasEvenSurfaces_lower F x hc hγ hP
  have hsum := sum_eulerChar_bichrome_of_top F x (hc ▸ hγ)
  have hbi : ∑ p ∈ pigmentPairs N, L.bi p.1 p.2 =
      ((N : ℤ) - 1) * (Γ.circlesOf Finset.univ : ℤ) := by
    simp only [L, rootLevel, ← Finset.sum_filter, Finset.sum_const, card_pigmentPairs_mem,
      nsmul_eq_mul]
    rw [Nat.cast_sub (Fin.pos a)]
    simp
  have hd : φ (x.openDenominator (LevelData.empty N) L) =
      2 ^ (-(F.toFoam.degree N) + ((N : ℤ) - 1) * (Γ.circlesOf Finset.univ : ℤ)) *
        x.openDenominator (LevelData.empty N) L := by
    have he : ∀ p ∈ pigmentPairs N,
        2 * ((eulerChar F.vertex (x.bichrome p.1 p.2) + L.bi p.1 p.2 -
          (LevelData.empty N).bi p.1 p.2) / 2) =
        eulerChar F.vertex (x.bichrome p.1 p.2) + L.bi p.1 p.2 := fun p hp => by
      rw [Int.two_mul_ediv_two_of_even (heven.bi _ _ (Finset.mem_filter.1 hp).2)]
      simp [LevelData.empty]
    rw [← hsum, ← hbi, ← Finset.sum_add_distrib]
    unfold Colouring.openDenominator
    rw [map_prod, ← prod_two_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    refine (hφ _ _ (hasDegree_zpow_diagonal (Finset.mem_filter.1 hp).2.ne _)).trans ?_
    rw [he p hp]
    rfl
  have hw : φ (x.openWeight (LevelData.empty N) L) =
      2 ^ (F.toFoam.degree N - ((N : ℤ) - 1) * (Γ.circlesOf Finset.univ : ℤ)) *
        x.openWeight (LevelData.empty N) L := by
    have e : F.toFoam.degree N - ((N : ℤ) - 1) * (Γ.circlesOf Finset.univ : ℤ) =
        -(-(F.toFoam.degree N) + ((N : ℤ) - 1) * (Γ.circlesOf Finset.univ : ℤ)) := by ring
    unfold Colouring.openWeight
    rw [map_div₀, map_zpow₀, map_neg, map_one, hd, e, zpow_neg]
    field_simp
  refine mul_right_cancel₀ (Colouring.openWeight_ne_zero x (LevelData.empty N) L) ?_
  refine mul_left_cancel₀ (zpow_ne_zero
    (F.toFoam.degree N - ((N : ℤ) - 1) * (Γ.circlesOf Finset.univ : ℤ)) h2) ?_
  have e := hκ F x hc
  rw [key, map_mul, hw] at e
  change φ (rootGauge Γ a) * _ = _ * (rootGauge Γ a * _) at e
  refine Eq.trans (by ring) (e.trans ?_)
  rw [← mul_assoc (2 ^ (F.toFoam.degree N - _)), ← mul_assoc (2 ^ (F.toFoam.degree N - _)),
    ← zpow_add₀ h2, ← mul_assoc]
  congr 3
  ring

variable {D D' : DrawnDiagram}

open Classical in
/-- The homogeneous classes span, so only the zero functional kills their coordinates. -/
theorem eq_zero_of_forall_part {r : D.State}
    {g : {γ // γ ∈ (D.resolution r).colourings N} → RatFunInt N}
    (h : ∀ j, ∀ y ∈ StateSpace.part N ℤ (D.resolution r) j,
      ∑ γ, stateVector N D r y γ.1 * g γ = 0) (γ₀ : {γ // γ ∈ (D.resolution r).colourings N}) :
    g γ₀ = 0 := by
  have hy : ∀ y, ∑ γ, stateVector N D r y γ.1 * g γ = 0 := fun y => by
    have hy : y ∈ ⨆ j, StateSpace.part N ℤ (D.resolution r) j := by
      rw [StateSpace.iSup_part]; exact Submodule.mem_top
    induction hy using Submodule.iSup_induction' with
    | mem j y hy => exact h j y hy
    | zero => simp
    | add y z _ _ hy hz =>
      simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hy, hz, add_zero]
  have hw : ∀ w, ∑ γ, resolutionCoordinates N D r w γ.1 * g γ = 0 := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
      simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hu, hv, add_zero]
    | tmul b y =>
      simp only [resolutionCoordinates_tmul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum, hy, mul_zero]
  have := hw (colourPoint γ₀)
  simp only [resolutionCoordinates_colourPoint, ite_mul, one_mul, zero_mul] at this
  rwa [Finset.sum_eq_single γ₀ (fun γ _ hne => if_neg fun h => hne (Subtype.ext h).symm)
    (by simp), if_pos rfl] at this

/-- A functional on extended classes at a class, by the coordinates. -/
theorem apply_one_tmul_eq_sum {r : D.State}
    (Λ : ExtendedState N D r →ₗ[RatFunInt N] RatFunInt N)
    (y : StateSpace N ℤ (D.resolution r)) :
    Λ (1 ⊗ₜ y) = ∑ γ : {γ // γ ∈ (D.resolution r).colourings N},
      stateVector N D r y γ.1 * Λ (colourPoint γ) := by
  conv_lhs => rw [eq_sum_colourPoint (1 ⊗ₜ y), map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_smul, resolutionCoordinates_tmul, one_smul, smul_eq_mul]

set_option maxHeartbeats 800000 in
-- The tensor products over the symmetric polynomials are slow to unify.
/-- The functional after a map at a class on one resolution is its root value. -/
theorem monochromeFunctional_extendedSingle
    (g : D.Chain N ℤ 0 →ₗ[SymPoly N ℤ] D'.Chain N ℤ 0)
    (o : {r : D.State // D.stateDegree r = 0}) (a : Fin N)
    (y : StateSpace N ℤ (D.resolution o.1)) :
    monochromeFunctional D' a (extendedMap (RatFunInt N) g (extendedSingle o (1 ⊗ₜ y))) =
      rootValue D' a (g (Pi.single o y)) := by
  classical
  rw [extendedSingle, LinearMap.baseChange_tmul, extendedMap, LinearMap.baseChange_tmul,
    monochromeFunctional_tmul, one_mul]
  rfl

/-- The root value of the image of a homogeneous class on the oriented resolution is scaled. -/
theorem scaling_rootValue (hφ : ∀ x m, HasDegree x m → φ x = 2 ^ (2 * m) * x) (a : Fin N) {e : ℤ}
    (f : GradedChainMap N D D' e) {κ' : ℤ}
    (hκ' : ∀ (F : FoamBetween PlaneWeb.empty (D'.resolution (orientedState D')))
      (x : Colouring N F.toFoam), F.topPigments x = monochrome a →
        φ (lowerWeight F x) = 2 ^ (F.toFoam.degree N + κ') * lowerWeight F x)
    {j : ℤ} {y : StateSpace N ℤ (D.resolution (orientedState D))}
    (hy : y ∈ StateSpace.part N ℤ (D.resolution (orientedState D)) j) :
    φ (rootValue D' a (f.toFun 0 (Pi.single (orientedIndex D) y))) =
      2 ^ (j + (D.stateShift N (orientedState D) + e - D'.stateShift N (orientedState D') + κ')) *
        rootValue D' a (f.toFun 0 (Pi.single (orientedIndex D) y)) := by
  classical
  have hmem : (Pi.single (orientedIndex D) y : D.Chain N ℤ 0) ∈
      D.chainPart N ℤ 0 (j + D.stateShift N (orientedState D)) := fun r _ => by
    rcases eq_or_ne r (orientedIndex D) with rfl | hr
    · simpa using hy
    · simp [hr]
  rw [rootValue_apply, scaling_stateVector hφ hκ'
    (f.shifts 0 _ _ hmem (orientedIndex D') trivial)]
  congr 2
  ring

set_option maxHeartbeats 800000 in
-- The functional on the extended classes is slow to unify.
open Classical in
/-- **The value of a map** is scaled by its degree, the shifts of the oriented resolutions and the
numbers of the colourings. -/
theorem scaling_monochromeValue (hφ : ∀ x m, HasDegree x m → φ x = 2 ^ (2 * m) * x)
    (hD : D.IsUncoloured) (a : Fin N) {e : ℤ} (f : GradedChainMap N D D' e) {κ κ' : ℤ}
    (hκ : ∀ (F : FoamBetween PlaneWeb.empty (D.resolution (orientedState D)))
      (x : Colouring N F.toFoam), F.topPigments x = monochrome a →
        φ (lowerWeight F x) = 2 ^ (F.toFoam.degree N + κ) * lowerWeight F x)
    (hκ' : ∀ (F : FoamBetween PlaneWeb.empty (D'.resolution (orientedState D')))
      (x : Colouring N F.toFoam), F.topPigments x = monochrome a →
        φ (lowerWeight F x) = 2 ^ (F.toFoam.degree N + κ') * lowerWeight F x) :
    φ (monochromeValue hD a (f.toFun 0)) =
      2 ^ (D.stateShift N (orientedState D) + e - D'.stateShift N (orientedState D') + κ' - κ) *
        monochromeValue hD a (f.toFun 0) := by
  have h2 := two_ne_zero_ratFun (N := N)
  set o := orientedIndex D
  set s := D.stateShift N (orientedState D) + e - D'.stateShift N (orientedState D') + κ'
  choose K hK using fun γ : {γ // γ ∈ (D.resolution (orientedState D)).colourings N} =>
    exists_scaling_lowerWeight hφ ((D.hasIntegralSplitting_resolution N _).isFillable
      (Finset.mem_filter.1 γ.2).2)
  let Λ := (monochromeFunctional D' a).comp
    ((extendedMap (RatFunInt N) (f.toFun 0)).comp (extendedSingle o))
  let M := fun γ => Λ (colourPoint γ)
  have hzero := eq_zero_of_forall_part (g := fun γ => 2 ^ K γ * φ (M γ) - 2 ^ s * M γ)
    fun j y hy => by
      have hu : Λ (1 ⊗ₜ y) = rootValue D' a (f.toFun 0 (Pi.single o y)) :=
        monochromeFunctional_extendedSingle (f.toFun 0) o a y
      have hsum : Λ (1 ⊗ₜ y) = ∑ γ, stateVector N D o.1 y γ.1 * M γ :=
        apply_one_tmul_eq_sum Λ y
      have hsc := scaling_rootValue hφ a f hκ' hy
      rw [← hu, hsum, map_sum] at hsc
      refine mul_left_cancel₀ (zpow_ne_zero j h2) ?_
      simp only [mul_zero, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      refine sub_eq_zero.2 (Eq.trans ?_ (hsc.trans ?_))
      · refine Finset.sum_congr rfl fun γ _ => ?_
        rw [map_mul, scaling_stateVector hφ (hK γ) hy, zpow_add₀ h2]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [zpow_add₀ h2]
        ring
  set γ₀ := monochromeColouring hD a
  have h₀ := sub_eq_zero.1 (hzero γ₀)
  have hM : M γ₀ = monochromeValue hD a (f.toFun 0) := rfl
  rw [hM] at h₀
  rcases eq_or_ne (monochromeValue hD a (f.toFun 0)) 0 with h | h
  · rw [h, map_zero, mul_zero]
  -- the numbers of the colouring agree
  have hKκ : K γ₀ = κ := by
    obtain ⟨F, G, c, hc⟩ := (D.hasIntegralSplitting_resolution N (orientedState D)).isFillable
      (isColouring_monochrome (thickness_orientedState hD) a)
    have := eq_of_two_zpow_mul ((hK γ₀ F _ hc).symm.trans (hκ F _ hc))
      ((lowerWeight_ne_zero_iff F _).2 ⟨F, G, c, rfl⟩)
    omega
  refine mul_left_cancel₀ (zpow_ne_zero κ h2) ?_
  rw [← hKκ, h₀, ← mul_assoc, ← zpow_add₀ h2]
  congr 2
  ring

/-- The shift of the oriented resolution of strands of colour one. -/
theorem stateShift_orientedState (hD : D.IsUncoloured) :
    D.stateShift N (orientedState D) = ((N : ℤ) - 1) * ∑ c, D.crossingSign c := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [DrawnDiagram.baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _,
    orientedState, mul_comm]

open Classical in
/-- **The power.**  For two or more pigments a root normal map of degree `(1 - N) d` has for twice
its power `d` with the growths of the circles of the oriented resolution and of the writhe. -/
theorem two_mul_eq_of_isRootNormal (hN : 2 ≤ N) (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {e d p : ℤ} (he : e = (1 - (N : ℤ)) * d) {f : GradedChainMap N D D' e}
    (hf : TangleMaps.IsRootNormal p f) :
    2 * p = d + (((D'.resolution (orientedState D')).circlesOf Finset.univ : ℤ) +
        ∑ c, D'.crossingSign c -
      (((D.resolution (orientedState D)).circlesOf Finset.univ : ℤ) + ∑ c, D.crossingSign c)) := by
  obtain ⟨φ, hφ⟩ := exists_scaling N
  have h2 := two_ne_zero_ratFun (N := N)
  let a : Fin N := ⟨0, by omega⟩
  have hb := isFillable_monochrome (N := N) hD a
  have ht := isFillable_monochrome (N := N) hD' a
  obtain ⟨κ, hκ⟩ := exists_scaling_lowerWeight hφ hb
  obtain ⟨κ', hκ'⟩ := exists_scaling_lowerWeight hφ ht
  have hs : HasDegree (sphereRoot a) (-((N : ℤ) - 1)) := by
    have hp : HasDegree
        (∏ j ∈ Finset.univ.erase a, LinkPoly.FoamEvaluation.diagonal ℤ a j ^ (-1 : ℤ))
        (∑ _j ∈ Finset.univ.erase a, (-1 : ℤ)) :=
      HasDegree.prod _ fun j hj => hasDegree_zpow_diagonal (Finset.ne_of_mem_erase hj).symm _
    simp only [zpow_neg_one, Finset.prod_inv_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at hp
    have := (hasDegree_algebraMap (MvPolynomial.isHomogeneous_one (Fin N) ℤ).neg).mul hp
    simpa [sphereRoot, Nat.cast_sub (show 1 ≤ N by omega)] using this
  have key := scaling_monochromeValue hφ hD a f hκ hκ'
  have hne : TangleMaps.rootFactor p D D' a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (sphereRoot_ne_zero a)) (rootGauge_ne_zero ht))
      (inv_ne_zero (rootGauge_ne_zero hb))
  rw [hf hD a] at key
  have hdir : φ (TangleMaps.rootFactor p D D' a) =
      2 ^ (2 * (-((N : ℤ) - 1)) * p +
        (κ' + ((N : ℤ) - 1) * (D'.resolution (orientedState D')).circlesOf Finset.univ) +
        -(κ + ((N : ℤ) - 1) * (D.resolution (orientedState D)).circlesOf Finset.univ)) *
      TangleMaps.rootFactor p D D' a := by
    rw [TangleMaps.rootFactor, map_mul, map_mul, map_zpow₀, map_inv₀, hφ _ _ hs,
      scaling_rootGauge hφ ht hκ', scaling_rootGauge hφ hb hκ, mul_zpow, ← zpow_mul, mul_inv,
      ← zpow_neg]
    rw [zpow_add₀ h2 (_ + _) (-_), zpow_add₀ h2 (2 * _ * p)]
    ring
  have heq := eq_of_two_zpow_mul (key.symm.trans hdir) hne
  rw [stateShift_orientedState hD, stateShift_orientedState hD', he] at heq
  refine mul_left_cancel₀ (a := (N : ℤ) - 1) (by omega) ?_
  linear_combination heq

end FloerLinks.RootValue
