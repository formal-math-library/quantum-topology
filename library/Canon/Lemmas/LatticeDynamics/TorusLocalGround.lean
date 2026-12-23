/-
Topological order on the torus, as compressions to local ground projections.
-/
import Canon.Lemmas.LatticeDynamics.GroundDecomposition
import Canon.Lemmas.LatticeDynamics.OperatorNet
import Canon.Lemmas.LatticeDynamics.PartialTraceKernel
import Canon.Quantum.TorusTopologicalOrder
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Local ground projections of topologically ordered models on tori

The torus with the cyclic `ℓ∞` distance is a `SiteGeometry` with constants that depend only on the
dimension, and its balls are cubes.  For commuting local projectors, each in a region inside the
ball of radius `r` about its site, with topological order up to `Lstar`, the compression of an
operator on a ball of radius `R` to the ground projection of the concentric ball of radius `R + 4 r`
is a scalar, as long as the cube of side `2 (R + 2 r) + 1` is within the length `Lstar`.

* `LatticeDynamics.torusGeometry`: the geometry of the torus.
* `LatticeDynamics.torusBall_eq_torusCube`: balls are cubes.
* `LatticeDynamics.starProjection_localGroundSpace_univ`: the ground projection of all terms.
* `LatticeDynamics.exists_compression_of_isTopologicallyOrdered`: the scalar compressions.
-/

open Finset Quantum

namespace LatticeDynamics

variable (D L : ℕ) [NeZero L]

/-- The coordinates of two sites within a distance are within it around the cycle. -/
theorem torusDist_le_iff {D L : ℕ} (a b : Fin D → ZMod L) (n : ℕ) :
    torusDist a b ≤ n ↔ ∀ i, (a i - b i).valMinAbs.natAbs ≤ n := by
  simp [torusDist]

/-- A site lies in a ball about another when their distance is at most the radius. -/
theorem mem_torusBall {D L : ℕ} [NeZero L] (u v : Fin D → ZMod L) (n : ℕ) :
    v ∈ torusBall u n ↔ torusDist u v ≤ n := by
  simp [torusBall]

/-- The torus `(ℤ/Lℤ)^D` with the cyclic `ℓ∞` distance. -/
noncomputable def torusGeometry : SiteGeometry (Fin D → ZMod L) where
  dist := torusDist
  ball := torusBall
  growth := 2 ^ D
  dim := D
  dist_self x := by simp [torusDist]
  dist_comm x y := Finset.sup_congr rfl fun i _ => by
    rw [← neg_sub (y i) (x i), ZMod.natAbs_valMinAbs_neg]
  dist_triangle x y z := (torusDist_le_iff x y _).2 fun i => by
    rw [← sub_add_sub_cancel (x i) (z i) (y i)]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans
      (Nat.add_le_add ((torusDist_le_iff x z _).1 le_rfl i) ((torusDist_le_iff z y _).1 le_rfl i)))
  mem_ball x n z := mem_torusBall x z n
  growth_nonneg := by positivity
  card_ball_le x n := by
    have hinj : Function.Injective fun (z : Fin D → ZMod L) i => (x i - z i).valMinAbs :=
      fun z z' h => funext fun i => sub_right_injective (ZMod.injective_valMinAbs (congrFun h i))
    rw [← Finset.card_image_of_injective _ hinj]
    simpa using card_le_of_forall_natAbs_sub_le 0 n
      ((torusBall x n).image fun z i => (x i - z i).valMinAbs) fun w hw i => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
        simpa using (torusDist_le_iff x z n).1 ((mem_torusBall x z n).1 hz) i

variable {D L}

omit [NeZero L] in
/-- The least absolute value in a class is at most that of any of its members. -/
theorem natAbs_valMinAbs_intCast_le [NeZero L] (m : ℤ) :
    (m : ZMod L).valMinAbs.natAbs ≤ m.natAbs := by
  by_cases h : m * 2 ∈ Set.Ioc (-L : ℤ) L
  · rw [(ZMod.valMinAbs_spec (m : ZMod L) m).2 ⟨rfl, h⟩]
  · refine (ZMod.natAbs_valMinAbs_le _).trans ?_
    rw [Set.mem_Ioc] at h
    omega

/-- The ball of radius `n` about `u` is the cube of side `2 n + 1` centred at `u`. -/
theorem torusBall_eq_torusCube (u : Fin D → ZMod L) (n : ℕ) :
    torusBall u n = torusCube (fun i => u i - (n : ZMod L)) (2 * n + 1) := by
  ext v
  rw [mem_torusBall]
  simp only [torusCube, Finset.mem_image, Finset.mem_univ, true_and, torusDist, Finset.sup_le_iff,
    forall_const]
  refine ⟨fun h => ?_, ?_⟩
  · refine ⟨fun i => ⟨(((n : ℤ) - (u i - v i).valMinAbs)).toNat, by have := h i; omega⟩,
      funext fun i => ?_⟩
    have hi : (0 : ℤ) ≤ (n : ℤ) - (u i - v i).valMinAbs := by have := h i; omega
    have e : ((((n : ℤ) - (u i - v i).valMinAbs).toNat : ℕ) : ZMod L)
        = (((n : ℤ) - (u i - v i).valMinAbs : ℤ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]
    simp only [e, Int.cast_sub, Int.cast_natCast, ZMod.coe_valMinAbs]
    abel
  · rintro ⟨k, rfl⟩ i
    have e : u i - (u i - (n : ZMod L) + ((k i : ℕ) : ZMod L))
        = (((n : ℤ) - (k i : ℕ) : ℤ) : ZMod L) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      abel
    rw [e]
    refine (natAbs_valMinAbs_intCast_le _).trans ?_
    have := (k i).2
    omega

/-- The ball of radius `L` is the whole torus. -/
theorem torusBall_eq_univ (u : Fin D → ZMod L) : torusBall u L = Finset.univ :=
  Finset.eq_univ_of_forall fun v => (mem_torusBall u v L).2 <|
    Finset.sup_le fun _ _ => (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self L 2)

variable {d r : ℕ} {Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
  EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)} {T : (Fin D → ZMod L) → Finset (Fin D → ZMod L)}

/-- A term in a region inside the ball of radius `r` about its site is an operator on that ball. -/
theorem mem_operatorNet_torusBall (h : IsCommutingLocalProjectors T Q)
    (hT : ∀ v, T v ⊆ torusBall v r) (v : Fin D → ZMod L) :
    Q v ∈ operatorNet _ (fun _ => Fin d) (torusBall v r) :=
  mem_operatorNet_iff_support_subset.2
    ((h.support_subset v).trans (Finset.coe_subset.2 (hT v)))

/-- The projection onto a local ground space is the ground projection of the terms inside. -/
theorem starProjection_localGroundSpace_eq (h : IsCommutingLocalProjectors T Q)
    (S : Finset (Fin D → ZMod L)) :
    (localGroundSpace T Q S).starProjection
      = groundProjection Q h.commute (univ.filter fun i => T i ⊆ S) := by
  set s := univ.filter fun i => T i ⊆ S
  set p := groundProjection Q h.commute s with hp_def
  have hp : IsStarProjection p := isStarProjection_noncommProd h.isStarProjection h.commute s
  have hfix : ∀ v, p v = v ↔ ∀ i ∈ s, Q i v = 0 := fun v => by
    refine ⟨fun hv i hi => ?_, fun hv => ?_⟩
    · rw [← hv]
      exact DFunLike.congr_fun (mul_noncommProd_eq_zero h.isStarProjection h.commute hi) v
    · have hclosed : ∀ t ⊆ s, groundProjection Q h.commute t v = v := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [groundProjection]
        | insert i t hi ih =>
          intro ht
          rw [groundProjection, Finset.noncommProd_insert_of_notMem _ _ _ _ hi, mul_apply_eq_comp]
          erw [ih fun j hj => ht (Finset.mem_insert_of_mem hj)]
          simp [hv i (ht (Finset.mem_insert_self i t))]
      exact hclosed s subset_rfl
  obtain ⟨_, hU⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  have key : localGroundSpace T Q S = p.range := by
    ext v
    have hr : v ∈ p.range ↔ p v = v := by
      refine ⟨?_, fun hv => ⟨v, hv⟩⟩
      rintro ⟨w, rfl⟩
      exact DFunLike.congr_fun hp.isIdempotentElem.eq w
    rw [hr, hfix]
    simp [localGroundSpace, LinearMap.mem_ker, s]
  simp only [key]
  exact hU.symm

/-- The projection onto the common kernel is the ground projection of all the terms. -/
theorem starProjection_localGroundSpace_univ (h : IsCommutingLocalProjectors T Q) :
    (localGroundSpace T Q univ).starProjection = groundProjection Q h.commute univ := by
  rw [starProjection_localGroundSpace_eq h, Finset.filter_true_of_mem fun i _ => subset_univ _]

/-- The ground projection of a set of terms acts on the union of their balls. -/
theorem groundProjection_mem_operatorNet (h : IsCommutingLocalProjectors T Q)
    (hT : ∀ v, T v ⊆ torusBall v r) {S S' : Finset (Fin D → ZMod L)}
    (hS : ∀ i ∈ S, torusBall i r ⊆ S') :
    groundProjection Q h.commute S ∈ operatorNet _ (fun _ => Fin d) S' :=
  (operatorNet _ (fun _ => Fin d) S').toSubalgebra.toSubsemiring.toSubmonoid.noncommProd_mem S _ _
    fun i hi => show 1 - Q i ∈ operatorNet _ (fun _ => Fin d) S' from
      sub_mem (one_mem _) (monotone_operatorNet _ _ (hS i hi) (mem_operatorNet_torusBall h hT i))

/-- A term whose region is empty vanishes when all the terms have a common zero vector. -/
theorem eq_zero_of_region_eq_empty (h : IsCommutingLocalProjectors T Q)
    (hne : localGroundSpace T Q univ ≠ ⊥) {v : Fin D → ZMod L} (hv : T v = ∅) : Q v = 0 := by
  obtain ⟨M, hM⟩ := mem_operatorNet.1 (mem_operatorNet_iff_support_subset.2
    (hv ▸ h.support_subset v))
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h1 : M = M default default • 1 := Matrix.ext fun a b => by
    simp [Subsingleton.elim a default, Subsingleton.elim b default]
  have hQ : Q v = M default default •
      (1 : EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] _) := by
    rw [hM, ← localOpHom_apply, h1, map_smul, map_one]
    simp
  have h2 : Q v x = 0 := by simpa using (Submodule.mem_iInf _).1 hx v
  have h3 : M default default = 0 := by simpa [hQ, hx0] using h2
  rw [hQ, h3]
  exact ContinuousLinearMap.ext fun y => zero_smul ℂ y

/-- **Scalar compressions.** For terms in regions inside the balls of radius `r`, with topological
order up to `Lstar`, the compression of an operator on the ball of radius `R` to the ground
projection of the ball of radius `R + 4 r` is scalar. -/
theorem exists_compression_of_isTopologicallyOrdered (hT : ∀ v, T v ⊆ torusBall v r)
    {Lstar : ℝ} (h : IsTopologicallyOrdered r Q Lstar T) {R : ℕ}
    (hR : ((2 * (R + 2 * r) + 1 : ℕ) : ℝ) ≤ Lstar) (u : Fin D → ZMod L)
    {a : EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)}
    (ha : a ∈ operatorNet _ (fun _ => Fin d) (torusBall u R)) :
    ∃ c : ℂ, groundProjection Q h.1.commute (torusBall u (R + 4 * r)) * a
        * groundProjection Q h.1.commute (torusBall u (R + 4 * r))
      = c • groundProjection Q h.1.commute (torusBall u (R + 4 * r)) := by
  obtain ⟨h1, h2⟩ := h.2.2 (fun i => u i - ((R + 2 * r : ℕ) : ZMod L)) _ (Nat.le_add_left 1 _) hR
  set A := torusCube (fun i => u i - ((R + 2 * r : ℕ) : ZMod L)) (2 * (R + 2 * r) + 1)
  have hA : torusBall u (R + 2 * r) = A := torusBall_eq_torusCube u _
  set G := torusGeometry D L
  have hball : ∀ {x y : Fin D → ZMod L} {m n k : ℕ}, y ∈ torusBall x m → n + m ≤ k →
      torusBall y n ⊆ torusBall x k := fun {x y m n k} hy hk z hz => by
    have e1 := (G.mem_ball x m y).1 hy
    have e2 := (G.mem_ball y n z).1 hz
    exact (G.mem_ball x k z).2 ((G.dist_triangle x z y).trans (by omega))
  have hnear : ∀ {x y : Fin D → ZMod L} {n k : ℕ}, (∃ z ∈ torusBall y n, z ∈ torusBall x k) →
      y ∈ torusBall x (k + n) := fun {x y n k} ⟨z, hzy, hzx⟩ => by
    have e1 := (G.mem_ball y n z).1 hzy
    have e2 := (G.mem_ball x k z).1 hzx
    refine (G.mem_ball x (k + n) y).2 ((G.dist_triangle x y z).trans ?_)
    rw [G.dist_comm z y]
    omega
  obtain ⟨c, hc⟩ := h1 a (mem_operatorNet_iff_support_subset.1
    (monotone_operatorNet _ _ (hA ▸ G.ball_mono u (by omega : R ≤ R + 2 * r)) ha))
  rw [starProjection_localGroundSpace_univ h.1] at hc
  refine ⟨c, local_compression_eq h.1.isStarProjection h.1.commute (s := torusBall u (R + r))
    (G.ball_mono u (by omega : R + r ≤ R + 4 * r)) (fun i hi => ?_) hc ?_⟩
  · exact commute_of_mem_operatorNet (Finset.disjoint_left.2 fun z hzi hz => hi (hnear ⟨z, hzi, hz⟩))
      (mem_operatorNet_torusBall h.1 hT i) ha
  intro x hx hx0
  replace hx : x = groundProjection Q h.1.commute (torusBall u (R + r)) * (a - c • 1)
      * groundProjection Q h.1.commute (torusBall u (R + r)) := hx
  replace hx0 : x * groundProjection Q h.1.commute univ = 0 := hx0
  change x * groundProjection Q h.1.commute (torusBall u (R + 4 * r)) = 0
  have hps := groundProjection_mem_operatorNet h.1 hT (S := torusBall u (R + r))
    (S' := A) fun i hi => hA ▸ hball hi (by omega)
  have hxmem : x ∈ operatorNet _ (fun _ => Fin d) A := hx ▸
    mul_mem (mul_mem hps (sub_mem (monotone_operatorNet _ _
      (hA ▸ G.ball_mono u (by omega : R ≤ R + 2 * r)) ha) (SMulMemClass.smul_mem _ (one_mem _)))) hps
  obtain ⟨M, rfl⟩ := mem_operatorNet.1 hxmem
  rw [← starProjection_localGroundSpace_univ h.1] at hx0
  have hxB := mul_starProjection_eq_zero_of_ker_eq h2 hx0
  -- the terms whose regions lie near `A` annihilate the ground space of the large ball
  set GB := localGroundSpace T Q (A.biUnion (torusBall · r))
  have hle : GB.starProjection * groundProjection Q h.1.commute (torusBall u (R + 4 * r)) =
      groundProjection Q h.1.commute (torusBall u (R + 4 * r)) := by
    refine ContinuousLinearMap.ext fun v => Submodule.starProjection_eq_self_iff.2 ?_
    simp only [GB, localGroundSpace, Submodule.mem_iInf]
    intro i hi
    rcases (T i).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · simp [eq_zero_of_region_eq_empty h.1 h.2.1 he]
    obtain ⟨z, hz, hzy⟩ := Finset.mem_biUnion.1 (hi hy)
    have hiB : i ∈ torusBall u (R + 4 * r) := G.ball_mono u (by omega : R + 2 * r + r + r ≤ _)
      (hnear ⟨y, hT i hy, hball (hA.symm.subset hz) (by omega) hzy⟩)
    exact DFunLike.congr_fun (mul_noncommProd_eq_zero h.1.isStarProjection h.1.commute hiB) v
  rw [← hle, ← mul_assoc, hxB, zero_mul]

end LatticeDynamics
