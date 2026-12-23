/-
Reduced Khovanov homology depends only on the component of the marked arc.
-/
import Canon.Khovanov.Reduced
import Canon.Lemmas.Homology.InvolutionQuotient
import Canon.Lemmas.Khovanov.LeeCrossingHomotopy
import Canon.Lemmas.Khovanov.MarkedPointModTwo
import Canon.Lemmas.Khovanov.PlanarWeightedCube
import Canon.Lemmas.Khovanov.WeightedMatch
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Lee.Pattern

/-!
# Sliding the marked point along a component

Let `F q` be the chains of Lee's complex supported on the generators of degree at least `q` and
congruent to `q` modulo `4`; it is a subcomplex.  The change of label `τ p` of the circle through an
arc `p` maps `F (q + 2)` into `F q`, and the quotient is the part of degree `q` of the reduced
Khovanov complex marked at `p`.  At a crossing the sum of the changes of label at the two ends of a
strand is null-homotopic by the reverse edge map, which changes the degree by two.  Hence the
reduced Khovanov homology over any commutative ring is, in every bidegree, the same for the
arcs of one component.

## Main results

* `KhovanovB.nonempty_reducedBracketHomology_equiv_cycles`: reduced homology as the homology of
  `F q / τ p (F (q + 2))`.
* `KhovanovB.nonempty_reducedHomology_equiv_of_edgeComponent`: arcs of one component have
  isomorphic reduced homologies.
-/

namespace KhovanovB

open Diagram CubeCommutes
open ReidemeisterII (Gen)

universe u

variable (R : Type u) [CommRing R] (D : PD)

/-- The chains of height `i` supported in degrees at least `q` and congruent to `q` modulo `4`. -/
def classPiece (q i : ℤ) : Submodule R (Gen D.Circle → R) where
  carrier := {f | ∀ x, f x ≠ 0 → CubeDegree.height x = i ∧ q ≤ CubeDegree.qDegree x ∧
    (CubeDegree.qDegree x - q) % 4 = 0}
  add_mem' := by
    intro f g hf hg x hx
    by_cases h : f x = 0
    · exact hg x (by simpa [h] using hx)
    · exact hf x h
  zero_mem' := fun x hx => absurd rfl hx
  smul_mem' := fun r f hf x hx => hf x fun h => hx (by simp [h])

/-- Lee's differential on the labelled states, with coefficients in `R`. -/
def leeEnd : Module.End R (Gen D.Circle → R) :=
  ((planarLeeCube D).map fun z : ℤ => (z : R)).vecMulLinear

/-- The change of the label of the circle through the arc `a`. -/
def labelFlip (a : D.Edge) : Module.End R (Gen D.Circle → R) :=
  LinearMap.funLeft R R (CubeDegree.flip D.circleOf a)

/-- The reverse edge map at the crossing `c` with the sign of the edge. -/
def reverseEnd (c : D.Crossing) : Module.End R (Gen D.Circle → R) :=
  ((LeeCube.reverseLee D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2)) c).map
    fun z : ℤ => (z : R)).vecMulLinear

variable {R D}

/-- The value of a change of label. -/
theorem labelFlip_apply (a : D.Edge) (f : Gen D.Circle → R) (x : Gen D.Circle) :
    labelFlip R D a f x = f (CubeDegree.flip D.circleOf a x) :=
  rfl

/-- A change of label is an involution. -/
theorem labelFlip_labelFlip (a : D.Edge) (f : Gen D.Circle → R) :
    labelFlip R D a (labelFlip R D a f) = f :=
  funext fun x => congrArg f (CubeDegree.flip_flip D.circleOf a x)

/-- Lee's differential squares to zero. -/
theorem leeEnd_sq (f : Gen D.Circle → R) : leeEnd R D (leeEnd R D f) = 0 := by
  have h := (isLeeCube_planar D (fun _ => 0) fun s C => by
    simp [CircleWeight.circleWeight]).sq
  have h' := congrArg (Int.castRingHom R).mapMatrix h
  rw [map_mul, map_zero] at h'
  show Matrix.vecMul (Matrix.vecMul f _) _ = 0
  rw [Matrix.vecMul_vecMul, show ((planarLeeCube D).map fun z : ℤ => (z : R)) *
    ((planarLeeCube D).map fun z : ℤ => (z : R)) = 0 from h', Matrix.vecMul_zero]

/-- A change of label commutes with Lee's differential. -/
theorem labelFlip_leeEnd (a : D.Edge) (f : Gen D.Circle → R) :
    labelFlip R D a (leeEnd R D f) = leeEnd R D (labelFlip R D a f) := by
  funext y
  simp only [labelFlip_apply, leeEnd, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
    Matrix.map_apply, planarLeeCube, Matrix.of_apply]
  rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (CubeDegree.flip_flip D.circleOf a))]
  refine Finset.sum_congr rfl fun x _ => ?_
  show f (CubeDegree.flip D.circleOf a x) * ((CubeCommutes.cubeIncidence D.circleOf _ _ _ _
    (CubeDegree.flip D.circleOf a x) (CubeDegree.flip D.circleOf a y) : ℤ) : R) = _
  rw [CubeDegree.cubeIncidence_flip D.circleOf _ _
    (mergeOrSplit_planar D.isPlanar) LeeCube.leeMul LeeCube.leeComul (by decide) (by decide)
    (by decide) (by decide) a]

/-- A change of label is the map of its matrix. -/
theorem flipMatrix_vecMul (a : D.Edge) (f : Gen D.Circle → R) :
    Matrix.vecMul f ((LeeCube.flipMatrix D.circleOf a).map fun z : ℤ => (z : R)) =
      labelFlip R D a f := by
  funext y
  rw [Matrix.vecMul, dotProduct, labelFlip_apply,
    Finset.sum_eq_single (CubeDegree.flip D.circleOf a y) ?_
      fun h => absurd (Finset.mem_univ _) h]
  · simp [LeeCube.flipMatrix, CubeDegree.flip_flip]
  · intro x _ hx
    have : CubeDegree.flip D.circleOf a x ≠ y := fun h => hx (by rw [← h, CubeDegree.flip_flip])
    simp [LeeCube.flipMatrix, this]

/-- At a crossing the changes of label at the ends `0` and `2` add up to a null-homotopic map. -/
theorem labelFlip_add (c : D.Crossing) (f : Gen D.Circle → R) :
    labelFlip R D (D.edgeOf (c, 0)) f + labelFlip R D (D.edgeOf (c, 2)) f =
      leeEnd R D (reverseEnd R D c f) + reverseEnd R D c (leeEnd R D f) := by
  have h := congrArg (Int.castRingHom R).mapMatrix (LeeCube.reverseLee_homotopy
    (circleOf := D.circleOf) (p := fun k => D.edgeOf (k, 0)) (q := fun k => D.edgeOf (k, 2))
    D.circleOf_surjective (mergeOrSplit_planar D.isPlanar) c)
  rw [map_add, map_add, map_mul, map_mul] at h
  have h' := congrArg (Matrix.vecMul f) h
  simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, RingHom.mapMatrix_apply] at h'
  rw [add_comm (leeEnd R D _)]
  exact ((congrArg₂ (· + ·) (flipMatrix_vecMul _ f) (flipMatrix_vecMul _ f)).symm.trans h'.symm)

/-- At a crossing the changes of label at the ends `1` and `3` add up to those at `0` and `2`. -/
theorem labelFlip_add_eq (c : D.Crossing) (f : Gen D.Circle → R) :
    labelFlip R D (D.edgeOf (c, 1)) f + labelFlip R D (D.edgeOf (c, 3)) f =
      labelFlip R D (D.edgeOf (c, 0)) f + labelFlip R D (D.edgeOf (c, 2)) f := by
  funext x
  obtain ⟨s, ℓ⟩ := x
  have hfl : ∀ {d d' : D.Dart}, D.dartCircle s d = D.dartCircle s d' →
      labelFlip R D (D.edgeOf d) f ⟨s, ℓ⟩ = labelFlip R D (D.edgeOf d') f ⟨s, ℓ⟩ := by
    intro d d' h
    simp only [labelFlip_apply, CubeDegree.flip, D.circleOf_edgeOf, h]
  have hc := fun i => hfl (D.dartCircle_smooth s (c, i))
  have h0 := hc 0
  have h2 := hc 2
  simp only [PD.smooth] at h0 h2
  have hov : D.isOver (c, 2) = D.isOver (c, 0) := by
    rw [D.isOver_eq, D.isOver_eq]
    rfl
  rw [hov] at h2
  have e1 : (0 : ZMod 4) + 1 = 1 := by decide
  have e2 : (0 : ZMod 4) - 1 = 3 := by decide
  have e3 : (2 : ZMod 4) + 1 = 3 := by decide
  have e4 : (2 : ZMod 4) - 1 = 1 := by decide
  simp only [Pi.add_apply]
  split_ifs at h0 h2 with h
  · rw [e1] at h0; rw [e3] at h2; rw [h0, h2]
  · rw [e2] at h0; rw [e4] at h2; rw [h0, h2, add_comm]

/-- A change of label from `1` to `x` lowers the degree by two, the other raises it by two. -/
theorem qDegree_labelFlip (a : D.Edge) (x : Gen D.Circle) :
    CubeDegree.qDegree (CubeDegree.flip D.circleOf a x) =
      CubeDegree.qDegree x + if x.2 (D.circleOf x.1 a) then 2 else -2 := by
  obtain ⟨s, ℓ⟩ := x
  have h := EnhancedState.qDegree_update D s ℓ (D.circleOf s a)
  rw [qDegree_eq_cube, qDegree_eq_cube] at h
  have h' : CubeDegree.qDegree (⟨s, Function.update ℓ (D.circleOf s a) true⟩ : Gen D.Circle) =
      CubeDegree.qDegree (⟨s, Function.update ℓ (D.circleOf s a) false⟩ : Gen D.Circle) - 2 := h
  cases hl : ℓ (D.circleOf s a)
  · have e : Function.update ℓ (D.circleOf s a) false = ℓ := by
      rw [← hl, Function.update_eq_self]
    rw [e] at h'
    simp only [CubeDegree.flip, hl, Bool.not_false, Bool.false_eq_true, if_false]
    omega
  · have e : Function.update ℓ (D.circleOf s a) true = ℓ := by
      rw [← hl, Function.update_eq_self]
    rw [e] at h'
    simp only [CubeDegree.flip, hl, Bool.not_true, if_true]
    omega

/-- A matrix moves the height and the degrees of supports by those of its nonzero entries. -/
theorem vecMul_mem_classPiece {M : Matrix (Gen D.Circle) (Gen D.Circle) ℤ} {q q' i i' : ℤ}
    (h : ∀ x y, M x y ≠ 0 → CubeDegree.height x = i → q ≤ CubeDegree.qDegree x →
      (CubeDegree.qDegree x - q) % 4 = 0 → CubeDegree.height y = i' ∧ q' ≤ CubeDegree.qDegree y ∧
        (CubeDegree.qDegree y - q') % 4 = 0)
    {f : Gen D.Circle → R} (hf : f ∈ classPiece R D q i) :
    Matrix.vecMul f (M.map fun z : ℤ => (z : R)) ∈ classPiece R D q' i' := by
  intro y hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨h1, h2, h3⟩ := hf x (left_ne_zero_of_mul hx)
  refine h x y (fun h0 => right_ne_zero_of_mul hx ?_) h1 h2 h3
  simp [h0]

/-- The degrees along an entry of Lee's matrix. -/
theorem degree_of_planarLeeCube_ne_zero {x y : Gen D.Circle} (h : planarLeeCube D x y ≠ 0) :
    CubeDegree.height y = CubeDegree.height x + 1 ∧
      (CubeDegree.qDegree y = CubeDegree.qDegree x ∨
        CubeDegree.qDegree y = CubeDegree.qDegree x + 4) :=
  CubeDegree.qDegree_of_cubeIncidence_ne_zero D.circleOf _ _ D.circleOf_surjective
    (mergeOrSplit_planar D.isPlanar) LeeCube.leeMul LeeCube.leeComul (by decide) (by decide) h

/-- Lee's differential keeps the classes of degrees. -/
theorem leeEnd_mem_classPiece {q i : ℤ} {f : Gen D.Circle → R} (hf : f ∈ classPiece R D q i) :
    leeEnd R D f ∈ classPiece R D q (i + 1) :=
  vecMul_mem_classPiece (fun x y h h1 h2 h3 => by
    obtain ⟨e1, e2⟩ := degree_of_planarLeeCube_ne_zero h
    omega) hf

/-- The reverse edge map lowers the height by one and the degree by at most two. -/
theorem reverseEnd_mem_classPiece (c : D.Crossing) {q i : ℤ} {f : Gen D.Circle → R}
    (hf : f ∈ classPiece R D (q + 2) i) : reverseEnd R D c f ∈ classPiece R D q (i - 1) :=
  vecMul_mem_classPiece (fun x y h h1 h2 h3 => by
    obtain ⟨e1, e2⟩ := LeeCube.degree_of_reverseLee_ne_zero D.circleOf_surjective
      (mergeOrSplit_planar D.isPlanar) h
    omega) hf

/-- A change of label lowers the degree by at most two. -/
theorem labelFlip_mem_classPiece (a : D.Edge) {q i : ℤ} {f : Gen D.Circle → R}
    (hf : f ∈ classPiece R D (q + 2) i) : labelFlip R D a f ∈ classPiece R D q i := by
  intro y hy
  obtain ⟨h1, h2, h3⟩ := hf _ hy
  have h4 := qDegree_labelFlip a y
  rw [show CubeDegree.height (CubeDegree.flip D.circleOf a y) = CubeDegree.height y from rfl] at h1
  split_ifs at h4 <;> omega

/-- The hypotheses of `InvolutionQuotient` at the ends `0` and `2` of a crossing. -/
theorem hyp_ends (c : D.Crossing) (q : ℤ) :
    InvolutionQuotient.Hyp (leeEnd R D) (reverseEnd R D c) (labelFlip R D (D.edgeOf (c, 0)))
      (labelFlip R D (D.edgeOf (c, 2))) (classPiece R D (q + 2)) (classPiece R D q) where
  sq := leeEnd_sq
  inv_left := labelFlip_labelFlip _
  inv_right := labelFlip_labelFlip _
  comm_left := labelFlip_leeEnd _
  comm_right := labelFlip_leeEnd _
  homotopy := labelFlip_add c
  homotopy_mem _ _ := reverseEnd_mem_classPiece c
  left_mem _ _ := labelFlip_mem_classPiece _
  right_mem _ _ := labelFlip_mem_classPiece _

/-- The hypotheses of `InvolutionQuotient` at the ends `1` and `3` of a crossing. -/
theorem hyp_ends' (c : D.Crossing) (q : ℤ) :
    InvolutionQuotient.Hyp (leeEnd R D) (reverseEnd R D c) (labelFlip R D (D.edgeOf (c, 1)))
      (labelFlip R D (D.edgeOf (c, 3))) (classPiece R D (q + 2)) (classPiece R D q) where
  sq := leeEnd_sq
  inv_left := labelFlip_labelFlip _
  inv_right := labelFlip_labelFlip _
  comm_left := labelFlip_leeEnd _
  comm_right := labelFlip_leeEnd _
  homotopy f := (labelFlip_add_eq c f).trans (labelFlip_add c f)
  homotopy_mem _ _ := reverseEnd_mem_classPiece c
  left_mem _ _ := labelFlip_mem_classPiece _
  right_mem _ _ := labelFlip_mem_classPiece _

/-- The chains of the reduced complex as chains on the labelled states. -/
def extendReduced (p : D.Edge) : (ReducedState D p → R) →ₗ[R] (Gen D.Circle → R) where
  toFun z g := if h : g.2 (D.circleOf g.1 p) = false then
    z ⟨(EnhancedState.equivSigma D).symm g, h⟩ else 0
  map_add' f g := by
    funext x
    by_cases h : x.2 (D.circleOf x.1 p) = false
    · simp only [h, dif_pos, Pi.add_apply]
      rfl
    · simp [h]
  map_smul' r f := by
    funext x
    by_cases h : x.2 (D.circleOf x.1 p) = false
    · simp only [h, dif_pos, Pi.smul_apply, RingHom.id_apply]
      rfl
    · simp [h]

/-- The part of degree `j` of a chain, read on the reduced complex. -/
def restrictReduced (p : D.Edge) (j : ℤ) : (Gen D.Circle → R) →ₗ[R] (ReducedState D p → R) where
  toFun v x := if x.1.qDegree - 1 = j then v (EnhancedState.equivSigma D x.1) else 0
  map_add' f g := by
    funext x
    by_cases h : x.1.qDegree - 1 = j <;> simp [h]
  map_smul' r f := by
    funext x
    by_cases h : x.1.qDegree - 1 = j <;> simp [h]

variable {p : D.Edge} {i j : ℤ}

/-- The restriction of a chain of the class lies in the piece. -/
theorem restrictReduced_mem {v : Gen D.Circle → R} (hv : v ∈ classPiece R D (j + 1) i) :
    restrictReduced p j v ∈ reducedPiece R D p i j := by
  intro x hx
  simp only [restrictReduced, LinearMap.coe_mk, AddHom.coe_mk] at hx
  split_ifs at hx with h
  · exact ⟨(height_eq_cube x.1).trans (hv _ hx).1, h⟩
  · exact absurd rfl hx

/-- The extension of a reduced chain lies in the class. -/
theorem extendReduced_mem {z : ReducedState D p → R} (hz : z ∈ reducedPiece R D p i j) :
    extendReduced p z ∈ classPiece R D (j + 1) i := by
  intro g hg
  simp only [extendReduced, LinearMap.coe_mk, AddHom.coe_mk] at hg
  split_ifs at hg with h
  · obtain ⟨h1, h2⟩ := hz _ hg
    rw [height_eq_cube, Equiv.apply_symm_apply] at h1
    rw [qDegree_eq_cube, Equiv.apply_symm_apply] at h2
    omega
  · exact absurd rfl hg

/-- Restriction undoes extension. -/
theorem restrictReduced_extendReduced {z : ReducedState D p → R}
    (hz : z ∈ reducedPiece R D p i j) : restrictReduced p j (extendReduced p z) = z := by
  funext x
  simp only [restrictReduced, extendReduced, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h1 h2
  · rfl
  · exact absurd x.2 h2
  · by_contra hne
    exact h1 (hz x (Ne.symm hne)).2

/-- The image of the change of label dies in the reduced complex. -/
theorem restrictReduced_labelFlip {v : Gen D.Circle → R}
    (hv : v ∈ classPiece R D (j + 1 + 2) i) : restrictReduced p j (labelFlip R D p v) = 0 := by
  funext x
  simp only [restrictReduced, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, labelFlip_apply]
  split_ifs with h
  · by_contra hne
    have h1 := (hv _ hne).2.1
    have hq := qDegree_labelFlip p (EnhancedState.equivSigma D x.1)
    rw [if_neg (show ¬ (EnhancedState.equivSigma D x.1).2
      (D.circleOf (EnhancedState.equivSigma D x.1).1 p) = true from fun e => by
        exact Bool.false_ne_true (x.2.symm.trans e)), ← qDegree_eq_cube] at hq
    omega
  · rfl

/-- What dies in the reduced complex is in the image of the change of label. -/
theorem mem_map_of_restrictReduced_eq_zero {v : Gen D.Circle → R}
    (hv : v ∈ classPiece R D (j + 1) i) (h0 : restrictReduced p j v = 0) :
    v ∈ Submodule.map (labelFlip R D p) (classPiece R D (j + 1 + 2) i) := by
  refine ⟨labelFlip R D p v, fun g hg => ?_, labelFlip_labelFlip p v⟩
  rw [labelFlip_apply] at hg
  obtain ⟨h1, h2, h3⟩ := hv _ hg
  obtain ⟨w, rfl⟩ : ∃ w, CubeDegree.flip D.circleOf p w = g :=
    ⟨_, CubeDegree.flip_flip D.circleOf p g⟩
  rw [CubeDegree.flip_flip] at h1 h2 h3 hg
  refine ⟨h1, ?_⟩
  have hq := qDegree_labelFlip p w
  cases hl : w.2 (D.circleOf w.1 p)
  · have hne : CubeDegree.qDegree w ≠ j + 1 := fun e => hg (by
      have := congrFun h0 ⟨(EnhancedState.equivSigma D).symm w, hl⟩
      simp only [restrictReduced, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.apply_symm_apply] at this
      rwa [if_pos] at this
      rw [qDegree_eq_cube, Equiv.apply_symm_apply, e]
      ring)
    rw [hl, if_neg Bool.false_ne_true] at hq
    omega
  · rw [hl, if_pos rfl] at hq
    omega

/-- Restriction carries Lee's differential to the differential of the reduced complex. -/
theorem restrictReduced_leeEnd {v : Gen D.Circle → R} (hv : v ∈ classPiece R D (j + 1) i) :
    restrictReduced p j (leeEnd R D v) = reducedDifferential R D p (restrictReduced p j v) := by
  funext y
  simp only [restrictReduced, leeEnd, reducedDifferential, Matrix.vecMulLinear_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply]
  rw [← (EnhancedState.equivSigma D).sum_comp]
  have hinc : ∀ x : ReducedState D p, reducedIncidence D p x y =
      if y.1.qDegree = x.1.qDegree then
        planarLeeCube D (EnhancedState.equivSigma D x.1) (EnhancedState.equivSigma D y.1)
      else 0 := fun x => cubeIncidence_mul_eq D x.1 y.1
  by_cases hy : y.1.qDegree - 1 = j
  · rw [if_pos hy]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun (x : ReducedState D p) _ =>
      show v (EnhancedState.equivSigma D x.1) * (planarLeeCube D (EnhancedState.equivSigma D x.1)
          (EnhancedState.equivSigma D y.1) : R) = _ from ?_)
    · refine (Finset.sum_subset (Finset.subset_univ
        (Finset.univ.map ⟨fun x : ReducedState D p => x.1, Subtype.val_injective⟩))
          fun x _ hx => ?_).symm.trans (Finset.sum_map _ _ _)
      by_contra hne
      have hl : x.label (D.circleOf x.state p) = true := by
        by_contra hl
        exact hx (Finset.mem_map.2 ⟨⟨x, eq_false_of_ne_true hl⟩, Finset.mem_univ _, rfl⟩)
      have hL : planarLeeCube D (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y.1) ≠
          0 := fun h0 => right_ne_zero_of_mul hne (by simp [h0])
      have hq1 := (hv _ (left_ne_zero_of_mul hne)).2.1
      have hflip : planarLeeCube D (CubeDegree.flip D.circleOf p (EnhancedState.equivSigma D x))
          (CubeDegree.flip D.circleOf p (EnhancedState.equivSigma D y.1)) ≠ 0 := by
        simpa only [planarLeeCube, Matrix.of_apply, CubeDegree.cubeIncidence_flip D.circleOf _ _
          (mergeOrSplit_planar D.isPlanar) LeeCube.leeMul LeeCube.leeComul (by decide) (by decide)
          (by decide) (by decide) p] using hL
      obtain ⟨-, h1⟩ := degree_of_planarLeeCube_ne_zero hflip
      rw [qDegree_labelFlip, qDegree_labelFlip,
        if_pos (show (EnhancedState.equivSigma D x).2
          (D.circleOf (EnhancedState.equivSigma D x).1 p) = true from hl),
        if_neg (show ¬ (EnhancedState.equivSigma D y.1).2
          (D.circleOf (EnhancedState.equivSigma D y.1).1 p) = true from fun e =>
            Bool.false_ne_true (y.2.symm.trans e)), ← qDegree_eq_cube y.1] at h1
      omega
    · rw [hinc]
      by_cases hx : x.1.qDegree - 1 = j
      · rw [if_pos hx, if_pos (by omega)]
      · rw [if_neg hx, zero_mul]
        by_contra hne
        obtain ⟨-, h1, -⟩ := hv _ (left_ne_zero_of_mul hne)
        have hL : planarLeeCube D (EnhancedState.equivSigma D x.1)
            (EnhancedState.equivSigma D y.1) ≠ 0 :=
          fun h0 => right_ne_zero_of_mul hne (by simp [h0])
        obtain ⟨-, h2⟩ := degree_of_planarLeeCube_ne_zero hL
        rw [← qDegree_eq_cube] at h1
        rw [← qDegree_eq_cube, ← qDegree_eq_cube] at h2
        omega
  · rw [if_neg hy]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    rw [hinc]
    by_cases hx : x.1.qDegree - 1 = j
    · rw [if_neg (show ¬ y.1.qDegree = x.1.qDegree from by omega), Int.cast_zero, mul_zero]
    · rw [if_neg hx, zero_mul]

variable (R D) in
/-- **Reduced homology as the homology of a quotient of Lee's complex.**  In height `i` and degree
`j` it is the homology of the chains of the class of `j + 1` modulo the changed chains of the class
of `j + 3`. -/
theorem nonempty_reducedBracketHomology_equiv_cycles (p : D.Edge) (i j : ℤ) :
    Nonempty ((↥(InvolutionQuotient.cycles (leeEnd R D) (labelFlip R D p)
        (classPiece R D (j + 1 + 2)) (classPiece R D (j + 1)) i) ⧸
      (InvolutionQuotient.boundaries (leeEnd R D) (labelFlip R D p)
        (classPiece R D (j + 1 + 2)) (classPiece R D (j + 1)) i).submoduleOf
      (InvolutionQuotient.cycles (leeEnd R D) (labelFlip R D p)
        (classPiece R D (j + 1 + 2)) (classPiece R D (j + 1)) i)) ≃ₗ[R]
      reducedBracketHomology R D p i j) := by
  let Z := InvolutionQuotient.cycles (leeEnd R D) (labelFlip R D p)
    (classPiece R D (j + 1 + 2)) (classPiece R D (j + 1)) i
  let C := LinearMap.ker (reducedDifferential R D p) ⊓ reducedPiece R D p i j
  have hcyc : ∀ v ∈ Z, restrictReduced p j v ∈ C := by
    rintro v ⟨hy, u, hu, hua⟩
    refine ⟨?_, restrictReduced_mem hy⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← restrictReduced_leeEnd hy, ← hua,
      restrictReduced_labelFlip hu]
  let Φ : Z →ₗ[R] reducedBracketHomology R D p i j :=
    (Submodule.mkQ _).comp ((restrictReduced p j).restrict hcyc)
  have hsurj : Function.Surjective Φ := by
    intro c
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ c
    have hmem : extendReduced p z ∈ Z := by
      refine ⟨extendReduced_mem hz.2, ?_⟩
      refine mem_map_of_restrictReduced_eq_zero (leeEnd_mem_classPiece (extendReduced_mem hz.2)) ?_
      rw [restrictReduced_leeEnd (extendReduced_mem hz.2), restrictReduced_extendReduced hz.2]
      exact hz.1
    exact ⟨⟨_, hmem⟩, congrArg (Submodule.mkQ _)
      (Subtype.ext (restrictReduced_extendReduced hz.2))⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans (Φ.quotKerEquivOfSurjective hsurj)⟩
  ext ⟨v, hv⟩
  rw [LinearMap.mem_ker]
  refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
  show v ∈ InvolutionQuotient.boundaries (leeEnd R D) (labelFlip R D p)
      (classPiece R D (j + 1 + 2)) (classPiece R D (j + 1)) i ↔
    restrictReduced p j v ∈ (reducedPiece R D p (i - 1) j).map (reducedDifferential R D p)
  constructor
  · intro h
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    refine ⟨restrictReduced p j y, restrictReduced_mem hy, ?_⟩
    rw [map_add (restrictReduced p j), restrictReduced_labelFlip hx, add_zero,
      restrictReduced_leeEnd hy]
  · rintro ⟨w, hw, hwv⟩
    have hdw := leeEnd_mem_classPiece (extendReduced_mem hw)
    rw [sub_add_cancel] at hdw
    have hrest : v - leeEnd R D (extendReduced p w) ∈
        Submodule.map (labelFlip R D p) (classPiece R D (j + 1 + 2) i) := by
      refine mem_map_of_restrictReduced_eq_zero (sub_mem hv.1 hdw) ?_
      rw [map_sub, restrictReduced_leeEnd (extendReduced_mem hw),
        restrictReduced_extendReduced hw, hwv, sub_self]
    have h := Submodule.add_mem_sup
      (Submodule.mem_map_of_mem (f := leeEnd R D) (extendReduced_mem hw)) hrest
    rwa [add_sub_cancel] at h

/-- The reduced homologies at two arcs with hypotheses of `InvolutionQuotient` are isomorphic. -/
theorem nonempty_reducedBracketHomology_equiv_of_hyp {a b : D.Edge} {H : Module.End R (Gen D.Circle → R)}
    (h : ∀ q, InvolutionQuotient.Hyp (leeEnd R D) H (labelFlip R D a) (labelFlip R D b)
      (classPiece R D (q + 2)) (classPiece R D q)) (i j : ℤ) :
    Nonempty (reducedBracketHomology R D a i j ≃ₗ[R] reducedBracketHomology R D b i j) := by
  obtain ⟨e₁⟩ := nonempty_reducedBracketHomology_equiv_cycles R D a i j
  obtain ⟨e⟩ := (h (j + 1)).nonempty_linearEquiv i
  obtain ⟨e₂⟩ := nonempty_reducedBracketHomology_equiv_cycles R D b i j
  exact ⟨(e₁.symm.trans e).trans e₂⟩

/-- The two ends of a strand at a crossing have isomorphic reduced homologies. -/
theorem nonempty_reducedBracketHomology_equiv_opp (d : D.Dart) (i j : ℤ) :
    Nonempty (reducedBracketHomology R D (D.edgeOf (D.opp d)) i j ≃ₗ[R]
      reducedBracketHomology R D (D.edgeOf d) i j) := by
  obtain ⟨c, k⟩ := d
  have h02 := nonempty_reducedBracketHomology_equiv_of_hyp (R := R) (hyp_ends c) i j
  have h13 := nonempty_reducedBracketHomology_equiv_of_hyp (R := R) (hyp_ends' c) i j
  show Nonempty (reducedBracketHomology R D (D.edgeOf (c, k + 2)) i j ≃ₗ[R]
    reducedBracketHomology R D (D.edgeOf (c, k)) i j)
  obtain ⟨e⟩ := h02
  obtain ⟨e'⟩ := h13
  have h20 : (2 : ZMod 4) + 2 = 0 := by decide
  have h31 : (3 : ZMod 4) + 2 = 1 := by decide
  have h02' : (0 : ZMod 4) + 2 = 2 := by decide
  have h13' : (1 : ZMod 4) + 2 = 3 := by decide
  fin_cases k
  · show Nonempty (reducedBracketHomology R D (D.edgeOf (c, (0 : ZMod 4) + 2)) i j ≃ₗ[R] _)
    rw [h02']
    exact ⟨e.symm⟩
  · show Nonempty (reducedBracketHomology R D (D.edgeOf (c, (1 : ZMod 4) + 2)) i j ≃ₗ[R] _)
    rw [h13']
    exact ⟨e'.symm⟩
  · show Nonempty (reducedBracketHomology R D (D.edgeOf (c, (2 : ZMod 4) + 2)) i j ≃ₗ[R] _)
    rw [h20]
    exact ⟨e⟩
  · show Nonempty (reducedBracketHomology R D (D.edgeOf (c, (3 : ZMod 4) + 2)) i j ≃ₗ[R] _)
    rw [h31]
    exact ⟨e'⟩

variable (R) in
/-- **Arcs of one component have isomorphic reduced homologies**, in every bidegree and over every
commutative ring. -/
theorem nonempty_reducedHomology_equiv_of_edgeComponent (o : D.Orientation) {a b : D.Edge}
    (h : D.edgeComponent a = D.edgeComponent b) (i j : ℤ) :
    Nonempty (reducedHomology R D o a i j ≃ₗ[R] reducedHomology R D o b i j) := by
  have key : ∀ i j, Nonempty (reducedBracketHomology R D a i j ≃ₗ[R]
      reducedBracketHomology R D b i j) := by
    intro i j
    rcases a with ⟨⟨d⟩⟩ | l <;> rcases b with ⟨⟨d'⟩⟩ | l'
    · have hiff := D.eq_of_componentOf_eq
        (fun x => Nonempty (reducedBracketHomology R D (D.edgeOf d) i j ≃ₗ[R]
          reducedBracketHomology R D (D.edgeOf x) i j))
        (fun x => by rw [D.edgeOf_edge])
        (fun x => propext ⟨fun ⟨e⟩ => (nonempty_reducedBracketHomology_equiv_opp x i j).map
            e.trans, fun ⟨e⟩ => (nonempty_reducedBracketHomology_equiv_opp x i j).map
            fun e' => e.trans e'.symm⟩) h
      exact hiff.mp ⟨LinearEquiv.refl _ _⟩
    · exact absurd h (by exact Sum.inl_ne_inr)
    · exact absurd h (by exact Sum.inr_ne_inl)
    · obtain rfl := Sum.inr_injective h
      have : ∀ x : D.Edge, Nonempty (reducedBracketHomology R D x i j ≃ₗ[R]
          reducedBracketHomology R D x i j) := fun x => ⟨LinearEquiv.refl _ _⟩
      exact this _
  exact key _ _

end KhovanovB
