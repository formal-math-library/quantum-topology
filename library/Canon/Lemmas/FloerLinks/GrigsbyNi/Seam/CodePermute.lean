/-
The crossings of a strand code numbered in another order.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.CodeReverse
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.TopAlgebra
import Mathlib.RingTheory.Ideal.Maps

/-!
# Strand codes with the crossings in another order

For a permutation `π` of the crossings the code `S.permute π` has as crossing `i` the crossing
`π i` of `S`.  Its states are those of `S` read along `π`, with the same circles, so the ideals
of the top algebra correspond and the two top dimensions agree, the signs of the edges changing
by a sign of the states.

## Main results

* `FloerLinks.GrigsbyNi.Seam.StrandCode.permute`, `rel_permute_iff`.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.rename_mem_topIdeal_permute`.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.topDim_permute`, `isBounded_permute`.
-/

open KhovanovB KhovanovB.CircleWeight Function Relation MvPolynomial

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam.StrandCode

variable {n m : ℕ} (S : StrandCode n m) (π : Equiv.Perm (Fin m))

/-- The node of the reordered code that is a given node: the crossing `π i` becomes `i`. -/
def permuteNode : Node n m ≃ Node n m :=
  (Equiv.refl _).sumCongr (π.symm.prodCongr (Equiv.refl _))

/-- A meeting keeps its number. -/
theorem permuteNode_inl (j : Fin n) : permuteNode (n := n) π (Sum.inl j) = Sum.inl j := rfl

/-- A passage goes to the new number of its crossing. -/
theorem permuteNode_inr (c : Fin m) (b : Bool) :
    permuteNode (n := n) π (Sum.inr (c, b)) = Sum.inr (π.symm c, b) := rfl

/-- The code with the crossing `π i` of `S` as crossing `i`. -/
def permute : StrandCode n m where
  succ := (permuteNode π).permCongr S.succ
  oriented := S.oriented ∘ π

/-- The segment before a node. -/
theorem inSeg_permute (z : Node n m) :
    (S.permute π).inSeg (permuteNode π z) = permuteNode π (S.inSeg z) := by
  rw [inSeg, Equiv.symm_apply_eq]
  simp [permute, inSeg]

/-- Joined segments are joined in the reordered code, and no others. -/
theorem rel_permute_iff (s : Fin m → Bool) (z z' : Node n m) :
    (S.permute π).Rel s (permuteNode π z) (permuteNode π z') ↔ S.Rel (s ∘ π.symm) z z' := by
  set t := s ∘ π.symm with ht
  have hor : ∀ c, (S.permute π).oriented (π.symm c) = S.oriented c := fun c =>
    congrArg S.oriented (π.apply_symm_apply c)
  have hsymm : ∀ {c}, t c = s (π.symm c) := fun {c} => rfl
  constructor
  · intro h
    suffices key : ∀ a b, (S.permute π).Rel s a b →
        S.Rel t ((permuteNode π).symm a) ((permuteNode π).symm b) by
      simpa using key _ _ h
    intro a b hab
    induction hab with
    | rel a b hl =>
      have hin : ∀ q, (permuteNode π).symm ((S.permute π).inSeg q) =
          S.inSeg ((permuteNode π).symm q) := fun q => by
        rw [Equiv.symm_apply_eq, ← inSeg_permute, Equiv.apply_symm_apply]
      have hnode : ∀ (c : Fin m) (b : Bool),
          (permuteNode (n := n) π).symm (Sum.inr (c, b)) = Sum.inr (π c, b) := fun c b => by
        rw [Equiv.symm_apply_eq, permuteNode_inr, Equiv.symm_apply_apply]
      have hval : ∀ c, (t (π c) = S.oriented (π c)) ↔ s c = (S.permute π).oriented c := fun c => by
        rw [hsymm, Equiv.symm_apply_apply]
        rfl
      cases hl with
      | hit j =>
        rw [hin]
        exact .rel _ _ (.hit j)
      | straight c b hc =>
        rw [hin, hnode, hnode]
        exact .rel _ _ (.straight (π c) b ((hval c).2 hc))
      | turnedIn c hc =>
        rw [hin, hin, hnode, hnode]
        exact .rel _ _ (.turnedIn (π c) fun e => hc ((hval c).1 e))
      | turnedOut c hc =>
        rw [hnode, hnode]
        exact .rel _ _ (.turnedOut (π c) fun e => hc ((hval c).1 e))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel a b hl =>
      cases hl with
      | hit j =>
        rw [← inSeg_permute, permuteNode_inl]
        exact .rel _ _ (.hit j)
      | straight c b hc =>
        rw [← inSeg_permute, permuteNode_inr, permuteNode_inr]
        exact .rel _ _ (.straight (π.symm c) b ((hsymm ▸ hc).trans (hor c).symm))
      | turnedIn c hc =>
        rw [← inSeg_permute, ← inSeg_permute, permuteNode_inr, permuteNode_inr]
        exact .rel _ _ (.turnedIn (π.symm c) fun e => hc (hsymm.trans (e.trans (hor c))))
      | turnedOut c hc =>
        rw [permuteNode_inr, permuteNode_inr]
        exact .rel _ _ (.turnedOut (π.symm c) fun e => hc (hsymm.trans (e.trans (hor c))))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The circles of the reordered code. -/
theorem circ_permute_iff (s : Fin m → Bool) (z z' : Node n m) :
    (S.permute π).circ s (permuteNode π z) = (S.permute π).circ s (permuteNode π z') ↔
      S.circ (s ∘ π.symm) z = S.circ (s ∘ π.symm) z' := by
  rw [circ_eq_iff, circ_eq_iff, rel_permute_iff]

/-- **The ideals of the top algebras correspond.** -/
theorem rename_mem_topIdeal_permute (K : Type*) [CommRing K] (s : Fin m → Bool)
    (f : MvPolynomial (Node n m) K) :
    rename (permuteNode π) f ∈ (S.permute π).topIdeal K s ↔ f ∈ S.topIdeal K (s ∘ π.symm) := by
  set e := renameEquiv K (permuteNode (n := n) π) with he
  have hmap : (S.topIdeal K (s ∘ π.symm)).map e = (S.permute π).topIdeal K s := by
    rw [topIdeal, topIdeal, Ideal.map_span, Set.image_union, Set.image_union]
    congr 1
    congr 1
    · congr 1
      · ext g
        constructor
        · rintro ⟨_, ⟨y, y', hy, rfl⟩, rfl⟩
          exact ⟨_, _, (S.rel_permute_iff π s y y').2 hy, by simp [he]⟩
        · rintro ⟨y, y', hy, rfl⟩
          obtain ⟨y, rfl⟩ := (permuteNode π).surjective y
          obtain ⟨y', rfl⟩ := (permuteNode π).surjective y'
          exact ⟨X y - X y', ⟨y, y', (S.rel_permute_iff π s y y').1 hy, rfl⟩, by simp [he]⟩
      · rw [← Set.range_comp, ← (permuteNode π).surjective.range_comp fun y => (X y ^ 2 :
          MvPolynomial (Node n m) K)]
        exact congrArg Set.range (funext fun y => by simp [he])
    · rw [← Set.range_comp]
      exact congrArg Set.range (funext fun j => by simp [he, permuteNode_inl])
  rw [← hmap, show rename (permuteNode π) f = e f from rfl, ← Ideal.mem_comap,
    Ideal.comap_map_of_bijective e e.bijective]

/-- The circles of the reordered code, in the form that relabelling takes. -/
theorem circ_permute_relabel (s : Fin m → Bool) (z z' : Node n m) :
    S.circ s z = S.circ s z' ↔
      (S.permute π).circ (CubeRelabel.relabelState π.symm s) (permuteNode π z) =
        (S.permute π).circ (CubeRelabel.relabelState π.symm s) (permuteNode π z') := by
  rw [circ_permute_iff, show CubeRelabel.relabelState π.symm s ∘ π.symm = s from
    funext fun c => congrArg s (π.apply_symm_apply c)]

/-- The generators of the two codes correspond. -/
def permuteEquiv : S.Gen ≃ (S.permute π).Gen :=
  CubeRelabel.enhancedEquiv S.circ (S.permute π).circ π.symm (permuteNode π) S.circ_surjective
    (S.permute π).circ_surjective (permuteNode π).surjective (S.circ_permute_relabel π)

/-- Corresponding circles have equal weights. -/
theorem circleWeight_permute (s : Fin m → Bool) (C : S.Circle s) :
    circleWeight ((S.permute π).circ (CubeRelabel.relabelState π.symm s)) weight
        (CubeRelabel.circleEquiv S.circ (S.permute π).circ π.symm (permuteNode π) S.circ_surjective
          (S.permute π).circ_surjective (permuteNode π).surjective (S.circ_permute_relabel π) s C) =
      circleWeight (S.circ s) weight C := by
  obtain ⟨z, rfl⟩ := S.circ_surjective s C
  rw [S.circleWeight_eq_sum]
  refine ((S.permute π).circleWeight_eq_sum _ _).trans (Finset.sum_congr rfl fun j _ =>
    if_congr ?_ rfl rfl)
  have he := CubeRelabel.equivOfSurjective_apply (S.circ s)
    (fun y => (S.permute π).circ (CubeRelabel.relabelState π.symm s) (permuteNode π y))
    (S.circ_surjective s) (((S.permute π).circ_surjective _).comp (permuteNode π).surjective)
    (S.circ_permute_relabel π s) z
  rw [show CubeRelabel.circleEquiv S.circ (S.permute π).circ π.symm (permuteNode π)
    S.circ_surjective (S.permute π).circ_surjective (permuteNode π).surjective
    (S.circ_permute_relabel π) s (S.circ s z) = _ from he]
  exact (S.circ_permute_relabel π s (Sum.inl j) z).symm

/-- **Weights of circles stay bounded.** -/
theorem isBounded_permute (h : S.IsBounded) : (S.permute π).IsBounded := by
  intro s
  obtain ⟨s, rfl⟩ := (CubeRelabel.relabelState π.symm).surjective s
  intro C
  obtain ⟨D, rfl⟩ := (CubeRelabel.circleEquiv S.circ (S.permute π).circ π.symm (permuteNode π)
    S.circ_surjective (S.permute π).circ_surjective (permuteNode π).surjective
    (S.circ_permute_relabel π) s).surjective C
  exact (S.circleWeight_permute π s D).symm ▸ h s D

/-- Corresponding generators have one degree. -/
theorem deg_permuteEquiv (x : S.Gen) : (S.permute π).deg (S.permuteEquiv π x) = S.deg x := by
  symm
  refine Fintype.sum_equiv (CubeRelabel.circleEquiv S.circ (S.permute π).circ π.symm
    (permuteNode π) S.circ_surjective (S.permute π).circ_surjective (permuteNode π).surjective
    (S.circ_permute_relabel π) x.1) _ _ fun C => ?_
  rw [show circleWeight ((S.permute π).circ (S.permuteEquiv π x).1) weight _ = _ from
    S.circleWeight_permute π x.1 C]
  refine congrArg (fun b => _ * labelSign b) ?_
  exact (congrArg x.2 (Equiv.symm_apply_apply _ C)).symm

/-- **Reordering the crossings keeps the top dimension.** -/
theorem topDim_permute (K : Type*) [Field K] : (S.permute π).topDim K = S.topDim K := by
  classical
  let e : S.TopGen ≃ (S.permute π).TopGen :=
    (S.permuteEquiv π).subtypeEquiv fun x => by rw [S.deg_permuteEquiv]
  let sign : S.TopGen → K := fun x => (CubeRelabel.reorderSign π.symm x.1.1 : K)
  have hM : ∀ x y, ((S.permute π).topMatrix.map fun z => (z : K)).submatrix e e x y =
      sign x * (S.topMatrix.map fun z => (z : K)) x y * sign y := fun x y => by
    have h := CubeRelabel.cubeIncidence_enhancedEquiv S.circ_surjective
      (S.permute π).circ_surjective (permuteNode π).surjective (S.circ_permute_relabel π)
      (fun c => S.inSeg (Sum.inr (c, false))) (fun c => Sum.inr (c, false))
      (fun c => (S.permute π).inSeg (Sum.inr (c, false))) (fun c => Sum.inr (c, false))
      CubeCommutes.mulCoeff CubeCommutes.comulCoeff CubeRelabel.mulCoeff_comm
      CubeRelabel.comulCoeff_comm (fun s c => Or.inl ⟨?_, rfl⟩)
      (fun s c hc hne => S.merge hc hne) x.1 y.1
    · show (((S.permute π).topMatrix (e x) (e y) : ℤ) : K) = _
      rw [show (S.permute π).topMatrix (e x) (e y) = _ from h]
      simp only [sign, topMatrix, Matrix.map_apply, Matrix.of_apply]
      push_cast
      ring
    · rw [← inSeg_permute]
      rfl
  have hsq : ∀ x, sign x * sign x = 1 := fun x => by
    simp only [sign, ← Int.cast_mul, CubeRelabel.reorderSign_mul_self, Int.cast_one]
  have hunit : IsUnit (Matrix.diagonal sign).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_iff.2 fun x _ => ⟨⟨sign x, sign x, hsq x, hsq x⟩, rfl⟩
  have hd : ((S.permute π).topMatrix.map fun z => (z : K)).submatrix e e =
      Matrix.diagonal sign * (S.topMatrix.map fun z => (z : K)) * Matrix.diagonal sign :=
    Matrix.ext fun x y => by rw [hM, Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold topDim
  rw [← Fintype.card_congr e, ← Matrix.rank_submatrix _ e e, hd,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ hunit,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hunit]

end FloerLinks.GrigsbyNi.Seam.StrandCode

end
