/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.TwoCopies
import Canon.Lemmas.KTheory.PushForward.TwoParts

/-!
# Pull-back of twisted classes to two copies of a space

The pull-back of a twisted class to two copies of a space is the sum of the extensions by zero of
the class from the copies.

## Main definitions

* `KTheory.TwoCopies.foldAlong`: the projection of the copies to the space.

## Main results

* `KTheory.TwoCopies.pullbackClass_eq_add`: the pull-back.
-/

noncomputable section

open Topology

namespace KTheory.TwoCopies

open CompactOperatorBundle KOrientation

variable (G : Type) {Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (a : ℕ) {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G Y H P)

variable (Y) in
/-- The projection of two copies of a space, as a map to the quotient by the group along its
identity. -/
def foldAlong : EquivariantMap G (Copies G Y) (Along (.id G) Y) :=
  ⟨⟨fun y => Along.mk _ y.1, continuous_fst⟩, fun _ _ => rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [CompactSpace Y] in
/-- The frames of the pull-back to two copies. -/
theorem isBundleMap_foldAlong : IsBundleMap ((τ.along (.id G)).pullback (foldAlong G Y)) τ
    (EquivariantMap.fst : EquivariantMap G (Copies G Y) Y).1 fun q => q.1.2.out where
  continuous_map := continuous_snd.comp continuous_subtype_val
  proj_map q := q.2.symm
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- The inclusion of a copy on the frames. -/
def copyFrame (k : Bool) (q : P) : (τ.along (.id G)).PullbackFrames (foldAlong G Y) :=
  ⟨((copy G Y k).1 (τ.proj q), Along.mk _ q), rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [CompactSpace Y] in
/-- A copy with its frames. -/
theorem isBundleMap_copyFrame (k : Bool) :
    IsBundleMap τ ((τ.along (.id G)).pullback (foldAlong G Y)) (copy G Y k).1
      (copyFrame G τ k) where
  continuous_map := Continuous.subtype_mk (((copy G Y k).1.continuous.comp
    τ.continuous_proj).prodMk continuous_id) _
  proj_map _ := rfl
  map_act q u := Subtype.ext (Prod.ext (congrArg (copy G Y k).1 (τ.proj_act q u)) rfl)
  map_smul g q := Subtype.ext (Prod.ext ((congrArg (copy G Y k).1 (τ.proj_smul g q)).trans
    ((copy G Y k).2 g _)) rfl)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [CompactSpace Y] in
/-- A copy with its frames, along the identity of the group. -/
theorem isBundleMap_copyAlong (k : Bool) :
    IsBundleMap τ (((τ.along (.id G)).pullback (foldAlong G Y)).along (.id G))
      (fun y => Along.mk _ ((copy G Y k).1 y)) (fun q => Along.mk _ (copyFrame G τ k q)) where
  continuous_map := (isBundleMap_copyFrame G τ k).continuous_map
  proj_map := (isBundleMap_copyFrame G τ k).proj_map
  map_act := (isBundleMap_copyFrame G τ k).map_act
  map_smul := (isBundleMap_copyFrame G τ k).map_smul

/-- A class pulled back to two copies restricts to itself on each of them. -/
theorem classMap_pullbackClass (k : Bool) (x : τ.TwistedKDegree a) :
    (isBundleMap_copyAlong G τ k).classMap (copy G Y k).1.continuous.isProperMap a
      (τ.pullbackClass (.id G) (foldAlong G Y) a x) = x :=
  (FurtherNotions.TwistedDegree.classMap_classMap ((τ.along (.id G)).isBundleMap_pullback _)
    (foldAlong G Y).1.continuous.isProperMap (isBundleMap_copyAlong G τ k) _ a
      x).trans (FurtherNotions.TwistedDegree.classMap_id _ a x)

/-- **Two copies of a class**: the pull-back is the sum of the extensions by zero. -/
theorem pullbackClass_eq_add (x : τ.TwistedKDegree a) :
    τ.pullbackClass (.id G) (foldAlong G Y) a x =
      pushCopy G a (isBundleMap_copyFrame G τ true) x +
        pushCopy G a (isBundleMap_copyFrame G τ false) x := by
  let E := WithTrivialAction G (EuclideanSpace ℝ (Fin a))
  let z := τ.pullbackClass (.id G) (foldAlong G Y) a x
  have hF (k : Bool) := isBundleMap_pullbackFrames (isBundleMap_copyFrame G τ k) EquivariantMap.fst
    EquivariantMap.fst (timesMap (copy G Y k) E) fun _ => rfl
  have ho (k : Bool) : IsOpenEmbedding (timesMap (copy G Y k) E).1 :=
    (isOpenEmbedding_copy G Y k).prodMap .id
  have hp (k : Bool) : IsProperMap (timesMap (copy G Y k) E).1 :=
    (copy G Y k).1.continuous.isProperMap.prodMap isProperMap_id
  have hc : IsCompl (Set.range (timesMap (copy G Y false) E).1)
      (Set.range (timesMap (copy G Y true) E).1) := by
    have hr (k : Bool) : Set.range (timesMap (copy G Y k) E).1 = {q | q.1.2.out = k} := by
      ext q
      exact ⟨fun ⟨w, hw⟩ => hw ▸ rfl, fun h => ⟨(q.1.1, q.2), Prod.ext (Prod.ext rfl h.symm) rfl⟩⟩
    have h : {q : Suspended G (Copies G Y) a | q.1.2.out = true} = {q | q.1.2.out = false}ᶜ := by
      ext q
      simp
    rw [hr, hr, h]
    exact isCompl_compl
  have hb (k : Bool) := (isBundleMap_copyAlong G τ k).suspension
    (copy G Y k).1.continuous.isProperMap.continuous a
  have h := (hF false).push_k0Map_add (hF true) (ho false) (ho true) hc (hp false) (hp true)
    (hb false) (hb true) (hp false) (hp true) (fun _ => rfl) (fun _ => rfl) z
  have e (k : Bool) : (hF k).push (ho k) ((hb k).k0Map (hp k) z.1) = (hF k).push (ho k) x.1 :=
    congrArg ((hF k).push (ho k)) (congrArg Subtype.val (classMap_pullbackClass G a τ k x))
  exact Subtype.ext (h.symm.trans (congrArg₂ (· + ·) (e true) (e false)))

end KTheory.TwoCopies
