/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.BundlePush
import Canon.Lemmas.KTheory.PlaneSpinors
import Canon.Lemmas.KTheory.PushForward.EmbeddingValue
import Canon.Lemmas.KTheory.PushForward.HalfPlanes
import Canon.Lemmas.KTheory.PushForward.OpenEmbedding

/-!
# The `K`-orientation of the projection of two copies of a space

Two copies of a space, times the plane, embed in the product of the space with the plane, as two
half planes.  So the projection of the two copies to the space is `K`-oriented.

## Main definitions

* `KTheory.TwoCopies.foldOrientation`: the orientation.
* `KTheory.TwoCopies.pushCopy`: the extension by zero of a class from one copy.

## Main results

* `KTheory.TwoCopies.pushforward_pushCopy`: the push-forward is the identity on these classes.
-/

noncomputable section

open Topology

namespace KTheory.TwoCopies

open CompactOperatorBundle HalfPlanes KOrientation

variable (G : Type) {Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (a : ℕ) {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G Y H P)

/-- The plane with trivial action. -/
abbrev Plane : Type := WithTrivialAction G ℂ

instance : IsTopologicalAddGroup (Plane G) :=
  inferInstanceAs (IsTopologicalAddGroup ℂ)

instance : ContinuousSMul ℝ (Plane G) :=
  inferInstanceAs (ContinuousSMul ℝ ℂ)

/-- The spinors of the plane with trivial action. -/
def trivialPlane : SpinorModule G (Plane G) fun z => Complex.normSq z.out :=
  planeSpinors (V := Plane G) (ContinuousLinearEquiv.refl ℝ ℂ) (fun _ _ => rfl) fun _ => rfl

variable (Y) in
/-- Two copies of a space. -/
abbrev Copies : Type := Y × WithTrivialAction G Bool

instance : CompactSpace (Copies G Y) :=
  inferInstanceAs (CompactSpace (Y × Bool))

variable (Y) in
/-- The inclusion of a copy. -/
def copy (k : Bool) : EquivariantMap G Y (Copies G Y) :=
  ⟨⟨fun y => (y, .mk k), continuous_id.prodMk continuous_const⟩, fun _ _ => rfl⟩

variable (Y) in
/-- Two copies of the plane as two half planes, over a space. -/
def halfPlanes : EquivariantMap G (Suspended G (Copies G Y) a × Plane G)
    (Suspended G Y a × Plane G) :=
  ⟨⟨_, (isOpenEmbedding_halfPlanes Y (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))).continuous⟩,
    fun _ _ => rfl⟩

variable (Y) in
/-- The projection of two copies of a space to the space is `K`-oriented by the complex structure of
the plane. -/
abbrev foldOrientation :
    KOrientation (EquivariantMap.fst : EquivariantMap G (Copies G Y) Y) a a :=
  ofEmbedding (trivialPlane G) (trivialPlane G) (halfPlanes G Y a) (isOpenEmbedding_halfPlanes _ _)
    fun _ _ => rfl

/-- The pull-back to two copies. -/
abbrev onCopies : CompactOperatorBundle G (Copies G Y) H
    (τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Copies G Y) Y)) :=
  τ.pullback (EquivariantMap.fst : EquivariantMap G (Copies G Y) Y)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [CompactSpace Y] in
/-- The frames of the pull-back to two copies. -/
theorem isBundleMap_fold : IsBundleMap (onCopies G τ) τ
    (EquivariantMap.fst : EquivariantMap G (Copies G Y) Y).1 fun q => q.1.2 where
  continuous_map := continuous_snd.comp continuous_subtype_val
  proj_map q := q.2.symm
  map_act _ _ := rfl
  map_smul _ _ := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [CompactSpace Y] in
/-- A copy with its frames. -/
theorem isBundleMap_copy (k : Bool) : IsBundleMap τ (onCopies G τ) (copy G Y k).1
    fun q => ⟨((copy G Y k).1 (τ.proj q), q), rfl⟩ where
  continuous_map := Continuous.subtype_mk (((copy G Y k).1.continuous.comp
    τ.continuous_proj).prodMk continuous_id) _
  proj_map _ := rfl
  map_act q u := Subtype.ext (Prod.ext (congrArg (copy G Y k).1 (τ.proj_act q u)) rfl)
  map_smul g q := Subtype.ext (Prod.ext ((congrArg (copy G Y k).1 (τ.proj_smul g q)).trans
    ((copy G Y k).2 g _)) rfl)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [CompactSpace Y]
  [ContinuousSMul G Y] in
variable (Y) in
/-- The inclusion of a copy is an open embedding. -/
theorem isOpenEmbedding_copy (k : Bool) : IsOpenEmbedding (copy G Y k).1 := by
  refine .of_continuous_injective_isOpenMap (copy G Y k).1.continuous
    (fun x y h => congrArg Prod.fst h) fun U hU => ?_
  have h : (copy G Y k).1 '' U = U ×ˢ {k} := by
    ext ⟨y, l⟩
    exact ⟨fun ⟨x, hx, h⟩ => ⟨congrArg Prod.fst h ▸ hx, (congrArg Prod.snd h).symm⟩,
      fun h => ⟨y, h.1, Prod.ext rfl h.2.symm⟩⟩
  rw [h]
  exact hU.prod (isOpen_discrete (α := Bool) {k})

variable (Y) in
/-- The open embeddings of the plane that join the identity to an embedding as half plane, over a
space. -/
def slideMap (k : Bool) (t : unitInterval) :
    EquivariantMap G (Suspended G Y a × Plane G) (Suspended G Y a × Plane G) :=
  ⟨⟨fun w => (w.1, .mk ⟨slide k t w.2.out.re, w.2.out.im⟩), continuous_fst.prodMk
    (continuous_complex ((continuous_slide k).comp (continuous_const.prodMk
      (Complex.continuous_re.comp continuous_snd))) (Complex.continuous_im.comp continuous_snd))⟩,
    fun _ _ => rfl⟩

section general

variable {Q : Type} [TopologicalSpace Q] [MulAction G Q] {τ : CompactOperatorBundle G Y H P}
  {σ : CompactOperatorBundle G (Copies G Y) H Q} {B : Q → P}
  (hB : IsBundleMap σ τ (EquivariantMap.fst : EquivariantMap G (Copies G Y) Y).1 B) {k : Bool}
  {C : P → Q} (hC : IsBundleMap τ σ (copy G Y k).1 C)

/-- The identification of the twistings of two copies with that of the space. -/
abbrev foldMorita : MoritaEquivalence (σ.pullback ((foldOrientation G Y a).normal.toBase a))
    (τ.pullback (foldOrientation G Y a).tubeToBase) :=
  .ofIsBundleMap ((foldOrientation G Y a).isBundleMap_tubeFrames
    (KOrientedBundle.productCoordinate (trivialPlane G)) (halfPlanes G Y a) (fun _ => rfl) σ τ
    (isBundleMap_pullbackFrames hB (compFst EquivariantMap.fst) (compFst EquivariantMap.fst)
      (halfPlanes G Y a) fun _ => rfl))

/-- The extension by zero of a class from one copy. -/
def pushCopy (x : τ.TwistedKDegree a) : σ.TwistedKDegree a :=
  ⟨(isBundleMap_pullbackFrames hC EquivariantMap.fst EquivariantMap.fst
    (timesMap (copy G Y k) (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) fun _ => rfl).push
      ((isOpenEmbedding_copy G Y k).prodMap .id) x.1, IsBundleMap.push_mem_twistedK _ _ x.2⟩

/-- The push-forward is the identity on the classes of each copy. -/
theorem pushforward_pushCopy (hBC : ∀ p, B (C p) = p) (x : τ.TwistedKDegree a) :
    (foldOrientation G Y a).pushforward σ τ (foldMorita G a hB) (pushCopy G a hC x) = x := by
  have h₀ (y : Copies G Y) (t) : ((halfPlanes G Y a).1 ((y, t), 0)).1.1 =
      (EquivariantMap.fst : EquivariantMap G (Copies G Y) Y).1 y := rfl
  have hA := isBundleMap_pullbackFrames hB
    (compFst (V := Plane G) (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Copies G Y) a) (Copies G Y)))
    (compFst (V := Plane G) (EquivariantMap.fst : EquivariantMap G (Suspended G Y a) Y))
    (halfPlanes G Y a) fun _ => rfl
  with_reducible_and_instances refine (pushforward_ofEmbedding_eq_iff σ τ
    (trivialPlane G) (trivialPlane G) (isOpenEmbedding_halfPlanes _ _) h₀ hA _ _).2 ?_
  let f₀ := (EquivariantMap.fst : EquivariantMap G (Suspended G (Copies G Y) a) (Copies G Y))
  let f := (EquivariantMap.fst : EquivariantMap G (Suspended G Y a) Y)
  have hD := isBundleMap_pullbackFrames hC (compFst (V := Plane G) f)
    (compFst (V := Plane G) f₀) (timesMap (timesMap (copy G Y k) _) (Plane G)) fun _ => rfl
  have hDo : IsOpenEmbedding (timesMap (timesMap (copy G Y k) (WithTrivialAction G
      (EuclideanSpace ℝ (Fin a)))) (Plane G)).1 :=
    ((isOpenEmbedding_copy G Y k).prodMap .id).prodMap .id
  have h : (σ.thomHom f₀ (trivialPlane G) (pushCopy G a hC x)).1 =
      hD.push hDo (τ.thomHom f (trivialPlane G) x).1 :=
    congrArg Subtype.val (thomHom_push (trivialPlane G) hC f f₀
      (k := timesMap (copy G Y k) (WithTrivialAction G (EuclideanSpace ℝ (Fin a))))
      ((isOpenEmbedding_copy G Y k).prodMap .id) (fun _ => rfl) x)
  let z := τ.thomHom f (trivialPlane G) x
  have hid : IsBundleMap τ τ id id := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hb (t : unitInterval) := isBundleMap_pullbackFrames hid (compFst (V := Plane G) f)
    (compFst (V := Plane G) f) (slideMap G Y a k t) fun _ => rfl
  have hj (t : unitInterval) : IsOpenEmbedding (slideMap G Y a k t).1 :=
    (Homeomorph.prodPUnit (Suspended G Y a × ℂ)).isOpenEmbedding.comp
      ((isOpenEmbedding_slide (Suspended G Y a) PUnit.{1} k (t := fun _ => t) continuous_const).comp
        (Homeomorph.prodPUnit (Suspended G Y a × ℂ)).symm.isOpenEmbedding)
  have hJ := isOpenEmbedding_slide (Suspended G Y a) unitInterval k continuous_id
  have hc : Continuous fun q : τ.PullbackFrames (compFst (V := Plane G) f) × unitInterval => q.1 :=
    continuous_fst
  have e := IsBundleMap.push_eq_of_isotopy hb hj (Continuous.subtype_mk
    ((continuous_fst.comp (hJ.continuous.comp ((continuous_fst.comp
      (continuous_subtype_val.comp hc)).prodMk continuous_snd))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp hc))) _) hJ z.2 0 1
  have h₁ : (hA.push (isOpenEmbedding_halfPlanes _ _) (hD.push hDo z.1)) = (hb 1).push (hj 1) z.1 :=
    (hA.push_push _ hD hDo z.1).trans ((hA.comp hD).push_congr _ (hb 1) (hj 1) (fun p =>
      Subtype.ext (Prod.ext (Prod.ext rfl (Complex.ext (slide_one k _).symm rfl)) (hBC p.1.2))) z.1)
  have h₂ : (hb 0).push (hj 0) z.1 = z.1 := (hb 0).push_eq_self (hj 0) (fun p =>
    Subtype.ext (Prod.ext (Prod.ext rfl (Complex.ext (slide_zero k _) rfl)) rfl)) z.1
  exact h₂.symm.trans (e.trans (h₁.symm.trans (congrArg (hA.push _) h).symm))

end general

end KTheory.TwoCopies
