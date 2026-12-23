/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.KTheory.FHT.ReflectedTube
import Canon.Lemmas.KTheory.PushForward.Unroll

/-!
# Push-forwards along tubes in a chart

A chart of a space with values in a product `Y × V` in which a tube around `Y` is joined to a map of
the vectors takes the push-forward along the tube to a Thom image.

## Main definitions

* `KTheory.trivialIso`: the identification of no twisting with no twisting along a tube.

## Main results

* `KTheory.isThomImage_push_of_isotopy`: the push-forward in the chart.
-/

noncomputable section

open Topology

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

open CompactOperatorBundle HalfPlanes

section chart

variable {G X Y Z V P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [T2Space V] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X ℂ P}
  {a : EquivariantMap G Y X} {b : EquivariantMap G Z X} {q : V → ℝ} {S S' : SpinorModule G V q}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space V] [Module ℝ V]
  [AddCommGroup V] in
/-- A map of the vectors gives a map of the twistings on the product. -/
theorem isBundleMap_vectors {k : V → V} (hk : Continuous k)
    (hg : ∀ (g : G) v, k (g • v) = g • k v) :
    IsBundleMap ((τ.pullback a).prodSpace V) (τ.pullback (compFst (V := V) a))
      (fun y => (y.1, k y.2)) fun r => ⟨((r.1.1.1, k r.2), r.1.1.2), r.1.2⟩ where
  continuous_map := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g r := Subtype.ext (Prod.ext (Prod.ext rfl (hg g r.2)) rfl)

/-- **A push-forward along a tube that a chart joins to a linear one is a Thom image** in the
chart. -/
theorem isThomImage_push_of_isotopy {j : EquivariantMap G (Y × V) Z} {hj : IsOpenEmbedding j.1}
    {c : equivariantK0 (τ.pullback a).action} (hc : (τ.pullback a).augmentation c = 0)
    {x : equivariantK0 (τ.pullback b).action}
    (h : ∃ κ, τ.IsTubularPushforward b j hj κ S c x) {e : Z → Y × V}
    {B : τ.PullbackFrames b → τ.PullbackFrames (compFst (V := V) a)}
    (hB : IsBundleMap (τ.pullback b) (τ.pullback (compFst (V := V) a)) e B)
    (he : IsOpenEmbedding e) {k : unitInterval → V → V}
    (hk : IsOpenEmbedding fun r : V × unitInterval => (k r.2 r.1, r.2))
    (hg : ∀ s (g : G) v, k s (g • v) = g • k s v) (h₁ : ∀ y, e (j.1 y) = (y.1, k 1 y.2))
    {R : V × Frame ℂ → V × Frame ℂ}
    (hR : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) (k 0) R)
    (hS : hR.push (isOpenEmbedding_of_family hk 0) S.thomClass = S'.thomClass) :
    τ.IsThomImage a S' c (hB.push he x) := by
  refine (((τ.pullback a).prodPairing V).existsUnique_isProduct IsHomeomorph.id hc
    S.augmentation_thomClass_eq_zero).exists.elim fun w hw => ?_
  refine (exists_isBundleMap_of_isTubularPushforward τ (τ.pullback a) S h hw).elim fun E hE =>
    hE.elim fun hE hx => ?_
  have hk' := fun s => isOpenEmbedding_of_family hk s
  have hb := fun s => isBundleMap_vectors (τ := τ) (a := a) (hk' s).continuous (hg s)
  have ho := fun s => (IsOpenEmbedding.id (X := Y)).prodMap (hk' s)
  have hJ : IsOpenEmbedding fun r : (Y × V) × unitInterval => ((r.1.1, k r.2 r.1.2), r.2) :=
    (Homeomorph.prodAssoc Y V unitInterval).symm.isOpenEmbedding.comp
      ((IsOpenEmbedding.id.prodMap hk).comp (Homeomorph.prodAssoc Y V unitInterval).isOpenEmbedding)
  have hF : Continuous fun r : (τ.PullbackFrames a × V) × unitInterval =>
      (⟨((r.1.1.1.1, k r.2 r.1.2), r.1.1.1.2), r.1.1.2⟩ :
        τ.PullbackFrames (compFst (V := V) a)) := by
    have h : Continuous fun r : V × unitInterval => k r.2 r.1 := continuous_fst.comp hk.continuous
    refine Continuous.subtype_mk ((Continuous.prodMk ?_ (h.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).prodMk ?_) _ <;> fun_prop
  have hiso := IsBundleMap.push_eq_of_isotopy hb ho hF hJ hw.augmentation_product 1 0
  have hid : IsBundleMap (τ.pullback a) (τ.pullback a) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [← hx, hB.push_push he hE hj, IsBundleMap.push_congr (hB.comp hE) (he.comp hj) (hb 1) (ho 1)
    (fun r => eq_of_proj_eq (τ.pullback (compFst (V := V) a)) ?_), hiso]
  · have key := Pairing.IsProduct.push (μ := (τ.pullback a).prodPairing V)
      (μ' := τ.scalarPairing a (V := V)) hid hR (hb 0) IsOpenEmbedding.id
      (isOpenEmbedding_of_family hk 0) (ho 0) rfl rfl
      (fun p r => eq_of_proj_eq (τ.pullback (compFst (V := V) a)) ?_) IsHomeomorph.id
      (fun _ => rfl) hw
    · rwa [push_id, hS] at key
    · exact Prod.ext rfl (hR.proj_map r)
  · exact (hB.proj_map _).trans ((congrArg e (hE.proj_map r)).trans (h₁ _))

end chart

section trivial

variable {G X Y V H : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- No twisting is identified with itself along any two maps. -/
theorem isBundleMap_trivialTwisting (a : EquivariantMap G Y X) (m : EquivariantMap G (Y × V) X) :
    IsBundleMap (((trivialTwisting G X H).pullback a).prodSpace V)
      ((trivialTwisting G X H).pullback m) id
      fun r => ⟨((r.1.1.1, r.2), (m.1 (r.1.1.1, r.2), r.1.1.2.2)), rfl⟩ where
  continuous_map := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g r := Subtype.ext (Prod.ext rfl (Prod.ext (m.2 g (r.1.1.1, r.2)) rfl))

/-- The identification of no twisting over `Y`, times `V`, with none over `Y × V`. -/
def trivialIso (a : EquivariantMap G Y X) (m : EquivariantMap G (Y × V) X) :
    Pairing ((trivialTwisting G X H).pullback a) (trivialTwisting G V ℂ)
      ((trivialTwisting G X H).pullback m)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)) :=
  (((trivialTwisting G X H).pullback a).prodPairing V).mapTarget (isBundleMap_trivialTwisting a m)
    fun _ => rfl

/-- It is the identity over the points that the two maps take to one. -/
theorem trivialIso_frame {a : EquivariantMap G Y X} {m : EquivariantMap G (Y × V) X}
    (p : (trivialTwisting G X H).PullbackFrames a) (r : (trivialProjectiveRep G ℂ).Frames V)
    (h : m.1 (p.1.1, r.1) = a.1 p.1.1) :
    ∃ w : unitary (H →L[ℂ] H), (∀ v, (w : H →L[ℂ] H) ((trivialIso a m).tensor v 1) = v) ∧
      ((trivialIso a m).frame p r).1.2 = (trivialTwisting G X H).act p.1.2 w :=
  have e : ((trivialIso a m).frame p r).1.2 = p.1.2 := Prod.ext (h.trans p.2) rfl
  ⟨1, fun v => one_smul ℂ v, e.trans ((trivialTwisting G X H).act_one _).symm⟩

end trivial

end KTheory
