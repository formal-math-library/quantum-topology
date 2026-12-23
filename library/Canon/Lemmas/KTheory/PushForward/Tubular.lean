/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.PlaneSpinors
import Canon.Lemmas.KTheory.PushForward.EmbeddingValue
import Canon.Lemmas.KTheory.UnitClass

/-!
# Push-forwards without thickening

The Thom homomorphism of the zero representation is the identity.  So the push-forward of a
`K`-orientation without thickening is the one along the zero section of its tubular neighbourhood.

## Main definitions

* `KTheory.KOrientation.originTube`: a tubular neighbourhood, in the product with the zero
  representation.

## Main results

* `KTheory.CompactOperatorBundle.thomHom_origin`: the Thom homomorphism of the zero representation.
* `KTheory.KOrientation.pushforward_originTube`: the push-forward.
-/

noncomputable section

open Topology

namespace KTheory

/-- The zero representation. -/
abbrev Origin (G : Type) : Type := WithTrivialAction G PUnit.{1}

/-- The spinors of the zero representation. -/
abbrev originSpinors (G : Type) [Group G] [TopologicalSpace G] :
    SpinorModule G (Origin G) fun _ => 0 :=
  zeroSpinors fun _ => rfl

namespace CompactOperatorBundle

section zeroSection

variable {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y]

variable (Y) in
/-- The zero section of the product with the zero representation. -/
def atOrigin : EquivariantMap G Y (Y × Origin G) :=
  ⟨⟨fun y => (y, .mk ⟨⟩), continuous_id.prodMk continuous_const⟩, fun _ _ => rfl⟩

variable (G Y) in
/-- It is a homeomorphism. -/
theorem isHomeomorph_atOrigin : IsHomeomorph (atOrigin (G := G) Y).1 :=
  (Homeomorph.prodUnique Y (Origin G)).symm.isHomeomorph

variable {X : Type} {H P : Type*} [TopologicalSpace G] [ContinuousSMul G Y] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X)

/-- The frames over the zero section. -/
theorem isBundleMap_atOrigin : IsBundleMap (τ.pullback f) (τ.pullback (compFst (V := Origin G) f))
    (atOrigin Y).1 fun p => ⟨((atOrigin Y).1 p.1.1, p.1.2), p.2⟩ where
  continuous_map := (((atOrigin Y).1.continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space Y]

/-- **The Thom homomorphism of the zero representation** is the identity. -/
theorem thomHom_origin (x : (τ.pullback f).twistedK) :
    (τ.thomHom f (originSpinors G) x).1 =
      (τ.isBundleMap_atOrigin f).push (isHomeomorph_atOrigin G Y).isOpenEmbedding x.1 := by
  have h : (unitPairing (τ.pullback f)).IsProduct x.1
      ((trivialTwisting G (Origin G) ℂ).oneClass (isSection_one _)) x.1 :=
    ((Stabilization.refl (τ.pullback f)).equiv_eq_iff x x).1
      (Stabilization.refl_equiv (τ.pullback f) x)
  have hid : IsBundleMap (trivialTwisting G (Origin G) ℂ) (trivialTwisting G (Origin G) ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid' : IsBundleMap (τ.pullback f) (τ.pullback f) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h' := h.push (μ' := τ.scalarPairing (V := Origin G) f) hid' hid (τ.isBundleMap_atOrigin f)
    .id .id (isHomeomorph_atOrigin G Y).isOpenEmbedding rfl rfl (fun _ _ => rfl) IsHomeomorph.id
    fun _ => rfl
  rw [hid.push_eq_self .id (fun _ => rfl), hid'.push_eq_self .id (fun _ => rfl)] at h'
  have e := (originSpinors G).thomClass_eq_oneClass rfl (fun _ => rfl) rfl (isSection_one _)
  have h₂ : (τ.scalarPairing (V := Origin G) f).IsProduct x.1 (originSpinors G).thomClass
      ((τ.isBundleMap_atOrigin f).push (isHomeomorph_atOrigin G Y).isOpenEmbedding x.1) := e ▸ h'
  exact congrArg Subtype.val ((Pairing.exteriorProduct_eq_iff _ IsHomeomorph.id x
    (originSpinors G).compactThomClass ⟨_, IsBundleMap.push_mem_twistedK _ _ x.2⟩).2 h₂)

end zeroSection

end CompactOperatorBundle

namespace KOrientation

open CompactOperatorBundle

section tube

variable {G V X Y : Type} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] [TopologicalSpace V] [MulAction G V] {a b : ℕ}
  (j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b))

/-- A tubular neighbourhood in `Y × ℝᵇ`, in the product with the zero representation. -/
def originTube : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × Origin G) :=
  ⟨(atOrigin (Suspended G Y b)).1.comp j.1, fun g v => Prod.ext (j.2 g v) rfl⟩

/-- The map from the tubular neighbourhood to `Y`. -/
abbrev tubeBase : EquivariantMap G (Suspended G X a × V) Y :=
  ⟨(EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y).1.comp j.1, fun g y =>
    (congrArg (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y).1 (j.2 g y)).trans
      ((EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y).2 g (j.1 y))⟩

variable {j} in
/-- It is an open embedding. -/
theorem isOpenEmbedding_originTube (hj : IsOpenEmbedding j.1) :
    IsOpenEmbedding (originTube j).1 :=
  (isHomeomorph_atOrigin G (Suspended G Y b)).isOpenEmbedding.comp hj

end tube

variable {G V X Y H P Q : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] {a b : ℕ}
  {j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b)}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H P} {τ : CompactOperatorBundle G Y H Q}
  {F : σ.PullbackFrames
      (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) →
    τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)}
  (hF : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) j.1 F)

include hF in
/-- The frames over the tubular neighbourhood in the product with the zero representation. -/
theorem isBundleMap_originTube : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (compFst (V := Origin G)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))) (originTube j).1
      fun p => ⟨((atOrigin (Suspended G Y b)).1 (F p).1.1, (F p).1.2), (F p).2⟩ :=
  (τ.isBundleMap_atOrigin (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)).comp hF

/-- The frames over the tubular neighbourhood that a map of twistings over its embedding gives. -/
def tubeFrame (p : σ.PullbackFrames
    (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))) :
    τ.PullbackFrames (tubeBase j) :=
  ⟨(p.1.1, (F p).1.2), (congrArg (fun z : Suspended G Y b => z.1) (hF.proj_map p).symm).trans
    (F p).2⟩

/-- They are an isomorphism of twistings. -/
theorem isBundleMap_tubeFrame : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (tubeBase j)) id (tubeFrame hF) where
  continuous_map := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp hF.continuous_map))).subtype_mk _
  proj_map _ := rfl
  map_act p u := Subtype.ext (Prod.ext rfl (congrArg (fun z => z.1.2) (hF.map_act p u)))
  map_smul g p := Subtype.ext (Prod.ext rfl (congrArg (fun z => z.1.2) (hF.map_smul g p)))

/-- Followed by the embedding they are the given map. -/
theorem frameMap_tubeFrame (p : σ.PullbackFrames
    (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))) :
    τ.frameMap (tubeBase j) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) j
      (fun _ => rfl) (tubeFrame hF p) = F p :=
  Subtype.ext (Prod.ext (hF.proj_map p).symm rfl)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [CompactSpace X] [T2Space Y]
  [AddCommGroup V] [Module ℝ V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  {q : V → ℝ} (S : SpinorModule G V q) {f : EquivariantMap G X Y} (hj : IsOpenEmbedding j.1)

/-- **Without thickening** the push-forward is the Thom homomorphism, followed by the extension by
zero. -/
theorem pushforward_originTube (h₀ : ∀ x t, (j.1 ((x, t), 0)).1 = f.1 x) (x : σ.TwistedKDegree a) :
    (ofEmbedding S (originSpinors G) (originTube j) (isOpenEmbedding_originTube hj)
        h₀).pushforward σ τ (.ofIsBundleMap ((ofEmbedding S (originSpinors G) (originTube j)
          (isOpenEmbedding_originTube hj) h₀).isBundleMap_tubeFrames
            (KOrientedBundle.productCoordinate S) (originTube j) (fun _ => rfl) σ τ
            (isBundleMap_originTube hF))) x =
      ⟨hF.push hj (σ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) S x).1,
        hF.push_mem_twistedK _ (Subtype.prop _)⟩ := by
  let f₁ := (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)
  let f₂ := (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)
  let z := (σ.thomHom f₁ S x).1
  have hIo := (isHomeomorph_atOrigin G (Suspended G Y b)).isOpenEmbedding
  have e₁ := τ.thomHom_origin f₂ ⟨hF.push hj z, hF.push_mem_twistedK _ (Subtype.prop _)⟩
  have e₂ := (τ.isBundleMap_atOrigin f₂).push_push hIo hF hj z
  exact (pushforward_ofEmbedding_eq_iff σ τ S (originSpinors G) (isOpenEmbedding_originTube hj) h₀
    (isBundleMap_originTube hF) x ⟨hF.push hj z, hF.push_mem_twistedK _ (Subtype.prop _)⟩).2
      (e₁.trans e₂)

end KOrientation

end KTheory
