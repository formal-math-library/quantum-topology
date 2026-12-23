/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.KTheory.PushForward.OpenEmbedding
import Canon.Lemmas.KTheory.PushForward.Tubular

/-!
# Push-forwards of classes in degree zero

A map with a tubular neighbourhood that is a product with a representation is `K`-oriented by
spinors of this representation.  The push-forward of a class in degree zero is its product with the
Thom class, extended by zero.

## Main definitions

* `KTheory.CompactOperatorBundle.toDegreeZero`: a class as a class in degree zero.
* `KTheory.KOrientation.ofZeroTube`: the `K`-orientation of a map with a tubular neighbourhood.
* `KTheory.KOrientation.zeroTwisting`: the identification of the twistings along it.

## Main results

* `KTheory.KOrientation.pushforward_ofZeroTube`: the push-forward.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

namespace CompactOperatorBundle

section degreeZero

variable {G X H P : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

variable (G X) in
/-- The inclusion of a space in its product with `ℝ⁰`. -/
def atZero : EquivariantMap G X (Suspended G X 0) :=
  ⟨⟨fun x => (x, .mk 0), continuous_id.prodMk continuous_const⟩, fun _ _ => rfl⟩

variable (G X) in
/-- It is a homeomorphism. -/
theorem isHomeomorph_atZero : IsHomeomorph (atZero G X).1 := by
  let : Unique (WithTrivialAction G (EuclideanSpace ℝ (Fin 0))) :=
    ⟨⟨.mk 0⟩, fun a => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a _⟩
  exact (Homeomorph.prodUnique X _).symm.isHomeomorph

variable [TopologicalSpace G] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (σ : CompactOperatorBundle G X H P)

/-- The frames over the product with `ℝ⁰`. -/
theorem isBundleMap_atZero : IsBundleMap σ (σ.suspension 0) (atZero G X).1
    fun p => ⟨((atZero G X).1 (σ.proj p), p), rfl⟩ where
  continuous_map := (((atZero G X).1.continuous.comp σ.continuous_proj).prodMk
    continuous_id).subtype_mk _
  proj_map _ := rfl
  map_act p u := Subtype.ext (Prod.ext (congrArg (atZero G X).1 (σ.proj_act p u)) rfl)
  map_smul g p := Subtype.ext (Prod.ext ((congrArg (atZero G X).1 (σ.proj_smul g p)).trans
    ((atZero G X).2 _ _)) rfl)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X]

/-- A class as a class in degree zero. -/
def toDegreeZero (c : σ.twistedK) : σ.TwistedKDegree 0 :=
  ⟨σ.isBundleMap_atZero.push (isHomeomorph_atZero G X).isOpenEmbedding c.1,
    IsBundleMap.push_mem_twistedK _ _ c.2⟩

end degreeZero

end CompactOperatorBundle

namespace KOrientation

open CompactOperatorBundle

variable {G V X Y H P Q : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] {b : ℕ}

section tube

variable (G X V Y b) in
omit [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G V] in
/-- The maps of the product of a space with a representation in `Y × ℝᵇ`. -/
abbrev TubeMap : Type :=
  EquivariantMap G (X × V) (Suspended G Y b)

variable (j : TubeMap G V X Y b)

/-- A tubular neighbourhood of a space in degree zero. -/
abbrev zeroTube : EquivariantMap G (Suspended G X 0 × V) (Suspended G Y b) :=
  j.compMap (timesMap EquivariantMap.fst V)

variable {j} in
omit [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G V] in
/-- It is an open embedding. -/
theorem isOpenEmbedding_zeroTube (hj : IsOpenEmbedding j.1) : IsOpenEmbedding (zeroTube j).1 := by
  let : Unique (WithTrivialAction G (EuclideanSpace ℝ (Fin 0))) :=
    ⟨⟨.mk 0⟩, fun a => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a _⟩
  exact hj.comp ((Homeomorph.prodUnique X _).isOpenEmbedding.prodMap .id)

end tube

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H P} {τ : CompactOperatorBundle G Y H Q}
  {j : TubeMap G V X Y b}
  {E : P × V → τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)}
  (hE : IsBundleMap (σ.prodSpace V) (τ.suspension b) j.1 E)

include hE in
/-- The identification of the twistings along it. -/
theorem isBundleMap_zeroTube : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X 0) X)))
    (τ.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) (zeroTube j).1
    fun p => E (p.1.2, p.1.1.2) where
  continuous_map := hE.continuous_map.comp ((continuous_snd.comp continuous_subtype_val).prodMk
    (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))
  proj_map p := (hE.proj_map (p.1.2, p.1.1.2)).trans (congrArg j.1 (Prod.ext p.2.symm rfl))
  map_act p u := hE.map_act (p.1.2, p.1.1.2) u
  map_smul g p := hE.map_smul g (p.1.2, p.1.1.2)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [CompactSpace X] [T2Space Y]
  [AddCommGroup V] [Module ℝ V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  {q : V → ℝ} (S : SpinorModule G V q) {f : EquivariantMap G X Y} (hj : IsOpenEmbedding j.1)

/-- The `K`-orientation of a map with a tubular neighbourhood. -/
def ofZeroTube (h₀ : ∀ x, (j.1 (x, 0)).1 = f.1 x) : KOrientation f 0 b :=
  ofEmbedding S (originSpinors G) (originTube (zeroTube j))
    (isOpenEmbedding_originTube (isOpenEmbedding_zeroTube hj)) fun x _ => h₀ x

variable (h₀ : ∀ x, (j.1 (x, 0)).1 = f.1 x)

/-- The identification of the twistings on the tubular neighbourhood. -/
def zeroTwisting : MoritaEquivalence (σ.pullback ((ofZeroTube S hj h₀).normal.toBase 0))
    (τ.pullback (ofZeroTube S hj h₀).tubeToBase) :=
  .ofIsBundleMap ((ofZeroTube S hj h₀).isBundleMap_tubeFrames (KOrientedBundle.productCoordinate S)
    (originTube (zeroTube j)) (fun _ => rfl) σ τ (isBundleMap_originTube (isBundleMap_zeroTube hE)))

/-- The push-forward in terms of the Thom homomorphism, with the orientation and the identification
written out. -/
theorem pushforward_zero {O : KOrientation f 0 b}
    {M : MoritaEquivalence (σ.pullback (O.normal.toBase 0)) (τ.pullback O.tubeToBase)}
    (hO : O = ofEmbedding S (originSpinors G) (originTube (zeroTube j))
      (isOpenEmbedding_originTube (isOpenEmbedding_zeroTube hj)) fun x _ => h₀ x)
    (hM : HEq M (MoritaEquivalence.ofIsBundleMap ((ofEmbedding S (originSpinors G)
      (originTube (zeroTube j)) (isOpenEmbedding_originTube (isOpenEmbedding_zeroTube hj))
        fun x _ => h₀ x).isBundleMap_tubeFrames (KOrientedBundle.productCoordinate S)
          (originTube (zeroTube j)) (fun _ => rfl) σ τ
            (isBundleMap_originTube (isBundleMap_zeroTube hE)))))
    (x : σ.TwistedKDegree 0) :
    (O.pushforward σ τ M x).1 = (isBundleMap_zeroTube hE).push (isOpenEmbedding_zeroTube hj)
      (σ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G X 0) X) S x).1 := by
  subst hO
  cases hM
  exact congrArg Subtype.val (pushforward_originTube (isBundleMap_zeroTube hE) S
    (isOpenEmbedding_zeroTube hj) (fun x _ => h₀ x) x)

/-- **The push-forward of a class in degree zero** is the product with the Thom class, followed by
the extension by zero. -/
theorem pushforward_ofZeroTube (c : σ.twistedK) {w : equivariantK0 (σ.prodSpace V).action}
    (hw : (σ.prodPairing V).IsProduct c.1 S.thomClass w) :
    ((ofZeroTube S hj h₀).pushforward σ τ (zeroTwisting hE S hj h₀) (σ.toDegreeZero c)).1 =
      hE.push hj w := by
  let f₁ : EquivariantMap G (Suspended G X 0) X := EquivariantMap.fst
  have hid : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hK : IsBundleMap (σ.prodSpace V) (σ.pullback (compFst (V := V) f₁))
      (timesMap (atZero G X) V).1
      fun p => ⟨((timesMap (atZero G X) V).1 (σ.proj p.1, p.2), p.1), rfl⟩ :=
    ⟨(((timesMap (atZero G X) V).1.continuous.comp (σ.prodSpace V).continuous_proj).prodMk
      continuous_fst).subtype_mk _, fun _ => rfl,
      fun p u => Subtype.ext (Prod.ext (congrArg (timesMap (atZero G X) V).1
        ((σ.prodSpace V).proj_act p u)) rfl),
      fun g p => Subtype.ext (Prod.ext ((congrArg (timesMap (atZero G X) V).1
        ((σ.prodSpace V).proj_smul g p)).trans ((timesMap (atZero G X) V).2 _ _)) rfl)⟩
  have hKo : IsOpenEmbedding (timesMap (atZero G X) V).1 :=
    (isHomeomorph_atZero G X).isOpenEmbedding.prodMap .id
  have h := hw.push (μ' := σ.scalarPairing (V := V) f₁) σ.isBundleMap_atZero hid hK
    (isHomeomorph_atZero G X).isOpenEmbedding .id hKo rfl rfl (fun _ _ => rfl) IsHomeomorph.id
    fun _ => rfl
  rw [hid.push_eq_self .id fun _ => rfl] at h
  have e := h.unique ((σ.scalarPairing (V := V) f₁).isProduct_exteriorProduct IsHomeomorph.id
    (σ.toDegreeZero c) S.compactThomClass)
  refine (pushforward_zero hE S hj h₀ (O := ofZeroTube S hj h₀) (M := zeroTwisting hE S hj h₀) rfl
    HEq.rfl (σ.toDegreeZero c)).trans ?_
  refine (congrArg ((isBundleMap_zeroTube hE).push (isOpenEmbedding_zeroTube hj)) e.symm).trans ?_
  refine ((isBundleMap_zeroTube hE).push_push (isOpenEmbedding_zeroTube hj) hK hKo w).trans ?_
  exact IsBundleMap.push_congr _ _ hE hj (fun _ => rfl) w

end KOrientation

end KTheory
