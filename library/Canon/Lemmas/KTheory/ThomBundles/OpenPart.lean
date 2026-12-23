/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardRestrict
import Canon.Lemmas.KTheory.Pontryagin.UntwistedFactors
import Canon.Lemmas.KTheory.ThomBundles.Multiplication

/-!
# Multiplication and open parts

Multiplication by a class over a map commutes with the extension by zero of classes from an open
part of the space, and the product with a class that is extended by zero is extended by zero.

## Main results

* `KTheory.CompactOperatorBundle.pullOver_twistedPushOpen`: base change.
* `KTheory.CompactOperatorBundle.mulOver_twistedPushOpen`: products of classes extended by zero.
* `KTheory.CompactOperatorBundle.mulOver_scalarPushOpen`: products with a class extended by zero.
-/

noncomputable section

open Topology FurtherNotions.TwistedDegree

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X Y Y' Z Z' V H P : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y']
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z']
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  {a : EquivariantMap G Y X} {a' : EquivariantMap G Y' X} {b : EquivariantMap G Z X}
  {b' : EquivariantMap G Z' X} {j : EquivariantMap G Y' Y} (hj : IsOpenEmbedding j.1)
  (hja : ∀ y, a.1 (j.1 y) = a'.1 y) {k : EquivariantMap G Z' Z} (hk : IsOpenEmbedding k.1)
  (hkb : ∀ y, b.1 (k.1 y) = b'.1 y)

/-- **Base change**: extension by zero from an open part commutes with pull-back. -/
theorem pullOver_twistedPushOpen (h : EquivariantMap G Z Y) (hh : IsProperMap h.1)
    (hb : ∀ z, a.1 (h.1 z) = b.1 z) (h' : EquivariantMap G Z' Y') (hh' : IsProperMap h'.1)
    (hb' : ∀ z, a'.1 (h'.1 z) = b'.1 z) (e : ∀ z, h.1 (k.1 z) = j.1 (h'.1 z))
    (hr : ∀ z, h.1 z ∈ Set.range j.1 → z ∈ Set.range k.1) (x : (τ.pullback a').twistedK) :
    τ.pullOver h hh hb (τ.twistedPushOpen a' a j hja hj x) =
      τ.twistedPushOpen b' b k hkb hk (τ.pullOver h' hh' hb' x) := by
  refine Subtype.ext ?_
  refine (k0Map_eq_pullClass (τ.isBundleMap_over h hb) hh _).trans (Eq.trans ?_
    (congrArg (τ.pushOpen b' b k hkb hk) (k0Map_eq_pullClass (τ.isBundleMap_over h' hb') hh'
      x.1)).symm)
  exact IsBundleMapAlong.pullClass_push (isBundleMapAlong_out (τ.isBundleMap_over h hb)) hh _
    (isBundleMapAlong_out (τ.isBundleMap_over h' hb')) hh' (τ.isBundleMap_frameMap a' a j hja) hj
    (τ.isBundleMap_frameMap b' b k hkb) hk (fun q => Subtype.ext (Prod.ext (e q.1.1) rfl)) hr x.1

omit [T2Space Z] in
/-- The product of a class that is extended by zero. -/
theorem exteriorProduct_twistedPushOpen [T2Space V] (x : (τ.pullback a').twistedK)
    (u : (trivialTwisting G V ℂ).twistedK) :
    (τ.scalarPairing (V := V) a).exteriorProduct IsHomeomorph.id
        (τ.twistedPushOpen a' a j hja hj x) u =
      τ.twistedPushOpen (compFst (V := V) a') (compFst (V := V) a)
        (j.prodMap ⟨.id V, fun _ _ => rfl⟩) (fun y => hja y.1) (hj.prodMap .id)
        ((τ.scalarPairing (V := V) a').exteriorProduct IsHomeomorph.id x u) :=
  (Pairing.exteriorProduct_eq_iff _ _ _ _ _).2 (isProduct_scalarPairing_pushOpen j hja hj
    ((Pairing.exteriorProduct_eq_iff (τ.scalarPairing (V := V) a') IsHomeomorph.id x u _).1 rfl))

/-- **Multiplication commutes with extension by zero**: the product with a class that is extended by
zero from an open part is extended by zero from the preimage of this part. -/
theorem mulOver_twistedPushOpen [T2Space V] (z : EquivariantMap G Z (Y × V))
    (hz : IsProperMap z.1) (hb : ∀ t, a.1 (z.1 t).1 = b.1 t) (z' : EquivariantMap G Z' (Y' × V))
    (hz' : IsProperMap z'.1) (hb' : ∀ t, a'.1 (z'.1 t).1 = b'.1 t)
    (e : ∀ t, z.1 (k.1 t) = (j.1 (z'.1 t).1, (z'.1 t).2))
    (hr : ∀ t, (z.1 t).1 ∈ Set.range j.1 → t ∈ Set.range k.1)
    (u : (trivialTwisting G V ℂ).twistedK) (x : (τ.pullback a').twistedK) :
    τ.mulOver z hz hb u (τ.twistedPushOpen a' a j hja hj x) =
      τ.twistedPushOpen b' b k hkb hk (τ.mulOver z' hz' hb' u x) :=
  (congrArg (τ.pullOver (a := compFst (V := V) a) z hz hb)
    (τ.exteriorProduct_twistedPushOpen hj hja x u)).trans
      (τ.pullOver_twistedPushOpen (a := compFst (V := V) a) (a' := compFst (V := V) a') _ _ hk hkb
        z hz hb z' hz' hb' e (fun t ht => hr t (by
          obtain ⟨y, hy⟩ := ht
          exact ⟨y.1, congrArg Prod.fst hy⟩)) _)

section scalar

variable {V' : Type*} [TopologicalSpace V'] [MulAction G V'] [ContinuousSMul G V'] [T2Space V]
  {i : EquivariantMap G V' V} (hi : IsOpenEmbedding i.1)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space V] in
/-- An equivariant map as a map of the trivial twistings. -/
theorem isBundleMap_trivialMap (i : EquivariantMap G V' V) :
    IsBundleMap (trivialTwisting G V' ℂ) (trivialTwisting G V ℂ) i.1 (fun p => (i.1 p.1, p.2)) where
  continuous_map := (i.1.continuous.comp continuous_fst).prodMk continuous_snd
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g p := Prod.ext (i.2 g p.1) rfl

/-- Extension by zero of scalar classes from an open part. -/
def scalarPushOpen : (trivialTwisting G V' ℂ).twistedK →+ (trivialTwisting G V ℂ).twistedK :=
  (((isBundleMap_trivialMap i).push hi).comp (trivialTwisting G V' ℂ).twistedK.subtype).codRestrict
    _ fun x => (isBundleMap_trivialMap i).push_mem_twistedK hi x.2

/-- The product with a scalar class that is extended by zero. -/
theorem exteriorProduct_scalarPushOpen (x : (τ.pullback a).twistedK)
    (u : (trivialTwisting G V' ℂ).twistedK) :
    (τ.scalarPairing (V := V) a).exteriorProduct IsHomeomorph.id x (scalarPushOpen hi u) =
      τ.twistedPushOpen (compFst (V := V') a) (compFst (V := V) a)
        (EquivariantMap.prodMap ⟨.id Y, fun _ _ => rfl⟩ i) (fun _ => rfl)
        (IsOpenEmbedding.id.prodMap hi)
        ((τ.scalarPairing (V := V') a).exteriorProduct IsHomeomorph.id x u) := by
  have h := (Pairing.exteriorProduct_eq_iff (τ.scalarPairing (V := V') a)
    IsHomeomorph.id x u _).1 rfl
  refine (Pairing.exteriorProduct_eq_iff _ _ _ _ _).2 ?_
  have hid : IsBundleMap (τ.pullback a) (τ.pullback a) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := h.push (μ' := τ.scalarPairing (V := V) a) hid (isBundleMap_trivialMap i)
    (τ.isBundleMap_frameMap (compFst (V := V') a) (compFst (V := V) a)
      (EquivariantMap.prodMap ⟨.id Y, fun _ _ => rfl⟩ i) fun _ => rfl) .id hi
    (IsOpenEmbedding.id.prodMap hi) rfl rfl (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  rw [hid.push_eq_self _ fun _ => rfl] at hp
  exact hp

/-- **Multiplication by a class that is extended by zero** from an open part `V'` of `V` is extended
by zero from the preimage of `V'`. -/
theorem mulOver_scalarPushOpen (z : EquivariantMap G Z (Y × V)) (hz : IsProperMap z.1)
    (hb : ∀ t, a.1 (z.1 t).1 = b.1 t) (z' : EquivariantMap G Z' (Y × V')) (hz' : IsProperMap z'.1)
    (hb' : ∀ t, a.1 (z'.1 t).1 = b'.1 t) (e : ∀ t, z.1 (k.1 t) = ((z'.1 t).1, i.1 (z'.1 t).2))
    (hr : ∀ t, (z.1 t).2 ∈ Set.range i.1 → t ∈ Set.range k.1)
    (u : (trivialTwisting G V' ℂ).twistedK) (x : (τ.pullback a).twistedK) :
    τ.mulOver z hz hb (scalarPushOpen hi u) x =
      τ.twistedPushOpen b' b k hkb hk (τ.mulOver z' hz' hb' u x) :=
  (congrArg (τ.pullOver (a := compFst (V := V) a) z hz hb)
    (τ.exteriorProduct_scalarPushOpen hi x u)).trans
      (τ.pullOver_twistedPushOpen (a := compFst (V := V) a) (a' := compFst (V := V') a) _ _ hk hkb
        z hz hb z' hz' hb' e (fun t ht => hr t (by
          obtain ⟨y, hy⟩ := ht
          exact ⟨y.2, congrArg Prod.snd hy⟩)) _)

end scalar

end KTheory.CompactOperatorBundle
