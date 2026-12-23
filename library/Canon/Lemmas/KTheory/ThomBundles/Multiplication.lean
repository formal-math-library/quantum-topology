/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.PulledProducts
import Canon.Lemmas.KTheory.PushForward.TwoSteps

/-!
# Multiplication by classes over a map

Let `Y` and `Z` be spaces over the base `X` of a twisting, and `u` a class with compact supports on
a space `V`.  A proper map `Z → Y × V` over `X` gives a homomorphism from the twisted `K`-group of
`Y` to that of `Z`: the exterior product with `u`, pulled back to `Z`.

## Main definitions

* `KTheory.CompactOperatorBundle.pullOver`: pull-back along a proper map over `X`.
* `KTheory.CompactOperatorBundle.mulOver`: multiplication by a class over a map.

## Main results

* `KTheory.CompactOperatorBundle.mulOver_mulOver`: a composite is multiplication by the product.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X Y Z V H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  {a : EquivariantMap G Y X} {b : EquivariantMap G Z X}

/-- An equivariant map over `X` as a map of the pull-backs of a twisting. -/
theorem isBundleMap_over (h : EquivariantMap G Z Y) (hb : ∀ z, a.1 (h.1 z) = b.1 z) :
    IsBundleMap (τ.pullback b) ((τ.pullback a).along (.id G)) h.1 (τ.frameMap b a h hb) where
  continuous_map := (τ.isBundleMap_frameMap b a h hb).continuous_map
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := (τ.isBundleMap_frameMap b a h hb).map_smul g q

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Pull-back along a proper map over `X`**, for the pull-backs of a twisting of `X`. -/
def pullOver (h : EquivariantMap G Z Y) (hh : IsProperMap h.1) (hb : ∀ z, a.1 (h.1 z) = b.1 z) :
    (τ.pullback a).twistedK →+ (τ.pullback b).twistedK :=
  (τ.isBundleMap_over h hb).twistedMap hh

/-- **Multiplication by a class `u` over `V` along a map `z : Z → Y × V`**: the exterior product
with `u`, pulled back to `Z`. -/
def mulOver (z : EquivariantMap G Z (Y × V)) (hz : IsProperMap z.1)
    (hb : ∀ t, a.1 (z.1 t).1 = b.1 t) (u : (trivialTwisting G V ℂ).twistedK) :
    (τ.pullback a).twistedK →+ (τ.pullback b).twistedK :=
  (τ.pullOver (a := compFst (V := V) a) z hz hb).comp
    (((τ.scalarPairing (V := V) a).exteriorProduct IsHomeomorph.id).flip u)

/-- The class of a pull-back. -/
theorem coe_pullOver (h : EquivariantMap G Z Y) (hh : IsProperMap h.1)
    (hb : ∀ z, a.1 (h.1 z) = b.1 z) (x : (τ.pullback a).twistedK) :
    (τ.pullOver h hh hb x).1 = (τ.isBundleMap_over h hb).k0Map hh x.1 :=
  rfl

/-- Pull-back over `X` is functorial. -/
theorem pullOver_pullOver {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    {c : EquivariantMap G W X} (h : EquivariantMap G Z Y) (hh : IsProperMap h.1)
    (hb : ∀ z, a.1 (h.1 z) = b.1 z) (k : EquivariantMap G W Z) (hk : IsProperMap k.1)
    (hc : ∀ w, b.1 (k.1 w) = c.1 w) (l : EquivariantMap G W Y) (hl : IsProperMap l.1)
    (hlc : ∀ w, a.1 (l.1 w) = c.1 w) (e : ∀ w, l.1 w = h.1 (k.1 w)) (x : (τ.pullback a).twistedK) :
    τ.pullOver k hk hc (τ.pullOver h hh hb x) = τ.pullOver l hl hlc x := by
  have e₁ : (l.1 : W → Y) = h.1 ∘ k.1 := funext e
  have e₂ : τ.frameMap c a l hlc = τ.frameMap b a h hb ∘ τ.frameMap c b k hc :=
    funext fun q => Subtype.ext (Prod.ext (e q.1.1) rfl)
  exact (τ.isBundleMap_over h hb).twistedMap_twistedMap hh (τ.isBundleMap_over k hc) hk
    (τ.isBundleMap_over l hlc) hl e₁ e₂ x

/-- Pull-back along the identity is the identity. -/
theorem pullOver_id (h : EquivariantMap G Y Y) (hh : IsProperMap h.1)
    (hb : ∀ y, a.1 (h.1 y) = a.1 y) (e : ∀ y, h.1 y = y) (x : (τ.pullback a).twistedK) :
    τ.pullOver h hh hb x = x := by
  obtain rfl : h = ⟨.id Y, fun _ _ => rfl⟩ := Subtype.ext (ContinuousMap.ext e)
  exact Subtype.ext (FurtherNotions.TwistedDegree.k0Map_id _ x.1)

/-- A pulled back factor may be pulled back after the product. -/
theorem exteriorProduct_pullOver (h : EquivariantMap G Z Y) (hh : IsProperMap h.1)
    (hb : ∀ z, a.1 (h.1 z) = b.1 z) (x : (τ.pullback a).twistedK)
    (u : (trivialTwisting G V ℂ).twistedK) :
    (τ.scalarPairing (V := V) b).exteriorProduct IsHomeomorph.id (τ.pullOver h hh hb x) u =
      τ.pullOver (a := compFst (V := V) a) (b := compFst (V := V) b)
        (h.prodMap ⟨.id V, fun _ _ => rfl⟩) (hh.prodMap isProperMap_id) (fun z => hb z.1)
        ((τ.scalarPairing (V := V) a).exteriorProduct IsHomeomorph.id x u) := by
  have h₁ := (Pairing.exteriorProduct_eq_iff (τ.scalarPairing (V := V) a)
    IsHomeomorph.id x u _).1 rfl
  refine (Pairing.exteriorProduct_eq_iff _ _ _ _ _).2 ?_
  have hid : IsBundleMap (trivialTwisting G V ℂ)
      ((trivialTwisting G V ℂ).along (ContinuousMonoidHom.id G)) (Along.mk _) (Along.mk _) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := h₁.k0Map (μ' := τ.scalarPairing (V := V) b) IsHomeomorph.id
    (τ.isBundleMap_over h hb) hh hid isProperMap_id
    (τ.isBundleMap_over (a := compFst (V := V) a) (b := compFst (V := V) b)
      (h.prodMap ⟨.id V, fun _ _ => rfl⟩) fun z => hb z.1) (hh.prodMap isProperMap_id) rfl rfl
    fun _ _ => rfl
  rw [FurtherNotions.TwistedDegree.k0Map_id] at hp
  exact hp

/-- Multiplication is additive in the class. -/
theorem mulOver_add (z : EquivariantMap G Z (Y × V)) (hz : IsProperMap z.1)
    (hb : ∀ t, a.1 (z.1 t).1 = b.1 t) (u v : (trivialTwisting G V ℂ).twistedK) :
    τ.mulOver z hz hb (u + v) = τ.mulOver z hz hb u + τ.mulOver z hz hb v :=
  AddMonoidHom.ext fun x => (congrArg (τ.pullOver (a := compFst (V := V) a) z hz hb)
    (map_add ((τ.scalarPairing (V := V) a).exteriorProduct IsHomeomorph.id x) u v)).trans
      (map_add _ _ _)

section maps

variable {W V' : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace V'] [MulAction G V'] [ContinuousSMul G V'] {c : EquivariantMap G W X}
  (z : EquivariantMap G Z (Y × V)) (hz : IsProperMap z.1) (hb : ∀ t, a.1 (z.1 t).1 = b.1 t)

/-- Multiplication followed by a pull-back is a multiplication. -/
theorem pullOver_mulOver (k : EquivariantMap G W Z) (hk : IsProperMap k.1)
    (hc : ∀ w, b.1 (k.1 w) = c.1 w) (l : EquivariantMap G W (Y × V)) (hl : IsProperMap l.1)
    (hlc : ∀ w, a.1 (l.1 w).1 = c.1 w) (e : ∀ w, l.1 w = z.1 (k.1 w))
    (u : (trivialTwisting G V ℂ).twistedK) (x : (τ.pullback a).twistedK) :
    τ.pullOver k hk hc (τ.mulOver z hz hb u x) = τ.mulOver l hl hlc u x :=
  τ.pullOver_pullOver (a := compFst (V := V) a) z hz hb k hk hc l hl hlc e _

/-- A pull-back followed by a multiplication is a multiplication. -/
theorem mulOver_pullOver (k : EquivariantMap G W (Z × V)) (hk : IsProperMap k.1)
    (hc : ∀ w, b.1 (k.1 w).1 = c.1 w) (h : EquivariantMap G Z Y) (hh : IsProperMap h.1)
    (hhb : ∀ t, a.1 (h.1 t) = b.1 t) (l : EquivariantMap G W (Y × V)) (hl : IsProperMap l.1)
    (hlc : ∀ w, a.1 (l.1 w).1 = c.1 w) (e : ∀ w, l.1 w = (h.1 (k.1 w).1, (k.1 w).2))
    (u : (trivialTwisting G V ℂ).twistedK) (x : (τ.pullback a).twistedK) :
    τ.mulOver k hk hc u (τ.pullOver h hh hhb x) = τ.mulOver l hl hlc u x :=
  (congrArg (τ.pullOver (a := compFst (V := V) b) k hk hc)
    (τ.exteriorProduct_pullOver h hh hhb x u)).trans
      (τ.pullOver_pullOver (a := compFst (V := V) a) (b := compFst (V := V) b) _ _ _ k hk hc l hl
        hlc e _)

/-- Multiplication by a pulled back class. -/
theorem mulOver_twistedMap (q : EquivariantMap G V V') (hq : IsProperMap q.1)
    (l : EquivariantMap G Z (Y × V')) (hl : IsProperMap l.1) (hlb : ∀ t, a.1 (l.1 t).1 = b.1 t)
    (e : ∀ t, l.1 t = ((z.1 t).1, q.1 (z.1 t).2)) (u : (trivialTwisting G V' ℂ).twistedK)
    (x : (τ.pullback a).twistedK) :
    τ.mulOver z hz hb ((isBundleMap_trivial q).twistedMap hq u) x = τ.mulOver l hl hlb u x := by
  have e₁ : (l.1 : Z → Y × V') = (fun w : Y × V => (w.1, q.1 w.2)) ∘ z.1 := funext e
  have e₂ : τ.frameMap b (compFst (V := V') a) l hlb =
      (fun p => ⟨((p.1.1.1, q.1 p.1.1.2), p.1.2), p.2⟩) ∘ τ.frameMap b (compFst (V := V) a) z hb :=
    funext fun p => Subtype.ext (Prod.ext (e p.1.1) rfl)
  exact (congrArg (τ.pullOver (a := compFst (V := V) a) z hz hb)
    (τ.exteriorProduct_twistedMap a q hq x u)).trans
      ((isBundleMap_sndMap τ a q).twistedMap_twistedMap (isProperMap_id.prodMap hq)
        (τ.isBundleMap_over (a := compFst (V := V) a) z hb) hz
        (τ.isBundleMap_over (a := compFst (V := V') a) l hlb) hl e₁ e₂ _)

end maps

section product

variable {V' : Type*} [TopologicalSpace V'] [MulAction G V'] [ContinuousSMul G V']
  [T2Space Y] [T2Space V] [T2Space V'] {u : (trivialTwisting G V ℂ).twistedK}
  {u' : (trivialTwisting G V' ℂ).twistedK} {w : (trivialTwisting G (V × V') ℂ).twistedK}
  (hw : (trivialPairing G V V').IsProduct u.1 u'.1 w.1)

include hw in
/-- Exterior products with two classes, one after the other. -/
theorem exteriorProduct_exteriorProduct (x : (τ.pullback a).twistedK) :
    (τ.scalarPairing (V := V') (compFst (V := V) a)).exteriorProduct IsHomeomorph.id
        ((τ.scalarPairing (V := V) a).exteriorProduct IsHomeomorph.id x u) u' =
      τ.pullOver (a := compFst (V := V × V') a) (b := compFst (V := V') (compFst (V := V) a))
        (EquivariantMap.prodAssoc G Y V V') EquivariantMap.isHomeomorph_prodAssoc.isProperMap
        (fun _ => rfl) ((τ.scalarPairing (V := V × V') a).exteriorProduct IsHomeomorph.id x w) := by
  have h := τ.isProduct_scalarPairing_assoc a hw
    ((Pairing.exteriorProduct_eq_iff (τ.scalarPairing (V := V) a) IsHomeomorph.id x u _).1 rfl)
    ((Pairing.exteriorProduct_eq_iff (τ.scalarPairing (V := V') (compFst (V := V) a))
      IsHomeomorph.id _ u' _).1 rfl)
  have h' := ((Pairing.exteriorProduct_eq_iff (τ.scalarPairing (V := V × V') a) IsHomeomorph.id x w
    _).1 rfl).unique h
  refine Subtype.ext (τ.injective_pushOpen_prodAssoc a (h'.symm.trans ?_))
  exact ((τ.isBundleMap_frameMap (compFst (V := V') (compFst (V := V) a)) (compFst (V := V × V') a)
    (EquivariantMap.prodAssoc G Y V V') fun _ => rfl).push_k0Map
      EquivariantMap.isHomeomorph_prodAssoc (τ.isBundleMap_over _ _) _ (fun _ => rfl) _).symm

include hw in
/-- **A composite of two multiplications** is the multiplication by the product of the classes. -/
theorem mulOver_mulOver {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    {c : EquivariantMap G W X} (z : EquivariantMap G Z (Y × V)) (hz : IsProperMap z.1)
    (hb : ∀ t, a.1 (z.1 t).1 = b.1 t) (k : EquivariantMap G W (Z × V')) (hk : IsProperMap k.1)
    (hc : ∀ t, b.1 (k.1 t).1 = c.1 t) (l : EquivariantMap G W (Y × (V × V')))
    (hl : IsProperMap l.1) (hlc : ∀ t, a.1 (l.1 t).1 = c.1 t)
    (e : ∀ t, l.1 t = ((z.1 (k.1 t).1).1, ((z.1 (k.1 t).1).2, (k.1 t).2)))
    (x : (τ.pullback a).twistedK) :
    τ.mulOver k hk hc u' (τ.mulOver z hz hb u x) = τ.mulOver l hl hlc w x := by
  let m : EquivariantMap G W ((Y × V) × V') :=
    ⟨⟨fun t => (z.1 (k.1 t).1, (k.1 t).2), by fun_prop⟩, fun g t =>
      (congrArg (fun q : Z × V' => (z.1 q.1, q.2)) (k.2 g t)).trans
        (Prod.ext (z.2 g (k.1 t).1) rfl)⟩
  have hm : IsProperMap m.1 := (hz.prodMap isProperMap_id).comp hk
  have hmc : ∀ t, a.1 (m.1 t).1.1 = c.1 t := fun t => (hb _).trans (hc t)
  refine (τ.mulOver_pullOver (a := compFst (V := V) a) k hk hc z hz hb m hm hmc (fun _ => rfl) u'
    _).trans ?_
  refine (congrArg (τ.pullOver (a := compFst (V := V') (compFst (V := V) a)) m hm hmc)
    (τ.exteriorProduct_exteriorProduct hw x)).trans ?_
  exact τ.pullOver_pullOver (a := compFst (V := V × V') a)
    (b := compFst (V := V') (compFst (V := V) a)) _ _ _ m hm hmc l hl hlc e _

end product

end KTheory.CompactOperatorBundle
