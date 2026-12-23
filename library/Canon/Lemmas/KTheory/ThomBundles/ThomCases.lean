/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle
import Canon.Lemmas.KTheory.PlaneSpinors
import Canon.Lemmas.KTheory.ThomBundles.Multiplication
import Canon.Lemmas.KTheory.ThomUnitFactor

/-!
# Thom homomorphisms are multiplications

The Thom homomorphisms of a representation with spinors and of a `K`-oriented vector bundle are
multiplications by Thom classes, and multiplication by the class one is pull-back.

## Main results

* `KTheory.CompactOperatorBundle.thomHom_eq_mulOver`: representations.
* `KTheory.KOrientedBundle.thomHom_eq_mulOver`: vector bundles.
* `KTheory.CompactOperatorBundle.mulOver_one`: the class one.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

variable {G X Y Z V H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- **The Thom homomorphism of a vector bundle** is multiplication by its Thom class. -/
theorem KOrientedBundle.thomHom_eq_mulOver [T2Space X] [CompactSpace X] (N : KOrientedBundle G X)
    (a : ℕ) : N.thomHom a τ = τ.mulOver (a := EquivariantMap.fst) (b := N.toBase a)
      ⟨⟨N.graph a, (N.isProperMap_graph a).continuous⟩, fun g v =>
        Prod.ext (Prod.ext (N.proj_smul g v.1) rfl) rfl⟩ (N.isProperMap_graph a) (fun _ => rfl)
      N.thomClass :=
  rfl

namespace CompactOperatorBundle

variable {a : EquivariantMap G Y X} {b : EquivariantMap G Z X}

/-- **The Thom homomorphism of a representation** is multiplication by its Thom class. -/
theorem thomHom_eq_mulOver [AddCommGroup V] [Module ℝ V] {q : V → ℝ} (S : SpinorModule G V q) :
    τ.thomHom a S = τ.mulOver (b := compFst (V := V) a) ⟨.id (Y × V), fun _ _ => rfl⟩
      isProperMap_id (fun _ => rfl) S.compactThomClass := by
  refine AddMonoidHom.ext fun x => ?_
  exact (τ.pullOver_id (a := compFst (V := V) a) ⟨.id (Y × V), fun _ _ => rfl⟩ isProperMap_id
    (fun _ => rfl) (fun _ => rfl) (τ.thomHom a S x)).symm

/-- The class one of a compact space. -/
def oneTwisted (G V : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [CompactSpace V] :
    (trivialTwisting G V ℂ).twistedK :=
  ⟨(trivialTwisting G V ℂ).oneClass (isSection_one _), augmentation_oneClass _ _⟩

/-- The class one is pulled back to the class one. -/
theorem twistedMap_oneTwisted {V' : Type*} [TopologicalSpace V'] [MulAction G V']
    [ContinuousSMul G V'] [CompactSpace V] [CompactSpace V'] (q : EquivariantMap G V V')
    (hq : IsProperMap q.1) :
    (isBundleMap_trivial q).twistedMap hq (oneTwisted G V') = oneTwisted G V :=
  Subtype.ext ((isBundleMap_trivial q).k0Map_oneClass hq _ _)

section one

/-- The point with its trivial action. -/
abbrev OnePt (G : Type*) : Type :=
  WithTrivialAction G PUnit.{1}

/-- The inclusion of a space in its product with a point. -/
def intoPoint (G Y : Type*) [Group G] [TopologicalSpace Y] [MulAction G Y] :
    EquivariantMap G Y (Y × OnePt G) :=
  ⟨⟨fun y => (y, default), by fun_prop⟩, fun _ _ => rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G Y] [TopologicalSpace G] in
/-- It is proper. -/
theorem isProperMap_intoPoint : IsProperMap (intoPoint G Y).1 :=
  (Homeomorph.prodUnique Y (OnePt G)).symm.isHomeomorph.isProperMap

/-- **Multiplication by the class one of a point is the identity.** -/
theorem mulOver_intoPoint [T2Space Y] (x : (τ.pullback a).twistedK) :
    τ.mulOver (intoPoint G Y) isProperMap_intoPoint (fun _ => rfl) (oneTwisted G (OnePt G)) x =
      x := by
  let S : SpinorModule G (OnePt G) (fun _ => 0) := zeroSpinors fun _ => rfl
  have hS : S.compactThomClass = oneTwisted G (OnePt G) :=
    Subtype.ext (S.thomClass_eq_oneClass rfl (fun _ => rfl) rfl (isSection_one _))
  have hinj : Function.Injective (τ.mulOver (a := a) (b := a) (intoPoint G Y) isProperMap_intoPoint
      (fun _ => rfl) (oneTwisted G (OnePt G))) := fun y z h => by
    refine (τ.thomHom_bijective a S).1 ?_
    have hl := fun w : (τ.pullback (compFst (V := OnePt G) a)).twistedK =>
      (τ.pullOver_pullOver (a := compFst (V := OnePt G) a) (b := a) (intoPoint G Y)
        isProperMap_intoPoint (fun _ => rfl) EquivariantMap.fst
        (Homeomorph.prodUnique Y (OnePt G)).isHomeomorph.isProperMap (fun _ => rfl)
        ⟨.id _, fun _ _ => rfl⟩ isProperMap_id (fun _ => rfl) (fun _ => rfl) w).trans
        (τ.pullOver_id (a := compFst (V := OnePt G) a) _ _ _ (fun _ => rfl) w)
    rw [← hS] at h
    exact ((hl _).symm.trans (congrArg _ h)).trans (hl _)
  refine hinj ?_
  have hw : (trivialPairing G (OnePt G) (OnePt G)).IsProduct (oneTwisted G (OnePt G)).1
      (oneTwisted G (OnePt G)).1 (oneTwisted G (OnePt G × OnePt G)).1 :=
    Pairing.isProduct_oneClass (h := isSection_one _) _ IsHomeomorph.id _ _
  let l : EquivariantMap G Y (Y × (OnePt G × OnePt G)) :=
    ⟨⟨fun y => (y, default), by fun_prop⟩, fun _ _ => rfl⟩
  have : Unique (OnePt G × OnePt G) := ⟨⟨default⟩, fun _ => Subsingleton.elim _ _⟩
  have hl : IsProperMap l.1 :=
    (Homeomorph.prodUnique Y (OnePt G × OnePt G)).symm.isHomeomorph.isProperMap
  refine (τ.mulOver_mulOver hw (intoPoint G Y) isProperMap_intoPoint (fun _ => rfl) (intoPoint G Y)
    isProperMap_intoPoint (fun _ => rfl) l hl (fun _ => rfl) (fun _ => rfl) x).trans ?_
  have hq : IsProperMap (EquivariantMap.fst : EquivariantMap G (OnePt G × OnePt G) (OnePt G)).1 :=
    (Homeomorph.prodUnique (OnePt G) (OnePt G)).isHomeomorph.isProperMap
  rw [← twistedMap_oneTwisted
    (EquivariantMap.fst : EquivariantMap G (OnePt G × OnePt G) (OnePt G)) hq]
  exact τ.mulOver_twistedMap l hl (fun _ => rfl) _ hq (intoPoint G Y) isProperMap_intoPoint
    (fun _ => rfl) (fun _ => rfl) _ x

/-- **Multiplication by the class one** of a compact space is pull-back. -/
theorem mulOver_one [T2Space Z] [CompactSpace V] (z : EquivariantMap G Z (Y × V))
    (hz : IsProperMap z.1) (hb : ∀ t, a.1 (z.1 t).1 = b.1 t) (h : EquivariantMap G Z Y)
    (hh : IsProperMap h.1) (hhb : ∀ t, a.1 (h.1 t) = b.1 t) (e : ∀ t, (z.1 t).1 = h.1 t)
    (x : (τ.pullback a).twistedK) :
    τ.mulOver z hz hb (oneTwisted G V) x = τ.pullOver h hh hhb x := by
  let q : EquivariantMap G V (OnePt G) := ⟨⟨fun _ => default, continuous_const⟩, fun _ _ => rfl⟩
  have hq : IsProperMap q.1 := q.1.continuous.isProperMap
  let l : EquivariantMap G Z (Y × OnePt G) :=
    ⟨⟨fun t => (h.1 t, default), by fun_prop⟩, fun g t => Prod.ext (h.2 g t) rfl⟩
  have hl : IsProperMap l.1 := isProperMap_intoPoint.comp hh
  rw [← twistedMap_oneTwisted q hq]
  refine (τ.mulOver_twistedMap z hz hb q hq l hl hhb (fun t => Prod.ext (e t).symm rfl) _ x).trans
    ?_
  exact (τ.mulOver_pullOver (intoPoint G Z) isProperMap_intoPoint (fun _ => rfl) h hh hhb l hl hhb
    (fun _ => rfl) _ x).symm.trans (τ.mulOver_intoPoint _)

end one

end CompactOperatorBundle

end KTheory
