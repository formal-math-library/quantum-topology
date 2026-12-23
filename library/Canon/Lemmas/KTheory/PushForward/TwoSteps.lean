/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.TwistedThom
import Canon.Lemmas.KTheory.PushForward.OpenEmbedding
import Canon.Lemmas.KTheory.PushForward.PulledProducts
import Canon.Lemmas.KTheory.SpinorSum
import Canon.Lemmas.KTheory.UntwistedFactor

/-!
# Push-forwards with a thickening in two steps

The Thom homomorphism of a direct sum is the composite of those of the summands.  So the thickening
of a `K`-orientation may be given as a sum, by an open embedding in the product with one summand and
then with the other.

## Main definitions

* `KTheory.KOrientation.ofSteps`: the `K`-orientation.

## Main results

* `KTheory.CompactOperatorBundle.thomHom_sum`: the Thom homomorphism of a direct sum.
* `KTheory.KOrientation.pushforward_ofSteps_eq_iff`: the push-forward.
* `KTheory.KOrientation.pushforward_eq_iff_of_steps`: the same for products with the Thom classes.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

namespace CompactOperatorBundle

variable {G V W X Y H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace V] [T2Space V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The push-forward along a change of brackets is injective. -/
theorem injective_pushOpen_prodAssoc (f : EquivariantMap G Y X) :
    Function.Injective (τ.pushOpen (compFst (V := W) (compFst (V := V) f)) (compFst (V := V × W) f)
      (EquivariantMap.prodAssoc G Y V W) (fun _ => rfl)
      EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding) := by
  let k : EquivariantMap G (Y × (V × W)) ((Y × V) × W) :=
    ⟨⟨fun v => ((v.1, v.2.1), v.2.2), by fun_prop⟩, fun _ _ => rfl⟩
  have hk : IsOpenEmbedding k.1 := (Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding
  let A := τ.isBundleMap_frameMap (compFst (V := W) (compFst (V := V) f)) (compFst (V := V × W) f)
    (EquivariantMap.prodAssoc G Y V W) fun _ => rfl
  let B := τ.isBundleMap_frameMap (compFst (V := V × W) f) (compFst (V := W) (compFst (V := V) f))
    k fun _ => rfl
  have hA := (EquivariantMap.isHomeomorph_prodAssoc (G := G) (A := Y) (B := V)
    (C := W)).isOpenEmbedding
  exact Function.LeftInverse.injective (g := B.push hk) fun w =>
    (B.push_push hk A hA w).trans ((B.comp A).push_eq_self _ (fun _ => rfl) w)

variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {q : V → ℝ} {r : W → ℝ}
  [LocallyCompactSpace V] [LocallyCompactSpace W]

/-- **The Thom homomorphism of a direct sum** is that of one summand, followed by that of the
other. -/
theorem thomHom_sum (f : EquivariantMap G Y X) (S : SpinorModule G V q) (T : SpinorModule G W r)
    (x : (τ.pullback f).twistedK) :
    (τ.thomHom f (S.prod T) x).1 = τ.pushOpen (compFst (V := W) (compFst (V := V) f))
      (compFst (V := V × W) f) (EquivariantMap.prodAssoc G Y V W) (fun _ => rfl)
      EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding
      (τ.thomHom (compFst (V := V) f) T (τ.thomHom f S x)).1 := by
  have h := τ.isProduct_scalarPairing_assoc f (S.isProduct_thomClass T)
    ((Pairing.exteriorProduct_eq_iff (τ.scalarPairing f) IsHomeomorph.id x
      S.compactThomClass _).1 rfl)
    ((Pairing.exteriorProduct_eq_iff (τ.scalarPairing (compFst (V := V) f)) IsHomeomorph.id
      (τ.thomHom f S x) T.compactThomClass _).1 rfl)
  exact ((Pairing.exteriorProduct_eq_iff (τ.scalarPairing f) IsHomeomorph.id x
    (S.prod T).compactThomClass _).1 rfl).unique h

end CompactOperatorBundle

namespace KOrientation

section tube

variable {G X Y Y₀ V W₁ W₂ : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Y₀] [MulAction G Y₀]
  [TopologicalSpace V] [MulAction G V] [TopologicalSpace W₁] [MulAction G W₁]
  [TopologicalSpace W₂] [MulAction G W₂] {a b : ℕ} (e : EquivariantMap G (Suspended G X a) Y₀)
  (j : EquivariantMap G (Y₀ × V) ((Suspended G Y b × W₁) × W₂))

/-- A tubular neighbourhood in the product with two representations, in the coordinates of a
`K`-orientation. -/
def stepTube : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × (W₁ × W₂)) :=
  (EquivariantMap.prodAssoc G (Suspended G Y b) W₁ W₂).compMap (j.compMap (timesMap e V))

variable {e j} in
/-- It is an open embedding. -/
theorem isOpenEmbedding_stepTube (he : IsHomeomorph e.1) (hj : IsOpenEmbedding j.1) :
    IsOpenEmbedding (stepTube e j).1 :=
  (EquivariantMap.isHomeomorph_prodAssoc (G := G)).isOpenEmbedding.comp
    (hj.comp (he.isOpenEmbedding.prodMap .id))

variable [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y]
  [ContinuousSMul G V] [ContinuousSMul G W₁] [ContinuousSMul G W₂]
  {H P Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H Q} {τ : CompactOperatorBundle G Y H P}
  {f : EquivariantMap G X Y} {F : Q → P} (hF : IsBundleMap σ τ f.1 F) {e j}
  {c : EquivariantMap G Y₀ Y} (hc : ∀ z, c.1 (e.1 z) = f.1 z.1)
  (hjc : ∀ v, (j.1 v).1.1.1 = c.1 v.1)

include hc hjc in
/-- A map of twistings over `f` gives one over the tubular neighbourhood. -/
theorem isBundleMap_stepTube : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (compFst (V := W₁ × W₂)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))) (stepTube e j).1
    (pullbackFrames hF _ _ (stepTube e j) fun z => (hjc (e.1 z.1, z.2)).trans (hc z.1)) :=
  isBundleMap_pullbackFrames hF _ _ (stepTube e j) _

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space Y₀] [ContinuousSMul G Y₀]
  [T2Space V] [T2Space W₁] [T2Space W₂] (he : IsHomeomorph e.1) (hj : IsOpenEmbedding j.1)

/-- The push-forward along the tubular neighbourhood in steps. -/
theorem push_stepTube (z : equivariantK0 (σ.pullback (compFst (V := V)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))).action) :
    (isBundleMap_stepTube hF hc hjc).push (isOpenEmbedding_stepTube he hj) z =
      τ.pushOpen (compFst (V := W₂) (compFst (V := W₁)
          (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)))
        (compFst (V := W₁ × W₂) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))
        (EquivariantMap.prodAssoc G (Suspended G Y b) W₁ W₂) (fun _ => rfl)
        EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding
        (τ.pushOpen (compFst c) (compFst (compFst (EquivariantMap.fst :
            EquivariantMap G (Suspended G Y b) Y))) j hjc hj
          ((isBundleMap_pullbackFrames hF (compFst (V := V) (EquivariantMap.fst :
            EquivariantMap G (Suspended G X a) X)) (compFst c) (timesMap e V) fun z => hc z.1).push
              (he.isOpenEmbedding.prodMap .id) z)) := by
  let f₁ : EquivariantMap G (Suspended G X a) X := EquivariantMap.fst
  let f₂ : EquivariantMap G (Suspended G Y b) Y := EquivariantMap.fst
  let A := τ.isBundleMap_frameMap (compFst (V := W₂) (compFst (V := W₁) f₂))
    (compFst (V := W₁ × W₂) f₂) (EquivariantMap.prodAssoc G (Suspended G Y b) W₁ W₂) fun _ => rfl
  let B := τ.isBundleMap_frameMap (compFst (V := V) c) (compFst (V := W₂) (compFst (V := W₁) f₂))
    j hjc
  let C := isBundleMap_pullbackFrames hF (compFst (V := V) f₁) (compFst c) (timesMap e V)
    fun z => hc z.1
  have hA := (EquivariantMap.isHomeomorph_prodAssoc (G := G) (A := Suspended G Y b) (B := W₁)
    (C := W₂)).isOpenEmbedding
  have hC := he.isOpenEmbedding.prodMap (IsOpenEmbedding.id (X := V))
  exact ((isBundleMap_stepTube hF hc hjc).push_congr _ (A.comp (B.comp C)) (hA.comp (hj.comp hC))
    (fun _ => rfl) z).trans ((A.push_push hA (B.comp C) (hj.comp hC) z).symm.trans
      (congrArg (A.push hA) (B.push_push hj C hC z).symm))

end tube

variable {G X Y Y₀ V W₁ W₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Y₀] [MulAction G Y₀]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W₁] [Module ℝ W₁] [TopologicalSpace W₁] [T2Space W₁] [MulAction G W₁]
  [ContinuousSMul G W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂] [T2Space W₂]
  [MulAction G W₂] [ContinuousSMul G W₂] {q : V → ℝ} {r₁ : W₁ → ℝ} {r₂ : W₂ → ℝ}
  (S : SpinorModule G V q) (T₁ : SpinorModule G W₁ r₁) (T₂ : SpinorModule G W₂ r₂)
  {f : EquivariantMap G X Y} {a b : ℕ} {e : EquivariantMap G (Suspended G X a) Y₀}
  (he : IsHomeomorph e.1) {j : EquivariantMap G (Y₀ × V) ((Suspended G Y b × W₁) × W₂)}
  (hj : IsOpenEmbedding j.1)

/-- **The `K`-orientation** of a map by a tubular neighbourhood in the product with two
representations. -/
abbrev ofSteps (h₀ : ∀ z, (j.1 (e.1 z, 0)).1.1.1 = f.1 z.1) : KOrientation f a b :=
  ofEmbedding S (T₁.prod T₂) (stepTube e j) (isOpenEmbedding_stepTube he hj) fun x t => h₀ (x, t)

variable [T2Space Y] [ContinuousSMul G Y] [T2Space Y₀] [ContinuousSMul G Y₀]
  [LocallyCompactSpace W₁] [LocallyCompactSpace W₂]
  {H P Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H Q} {τ : CompactOperatorBundle G Y H P} {F : Q → P}
  (hF : IsBundleMap σ τ f.1 F)
  {c : EquivariantMap G Y₀ Y} (hc : ∀ z, c.1 (e.1 z) = f.1 z.1)
  (hjc : ∀ v, (j.1 v).1.1.1 = c.1 v.1)

/-- The identification of the twistings on the tubular neighbourhood. -/
abbrev stepTwisting : MoritaEquivalence
    (σ.pullback ((ofSteps S T₁ T₂ he hj fun z => (hjc (e.1 z, 0)).trans (hc z)).normal.toBase a))
    (τ.pullback (ofSteps S T₁ T₂ he hj fun z => (hjc (e.1 z, 0)).trans (hc z)).tubeToBase) :=
  .ofIsBundleMap (isBundleMap_tubeFrames _ (KOrientedBundle.productCoordinate S)
    (stepTube e j) (fun _ => rfl) σ τ (isBundleMap_stepTube hF hc hjc))

/-- **The push-forward in two steps.**  The class `y` is the push-forward of `x` if the push-forward
along the tubular neighbourhood takes the product of `x` with the Thom class of the normal bundle to
the product of `y` with the Thom classes of the two representations. -/
theorem pushforward_ofSteps_eq_iff (x : σ.TwistedKDegree a) (y : τ.TwistedKDegree b) :
    (ofSteps S T₁ T₂ he hj fun z => (hjc (e.1 z, 0)).trans (hc z)).pushforward σ τ
        (stepTwisting S T₁ T₂ he hj hF hc hjc) x = y ↔
      τ.pushOpen (compFst c) (compFst (compFst (EquivariantMap.fst :
          EquivariantMap G (Suspended G Y b) Y))) j hjc hj
          (τ.thomHom c S ⟨(isBundleMap_pullbackFrames hF EquivariantMap.fst
            c e hc).push he.isOpenEmbedding x.1, IsBundleMap.push_mem_twistedK _ _ x.2⟩).1 =
        (τ.thomHom (compFst (V := W₁)
            (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) T₂
          (τ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) T₁ y)).1 := by
  have h := pushforward_ofEmbedding_eq_iff σ τ S (T₁.prod T₂)
    (isOpenEmbedding_stepTube he hj) (fun x t => (hjc (e.1 (x, t), 0)).trans (hc (x, t)))
    (isBundleMap_stepTube hF hc hjc) x y
  have h₁ := τ.thomHom_sum (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) T₁ T₂ y
  have h₂ := congrArg Subtype.val (thomHom_push S hF (EquivariantMap.fst :
    EquivariantMap G (Suspended G X a) X) c he.isOpenEmbedding hc x)
  have h₃ := push_stepTube hF hc hjc he hj (σ.thomHom (EquivariantMap.fst :
    EquivariantMap G (Suspended G X a) X) S x).1
  have hi := τ.injective_pushOpen_prodAssoc (V := W₁) (W := W₂)
    (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)
  with_reducible_and_instances refine h.trans ?_
  have h₄ := congrArg (τ.pushOpen (compFst (V := V) c) (compFst (V := W₂) (compFst (V := W₁)
    (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))) j hjc hj) h₂
  with_reducible_and_instances
    exact ⟨fun h => h₄.trans (hi.eq_iff.1 (h₃.symm.trans (h.symm.trans h₁))),
      fun h => h₁.trans ((congrArg _ (h.symm.trans h₄)).trans h₃.symm)⟩

/-- The push-forward in two steps, for an orientation `O` and an identification `M` of twistings
that are given in this way and for classes that are products with the Thom classes. -/
theorem pushforward_eq_iff_of_steps {O : KOrientation f a b}
    {M : MoritaEquivalence (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase)}
    (hO : O = ofSteps S T₁ T₂ he hj fun z => (hjc (e.1 z, 0)).trans (hc z))
    (hM : M ≍ stepTwisting S T₁ T₂ he hj hF hc hjc) {x : σ.TwistedKDegree a}
    {y : τ.TwistedKDegree b} {w w' y' z}
    (hx : (isBundleMap_pullbackFrames hF EquivariantMap.fst c e hc).push he.isOpenEmbedding x.1 = w)
    (hw : τ.IsThomImage c S w w')
    (hy : τ.IsThomImage (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) T₁ y.1 y')
    (hz : τ.IsThomImage (compFst (V := W₁)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) T₂ y' z) :
    O.pushforward σ τ M x = y ↔ τ.pushOpen (compFst c)
      (compFst (compFst (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))) j hjc hj w' =
        z := by
  subst hO hx
  obtain rfl := eq_of_heq hM
  obtain rfl := hw.unique (τ.isThomImage_thomHom _ _ ⟨_, IsBundleMap.push_mem_twistedK _ _ x.2⟩)
  obtain rfl := hy.unique (τ.isThomImage_thomHom _ _ y)
  obtain rfl := hz.unique (τ.isThomImage_thomHom _ _ _)
  exact pushforward_ofSteps_eq_iff S T₁ T₂ he hj hF hc hjc x y

end KOrientation

end KTheory
