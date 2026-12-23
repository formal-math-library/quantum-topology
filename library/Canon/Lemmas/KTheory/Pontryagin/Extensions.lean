/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Pontryagin.Exchange
import Canon.Lemmas.KTheory.Pontryagin.UntwistedFactors
import Canon.Lemmas.KTheory.PushForward.TubeOrientation
import Canon.Lemmas.KTheory.PushForward.TwoSteps

/-!
# Extension by zero of classes over a base

Let `τ` be a twisting of a space `X`.  A class for the pull-back of `τ` to a space `Y` over `X`
extends by zero along every open embedding over `X`.  Written as a relation between classes,
extensions compose and can be multiplied by Thom classes, and the exchange of two copies of a
representation of dimension `d` acts on products with Thom classes by the sign `(-1)^d`.

## Main definitions

* `KTheory.CompactOperatorBundle.IsExtension`: the relation between a class and its extension.

## Main results

* `KTheory.CompactOperatorBundle.IsExtension.trans`: extensions compose.
* `KTheory.CompactOperatorBundle.IsExtension.thomHom`: Thom homomorphisms commute with extensions.
* `KTheory.CompactOperatorBundle.IsExtension.exists_thomHom`: two representations whose products
  with two spaces are homeomorphic give an isomorphism of the twisted groups of the spaces.
* `KTheory.CompactOperatorBundle.isExtension_exchangeMap`: the exchange of two copies of a
  representation.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {Y Z Z' : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Z'] [T2Space Z'] [MulAction G Z'] [ContinuousSMul G Z']
  {a : EquivariantMap G Y X} {b : EquivariantMap G Z X} {b' : EquivariantMap G Z' X}

/-- The class `z` over `Z` is the **extension by zero** of `x` along an open embedding `j` of `Y` in
`Z` over `X`. -/
def IsExtension (j : EquivariantMap G Y Z) (x : (τ.pullback a).twistedK)
    (z : (τ.pullback b).twistedK) : Prop :=
  ∃ (h : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1), τ.pushOpen a b j h hj x.1 = z.1

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [MulAction G V] [ContinuousSMul G V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [T2Space W] [MulAction G W] [ContinuousSMul G W] {q : V → ℝ} {r : W → ℝ}

namespace IsExtension

variable {j : EquivariantMap G Y Z} {k : EquivariantMap G Z Z'} {x x' : (τ.pullback a).twistedK}
  {z z' : (τ.pullback b).twistedK} {w : (τ.pullback b').twistedK}

/-- Extensions along composites. -/
theorem trans (h : IsExtension j x z) (h' : IsExtension k z w) :
    IsExtension (k.compMap j) x w := by
  obtain ⟨hab, hj, e⟩ := h
  obtain ⟨hbc, hk, e'⟩ := h'
  have he := τ.pushOpen_pushOpen a b b' j k hab hbc hj hk (k.compMap j) (fun _ => rfl)
    (fun y => (hbc _).trans (hab y)) (hk.comp hj) x.1
  exact ⟨_, _, he.symm.trans ((congrArg _ e).trans e')⟩

/-- The extension is unique. -/
theorem unique (h : IsExtension j x z) {j' : EquivariantMap G Y Z} (h' : IsExtension j' x z')
    (e : ∀ y, j.1 y = j'.1 y) : z = z' := by
  obtain rfl : j = j' := Subtype.ext (ContinuousMap.ext e)
  exact Subtype.ext (h.choose_spec.choose_spec.symm.trans h'.choose_spec.choose_spec)

/-- The extensions of a class are the classes equal to one of them. -/
theorem iff_eq (h : IsExtension j x z) : IsExtension j x z' ↔ z = z' :=
  ⟨fun h' => h.unique h' fun _ => rfl, fun e => e ▸ h⟩

/-- Multiples of extensions. -/
theorem zsmul (h : IsExtension j x z) (n : ℤ) : IsExtension j (n • x) (n • z) := by
  obtain ⟨hab, hj, e⟩ := h
  exact ⟨hab, hj, (map_zsmul (τ.pushOpen a b j hab hj) n x.1).trans (congrArg (n • ·) e)⟩

/-- Thom homomorphisms commute with extensions. -/
theorem thomHom (h : IsExtension j x z) (S : SpinorModule G V q) :
    IsExtension (j.prodMap ⟨.id V, fun _ _ => rfl⟩) (τ.thomHom a S x) (τ.thomHom b S z) := by
  have hz : (τ.scalarPairing b).IsProduct (τ.pushOpen a b j h.1 h.2.1 x.1) S.thomClass
    (τ.thomHom b S z).1 := h.2.2 ▸ τ.isThomImage_thomHom b S z
  exact ⟨fun y => h.1 y.1, h.2.1.prodMap .id,
    (isProduct_scalarPairing_pushOpen j h.1 h.2.1 (τ.isThomImage_thomHom a S x)).unique hz⟩

variable [T2Space Y]

variable (x) in
/-- The extension along the identity. -/
protected theorem refl : IsExtension (⟨.id Y, fun _ _ => rfl⟩ : EquivariantMap G Y Y) x x :=
  ⟨fun _ => rfl, .id, τ.pushOpen_eq_self a _ _ (fun _ => rfl) x.1⟩

/-- The extension along the inverse map. -/
theorem symm (h : IsExtension j x z) (hj : Function.Surjective j.1) {i : EquivariantMap G Z Y}
    (hi : ∀ y, i.1 (j.1 y) = y) : IsExtension i z x := by
  have e : ⇑i.1 = (h.2.1.toHomeomorphOfSurjective hj).symm := funext fun v => by
    obtain ⟨y, rfl⟩ := hj v
    exact (hi y).trans ((h.2.1.toHomeomorphOfSurjective hj).symm_apply_apply y).symm
  have hab (v : Z) : a.1 (i.1 v) = b.1 v := by
    obtain ⟨y, rfl⟩ := hj v
    exact (congrArg a.1 (hi y)).trans (h.1 y).symm
  have ho : IsOpenEmbedding i.1 := e ▸ (h.2.1.toHomeomorphOfSurjective hj).symm.isOpenEmbedding
  have hz : IsExtension i z (τ.twistedPushOpen b a i hab ho z) := ⟨hab, ho, rfl⟩
  exact (h.trans hz).unique (.refl x) hi ▸ hz

/-- Extension along a surjective map is injective. -/
theorem injective (h : IsExtension j x z) (h' : IsExtension j x' z)
    (hj : Function.Surjective j.1) : x = x' := by
  have hj' := (h.2.1.toHomeomorphOfSurjective hj).isHomeomorph
  have hi := (hj'.homeomorph j.1).symm_apply_apply
  exact (h.symm hj (i := j.symm hj') hi).unique (h'.symm hj hi) fun _ => rfl

omit [T2Space Y] in
/-- The first part of an extension along a composite. -/
theorem of_comp {l : EquivariantMap G Y Z'} (h : IsExtension l x w) (h' : IsExtension k z w)
    (hk : Function.Surjective k.1) (e : ∀ y, l.1 y = k.1 (j.1 y)) : IsExtension j x z := by
  obtain rfl : l = k.compMap j := Subtype.ext (ContinuousMap.ext e)
  have hj : IsOpenEmbedding j.1 := .of_comp j.1 h'.2.1 h.2.1
  have hab (y : Y) : b.1 (j.1 y) = a.1 y := (h'.1 _).symm.trans (h.1 y)
  have hx : IsExtension j x (τ.twistedPushOpen a b j hab hj x) := ⟨hab, hj, rfl⟩
  have hw : IsExtension k (τ.twistedPushOpen a b j hab hj x)
      (τ.twistedPushOpen b b' k h'.1 h'.2.1 (τ.twistedPushOpen a b j hab hj x)) := ⟨_, _, rfl⟩
  rw [(hx.trans hw).unique h fun _ => rfl] at hw
  exact hw.injective h' hk ▸ hx

/-- Extensions of the values of injective homomorphisms. -/
theorem eq_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B] {Φ : A →+ (τ.pullback a).twistedK}
    {Ψ : B →+ (τ.pullback b).twistedK} (hΦ : Function.Injective Φ) (hΨ : Function.Injective Ψ)
    (hj : Function.Surjective j.1) {p w : A} {p' w' : B} {n : ℤ} (h : IsExtension j (Φ p) (Ψ p'))
    (h' : IsExtension j (Φ w) (n • Ψ w')) : p = w ↔ p' = n • w' := by
  rw [← map_zsmul] at h'
  exact ⟨fun e => hΨ ((e ▸ h).unique h' fun _ => rfl), fun e => hΦ ((e ▸ h).injective h' hj)⟩

/-- Extension along a homeomorphism is an isomorphism of groups. -/
theorem exists_addEquiv (h : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsHomeomorph j.1) :
    ∃ e : (τ.pullback a).twistedK ≃+ (τ.pullback b).twistedK, ∀ x, IsExtension j x (e x) := by
  have hx (x) : IsExtension j x (τ.twistedPushOpen a b j h hj.isOpenEmbedding x) := ⟨h, _, rfl⟩
  let e := hj.homeomorph j.1
  have hab (v : Z) : a.1 ((j.symm hj).1 v) = b.1 v :=
    (h _).symm.trans (congrArg b.1 (e.apply_symm_apply v))
  refine ⟨.ofBijective (τ.twistedPushOpen a b j h hj.isOpenEmbedding)
    ⟨fun x y hxy => (hx x).injective (hxy ▸ hx y) hj.surjective, fun z => ?_⟩, hx⟩
  have hz : IsExtension (j.symm hj) z (τ.twistedPushOpen b a _ hab e.symm.isOpenEmbedding z) :=
    ⟨hab, _, rfl⟩
  exact ⟨_, (hx _).unique (hz.symm e.symm.surjective e.apply_symm_apply) fun _ => rfl⟩

/-- **Two representations whose products with two spaces are homeomorphic** give an isomorphism of
the twisted groups of the spaces: the Thom isomorphism of the first, followed by the inverse of that
of the second, times a sign. -/
theorem exists_thomHom {j : EquivariantMap G (Y × V) (Z × W)} (h : ∀ y, b.1 (j.1 y).1 = a.1 y.1)
    (hj : IsHomeomorph j.1) (T : SpinorModule G V q) (S : SpinorModule G W r) (n : ℕ) :
    ∃ Θ : (τ.pullback a).twistedK ≃+ (τ.pullback b).twistedK,
      ∀ x, IsExtension j (τ.thomHom a T x) (τ.thomHom b S ((-1 : ℤ) ^ n • Θ x)) := by
  obtain ⟨e, he⟩ :=
    exists_addEquiv (τ := τ) (a := compFst (V := V) a) (b := compFst (V := W) b) h hj
  let Θ := (τ.thomEquiv a T).trans (e.trans (τ.thomEquiv b S).symm)
  have hΘ (x) : IsExtension j (τ.thomHom a T x) (τ.thomHom b S (Θ x)) :=
    ((τ.thomEquiv b S).apply_symm_apply (e (τ.thomHom a T x))).symm ▸ he (τ.thomHom a T x)
  rcases neg_one_pow_eq_or ℤ n with h | h
  · exact ⟨Θ, fun x => by simpa [h] using hΘ x⟩
  · exact ⟨Θ.trans (.neg _), fun x => by simpa [h] using hΘ x⟩

end IsExtension

variable [T2Space Y]

/-- **Thom homomorphisms commute.** -/
theorem isExtension_swapRight (S : SpinorModule G V q) (T : SpinorModule G W r)
    (x : (τ.pullback a).twistedK) :
    IsExtension (EquivariantMap.swapRight G Y V W) (τ.thomHom (compFst a) T (τ.thomHom a S x))
      (τ.thomHom (compFst a) S (τ.thomHom a T x)) :=
  ⟨fun _ => rfl, EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding,
    (isProduct_scalarPairing_swap (τ.isThomImage_thomHom a S x) (τ.isThomImage_thomHom a T x)
      (τ.isThomImage_thomHom (compFst (V := V) a) T (τ.thomHom a S x))).unique
        (τ.isThomImage_thomHom (compFst (V := W) a) S (τ.thomHom a T x))⟩

/-- A map of a representation that multiplies the Thom class by a number multiplies the products
with the Thom class. -/
theorem isExtension_second (S : SpinorModule G V q) {c : EquivariantMap G V V}
    (hc : IsOpenEmbedding c.1) {n : ℤ}
    (h : (isBundleMap_equivariantMap c).push hc S.thomClass = n • S.thomClass)
    (x : (τ.pullback a).twistedK) :
    IsExtension (EquivariantMap.prodMap ⟨.id Y, fun _ _ => rfl⟩ c) (τ.thomHom a S x)
      (n • τ.thomHom a S x) := by
  have h₀ := τ.isThomImage_thomHom a S x
  have hid : IsBundleMap (τ.pullback a) (τ.pullback a) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₁ := h₀.push (μ' := τ.scalarPairing (V := V) a) hid (isBundleMap_equivariantMap c)
    (τ.isBundleMap_frameMap (compFst (V := V) a) (compFst (V := V) a)
      (EquivariantMap.prodMap ⟨.id Y, fun _ _ => rfl⟩ c) fun _ => rfl)
    .id hc (IsOpenEmbedding.id.prodMap hc) rfl rfl (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  rw [hid.push_eq_self .id (fun _ => rfl), h] at h₁
  exact ⟨fun _ => rfl, IsOpenEmbedding.id.prodMap hc, h₁.unique (h₀.zsmul_snd n)⟩

variable {d : ℕ}

variable (G Y V W d) in
/-- The exchange of the two copies of `V` in `(Y × (V × W)) × (V × ℝ^d)`. -/
def exchangeMap : EquivariantMap G ((Y × (V × W)) × Suspended G V d)
    ((Y × (V × W)) × Suspended G V d) :=
  ⟨⟨fun y => ((y.1.1, (y.2.1, y.1.2.2)), (y.1.2.1, y.2.2)), by fun_prop⟩, fun _ _ => rfl⟩

/-- **The exchange of two copies of a representation** multiplies the products with two Thom classes
by the sign `(-1)^d`. -/
theorem isExtension_exchangeMap [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] {q : V × W → ℝ} {r : Suspended G V d → ℝ}
    [LocallyCompactSpace (V × W)] [LocallyCompactSpace (Suspended G V d)]
    (S : SpinorModule G (V × W) q) (T : SpinorModule G (Suspended G V d) r)
    (x : (τ.pullback a).twistedK) :
    IsExtension (exchangeMap G Y V W d) (τ.thomHom (compFst (V := V × W) a) T (τ.thomHom a S x))
      ((-1 : ℤ) ^ d • τ.thomHom (compFst (V := V × W) a) T (τ.thomHom a S x)) := by
  have hS : IsExtension (EquivariantMap.prodAssoc G Y (V × W) (Suspended G V d))
      (τ.thomHom (compFst (V := V × W) a) T (τ.thomHom a S x)) (τ.thomHom a (S.prod T) x) :=
    ⟨fun _ => rfl, _, (τ.thomHom_sum a S T x).symm⟩
  have he := isExtension_second (τ := τ) (S.prod T) _ (S.push_exchange_thomClass T) x
  exact (hS.trans he).of_comp (hS.zsmul _)
    (EquivariantMap.isHomeomorph_prodAssoc (G := G)).surjective fun _ => rfl

end KTheory.CompactOperatorBundle
