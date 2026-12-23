/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Pontryagin.Extensions
import Canon.Lemmas.KTheory.Pontryagin.Stability

/-!
# Push-forwards of products in different degrees

Let two spaces `Y` and `Y'` over `X` carry classes for a twisting of `X`, and let the product of `Y`
with one representation be that of `Y'` with another.  The Thom isomorphisms then identify the
classes over `Y` and over `Y'`.  A push-forward of exterior products of classes over `Y` along a
tube corresponds to one of classes over `Y'`, if the tubes agree up to the exchange of the
representations.

## Main results

* `KTheory.CompactOperatorBundle.isExtension_thomHom_iff`: the comparison of the push-forwards.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {Y Y' : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [T2Space Y'] [MulAction G Y'] [ContinuousSMul G Y']
  {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] [T2Space M] [MulAction G M]
  [ContinuousSMul G M] {p : M → ℝ} {R : SpinorModule G M p}
  {a : EquivariantMap G Y X} {b : EquivariantMap G Y' X}

section tube

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T2Space F] [MulAction G F]
  [ContinuousSMul G F] {r : F → ℝ} {T : SpinorModule G F r}
  {m : EquivariantMap G (X × X) X} (μ : Pairing τ τ τ m)
  {c : EquivariantMap G (Y × Y) X} (hc : ∀ q, c.1 q = m.1 (a.1 q.1, a.1 q.2))
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  {b' : EquivariantMap G Z X}

/-- Let `z` be the push-forward of the exterior product of `x` and `y` along a tube `s`.  If `x'`
and `y'` are the products of `x` and `y` with the Thom class of `F`, then the product of `z` with
the Thom classes of two copies of `F` is the push-forward of the exterior product of `x'` and `y'`
along the tube `s × F × F`. -/
private theorem pushOpen_thomHom_of_isExtension {s : EquivariantMap G ((Y × Y) × M) Z}
    {x y : (τ.pullback a).twistedK} {z : (τ.pullback b').twistedK}
    (h : IsExtension s (τ.thomHom c R ((μ.pulled (g := ⟨.id _, fun _ _ => rfl⟩) hc).exteriorProduct
      IsHomeomorph.id x y)) z) {j : EquivariantMap G (Y × F) Y'} (hj : IsHomeomorph j.1)
    {x' y' : (τ.pullback b).twistedK} (hx : IsExtension j (τ.thomHom a T x) x')
    (hy : IsExtension j (τ.thomHom a T y) y') {d : EquivariantMap G (Y' × Y') X}
    (hd : ∀ q, d.1 q = m.1 (b.1 q.1, b.1 q.2)) {Z' : Type*} [TopologicalSpace Z'] [T2Space Z']
    [MulAction G Z'] [ContinuousSMul G Z'] {c' : EquivariantMap G Z' X}
    {t : EquivariantMap G ((Y' × Y') × M) Z'} (ht : IsOpenEmbedding t.1)
    (htX : ∀ v, c'.1 (t.1 v) = d.1 v.1)
    {k : EquivariantMap G ((Z × F) × F) Z'} (hk : IsOpenEmbedding k.1)
    (hkX : ∀ v, c'.1 (k.1 v) = b'.1 v.1.1)
    (hst : ∀ q₁ q₂ m e v, k.1 ((s.1 ((q₁, q₂), m), v), e) = t.1 ((j.1 (q₁, e), j.1 (q₂, v)), m)) :
    τ.pushOpen (compFst (V := M) d) c' t htX ht
        (τ.thomHom d R ((μ.pulled (g := ⟨.id _, fun _ _ => rfl⟩) hd).exteriorProduct
          IsHomeomorph.id x' y')).1 =
      τ.pushOpen (compFst (V := F) (compFst (V := F) b')) c' k hkX hk
        (τ.thomHom (compFst (V := F) b') T (τ.thomHom b' T z)).1 := by
  obtain ⟨hsX, hs, e⟩ := h
  refine pushOpen_eq_pushOpen_of_isProduct (τ := τ) (μ := μ) (hb := hc) (hb' := hd)
    (Pairing.isProduct_exteriorProduct _ IsHomeomorph.id x y) (τ.isThomImage_thomHom c R _)
    (τ.isThomImage_thomHom a T x) (τ.isThomImage_thomHom a T y) (hjc := hsX) (hj := hs)
    (z₁ := (τ.thomHom b' T z).1) ?_ (τ.isThomImage_thomHom (compFst (V := F) b') T _)
    (hα := hj) (hβ := hj) (hαa := hx.1) (hβa := hy.1)
    (p' := ((μ.pulled (g := ⟨.id _, fun _ _ => rfl⟩) hd).exteriorProduct IsHomeomorph.id x' y').1)
    ?_ (τ.isThomImage_thomHom d R _) hst
  · exact e ▸ τ.isThomImage_thomHom b' T z
  · exact (congrArg₂ (fun u v => Pairing.IsProduct _ u v _) hx.2.2 hy.2.2).mpr
      (Pairing.isProduct_exteriorProduct _ IsHomeomorph.id x' y')

end tube

/-- Signs of the two arguments of a biadditive map cancel. -/
private theorem map_sign_sign {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B →+ C) (n : ℕ) (x : A) (y : B) :
    f ((-1 : ℤ) ^ n • x) ((-1 : ℤ) ^ n • y) = f x y := by
  rcases neg_one_pow_eq_or ℤ n with h | h <;> simp [h]

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℝ W] [MulAction G W] [ContinuousSMul G W] {n : ℕ} {q : V × W → ℝ}
  {r : Suspended G V n → ℝ} [LocallyCompactSpace (V × W)] [LocallyCompactSpace (Suspended G V n)]
  {S : SpinorModule G (V × W) q} {T : SpinorModule G (Suspended G V n) r}
  {j : EquivariantMap G (Y × Suspended G V n) (Y' × (V × W))}

/-- If the products of `y` with the Thom class of `V × ℝⁿ` and of `y'` with that of `V × W` agree,
so do the products with the Thom classes of `M`, of two copies of `V × ℝⁿ` and of `V × W`, up to the
sign of the exchange of two copies of `V`. -/
private theorem exists_isExtension_thomHom {y : (τ.pullback a).twistedK}
    {y' : (τ.pullback b).twistedK} (h : IsExtension j (τ.thomHom a T y) (τ.thomHom b S y')) :
    ∃ k : EquivariantMap G ((((Y × M) × (V × W)) × Suspended G V n) × Suspended G V n)
        ((((Y' × M) × Suspended G V n) × (V × W)) × (V × W)),
      (∀ v, k.1 v = (((((j.1 (v.1.1.1.1, v.2)).1, v.1.1.1.2), (v.1.1.2.1, v.1.2.2)),
        (v.1.2.1, v.1.1.2.2)), (j.1 (v.1.1.1.1, v.2)).2)) ∧
      IsExtension k
        (τ.thomHom (compFst (V := Suspended G V n) (compFst (V := V × W) (compFst (V := M) a))) T
          (τ.thomHom (compFst (V := V × W) (compFst (V := M) a)) T
            (τ.thomHom (compFst (V := M) a) S (τ.thomHom a R y))))
        ((-1 : ℤ) ^ n •
          τ.thomHom (compFst (V := V × W) (compFst (V := Suspended G V n) (compFst (V := M) b))) S
            (τ.thomHom (compFst (V := Suspended G V n) (compFst (V := M) b)) S
              (τ.thomHom (compFst (V := M) b) T (τ.thomHom b R y')))) := by
  have h₀ := isExtension_swapRight T T (τ.thomHom (compFst (V := M) a) S (τ.thomHom a R y))
  have h₁ := (isExtension_swapRight S T (τ.thomHom a R y)).thomHom T
  have h₂ := ((isExtension_swapRight R T y).thomHom S).thomHom T
  have h₃ := ((h.thomHom R).thomHom S).thomHom T
  have h₄ := isExtension_exchangeMap S T (τ.thomHom (compFst (V := V × W) b) R (τ.thomHom b S y'))
  have h₅ := (((isExtension_swapRight S R y').thomHom S).thomHom T).zsmul ((-1 : ℤ) ^ n)
  have h₆ := (isExtension_swapRight S T (τ.thomHom (compFst (V := M) b) S
    (τ.thomHom b R y'))).zsmul ((-1 : ℤ) ^ n)
  have h₇ := ((isExtension_swapRight S T (τ.thomHom b R y')).thomHom S).zsmul ((-1 : ℤ) ^ n)
  have h₈ := (isExtension_swapRight S S (τ.thomHom (compFst (V := M) b) T
    (τ.thomHom b R y'))).zsmul ((-1 : ℤ) ^ n)
  exact ⟨_, fun _ => rfl, (((((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).trans h₅).trans
    h₆).trans h₇).trans h₈⟩

variable (hj : IsHomeomorph j.1) {m : EquivariantMap G (X × X) X} (μ : Pairing τ τ τ m)
  {c : EquivariantMap G (Y × Y) X} (hc : ∀ q, c.1 q = m.1 (a.1 q.1, a.1 q.2))
  {d : EquivariantMap G (Y' × Y') X} (hd : ∀ q, d.1 q = m.1 (b.1 q.1, b.1 q.2))
  {s : EquivariantMap G ((Y × Y) × M) ((Y × M) × (V × W))} (hs : IsOpenEmbedding s.1)
  (hsX : ∀ v, a.1 (s.1 v).1.1 = c.1 v.1)
  {t : EquivariantMap G ((Y' × Y') × M) ((Y' × M) × Suspended G V n)} (ht : IsOpenEmbedding t.1)
  (htX : ∀ v, b.1 (t.1 v).1.1 = d.1 v.1)
  (hst : ∀ v : (((Y × Y) × M) × Suspended G V n) × Suspended G V n,
    (((((j.1 ((s.1 v.1.1).1.1, v.2)).1, (s.1 v.1.1).1.2), ((s.1 v.1.1).2.1, v.1.2.2)),
      (v.1.2.1, (s.1 v.1.1).2.2)), (j.1 ((s.1 v.1.1).1.1, v.2)).2) =
    ((t.1 (((j.1 (v.1.1.1.1, v.2)).1, (j.1 (v.1.1.1.2, v.1.2)).1), v.1.1.2),
      (j.1 (v.1.1.1.2, v.1.2)).2), (j.1 (v.1.1.1.1, v.2)).2))
  {x y z : (τ.pullback a).twistedK} {x' y' z' : (τ.pullback b).twistedK}

include hj hs hsX ht htX hst

/-- Let the products of `x`, `y` and `z` with the Thom class of `V × ℝⁿ` be those of `x'`, `y'` and
`z'` with the Thom class of `V × W`.  Then `z` is the push-forward of the exterior product of `x`
and `y` along the tube `s` exactly if `(-1)ⁿ z'` is that of `x'` and `y'` along the tube `t`. -/
private theorem isExtension_thomHom_iff_zsmul
    (hx : IsExtension j (τ.thomHom a T x) (τ.thomHom b S x'))
    (hy : IsExtension j (τ.thomHom a T y) (τ.thomHom b S y'))
    (hz : IsExtension j (τ.thomHom a T z) (τ.thomHom b S z')) :
    IsExtension s (τ.thomHom c R ((μ.pulled (g := ⟨.id _, fun _ _ => rfl⟩) hc).exteriorProduct
        IsHomeomorph.id x y)) (τ.thomHom (compFst (V := M) a) S (τ.thomHom a R z)) ↔
      IsExtension t (τ.thomHom d R ((μ.pulled (g := ⟨.id _, fun _ _ => rfl⟩) hd).exteriorProduct
          IsHomeomorph.id x' y'))
        ((-1 : ℤ) ^ n • τ.thomHom (compFst (V := M) b) T (τ.thomHom b R z')) := by
  have h₂ := exists_isExtension_thomHom (M := M) (R := R) hz
  obtain ⟨l, hl, h₂⟩ := h₂
  let xy := (μ.pulled (g := ⟨.id _, fun _ _ => rfl⟩) hc).exteriorProduct IsHomeomorph.id x y
  let xy' := (μ.pulled (g := ⟨.id _, fun _ _ => rfl⟩) hd).exteriorProduct IsHomeomorph.id x' y'
  let p := τ.twistedPushOpen (compFst (V := M) c) (compFst (V := V × W) (compFst (V := M) a)) s
    hsX hs (τ.thomHom c R xy)
  let p' := τ.twistedPushOpen (compFst (V := M) d)
    (compFst (V := Suspended G V n) (compFst (V := M) b)) t htX ht (τ.thomHom d R xy')
  have hp : IsExtension s (τ.thomHom c R xy) p := ⟨hsX, hs, rfl⟩
  have hp' : IsExtension t (τ.thomHom d R xy') p' := ⟨htX, ht, rfl⟩
  let u : ((Y' × (V × W)) × (Y' × (V × W))) × M ≃ₜ (((Y' × Y') × M) × (V × W)) × (V × W) :=
    ⟨⟨fun v => ((((v.1.1.1, v.1.2.1), v.2), v.1.2.2), v.1.1.2),
      fun v => (((v.1.1.1.1, v.2), (v.1.1.1.2, v.1.2)), v.1.1.2), fun _ => rfl, fun _ => rfl⟩,
      by fun_prop, by fun_prop⟩
  let i : EquivariantMap G (V × W) (V × W) := ⟨.id _, fun _ _ => rfl⟩
  let J := ((t.prodMap i).prodMap i).compMap ⟨⟨u, u.continuous⟩, fun _ _ => rfl⟩
  have hJ : IsOpenEmbedding J.1 := ((ht.prodMap .id).prodMap .id).comp u.isOpenEmbedding
  let d' : EquivariantMap G ((Y' × (V × W)) × (Y' × (V × W))) X :=
    d.compMap ⟨⟨fun v => (v.1.1, v.2.1), by fun_prop⟩, fun _ _ => rfl⟩
  let a₁ := compFst (V := V × W) (compFst (V := M) a)
  let a₂ := compFst (V := Suspended G V n) a₁
  let b₁ := compFst (V := Suspended G V n) (compFst (V := M) b)
  let b₂ := compFst (V := V × W) b₁
  have e₁ := pushOpen_thomHom_of_isExtension μ hc hp hj hx hy (b := compFst (V := V × W) b)
    (d := d') (fun v => hd (v.1.1, v.2.1)) hJ (c' := compFst (V := V × W) b₂) (fun v => htX _)
    (k := l) h₂.2.1 h₂.1 fun q₁ q₂ m e v => (hl _).trans (hst ((((q₁, q₂), m), v), e))
  have e₂ := pushOpen_thomHom_of_isExtension μ hd hp' (F := V × W) (j := ⟨.id _, fun _ _ => rfl⟩)
    IsHomeomorph.id (.refl (τ.thomHom b S x')) (.refl (τ.thomHom b S y'))
    (b := compFst (V := V × W) b) (d := d') (fun v => hd (v.1.1, v.2.1)) hJ
    (c' := compFst (V := V × W) b₂) (fun v => htX _) (k := ⟨.id _, fun _ _ => rfl⟩) .id
    (fun _ => rfl) fun _ _ _ _ _ => rfl
  have h₅ : IsExtension l (τ.thomHom a₂ T (τ.thomHom a₁ T p))
      (τ.thomHom b₂ S (τ.thomHom b₁ S p')) :=
    ⟨h₂.1, h₂.2.1, e₁.symm.trans (e₂.trans (τ.pushOpen_eq_self _ _ _ (fun _ => rfl) _))⟩
  have hΦ : Function.Injective ((τ.thomHom a₂ T).comp (τ.thomHom a₁ T)) :=
    (τ.thomHom_bijective a₂ T).1.comp (τ.thomHom_bijective a₁ T).1
  have hΨ : Function.Injective ((τ.thomHom b₂ S).comp (τ.thomHom b₁ S)) :=
    (τ.thomHom_bijective b₂ S).1.comp (τ.thomHom_bijective b₁ S).1
  have hls : Function.Surjective l.1 := fun u => by
    obtain ⟨w, hw⟩ := hj.surjective (u.1.1.1.1, u.2)
    refine ⟨((((w.1, u.1.1.1.2), (u.1.1.2.1, u.1.2.2)), (u.1.2.1, u.1.1.2.2)), w.2),
      (hl _).trans ?_⟩
    change ((((((j.1 w).1, u.1.1.1.2), (u.1.1.2.1, u.1.1.2.2)), (u.1.2.1, u.1.2.2)), (j.1 w).2) :
      _ × _) = u
    rw [hw]
  exact hp.iff_eq.trans ((IsExtension.eq_iff hΦ hΨ hls h₅ h₂).trans hp'.iff_eq.symm)

/-- **Push-forwards of products in different degrees.**  Let the products of `x`, `y` and `z` with
the Thom class of `V × ℝⁿ` be `(-1)ⁿ` times those of `x'`, `y'` and `z'` with the Thom class of
`V × W`.  Then `z` is the push-forward of the exterior product of `x` and `y` along the tube `s`
exactly if `z'` is that of `x'` and `y'` along the tube `t`. -/
theorem isExtension_thomHom_iff
    (hx : IsExtension j (τ.thomHom a T x) (τ.thomHom b S ((-1 : ℤ) ^ n • x')))
    (hy : IsExtension j (τ.thomHom a T y) (τ.thomHom b S ((-1 : ℤ) ^ n • y')))
    (hz : IsExtension j (τ.thomHom a T z) (τ.thomHom b S ((-1 : ℤ) ^ n • z'))) :
    IsExtension s (τ.thomHom c R ((μ.pulled (g := ⟨.id _, fun _ _ => rfl⟩) hc).exteriorProduct
        IsHomeomorph.id x y)) (τ.thomHom (compFst (V := M) a) S (τ.thomHom a R z)) ↔
      IsExtension t (τ.thomHom d R ((μ.pulled (g := ⟨.id _, fun _ _ => rfl⟩) hd).exteriorProduct
        IsHomeomorph.id x' y')) (τ.thomHom (compFst (V := M) b) T (τ.thomHom b R z')) := by
  have h := isExtension_thomHom_iff_zsmul (R := R) hj μ hc hd hs hsX ht htX hst hx hy hz
  have hxy := map_sign_sign ((μ.pulled (g := ⟨.id _, fun _ _ => rfl⟩) hd).exteriorProduct
    IsHomeomorph.id) n x' y'
  have hz' : (-1 : ℤ) ^ n • τ.thomHom (compFst (V := M) b) T (τ.thomHom b R ((-1 : ℤ) ^ n • z')) =
      τ.thomHom (compFst (V := M) b) T (τ.thomHom b R z') := by
    rcases neg_one_pow_eq_or ℤ n with h | h <;> simp [h]
  exact h.trans (iff_of_eq (congrArg₂ (fun u v => IsExtension t (τ.thomHom d R u) v) hxy hz'))

end KTheory.CompactOperatorBundle
