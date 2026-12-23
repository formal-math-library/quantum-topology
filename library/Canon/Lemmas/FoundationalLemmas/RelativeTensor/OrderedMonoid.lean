import Canon.InfinityCat.RelativeTensorProduct
import Canon.Lemmas.InfinityCat.BarPushforward
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.OrderedMonoidAlgebra
import Mathlib.Computability.Language

/-!
# Relative tensor products in an ordered monoid

An ordered monoid `M` is a monoidal infinity-category with the product as tensor product.  In it
a pair of modules is given by elements `a`, `m`, `n` with `1 ≤ a`, `a * a ≤ a`, `m * a ≤ m` and
`a * n ≤ n`, and the relative tensor product of the pair is the element `m * n`, and no other.
The product need not commute, so the two modules are told apart.

## Main results

* `modulePair`, `isDeltaAlg_modulePair`: the pair of modules of `a`, `m`, `n`.
* `isRelativeTensorProduct_modulePair_iff`: its relative tensor products are the vertices of
  `m * n`.
* `exists_isRelativeTensorProduct_language`: for languages, a nontrivial algebra and modules with
  `m * n ≠ n * m`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace FoundationalLemmas.RelativeTensor

open InfinityCat InfinityCat.MonoidBar

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- An edge of a fibre of ordered elements goes up. -/
theorem fibreVal_le_of_edge {B : Type u} [Category.{0} B] (F : B ⥤ PartOrd.{u}) {b : B}
    (s : (fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋1⦌) :
    OrderedElements.fibreVal F ((fibre _ _ : SSet.{u}).δ 1 s) ≤
      OrderedElements.fibreVal F ((fibre _ _ : SSet.{u}).δ 0 s) := by
  rw [OrderedElements.fibreVal, OrderedElements.fibreVal, δ_naturality_apply, δ_naturality_apply]
  exact (ComposableArrows.hom ((OrderedElements.fibreIso F b).inv.app _ s)).down

omit [PartialOrder M] [MulLeftMono M] [MulRightMono M] in
/-- The product of a family of two elements. -/
theorem segProd_two (v : Fin 2 → M) : segProd v 0 2 = v 0 * v 1 := by
  rw [← segProd_mul v (Nat.zero_le 1) (Nat.le_succ 1), segProd_succ v 0 (by decide),
    segProd_succ v 1 (by decide)]
  rfl

/-- The entries of a pair of modules over `a`: `m` on the first cell, `n` on the second, `a` in
the middle, and the trivial outer algebras. -/
def pairEntries (a m n : M) : Fin 3 → Fin 3 → M :=
  ![![1, m, m * n], ![1, a, n], ![1, 1, 1]]

variable {a m n : M}

omit [MulLeftMono M] [MulRightMono M] in
/-- The diagonal entries of a pair of modules are above the unit. -/
theorem one_le_pairEntries (ha : 1 ≤ a) : ∀ i, 1 ≤ pairEntries a m n i i := by
  intro i
  fin_cases i
  exacts [le_rfl, ha, le_rfl]

omit [MulLeftMono M] [MulRightMono M] in
/-- The entries of a pair of modules form a lax chain. -/
theorem pairEntries_mul_le (haa : a * a ≤ a) (hm : m * a ≤ m) (hn : a * n ≤ n) :
    ∀ i j l : Fin 3, i ≤ j → j ≤ l →
      pairEntries a m n i j * pairEntries a m n j l ≤ pairEntries a m n i l := by
  intro i j l hij hjl
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
      | exact absurd hij (by decide)
      | exact absurd hjl (by decide)
      | exact (one_mul _).le
      | exact (mul_one _).le
      | exact haa
      | exact hm
      | exact hn
      | exact le_rfl

/-- The pair of modules `m`, `n` over the algebra `a` of an ordered monoid. -/
def modulePair (ha : 1 ≤ a) (haa : a * a ≤ a) (hm : m * a ≤ m) (hn : a * n ≤ n) :
    NDelta.cellOver.{u} DeltaN.two ⟶ nerve (OrderedElements (orderedBarFunctor M)) :=
  nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫
    orderedAlg DeltaN.two (pairEntries a m n) (one_le_pairEntries ha)
      (pairEntries_mul_le haa hm hn)

variable (ha : 1 ≤ a) (haa : a * a ≤ a) (hm : m * a ≤ m) (hn : a * n ≤ n)

/-- The pair of modules is an algebra over the cellular objects over `[2]`. -/
theorem isDeltaAlg_modulePair :
    IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (orderedBarProj M) (modulePair ha haa hm hn) := by
  refine ⟨rfl, fun e _ hin => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (fun e => IsCoCartesianEdge (orderedBarProj M)
    ((orderedAlg DeltaN.two (pairEntries a m n) (one_le_pairEntries ha)
      (pairEntries_mul_le haa hm hn)).app _ e))
    (nerveMap_app_mk₁ (DeltaN.cellular.{u} DeltaN.two).ι.op f)).mpr ?_
  exact (isDeltaAlg_orderedAlg _ _ _).2 _ (isCoCartesianEdge_nerveMap_over_forget_op _ _) hin

/-- **The relative tensor product in an ordered monoid is the product.**  A vertex is a relative
tensor product of the modules `m` and `n` over `a` exactly when its element is `m * n`. -/
theorem isRelativeTensorProduct_modulePair_iff
    (x : (deltaUnderlying 1 (orderedBarProj M) : SSet.{u}) _⦋0⦌) :
    IsRelativeTensorProduct (orderedBarProj M) (modulePair ha haa hm hn) x ↔
      OrderedElements.fibreVal (orderedBarFunctor M) x = fun _ => m * n := by
  let X : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  have hall : ∀ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (orderedBarProj M) : SSet.{u}))
      (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ nerve (OrderedElements (orderedBarFunctor M))),
      IsActivePushforward (orderedBarProj M) G → ι₀ ≫ G = NDelta.bar ≫ modulePair ha haa hm hn →
      ι₁ ≫ G = d ≫ (deltaUnderlying 1 (orderedBarProj M)).ι → ∀ k,
        OrderedElements.fibreVal (orderedBarFunctor M) (d.app _ k) = fun _ => m * n := by
    intro d G hG hG₀ hG₁
    have hv : OrderedElements.fibreVal (orderedBarFunctor M) (d.app _ (nerveEquiv.symm X)) =
        fun _ => m * n := by
      obtain ⟨e₀, e₁, φ, hφ⟩ := ComposableArrows.mk₁_surjective
        (yonedaEquiv (lift (const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ G))
      obtain ⟨hco, hact⟩ := hG (nerveEquiv.symm X)
      replace hco := (congrArg (IsCoCartesianEdge (orderedBarProj M)) hφ).mp hco
      replace hact := (congrArg (fun e => NDelta.IsActiveEdge ((orderedBarProj M).app _ e)) hφ).mp
        hact
      have hsrc : (nerve (OrderedElements (orderedBarFunctor M))).δ 1 (ComposableArrows.mk₁ φ) =
          nerveEquiv.symm ((chainFunctor DeltaN.two (pairEntries a m n) (one_le_pairEntries ha)
            (pairEntries_mul_le haa hm hn)).obj (op (DeltaN.barOverObj X.unop))) := by
        refine (congrArg ((nerve _).δ 1) hφ.symm).trans ((δ_one_component _ _).trans ?_)
        rw [hG₀]
        apply nerveEquiv.injective
        rfl
      have htgt : (nerve (OrderedElements (orderedBarFunctor M))).δ 0 (ComposableArrows.mk₁ φ) =
          nerveEquiv.symm (⟨op (DeltaN.corolla.{u} 1),
            OrderedElements.fibreVal _ (d.app _ (nerveEquiv.symm X))⟩ :
              OrderedElements (orderedBarFunctor M)) := by
        refine (congrArg ((nerve _).δ 0) hφ.symm).trans ((δ_zero_component _ _).trans ?_)
        rw [hG₁]
        exact OrderedElements.eq_mk_fibreVal _ _
      obtain rfl := congrArg (fun z : (nerve (OrderedElements (orderedBarFunctor M))) _⦋0⦌ =>
        z.obj 0) hsrc
      obtain rfl := congrArg (fun z : (nerve (OrderedElements (orderedBarFunctor M))) _⦋0⦌ =>
        z.obj 0) htgt
      refine ((OrderedElements.isCoCartesianEdge_iff _ _).1 hco).symm.trans
        (funext fun j => (barMap_active φ.1.unop hact _ j).trans ?_)
      exact (segProd_two _).trans rfl
    exact fun k =>
      (congrArg (OrderedElements.fibreVal (orderedBarFunctor M))
        (app_eq_of_thin (fun _ _ => fibre_eq_of_iso _ _)
          (OrderedElements.fibreIso (orderedBarFunctor M) (op (DeltaN.corolla.{u} 1))).symm d k
            (nerveEquiv.symm X))).trans hv
  constructor
  · rintro ⟨-, -, d, G, h, hG, hG₀, hG₁, hh₀, hh⟩
    replace hall := hall d G hG hG₀ hG₁
    obtain ⟨hx, -⟩ := id hh
    refine le_antisymm ((OrderedElements.isColimitCocone_fibre_iff _ h x hx).1 hh _ fun k => ?_) ?_
    · exact (congrArg (fun φ => OrderedElements.fibreVal (orderedBarFunctor M)
        (φ.app (op ⦋0⦌) (nerveEquiv.symm k))) hh₀).trans_le (hall _).le
    · have key := fibreVal_le_of_edge (orderedBarFunctor M)
        (yonedaEquiv (lift (const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ h))
      refine (hall (nerveEquiv.symm X)).symm.trans_le ((le_of_eq ?_).trans (key.trans_eq ?_))
      · exact congrArg (OrderedElements.fibreVal (orderedBarFunctor M))
          ((δ_one_component h (nerveEquiv.symm X)).trans
            (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm X)) hh₀)).symm
      · exact congrArg (OrderedElements.fibreVal (orderedBarFunctor M))
          ((δ_zero_component h (nerveEquiv.symm X)).trans
            ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm X)) hx).trans
              (InfinityCat.const_app_vertex _ _)))
  · intro hx
    obtain ⟨d, G, hG, hG₀, hG₁⟩ := (isDeltaMonoidal_orderedBarProj
      M).isCoCartesianFibration.exists_isActivePushforward_bar
      (modulePair ha haa hm hn) (isDeltaAlg_modulePair ha haa hm hn).1
    replace hall := hall d G hG hG₀ hG₁
    have hdx : ∀ k, d.app _ k = x := fun k => Subtype.ext
      ((OrderedElements.eq_mk_fibreVal _ _).trans ((congrArg (fun v => nerveEquiv.symm
        (⟨op (DeltaN.corolla.{u} 1), v⟩ : OrderedElements (orderedBarFunctor M)))
          ((hall k).trans hx.symm)).trans (OrderedElements.eq_mk_fibreVal _ _).symm))
    have hd : (const x : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (orderedBarProj M) : SSet.{u})) = d :=
      nerve_hom_ext_of_iso_thin (OrderedElements.fibreIso (orderedBarFunctor M)
        (op (DeltaN.corolla.{u} 1))).symm fun v =>
          (InfinityCat.const_app_vertex _ _).trans (hdx v).symm
    refine ⟨isDeltaMonoidal_orderedBarProj M, isDeltaAlg_modulePair ha haa hm hn, d, G,
      fst _ _ ≫ const x, hG, hG₀, hG₁, by rw [ι₀_fst_assoc, hd],
      isColimitCocone_of_thin (fun _ _ => fibre_eq_of_iso _ _)
        (OrderedElements.fibreIso (orderedBarFunctor M) (op (DeltaN.corolla.{u} 1))).symm _ _
        (ι₁_fst_assoc _ _) fun v => ?_⟩
    exact (congrArg (fun φ : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (orderedBarProj M) : SSet.{u}) =>
      φ.app (op ⦋0⦌) v) (ι₀_fst_assoc _ _)).trans (InfinityCat.const_app_vertex _ _)

/-- The modules `m` and `n` over `a` have a relative tensor product: the vertex of `m * n`. -/
theorem exists_isRelativeTensorProduct_modulePair :
    ∃ x, IsRelativeTensorProduct (orderedBarProj M) (modulePair ha haa hm hn) x ∧
      OrderedElements.fibreVal (orderedBarFunctor M) x = fun _ => m * n := by
  let x := (OrderedElements.fibreIso (orderedBarFunctor M) (op (DeltaN.corolla.{u} 1))).hom.app
    (op ⦋0⦌) (nerveEquiv.symm ⟨fun _ => m * n⟩)
  have hx : OrderedElements.fibreVal (orderedBarFunctor M) x = fun _ => m * n :=
    congrArg (fun v => (nerveEquiv v).val)
      (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm ⟨fun _ => m * n⟩))
        (OrderedElements.fibreIso (orderedBarFunctor M) (op (DeltaN.corolla.{u} 1))).hom_inv_id)
  exact ⟨x, (isRelativeTensorProduct_modulePair_iff ha haa hm hn x).2 hx, hx⟩

/-- **A noncommutative value.**  In the languages over `{0, 1, 2}`, with concatenation as tensor
product, `a = 0∗` is an algebra, `1 0∗` a right module and `0∗ 2` a left module over it.  They
have a relative tensor product, the language `1 0∗ 2`, which contains the word `12`; the product
in the other order does not, so it is no relative tensor product of this pair. -/
theorem exists_isRelativeTensorProduct_language :
    ∃ (a m n : Language (Fin 3)) (ha : 1 ≤ a) (haa : a * a ≤ a) (hm : m * a ≤ m)
      (hn : a * n ≤ n) (x : (deltaUnderlying 1 (orderedBarProj (Language (Fin 3))) : SSet) _⦋0⦌),
      a ≠ 1 ∧ m * n ≠ n * m ∧
        IsRelativeTensorProduct (orderedBarProj (Language (Fin 3))) (modulePair ha haa hm hn) x ∧
          ∀ y, IsRelativeTensorProduct (orderedBarProj (Language (Fin 3)))
              (modulePair ha haa hm hn) y →
            OrderedElements.fibreVal (orderedBarFunctor (Language (Fin 3))) y ≠ fun _ => n * m := by
  let l : Fin 3 → Language (Fin 3) := fun i => ({[i]} : Set (List (Fin 3)))
  let a : Language (Fin 3) := KStar.kstar (l 0)
  have haa : a * a = a := kstar_mul_kstar _
  have ha : 1 ≤ a := one_le_kstar
  have hm : l 1 * a * a ≤ l 1 * a := (mul_assoc _ _ _).trans_le (congrArg (l 1 * ·) haa).le
  have hn : a * (a * l 2) ≤ a * l 2 :=
    (mul_assoc _ _ _).symm.trans_le (congrArg (· * l 2) haa).le
  have hne : l 1 * a * (a * l 2) ≠ a * l 2 * (l 1 * a) := by
    intro h
    have hw : [1, 2] ∈ l 1 * a * (a * l 2) :=
      Language.mem_mul.2 ⟨[1], Language.mem_mul.2 ⟨[1], rfl, [], ha rfl, rfl⟩, [2],
        Language.mem_mul.2 ⟨[], ha rfl, [2], rfl, rfl⟩, rfl⟩
    rw [h, Language.mem_mul] at hw
    obtain ⟨w, hw₁, v, hv, e⟩ := hw
    obtain ⟨r, -, s, rfl, rfl⟩ := Language.mem_mul.1 hw₁
    obtain ⟨s, rfl, t, -, rfl⟩ := Language.mem_mul.1 hv
    rcases r with _ | ⟨r₀, _ | ⟨r₁, r⟩⟩ <;> simp at e
  obtain ⟨x, hx, -⟩ := exists_isRelativeTensorProduct_modulePair ha haa.le hm hn
  refine ⟨a, l 1 * a, a * l 2, ha, haa.le, hm, hn, x, fun h => ?_, hne, hx, fun y hy h => ?_⟩
  · have h0 : [0] ∈ a := (le_kstar : l 0 ≤ a) rfl
    rw [h] at h0
    exact List.cons_ne_nil _ _ ((Language.mem_one _).1 h0)
  · exact hne (congrFun
      (((isRelativeTensorProduct_modulePair_iff ha haa.le hm hn y).1 hy).symm.trans h) (0 : Fin 1))

end FoundationalLemmas.RelativeTensor
