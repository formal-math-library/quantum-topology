/-
Functors from a relative nerve to the strings of a preordered monoid, given by a kernel.
-/
import Canon.Lemmas.InfinityTwo.OrderedCells

/-!
# Functors given by a kernel

Let `P` be a diagram on `Δᵒᵖ` whose objects over `[n]` have vertices `0, …, n`, and let `M` be a
preordered commutative monoid. A kernel gives an element `k x a b` of `M` to each pair of vertices
`a ≤ b` of an object `x`, such that `k x a a = 1` and `k x a b * k x b c ≤ k x a c`. The strings of
the values of a kernel on the steps of the objects make up a functor from the relative nerve of `P`
to the relative nerve of the strings of `M`. It preserves the coCartesian edges over the maps of `Δ`
that skip no vertex, and all coCartesian edges if the kernel is multiplicative.

## Main definitions and results

* `AdditionalLemmas.StringKernel`: kernels, with their restriction `AdditionalLemmas.StringKernel.comap`.
* `AdditionalLemmas.StringKernel.hom`: the functor of a kernel, with
  `AdditionalLemmas.StringKernel.valueString_hom`.
* `AdditionalLemmas.StringKernel.isCoCartesianEdge_hom_of_idle` and
  `AdditionalLemmas.StringKernel.isCoCartesianEdge_hom_of_mul`: coCartesian edges that it preserves.
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity

namespace AdditionalLemmas

open RelativeNerve
open Export (RelativeNerveSimplex relativeNerve)

variable {M : Type u} [CommMonoid M]

section

variable {n : ℕ} (k : Fin (n + 1) → Fin (n + 1) → M)

/-- The string of the values of `k` on the steps. -/
def kernelString : MonoidChain M n :=
  MonoidChain.ofTuple fun t => k t.castSucc t.succ

/-- The steps of the string of a kernel. -/
theorem kernelString_step (t : Fin n) :
    (kernelString k).1 t.castSucc t.succ = k t.castSucc t.succ :=
  MonoidChain.ofTuple_step _ t

variable (h₁ : ∀ i, k i i = 1)
include h₁

/-- Between two consecutive or equal vertices the string of a kernel has the value of the kernel. -/
theorem kernelString_apply {i j : Fin (n + 1)} (h : i ≤ j) (h' : (j : ℕ) ≤ i + 1) :
    (kernelString k).1 i j = k i j := by
  rcases h.eq_or_lt with rfl | h
  · rw [MonoidChain.apply_self, h₁]
  · have hi : (i : ℕ) < n := by have := Fin.lt_def.1 h; omega
    obtain rfl : Fin.succ ⟨i, hi⟩ = j :=
      Fin.ext (by have := Fin.lt_def.1 h; change (i : ℕ) + 1 = j; omega)
    exact kernelString_step k (⟨i, hi⟩ : Fin n)

/-- The products of the values of a supermultiplicative kernel on the steps lie below its values. -/
theorem kernelString_le [Preorder M] [MulLeftMono M]
    (hm : ∀ i j l, i ≤ j → j ≤ l → k i j * k j l ≤ k i l) {i j : Fin (n + 1)} (h : i ≤ j) :
    (kernelString k).1 i j ≤ k i j := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := Fin.le_zero_iff.1 h
    rw [MonoidChain.apply_self, h₁]
  | succ t ih =>
    rcases h.eq_or_lt with rfl | h
    · rw [MonoidChain.apply_self, h₁]
    · have ht : i ≤ t.castSucc := Fin.le_castSucc_iff.2 h
      rw [← MonoidChain.apply_mul_apply _ ht Fin.castSucc_lt_succ.le, kernelString_step]
      exact (mul_le_mul_left (ih ht) _).trans (hm _ _ _ ht Fin.castSucc_lt_succ.le)

/-- The string of a multiplicative kernel has the values of the kernel. -/
theorem kernelString_eq (hm : ∀ i j l, i ≤ j → j ≤ l → k i j * k j l = k i l)
    {i j : Fin (n + 1)} (h : i ≤ j) : (kernelString k).1 i j = k i j := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := Fin.le_zero_iff.1 h
    rw [MonoidChain.apply_self, h₁]
  | succ t ih =>
    rcases h.eq_or_lt with rfl | h
    · rw [MonoidChain.apply_self, h₁]
    · have ht : i ≤ t.castSucc := Fin.le_castSucc_iff.2 h
      rw [← MonoidChain.apply_mul_apply _ ht Fin.castSucc_lt_succ.le, kernelString_step, ih ht]
      exact hm _ _ _ ht Fin.castSucc_lt_succ.le

end

variable [Preorder M]

/-- A kernel on a diagram over `Δᵒᵖ` with values in a preordered monoid: an element for each pair of
vertices of an object, unital and supermultiplicative, increasing along edges and compatible with
the maps of `Δ`. -/
structure StringKernel (P : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ SSet.{u}) (M : Type u) [CommMonoid M]
    [Preorder M] where
  /-- The value at two vertices. -/
  val (i : AsSmall.{u} SimplexCategoryᵒᵖ) (x : (P.obj i) _⦋0⦌)
    (a b : Fin ((AsSmall.down.obj i).unop.len + 1)) : M
  val_self i x a : val i x a a = 1
  val_mul_le i x a b c : a ≤ b → b ≤ c → val i x a b * val i x b c ≤ val i x a c
  val_edge i (e : (P.obj i) _⦋1⦌) a b :
    val i ((P.obj i).δ 1 e) a b ≤ val i ((P.obj i).δ 0 e) a b
  val_map ⦃i j⦄ (f : i ⟶ j) x a b : val j ((P.map f).app _ x) a b =
    val i x ((AsSmall.down.map f).unop.toOrderHom a) ((AsSmall.down.map f).unop.toOrderHom b)

namespace StringKernel

variable {P Q : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ SSet.{u}} (k : StringKernel P M)

/-- The restriction of a kernel along a map of diagrams. -/
def comap (β : Q ⟶ P) : StringKernel Q M where
  val i x := k.val i ((β.app i).app _ x)
  val_self _ _ := k.val_self _ _
  val_mul_le _ _ := k.val_mul_le _ _
  val_edge i e a b := by
    have h (t : Fin 2) : (β.app i).app _ ((Q.obj i).δ t e) =
        (P.obj i).δ t ((β.app i).app _ e) := NatTrans.naturality_apply (β.app i) _ e
    rw [h, h]
    exact k.val_edge _ _ _ _
  val_map i j f x a b := by
    rw [← k.val_map]
    exact congrArg (fun y => k.val j y a b) congr($(NatTrans.congr_app (β.naturality f) (op ⦋0⦌)) x)

variable [MulLeftMono M]

/-- The functor of a kernel. -/
def hom : relativeNerve P ⟶ relativeNerve (AsSmall.down ⋙ monoidChainNerve M) :=
  weightHom (fun i x => kernelString (k.val i x))
    (fun i e => MonoidChain.le_of_steps_le fun t => by
      rw [kernelString_step, kernelString_step]
      exact k.val_edge i e _ _)
    (fun i j f x => MonoidChain.le_of_steps_le fun t => by
      rw [kernelString_step, k.val_map]
      exact kernelString_le _ (k.val_self i x) (k.val_mul_le i x)
        ((AsSmall.down.map f).unop.toOrderHom.monotone t.castSucc_lt_succ.le))

/-- The functor of a restricted kernel is the restriction of the functor. -/
theorem nerveMapNat_hom (β : Q ⟶ P) : nerveMapNat β ≫ k.hom = (k.comap β).hom :=
  rfl

/-- The strings of the functor of a kernel. -/
theorem valueString_hom (i : AsSmall.{u} SimplexCategoryᵒᵖ) (x : (P.obj i) _⦋0⦌) :
    valueString k.hom rfl i x = kernelString (k.val i x) :=
  valueString_weightHom _ _ _ i x

variable (hP : ∀ i, SSet.Quasicategory (P.obj i)) (s : RelativeNerveSimplex P ⦋1⦌)
  (hs : InfinityCat.IsCoCartesianEdge (X := relativeNerve P) (Export.relativeNerve.proj P) s)
include hP hs

/-- The functor of a kernel preserves the coCartesian edges over the maps of `Δ` that skip no
vertex. -/
theorem isCoCartesianEdge_hom_of_idle
    (h : ∀ t : Fin (AsSmall.down.obj (s.chain.obj 1)).unop.len,
      ((AsSmall.down.map s.chain.hom).unop.toOrderHom t.succ : ℕ) ≤
        (AsSmall.down.map s.chain.hom).unop.toOrderHom t.castSucc + 1) :
    InfinityCat.IsCoCartesianEdge (Export.relativeNerve.proj (AsSmall.down ⋙ monoidChainNerve M))
      (k.hom.app (op ⦋1⦌) s) :=
  isCoCartesianEdge_weightHom _ _ _ hP s hs fun x => MonoidChain.le_of_steps_le fun t => by
    rw [kernelString_step, k.val_map]
    exact (kernelString_apply _ (k.val_self _ x)
      ((AsSmall.down.map s.chain.hom).unop.toOrderHom.monotone t.castSucc_lt_succ.le) (h t)).ge

/-- The functor of a multiplicative kernel preserves coCartesian edges. -/
theorem isCoCartesianEdge_hom_of_mul
    (h : ∀ i x a b c, a ≤ b → b ≤ c → k.val i x a b * k.val i x b c = k.val i x a c) :
    InfinityCat.IsCoCartesianEdge (Export.relativeNerve.proj (AsSmall.down ⋙ monoidChainNerve M))
      (k.hom.app (op ⦋1⦌) s) :=
  isCoCartesianEdge_weightHom _ _ _ hP s hs fun x => MonoidChain.le_of_steps_le fun t => by
    rw [kernelString_step, k.val_map]
    exact (kernelString_eq _ (k.val_self _ x) (h _ x)
      ((AsSmall.down.map s.chain.hom).unop.toOrderHom.monotone t.castSucc_lt_succ.le)).ge

omit hP hs

/-! ### Examples -/

section

variable {N : Type u} [CommMonoid N] [Preorder N]

omit [MulLeftMono M] in
/-- The kernel of a monotone map of preordered monoids that preserves the unit and is
supermultiplicative. -/
def ofMap (f : N → M) (hf : Monotone f) (h₁ : f 1 = 1) (hm : ∀ a b, f a * f b ≤ f (a * b)) :
    StringKernel (AsSmall.down ⋙ monoidChainNerve N) M where
  val i x a b := f ((nerveEquiv (C := MonoidChain N (AsSmall.down.obj i).unop.len) x).1 a b)
  val_self i x a := by rw [MonoidChain.apply_self, h₁]
  val_mul_le i x a b c h h' := (hm _ _).trans_eq (congrArg f (MonoidChain.apply_mul_apply _ h h'))
  val_edge i e a b := hf (leOfHom
    (ComposableArrows.hom (C := MonoidChain N (AsSmall.down.obj i).unop.len) e) a b)
  val_map _ _ _ _ _ _ := rfl

omit [MulLeftMono M] in
/-- The kernel on the cylinder `[1] × N` of a family `K` of maps, one for each pair of objects
`x ≤ y` of `[1]`. -/
def cylinder (K : Fin 2 → Fin 2 → N → M) (hK : ∀ x y, Monotone (K x y)) (h₁ : ∀ x, K x x 1 = 1)
    (hm : ∀ {x y z} a b, x ≤ y → y ≤ z → K x y a * K y z b ≤ K x z (a * b)) :
    StringKernel (AsSmall.down ⋙
      ((Δ[1] ⋙ Functor.const SimplexCategoryᵒᵖ) ⊗ monoidChainNerve N)) M where
  val i v a b := K ((stdSimplex.objEquiv v.1).toOrderHom a) ((stdSimplex.objEquiv v.1).toOrderHom b)
    ((nerveEquiv (C := MonoidChain N (AsSmall.down.obj i).unop.len) v.2).1 a b)
  val_self i v a := by rw [MonoidChain.apply_self, h₁]
  val_mul_le i v a b c h h' := (hm _ _ ((stdSimplex.objEquiv v.1).toOrderHom.monotone h)
    ((stdSimplex.objEquiv v.1).toOrderHom.monotone h')).trans_eq
      (congrArg _ (MonoidChain.apply_mul_apply _ h h'))
  val_edge i e a b := hK _ _ (leOfHom
    (ComposableArrows.hom (C := MonoidChain N (AsSmall.down.obj i).unop.len) e.2) a b)
  val_map _ _ _ _ _ _ := rfl

end

end StringKernel

end AdditionalLemmas
