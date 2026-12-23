/-
Lax functors into the 2-category of a preordered monoid.
-/
import Canon.Lemmas.InfinityTwo.LaxCells
import Canon.Lemmas.InfinityTwo.StringKernel

/-!
# Lax functors into the 2-category of a preordered monoid

A preordered commutative monoid `M` is a 2-category with one object: its 1-morphisms are the
elements of `M` and there is a 2-morphism from `a` to `b` exactly when `a ≤ b`. A lax functor from
`S` to this 2-category gives a string of elements of `M` to each vertex of `Seq_n(S)`, increasing
along the edges and laxly compatible with the maps of `Δ`.

## Main definitions and results

* `AdditionalLemmas.stringAt`: the strings of a lax functor, with
  `AdditionalLemmas.reindex_stringAt_le` and `AdditionalLemmas.isInvertibleEdge_cell_iff`.
* `AdditionalLemmas.weightLax`: the lax functor of an assignment of strings.
* `AdditionalLemmas.kernelLax`, `AdditionalLemmas.kernelStrict`: the right-lax functor of a kernel, which is
  strict if the kernel is multiplicative.
* `AdditionalLemmas.monoidLax`: the right-lax functor of a monotone map of monoids that preserves the
  unit and is supermultiplicative.
* `AdditionalLemmas.monoidStrict`: the strict functor of a monotone homomorphism.
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory

namespace AdditionalLemmas

open CategoryTheory.SimplicialObject FurtherTheory.InertLifts

/-! ### The strings of a lax functor -/

section

variable {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {S : SimplicialObject SSet.{u}}
  {M : Type u} [CommMonoid M] [Preorder M] (F : DeltaMap W S (monoidChainNerve M))

/-- The string that a lax functor into the 2-category of a preordered monoid gives to a vertex. -/
noncomputable def stringAt (n : SimplexCategoryᵒᵖ) (x : (S.obj n) _⦋0⦌) :
    MonoidChain M n.unop.len :=
  nerveEquiv (C := MonoidChain M n.unop.len) ((F.app n).app (op ⦋0⦌) x)

/-- The strings of a lax functor are those of its functor of total spaces. -/
theorem stringAt_eq (n : SimplexCategoryᵒᵖ) (x : (S.obj n) _⦋0⦌) :
    stringAt F n x = valueString F.hom F.hom_proj (AsSmall.up.obj n) x :=
  congrArg (fun f : S.obj n ⟶ (monoidChainNerve M).obj n =>
    nerveEquiv (C := MonoidChain M n.unop.len) (f.app (op ⦋0⦌) x)) (F.app_eq n)

variable {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : (S.obj m) _⦋0⦌)

/-- The strings of a lax functor are laxly compatible with the operators. -/
theorem reindex_stringAt_le : MonoidChain.reindex θ.unop.toOrderHom (stringAt F m x) ≤
    stringAt F n ((S.map θ).app _ x) := by
  rw [stringAt_eq, stringAt_eq]
  exact reindex_valueString_le F.hom F.hom_proj (AsSmall.up.map θ) x

/-- The strings of a lax functor are strictly compatible with the operators exactly where its
2-cell is invertible. -/
theorem isInvertibleEdge_cell_iff : ((monoidChainNerve M).obj n).IsInvertibleEdge
    (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ)) ↔
      stringAt F n ((S.map θ).app _ x) ≤
        MonoidChain.reindex θ.unop.toOrderHom (stringAt F m x) := by
  rw [stringAt_eq, stringAt_eq]
  exact isInvertibleEdge_arrowCell_iff F.hom F.hom_proj (AsSmall.up.map θ) x

end

/-! ### Lax functors given by strings -/

section

variable {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {S : SimplicialObject SSet.{u}}
  {M : Type u} [CommMonoid M] [Preorder M]
  (w : ∀ n : SimplexCategoryᵒᵖ, (S.obj n) _⦋0⦌ → MonoidChain M n.unop.len)
  (hw : ∀ (n : SimplexCategoryᵒᵖ) (e : (S.obj n) _⦋1⦌),
    w n ((S.obj n).δ 1 e) ≤ w n ((S.obj n).δ 0 e))
  (hw' : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (θ : m ⟶ n) (x : (S.obj m) _⦋0⦌),
    MonoidChain.reindex θ.unop.toOrderHom (w m x) ≤ w n ((S.map θ).app _ x))
  (hS : ∀ n, SSet.Quasicategory (S.obj n))
  (hW : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (θ : m ⟶ n) (x : (S.obj m) _⦋0⦌), W θ.unop →
    w n ((S.map θ).app _ x) ≤ MonoidChain.reindex θ.unop.toOrderHom (w m x))

/-- Strings given to the vertices of the levels, increasing along edges, laxly compatible with the
operators and strictly compatible with those in `W`, give a lax functor. -/
def weightLax : DeltaMap W S (monoidChainNerve M) :=
  ⟨weightHom (P := seqDiagram S) (fun i => w (AsSmall.down.obj i)) (fun _ => hw _)
    fun _ _ f => hw' (AsSmall.down.map f), rfl,
    fun e hWe he => (isCocartesianEdge_iff _ _).2 (isCoCartesianEdge_weightHom _ _ _
      (fun _ => hS _) e ((isCocartesianEdge_iff _ _).1 he) fun x => hW _ x hWe)⟩

/-- The strings of the lax functor given by strings. -/
theorem stringAt_weightLax (n : SimplexCategoryᵒᵖ) (x : (S.obj n) _⦋0⦌) :
    stringAt (weightLax w hw hw' hS hW) n x = w n x :=
  (stringAt_eq _ n x).trans (valueString_weightHom (P := seqDiagram S)
    (fun i => w (AsSmall.down.obj i)) (fun _ => hw _) (fun _ _ f => hw' (AsSmall.down.map f))
      (AsSmall.up.obj n) x)

end

/-! ### Right-lax functors given by a kernel -/

section

variable {S : SimplicialObject SSet.{u}} (hS : ∀ n, SSet.Quasicategory (S.obj n)) {M : Type u}
  [CommMonoid M] [Preorder M] [MulLeftMono M] (k : StringKernel (seqDiagram S) M)

/-- A kernel with values in a preordered monoid gives a right-lax functor. -/
def kernelLax : RightLaxFunctor S (monoidChainNerve M) :=
  ⟨k.hom, rfl, fun e hWe he => (isCocartesianEdge_iff _ _).2
    (k.isCoCartesianEdge_hom_of_idle (fun _ => hS _) e ((isCocartesianEdge_iff _ _).1 he) hWe)⟩

/-- The strings of the right-lax functor of a kernel. -/
theorem stringAt_kernelLax (n : SimplexCategoryᵒᵖ) (x : (S.obj n) _⦋0⦌) :
    stringAt (kernelLax hS k) n x = kernelString (k.val (AsSmall.up.obj n) x) :=
  (stringAt_eq _ n x).trans (k.valueString_hom (AsSmall.up.obj n) x)

/-- A multiplicative kernel gives a strict functor. -/
def kernelStrict
    (hk : ∀ i x a b c, a ≤ b → b ≤ c → k.val i x a b * k.val i x b c = k.val i x a c) :
    StrictFunctor S (monoidChainNerve M) :=
  ⟨k.hom, rfl, fun e _ he => (isCocartesianEdge_iff _ _).2
    (k.isCoCartesianEdge_hom_of_mul (fun _ => hS _) e ((isCocartesianEdge_iff _ _).1 he) hk)⟩

end

/-! ### Maps of preordered monoids -/

variable {M N : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M] [CommMonoid N] [Preorder N]

/-- A monotone map of preordered monoids that preserves the unit and is supermultiplicative gives a
right-lax functor of 2-categories with one object. -/
def monoidLax (f : N → M) (hf : Monotone f) (h₁ : f 1 = 1) (hm : ∀ a b, f a * f b ≤ f (a * b)) :
    RightLaxFunctor (monoidChainNerve N) (monoidChainNerve M) :=
  kernelLax (monoidChainNerve_quasicategory N) (StringKernel.ofMap f hf h₁ hm)

/-- The strings of the right-lax functor of a map of monoids. -/
theorem stringAt_monoidLax (f : N → M) (hf : Monotone f) (h₁ : f 1 = 1)
    (hm : ∀ a b, f a * f b ≤ f (a * b)) (n : SimplexCategoryᵒᵖ)
    (x : ((monoidChainNerve N).obj n) _⦋0⦌) : stringAt (monoidLax f hf h₁ hm) n x =
      kernelString fun a b => f ((nerveEquiv (C := MonoidChain N n.unop.len) x).1 a b) :=
  stringAt_kernelLax _ _ n x

/-- A monotone homomorphism of preordered monoids gives a strict functor of 2-categories with one
object. -/
def monoidStrict (f : N →* M) (hf : Monotone f) :
    StrictFunctor (monoidChainNerve N) (monoidChainNerve M) :=
  kernelStrict (monoidChainNerve_quasicategory N)
    (StringKernel.ofMap f hf (map_one f) fun a b => (map_mul f a b).ge)
      fun _ _ _ _ _ h h' => (map_mul f _ _).symm.trans
        (congrArg f (MonoidChain.apply_mul_apply _ h h'))

/-- The strings of the strict functor of a homomorphism. -/
theorem stringAt_monoidStrict (f : N →* M) (hf : Monotone f) (n : SimplexCategoryᵒᵖ)
    (x : ((monoidChainNerve N).obj n) _⦋0⦌) : stringAt (monoidStrict f hf) n x =
      kernelString fun a b => f ((nerveEquiv (C := MonoidChain N n.unop.len) x).1 a b) :=
  stringAt_monoidLax f hf (map_one f) (fun a b => (map_mul f a b).ge) n x

end AdditionalLemmas
