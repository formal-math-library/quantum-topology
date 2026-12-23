import Canon.Lemmas.InfinityCat.NullSplitting
import Canon.Lemmas.InfinityCat.StronglyFinal
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Extension from the chains with leading zero objects

For a class `Z` of zero objects through which null arrows split, a map on the chains of free
type whose zero objects all come first extends to the whole nerve over an inner fibration, with
parameters, as soon as the values at zero objects are final over the base: the remaining free
chains end in zero objects, and the free chains include into the nerve by an inner anodyne
extension.  For `E` the category of an object and the unit in a pointed stage this is the
extension of a coproduct with the unit in the construction of free algebras (compare Lurie,
*Higher algebra*, Section 3.1.3).

## Main definitions and results

* `InfinityCat.NullSplit.leading`: the free chains whose zero objects come first.
* `InfinityCat.NullSplit.exists_extension`: the extension.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.NullSplit

variable {E : Type u} [Category.{v} E] (Z : E → Prop)

/-- The free chains in which the zero objects come first. -/
def leading : (nerve E).Subcomplex where
  obj Δ := {x | x ∈ (free Z).obj Δ ∧ ∀ i j, i ≤ j →
    Z ((x : ComposableArrows E Δ.unop.len).obj j) → Z ((x : ComposableArrows E Δ.unop.len).obj i)}
  map f _ hx := ⟨(free Z).map f hx.1, fun _ _ h ↦ hx.2 _ _ (f.unop.toOrderHom.monotone h)⟩

/-- The leading chains are free. -/
theorem leading_le_free : leading Z ≤ free Z := fun _ _ hx ↦ hx.1

variable {Z}

/-- Every vertex is leading. -/
theorem vertex_mem_leading (hZ : Splits Z) (b : (nerve E) _⦋0⦌) :
    b ∈ (leading Z).obj (op ⦋0⦌) := by
  refine ⟨fun a c h ha _ ↦ ?_, fun i j _ h ↦ ?_⟩
  · obtain rfl : c = a := Subsingleton.elim (α := Fin 1) _ _
    exact fun hn ↦ hZ.not_isNull_id ha
      ((congrArg (IsNull Z) (NerveChain.arr_self (b : ComposableArrows E 0) c)).mp hn)
  · rwa [Subsingleton.elim (α := Fin 1) i j]

/-- A free chain which is not leading ends in a zero object. -/
theorem zero_last_of_notMem_leading {m : ℕ} (x : ComposableArrows E m)
    (hx : (x : (nerve E) _⦋m⦌) ∈ (free Z).obj (op ⦋m⦌))
    (hx' : (x : (nerve E) _⦋m⦌) ∉ (leading Z).obj (op ⦋m⦌)) : Z (x.obj (Fin.last m)) := by
  by_contra hlast
  refine hx' ⟨hx, fun i j hij hj ↦ by_contra fun hi ↦ hx i _ (Fin.le_last i) hi hlast ?_⟩
  exact ⟨x.obj j, x.map (homOfLE hij), x.map (homOfLE (Fin.le_last j)), hj,
    (x.map_comp _ _).symm.trans (congrArg x.map (Subsingleton.elim _ _))⟩

variable {X S T : SSet.{max u v}} {q : X ⟶ S}

/-- **Extension from the leading chains**, with parameters: it is enough that the values at zero
objects are final over the base. -/
theorem exists_extension [InnerFibration q] (hZ : Splits Z) (C : T.Subcomplex)
    (w : nerve E ⊗ T ⟶ S) (f : ((leading Z).unionProd C : SSet.{max u v}) ⟶ X)
    (hf : f ≫ q = ((leading Z).unionProd C).ι ≫ w)
    (hfin : ∀ b : (nerve E ⊗ T : SSet.{max u v}) _⦋0⦌, Z ((b.1 : ComposableArrows E 0).obj 0) →
      ∀ x : X _⦋0⦌, q.app _ x = w.app _ b → IsFinalOver q x) :
    ∃ G : nerve E ⊗ T ⟶ X, ((leading Z).unionProd C).ι ≫ G = f ∧ G ≫ q = w := by
  let A₀ := (leading Z).unionProd C
  let R₀ := (free Z).unionProd C
  have hle : A₀ ≤ R₀ := fun d y hy ↦ by
    rcases (Subcomplex.mem_unionProd_iff (leading Z) C y).1 hy with h | h
    exacts [(Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (leading_le_free Z d h))]
  let A : (R₀ : SSet.{max u v}).Subcomplex := A₀.preimage R₀.ι
  let e : (A : SSet.{max u v}) ⟶ (A₀ : SSet.{max u v}) :=
    Subcomplex.lift (A.ι ≫ R₀.ι) (by rintro d _ ⟨y, rfl⟩; exact y.2)
  have hA : ∀ b : (R₀ : SSet.{max u v}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b ↦
    (Subcomplex.mem_unionProd_iff (leading Z) C b.1).2 (Or.inr (vertex_mem_leading hZ b.1.1))
  obtain ⟨g, hg, hgq⟩ := IsFinalOver.exists_extension A hA (e ≫ f) (R₀.ι ≫ w)
    (by rw [Category.assoc, hf]; rfl) fun n b _ hb ↦ by
      refine hfin ((R₀ : SSet.{max u v}).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b).1 ?_ _ ?_
      · rcases (Subcomplex.mem_unionProd_iff (free Z) C b.1).1 b.2 with h | h
        · exact absurd ((Subcomplex.mem_unionProd_iff (leading Z) C b.1).2 (Or.inl h)) hb
        · exact zero_last_of_notMem_leading b.1.1 h fun h' ↦
            hb ((Subcomplex.mem_unionProd_iff (leading Z) C b.1).2 (Or.inr h'))
      · exact congrArg (fun φ : (A : SSet.{max u v}) ⟶ S ↦ φ.app _ ⟨_, hA _⟩)
          (show (e ≫ f) ≫ q = A.ι ≫ R₀.ι ≫ w by rw [Category.assoc, hf]; rfl)
  have := innerAnodyneExtensions_unionProd_ι' (free Z) C (innerAnodyneExtensions_free hZ) q
    (mem_innerFibrations q)
  have sq : CommSq g R₀.ι q w := ⟨hgq⟩
  refine ⟨sq.lift, ?_, sq.fac_right⟩
  ext d y
  exact (congrArg (fun φ ↦ φ.app d ⟨y.1, hle d y.2⟩) sq.fac_left).trans
    (congrArg (fun φ ↦ φ.app d (⟨⟨y.1, hle d y.2⟩, y.2⟩ : (A : SSet.{max u v}).obj d)) hg)

end InfinityCat.NullSplit
