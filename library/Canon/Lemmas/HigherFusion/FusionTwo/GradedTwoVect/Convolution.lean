/-
The values of a tensor product of graded 2-vector spaces are Deligne products.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.HomCategory
import Canon.Lemmas.Semisimple.FullImage
import Canon.TensorCat.Deligne
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The convolution product of graded 2-vector spaces

A graded 2-vector space `X` is the 2-functor that takes a degree `g` to the finite semisimple
category `X(g)` of the functors from the vector spaces in degree `g` to `X`.  The product of graded
2-vector spaces in coordinates is the convolution product of these 2-functors:
`(X ⊗ Y)(g)` is the direct sum of Deligne's products `X(a) ⊠ Y(b)` over the pairs with `a b = g`.

## Main results

* `HigherFusion.GradedTwoVect.tensorValue`: the functor `X(a) × Y(b) ⥤ (X ⊗ Y)(a b)`.
* `HigherFusion.GradedTwoVect.exists_isDeligneProduct_tensorValue`: the direct sum.
-/

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory TensorProduct
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v}

section Matrices

variable {X Y : GradedTwoVect k G}

/-- A natural transformation is given by its matrix entries between basis vectors with the same
ends. -/
def entriesEquiv (f g : X ⟶ Y) :
    (f ⟶ g) ≃ₗ[k] ({p : f.basis × g.basis // SameEnds f g p.1 p.2} → k) where
  toFun η p := η.mat p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := ⟨fun b c => if h : SameEnds f g b c then t ⟨(b, c), h⟩ else 0,
    fun _ _ h => dif_neg h⟩
  left_inv η := hom₂_ext fun b c => by
    by_cases h : SameEnds f g b c
    · exact dif_pos h
    · exact (dif_neg h).trans (η.mat_eq_zero b c h).symm
  right_inv t := funext fun p => dif_pos p.2

/-- The functors whose basis vectors end in a set of summands. -/
def endsIn (X : GradedTwoVect k G) (s : Set Y.ι) : ObjectProperty (X ⟶ Y) :=
  fun f => ∀ v, f.tgt v ∈ s

instance isClosedUnderFiniteProducts_endsIn (s : Set Y.ι) :
    ObjectProperty.IsClosedUnderFiniteProducts (endsIn X s) where
  isClosedUnderLimitsOfShape J _ := ⟨fun f ⟨h⟩ v => by
    by_contra hv
    have h0 : vectorι f v = 0 := h.isLimit.hom_ext fun j => hom₂_ext fun u c =>
      (Hom₂.mat_eq_zero _ u c fun e => hv (e.2 ▸ h.prop_diag_obj j c)).trans
        (Hom₂.mat_eq_zero _ u c fun e => hv (e.2 ▸ h.prop_diag_obj j c)).symm
    exact single_id_ne_zero (k := k) (place f v)
      ((vectorι_π f v).symm.trans ((congrArg (· ≫ vectorπ f v) h0).trans zero_comp))⟩

end Matrices

/-- The vector spaces in degree `g`. -/
abbrev lineIn (k : Type u) (g : G) : GradedTwoVect k G := ⟨Unit, fun _ => g⟩

variable [Monoid G] (X Y : GradedTwoVect k G) {a b g : G} (h : a * b = g)

/-- The functor `X(a) × Y(b) ⥤ (X ⊗ Y)(a b)` of the tensor product, on the functors out of the
vector spaces in one degree. -/
def tensorValue : (lineIn k a ⟶ X) × (lineIn k b ⟶ Y) ⥤ (lineIn k g ⟶ (tensor k G).obj (X, Y)) where
  obj p := reindex (Equiv.prodPUnit Unit).symm (fun _ => h) ≫
    (tensor k G).map (X := (lineIn k a, lineIn k b)) (Y := (X, Y)) p
  map η := _ ◁ (tensor k G).map₂ (a := (lineIn k a, lineIn k b)) (b := (X, Y)) η
  map_id _ := (congrArg _ ((tensor k G).map₂_id _)).trans (whiskerLeft_id _ _)
  map_comp _ _ := (congrArg _ ((tensor k G).map₂_comp _ _)).trans (whiskerLeft_comp _ _ _)

variable {X Y}

/-- The entries of a product of natural transformations are pairs of entries of the factors. -/
def entryPairs (p q : (lineIn k a ⟶ X) × (lineIn k b ⟶ Y)) :
    {r : ((tensorValue X Y h).obj p).basis × ((tensorValue X Y h).obj q).basis //
        SameEnds ((tensorValue X Y h).obj p) ((tensorValue X Y h).obj q) r.1 r.2} ≃
      {r : p.1.basis × q.1.basis // SameEnds p.1 q.1 r.1 r.2} ×
        {r : p.2.basis × q.2.basis // SameEnds p.2 q.2 r.1 r.2} where
  toFun r := (⟨(r.1.1.snd.1, r.1.2.snd.1), rfl, congrArg Prod.fst r.2.2⟩,
    ⟨(r.1.1.snd.2, r.1.2.snd.2), rfl, congrArg Prod.snd r.2.2⟩)
  invFun r := ⟨(Meet.mk () (r.1.1.1, r.2.1.1) rfl, Meet.mk () (r.1.1.2, r.2.1.2) rfl), rfl,
    Prod.ext r.1.2.2 r.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Products of natural transformations are the tensor product of the spaces of natural
transformations. -/
theorem exists_homEquiv_tensorValue (p q : (lineIn k a ⟶ X) × (lineIn k b ⟶ Y)) :
    ∃ e : ((p.1 ⟶ q.1) ⊗[k] (p.2 ⟶ q.2)) ≃ₗ[k]
        ((tensorValue X Y h).obj p ⟶ (tensorValue X Y h).obj q),
      ∀ (η : p.1 ⟶ q.1) (θ : p.2 ⟶ q.2),
        e (η ⊗ₜ[k] θ) = (tensorValue X Y h).map (Prod.mkHom η θ) := by
  refine ⟨TensorProduct.congr (entriesEquiv p.1 q.1) (entriesEquiv p.2 q.2) ≪≫ₗ
    ((Pi.basisFun k _).tensorProduct (Pi.basisFun k _)).equivFun ≪≫ₗ
    LinearEquiv.funCongrLeft k k (entryPairs h p q) ≪≫ₗ (entriesEquiv _ _).symm, fun η θ => ?_⟩
  refine (LinearEquiv.symm_apply_eq _).2 (funext fun r => ?_)
  refine Eq.trans ?_ (if_pos (Subsingleton.elim (α := Unit) r.1.1.fst r.1.2.fst)).symm
  exact (Module.Basis.tensorProduct_repr_tmul_apply _ _ _ _ _ _).trans (mul_comm _ _)

/-- The functor of one basis vector is the product of two such functors. -/
def singleIso (A : lineIn k g ⟶ (tensor k G).obj (X, Y)) (v : A.basis)
    (ha : X.deg (A.tgt v).1 = a) (hb : Y.deg (A.tgt v).2 = b) :
    (tensorValue X Y h).obj (single ⟨((), (A.tgt v).1), ha⟩, single ⟨((), (A.tgt v).2), hb⟩) ≅
      single (place A v) :=
  relabel ⟨fun _ => (), fun _ => Meet.mk () ((), ()) rfl, fun _ => rfl, fun _ => rfl⟩
    (fun _ => rfl) fun _ => rfl

variable (X Y) in
/-- The functors out of the vector spaces in one degree that end in summands of two given
degrees. -/
abbrev bidegree (g a b : G) : ObjectProperty (lineIn k g ⟶ (tensor k G).obj (X, Y)) :=
  endsIn _ {z | X.deg z.1 = a ∧ Y.deg z.2 = b}

theorem bidegree_tensorValue (c : (lineIn k a ⟶ X) × (lineIn k b ⟶ Y)) :
    bidegree X Y g a b ((tensorValue X Y h).obj c) :=
  fun _ => ⟨c.1.deg_tgt _, c.2.deg_tgt _⟩

/-- The functors of one bidegree are Deligne's product. -/
theorem isDeligneProduct_lift_tensorValue : TensorCat.IsDeligneProduct k
    ((bidegree X Y g a b).lift (tensorValue X Y h) (bidegree_tensorValue h)) := by
  let T := (bidegree X Y g a b).lift (tensorValue X Y h) (bidegree_tensorValue h)
  refine ⟨HasFiniteBiproducts.of_hasFiniteProducts, fun U U' V V' => ?_, fun Z => ?_⟩
  · obtain ⟨e, he⟩ := exists_homEquiv_tensorValue h (U, V) (U', V')
    let L : (T.obj (U, V) ⟶ T.obj (U', V')) ≃ₗ[k] ((T.obj (U, V)).obj ⟶ (T.obj (U', V')).obj) :=
      InducedCategory.homLinearEquiv
    exact ⟨e ≪≫ₗ L.symm, fun f f' => ObjectProperty.hom_ext _ (he f f')⟩
  · let ε := fun v => singleIso h Z.obj v (Z.property v).1 (Z.property v).2
    have hd : Nonempty (Decomposition (fun c => T.obj c) Z) := by
      refine Decomposition.nonempty_of_orthonormal
        (fun v => (single ⟨((), (Z.obj.tgt v).1), (Z.property v).1⟩,
          single ⟨((), (Z.obj.tgt v).2), (Z.property v).2⟩))
        (fun v => ObjectProperty.homMk ((ε v).hom ≫ vectorι Z.obj v))
        (fun v => ObjectProperty.homMk (vectorπ Z.obj v ≫ (ε v).inv)) (fun v => ?_)
        (fun v w hvw => ?_) ?_
      · refine ObjectProperty.hom_ext _ ?_
        change ((ε v).hom ≫ vectorι Z.obj v) ≫ vectorπ Z.obj v ≫ (ε v).inv = 𝟙 _
        simp [reassoc_of% vectorι_π Z.obj v]
      · refine ObjectProperty.hom_ext _ ?_
        change ((ε v).hom ≫ vectorι Z.obj v) ≫ vectorπ Z.obj w ≫ (ε w).inv = 0
        simp [reassoc_of% vectorι_π_ne Z.obj hvw]
      · refine ObjectProperty.hom_ext _ (((bidegree X Y g a b).ι.map_sum _ _).trans
          ((Finset.sum_congr rfl fun v _ => ?_).trans (sum_vectorπ_ι Z.obj)))
        change (vectorπ Z.obj v ≫ (ε v).inv) ≫ (ε v).hom ≫ vectorι Z.obj v = _
        simp
    obtain ⟨d⟩ := hd
    obtain ⟨b, hZ, hb⟩ := d.exists_bicone
    exact ⟨d.n, fun j => (d.idx j).1, fun j => (d.idx j).2, b, hb, ⟨eqToIso hZ⟩⟩

variable (X Y) in
/-- **Convolution.** The value of a product of graded 2-vector spaces at `g` is the direct sum of
orthogonal parts, one for each pair of degrees with product `g`, and the tensor product exhibits
the part of the pair `(a, b)` as Deligne's product of the values of the factors at `a` and `b`. -/
theorem exists_isDeligneProduct_tensorValue (g : G) :
    ∃ P : {p : G × G // p.1 * p.2 = g} →
        ObjectProperty (lineIn k g ⟶ (tensor k G).obj (X, Y)),
      (∀ p q, p ≠ q → ∀ A B, P p A → P q B → ∀ t : A ⟶ B, t = 0) ∧
      (∀ A, Nonempty (Decomposition (fun B : Σ p, (P p).FullSubcategory => B.2.obj) A)) ∧
      ∀ p, ∃ h : ∀ c, P p ((tensorValue X Y p.2).obj c),
        TensorCat.IsDeligneProduct k ((P p).lift (tensorValue X Y p.2) h) := by
  refine ⟨fun p => bidegree X Y g p.1.1 p.1.2,
    fun p q hpq A B hA hB t => hom₂_ext fun v w => t.mat_eq_zero v w fun e => hpq ?_,
    fun A => Decomposition.nonempty_of_orthonormal
      (fun v => ⟨⟨(X.deg (A.tgt v).1, Y.deg (A.tgt v).2), A.deg_tgt v⟩,
        ⟨single (place A v), fun _ => ⟨rfl, rfl⟩⟩⟩)
      (vectorι A) (vectorπ A) (vectorι_π A) (fun _ _ h => vectorι_π_ne A h) (sum_vectorπ_ι A),
    fun p => ⟨bidegree_tensorValue p.2, isDeligneProduct_lift_tensorValue p.2⟩⟩
  exact Subtype.ext (Prod.ext
    ((hA v).1.symm.trans ((congrArg (fun z => X.deg z.1) e.2).trans (hB w).1))
    ((hA v).2.symm.trans ((congrArg (fun z => Y.deg z.2) e.2).trans (hB w).2)))

end HigherFusion.GradedTwoVect
