import Canon.Lemmas.Homology.ExtExternalDevissage
import Canon.Lemmas.LanglandsSatake.Fibre.PairDimension

/-!
# The products of classes on a product are independent

Over a field the tensor product of two products of vector spaces embeds into the product of the
tensor products of the factors. So when the external product of extensions is injective in every
degree, the products of families of classes are independent, with no bound on the degrees.

## Main results

* `LanglandsSatake.injective_lift_of_injective_product`: independence of the products of families.
* `LanglandsSatake.bijective_product_of_iso`: the Künneth formula transported along isomorphisms.
* `LanglandsSatake.ExternalSystem.injective_lift_pointBoxLinear`,
  `LanglandsSatake.ExternalSystem.bijective_lift_pointBoxLinear`: the products of classes out of a
  point.
-/

universe t w v v' v₁ v₂ v₃ u u' u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped DirectSum TensorProduct

noncomputable section

namespace LanglandsSatake

variable {k : Type t} [Field k]

section Pi

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {M : Type*}
  [AddCommGroup M] [Module k M]

/-- Over a field an element of a product tensored with a space is determined by its components. -/
theorem eq_zero_of_forall_rTensor_proj (z : (∀ i, V i) ⊗[k] M)
    (h : ∀ i, (LinearMap.proj i).rTensor M z = 0) : z = 0 := by
  classical
  let b := Module.Free.chooseBasis k M
  have hnat : ∀ (i : ι) (z : (∀ i, V i) ⊗[k] M) (j),
      TensorProduct.equivFinsuppOfBasisRight b ((LinearMap.proj i).rTensor M z) j =
        TensorProduct.equivFinsuppOfBasisRight b z j i := fun i z j => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v m => simp
    | add x y hx hy => simp [hx, hy]
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun j => funext fun i => ?_)
  rw [← hnat, h, map_zero, map_zero, Finsupp.zero_apply, Finsupp.zero_apply, Pi.zero_apply]

end Pi

/-- Over a field an element of the tensor product of two products is determined by its components. -/
theorem eq_zero_of_forall_map_proj {ι κ : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] {W : κ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (z : (∀ i, V i) ⊗[k] ∀ j, W j)
    (h : ∀ i j, TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) z = 0) : z = 0 := by
  refine eq_zero_of_forall_rTensor_proj z fun i => ?_
  refine (TensorProduct.comm k _ _).injective ((eq_zero_of_forall_rTensor_proj _ fun j => ?_).trans
    (map_zero _).symm)
  have e : ∀ z, (LinearMap.proj j : (∀ j, W j) →ₗ[k] W j).rTensor (V i)
      (TensorProduct.comm k _ _ ((LinearMap.proj i : (∀ i, V i) →ₗ[k] V i).rTensor (∀ j, W j) z)) =
        TensorProduct.comm k _ _ (TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) z) :=
    fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp
      | add x y hx hy => simp [hx, hy]
  rw [e, h, map_zero]

section Pre

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasExt.{w} C] {A B D : C}

variable (k) in
/-- Families of classes out of isomorphic objects. -/
def gradedPreEquiv (e : A ≅ B) : (∀ n, Ext.{w} B D n) ≃ₗ[k] ∀ n, Ext.{w} A D n where
  toFun := gradedPre e.hom
  map_add' := gradedPre_add _
  map_smul' c := gradedPre_smul c _
  invFun := gradedPre e.inv
  left_inv x := by rw [gradedPre_gradedPre, e.inv_hom_id, gradedPre_id]
  right_inv x := by rw [gradedPre_gradedPre, e.hom_inv_id, gradedPre_id]

end Pre

section Product

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [HasExt.{w} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] {X X' : C₁} {Y Y' : C₂}

variable (k X X' Y Y') in
/-- The part of total degree `n` of a tensor product of families of classes. -/
def totalPart (n : ℕ) : (∀ p, Ext.{w} X X' p) ⊗[k] (∀ q, Ext.{w} Y Y' q) →ₗ[k]
    ExtExternal.Total (k := k) X' Y Y' X n :=
  ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal n).attach,
    DirectSum.lof k _ (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} =>
      Ext.{w} X X' pq.1.1 ⊗[k] Ext.{w} Y Y' pq.1.2) ⟨pq.1, Finset.mem_antidiagonal.1 pq.2⟩ ∘ₗ
        TensorProduct.map (LinearMap.proj pq.1.1) (LinearMap.proj pq.1.2)

/-- The components of the part of total degree `n`. -/
theorem totalPart_apply_apply (n : ℕ) (z : (∀ p, Ext.{w} X X' p) ⊗[k] (∀ q, Ext.{w} Y Y' q))
    (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) :
    totalPart k X X' Y Y' n z pq =
      TensorProduct.map (LinearMap.proj pq.1.1) (LinearMap.proj pq.1.2) z := by
  rw [totalPart, LinearMap.sum_apply, DirectSum.sum_apply,
    Finset.sum_eq_single ⟨pq.1, Finset.mem_antidiagonal.2 pq.2⟩]
  · exact DirectSum.lof_apply k pq _
  · intro b _ hb
    exact DirectSum.of_eq_of_ne _ _ _ fun e => hb (Subtype.ext (congrArg Subtype.val e).symm)
  · exact fun h => absurd (Finset.mem_attach _ _) h

variable (box : (∀ n, Ext.{w} X X' n) →ₗ[k] (∀ n, Ext.{w} Y Y' n) →ₗ[k]
    ∀ n, Ext.{w} ((B.obj X).obj Y) ((B.obj X').obj Y') n)
  (hbox : ∀ a b, box a b = gradedComp (gradedMap (B.flip.obj Y) a) (gradedMap (B.obj X') b))

include hbox in
/-- **Products of families of classes are independent** when the external products of extensions
are injective in every degree. -/
theorem injective_lift_of_injective_product
    (hK : ∀ n, Function.Injective (ExtExternal.product (k := k) B X' Y Y' X n)) :
    Function.Injective (TensorProduct.lift box) := by
  have h : ∀ (n : ℕ) (z), ExtExternal.product (k := k) B X' Y Y' X n (totalPart k X X' Y Y' n z) =
      TensorProduct.lift box z n := fun n z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, Pi.add_apply]
    | tmul a b =>
      rw [TensorProduct.lift.tmul, hbox, totalPart, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun pq _ => ExtExternal.product_lof B X n _ _ _
  refine (injective_iff_map_eq_zero _).2 fun z hz => eq_zero_of_forall_map_proj z fun p q => ?_
  have hn : totalPart k X X' Y Y' (p + q) z = 0 :=
    hK (p + q) (by rw [h, hz, map_zero, Pi.zero_apply])
  rw [← totalPart_apply_apply (p + q) z ⟨(p, q), rfl⟩, hn, DirectSum.zero_apply]

variable [EnoughInjectives C₁] [EnoughInjectives C₂]

/-- The Künneth formula passes along isomorphisms of the sources. -/
theorem bijective_product_of_iso {X₁ : C₁} {Y₁ : C₂} (eX : X₁ ≅ X) (eY : Y₁ ≅ Y)
    (h : ∀ n, Function.Bijective (ExtExternal.product (k := k) B X' Y Y' X n)) (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) B X' Y₁ Y' X₁ n) := by
  have hX := (ExtExternal.kunneth k B X' Y Y').prop_of_iso eX.symm h
  have hY : ExtExternal.kunneth k B.flip Y' X₁ X' Y₁ :=
    (ExtExternal.kunneth k B.flip Y' X₁ X').prop_of_iso eY.symm fun l =>
      (ExtExternal.bijective_product_flip B X₁ X' Y Y' l).2 (hX l)
  exact (ExtExternal.bijective_product_flip B X₁ X' Y₁ Y' n).1 (hY n)

end Product

section Point

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)]
  [∀ P, Linear k (M P)] {Φ : PullbackSystem M} (E : ExternalSystem Φ)
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {pt : V} {O : M pt} {P Q : V} {p : P ⟶ pt} {q : Q ⟶ pt} {r : (E.tensor.obj P).obj Q ⟶ pt}
  (ι : (Φ.pull r).obj O ⟶ ((E.ext P Q).obj ((Φ.pull p).obj O)).obj ((Φ.pull q).obj O)) [IsIso ι]
  {A : M P} {B : M Q}

/-- The product of classes before comparing with `O` on the product. -/
theorem ExternalSystem.compr₂_pointBoxLinear_apply (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) A n)
    (y : ∀ n, Ext.{w} ((Φ.pull q).obj O) B n) :
    (E.pointBoxLinear k ι A B).compr₂ (gradedPreEquiv k (asIso ι)).symm.toLinearMap x y =
      gradedComp (gradedMap ((E.ext P Q).flip.obj ((Φ.pull q).obj O)) x)
        (gradedMap ((E.ext P Q).obj A) y) := by
  change gradedPre (inv ι) (gradedPre ι (E.extClasses x y)) = _
  rw [gradedPre_gradedPre, IsIso.inv_hom_id, gradedPre_id]
  rfl

/-- **The products of classes out of a point are independent.** -/
theorem ExternalSystem.injective_lift_pointBoxLinear
    (hK : ∀ n, Function.Injective
      (ExtExternal.product (k := k) (E.ext P Q) A ((Φ.pull q).obj O) B ((Φ.pull p).obj O) n)) :
    Function.Injective (TensorProduct.lift (E.pointBoxLinear k ι A B)) := by
  have h := injective_lift_of_injective_product (E.ext P Q) _
    (E.compr₂_pointBoxLinear_apply ι) hK
  rw [TensorProduct.lift_compr₂] at h
  exact Function.Injective.of_comp (f := (gradedPreEquiv k (asIso ι)).symm) h

/-- **The products of classes out of a point are the classes of the product.** -/
theorem ExternalSystem.bijective_lift_pointBoxLinear
    (hK : ∀ n, Function.Bijective
      (ExtExternal.product (k := k) (E.ext P Q) A ((Φ.pull q).obj O) B ((Φ.pull p).obj O) n))
    (d : ℕ) (hA : ∀ n, d ≤ n → Subsingleton (Ext.{w} ((Φ.pull p).obj O) A n))
    (hB : ∀ n, d ≤ n → Subsingleton (Ext.{w} ((Φ.pull q).obj O) B n))
    (hAB : ∀ n, d ≤ n → Subsingleton (Ext.{w} ((Φ.pull r).obj O) (((E.ext P Q).obj A).obj B) n)) :
    Function.Bijective (TensorProduct.lift (E.pointBoxLinear k ι A B)) := by
  have h := bijective_lift_gradedComp (E.ext P Q) _ (E.compr₂_pointBoxLinear_apply ι) hK d hA hB
    fun n hn => ⟨fun a b => by
      have := hAB n hn
      have e := congrArg (fun z => (Ext.mk₀ (inv ι)).comp z (zero_add n))
        (Subsingleton.elim ((Ext.mk₀ ι).comp a (zero_add n)) ((Ext.mk₀ ι).comp b (zero_add n)))
      simpa using e⟩
  rw [TensorProduct.lift_compr₂] at h
  exact (gradedPreEquiv k (asIso ι)).symm.bijective.of_comp_iff' _ |>.1 h

end Point

end LanglandsSatake

end
