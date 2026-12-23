import Canon.Lemmas.InfinityCat.ChainCocycle
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration
import Canon.Lemmas.InfinityCat.RelativeNerveSectionCocycle
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsDiagram
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsTower

/-!
# Sections of coefficients from two-cocycles

Let a simplicial module `P` have in each dimension elements attached to the pairs of vertices,
alternating, summing to zero over one of the vertices and moving to the sum over the lifts of a
pair, as the forms `dtₐ dt_b` do.  A normalised two-cocycle on the points with sheets with values
in their algebras then gives a section of the coefficients.  When a functional on the
two-simplices of `P` kills the alternating sums of faces and is one at the pair of the last two
vertices, the cocycle of such a section is read off the section, so sections in the component of
zero come from coboundaries.

## Main definitions

* `LanglandsStatement.FormalLine.classFamily`, `LanglandsStatement.FormalLine.zeroFamily`

## Main results

* `LanglandsStatement.FormalLine.exists_coboundary_of_π₀_classFamily_eq`
-/

noncomputable section

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.RelativeNerve
open InfinityCat.Monadicity (Family)
open scoped TensorProduct

namespace LanglandsStatement.FormalLine

open DerivedGeometry.DeRhamLine

universe u

variable {k : Type u} [CommRing k] {Q : ObjectProperty (LinePoint k)}
  (J : Q.FullSubcategory ⥤ Type u)
  (P : SimplicialObject (ModuleCat.{u + 1} k))

/-- The additive groups of the algebras of the points with sheets. -/
abbrev sheetsGroups : SheetsOf J ⥤ AddCommGrpCat.{u} where
  obj z := AddCommGrpCat.of ((sheetsIncl J).obj z).alg
  map f := AddCommGrpCat.ofHom ((sheetsIncl J).map f).toAlgHom.toLinearMap.toAddMonoidHom
  map_id z := by
    ext x
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    ext x
    rw [CategoryTheory.Functor.map_comp]
    rfl

variable {J P} (c : ∀ ⦃x y z : SheetsOf J⦄, (x ⟶ y) → (y ⟶ z) → (sheetsGroups J).obj z)
  (ω : ∀ n : ℕ, Fin (n + 1) → Fin (n + 1) → (P.obj (op ⦋n⦌) : Type (u + 1)))

/-- The increasing pairs of vertices. -/
abbrev vertexPairs (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The value of the section of a cocycle on a chain. -/
def classValue {n : ℕ} (A : ComposableArrows (SheetsOf J) n) :
    (sheetsGroups J).obj (A.obj (Fin.last n)) ⊗[k] (P.obj (op ⦋n⦌) : Type (u + 1)) :=
  ∑ p ∈ vertexPairs n, chainValue c A 0 p.1 p.2 ⊗ₜ[k] ω n p.1 p.2

variable (hc : ∀ ⦃x y z w : SheetsOf J⦄ (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
    (sheetsGroups J).map h (c f g) - c f (g ≫ h) + c (f ≫ g) h - c g h = 0)
  (hn : ∀ ⦃x y : SheetsOf J⦄ (f : x ⟶ y), c f (𝟙 y) = 0 ∧ c (𝟙 x) f = 0)
  (hswap : ∀ (n : ℕ) (a b : Fin (n + 1)), ω n a b = -ω n b a)
  (hself : ∀ (n : ℕ) (a : Fin (n + 1)), ω n a a = 0)
  (hsum : ∀ (n : ℕ) (b : Fin (n + 1)), ∑ a, ω n a b = 0)
  (hmap : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a b : Fin (n + 1)), P.map θ.op (ω n a b) =
    ∑ a' ∈ Finset.univ.filter (fun i => θ.toOrderHom i = a),
      ∑ b' ∈ Finset.univ.filter (fun i => θ.toOrderHom i = b), ω m a' b')

include hswap hself in
omit hc hn hsum hmap in
/-- A sum over the increasing pairs of a difference of swapped terms is the sum over all. -/
theorem sum_vertexPairs_sub_swap {V : Type u} [AddCommGroup V] [Module k V] (n : ℕ)
    (g : Fin (n + 1) → V) :
    ∑ p ∈ vertexPairs n, (g p.1 ⊗ₜ[k] ω n p.1 p.2 - g p.2 ⊗ₜ[k] ω n p.1 p.2) =
      ∑ a, ∑ b, g a ⊗ₜ[k] ω n a b := by
  rw [← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2), Finset.sum_sub_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Eq.symm ?_)
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => ¬p.1 < p.2)
    (fun p => p.2 < p.1)]
  refine Eq.trans (congrArg (_ + ·) (Finset.sum_eq_zero fun p hp => ?_)) ((add_zero _).trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
    rw [le_antisymm hp.2 hp.1, hself, TensorProduct.tmul_zero]
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl) fun p _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    exact ⟨hp.not_gt, hp⟩
  · simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hswap n p.1 p.2, TensorProduct.tmul_neg]

include hc hn hswap hself hsum hmap in
/-- The values of the section are compatible with the operators. -/
theorem classValue_compat {m n : ℕ} (A : ComposableArrows (SheetsOf J) n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    transfer (P.obj (op ⦋m⦌))
        ((sheetsIncl J).map (A.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m))))))
        (classValue c ω ((nerve _).map θ.op A)) =
      LinearMap.lTensor _ (P.map θ.op).hom (classValue c ω A) := by
  let e (i : Fin (m + 1)) : Fin (n + 1) := θ.toOrderHom i
  let Z (i j l : Fin (n + 1)) := chainValue c A i j l
  let g (a : Fin (m + 1)) := Z 0 (e 0) (e a)
  have hl : transfer (P.obj (op ⦋m⦌))
        ((sheetsIncl J).map (A.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m))))))
        (classValue c ω ((nerve _).map θ.op A)) =
      ∑ p ∈ vertexPairs m, Z (e 0) (e p.1) (e p.2) ⊗ₜ[k] ω m p.1 p.2 := by
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun p hp => ?_)
    refine (transfer_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[k] ω m p.1 p.2) ?_)
    exact map_chainValue c A θ (Fin.zero_le _) (Finset.mem_filter.1 hp).2.le
  have hz : ∀ p ∈ vertexPairs m, e p.1 = e p.2 → Z 0 (e p.1) (e p.2) = 0 := fun p _ h => by
    simp only [Z, h]
    exact chainValue_self c (fun _ _ f => (hn f).1) A _ _
  have hr : LinearMap.lTensor _ (P.map θ.op).hom (classValue c ω A) =
      ∑ p ∈ vertexPairs m, Z 0 (e p.1) (e p.2) ⊗ₜ[k] ω m p.1 p.2 := by
    rw [← Finset.sum_filter_of_ne (p := fun p => e p.1 < e p.2) fun p hp h => lt_of_le_of_ne
      (θ.toOrderHom.monotone (Finset.mem_filter.1 hp).2.le) fun h' => h (by
        rw [hz p hp h', TensorProduct.zero_tmul])]
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := Prod.map e e) (t := vertexPairs n)
      (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩) _)
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun q hq => ?_)
    refine (LinearMap.lTensor_tmul _ _ _ _).trans ?_
    rw [show (P.map θ.op).hom (ω n q.1 q.2) = _ from hmap θ q.1 q.2, ← Finset.sum_product',
      TensorProduct.tmul_sum]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · have hq' := (Finset.mem_filter.1 hq).2
      ext p
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h₁, h₂⟩
        have hlt : e p.1 < e p.2 := by
          simp only [e, h₁, h₂]
          exact hq'
        exact ⟨⟨lt_of_not_ge fun h => hlt.not_ge (θ.toOrderHom.monotone h), hlt⟩,
          Prod.ext h₁ h₂⟩
      · rintro ⟨-, h⟩
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · simp only [Finset.mem_filter] at hp
      rw [← hp.2]
      rfl
  have hg : ∑ p ∈ vertexPairs m, (g p.1 ⊗ₜ[k] ω m p.1 p.2 - g p.2 ⊗ₜ[k] ω m p.1 p.2) = 0 := by
    refine (sum_vertexPairs_sub_swap ω hswap hself m g).trans
      (Finset.sum_eq_zero fun a _ => ?_)
    rw [← TensorProduct.tmul_sum, Finset.sum_congr rfl fun b _ => hswap m a b,
      Finset.sum_neg_distrib, hsum, neg_zero, TensorProduct.tmul_zero]
  rw [hl, hr, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [show Z (e 0) (e p.1) (e p.2) = g p.1 - g p.2 + Z 0 (e p.1) (e p.2) from
    chainValue_eq c hc A (Fin.zero_le _) (θ.toOrderHom.monotone (Fin.zero_le _))
      (θ.toOrderHom.monotone (Finset.mem_filter.1 hp).2.le),
    TensorProduct.add_tmul, TensorProduct.sub_tmul, add_sub_cancel_right]

/-- **The section of a cocycle.** -/
def classFamily :
    Family (𝟙 (nerve (SheetsOf J))) (sheetsIncl J ⋙ coefficientGroup P ⋙ underlyingSSet) where
  val _ A := classValue c ω A
  compat {n m} θ A := by
    refine Eq.trans ?_ (classValue_compat c ω hc hn hswap hself hsum hmap A θ)
    exact congrArg (fun f => transfer (P.obj (op m)) ((sheetsIncl J).map f)
      (classValue c ω ((nerve _).map θ.op A))) (Category.id_comp _)

variable (J P) in
/-- The zero section. -/
def zeroFamily :
    Family (𝟙 (nerve (SheetsOf J))) (sheetsIncl J ⋙ coefficientGroup P ⋙ underlyingSSet) where
  val _ _ := (0 : _ ⊗[k] _)
  compat _ _ := (map_zero (transfer _ _)).trans (map_zero (LinearMap.lTensor _ _)).symm

variable (Λ : (P.obj (op ⦋2⦌) : Type (u + 1)) →ₗ[k] k)

/-- The functional on the two-simplices of the coefficients at a point with a sheet. -/
abbrev faceFunctional (z : SheetsOf J)
    (x : ((sheetsIncl J ⋙ coefficientGroup P ⋙ underlyingSSet).obj z) _⦋2⦌) :
    (sheetsGroups J).obj z :=
  TensorProduct.rid k ((sheetsIncl J).obj z).alg (LinearMap.lTensor _ Λ
    (x : ((sheetsIncl J).obj z).alg ⊗[k] (P.obj (op ⦋2⦌) : Type (u + 1))))

include hn in
/-- The value of the section of a cocycle is the cocycle. -/
theorem sectionValue_classFamily (hω : Λ (ω 2 1 2) = 1) {x y z : SheetsOf J} (f : x ⟶ y)
    (g : y ⟶ z) :
    sectionValue (faceFunctional Λ) (classFamily c ω hc hn hswap hself hsum hmap) f g = c f g := by
  let A := ComposableArrows.mk₂ f g
  have h0 : ∀ l, chainValue c A 0 0 l = 0 := fun l => by
    rw [chainValue_of_le c A le_rfl (Fin.zero_le l)]
    have e : A.map (homOfLE (le_refl (0 : Fin 3))) = 𝟙 _ :=
      (congrArg A.map (Subsingleton.elim _ _)).trans (A.map_id 0)
    rw [e, (hn _).2, map_zero]
  have h12 : chainValue c A 0 1 2 = c f g := by
    rw [chainValue_of_le c A (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)]
    have e : A.map (homOfLE (Fin.le_last (2 : Fin 3))) = 𝟙 _ :=
      (congrArg A.map (Subsingleton.elim _ _)).trans (A.map_id _)
    rw [e]
    exact ConcreteCategory.congr_hom ((sheetsGroups J).map_id _) _
  change TensorProduct.rid k _ (LinearMap.lTensor _ Λ (classValue c ω A)) = c f g
  rw [classValue, show vertexPairs 2 = {(0, 1), (0, 2), (1, 2)} by decide, map_sum, map_sum,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, h0, h0, h12, hω]
  simp only [TensorProduct.zero_tmul, map_zero, zero_add]
  exact (TensorProduct.rid_tmul _ _).trans (one_smul k _)

/-- The value of the zero section is zero. -/
theorem sectionValue_zeroFamily {x y z : SheetsOf J} (f : x ⟶ y) (g : y ⟶ z) :
    sectionValue (faceFunctional Λ) (zeroFamily J P) f g = 0 := by
  change TensorProduct.rid k _ (LinearMap.lTensor _ Λ 0) = 0
  rw [map_zero, map_zero]

include hn in
/-- **A cocycle whose section is in the component of zero is a coboundary.** -/
theorem exists_coboundary_of_π₀_classFamily_eq (hω : Λ (ω 2 1 2) = 1)
    (hΛ : ∀ x : (P.obj (op ⦋3⦌) : Type (u + 1)),
      Λ (P.δ 0 x) - Λ (P.δ 1 x) + Λ (P.δ 2 x) - Λ (P.δ 3 x) = 0)
    (h : SSet.π₀.mk (sectionVertex (zeroFamily J P)) =
      SSet.π₀.mk (sectionVertex (classFamily c ω hc hn hswap hself hsum hmap))) :
    ∃ t : ∀ ⦃x y : SheetsOf J⦄, (x ⟶ y) → (sheetsGroups J).obj y,
      ∀ ⦃x y z : SheetsOf J⦄ (f : x ⟶ y) (g : y ⟶ z),
        c f g = (sheetsGroups J).map g (t f) - t (f ≫ g) + t g := by
  have := (Monadicity.leftFibrations_proj (sheetsIncl J ⋙ coefficientGroup P ⋙ underlyingSSet)
    fun z => DerivedGeometry.kanComplex_simplicialAddCommGrp _).kanComplex_mapOver
      (𝟙 (nerve (SheetsOf J)))
  refine (exists_coboundary_of_π₀_eq (faceFunctional Λ) ?_ ?_ _ _ h).imp fun t ht x y z f g => ?_
  rotate_left 2
  · rw [← ht f g, sectionValue_classFamily c ω hc hn hswap hself hsum hmap Λ hω,
      sectionValue_zeroFamily, sub_zero]
  · intro i j f
    refine fun (x : ((sheetsIncl J).obj i).alg ⊗[k] (P.obj (op ⦋2⦌) : Type (u + 1))) => ?_
    change TensorProduct.rid k _ (LinearMap.lTensor _ Λ (transfer _ _ x)) =
      ((sheetsIncl J).map f).toAlgHom (TensorProduct.rid k _ (LinearMap.lTensor _ Λ x))
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a r => simp
  · intro i
    refine fun (x : ((sheetsIncl J).obj i).alg ⊗[k] (P.obj (op ⦋3⦌) : Type (u + 1))) => ?_
    change TensorProduct.rid k _ (LinearMap.lTensor _ Λ (LinearMap.lTensor _ _ x)) -
        TensorProduct.rid k _ (LinearMap.lTensor _ Λ (LinearMap.lTensor _ _ x)) +
        TensorProduct.rid k _ (LinearMap.lTensor _ Λ (LinearMap.lTensor _ _ x)) -
        TensorProduct.rid k _ (LinearMap.lTensor _ Λ (LinearMap.lTensor _ _ x)) = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add] at ha hb ⊢
      rw [← add_zero (0 : ((sheetsIncl J).obj i).alg)]
      conv_rhs => arg 1; rw [← ha]
      conv_rhs => arg 2; rw [← hb]
      abel
    | tmul a v =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← sub_smul, ← add_smul]
      exact (congrArg (· • a) (hΛ v)).trans (zero_smul k a)

end LanglandsStatement.FormalLine

end
