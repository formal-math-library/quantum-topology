import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.RelatedAction

/-!
# Direct sums of 1-morphisms of the Drinfeld centre

Cells that a jointly epimorphic finite family of compatible 2-morphisms relates to natural and
monoidal cells are natural and monoidal.  So finite families of 1-morphisms of the Drinfeld centre of
a linear monoidal bicategory have direct sums.

## Main results

* `FurtherProofs.EmergentFermions.cellNatural_of_cover`,
  `FurtherProofs.EmergentFermions.cellMonoidal_of_cover`: the transport.
* `FurtherProofs.EmergentFermions.exists_centralSum`: direct sums.
-/

universe w v u w₀

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {k : Type w₀} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

section Whisker

variable [LocallyLinear k M] {ι : Type*} (s : Finset ι)

include k in
/-- Whiskering on the left respects sums. -/
theorem whiskerLeft_sum {a b c : M} (f : a ⟶ b) {g h : b ⟶ c} (η : ι → (g ⟶ h)) :
    f ◁ (∑ i ∈ s, η i) = ∑ i ∈ s, f ◁ η i :=
  map_sum (AddMonoidHom.mk' (fun t : g ⟶ h => f ◁ t)
    fun _ _ => LocallyLinear.whiskerLeft_add (k := k) _ _ _) _ _

include k in
/-- Whiskering on the right respects sums. -/
theorem sum_whiskerRight {a b c : M} {f g : a ⟶ b} (η : ι → (f ⟶ g)) (h : b ⟶ c) :
    (∑ i ∈ s, η i) ▷ h = ∑ i ∈ s, η i ▷ h :=
  map_sum (AddMonoidHom.mk' (fun t : f ⟶ g => t ▷ h)
    fun _ _ => LocallyLinear.add_whiskerRight (k := k) _ _ _) _ _

include k in
/-- The modification law respects sums. -/
theorem squareComm_sum {a b a' b' : M} {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {σ : ι → (x ⟶ y)} {σ' : ι → (x' ⟶ y')}
    (h : ∀ i, SquareComm n m (σ i) (σ' i)) :
    SquareComm n m (∑ i ∈ s, σ i) (∑ i ∈ s, σ' i) := by
  unfold SquareComm at *
  rw [whiskerLeft_sum (k := k), sum_whiskerRight (k := k), Preadditive.sum_comp,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => h i

include k in
/-- The modification law holds along legs that are covered by legs along which it holds. -/
theorem squareComm_of_cover {p q p' q' : M} {u : ι → (p ⟶ p')} {v : ι → (q ⟶ q')}
    {u' : p ⟶ p'} {v' : q ⟶ q'} {x y : p ⟶ q} {x' y' : p' ⟶ q'}
    {n : ∀ i, u i ≫ x' ≅ x ≫ v i} {m : ∀ i, u i ≫ y' ≅ y ≫ v i} {n' : u' ≫ x' ≅ x ≫ v'}
    {m' : u' ≫ y' ≅ y ≫ v'} {r : ∀ i, u i ⟶ u'} {t : ∀ i, v i ⟶ v'} {j : ∀ i, u' ⟶ u i}
    (hj : ∑ i ∈ s, j i ≫ r i = 𝟙 u') (hn : ∀ i, LegsComm (n i) n' (r i) (t i))
    (hm : ∀ i, LegsComm (m i) m' (r i) (t i)) {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (hσ : ∀ i, SquareComm (n i) (m i) σ σ') : SquareComm n' m' σ σ' := by
  unfold SquareComm LegsComm at *
  have e (i) : r i ▷ x' ≫ u' ◁ σ' ≫ m'.hom = r i ▷ x' ≫ n'.hom ≫ σ ▷ v' := by
    rw [← whisker_exchange_assoc, hm, reassoc_of% hn i, reassoc_of% hσ i, whisker_exchange]
  have h (f : u' ≫ x' ⟶ y ≫ v') : f = ∑ i ∈ s, j i ▷ x' ≫ r i ▷ x' ≫ f := by
    simp_rw [← comp_whiskerRight_assoc]
    rw [← Preadditive.sum_comp, ← sum_whiskerRight (k := k), hj, id_whiskerRight,
      Category.id_comp]
  rw [h (u' ◁ σ' ≫ m'.hom), h (n'.hom ≫ σ ▷ v')]
  exact Finset.sum_congr rfl fun i _ => congrArg (j i ▷ x' ≫ ·) (e i)

end Whisker

variable {C : MonoidalBicategory M} (hC : C.IsLinear k) {a a' : M}

include hC in
/-- Tensoring on the left respects sums of 2-morphisms. -/
theorem tensorHom₂_sum {ι : Type*} (s : Finset ι) {b b' : M} {f g : a ⟶ a'} {f' g' : b ⟶ b'}
    (η : ι → (f ⟶ g)) (θ : f' ⟶ g') :
    C.tensorHom₂ (∑ i ∈ s, η i) θ = ∑ i ∈ s, C.tensorHom₂ (η i) θ :=
  map_sum (AddMonoidHom.mk' (fun t : f ⟶ g => C.tensorHom₂ t θ)
    fun x y => by simpa using hC.map₂_add_smul_left x y θ 1) _ _

include hC in
/-- Tensoring with an identity on the right respects sums of 2-morphisms. -/
theorem rightMap₂_sum {ι : Type*} (s : Finset ι) {f g : a ⟶ a'} (η : ι → (f ⟶ g)) (x : M) :
    rightMap₂ (S := C.toTensorAssociator) (∑ i ∈ s, η i) x = ∑ i ∈ s, rightMap₂ (η i) x :=
  tensorHom₂_sum hC s η (𝟙 (𝟙 x))

omit [∀ a b : M, Preadditive (a ⟶ b)] in
/-- Compatible 2-morphisms commute with the cells at a tensor product. -/
theorem legsComm_cellAtTensor_of_compatible {S : TensorAssociator M} {h : BraidFamily S a}
    {h' : BraidFamily S a'} {f f' : a ⟶ a'} {γ : CellOver S h h' f} {γ' : CellOver S h h' f'}
    {r : f ⟶ f'} (hc : CellCompatible γ γ' r) (x y : M) :
    LegsComm (cellAtTensor γ x y) (cellAtTensor γ' x y)
      (S.tensor.map₂ (r ×ₘ S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y))))
      (S.tensor.map₂ (S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) ×ₘ r)) := by
  have e : S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) = 𝟙 (S.tensorHom (𝟙 x) (𝟙 y)) :=
    S.tensor.map₂_id _
  convert (((LegsComm.inv (S.tensorHomIso (Iso.refl _) (S.tensorIdIso x y).symm)
    (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl _))
    (legsComm_cellAtTensor γ x y)).comp (hc (S.tensorObj x y))).comp
    (legsComm_cellAtTensor γ' x y)) using 1
  · show _ = (S.tensor.map₂ (𝟙 f ×ₘ (S.tensorIdIso x y).hom) ≫
      S.tensor.map₂ (r ×ₘ 𝟙 (𝟙 (S.tensorObj x y)))) ≫
        (S.tensorHomIso (Iso.refl f') (S.tensorIdIso x y).symm).hom
    rw [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp,
      ← PrelaxFunctor.map₂_comp]
    exact congrArg S.tensor.map₂ (Prod.ext (by simp) (by simp [e]))
  · show _ = (S.tensor.map₂ ((S.tensorIdIso x y).hom ×ₘ 𝟙 f) ≫
      S.tensor.map₂ (𝟙 (𝟙 (S.tensorObj x y)) ×ₘ r)) ≫
        (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f')).hom
    rw [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp,
      ← PrelaxFunctor.map₂_comp]
    exact congrArg S.tensor.map₂ (Prod.ext (by simp [e]) (by simp))

section Cover

variable {h : BraidFamily C.toTensorAssociator a}
  {h' : BraidFamily C.toTensorAssociator a'} {n : FamilySquares C.toTensorAssociator h}
  {n' : FamilySquares C.toTensorAssociator h'} {ι : Type*} {s : Finset ι} {f : ι → (a ⟶ a')}
  {f' : a ⟶ a'} {γ : ∀ i, CellOver C.toTensorAssociator h h' (f i)}
  {γ' : CellOver C.toTensorAssociator h h' f'} {r : ∀ i, f i ⟶ f'} {j : ∀ i, f' ⟶ f i}
  (hj : ∑ i ∈ s, j i ≫ r i = 𝟙 f') (hr : ∀ i, CellCompatible (γ i) γ' (r i))

include hC hj hr

/-- The cells over a covered 1-morphism. -/
theorem cell_eq_sum (x : M) : (γ' x).hom =
    ∑ i ∈ s, rightMap₂ (j i) x ▷ h' x ≫ (γ i x).hom ≫ h x ◁ leftMap₂ x (r i) := by
  have := hC.toLocallyLinear
  have e (i) : rightMap₂ (j i) x ▷ h' x ≫ (γ i x).hom ≫ h x ◁ leftMap₂ x (r i) =
      rightMap₂ (j i ≫ r i) x ▷ h' x ≫ (γ' x).hom := by
    rw [← hr i x, rightMap₂_comp, comp_whiskerRight, Category.assoc]
  simp_rw [e]
  rw [← Preadditive.sum_comp, ← sum_whiskerRight (k := k), ← rightMap₂_sum hC, hj, rightMap₂_id,
    id_whiskerRight, Category.id_comp]

/-- The cells over a covered 1-morphism are natural when the covering ones are. -/
theorem cellNatural_of_cover (hγ : ∀ i, CellNatural n n' (γ i)) : CellNatural n n' γ' := by
  have := hC.toLocallyLinear
  intro x x' g
  show SquareComm (pasteNat (C.tensorInterchange f' g).symm (n' g))
    (pasteNat (n g) (C.tensorInterchange g f')) (γ' x).hom (γ' x').hom
  rw [cell_eq_sum hC hj hr x, cell_eq_sum hC hj hr x']
  refine squareComm_sum (k := k) s fun i => ?_
  have h₁ : SquareComm (pasteNat (C.tensorInterchange (f i) g).symm (n' g))
      (pasteNat (n g) (C.tensorInterchange g (f i))) (γ i x).hom (γ i x').hom := hγ i g
  exact ((tensorInterchange_squareComm g (j i)).whiskerRight (n' g)).comp
    (h₁.comp ((tensorInterchange_squareComm' g (r i)).whiskerLeft (n g)))

/-- The cells over a covered 1-morphism are monoidal when the covering ones are. -/
theorem cellMonoidal_of_cover {R : ∀ x y, MonoidalityCell C.toTensorAssociator h x y}
    {R' : ∀ x y, MonoidalityCell C.toTensorAssociator h' x y}
    (hγ : ∀ i, CellMonoidal R R' (γ i)) : CellMonoidal R R' γ' := by
  have := hC.toLocallyLinear
  intro x y
  refine squareComm_of_cover (k := k) s
    (j := fun i => C.tensorHom₂ (C.tensorHom₂ (j i) (𝟙 (𝟙 x))) (𝟙 (𝟙 y))) ?_
    (fun i => (C.assocNat_legsComm (r i) (𝟙 _) (𝟙 _)).pasteNat
      ((legsComm_cellAtTensor_of_compatible (hr i) x y).pasteNat
        (C.assocNat_legsComm (𝟙 _) (𝟙 _) (r i))))
    (fun i => LegsComm.pasteNat (C.tensorNat_legs (hr i x) (LegsComm.idNat (𝟙 (𝟙 y))))
      (LegsComm.pasteNat (C.assocNat_legsComm (𝟙 _) (r i) (𝟙 _))
        (C.tensorNat_legs (LegsComm.idNat (𝟙 (𝟙 x))) (hr i y))))
    (fun i => hγ i x y)
  have e (i) : C.tensorHom₂ (C.tensorHom₂ (j i) (𝟙 (𝟙 x))) (𝟙 (𝟙 y)) ≫
      C.tensorHom₂ (C.tensorHom₂ (r i) (𝟙 (𝟙 x))) (𝟙 (𝟙 y)) =
        C.tensorHom₂ (rightMap₂ (j i ≫ r i) x) (𝟙 (𝟙 y)) := by
    rw [rightMap₂_comp]
    exact (PrelaxFunctor.map₂_comp _ _ _).symm.trans
      (congrArg C.tensor.map₂ (Prod.ext rfl (Category.comp_id _)))
  refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
  rw [← tensorHom₂_sum hC, ← rightMap₂_sum hC, hj, rightMap₂_id]
  exact C.tensor.map₂_id _

end Cover

section Sum

variable {A B : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A] [Category* B]
  [Preadditive B] (P Q : A ⥤ B) [P.Additive] [Q.Additive] {ι : Type} [Finite ι] {f : ι → A}

/-- Isomorphisms between the values of two additive functors at the summands of a direct sum, as an
isomorphism between their values at the sum. -/
def sumIso (e : ∀ i, P.obj (f i) ≅ Q.obj (f i)) : P.obj (⨁ f) ≅ Q.obj (⨁ f) :=
  P.mapBiproduct f ≪≫ biproduct.mapIso e ≪≫ (Q.mapBiproduct f).symm

/-- The isomorphism at a sum commutes with the inclusions. -/
theorem map_ι_sumIso (e : ∀ i, P.obj (f i) ≅ Q.obj (f i)) (i : ι) :
    P.map (biproduct.ι f i) ≫ (sumIso P Q e).hom = (e i).hom ≫ Q.map (biproduct.ι f i) := by
  have h : P.map (biproduct.ι f i) ≫ (P.mapBiproduct f).hom = biproduct.ι (P.obj ∘ f) i := by
    rw [← Iso.eq_comp_inv, Functor.mapBiproduct_inv, biproduct.ι_desc]
  rw [sumIso, Iso.trans_hom, Iso.trans_hom, reassoc_of% h, biproduct.mapIso_hom, Iso.symm_hom,
    Functor.mapBiproduct_inv]
  erw [biproduct.ι_map_assoc, biproduct.ι_desc]

/-- The isomorphism at a sum commutes with the projections. -/
theorem sumIso_map_π (e : ∀ i, P.obj (f i) ≅ Q.obj (f i)) (i : ι) :
    (sumIso P Q e).hom ≫ Q.map (biproduct.π f i) = P.map (biproduct.π f i) ≫ (e i).hom := by
  have h : (Q.mapBiproduct f).inv ≫ Q.map (biproduct.π f i) = biproduct.π (Q.obj ∘ f) i := by
    rw [Iso.inv_comp_eq, Functor.mapBiproduct_hom]
    exact (biproduct.lift_π (f := Q.obj ∘ f) (fun j => Q.map (biproduct.π f j)) i).symm
  rw [sumIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Iso.symm_hom, h,
    biproduct.mapIso_hom, Functor.mapBiproduct_hom]
  erw [biproduct.map_π, biproduct.lift_π_assoc]

end Sum

section Central

variable {h : TwoHalfBraiding C a} {h' : TwoHalfBraiding C a'} [HasFiniteBiproducts (a ⟶ a')]
  {ι : Type} [Fintype ι] (F : ι → TwoHalfBraiding.Hom h h')

include hC in
/-- **The direct sum of a finite family of 1-morphisms of the Drinfeld centre.** -/
theorem exists_centralSum : ∃ (S : TwoHalfBraiding.Hom h h') (i : ∀ j, F j ⟶ S)
    (p : ∀ j, S ⟶ F j), (∀ j, i j ≫ p j = 𝟙 (F j)) ∧ (∀ j l, j ≠ l → (i j).1 ≫ (p l).1 = 0) ∧
      ∑ j, (p j).1 ≫ (i j).1 = 𝟙 S.hom := by
  classical
  have := hC.toLocallyLinear
  let f := fun j => (F j).hom
  let P (x : M) : (a ⟶ a') ⥤ (C.tensorObj a x ⟶ C.tensorObj x a') :=
    (tensorRightBy C.toTensorAssociator x).mapFunctor a a' ⋙ postcomp _ (h'.app x)
  let Q (x : M) : (a ⟶ a') ⥤ (C.tensorObj a x ⟶ C.tensorObj x a') :=
    (tensorLeftBy C.toTensorAssociator x).mapFunctor a a' ⋙ precomp _ (h.app x)
  have hP (x) : (P x).Additive := ⟨fun {_ _ η θ} => by
    have e := hC.map₂_add_smul_left η θ (𝟙 (𝟙 x)) 1
    rw [one_smul, one_smul] at e
    exact (congrArg (· ▷ h'.app x) e).trans (LocallyLinear.add_whiskerRight (k := k) _ _ _)⟩
  have hQ (x) : (Q x).Additive := ⟨fun {_ _ η θ} => by
    have e := hC.map₂_add_smul_right (𝟙 (𝟙 x)) η θ 1
    rw [one_smul, one_smul] at e
    exact (congrArg (h.app x ◁ ·) e).trans (LocallyLinear.whiskerLeft_add (k := k) _ _ _)⟩
  let σ : CellOver C.toTensorAssociator h.app h'.app (⨁ f) :=
    fun x => sumIso (P x) (Q x) fun j => (F j).cell x
  have hi (j) : CellCompatible (F j).cell σ (biproduct.ι f j) := fun x =>
    map_ι_sumIso (P x) (Q x) (fun j => (F j).cell x) j
  have hp (j) : CellCompatible σ (F j).cell (biproduct.π f j) := fun x =>
    (sumIso_map_π (P x) (Q x) (fun j => (F j).cell x) j).symm
  refine ⟨⟨⨁ f, σ, cellNatural_of_cover hC (s := Finset.univ) (biproduct.total (f := f)) hi
      fun j => (F j).natural, cellMonoidal_of_cover hC (s := Finset.univ)
      (biproduct.total (f := f)) hi fun j => (F j).monoidal⟩,
    fun j => ⟨biproduct.ι f j, hi j⟩, fun j => ⟨biproduct.π f j, hp j⟩,
    fun j => Subtype.ext (biproduct.ι_π_self f j), fun j l hjl => biproduct.ι_π_ne f hjl,
    biproduct.total⟩

end Central

end FurtherProofs.EmergentFermions

end
