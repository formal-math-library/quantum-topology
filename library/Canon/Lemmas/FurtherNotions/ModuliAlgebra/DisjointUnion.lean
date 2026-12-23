import Canon.Lemmas.FurtherNotions.ModuliAlgebra.BraidedProduct
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.EntryBasis
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.HandleMap
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.LoopOperator
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.MatrixExchange
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepAbelian

/-!
# The moduli algebra of a surface that is glued from two

The surface of genus `g + h` with one disk removed is glued from those of genus `g` and `h` along
a disk.  Its moduli algebra is the braided tensor product of the two moduli algebras.

## Main results

* `FurtherNotions.ModuliAlgebra.exchanges_repMap`: the algebras of earlier and of later handles
  exchange by the braiding.
* `FurtherNotions.ModuliAlgebra.bijective_productMap`: the product of the two algebras is everything.
* `FurtherNotions.ModuliAlgebra.exists_iso_tensor`: the isomorphism of algebras.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ModuliGenerators (positiveLoops)
open ShortProofs.CharacterVariety.Model ShortProofs.CharacterVariety.Vacuum
open FurtherTheory.CharacterVariety
open scoped MonObj

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g n : ℕ}

/-- A map of handles carries the entries of the matrix of a loop to those of the matrix of its
image. -/
theorem loopLeg_comp_repMap {f : Fin g → Fin n} {φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D n}
    (hφ : IsHandleMap f φ) (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    loopLeg D l (ofFree V) ≫ repMap hφ = loopLeg D (mapLoop f l) (ofFree V) := by
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun ξ v => ?_))
  refine (congrArg (repLinear φ) (loopLeg_ofFree_tmul D l V ξ v)).trans ?_
  refine ((repLinear_toRep φ _).trans
    (congrArg (toRep D n) (map_coef_loopMatrix hφ l V v ξ))).trans ?_
  exact (loopLeg_ofFree_tmul D (mapLoop f l) V ξ v).symm

section Span

variable (P : ∀ A : LocallyFiniteLusztigRep G ℂ q, (A ⟶ moduliObject D g) → Prop)
  (h1 : P _ η[moduliObject D g])
  (hmul : ∀ A B a b, P A a → P B b → P (A ⊗ B) ((a ⊗ₘ b) ≫ μ[moduliObject D g]))
  (hl : ∀ l ∈ positiveLoops g, ∀ V, P _ (loopLeg D l (ofFree V)))

include h1 hmul hl

/-- The moduli algebra is spanned by the images of the products of the entries of its loops. -/
theorem span_eq_top : Submodule.span ℂ {x : moduliAlgebra D g | ∃ A a, P A a ∧
    ∃ t, a.hom.1 t = toRep D g x} = ⊤ := by
  let S := Submodule.span ℂ {x : moduliAlgebra D g | ∃ A a, P A a ∧ ∃ t, a.hom.1 t = toRep D g x}
  have hone : (1 : moduliAlgebra D g) ∈ S :=
    Submodule.subset_span ⟨_, _, h1, (1 : ℂ), one_smul ℂ (toRep D g 1)⟩
  have hS : S * S ≤ S := Submodule.mul_le.2 fun x hx y hy => by
    induction hx using Submodule.span_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
      | mem y hy =>
        obtain ⟨A, a, ha, s, hs⟩ := hx
        obtain ⟨B, b, hb, t, ht⟩ := hy
        refine Submodule.subset_span ⟨A ⊗ B, _, hmul A B a b ha hb, s ⊗ₜ[ℂ] t, ?_⟩
        refine Eq.trans ?_ (repMul_tmul D g x y)
        rw [← hs, ← ht]
        rfl
  have hle : ∀ L : List (Submodule ℂ (moduliAlgebra D g)), (∀ N ∈ L, N ≤ S) → L.prod ≤ S := by
    intro L hL
    induction L with
    | nil => exact Submodule.one_le.2 hone
    | cons N L ih =>
      rw [List.prod_cons]
      exact (mul_le_mul' (hL N List.mem_cons_self)
        (ih fun N h => hL N (List.mem_cons_of_mem _ h))).trans hS
  refine top_le_iff.1 (prod_loopEntries_eq_top.ge.trans (hle _ fun N hN => ?_))
  obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hN
  refine iSup_le fun V => ?_
  have : Module.Finite ℂ V.obj.V := V.property.1
  exact entrySpan_le_of_coef fun v ξ =>
    Submodule.subset_span ⟨_, _, hl _ (orderedLoop_mem_positiveLoops p) V, ξ ⊗ₜ[ℂ] v,
      loopLeg_ofFree_tmul D _ V ξ v⟩

/-- Maps out of a product with the moduli algebra are known on the products of the entries. -/
theorem hom_ext_right {B Z : LocallyFiniteLusztigRep G ℂ q} {k k' : B ⊗ moduliObject D g ⟶ Z}
    (h : ∀ A a, P A a → B ◁ a ≫ k = B ◁ a ≫ k') : k = k' := by
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun y x => ?_))
  obtain ⟨x, rfl⟩ := (toRep D g).surjective x
  let K : B.obj.V ⊗[ℂ] (moduliRep D g).V →ₗ[ℂ] Z.obj.V := k.hom.1
  let K' : B.obj.V ⊗[ℂ] (moduliRep D g).V →ₗ[ℂ] Z.obj.V := k'.hom.1
  have hx := (span_eq_top P h1 hmul hl).ge (Submodule.mem_top (x := x))
  change K (y ⊗ₜ[ℂ] toRep D g x) = K' (y ⊗ₜ[ℂ] toRep D g x)
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ hx hx' => simp only [map_add, TensorProduct.tmul_add, hx, hx']
  | smul c x _ hx => simp only [map_smul, TensorProduct.tmul_smul, hx]
  | mem x hx =>
    obtain ⟨A, a, ha, t, ht⟩ := hx
    rw [← ht]
    exact congrArg (fun f => f.hom.1 (y ⊗ₜ[ℂ] t)) (h A a ha)

/-- Maps out of a product with the moduli algebra are known on the products of the entries. -/
theorem hom_ext_left {B Z : LocallyFiniteLusztigRep G ℂ q} {k k' : moduliObject D g ⊗ B ⟶ Z}
    (h : ∀ A a, P A a → a ▷ B ≫ k = a ▷ B ≫ k') : k = k' := by
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun x y => ?_))
  obtain ⟨x, rfl⟩ := (toRep D g).surjective x
  let K : (moduliRep D g).V ⊗[ℂ] B.obj.V →ₗ[ℂ] Z.obj.V := k.hom.1
  let K' : (moduliRep D g).V ⊗[ℂ] B.obj.V →ₗ[ℂ] Z.obj.V := k'.hom.1
  have hx := (span_eq_top P h1 hmul hl).ge (Submodule.mem_top (x := x))
  change K (toRep D g x ⊗ₜ[ℂ] y) = K' (toRep D g x ⊗ₜ[ℂ] y)
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
  | smul c x _ hx => simp only [map_smul, ← TensorProduct.smul_tmul', hx]
  | mem x hx =>
    obtain ⟨A, a, ha, t, ht⟩ := hx
    rw [← ht]
    exact congrArg (fun f => f.hom.1 (t ⊗ₜ[ℂ] y)) (h A a ha)

end Span

section Exchange

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] (hβ : IsRBraiding D)

include hβ

/-- The entries of a loop of a later handle and those of one of an earlier handle exchange. -/
theorem exchanges_loopLeg {l m : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (hm : m ∈ positiveLoops g) (h : l.handle < m.handle) (U V : FreeLusztigRep G ℂ q) :
    Exchanges (loopLeg D m (ofFree U)) (loopLeg D l (ofFree V)) := by
  refine eq_of_whiskerRight_mul ?_
  have e := braiding_exchange_of_commute (mulOperator_exchange D hβ hl hm h U V)
  simpa only [comp_whiskerRight, Category.assoc, MonObj.mul_assoc] using e

variable {h : ℕ} {f : Fin g → Fin n} {k : Fin h → Fin n} (hfk : ∀ i j, f i < k j)
  {φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D n} {ψ : moduliAlgebra D h →ₐ[ℂ] moduliAlgebra D n}
  (hφ : IsHandleMap f φ) (hψ : IsHandleMap k ψ)

include hfk in
/-- The moduli algebras of earlier and of later handles exchange by the braiding. -/
theorem exchanges_repMap : Exchanges (repMap hψ) (repMap hφ) := by
  have hone : ∀ {g : ℕ} {f : Fin g → Fin n} {φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D n}
      (hφ : IsHandleMap f φ), η[moduliObject D g] ≫ repMap hφ = η := fun hφ =>
    IsMonHom.one_hom (repMap hφ)
  have hmul : ∀ {g : ℕ} {f : Fin g → Fin n} {φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D n}
      (hφ : IsHandleMap f φ) {A B : LocallyFiniteLusztigRep G ℂ q}
      (a : A ⟶ moduliObject D g) (b : B ⟶ moduliObject D g), ((a ⊗ₘ b) ≫ μ) ≫ repMap hφ =
        ((a ≫ repMap hφ) ⊗ₘ (b ≫ repMap hφ)) ≫ μ := fun hφ A B a b => by
    rw [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]
  have hr : ∀ m ∈ positiveLoops h, ∀ U,
      Exchanges (loopLeg D (mapLoop k m) (ofFree U)) (repMap hφ) := by
    intro m hm U
    refine hom_ext_right (fun A a => Exchanges (loopLeg D (mapLoop k m) (ofFree U)) (a ≫ repMap hφ))
      (by rw [hone]; exact Exchanges.one_right _)
      (fun A B a b ha hb => by rw [hmul]; exact ha.mul_right hb)
      (fun l hl V => by
        rw [loopLeg_comp_repMap]
        exact exchanges_loopLeg hβ (mapLoop_mem_positiveLoops f hl)
          (mapLoop_mem_positiveLoops k hm)
          (by rw [handle_mapLoop, handle_mapLoop]; exact hfk _ _) U V)
      fun A a ha => ?_
    rw [whiskerLeft_comp_tensorHom_assoc, ha.eq, BraidedCategory.braiding_naturality_right_assoc,
      whiskerRight_comp_tensorHom_assoc]
  refine hom_ext_left (fun A a => Exchanges (a ≫ repMap hψ) (repMap hφ))
      (by rw [hone]; exact Exchanges.one_left _)
      (fun A B a b ha hb => by rw [hmul]; exact ha.mul_left hb)
      (fun m hm U => by rw [loopLeg_comp_repMap]; exact hr m hm U)
      fun A a ha => ?_
  rw [whiskerRight_comp_tensorHom_assoc, ha.eq, BraidedCategory.braiding_naturality_left_assoc,
    whiskerLeft_comp_tensorHom_assoc]

end Exchange

section Basis

variable {h : ℕ}

/-- Entries for the handles of both surfaces. -/
def joinEntries (y : Fin (2 * g) → Entry G q) (y' : Fin (2 * h) → Entry G q) :
    Fin (2 * (g + h)) → Entry G q :=
  fun p => Fin.append y y' (Fin.cast (Nat.mul_add 2 g h) p)

/-- On the loops of the first `g` handles the joined entries are the first family. -/
theorem joinEntries_castAdd (y : Fin (2 * g) → Entry G q) (y' : Fin (2 * h) → Entry G q)
    (p : Fin (2 * g)) :
    joinEntries y y' (Fin.cast (Nat.mul_add 2 g h).symm (Fin.castAdd (2 * h) p)) = y p :=
  Fin.append_left y y' p

/-- On the loops of the last `h` handles the joined entries are the second family. -/
theorem joinEntries_natAdd (y : Fin (2 * g) → Entry G q) (y' : Fin (2 * h) → Entry G q)
    (p : Fin (2 * h)) :
    joinEntries y y' (Fin.cast (Nat.mul_add 2 g h).symm (Fin.natAdd (2 * g) p)) = y' p :=
  Fin.append_right y y' p

/-- The first `2 g` of the ordered loops are the ordered loops of the first `g` handles. -/
theorem orderedLoop_castAdd (p : Fin (2 * g)) :
    orderedLoop (Fin.cast (Nat.mul_add 2 g h).symm (Fin.castAdd (2 * h) p)) =
      mapLoop (Fin.castAdd h) (orderedLoop p) := by
  simp only [orderedLoop, Fin.val_cast, Fin.val_castAdd]
  split_ifs <;> rfl

/-- The last `2 h` of the ordered loops are the ordered loops of the last `h` handles. -/
theorem orderedLoop_natAdd (p : Fin (2 * h)) :
    orderedLoop (Fin.cast (Nat.mul_add 2 g h).symm (Fin.natAdd (2 * g) p)) =
      mapLoop (Fin.natAdd g) (orderedLoop p) := by
  simp only [orderedLoop, Fin.val_cast, Fin.val_natAdd, Nat.mul_add_mod]
  split_ifs
  · exact congrArg SurfaceLoop.b (Fin.ext (by simp; omega))
  · exact congrArg SurfaceLoop.a (Fin.ext (by simp; omega))

variable {φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D (g + h)}
  {ψ : moduliAlgebra D h →ₐ[ℂ] moduliAlgebra D (g + h)}
  (hφ : IsHandleMap (Fin.castAdd h) φ) (hψ : IsHandleMap (Fin.natAdd g) ψ)

include hφ hψ

/-- The product of ordered products of the entries of the two surfaces. -/
theorem entryProduct_joinEntries (y : Fin (2 * g) → Entry G q) (y' : Fin (2 * h) → Entry G q) :
    φ (entryProduct D g y) * ψ (entryProduct D h y') =
      entryProduct D (g + h) (joinEntries y y') := by
  have e : ∀ {g n : ℕ} {f : Fin g → Fin n} {φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D n}
      (hφ : IsHandleMap f φ) (y : Fin (2 * g) → Entry G q), φ (entryProduct D g y) =
      (List.ofFn fun p => entriesOf (loopMatrix D n (mapLoop f (orderedLoop p)) (y p).1)
        (y p).2).prod := fun hφ y => by
    rw [entryProduct, map_list_prod, List.map_ofFn]
    refine congrArg (fun F => (List.ofFn F).prod) (funext fun p => ?_)
    rw [← hφ]
    exact (entriesOf_map _ _ _).symm
  rw [e hφ, e hψ, entryProduct, List.ofFn_congr (Nat.mul_add 2 g h), List.ofFn_add,
    List.prod_append]
  refine congrArg₂ _ (congrArg (fun F => (List.ofFn F).prod) (funext fun p => ?_))
    (congrArg (fun F => (List.ofFn F).prod) (funext fun p => ?_))
  · exact congrArg₂ (fun l (s : Entry G q) => entriesOf (loopMatrix D (g + h) l s.1) s.2)
      (orderedLoop_castAdd p).symm (joinEntries_castAdd y y' p).symm
  · exact congrArg₂ (fun l (s : Entry G q) => entriesOf (loopMatrix D (g + h) l s.1) s.2)
      (orderedLoop_natAdd p).symm (joinEntries_natAdd y y' p).symm

/-- The product of the two maps, on the tensor product of the spaces. -/
def productMap (φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D (g + h))
    (ψ : moduliAlgebra D h →ₐ[ℂ] moduliAlgebra D (g + h)) :
    moduliAlgebra D g ⊗[ℂ] moduliAlgebra D h →ₗ[ℂ] moduliAlgebra D (g + h) :=
  LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map φ.toLinearMap ψ.toLinearMap

/-- **The product of the two maps is injective.** -/
theorem injective_productMap : Function.Injective (productMap φ ψ) := by
  obtain ⟨κ, B, hB, hz⟩ := exists_basis_entryProduct D g
  obtain ⟨κ', B', hB', hz'⟩ := exists_basis_entryProduct D h
  refine (injective_iff_map_eq_zero _).2 fun t ht => (B.tensorProduct B').ext_elem fun ⟨i, i'⟩ => ?_
  obtain ⟨z, hz, hzy⟩ := hz i
  obtain ⟨z', hz', hzy'⟩ := hz' i'
  let Z : Fin (2 * (g + h)) → ∀ U : FreeLusztigRep G ℂ q, Module.End ℂ U.obj.V := fun p =>
    Fin.append z z' (Fin.cast (Nat.mul_add 2 g h) p)
  obtain ⟨χ, hχ⟩ := exists_functional_moduliAlgebra D (g := g + h) Z fun p U U' f => by
    simp only [Z]
    induction Fin.cast (Nat.mul_add 2 g h) p using Fin.addCases with
    | left p => rw [Fin.append_left]; exact hz p f
    | right p => rw [Fin.append_right]; exact hz' p f
  have e : χ ∘ₗ productMap φ ψ = (B.tensorProduct B').coord (i, i') :=
    (B.tensorProduct B').ext fun ⟨j, j'⟩ => by
      obtain ⟨y, hy⟩ := hB j
      obtain ⟨y', hy'⟩ := hB' j'
      have h1 : χ (φ (B j) * ψ (B' j')) = B.coord i (B j) * B'.coord i' (B' j') := by
        rw [hy, hy', hzy, hzy', entryProduct_joinEntries hφ hψ]
        refine (hχ _ _).trans ?_
        rw [← Fin.prod_congr' _ (Nat.mul_add 2 g h).symm, Fin.prod_univ_add]
        refine congrArg₂ _ (Finset.prod_congr rfl fun p _ => ?_)
          (Finset.prod_congr rfl fun p _ => ?_)
        · exact congrArg₂ (fun (s : Entry G q) (ζ : ∀ U : FreeLusztigRep G ℂ q,
            Module.End ℂ U.obj.V) => s.2 (ζ s.1)) (joinEntries_castAdd y y' p)
            (Fin.append_left z z' p)
        · exact congrArg₂ (fun (s : Entry G q) (ζ : ∀ U : FreeLusztigRep G ℂ q,
            Module.End ℂ U.obj.V) => s.2 (ζ s.1)) (joinEntries_natAdd y y' p)
            (Fin.append_right z z' p)
      rw [LinearMap.comp_apply, Module.Basis.tensorProduct_apply]
      refine Eq.trans ?_ (h1.trans ?_)
      · simp [productMap]
      · simp [mul_comm]
  rw [map_zero, ← Module.Basis.coord_apply, ← e, LinearMap.comp_apply, ht, map_zero]
  rfl

end Basis

section Sum

variable {h : ℕ} {φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D (g + h)}
  {ψ : moduliAlgebra D h →ₐ[ℂ] moduliAlgebra D (g + h)}
  (hφ : IsHandleMap (Fin.castAdd h) φ) (hψ : IsHandleMap (Fin.natAdd g) ψ)

/-- The product of the maps of the two surfaces, as a morphism of `Rep_q(G)`. -/
def productHom : moduliObject D g ⊗ moduliObject D h ⟶ moduliObject D (g + h) :=
  (repMap hφ ⊗ₘ repMap hψ) ≫ μ

/-- The product map sends `a ⊗ b` to the product of the images of `a` and `b`. -/
theorem productHom_tmul (a : moduliAlgebra D g) (b : moduliAlgebra D h) :
    (productHom hφ hψ).hom.1 (toRep D g a ⊗ₜ[ℂ] toRep D h b) = toRep D (g + h) (φ a * ψ b) := by
  rw [← repMul_tmul, ← repLinear_toRep, ← repLinear_toRep]
  rfl

/-- The product map is the product of the two homomorphisms on every element of the tensor product.
-/
theorem productHom_apply (t : moduliAlgebra D g ⊗[ℂ] moduliAlgebra D h) :
    (productHom hφ hψ).hom.1 (TensorProduct.map (toRep D g).toLinearMap (toRep D h).toLinearMap t) =
      toRep D (g + h) (productMap φ ψ t) := by
  have e : (show (moduliRep D g).V ⊗[ℂ] (moduliRep D h).V →ₗ[ℂ] (moduliRep D (g + h)).V from
      (productHom hφ hψ).hom.1) ∘ₗ
        TensorProduct.map (toRep D g).toLinearMap (toRep D h).toLinearMap =
      (toRep D (g + h)).toLinearMap ∘ₗ productMap φ ψ :=
    TensorProduct.ext' fun a b => productHom_tmul hφ hψ a b
  exact LinearMap.congr_fun e t

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] (hβ : IsRBraiding D)

include hβ in
/-- **The product is a map of algebras** from the braided tensor product. -/
theorem isMonHom_productHom : IsMonHom (productHom hφ hψ) :=
  (exchanges_repMap hβ (fun i j => Fin.lt_def.2 (by simp; omega)) hφ hψ).isMonHom

include hφ hψ hβ in
/-- **The product is bijective.** -/
theorem bijective_productMap : Function.Bijective (productMap φ ψ) := by
  refine ⟨injective_productMap hφ hψ, ?_⟩
  have hm := isMonHom_productHom hφ hψ hβ
  let c := TensorProduct.congr (toRep D g) (toRep D h)
  have hc : ∀ t, (productHom hφ hψ).hom.1 (c t) = toRep D (g + h) (productMap φ ψ t) :=
    productHom_apply hφ hψ
  let S : Subalgebra ℂ (moduliAlgebra D (g + h)) := (LinearMap.range (productMap φ ψ)).toSubalgebra
    ⟨1 ⊗ₜ 1, by simp [productMap]⟩ fun a b ⟨s, hs⟩ ⟨t, ht⟩ => by
      obtain ⟨r, hr⟩ := c.surjective
        (μ[moduliObject D g ⊗ moduliObject D h].hom.1 (c s ⊗ₜ[ℂ] c t))
      refine ⟨r, (toRep D (g + h)).injective ?_⟩
      rw [← hc, hr, ← hs, ← ht, ← repMul_tmul, ← hc, ← hc]
      exact congrArg (fun f => f.hom.1 (c s ⊗ₜ[ℂ] c t)) hm.mul_hom
  have hS : S = ⊤ := eq_top_of_entriesOf_mem fun l V ξ => by
    have h1 : ∀ l, entriesOf (loopMatrix D (g + h) (mapLoop (Fin.castAdd h) l) V) ξ ∈ S := fun l =>
      ⟨entriesOf (loopMatrix D g l V) ξ ⊗ₜ 1, by
        rw [← hφ, entriesOf_map]
        simp [productMap]⟩
    have h2 : ∀ l, entriesOf (loopMatrix D (g + h) (mapLoop (Fin.natAdd g) l) V) ξ ∈ S := fun l =>
      ⟨1 ⊗ₜ entriesOf (loopMatrix D h l V) ξ, by
        rw [← hψ, entriesOf_map]
        simp [productMap]⟩
    cases l with
    | a i => induction i using Fin.addCases with
      | left i => exact h1 (.a i)
      | right i => exact h2 (.a i)
    | b i => induction i using Fin.addCases with
      | left i => exact h1 (.b i)
      | right i => exact h2 (.b i)
    | aInv i => induction i using Fin.addCases with
      | left i => exact h1 (.aInv i)
      | right i => exact h2 (.aInv i)
    | bInv i => induction i using Fin.addCases with
      | left i => exact h1 (.bInv i)
      | right i => exact h2 (.bInv i)
  exact fun a => (hS.ge (Algebra.mem_top (x := a)) : a ∈ S)

end Sum

variable (D) in
/-- **The moduli algebra of genus `g + h` is the braided tensor product of those of genus `g` and
`h`**: the algebra maps that send the loops to those of the first `g` and of the last `h` handles
have as their product an isomorphism of algebras of `Rep_q(G)`. -/
theorem exists_iso_tensor (g h : ℕ) :
    letI := braided D
    ∃ (φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D (g + h))
      (ψ : moduliAlgebra D h →ₐ[ℂ] moduliAlgebra D (g + h))
      (e : moduliObject D g ⊗ moduliObject D h ≅ moduliObject D (g + h)),
      (∀ l V, Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (loopMatrix D g l V) =
        loopMatrix D (g + h) (mapLoop (Fin.castAdd h) l) V) ∧
      (∀ l V, Algebra.TensorProduct.map (AlgHom.id ℂ _) ψ (loopMatrix D h l V) =
        loopMatrix D (g + h) (mapLoop (Fin.natAdd g) l) V) ∧
      IsMonHom e.hom ∧
      ∀ a b, e.hom.hom.1 (toRep D g a ⊗ₜ[ℂ] toRep D h b) = toRep D (g + h) (φ a * ψ b) := by
  let _ := braided D
  obtain ⟨φ, hφ⟩ := exists_algHom_mapLoop D (f := (Fin.castAdd h : Fin g → _)) fun _ _ h => h
  obtain ⟨ψ, hψ⟩ := exists_algHom_mapLoop D (f := (Fin.natAdd g : Fin h → _)) fun _ _ h =>
    Nat.add_lt_add_left h g
  let c := TensorProduct.congr (toRep D g) (toRep D h)
  have hc : (productHom hφ hψ).hom.1 ∘ c = toRep D (g + h) ∘ productMap φ ψ :=
    funext (productHom_apply hφ hψ)
  have hb : Function.Bijective (productHom hφ hψ).hom.1 :=
    (Function.Bijective.of_comp_iff _ c.bijective).1
      (hc ▸ (toRep D (g + h)).bijective.comp (bijective_productMap hφ hψ (isRBraiding_braided D)))
  have := isIso_of_bijective _ hb
  exact ⟨φ, ψ, asIso (productHom hφ hψ), hφ, hψ, isMonHom_productHom hφ hψ (isRBraiding_braided D),
    productHom_tmul hφ hψ⟩

end FurtherNotions.ModuliAlgebra
