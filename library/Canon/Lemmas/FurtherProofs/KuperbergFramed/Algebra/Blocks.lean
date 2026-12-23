/-
Products of blocks of factors.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Duality

/-!
# Products of blocks of factors

Every crossing `x` of the upper circles may be replaced by a list `B x` of crossings which follow
each other. The factors of the new circles are multiplied block by block.

## Main definitions

* `FurtherProofs.KuperbergFramed.blockMul H B l`: the products of the blocks of factors.

## Main results

* `FurtherProofs.KuperbergFramed.reorder_blockMul`: a rearrangement of the blocks.
-/

open CategoryTheory MonoidalCategory Kuperberg
open scoped MonObj ComonObj HopfObj

universe w v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : Type w} (H : C)

section Products

variable [MonObj H] (B : X → List X)

/-- The products of the blocks `B x` of factors, for the entries `x` of a list. -/
def blockMul : (l : List X) → (tensorPow H (l.flatMap B).length ⟶ tensorPow H l.length)
  | [] => 𝟙 _
  | x :: l => (tensorPowAppend H (B x) (l.flatMap B)).inv ≫
    (mulPow H (B x).length ⊗ₘ blockMul l)

/-- The product of all factors is the product of the products of the blocks. -/
theorem blockMul_mulPow (l : List X) :
    blockMul H B l ≫ mulPow H l.length = mulPow H (l.flatMap B).length := by
  induction l with
  | nil => exact Category.id_comp _
  | cons x l ih =>
    change ((tensorPowAppend H (B x) (l.flatMap B)).inv ≫
      (mulPow H (B x).length ⊗ₘ blockMul H B l)) ≫ H ◁ mulPow H l.length ≫ μ =
        mulPow H (B x ++ l.flatMap B).length
    rw [mulPow_append, ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, ih,
      Category.comp_id]

variable [SymmetricCategory C] [DecidableEq X] {B}

omit [MonObj H] in
/-- A rearrangement of the factors behind a block. -/
theorem reorder_append_left (l : List X) {r s : List X} (h : r.Perm s) (k : (l ++ r).Perm (l ++ s))
    (hl : (l ++ r).Nodup) : reorder H k = behind H l (reorder H h) :=
  (behind_reorder H l h hl).symm

/-- A rearrangement of the blocks is a rearrangement of their products. -/
theorem reorder_blockMul {L U : List X} (h : L.Perm U) (k : (L.flatMap B).Perm (U.flatMap B))
    (hL : L.Nodup) (hB : (L.flatMap B).Nodup) :
    reorder H k ≫ blockMul H B U = blockMul H B L ≫ reorder H h := by
  induction h with
  | nil =>
    rw [reorder_refl H _ hL, Category.comp_id]
    exact Category.id_comp _
  | @cons x L U h ih =>
    have h' : (L.flatMap B).Perm (U.flatMap B) := h.flatMap_right B
    rw [← behind_reorder H [x] h hL, behind_singleton]
    have e : reorder H k = behind H (B x) (reorder H h') := reorder_append_left H (B x) h' k hB
    rw [e, behind]
    change _ ≫ (tensorPowAppend H (B x) (U.flatMap B)).inv ≫
        (mulPow H (B x).length ⊗ₘ blockMul H B U) =
      ((tensorPowAppend H (B x) (L.flatMap B)).inv ≫ (mulPow H (B x).length ⊗ₘ blockMul H B L)) ≫
        H ◁ reorder H h
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ih h' (List.nodup_cons.1 hL).2 hB.of_append_right, Category.id_comp, Category.comp_id]
  | swap x y l =>
    have e : reorder H k = blockHom H (B y) (B x) (l.flatMap B) := reorder_block H _ _ _ k hB
    rw [reorder_swap H x y l hL, e, blockHom]
    change _ ≫ (tensorPowAppend H (B x) (B y ++ l.flatMap B)).inv ≫
        (mulPow H (B x).length ⊗ₘ ((tensorPowAppend H (B y) (l.flatMap B)).inv ≫
          (mulPow H (B y).length ⊗ₘ blockMul H B l))) =
      ((tensorPowAppend H (B y) (B x ++ l.flatMap B)).inv ≫
        (mulPow H (B y).length ⊗ₘ ((tensorPowAppend H (B x) (l.flatMap B)).inv ≫
          (mulPow H (B x).length ⊗ₘ blockMul H B l)))) ≫
        (α_ H H _).inv ≫ (β_ H H).hom ▷ _ ≫ (α_ H H _).hom
    have h₁ : ∀ {A A' R R' R'' : C} (f : A ⟶ A') (i : R ≅ R') (g : R ⟶ R''),
        A ◁ i.hom ≫ (f ⊗ₘ (i.inv ≫ g)) = (f ⊗ₘ g) := fun f i g => by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc, Category.id_comp]
    have h₂ : ∀ {A A' R R' R'' : C} (f : A ⟶ A') (i : R ≅ R') (g : R ⟶ R''),
        (f ⊗ₘ (i.inv ≫ g)) = A ◁ i.inv ≫ (f ⊗ₘ g) := fun f i g => by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [h₁, h₂, Category.assoc, tensorHom_braiding_aux]
  | @trans L M N h h' ih ih' =>
    have hM : (L.flatMap B).Perm (M.flatMap B) := h.flatMap_right B
    have hN : (M.flatMap B).Perm (N.flatMap B) := h'.flatMap_right B
    rw [← reorder_trans H hM hN hB, Category.assoc, ih' hN (h.nodup_iff.1 hL) (hM.nodup_iff.1 hB),
      ← Category.assoc, ih hM hL hB, Category.assoc, reorder_trans H h h' hL]

/-- The products of the blocks of two lists. -/
theorem blockMul_append (l r : List X) (k : (l.flatMap B ++ r.flatMap B).Perm ((l ++ r).flatMap B))
    (hk : (l.flatMap B ++ r.flatMap B).Nodup) :
    reorder H k ≫ blockMul H B (l ++ r) =
      (tensorPowAppend H (l.flatMap B) (r.flatMap B)).inv ≫ (blockMul H B l ⊗ₘ blockMul H B r) ≫
        (tensorPowAppend H l r).hom := by
  induction l with
  | nil =>
    have e : reorder H k = 𝟙 _ := reorder_refl H _ hk
    change reorder H k ≫ blockMul H B r =
      (λ_ _).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ blockMul H B r) ≫ (λ_ _).hom
    rw [e, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    exact Category.id_comp _
  | cons x l ih =>
    have hk' : ((B x ++ l.flatMap B) ++ r.flatMap B).Nodup := hk
    have ha := List.append_assoc (B x) (l.flatMap B) (r.flatMap B)
    have hc : (B x ++ (l.flatMap B ++ r.flatMap B)).Nodup := ha ▸ hk'
    have k' : (l.flatMap B ++ r.flatMap B).Perm ((l ++ r).flatMap B) :=
      (List.perm_append_left_iff (B x)).1 ((List.Perm.of_eq ha.symm).trans k)
    have e : reorder H k = eqToHom (congrArg (fun l : List X => tensorPow H l.length) ha) ≫
        behind H (B x) (reorder H k') := by
      rw [← reorder_of_eq H ha hk', behind_reorder H (B x) k' hc, reorder_trans H _ _ hk']
    have h₁ := tensorPowAppend_assoc H (B x) (l.flatMap B) (r.flatMap B)
    rw [e, behind, ← cancel_epi ((tensorPowAppend H (B x) (l.flatMap B)).hom ▷
      tensorPow H (r.flatMap B).length ≫
        (tensorPowAppend H (B x ++ l.flatMap B) (r.flatMap B)).hom)]
    change _ ≫ (_ ≫ _) ≫ (tensorPowAppend H (B x) ((l ++ r).flatMap B)).inv ≫
        (mulPow H (B x).length ⊗ₘ blockMul H B (l ++ r)) =
      _ ≫ (tensorPowAppend H (B x ++ l.flatMap B) (r.flatMap B)).inv ≫
        (((tensorPowAppend H (B x) (l.flatMap B)).inv ≫
          (mulPow H (B x).length ⊗ₘ blockMul H B l)) ⊗ₘ blockMul H B r) ≫
        (α_ H _ _).hom ≫ H ◁ (tensorPowAppend H l r).hom
    have h₂ : ∀ {A A' B B' D : C} (i : A ≅ B) (f : A ⟶ A') (g : B' ⟶ D),
        i.hom ▷ B' ≫ ((i.inv ≫ f) ⊗ₘ g) = (f ⊗ₘ g) := fun i f g => by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc, Category.id_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h₁, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id_assoc, reassoc_of% (h₂ (tensorPowAppend H (B x) (l.flatMap B))),
      associator_naturality_assoc, ← id_tensorHom, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ih k' hc.of_append_right]
    simp

/-- Endomorphisms of the factors of the blocks become endomorphisms of the products. Here `B'` lists
the factors of each block in another order. -/
theorem tensorMap_blockMul {B' : X → List X} {f g : X → (H ⟶ H)} {l : List X}
    (k : (l.flatMap B).Perm (l.flatMap B')) (hl : (l.flatMap B).Nodup)
    (hB : ∀ x ∈ l, ∃ k : (B x).Perm (B' x), reorder H k ≫ tensorMap H f (B' x) ≫
      mulPow H (B' x).length = mulPow H (B x).length ≫ g x) :
    reorder H k ≫ tensorMap H f (l.flatMap B') ≫ blockMul H B' l =
      blockMul H B l ≫ tensorMap H g l := by
  induction l with
  | nil =>
    rw [reorder_refl H _ hl]
    exact Category.id_comp _
  | cons x l ih =>
    obtain ⟨kx, hx⟩ := hB x List.mem_cons_self
    have hl' : (B x ++ l.flatMap B).Nodup := hl
    have k' : (l.flatMap B).Perm (l.flatMap B') :=
      (List.perm_append_left_iff (B x)).1 (List.Perm.trans k (kx.symm.append_right _))
    have e : reorder H k = onFront H (reorder H kx) (l.flatMap B) ≫
        behind H (B' x) (reorder H k') := by
      rw [onFront_reorder H kx _ hl', behind_reorder H (B' x) k'
        ((kx.append_right _).nodup_iff.1 hl'), reorder_trans H _ _ hl']
    have e' : tensorMap H f ((x :: l).flatMap B') = _ := tensorMap_append H f (B' x) (l.flatMap B')
    rw [e, e', onFront, onFront, behind, behind]
    change _ ≫ _ ≫ (tensorPowAppend H (B' x) (l.flatMap B')).inv ≫
        (mulPow H (B' x).length ⊗ₘ blockMul H B' l) =
      ((tensorPowAppend H (B x) (l.flatMap B)).inv ≫
        (mulPow H (B x).length ⊗ₘ blockMul H B l)) ≫ (g x ⊗ₘ tensorMap H g l)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [hx, ih k' hl'.of_append_right fun y hy => hB y (List.mem_cons_of_mem x hy)]

/-- The products of blocks which are listed by two functions. -/
theorem reorder_blockMul_congr {B' : X → List X} {l : List X} (h : ∀ x ∈ l, B x = B' x)
    (k : (l.flatMap B).Perm (l.flatMap B')) (hl : (l.flatMap B).Nodup) :
    reorder H k ≫ blockMul H B' l = blockMul H B l := by
  have e : ∀ {a b : List X}, a.Nodup → a = b → ∃ k : a.Perm b,
      reorder H k ≫ tensorMap H (fun _ => 𝟙 H) b ≫ mulPow H b.length =
        mulPow H a.length ≫ 𝟙 H := by
    rintro a b ha rfl
    refine ⟨.refl a, ?_⟩
    rw [reorder_refl H _ ha, tensorMap_id, Category.id_comp, Category.id_comp, Category.comp_id]
  have := tensorMap_blockMul H (f := fun _ => 𝟙 H) (g := fun _ => 𝟙 H) k hl fun x hx =>
    e ((List.nodup_flatMap.1 hl).1 x hx) (h x hx)
  rwa [tensorMap_id, tensorMap_id, Category.id_comp, Category.comp_id] at this

/-- Blocks with one factor. -/
theorem blockMul_singleton (l : List X) (k : (l.flatMap fun x => [x]).Perm l) (hl : l.Nodup) :
    blockMul H (fun x => [x]) l = reorder H k := by
  induction l with
  | nil => exact (reorder_refl H _ hl).symm
  | cons x l ih =>
    have k' : (l.flatMap fun x => [x]).Perm l := .of_eq (List.flatMap_singleton' l)
    have e : reorder H k = H ◁ reorder H k' :=
      reorder_cons H x k' (k.nodup_iff.2 hl)
    have e' : mulPow H [x].length = (ρ_ H).hom := mulPow_singleton H x
    rw [e, ← ih k' (List.nodup_cons.1 hl).2]
    change (H ◁ (λ_ _).inv ≫ (α_ H (𝟙_ C) _).inv) ≫ (mulPow H [x].length ⊗ₘ _) = _
    rw [e', tensorHom_def]
    simp

/-- Blocks for the entries of the first of two lists only. -/
theorem reorder_blockMul_append {B' : X → List X} {l r : List X} (hB : ∀ x ∈ l, B x = B' x)
    (hr : ∀ x ∈ r, B' x = [x]) (k : (l.flatMap B ++ r).Perm ((l ++ r).flatMap B'))
    (hk : (l.flatMap B ++ r).Nodup) :
    reorder H k ≫ blockMul H B' (l ++ r) = onFront H (blockMul H B l) r := by
  have hl : l.flatMap B = l.flatMap B' := List.flatMap_congr hB
  have hr' : r.flatMap (fun x => [x]) = r.flatMap B' :=
    List.flatMap_congr fun x hx => (hr x hx).symm
  have q₁ : (l.flatMap B).Perm (l.flatMap B') := .of_eq hl
  have q₂ : r.Perm (r.flatMap fun x => [x]) := .of_eq (List.flatMap_singleton' r).symm
  have q₃ : (r.flatMap fun x => [x]).Perm (r.flatMap B') := .of_eq hr'
  have q₄ : (l.flatMap B' ++ r.flatMap B').Perm ((l ++ r).flatMap B') :=
    .of_eq List.flatMap_append.symm
  have hk₁ := (q₁.append_right r).nodup_iff.1 hk
  have hk₂ := ((q₂.trans q₃).append_left _).nodup_iff.1 hk₁
  have hr₁ := hk.of_append_right
  have hr₂ := q₂.nodup_iff.1 hr₁
  have e : reorder H k = onFront H (reorder H q₁) r ≫
      behind H (l.flatMap B') (reorder H (q₂.trans q₃)) ≫ reorder H q₄ := by
    rw [onFront_reorder H q₁ r hk, behind_reorder H _ _ hk₁, reorder_trans H _ _ hk₁,
      reorder_trans H _ _ hk]
  have e₁ : reorder H (q₂.trans q₃) ≫ blockMul H B' r = 𝟙 _ := by
    rw [← reorder_trans H q₂ q₃ hr₁, Category.assoc,
      reorder_blockMul_congr H (fun x hx => (hr x hx).symm) q₃ hr₂,
      blockMul_singleton H r q₂.symm hr₁, reorder_symm H _ _ hr₁]
  rw [e, Category.assoc, Category.assoc, blockMul_append H l r q₄ hk₂, onFront, behind, onFront,
    ← reorder_blockMul_congr H hB q₁ hk.of_append_left]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rw [e₁]

end Products

end FurtherProofs.KuperbergFramed
