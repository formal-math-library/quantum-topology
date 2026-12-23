import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.InfinityCat.OrderedMonoidBar
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.InfinityCat.TruthValuesComposite

/-!
# Algebras and composite algebras in an ordered monoid

An algebra over `Δ¹_{/[k]}` in the monoidal infinity-category of an ordered monoid `M` is given
by elements `W i j`, one for each `i ≤ j ≤ k`, with `1 ≤ W i i` and
`W i j * W j l ≤ W i l`: lax chains of bimodules.  It is composite exactly when these
inequalities of products are equalities: a composite of bimodules is their product.

## Main definitions and results

* `InfinityCat.MonoidBar.stepFam`, `InfinityCat.MonoidBar.chainFunctor`.
* `InfinityCat.MonoidBar.orderedAlg`: the algebra of a lax chain.
* `InfinityCat.MonoidBar.exists_eq_orderedAlg`: every algebra is one.
* `InfinityCat.MonoidBar.isComposite_orderedAlg_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace MonoidBar

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-! ### Products along the steps of a lax chain -/

section Steps

variable {k m : ℕ}

/-- The entries of a lax chain at the steps of a monotone map. -/
def stepFam (W : Fin (k + 1) → Fin (k + 1) → M) (θ : Fin (m + 1) →o Fin (k + 1)) :
    Fin m → M :=
  fun j => W (θ j.castSucc) (θ j.succ)

variable {W : Fin (k + 1) → Fin (k + 1) → M}

/-- The product of the steps between two places is below the entry of the two places. -/
theorem segProd_stepFam_le (h₁ : ∀ i, 1 ≤ W i i)
    (h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l) (θ : Fin (m + 1) →o Fin (k + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    segProd (stepFam W θ) a b ≤ W (θ ⟨a, by omega⟩) (θ ⟨b, by omega⟩) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [segProd_self]
    exact h₁ _
  | succ b hab ih =>
    have hb' : b ≤ m := by omega
    rw [← segProd_mul (stepFam W θ) hab (Nat.le_succ b), segProd_succ _ b (by omega)]
    exact (mul_le_mul' (ih hb') le_rfl).trans
      (h₂ _ _ _ (θ.monotone (Fin.mk_le_mk.2 hab)) (θ.monotone (Fin.mk_le_mk.2 b.le_succ)))

omit [PartialOrder M] [MulLeftMono M] [MulRightMono M] in
/-- For a chain of bimodules the product of at least one step is the entry of its two ends. -/
theorem segProd_stepFam_eq (h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l = W i l)
    (θ : Fin (m + 1) →o Fin (k + 1)) {a b : ℕ} (hab : a + 1 ≤ b) (hb : b ≤ m) :
    segProd (stepFam W θ) a b = W (θ ⟨a, by omega⟩) (θ ⟨b, by omega⟩) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [segProd_succ _ a (by omega)]
    rfl
  | succ b hab ih =>
    have hb' : b ≤ m := by omega
    rw [← segProd_mul (stepFam W θ) (show a ≤ b by omega) (Nat.le_succ b),
      segProd_succ _ b (by omega), ih hb']
    exact h₂ _ _ _ (θ.monotone (Fin.mk_le_mk.2 (by omega)))
      (θ.monotone (Fin.mk_le_mk.2 b.le_succ))

/-- The image of the steps is below the steps of the composite. -/
theorem barMap_stepFam_le (h₁ : ∀ i, 1 ≤ W i i)
    (h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l) {m' : ℕ}
    (φ : Fin (m' + 1) →o Fin (m + 1)) (θ : Fin (m + 1) →o Fin (k + 1)) :
    barMap φ (stepFam W θ) ≤ stepFam W (θ.comp φ) := fun j =>
  segProd_stepFam_le h₁ h₂ θ (Fin.le_def.1 (φ.monotone (Fin.castSucc_lt_succ).le))
    (Nat.lt_succ_iff.1 (φ j.succ).isLt)

omit [PartialOrder M] [MulLeftMono M] [MulRightMono M] in
/-- The inclusion of a sub-interval carries steps to steps. -/
theorem barMap_stepFam_of_inert {m' : ℕ} (φ : Fin (m' + 1) →o Fin (m + 1))
    (hφ : ∀ i, (φ i : ℕ) = (φ 0 : ℕ) + i) (θ : Fin (m + 1) →o Fin (k + 1)) :
    barMap φ (stepFam W θ) = stepFam W (θ.comp φ) := by
  funext j
  have e1 := hφ j.castSucc
  have e2 := hφ j.succ
  rw [Fin.val_castSucc] at e1
  rw [Fin.val_succ] at e2
  have hlt : (φ j.castSucc : ℕ) < m := by
    have := (φ j.succ).isLt
    omega
  have e : (φ j.succ : ℕ) = (φ j.castSucc : ℕ) + 1 := by omega
  show segProd (stepFam W θ) _ _ = _
  rw [e, segProd_succ _ _ hlt]
  exact congrArg (W (θ (φ j.castSucc))) (congrArg θ (Fin.ext e.symm))

/-- A cellular chain from `r` to `t` passes through every place between them. -/
theorem exists_apply_eq_of_cellular (θ : Fin (m + 1) →o Fin (k + 1))
    (hθ : ∀ i : Fin m, (θ i.succ : ℕ) ≤ (θ i.castSucc : ℕ) + 1) {s : Fin (k + 1)}
    (h0 : θ 0 ≤ s) (hl : s ≤ θ (Fin.last m)) : ∃ j, θ j = s := by
  induction m with
  | zero => exact ⟨0, le_antisymm h0 hl⟩
  | succ m ih =>
    by_cases hs : s ≤ θ (Fin.last m).castSucc
    · obtain ⟨j, hj⟩ := ih (θ.comp ⟨Fin.castSucc, fun _ _ h => h⟩) (fun i => hθ i.castSucc) h0 hs
      exact ⟨j.castSucc, hj⟩
    · refine ⟨Fin.last (m + 1), le_antisymm ?_ hl⟩
      have h : (θ (Fin.last (m + 1)) : ℕ) ≤ (θ (Fin.last m).castSucc : ℕ) + 1 := hθ (Fin.last m)
      rw [not_le, Fin.lt_def] at hs
      rw [Fin.le_def]
      omega

/-- For a cellular chain from `r` to `t` the product of the steps is below the product of the
entries at `(r, s)` and `(s, t)`. -/
theorem segProd_stepFam_le_mul (h₁ : ∀ i, 1 ≤ W i i)
    (h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l) (θ : Fin (m + 1) →o Fin (k + 1))
    (hθ : ∀ i : Fin m, (θ i.succ : ℕ) ≤ (θ i.castSucc : ℕ) + 1) {s : Fin (k + 1)}
    (h0 : θ 0 ≤ s) (hl : s ≤ θ (Fin.last m)) :
    segProd (stepFam W θ) 0 m ≤ W (θ 0) s * W s (θ (Fin.last m)) := by
  obtain ⟨⟨j, hj⟩, rfl⟩ := exists_apply_eq_of_cellular θ hθ h0 hl
  rw [← segProd_mul (stepFam W θ) (Nat.zero_le j) (Nat.lt_succ_iff.1 hj)]
  exact mul_le_mul' (segProd_stepFam_le h₁ h₂ θ (Nat.zero_le j) (Nat.lt_succ_iff.1 hj))
    (segProd_stepFam_le h₁ h₂ θ (Nat.lt_succ_iff.1 hj) le_rfl)

end Steps

/-! ### The algebra of a lax chain -/

variable {I : Fin 1 → SimplexCategory}

/-- The morphism from the corolla to `[k]` with values `r` and `t`. -/
def edgeHom (r t : Fin ((I 0).len + 1)) (h : r ≤ t) :
    DeltaN.corolla.{u} 1 ⟶ DeltaN.of I :=
  fun j => match j with
    | ⟨0, _⟩ => SimplexCategory.mkOfLe r t h

/-- The places of an object over `[k]`. -/
abbrev places (x : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    Fin ((x.unop.left.shape 0).len + 1) →o Fin ((I 0).len + 1) :=
  (x.unop.hom 0).toOrderHom

/-- A morphism over `[k]` carries places to places. -/
theorem places_comp {x y : (Over (DeltaN.of.{u} I))ᵒᵖ} (f : x ⟶ y) :
    (places x).comp (f.unop.left 0).toOrderHom = places y :=
  congrArg (fun g : y.unop.left ⟶ DeltaN.of I => (g 0).toOrderHom) (Over.w f.unop)

variable (I) in
/-- The functor to the ordered elements of a lax chain of bimodules: the entries at the steps
of each object over `[k]`. -/
def chainFunctor (W : Fin ((I 0).len + 1) → Fin ((I 0).len + 1) → M)
    (h₁ : ∀ i, 1 ≤ W i i) (h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l) :
    (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ OrderedElements (orderedBarFunctor M) :=
  OrderedElements.lift _ (Over.forget _).op (fun x => stepFam W (places x))
    fun f => (barMap_stepFam_le h₁ h₂ _ _).trans_eq (congrArg (stepFam W) (places_comp f))

variable (I) in
/-- The algebra of a lax chain of bimodules. -/
def orderedAlg (W : Fin ((I 0).len + 1) → Fin ((I 0).len + 1) → M)
    (h₁ : ∀ i, 1 ≤ W i i) (h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l) :
    NDelta.over.{u} I ⟶ nerve (OrderedElements (orderedBarFunctor M)) :=
  nerveMap (chainFunctor I W h₁ h₂)

variable (W : Fin ((I 0).len + 1) → Fin ((I 0).len + 1) → M) (h₁ : ∀ i, 1 ≤ W i i)
  (h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l)

/-- The algebra of a lax chain lies over the projection to the base. -/
theorem orderedAlg_comp : orderedAlg I W h₁ h₂ ≫ orderedBarProj M = NDelta.overProj I :=
  rfl

/-- The algebra of a lax chain is an algebra. -/
theorem isDeltaAlg_orderedAlg :
    IsDeltaAlg (NDelta.overProj I) (orderedBarProj M) (orderedAlg I W h₁ h₂) := by
  refine ⟨orderedAlg_comp W h₁ h₂, fun e _ hin => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hin' : DeltaN.IsInert f.unop.left := hin
  rw [show (orderedAlg I W h₁ h₂).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
    ComposableArrows.mk₁ ((chainFunctor I W h₁ h₂).map f) from nerveMap_app_mk₁ _ f]
  exact (OrderedElements.isCoCartesianEdge_iff _ _).2
    ((barMap_stepFam_of_inert (W := W) _ (hin' 0) (places x)).trans
      (congrArg (stepFam W) (places_comp f)))

/-- The object over `[k]` of the morphism from the corolla with values `r` and `t`. -/
abbrev edgeObj (r t : Fin ((I 0).len + 1)) (h : r ≤ t) : (Over (DeltaN.of.{u} I))ᵒᵖ :=
  op (Over.mk (edgeHom r t h))

/-- Lax chains with the same algebra have the same entries. -/
theorem eq_of_orderedAlg_eq {W W' : Fin ((I 0).len + 1) → Fin ((I 0).len + 1) → M}
    {h₁ : ∀ i, 1 ≤ W i i} {h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l}
    {h₁' : ∀ i, 1 ≤ W' i i} {h₂' : ∀ i j l, i ≤ j → j ≤ l → W' i j * W' j l ≤ W' i l}
    (h : orderedAlg I W h₁ h₂ = orderedAlg I W' h₁' h₂') {r t : Fin ((I 0).len + 1)}
    (hrt : r ≤ t) : W r t = W' r t := by
  have h' := congrArg (fun A : NDelta.over.{u} I ⟶ _ =>
    A.app (op ⦋0⦌) (ComposableArrows.mk₀ (edgeObj r t hrt))) h
  rw [orderedAlg, orderedAlg, nerveMap_app_mk₀, nerveMap_app_mk₀] at h'
  exact congrFun (OrderedElements.val_injective _ (nerveEquiv.symm.injective h')) (0 : Fin 1)

/-- Every algebra over `Δ¹_{/[k]}` is the algebra of a lax chain, with `1` below the
diagonal. -/
theorem exists_eq_orderedAlg (A : NDelta.over.{u} I ⟶ nerve (OrderedElements (orderedBarFunctor M)))
    (hA : IsDeltaAlg (NDelta.overProj I) (orderedBarProj M) A) :
    ∃ (W : Fin ((I 0).len + 1) → Fin ((I 0).len + 1) → M) (h₁ : ∀ i, 1 ≤ W i i)
      (h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l),
      (∀ i j, j < i → W i j = 1) ∧ A = orderedAlg I W h₁ h₂ := by
  classical
  obtain ⟨Φ, rfl⟩ : ∃ Φ : (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ OrderedElements (orderedBarFunctor M),
      A = nerveMap Φ := ⟨_, (nerveMap_functorOfNerveMap A).symm⟩
  have hΦ : Φ ⋙ OrderedElements.π (orderedBarFunctor M) = (Over.forget _).op := by
    refine CategoryTheory.Functor.ext (fun j => congrArg (fun φ : NDelta.over.{u} I ⟶ NDelta.{u} 1 =>
      (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ j)).obj 0) hA.1) fun i j f => ?_
    exact Functor.congr_hom (congrArg (fun φ : NDelta.over.{u} I ⟶ NDelta.{u} 1 =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hA.1)
        (homOfLE (zero_le_one : (0 : Fin 2) ≤ 1))
  obtain ⟨v, hv, rfl⟩ := OrderedElements.exists_eq_lift _ _ Φ hΦ
  have hco : ∀ {x y : (Over (DeltaN.of.{u} I))ᵒᵖ} (f : x ⟶ y), DeltaN.IsInert f.unop.left →
      barMap (f.unop.left 0).toOrderHom (v x) = v y := fun f hf => by
    have := hA.2 (ComposableArrows.mk₁ f)
      (isCoCartesianEdge_nerveMap_over_forget_op _ f) hf
    rw [nerveMap_app_mk₁] at this
    exact (OrderedElements.isCoCartesianEdge_iff _ _).1 this
  let W : Fin ((I 0).len + 1) → Fin ((I 0).len + 1) → M := fun r t =>
    if h : r ≤ t then v (edgeObj r t h) (0 : Fin 1) else 1
  have hW : ∀ (r t : Fin ((I 0).len + 1)) (h : r ≤ t) (x : (Over (DeltaN.of.{u} I))ᵒᵖ)
      (g : DeltaN.corolla.{u} 1 ⟶ x.unop.left), places x ((g 0).toOrderHom (0 : Fin 2)) = r →
      places x ((g 0).toOrderHom (1 : Fin 2)) = t →
      ∃ f : x ⟶ edgeObj r t h, f.unop.left = g := by
    intro r t h x g hr ht
    refine ⟨(Over.homMk g (funext fun j => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_))) : Over.mk (edgeHom r t h) ⟶ x.unop).op, rfl⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have key : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases key i with rfl | rfl
    · exact hr
    · exact ht
  have h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l := by
    intro i j l hij hjl
    simp only [W, dif_pos hij, dif_pos hjl, dif_pos (hij.trans hjl)]
    let x : (Over (DeltaN.of.{u} I))ᵒᵖ := op (Over.mk (Y := DeltaN.of fun _ => ⦋2⦌)
      (fun a => match a with
        | ⟨0, _⟩ => SimplexCategory.mkOfLeComp i j l hij hjl :
        DeltaN.of (fun _ : Fin 1 => ⦋2⦌) ⟶ DeltaN.of.{u} I))
    have hin : ∀ c : Fin 2, DeltaN.IsInert
        (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋2⦌) fun _ => c) := fun c =>
      DeltaN.isInert_cellHom _ _
    obtain ⟨f, hf⟩ := hW i j hij x (DeltaN.cellHom _ fun _ => (0 : Fin 2)) rfl rfl
    obtain ⟨g, hg⟩ := hW j l hjl x (DeltaN.cellHom _ fun _ => (1 : Fin 2)) rfl rfl
    obtain ⟨d, hd⟩ := hW i l (hij.trans hjl) x (fun _ => SimplexCategory.δ 1) rfl rfl
    rw [← hco f (hf ▸ hin 0), ← hco g (hg ▸ hin 1), hf, hg]
    refine le_trans (le_of_eq ?_) (hv d (0 : Fin 1))
    show _ = barMap (d.unop.left 0).toOrderHom (v x) (0 : Fin 1)
    rw [hd]
    exact segProd_mul (v x) (Nat.zero_le 1) (Nat.le_succ 1)
  have h₁ : ∀ i, 1 ≤ W i i := by
    intro i
    simp only [W, dif_pos le_rfl]
    let x : (Over (DeltaN.of.{u} I))ᵒᵖ := op (Over.mk (Y := DeltaN.of fun _ => ⦋0⦌)
      (fun a => match a with
        | ⟨0, _⟩ => SimplexCategory.const ⦋0⦌ (I 0) i :
        DeltaN.of (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of.{u} I))
    obtain ⟨d, hd⟩ := hW i i le_rfl x (fun _ => SimplexCategory.const _ _ 0) rfl rfl
    refine le_trans (le_of_eq ?_) (hv d (0 : Fin 1))
    show _ = barMap (d.unop.left 0).toOrderHom (v x) (0 : Fin 1)
    rw [hd]
    exact (segProd_self _ _).symm
  refine ⟨W, h₁, h₂, fun i j h => dif_neg h.not_ge, ?_⟩
  apply congrArg nerveMap
  refine OrderedElements.lift_congr (h' := fun f =>
    (barMap_stepFam_le h₁ h₂ _ _).trans_eq (congrArg (stepFam W) (places_comp f))) _ ?_
  funext x j
  have hle : places x j.castSucc ≤ places x j.succ :=
    (places x).monotone (Fin.castSucc_lt_succ).le
  obtain ⟨f, hf⟩ := hW _ _ hle x
    (DeltaN.cellHom x.unop.left.shape ((Equiv.piUnique _).symm j)) rfl rfl
  show v x j = W _ _
  refine Eq.trans ?_ (dif_pos hle).symm
  have hin : DeltaN.IsInert f.unop.left := by
    rw [hf]
    exact DeltaN.isInert_cellHom _ _
  have e := congrFun (hco f hin) (0 : Fin 1)
  rw [hf] at e
  exact (orderedBarFunctor_map_cellHom _ _ (v x) 0).symm.trans e

/-! ### Composite algebras -/

section Composite

variable (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I)

/-- The place of the first end of a factorisation. -/
theorem places_cell_zero (a : DeltaN.ActCell ξ) :
    places (op (Over.mk a.cell)) 0 = (ξ 0).toOrderHom (0 : Fin 2) :=
  (congrArg (a.cell 0).toOrderHom (a.2.1 0).1.symm).trans
    (congrArg (fun g : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I => (g 0).toOrderHom (0 : Fin 2)) a.fac)

/-- The place of the last end of a factorisation. -/
theorem places_cell_last (a : DeltaN.ActCell ξ) :
    places (op (Over.mk a.cell)) (Fin.last _) = (ξ 0).toOrderHom (1 : Fin 2) :=
  (congrArg (a.cell 0).toOrderHom (a.2.1 0).2.symm).trans
    (congrArg (fun g : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I => (g 0).toOrderHom (1 : Fin 2)) a.fac)

omit [PartialOrder M] [MulLeftMono M] [MulRightMono M] in
/-- An active morphism from the corolla multiplies all the entries. -/
theorem barMap_active {X : DeltaN.{u} 1} (φ : DeltaN.corolla.{u} 1 ⟶ X)
    (hφ : DeltaN.IsActive φ) (v : Fin (X.shape 0).len → M) (j : Fin 1) :
    barMap (φ 0).toOrderHom v j = segProd v 0 (X.shape 0).len := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact congrArg₂ (segProd v) (congrArg Fin.val (hφ 0).1) (congrArg Fin.val (hφ 0).2)

/-- The products of the entries at the factorisations of `ξ`. -/
def pushProd (W : Fin ((I 0).len + 1) → Fin ((I 0).len + 1) → M) (h₁ : ∀ i, 1 ≤ W i i)
    (h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l)
    (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I) : (DeltaN.ActCell ξ)ᵒᵖ ⥤ OrderedElements (orderedBarFunctor M) :=
  OrderedElements.lift _ ((Functor.const _).obj (op (DeltaN.corolla.{u} 1)))
    (fun a => barMap (a.unop.act 0).toOrderHom (stepFam W (places (op (Over.mk a.unop.cell)))))
    fun {a b} f => by
      let g : op (Over.mk a.unop.cell) ⟶ op (Over.mk b.unop.cell) :=
        (DeltaN.ActCell.toOver ξ).op.map f
      show barMap OrderHom.id _ ≤ _
      have e : (f.unop.1 0).toOrderHom.comp (b.unop.act 0).toOrderHom =
          (a.unop.act 0).toOrderHom :=
        congrArg (fun g : DeltaN.corolla.{u} 1 ⟶ a.unop.mid => (g 0).toOrderHom) f.unop.2.1
      rw [barMap_id, ← e]
      refine (barMap_comp _ _ _).trans_le (monotone_barMap _ ?_)
      exact (barMap_stepFam_le h₁ h₂ _ _).trans_eq (congrArg (stepFam W) (places_comp g))

/-- The products at the factorisations are below the entry at `ξ`. -/
theorem pushProd_le (W : Fin ((I 0).len + 1) → Fin ((I 0).len + 1) → M) (h₁ : ∀ i, 1 ≤ W i i)
    (h₂ : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l ≤ W i l)
    (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I) (a : DeltaN.ActCell ξ) :
    barMap (a.act 0).toOrderHom (stepFam W (places (op (Over.mk a.cell)))) ≤
      stepFam W (places (op (Over.mk ξ))) :=
  (barMap_stepFam_le h₁ h₂ _ _).trans_eq (congrArg (stepFam W)
    (congrArg (fun g : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I => (g 0).toOrderHom) a.fac))

/-- The entries at the factorisations, pushed forward along their active parts. -/
def pushIn : (DeltaN.ActCell.toOver ξ).op ⋙ chainFunctor I W h₁ h₂ ⟶ pushProd W h₁ h₂ ξ where
  app a := ⟨a.unop.act.op, le_rfl⟩
  naturality _ _ f :=
    Subtype.ext ((congrArg Quiver.Hom.op f.unop.2.1).trans (Category.comp_id _).symm)

/-- The products at the factorisations, with the entry at `ξ` above them. -/
def pushOut : pushProd W h₁ h₂ ξ ⟶
    (Functor.const _).obj ((chainFunctor I W h₁ h₂).obj (DeltaN.ActCell.cocone ξ).pt) where
  app a := ⟨𝟙 _, by
    exact (barMap_id _).trans_le (pushProd_le W h₁ h₂ ξ a.unop)⟩
  naturality _ _ _ := Subtype.ext rfl

/-- The second transformation lies over the corolla. -/
theorem transformationFunctor_pushOut_comp_π :
    transformationFunctor (pushOut W h₁ h₂ ξ) ⋙ OrderedElements.π (orderedBarFunctor M) =
      (Functor.const _).obj (op (DeltaN.corolla.{u} 1)) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases i'
    · exact heq_of_eq (Category.comp_id _)
    · exact heq_of_eq (Category.comp_id _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq (Category.comp_id _)

/-- The algebra of a chain of bimodules is composite. -/
theorem isComposite_orderedAlg (h : ∀ i j l, i ≤ j → j ≤ l → W i j * W j l = W i l) :
    DeltaAlg.IsComposite (orderedBarProj M) I (orderedAlg I W h₁ h₂) := by
  refine ⟨isDeltaMonoidal_orderedBarProj M, fun k D r hr => ?_, isDeltaAlg_orderedAlg W h₁ h₂,
    fun ξ => ?_⟩
  · obtain ⟨t, sq⟩ := hr.2
    exact hasGoodRelativeTensorProducts_of_isPullback_orderedBarProj sq
      (isDeltaMonoidal_of_isUnderlyingMonoidal_one hr)
  have hβ : nerveHomotopy (pushOut W h₁ h₂ ξ) ≫ orderedBarProj M =
      const (NDelta.corolla 1) :=
    nerveHomotopy_comp_nerveMap_eq_const _ _ _ (transformationFunctor_pushOut_comp_π W h₁ h₂ ξ)
  let hc := Subcomplex.lift (nerveHomotopy (pushOut W h₁ h₂ ξ)) (range_le_fibre _ _ _ hβ)
  let x : (deltaUnderlying 1 (orderedBarProj M) : SSet.{u}) _⦋0⦌ :=
    (OrderedElements.fibreIso (orderedBarFunctor M) (op (DeltaN.corolla.{u} 1))).hom.app _
      (nerveEquiv.symm ⟨stepFam W (places (op (Over.mk ξ)))⟩)
  have hxv : x.1 = nerveEquiv.symm ((chainFunctor I W h₁ h₂).obj
      (DeltaN.ActCell.cocone ξ).pt) := by
    have e := congrArg (fun φ : nerve (OrderedElements.Fibre (orderedBarFunctor M)
        (op (DeltaN.corolla.{u} 1))) ⟶ nerve (OrderedElements (orderedBarFunctor M)) =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm ⟨stepFam W (places (op (Over.mk ξ)))⟩))
      (OrderedElements.fibreIso_hom_ι (orderedBarFunctor M) (op (DeltaN.corolla.{u} 1)))
    refine e.trans ?_
    apply nerveEquiv.injective
    rfl
  refine ⟨nervePrism (pushIn W h₁ h₂ ξ) (pushOut W h₁ h₂ ξ), hc, x, ?_, ?_, ?_, ?_⟩
  · refine (δ_one_nervePrism _ _).trans (Eq.trans ?_
      (nerveCocone_comp_nerveMap (DeltaN.ActCell.cocone ξ) (chainFunctor I W h₁ h₂)).symm)
    refine congrArg nerveHomotopy ?_
    ext a
    exact Subtype.ext (Category.comp_id _)
  · rw [δ_two_nervePrism]
    intro k
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
    rw [component_nerveHomotopy]
    exact ⟨(OrderedElements.isCoCartesianEdge_iff _ _).2 rfl, a.unop.2.1⟩
  · exact (δ_zero_nervePrism _ _).trans (Subcomplex.lift_ι _ _).symm
  have hx : ι₁ ≫ hc = const x := by
    refine (cancel_mono (fibre (orderedBarProj M) _).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, ι₁_nerveHomotopy, nerveMap_const, const_comp]
    exact congrArg const hxv.symm
  refine (OrderedElements.isColimitCocone_fibre_iff _ hc x hx).2 fun y hy => ?_
  rw [OrderedElements.fibreVal_eq _ (x := x) hxv]
  let a : DeltaN.ActCell ξ := DeltaN.ActCell.padded ξ
  have ha := hy (op a)
  rw [OrderedElements.fibreVal_eq _ (a := barMap (a.act 0).toOrderHom
    (stepFam W (places (op (Over.mk a.cell))))) ?_] at ha
  · refine le_of_eq_of_le ?_ ha
    have hpos : 0 + 1 ≤ (a.mid.shape 0).len := Nat.succ_le_succ (Nat.zero_le _)
    refine funext fun j : Fin 1 => ?_
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact (congrArg₂ W (places_cell_zero ξ a).symm (places_cell_last ξ a).symm).trans
      ((barMap_active a.act a.2.1 _ 0).trans (segProd_stepFam_eq h _ hpos le_rfl)).symm
  · have e : (ι₀ ≫ hc) ≫ (fibre (orderedBarProj M) _).ι = nerveMap (pushProd W h₁ h₂ ξ) := by
      rw [Category.assoc, Subcomplex.lift_ι, ι₀_nerveHomotopy]
    exact congrArg (fun φ : nerve (DeltaN.ActCell ξ)ᵒᵖ ⟶
      nerve (OrderedElements (orderedBarFunctor M)) =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm (op a))) e |>.trans (nerveMap_app_mk₀ _ _)

/-- A lax chain with a composite algebra is multiplicative. -/
theorem mul_eq_of_isComposite_orderedAlg
    (hc : DeltaAlg.IsComposite (orderedBarProj M) I (orderedAlg I W h₁ h₂))
    (r s t : Fin ((I 0).len + 1)) (hrs : r ≤ s) (hst : s ≤ t) : W r s * W s t = W r t := by
  refine le_antisymm (h₂ r s t hrs hst) ?_
  let ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I := edgeHom r t (hrs.trans hst)
  obtain ⟨G, h, x, h1, h2, h0, hcol⟩ := hc.2.2.2 ξ
  obtain ⟨hx, hs⟩ := hcol
  have hlub := (OrderedElements.isColimitCocone_fibre_iff _ h x hx).1 ⟨hx, hs⟩
  have hxv : x.1 = nerveEquiv.symm ((chainFunctor I W h₁ h₂).obj
      (DeltaN.ActCell.cocone ξ).pt) := by
    have e : (ι₁ ≫ h) ≫ (deltaUnderlying 1 (orderedBarProj M)).ι =
        ι₁ ≫ nerveCocone (DeltaN.ActCell.cocone ξ) ≫ orderedAlg I W h₁ h₂ := by
      rw [Category.assoc, ← h0, ← Category.assoc, ι₁_whiskerLeft_δ_zero, Category.assoc, h1]
    have e' := congrArg (fun φ : nerve (DeltaN.ActCell ξ)ᵒᵖ ⟶
      nerve (OrderedElements (orderedBarFunctor M)) => φ.app (op ⦋0⦌)
        (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ)))) e
    rw [hx, ι₁_nerveCocone_assoc] at e'
    refine ((const_app_vertex _ _).symm.trans ((congrArg (fun φ : nerve (DeltaN.ActCell ξ)ᵒᵖ ⟶
      nerve (OrderedElements (orderedBarFunctor M)) => φ.app (op ⦋0⦌)
        (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ)))) (const_comp _ _).symm).trans e')).trans ?_
    refine ((congrArg (fun φ : nerve (DeltaN.ActCell ξ)ᵒᵖ ⟶
      nerve (OrderedElements (orderedBarFunctor M)) => φ.app (op ⦋0⦌)
        (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ)))) (const_comp _ _)).trans
      (const_app_vertex _ _)).trans ?_
    exact nerveMap_app_mk₀ _ _
  have hb : ∀ a, OrderedElements.fibreVal _ ((ι₀ ≫ h).app _ (nerveEquiv.symm a)) =
      fun _ : Fin 1 => segProd (stepFam W (places (op (Over.mk a.unop.cell)))) 0
        (a.unop.mid.shape 0).len := fun a => by
    obtain ⟨e₀, e₁, φ, hφ⟩ := ComposableArrows.mk₁_surjective
      (yonedaEquiv (CartesianMonoidalCategory.lift (const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫
        (_ ◁ stdSimplex.δ 2) ≫ G))
    obtain ⟨hco, hact⟩ := h2 (nerveEquiv.symm a)
    replace hco := (congrArg (IsCoCartesianEdge (orderedBarProj M)) hφ).mp hco
    replace hact := (congrArg (fun e => NDelta.IsActiveEdge ((orderedBarProj M).app _ e)) hφ).mp
      hact
    have hsrc : (nerve (OrderedElements (orderedBarFunctor M))).δ 1 (ComposableArrows.mk₁ φ) =
        nerveEquiv.symm ((chainFunctor I W h₁ h₂).obj (op (Over.mk a.unop.cell))) := by
      refine (congrArg ((nerve _).δ 1) hφ.symm).trans ((δ_one_component _ _).trans ?_)
      rw [← Category.assoc, ι₀_whiskerLeft_δ_two, Category.assoc, h1, ι₀_nerveCocone_assoc]
      exact (congrArg ((orderedAlg I W h₁ h₂).app (op ⦋0⦌))
        (nerveMap_app_mk₀ (DeltaN.ActCell.toOver ξ).op a)).trans (nerveMap_app_mk₀ _ _)
    have htgt : (nerve (OrderedElements (orderedBarFunctor M))).δ 0 (ComposableArrows.mk₁ φ) =
        nerveEquiv.symm (⟨op (DeltaN.corolla.{u} 1),
          OrderedElements.fibreVal _ ((ι₀ ≫ h).app _ (nerveEquiv.symm a))⟩ :
            OrderedElements (orderedBarFunctor M)) := by
      refine (congrArg ((nerve _).δ 0) hφ.symm).trans ((δ_zero_component _ _).trans ?_)
      rw [← Category.assoc, ← ι₀_whiskerLeft_δ_zero, Category.assoc, h0, ← Category.assoc]
      exact OrderedElements.eq_mk_fibreVal _ _
    obtain rfl := congrArg (fun z : (nerve (OrderedElements (orderedBarFunctor M))) _⦋0⦌ =>
      z.obj 0) hsrc
    obtain rfl := congrArg (fun z : (nerve (OrderedElements (orderedBarFunctor M))) _⦋0⦌ =>
      z.obj 0) htgt
    have hv := (OrderedElements.isCoCartesianEdge_iff _ _).1 hco
    exact hv.symm.trans (funext fun j => barMap_active φ.1.unop hact _ j)
  have key := hlub (fun _ : Fin 1 => W r s * W s t) fun a => by
    refine (hb a).trans_le fun j => ?_
    have e0 := places_cell_zero ξ a.unop
    have e1 := places_cell_last ξ a.unop
    have hle := segProd_stepFam_le_mul h₁ h₂ (places (op (Over.mk a.unop.cell)))
      (fun i => a.unop.2.2.1 0 i) (e0.trans_le hrs) (hst.trans_eq e1.symm)
    rw [e0, e1] at hle
    exact hle
  rw [OrderedElements.fibreVal_eq _ (x := x) hxv] at key
  exact key (0 : Fin 1)

/-- The composite algebras are the algebras of the chains of bimodules. -/
theorem isComposite_orderedAlg_iff :
    DeltaAlg.IsComposite (orderedBarProj M) I (orderedAlg I W h₁ h₂) ↔
      ∀ i j l, i ≤ j → j ≤ l → W i j * W j l = W i l :=
  ⟨mul_eq_of_isComposite_orderedAlg W h₁ h₂, isComposite_orderedAlg W h₁ h₂⟩

end Composite

end MonoidBar

end InfinityCat
