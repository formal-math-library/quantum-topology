import Canon.Published2.SegalSpace.Chains
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.PathArrow
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Chains of arrows, one arrow at a time

A chain of `m + 2` arrows of a simplicial space is a chain of `m + 1` arrows, one more arrow, and a
path from the target of the chain to the source of the arrow: the space of chains is an iterated
homotopy fibre product.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Published2

variable {X : SimplicialObject SSet.{u}} {m : ℕ} {n : SimplexCategoryᵒᵖ}

/-- A chain without its last arrow. -/
def ArrowChain.init (c : ArrowChain X (m + 1) n) : ArrowChain X m n where
  arrow i := c.arrow i.castSucc
  path i := c.path i.castSucc
  path_start i := c.path_start i.castSucc
  path_end i := c.path_end i.castSucc

/-- A chain followed by one more arrow `e`, along a path `p` from the target of the chain to the
source of `e`. -/
def ArrowChain.snoc (c : ArrowChain X m n) (e : (X _⦋1⦌).obj n) (p : (pathSpace (X _⦋0⦌)).obj n)
    (h₀ : (pathSpace.ev _ 0).app n p = (X.δ 0).app n (c.arrow (Fin.last m)))
    (h₁ : (pathSpace.ev _ 1).app n p = (X.δ 1).app n e) : ArrowChain X (m + 1) n where
  arrow := Fin.snoc (α := fun _ ↦ (X _⦋1⦌).obj n) c.arrow e
  path := Fin.snoc (α := fun _ ↦ (pathSpace (X _⦋0⦌)).obj n) c.path p
  path_start i := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa using h₀
    · simpa using c.path_start i
  path_end i := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa using h₁
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact c.path_end i

namespace chainSpace

variable (X m)

/-- The map to the space of chains that forgets the last arrow. -/
def init : chainSpace X (m + 1) ⟶ chainSpace X m where
  app n := ↾fun c : ArrowChain X (m + 1) n ↦ c.init
  naturality _ _ _ := rfl

/-- The last arrow of a chain. -/
def last : chainSpace X m ⟶ X _⦋1⦌ where
  app n := ↾fun c : ArrowChain X m n ↦ c.arrow (Fin.last m)
  naturality _ _ _ := rfl

/-- The last path of a chain. -/
def lastPath : chainSpace X (m + 1) ⟶ pathSpace (X _⦋0⦌) where
  app n := ↾fun c : ArrowChain X (m + 1) n ↦ c.path (Fin.last m)
  naturality _ _ _ := rfl

/-- A chain of `m + 2` arrows, as a chain of `m + 1` arrows with one more arrow. -/
def toHoPullback : chainSpace X (m + 1) ⟶ hoPullback (target X m) (X.δ 1) :=
  hoPullback.mk (init X m) (last X (m + 1)) (lastPath X m)
    (by ext n c; exact (ArrowChain.path_start c (Fin.last m)).symm)
    (by ext n c; exact (ArrowChain.path_end c (Fin.last m)).symm)

/-- The space of chains of `m + 2` arrows is a fibre product: such a chain is given by the chain of
its first `m + 1` arrows, its last arrow, and its last path. -/
theorem isPullback : IsPullback (CartesianMonoidalCategory.lift (init X m) (last X (m + 1)))
    (lastPath X m)
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _ ≫ target X m)
      (CartesianMonoidalCategory.snd _ _ ≫ X.δ 1))
    (CartesianMonoidalCategory.lift (pathSpace.ev _ 0) (pathSpace.ev _ 1)) := by
  refine .of_forall_isPullback_app fun n ↦ ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext c
    exact Prod.ext (ArrowChain.path_start c (Fin.last m)).symm
      (ArrowChain.path_end c (Fin.last m)).symm
  · rintro c d ⟨h, h'⟩
    have h₁ : ArrowChain.init c = ArrowChain.init d := congrArg Prod.fst h
    have h₂ : ArrowChain.arrow c (Fin.last _) = ArrowChain.arrow d (Fin.last _) :=
      congrArg Prod.snd h
    exact ArrowChain.ext (funext (Fin.lastCases h₂ (congrFun (congrArg ArrowChain.arrow h₁))))
      (funext (Fin.lastCases h' (congrFun (congrArg ArrowChain.path h₁))))
  · rintro ⟨c, e⟩ p h
    refine ⟨ArrowChain.snoc c e p (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm, ?_, ?_⟩
    · refine Prod.ext (ArrowChain.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) ?_
      · exact Fin.snoc_castSucc (α := fun _ ↦ (X _⦋1⦌).obj n) _ _ _
      · exact Fin.snoc_castSucc (α := fun _ ↦ (pathSpace (X _⦋0⦌)).obj n) _ _ _
      · exact Fin.snoc_last (α := fun _ ↦ (X _⦋1⦌).obj n) _ _
    · exact Fin.snoc_last (α := fun _ ↦ (pathSpace (X _⦋0⦌)).obj n) _ _

/-- The space of chains of `m + 2` arrows is the homotopy fibre product over `X₀` of the space of
chains of `m + 1` arrows and the space of arrows. -/
theorem isIso_toHoPullback : IsIso (toHoPullback X m) := by
  have : toHoPullback X m = (isPullback X m).isoPullback.hom := Limits.pullback.hom_ext
    ((Limits.pullback.lift_fst _ _ _).trans (IsPullback.isoPullback_hom_fst _).symm)
    ((Limits.pullback.lift_snd _ _ _).trans (IsPullback.isoPullback_hom_snd _).symm)
  rw [this]
  exact (isPullback X m).isoPullback.isIso_hom

/-- The first component of a chain of `m + 2` arrows is the chain without its last arrow. -/
@[reassoc (attr := simp)]
theorem toHoPullback_fst : toHoPullback X m ≫ hoPullback.fst _ _ = init X m :=
  hoPullback.mk_fst _ _ _ _ _

/-- The second component of a chain of `m + 2` arrows is its last arrow. -/
@[reassoc (attr := simp)]
theorem toHoPullback_snd : toHoPullback X m ≫ hoPullback.snd _ _ = last X (m + 1) :=
  hoPullback.mk_snd _ _ _ _ _

/-- The third component of a chain of `m + 2` arrows is its last path. -/
@[reassoc (attr := simp)]
theorem toHoPullback_path : toHoPullback X m ≫ hoPullback.path _ _ = lastPath X m :=
  hoPullback.mk_path _ _ _ _ _

/-- The target of a chain is the target of its last arrow. -/
@[reassoc (attr := simp)]
theorem last_target : last X m ≫ X.δ 0 = target X m := rfl

end chainSpace

variable (X m)

/-- The Segal map of a simplex without its last edge is that of its front face. -/
theorem segalMap_init : segalMap X (m + 1) ≫ chainSpace.init X m =
    X.map (SimplexCategory.subinterval (n := m + 1 + 1) 0 (m + 1) (by omega)).op ≫
      segalMap X m := by
  have h : ∀ i : Fin (m + 1), SimplexCategory.mkOfSucc i.castSucc =
      SimplexCategory.mkOfSucc i ≫
        SimplexCategory.subinterval (n := m + 1 + 1) 0 (m + 1) (by omega) := fun i ↦ by
    ext j; fin_cases j <;> rfl
  have h' : ∀ i : Fin m, SimplexCategory.const ⦋0⦌ ⦋m + 1 + 1⦌ i.castSucc.succ.castSucc =
      SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i.succ.castSucc ≫
        SimplexCategory.subinterval (n := m + 1 + 1) 0 (m + 1) (by omega) := fun i ↦ by
    ext j; fin_cases j; rfl
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ArrowChain.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · change (X.map (SimplexCategory.mkOfSucc i.castSucc).op).app n x = _
    rw [h, op_comp, X.map_comp]
    rfl
  · change (X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1 + 1⦌ i.castSucc.succ.castSucc).op ≫
      pathSpace.const _).app n x = _
    rw [h', op_comp, X.map_comp]
    rfl

/-- The last arrow of the Segal map of a simplex is its last edge. -/
theorem segalMap_last : segalMap X m ≫ chainSpace.last X m =
    X.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op := by
  have h : SimplexCategory.mkOfSucc (Fin.last m) =
      SimplexCategory.subinterval (n := m + 1) m 1 le_rfl := by
    ext j
    fin_cases j
    exacts [(Nat.zero_add m).symm, Nat.add_comm m 1]
  rw [← h]
  rfl

/-- The last path of the Segal map of a simplex is the constant path at its last but one vertex,
where its front face ends. -/
theorem segalMap_lastPath : segalMap X (m + 1) ≫ chainSpace.lastPath X m =
    (segalMap X (m + 1) ≫ chainSpace.init X m ≫ chainSpace.target X m) ≫ pathSpace.const _ := by
  have h : segalMap X (m + 1) ≫ chainSpace.lastPath X m =
      X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1 + 1⦌ (Fin.last m).succ.castSucc).op ≫
        pathSpace.const _ := rfl
  have h' : chainSpace.init X m ≫ chainSpace.target X m =
      chainSpace.lastPath X m ≫ pathSpace.ev _ 0 := by
    ext n c
    exact (ArrowChain.path_start c (Fin.last m)).symm
  rw [h', ← Category.assoc, h, Category.assoc (X.map _), pathSpace.const_ev, Category.comp_id]

/-- The Segal map of an arrow is the chain of this one arrow. -/
theorem segalMap_zero_last : segalMap X 0 ≫ chainSpace.last X 0 = 𝟙 (X _⦋1⦌) := by
  have h : SimplexCategory.mkOfSucc (0 : Fin 1) = 𝟙 ⦋1⦌ := by
    ext i; fin_cases i <;> rfl
  change X.map (SimplexCategory.mkOfSucc (0 : Fin 1)).op = 𝟙 _
  rw [h]
  exact X.map_id _

/-- A chain of one arrow is an arrow. -/
theorem isIso_segalMap_zero : IsIso (segalMap X 0) := by
  have h' := segalMap_zero_last X
  refine ⟨chainSpace.last X 0, h', ?_⟩
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
  refine ArrowChain.ext (funext fun i ↦ ?_) (funext fun i ↦ i.elim0)
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h' n) (ArrowChain.arrow c 0)

variable {X m} in
/-- Adding one arrow to the chains of a space `P` that is isomorphic to the space of chains. -/
theorem chainSpace.exists_iso_succ {P : SSet.{u}} {t : P ⟶ X _⦋0⦌} {s : X _⦋m + 1⦌ ⟶ P}
    (e : P ≅ chainSpace X m) (he : e.hom ≫ chainSpace.target X m = t)
    (he' : s ≫ e.hom = segalMap X m) {d₁ d₀ : X _⦋1⦌ ⟶ X _⦋0⦌} (h₁ : d₁ = X.δ 1) (h₀ : d₀ = X.δ 0)
    (w : (X.map (SimplexCategory.subinterval (n := m + 1 + 1) 0 (m + 1) (by omega)).op ≫ s) ≫ t =
      X.map (SimplexCategory.subinterval (n := m + 1 + 1) (m + 1) 1 le_rfl).op ≫ d₁) :
    ∃ e' : hoPullback t d₁ ≅ chainSpace X (m + 1),
      e'.hom ≫ chainSpace.target X (m + 1) = hoPullback.snd t d₁ ≫ d₀ ∧
        hoPullback.lift w ≫ e'.hom = segalMap X (m + 1) := by
  subst he h₁ h₀
  have := chainSpace.isIso_toHoPullback X m
  let φ := hoPullback.map (f := e.hom ≫ chainSpace.target X m) (f' := chainSpace.target X m)
    (g := X.δ 1) (g' := X.δ 1) e.hom (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : IsIso φ := hoPullback.isIso_map _ _ _ _ _
  refine ⟨asIso φ ≪≫ (asIso (chainSpace.toHoPullback X m)).symm, ?_, ?_⟩
  · have : chainSpace.target X (m + 1) =
        chainSpace.toHoPullback X m ≫ hoPullback.snd _ _ ≫ X.δ 0 := by
      rw [chainSpace.toHoPullback_snd_assoc, chainSpace.last_target]
    rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, this, Category.assoc,
      IsIso.inv_hom_id_assoc, hoPullback.map_snd_assoc, Category.id_comp]
  · rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, ← Category.assoc, IsIso.comp_inv_eq]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [φ, segalMap_init, he']
    · simp [φ, segalMap_last]
    · rw [Category.assoc, Category.assoc, chainSpace.toHoPullback_path, segalMap_lastPath,
        hoPullback.map_path, hoPullback.lift_path_assoc, ← Category.assoc (segalMap X (m + 1)),
        segalMap_init, ← he']
      simp

end Published2
