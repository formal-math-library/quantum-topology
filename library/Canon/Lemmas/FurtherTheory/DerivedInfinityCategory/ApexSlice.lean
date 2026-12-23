import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.DiagramCocone
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.InitialHorn
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# The simplices out of an object into a class of objects

In a differential graded nerve let `T` be an object and `P` a set of objects.  The simplices of one
dimension more with first vertex `T` and the others in `P` form a simplicial set over the full
subcategory on `P`.  An edge from `T` to an object of `P` along which all morphisms into `P` extend
is initial there.

## Main definitions and results

* `FurtherTheory.DerivedInfinityCategory.objectsIn`: the full subcategory on a set of objects.
* `FurtherTheory.DerivedInfinityCategory.apexSlice`: the simplices out of an object.
* `FurtherTheory.DerivedInfinityCategory.apexSlice.isStronglyInitial_of_isExtensionEdge`.
* `FurtherTheory.DerivedInfinityCategory.exists_isIso_of_relation`: isomorphisms from relations.
-/

universe w v u t

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.DGNerve

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The full subcategory of the differential graded nerve on a set of objects. -/
abbrev objectsIn (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] (P : Set C) :
    (dgNerve k C).Subcomplex :=
  fullSubcomplex (dgNerve k C) {x | Simplex.obj x 0 ∈ P}

/-- A simplex lies in the full subcategory when all its vertices lie in the set. -/
theorem mem_objectsIn_iff {P : Set C} {n : ℕ} (x : Simplex k C n) :
    x ∈ (objectsIn k P).obj (op ⦋n⦌) ↔ ∀ w, x.obj w ∈ P :=
  ⟨fun h w => h (SimplexCategory.const ⦋0⦌ ⦋n⦌ w), fun h _ => h _⟩

/-- Simplices of dimension zero with the same vertex are equal. -/
theorem simplex_zero_ext {x y : Simplex k C 0} (h : x.obj 0 = y.obj 0) : x = y := by
  have hobj : x.obj = y.obj := funext fun i => by rwa [Fin.fin_one_eq_zero i]
  refine Simplex.ext_rawValue hobj fun m i j c hc => ?_
  obtain rfl := Fin.fin_one_eq_zero i
  obtain rfl := Fin.fin_one_eq_zero j
  rw [rawValue_eq _ hc, rawValue_eq _ hc]
  cases m with
  | zero =>
    rw [x.f_self, y.f_self]
    exact congr_arg_heq (fun X => EnrichedDGCategory.id (k := k) X) h
  | succ m =>
    rw [x.f_eq_zero _ _ _ _ _ fun hs => hs.lt.false, y.f_eq_zero _ _ _ _ _ fun hs => hs.lt.false]
    exact zero_heq h h rfl

/-- Edges of extension correspond along equal vertices. -/
theorem isExtensionEdge_congr {X₀ X₁ Y₀ Y₁ V V' : C} (h₀ : X₀ = Y₀) (h₁ : X₁ = Y₁) (hV : V = V')
    {e : (hom (k := k) X₀ X₁).X 0} {e' : (hom (k := k) Y₀ Y₁).X 0} (he : HEq e e')
    (h : IsExtensionEdge e V) : IsExtensionEdge e' V' := by
  subst h₀ h₁ hV
  obtain rfl := eq_of_heq he
  exact h

/-- The faces of a boundary agree on their common faces. -/
theorem map_boundaryFace_comm {X : SSet.{t}} {n : ℕ}
    (σ : (∂Δ[n + 2] : SSet.{t}) ⟶ X) {j l : Fin (n + 2)} (h : j ≤ l) :
    X.map (SimplexCategory.δ l).op (SSet.yonedaEquiv (boundary.ι j.castSucc ≫ σ)) =
      X.map (SimplexCategory.δ j).op (SSet.yonedaEquiv (boundary.ι l.succ ≫ σ)) := by
  have e : stdSimplex.δ l ≫ boundary.ι.{t} j.castSucc =
      stdSimplex.δ j ≫ boundary.ι.{t} l.succ := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, boundary.ι_ι,
      boundary.ι_ι]
    exact (stdSimplex.δ_comp_δ h).symm
  refine (SSet.yonedaEquiv_naturality _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_naturality _ _).symm)
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun u => SSet.yonedaEquiv (u ≫ σ)) e

/-- The identity extended by a first vertex is the identity. -/
theorem extendFirst_id {n : ℕ} : extendFirst (OrderHom.id (α := Fin (n + 1))) = OrderHom.id :=
  OrderHom.ext _ _ (funext (Fin.cases rfl fun _ => rfl))

/-- Extensions by a first vertex compose. -/
theorem extendFirst_comp {l m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (φ : Fin (l + 1) →o Fin (m + 1)) :
    extendFirst (θ.comp φ) = (extendFirst θ).comp (extendFirst φ) :=
  OrderHom.ext _ _ (funext (Fin.cases rfl fun _ => rfl))

/-- Restriction along the identity. -/
theorem map_self {N : ℕ} (x : Simplex k C N) : x.map OrderHom.id = x :=
  Simplex.ext_of_f rfl HEq.rfl

/-- The simplices of one dimension more with first vertex `T` and the others in `P`. -/
def apexSlice (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] (P : Set C)
    (T : C) : SSet.{max u v} where
  obj n := {y : Simplex k C (n.unop.len + 1) //
    y.obj 0 = T ∧ ∀ j : Fin (n.unop.len + 1), y.obj j.succ ∈ P}
  map θ := ↾fun y => ⟨y.1.map (extendFirst θ.unop.toOrderHom), y.2.1, fun _ => y.2.2 _⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun y => Subtype.ext
    ((congrArg y.1.map extendFirst_id).trans (map_self y.1))
  map_comp θ φ := ConcreteCategory.hom_ext _ _ fun y => Subtype.ext
    (congrArg y.1.map (extendFirst_comp θ.unop.toOrderHom φ.unop.toOrderHom))

namespace apexSlice

variable {P : Set C} {T : C} {n m : ℕ}

/-- An extension at the start of a face is a face. -/
theorem extendFirst_δ (j : Fin (n + 2)) :
    extendFirst (SimplexCategory.δ j).toOrderHom = (SimplexCategory.δ j.succ).toOrderHom := by
  refine OrderHom.ext _ _ (funext fun w => ?_)
  induction w using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero j).symm
  | succ w => exact (Fin.succ_succAbove_succ j w).symm

/-- The map that forgets the first vertex. -/
def base (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] (P : Set C) (T : C) :
    apexSlice k P T ⟶ (objectsIn k P : SSet.{max u v}) where
  app _ := ↾fun y => ⟨y.1.map (Fin.succOrderEmb _).toOrderHom, (mem_objectsIn_iff _).2 y.2.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

/-- **An edge of extension is initial among the simplices out of the apex.** -/
theorem isStronglyInitial_of_isExtensionEdge {R : C} {e : (hom (k := k) T R).X 0}
    (hext : ∀ V ∈ P, IsExtensionEdge e V) (s : (apexSlice k P T) _⦋0⦌)
    (hR : Simplex.obj s.1 1 = R) (he : HEq (Simplex.rawValue s.1 0 0 1 Fin.elim0) e) :
    IsStronglyInitial s := by
  intro n σ hσ
  let z : Fin (n + 2) → (apexSlice k P T) _⦋n⦌ := fun j =>
    SSet.yonedaEquiv (boundary.ι j ≫ σ)
  let y : Fin (n + 2) → Simplex k C (n + 1) := fun j => (z j).1
  let f : ∀ (j : Fin (n + 3)) (_ : j ≠ 0), (Δ[n + 1] : SSet.{max u v}) ⟶ dgNerve k C :=
    fun j hj => SSet.yonedaEquiv.symm (y (j.pred hj))
  have hcompat : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j l hj hl hjl
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hl
    have hjl' : j < l := Fin.succ_lt_succ_iff.1 hjl
    simp only [f, Fin.pred_succ]
    refine (SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.δ l) _).trans
      (Eq.trans ?_ (SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.δ _) _).symm)
    refine congrArg SSet.yonedaEquiv.symm ?_
    show (y j).map (SimplexCategory.δ l).toOrderHom =
      (y l).map (SimplexCategory.δ _).toOrderHom
    obtain _ | n := n
    · refine simplex_zero_ext ?_
      have h1 : (j : ℕ) < l := hjl'
      obtain rfl : j = 0 := Fin.ext (show (j : ℕ) = 0 by omega)
      obtain rfl : l = 1 := Fin.ext (show (l : ℕ) = 1 by omega)
      exact (z 0).2.1.trans (z 1).2.1.symm
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjl')
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hjl')
    rw [show (j.castSucc.succ).castPred (Fin.ne_last_of_lt hjl) = j.succ from Fin.ext rfl,
      ← extendFirst_δ, ← extendFirst_δ]
    exact congrArg Subtype.val (map_boundaryFace_comm σ (Fin.le_def.2 (Nat.lt_succ_iff.1 hjl')))
  obtain ⟨σ', hσ'⟩ := hcompat.exists_desc
  have hcov : ∀ j : Fin (n + 2), Horn.Covered (0 : Fin (n + 3))
      (SimplexCategory.δ j.succ).toOrderHom := fun j =>
    ⟨j.succ, Fin.succ_ne_zero j, fun a => Fin.succAbove_ne _ a⟩
  have hval : ∀ j : Fin (n + 2),
      Horn.value σ' (SimplexCategory.δ j.succ).toOrderHom (hcov j) = y j := fun j => by
    have h := congrArg SSet.yonedaEquiv (hσ' j.succ (Fin.succ_ne_zero j))
    simp only [f, Fin.pred_succ] at h
    refine Eq.trans ?_ h
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (σ'.app (op ⦋n + 1⦌)) (Subtype.ext ?_)
    rfl
  let pair : Fin (1 + 1) →o Fin (n + 1 + 1) :=
    extendFirst (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).toOrderHom
  have hpair : (y (Fin.last (n + 1))).map pair = s.1 := by
    have key : (apexSlice k P T).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (z (Fin.last (n + 1))) =
        s := by
      rw [← hσ]
      simp only [z]
      rw [SSet.yonedaEquiv_comp, ← NatTrans.naturality_apply σ]
      refine congrArg (σ.app (op ⦋0⦌)) (Subtype.ext ?_)
      exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun w => Fin.succAbove_last_apply 0)))
    exact congrArg Subtype.val key
  have hcov₀ : Horn.Covered (0 : Fin (n + 3))
      ((SimplexCategory.δ (Fin.last (n + 1)).succ).toOrderHom.comp pair) :=
    ⟨(Fin.last (n + 1)).succ, Fin.succ_ne_zero _, fun a => Fin.succAbove_ne _ _⟩
  have hedge : Horn.value σ' _ hcov₀ = s.1 := by
    rw [← hpair, ← hval (Fin.last (n + 1)), Horn.value_map]
  let α₀ := (SimplexCategory.δ (Fin.last (n + 1)).succ).toOrderHom.comp pair
  have hα0 : α₀ 0 = 0 := Fin.succ_succAbove_zero (Fin.last (n + 1))
  have hα1 : α₀ 1 = Horn.innerVertices n 0 := by
    show (Fin.last (n + 1)).succ.succAbove (Fin.succ (0 : Fin (n + 1))) = _
    rw [Fin.succ_succAbove_succ, Fin.succAbove_last_apply]
    rfl
  have hobj₀ : Horn.vertex σ' 0 = T := by
    refine (congrArg (Horn.vertex σ') hα0).symm.trans ?_
    rw [← s.2.1, ← hedge, Horn.value_obj]
    rfl
  have hobj₁ : Horn.vertex σ' (Horn.innerVertices n 0) = R := by
    rw [← hα1, ← hR, ← hedge, Horn.value_obj]
    rfl
  have hV : Horn.vertex σ' (Fin.last (n + 2)) ∈ P := by
    have e : (SimplexCategory.δ (0 : Fin (n + 2)).succ).toOrderHom (Fin.last n).succ =
        Fin.last (n + 2) := by
      show (0 : Fin (n + 2)).succ.succAbove (Fin.last n).succ = _
      rw [Fin.succ_succAbove_succ, Fin.succAbove_zero_apply]
      rfl
    rw [← e, show Horn.vertex σ' ((SimplexCategory.δ (0 : Fin (n + 2)).succ).toOrderHom
      (Fin.last n).succ) = (y 0).obj (Fin.last n).succ from
        (congrFun ((Horn.value_obj σ' _ (hcov 0)).symm.trans (congrArg Simplex.obj (hval 0))) _)]
    exact (z 0).2.2 _
  have hv : IsExtensionEdge (Horn.initialEdge σ') (Horn.vertex σ' (Fin.last (n + 2))) := by
    refine isExtensionEdge_congr hobj₀.symm hobj₁.symm rfl (he.symm.trans ?_) (hext _ hV)
    refine (rawValue_heq hedge.symm rfl rfl rfl fun _ => rfl).trans ?_
    have hch : IsChain (0 : Fin (1 + 1)) 1 Fin.elim0 :=
      ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
    have hvv : Horn.simplex σ' α₀ hcov₀ = Horn.value σ' α₀ hcov₀ := Simplex.castObj_eq _ _ _
    refine (rawValue_heq hvv.symm rfl rfl rfl fun _ => rfl).trans
      ((heq_of_eq ((rawValue_eq _ hch).trans (Horn.chainValue_map σ' α₀ hcov₀ 0 1 _ hch).symm)).trans ?_)
    have hcv : ∀ (a a' b b' : Fin (n + 3)) (c c' : Fin 0 → Fin (n + 3)), a = a' → b = b' →
        HEq (Horn.chainValue σ' 0 a b c) (Horn.chainValue σ' 0 a' b' c') := by
      rintro a _ b _ c c' rfl rfl
      obtain rfl : c = c' := funext fun t => t.elim0
      rfl
    exact hcv _ _ _ _ _ _ hα0 hα1
  obtain ⟨w, hw⟩ := Horn.exists_initial_filler σ' hv
  have hface : ∀ j : Fin (n + 2), w.map (extendFirst (SimplexCategory.δ j).toOrderHom) = y j :=
    fun j => by rw [extendFirst_δ, hw _ (hcov j), hval]
  have hw₀ : w.obj 0 = T :=
    (congrArg w.obj (extendFirst_zero _).symm).trans
      ((congrFun (congrArg Simplex.obj (hface 0)) 0).trans (z 0).2.1)
  have hwP : ∀ j : Fin (n + 1 + 1), w.obj j.succ ∈ P := fun j => by
    obtain ⟨i, j', hj⟩ : ∃ (i : Fin (n + 2)) (j' : Fin (n + 1)),
        i.succAbove j' = j := by
      obtain ⟨i, hi⟩ := exists_ne j
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hi.symm
      exact ⟨i, j', hj'⟩
    subst hj
    rw [show w.obj (i.succAbove j').succ = (y i).obj j'.succ from
      (congrArg w.obj (extendFirst_succ (SimplexCategory.δ i).toOrderHom j').symm).trans
        (congrFun (congrArg Simplex.obj (hface i)) _)]
    exact (z i).2.2 _
  let Z : (apexSlice k P T) _⦋n + 1⦌ := ⟨w, hw₀, hwP⟩
  refine ⟨SSet.yonedaEquiv.symm Z, boundary.hom_ext fun j => ?_⟩
  rw [← Category.assoc, boundary.ι_ι]
  refine (SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.δ j) Z).trans
    (SSet.yonedaEquiv.symm_apply_eq.2 (Subtype.ext (hface j)))

end apexSlice

/-- A simplicial relation that is bijective in each dimension is an isomorphism. -/
theorem exists_isIso_of_relation {W U : SSet.{t}} (R : ∀ n : ℕ, W _⦋n⦌ → U _⦋n⦌ → Prop)
    (hmap : ∀ {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) {x : W _⦋n⦌} {y : U _⦋n⦌},
      R n x y → R m (W.map θ.op x) (U.map θ.op y))
    (hy : ∀ n x, ∃ y, R n x y) (hy' : ∀ n x y y', R n x y → R n x y' → y = y')
    (hx : ∀ n y, ∃ x, R n x y) (hx' : ∀ n x x' y, R n x y → R n x' y → x = x') :
    ∃ φ : W ⟶ U, IsIso φ ∧ ∀ n x, R n x (φ.app (op ⦋n⦌) x) := by
  choose f hf using hy
  let φ : W ⟶ U :=
    { app := fun d => ↾fun x => f d.unop.len x
      naturality := fun d e θ => ConcreteCategory.hom_ext _ _ fun x =>
        hy' e.unop.len _ _ _ (hf _ _) (hmap (m := e.unop.len) (n := d.unop.len) θ.unop (hf _ x)) }
  have : ∀ d, IsIso (φ.app d) := fun d => (isIso_iff_bijective _).2
    ⟨fun x x' h => hx' d.unop.len x x' _ (hf _ x) (by
        have h' : f d.unop.len x = f d.unop.len x' := h
        rw [h']; exact hf _ x'),
      fun y => (hx d.unop.len y).imp fun x h => hy' _ _ _ _ (hf _ x) h⟩
  exact ⟨φ, NatIso.isIso_of_isIso_app φ, fun n x => hf n x⟩

end FurtherTheory.DerivedInfinityCategory
