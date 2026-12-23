import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits
import Canon.Lemmas.InfinityCat.OrderedAction

/-!
# The bar construction of an ordered monoid acting on itself from both sides

An ordered monoid `G` acts on itself from the right by `(x, a) ↦ x * a` and from the left by
`(a, y) ↦ a * y`.  An object of the bar construction over `[k]` is a family `(x, a₁, …, aₖ, y)`.
A monotone function `H` of two variables gives a functor to `G` on it: the least value of
`H (x a₁ ⋯ aᵢ, aᵢ₊₁ ⋯ aₖ y)` over the ways `i` of cutting the family.  It inverts every
coCartesian edge exactly when `H` is balanced for the two actions.

## Main definitions and results

* `FurtherTheory.StableRelativeTensor.OrderedBar.cutMap`: the functor of the least cut.
* `FurtherTheory.StableRelativeTensor.OrderedBar.isBalancedCocontinuous_cutMap`
* `FurtherTheory.StableRelativeTensor.OrderedBar.not_inverts_cutMap`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.StableRelativeTensor.OrderedBar

open InfinityCat InfinityCat.MonoidBar
open InfinityCat.OrderedAction (actMap actFunctor proj level)

variable (G : Type u) [Monoid G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

/-- Multiplication is an ordered action of the monoid on itself. -/
theorem isOrderedSMul_self : IsOrderedSMul G G :=
  ⟨fun _ _ h _ => mul_le_mul_right h _, fun _ _ h _ => mul_le_mul_left h _⟩

attribute [local instance] isOrderedSMul_self

variable {G}

/-- The map of the right action of a monotone map: the scalars before its image multiply the
marked first entry. -/
def rightMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (v : (Fin k → G) × G) :
    (Fin m → G) × G :=
  (barMap φ v.1, v.2 * segProd v.1 0 (φ 0))

omit [LinearOrder G] [MulLeftMono G] [MulRightMono G] in
/-- The identity maps a family to itself. -/
theorem rightMap_id {k : ℕ} (v : (Fin k → G) × G) : rightMap OrderHom.id v = v := by
  refine Prod.ext (barMap_id v.1) ?_
  change v.2 * segProd v.1 0 0 = v.2
  rw [segProd_self, mul_one]

omit [LinearOrder G] [MulLeftMono G] [MulRightMono G] in
/-- The maps of the right action compose contravariantly. -/
theorem rightMap_comp {l m k : ℕ} (ψ : Fin (l + 1) →o Fin (m + 1))
    (φ : Fin (m + 1) →o Fin (k + 1)) (v : (Fin k → G) × G) :
    rightMap (φ.comp ψ) v = rightMap ψ (rightMap φ v) := by
  refine Prod.ext (barMap_comp ψ φ v.1) ?_
  change v.2 * segProd v.1 0 (φ (ψ 0)) =
    v.2 * segProd v.1 0 (φ 0) * segProd (barMap φ v.1) 0 (ψ 0)
  rw [segProd_barMap φ v.1 0 _ (Nat.zero_le _) (Fin.is_le _), mul_assoc]
  congr 1
  exact (segProd_mul v.1 (Nat.zero_le _) (Fin.le_def.1 (φ.monotone (Fin.zero_le _)))).symm

/-- The maps of the right action are monotone. -/
theorem monotone_rightMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) :
    Monotone (rightMap φ : (Fin k → G) × G → (Fin m → G) × G) :=
  fun _ _ h => ⟨monotone_barMap φ h.1, mul_le_mul' h.2 (segProd_le_segProd h.1 _ _)⟩

variable (G)

/-- The right action functor, with values in partial orders. -/
def rightFunctor : (DeltaN.{u} 1)ᵒᵖ ⥤ PartOrd.{u} where
  obj Y := PartOrd.of ((Fin (Y.unop.shape 0).len → G) × G)
  map f := PartOrd.ofHom ⟨rightMap (f.unop 0).toOrderHom, monotone_rightMap _⟩
  map_id _ := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x => rightMap_id x))
  map_comp f g := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x =>
    rightMap_comp (g.unop 0).toOrderHom (f.unop 0).toOrderHom x))

/-- Forgetting the marked entry. -/
def forgetFirst : OrderedElements (rightFunctor G) ⥤ OrderedElements (orderedBarFunctor G) where
  obj x := ⟨x.base, x.val.1⟩
  map f := ⟨f.1, f.2.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The right action of the monoidal category `G` on itself. -/
abbrev rightProj : nerve (OrderedElements (rightFunctor G)) ⟶
    nerve (OrderedElements (orderedBarFunctor G)) :=
  nerveMap (forgetFirst G)

/-- The projection of the right action preserves coCartesian edges. -/
theorem isCoCartesianEdge_rightProj (e : (nerve (OrderedElements (rightFunctor G))) _⦋1⦌)
    (he : IsCoCartesianEdge (rightProj G ≫ orderedBarProj G) e) :
    IsCoCartesianEdge (orderedBarProj G) ((rightProj G).app _ e) := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [nerveMap_app_mk₁]
  exact (OrderedElements.isCoCartesianEdge_iff _ _).2
    (congrArg Prod.fst ((OrderedElements.isCoCartesianEdge_iff _ f).1 he))

/-- The bar construction of the two regular actions. -/
noncomputable abbrev regularBar : SSet.{u} := pullback (rightProj G) (proj G G)

/-- The scalars of a vertex of the right action. -/
noncomputable def rightVal (v : (regularBar G) _⦋0⦌) : OrderedElements (rightFunctor G) :=
  nerveEquiv ((pullback.fst (rightProj G) (proj G G)).app _ v)

/-- The element of a vertex of the left action. -/
noncomputable def leftVal (v : (regularBar G) _⦋0⦌) : OrderedElements (actFunctor G G) :=
  nerveEquiv ((pullback.snd (rightProj G) (proj G G)).app _ v)

variable {G}

/-- A morphism of families in both factors of the bar construction. -/
theorem exists_morphism (e : (regularBar G) _⦋1⦌) :
    ∃ (b b' : (DeltaN.{u} 1)ᵒᵖ) (a : Fin (b.unop.shape 0).len → G)
      (a' : Fin (b'.unop.shape 0).len → G) (x x' y y' : G) (g : b ⟶ b')
      (h : (rightFunctor G).map g (a, x) ≤ (a', x'))
      (h' : (actFunctor G G).map g (a, y) ≤ (a', y')),
      rightVal G ((regularBar G).δ 1 e) = ⟨b, a, x⟩ ∧
      leftVal G ((regularBar G).δ 1 e) = ⟨b, a, y⟩ ∧
      rightVal G ((regularBar G).δ 0 e) = ⟨b', a', x'⟩ ∧
      leftVal G ((regularBar G).δ 0 e) = ⟨b', a', y'⟩ ∧
      (pullback.fst (rightProj G) (proj G G)).app _ e =
        ComposableArrows.mk₁ (show (⟨b, a, x⟩ : OrderedElements (rightFunctor G)) ⟶ ⟨b', a', x'⟩
          from ⟨g, h⟩) ∧
      (pullback.snd (rightProj G) (proj G G)).app _ e =
        ComposableArrows.mk₁ (show (⟨b, a, y⟩ : OrderedElements (actFunctor G G)) ⟶ ⟨b', a', y'⟩
          from ⟨g, h'⟩) := by
  obtain ⟨⟨b, a, x⟩, ⟨b', a', x'⟩, ⟨g, h⟩, hf⟩ :=
    ComposableArrows.mk₁_surjective ((pullback.fst (rightProj G) (proj G G)).app _ e)
  obtain ⟨⟨c, d, y⟩, ⟨c', d', y'⟩, ⟨g', h'⟩, hg⟩ :=
    ComposableArrows.mk₁_surjective ((pullback.snd (rightProj G) (proj G G)).app _ e)
  have hc : (rightProj G).app _ ((pullback.fst (rightProj G) (proj G G)).app _ e) =
      (proj G G).app _ ((pullback.snd (rightProj G) (proj G G)).app _ e) :=
    congrArg (fun φ : regularBar G ⟶ _ => φ.app (op ⦋1⦌) e) pullback.condition
  rw [hf, hg, nerveMap_app_mk₁, nerveMap_app_mk₁] at hc
  have h0 : (⟨b, a⟩ : OrderedElements (orderedBarFunctor G)) = ⟨c, d⟩ :=
    congrArg (fun s : ComposableArrows _ 1 => s.obj 0) hc
  have h1 : (⟨b', a'⟩ : OrderedElements (orderedBarFunctor G)) = ⟨c', d'⟩ :=
    congrArg (fun s : ComposableArrows _ 1 => s.obj 1) hc
  obtain ⟨rfl, rfl⟩ : b = c ∧ HEq a d := by injection h0; exact ⟨‹_›, ‹_›⟩
  obtain ⟨rfl, rfl⟩ : b' = c' ∧ HEq a' d' := by injection h1; exact ⟨‹_›, ‹_›⟩
  have hgh : (⟨g, h.1⟩ : (⟨b, a⟩ : OrderedElements (orderedBarFunctor G)) ⟶ ⟨b', a'⟩) =
      ⟨g', h'.1⟩ :=
    eq_of_heq (@congr_arg_heq (ComposableArrows (OrderedElements (orderedBarFunctor G)) 1)
      (fun s => s.obj ⟨0, by omega⟩ ⟶ s.obj ⟨1, by omega⟩) (fun s => ComposableArrows.hom s) _ _ hc)
  obtain rfl : g = g' := congrArg Subtype.val hgh
  refine ⟨b, b', a, a', x, x', y, y', g, h, h', ?_, ?_, ?_, ?_, hf, hg⟩
  all_goals
    simp only [rightVal, leftVal, δ_naturality_apply, hf, hg]
    rfl

variable (H : G → G → G)

/-- The value of a family cut at `i`. -/
def cutAt {k : ℕ} (a : Fin k → G) (x y : G) (i : Fin (k + 1)) : G :=
  H (x * segProd a 0 i) (segProd a i k * y)

/-- The least value of a family over its cuts. -/
def leastCut {k : ℕ} (a : Fin k → G) (x y : G) : G :=
  Finset.univ.inf' Finset.univ_nonempty (cutAt H a x y)

omit [LinearOrder G] [MulLeftMono G] [MulRightMono G] in
/-- A cut of the image of a family is a cut of the family. -/
theorem cutAt_map {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (a : Fin k → G) (x y : G)
    (i : Fin (m + 1)) :
    cutAt H (barMap φ a) (x * segProd a 0 (φ 0)) (segProd a (φ (Fin.last m)) k * y) i =
      cutAt H a x y (φ i) := by
  rw [cutAt, cutAt, segProd_barMap φ a 0 i (Nat.zero_le _) (Fin.is_le _),
    segProd_barMap φ a i m (Fin.is_le _) le_rfl, mul_assoc, ← mul_assoc (segProd _ _ _) _ y]
  congr 1
  · congr 1
    exact segProd_mul a (Nat.zero_le _) (Fin.le_def.1 (φ.monotone (Fin.zero_le _)))
  · congr 1
    exact segProd_mul a (Fin.le_def.1 (φ.monotone (Fin.le_last _))) (Fin.is_le _)

variable {H} (hH : ∀ x x' y y', x ≤ x' → y ≤ y' → H x y ≤ H x' y')

include hH in
/-- Along a morphism of families the least cut grows. -/
theorem leastCut_le {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (a : Fin k → G) (x y : G)
    (a' : Fin m → G) (x' y' : G) (h : rightMap φ (a, x) ≤ (a', x'))
    (h' : actMap φ (a, y) ≤ (a', y')) : leastCut H a x y ≤ leastCut H a' x' y' := by
  refine Finset.le_inf' _ _ fun i _ => (Finset.inf'_le _ (Finset.mem_univ (φ i))).trans ?_
  rw [← cutAt_map H φ a x y i]
  exact hH _ _ _ _ (mul_le_mul' h.2 (segProd_le_segProd h.1 _ _))
    (mul_le_mul' (segProd_le_segProd h.1 _ _) h'.2)

/-- A monotone function of the vertices gives a map to the nerve of a partial order. -/
def toNerve {K : SSet.{u}} (val : K _⦋0⦌ → G)
    (h : ∀ e : K _⦋1⦌, val (K.δ 1 e) ≤ val (K.δ 0 e)) : K ⟶ nerve G where
  app Δ := ↾fun σ => Monotone.functor (f := fun i : Fin (Δ.unop.len + 1) =>
    val (K.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op σ)) fun i j hij => by
      have e := h (K.map (SimplexCategory.mkOfLe i j hij).op σ)
      rw [SimplicialObject.δ, SimplicialObject.δ, ← Functor.map_comp_apply,
        ← Functor.map_comp_apply, ← op_comp, ← op_comp] at e
      have e0 : SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe i j hij =
          SimplexCategory.const ⦋0⦌ Δ.unop i := by
        ext x : 3; fin_cases x; rfl
      have e1 : SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe i j hij =
          SimplexCategory.const ⦋0⦌ Δ.unop j := by
        ext x : 3; fin_cases x; rfl
      rwa [e0, e1] at e
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun σ => ComposableArrows.ext (fun i => ?_)
      fun _ _ => Subsingleton.elim _ _
    change val (K.map _ (K.map f σ)) = val (K.map _ σ)
    rw [← Functor.map_comp_apply]
    rfl

omit [Monoid G] [MulLeftMono G] [MulRightMono G] in
/-- The value of the map to the nerve at a vertex. -/
theorem toNerve_app_vertex {K : SSet.{u}} (val : K _⦋0⦌ → G)
    (h : ∀ e : K _⦋1⦌, val (K.δ 1 e) ≤ val (K.δ 0 e)) (v : K _⦋0⦌) :
    nerveEquiv ((toNerve val h).app _ v) = val v := by
  change val (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) = val v
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext x : 3; fin_cases x; rfl, op_id,
    K.map_id]
  rfl

variable (H) in
/-- The least cut of a vertex of the bar construction. -/
noncomputable def cutVal (v : (regularBar G) _⦋0⦌) : G :=
  leastCut H (rightVal G v).val.1 (rightVal G v).val.2 (leftVal G v).val.2

include hH in
/-- The least cut grows along edges. -/
theorem cutVal_le (e : (regularBar G) _⦋1⦌) :
    cutVal H ((regularBar G).δ 1 e) ≤ cutVal H ((regularBar G).δ 0 e) := by
  obtain ⟨b, b', a, a', x, x', y, y', g, h, h', r₁, l₁, r₀, l₀, -, -⟩ := exists_morphism e
  rw [cutVal, cutVal, r₁, l₁, r₀, l₀]
  exact leastCut_le hH (g.unop 0).toOrderHom a x y a' x' y' h h'

/-- The functor of the least cut. -/
noncomputable def cutMap (hH : ∀ x x' y y', x ≤ x' → y ≤ y' → H x y ≤ H x' y') :
    regularBar G ⟶ nerve G :=
  toNerve (cutVal H) (cutVal_le hH)

/-- The two actions give a coCartesian fibration, and its coCartesian edges have coCartesian
components. -/
theorem regularBar_setting :
    IsCoCartesianFibration (barToBase (orderedBarProj G) (rightProj G) (proj G G)) ∧
      ∀ e, IsCoCartesianEdge (barToBase (orderedBarProj G) (rightProj G) (proj G G)) e →
        IsCoCartesianEdge (rightProj G ≫ orderedBarProj G)
            ((pullback.fst (rightProj G) (proj G G)).app _ e) ∧
          IsCoCartesianEdge (proj G G ≫ orderedBarProj G)
            ((pullback.snd (rightProj G) (proj G G)).app _ e) :=
  isCoCartesianFibration_and_components (OrderedElements.isCoCartesianFibration_nerveMap_π _)
    (OrderedElements.isCoCartesianFibration_nerveMap_π (rightFunctor G))
    (OrderedElements.isCoCartesianFibration_nerveMap_π (actFunctor G G))
    (isCoCartesianEdge_rightProj G) (InfinityCat.OrderedAction.isCoCartesianEdge_proj G G)
    (InfinityCat.OrderedAction.isIsofibration_proj G G)

/-- A coCartesian edge of the bar construction multiplies the scalars out of the family into its
two ends. -/
theorem exists_coCartesian_morphism {e : (regularBar G) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase (orderedBarProj G) (rightProj G) (proj G G)) e) :
    ∃ (b b' : (DeltaN.{u} 1)ᵒᵖ) (a : Fin (b.unop.shape 0).len → G) (x y : G) (g : b ⟶ b'),
      rightVal G ((regularBar G).δ 1 e) = ⟨b, a, x⟩ ∧
      leftVal G ((regularBar G).δ 1 e) = ⟨b, a, y⟩ ∧
      rightVal G ((regularBar G).δ 0 e) = ⟨b', (rightFunctor G).map g (a, x)⟩ ∧
      leftVal G ((regularBar G).δ 0 e) = ⟨b', (actFunctor G G).map g (a, y)⟩ ∧
      (barToBase (orderedBarProj G) (rightProj G) (proj G G)).app _ e =
        ComposableArrows.mk₁ g := by
  obtain ⟨hM, hN⟩ := regularBar_setting.2 e he
  obtain ⟨b, b', a, a', x, x', y, y', g, h, h', r₁, l₁, r₀, l₀, hf, hg⟩ := exists_morphism e
  rw [hf] at hM
  rw [hg] at hN
  refine ⟨b, b', a, x, y, g, r₁, l₁, r₀.trans ?_, l₀.trans ?_, ?_⟩
  · exact congrArg (fun v => (⟨b', v⟩ : OrderedElements (rightFunctor G)))
      ((OrderedElements.isCoCartesianEdge_iff (rightFunctor G) _).1 hM).symm
  · exact congrArg (fun v => (⟨b', v⟩ : OrderedElements (actFunctor G G)))
      ((OrderedElements.isCoCartesianEdge_iff (actFunctor G G) _).1 hN).symm
  · refine (congrArg ((rightProj G ≫ orderedBarProj G).app _) hf).trans ?_
    exact (congrArg ((orderedBarProj G).app _) (nerveMap_app_mk₁ _ _)).trans (nerveMap_app_mk₁ _ _)

/-- When all cuts of every family have one value, the least cut does not change along coCartesian
edges. -/
theorem isInvertibleEdge_cutMap (hbal : ∀ x a y, H (x * a) y = H x (a * y))
    {e : (regularBar G) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase (orderedBarProj G) (rightProj G) (proj G G)) e) :
    InfinityCat.IsInvertibleEdge (Edge.mk' ((cutMap hH).app _ e)) := by
  obtain ⟨b, b', a, x, y, g, r₁, l₁, r₀, l₀, -⟩ := exists_coCartesian_morphism he
  have hconst : ∀ {k : ℕ} (a : Fin k → G) (x y : G) (i : Fin (k + 1)),
      cutAt H a x y i = H (x * segProd a 0 k) y := fun {k} a x y i => by
    rw [cutAt, ← hbal, mul_assoc, segProd_mul a (Nat.zero_le _) (Fin.is_le _)]
  have heq : cutVal H ((regularBar G).δ 0 e) ≤ cutVal H ((regularBar G).δ 1 e) := by
    rw [cutVal, cutVal, r₁, l₁, r₀, l₀]
    refine Finset.le_inf' _ _ fun i _ => (Finset.inf'_le _ (Finset.mem_univ 0)).trans ?_
    exact le_of_eq ((cutAt_map H (g.unop 0).toOrderHom a x y 0).trans
      ((hconst a x y _).trans (hconst a x y i).symm))
  obtain ⟨v, w, f, hvw⟩ := ComposableArrows.mk₁_surjective ((cutMap hH).app _ e)
  rw [hvw]
  have hv : v = cutVal H ((regularBar G).δ 1 e) := by
    refine Eq.trans ?_ (toNerve_app_vertex (cutVal H) (cutVal_le hH) _)
    exact (congrArg nerveEquiv ((congrArg ((nerve G).δ 1) hvw).symm.trans
      (δ_naturality_apply (cutMap hH) 1 e).symm)).trans rfl
  have hw : w = cutVal H ((regularBar G).δ 0 e) := by
    refine Eq.trans ?_ (toNerve_app_vertex (cutVal H) (cutVal_le hH) _)
    exact (congrArg nerveEquiv ((congrArg ((nerve G).δ 0) hvw).symm.trans
      (δ_naturality_apply (cutMap hH) 0 e).symm)).trans rfl
  have : IsIso f := ⟨⟨homOfLE (hw.le.trans (heq.trans hv.ge)), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩
  exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk f) rfl (isInvertibleEdge_edgeMk_of_isIso f)

end FurtherTheory.StableRelativeTensor.OrderedBar
