import Canon.HigherCat.Adjoints
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationHoCat
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.ChainEdges
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals give adjoints in the bisimplicial space of chains

The classification diagrams of the categories of chains in a monoidal category form a bisimplicial
space whose 1-morphisms are the chains with one step.  An exact pairing gives a chain of four steps
that presents an adjunction.

## Main definitions

* `HigherFusion.chainCells M`: the bisimplicial space.

## Main results

* `HigherFusion.isAdjointPair_chainCells`: an exact pairing of the values on the step gives an
  adjoint pair.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram.HalfDualizableTarget (isoNerveIncl_app_map isoNerveEdge_id
  isoNerveMap_app_edge)

noncomputable section

namespace HigherFusion

section Arrows

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- The arrow of the classification diagram of a morphism. -/
abbrev nerveArrow {a b : C} (f : a ⟶ b) : HoArrow (isoNerve C) :=
  HoArrow.ofEdge (isoNerveEdge f)

/-- The arrow of an identity is an identity. -/
theorem nerveArrow_id (a : C) : nerveArrow (𝟙 a) = HoArrow.id (isoNervePoint a) :=
  (congrArg HoArrow.ofEdge (isoNerveEdge_id a)).trans (HoArrow.id_eq_ofEdge _).symm

/-- It starts at the source. -/
theorem src_nerveArrow {a b : C} (f : a ⟶ b) : (nerveArrow f).src = isoNervePoint a :=
  edgeSource_isoNerveEdge f

/-- It ends at the target. -/
theorem tgt_nerveArrow {a b : C} (f : a ⟶ b) : (nerveArrow f).tgt = isoNervePoint b :=
  edgeTarget_isoNerveEdge f

/-- Functors carry arrows to arrows. -/
theorem map_nerveArrow (F : C ⥤ D) {a b : C} (f : a ⟶ b) :
    (nerveArrow f).map (isoNerveMap F) = nerveArrow (F.map f) :=
  (HoArrow.map_ofEdge (isoNerveMap F) (isoNerveEdge f)).trans
    (congrArg HoArrow.ofEdge (isoNerveMap_app_edge F f))

/-- Composites give composites. -/
theorem isComposite_nerveArrow {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    HoArrow.IsComposite (nerveArrow f) (nerveArrow g) (nerveArrow (f ≫ g)) := by
  let t := ((isoNerveIncl C).app (op ⦋2⦌)).app (op ⦋0⦌) (ComposableArrows.mk₂ f g)
  have h : ∀ (i : Fin 3) {x y : C} (k : x ⟶ y),
      (nerve C).δ i (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ k →
        ((isoNerve C).δ i).app (op ⦋0⦌) t = isoNerveEdge k := fun i _ _ k hk =>
    (isoNerveIncl_app_map (SimplexCategory.δ i) _).trans (congrArg _ hk)
  have := HoArrow.isComposite_of_triangle t
  rwa [h 2 f (nerve.δ₂_mk₂_eq f g), h 0 g (nerve.δ₀_mk₂_eq f g),
    h 1 (f ≫ g) (nerve.δ₁_mk₂_eq f g)] at this

/-- Isomorphisms give invertible arrows. -/
theorem isIso_nerveArrow {a b : C} (e : a ≅ b) : (nerveArrow e.hom).IsIso := by
  refine ⟨⟨nerveArrow e.inv, ?_⟩, ⟨nerveArrow e.inv, ?_⟩⟩
  · rw [src_nerveArrow, ← nerveArrow_id, ← e.hom_inv_id]
    exact isComposite_nerveArrow _ _
  · rw [tgt_nerveArrow, ← nerveArrow_id, ← e.inv_hom_id]
    exact isComposite_nerveArrow _ _

/-- Arrows that meet at equal objects compose. -/
theorem isComposite_nerveArrow_eqToHom {a b b' c : C} (f : a ⟶ b) (g : b' ⟶ c) (h : b = b') :
    HoArrow.IsComposite (nerveArrow f) (nerveArrow g) (nerveArrow (f ≫ eqToHom h ≫ g)) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact isComposite_nerveArrow f g

/-- Inverse morphisms compose to the identity of the source. -/
theorem isComposite_id_src {a b : C} {f : a ⟶ b} {g : b ⟶ a} (h : f ≫ g = 𝟙 a) :
    HoArrow.IsComposite (nerveArrow f) (nerveArrow g) (HoArrow.id (nerveArrow f).src) := by
  rw [src_nerveArrow, ← nerveArrow_id, ← h]
  exact isComposite_nerveArrow f g

/-- Inverse morphisms compose to the identity of the target. -/
theorem isComposite_id_tgt {a b : C} {f : a ⟶ b} {g : b ⟶ a} (h : g ≫ f = 𝟙 b) :
    HoArrow.IsComposite (nerveArrow g) (nerveArrow f) (HoArrow.id (nerveArrow f).tgt) := by
  rw [tgt_nerveArrow, ← nerveArrow_id, ← h]
  exact isComposite_nerveArrow g f

end Arrows

variable {M : Type} [SmallCategory M] [MonoidalCategory M]

variable (M) in
/-- The classification diagrams of chains, restricted along the operators. -/
def chainCells : SimplicialObject (SimplicialObject SSet.{0}) where
  obj a := isoNerve (Chain M a.unop)
  map θ := isoNerveMap (Chain.restrict θ.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

section Zigzags

variable {a b a' b' w₁ w₂ w₃ x₁₃ x₀₂ : M}

/-- The copy of a unit. -/
theorem unit_copy (u₁ : 𝟙_ M ≅ w₁) (u₃ : 𝟙_ M ≅ w₃) (η : 𝟙_ M ⟶ x₁₃) :
    (u₃.inv ≫ u₁.hom) ≫ 𝟙 w₁ ≫ u₁.inv ≫ η = u₃.inv ≫ η := by
  simp

/-- The copy of a counit. -/
theorem counit_copy {x₂₄ : M} (p : b' ≅ b) (q : a' ≅ a) (m : b' ⊗ a ≅ x₀₂) (m' : b ⊗ a' ≅ x₂₄)
    (d : b ⊗ a ⟶ 𝟙_ M) (u₂ : 𝟙_ M ≅ w₂) :
    (m'.inv ≫ (p.inv ⊗ₘ q.hom) ≫ m.hom) ≫ 𝟙 x₀₂ ≫ m.inv ≫ p.hom ▷ a ≫ d ≫ u₂.hom =
      m'.inv ≫ b ◁ q.hom ≫ d ≫ u₂.hom := by
  simp [MonoidalCategory.tensorHom_def']

/-- The first composite of the triangle identities, with a copy of the first object. -/
theorem zigzag_left {x₁₄ x₂₄ : M} (c : 𝟙_ M ⟶ a ⊗ b) (d : b ⊗ a ⟶ 𝟙_ M) (q : a' ≅ a)
    (u₂ : 𝟙_ M ≅ w₂) (u₃ : 𝟙_ M ≅ w₃) (m₃₄ : w₃ ⊗ a' ≅ a') (m₁₂ : a ⊗ w₂ ≅ a)
    (m₁₃ : a ⊗ b ≅ x₁₃) (m₁₄ : x₁₃ ⊗ a' ≅ x₁₄) (m₂₄ : b ⊗ a' ≅ x₂₄) (n₁₄ : a ⊗ x₂₄ ≅ x₁₄)
    (hu₃ : u₃.hom ▷ a' ≫ m₃₄.hom = (λ_ a').hom) (hu₂ : a ◁ u₂.hom ≫ m₁₂.hom = (ρ_ a).hom)
    (ha : m₁₃.hom ▷ a' ≫ m₁₄.hom = (α_ a b a').hom ≫ a ◁ m₂₄.hom ≫ n₁₄.hom) :
    q.inv ≫ 𝟙 a' ≫ (m₃₄.inv ≫ ((u₃.inv ≫ c ≫ m₁₃.hom) ⊗ₘ 𝟙 a') ≫ m₁₄.hom) ≫ 𝟙 x₁₄ ≫
      n₁₄.inv ≫ (𝟙 a ⊗ₘ (m₂₄.inv ≫ b ◁ q.hom ≫ d ≫ u₂.hom)) ≫ m₁₂.hom =
        (λ_ a).inv ≫ c ▷ a ≫ (α_ a b a).hom ≫ a ◁ d ≫ (ρ_ a).hom := by
  have h₃ : m₃₄.inv ≫ u₃.inv ▷ a' = (λ_ a').inv := by
    rw [Iso.inv_comp_eq, ← cancel_epi (u₃.hom ▷ a'), reassoc_of% hu₃]
    simp
  have h₄ : m₁₃.hom ▷ a' ≫ m₁₄.hom ≫ n₁₄.inv = (α_ a b a').hom ≫ a ◁ m₂₄.hom := by
    rw [reassoc_of% ha, Iso.hom_inv_id, Category.comp_id]
  simp only [tensorHom_id, id_tensorHom, Category.id_comp, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h₃, reassoc_of% h₄, hu₂, whiskerLeft_hom_inv_assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The second composite of the triangle identities, with a copy of the second object. -/
theorem zigzag_right {x₀₃ : M} (c : 𝟙_ M ⟶ a ⊗ b) (d : b ⊗ a ⟶ 𝟙_ M) (p : b' ≅ b)
    (u₁ : 𝟙_ M ≅ w₁) (u₂ : 𝟙_ M ≅ w₂) (m₀₁ : b' ⊗ w₁ ≅ b') (m₂₃ : w₂ ⊗ b ≅ b)
    (m₁₃ : a ⊗ b ≅ x₁₃) (n₀₃ : b' ⊗ x₁₃ ≅ x₀₃) (m₀₂ : b' ⊗ a ≅ x₀₂) (m₀₃ : x₀₂ ⊗ b ≅ x₀₃)
    (hu₁ : b' ◁ u₁.hom ≫ m₀₁.hom = (ρ_ b').hom) (hu₂ : u₂.hom ▷ b ≫ m₂₃.hom = (λ_ b).hom)
    (ha : m₀₂.hom ▷ b ≫ m₀₃.hom = (α_ b' a b).hom ≫ b' ◁ m₁₃.hom ≫ n₀₃.hom) :
    ((m₀₁.inv ≫ (𝟙 b' ⊗ₘ (u₁.inv ≫ c ≫ m₁₃.hom)) ≫ n₀₃.hom) ≫ 𝟙 x₀₃ ≫
      m₀₃.inv ≫ ((m₀₂.inv ≫ p.hom ▷ a ≫ d ≫ u₂.hom) ⊗ₘ 𝟙 b) ≫ m₂₃.hom) ≫ 𝟙 b ≫ p.inv =
        p.hom ≫ ((ρ_ b).inv ≫ b ◁ c ≫ (α_ b a b).inv ≫ d ▷ b ≫ (λ_ b).hom) ≫ p.inv := by
  have h₁ : m₀₁.inv ≫ b' ◁ u₁.inv = (ρ_ b').inv := by
    rw [Iso.inv_comp_eq, ← cancel_epi (b' ◁ u₁.hom), reassoc_of% hu₁]
    simp
  have h₂ : n₀₃.hom ≫ m₀₃.inv ≫ m₀₂.inv ▷ b = b' ◁ m₁₃.inv ≫ (α_ b' a b).inv := by
    rw [← cancel_epi (b' ◁ m₁₃.hom), ← cancel_epi (α_ b' a b).hom, ← reassoc_of% ha]
    simp
  simp only [tensorHom_id, id_tensorHom, Category.id_comp, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, whiskerLeft_hom_inv_assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc, reassoc_of% hu₂]

end Zigzags

namespace chainCells

/-- The step of a chain with one step. -/
theorem zero_le_one : (0 : Fin (⦋1⦌.len + 1)) ≤ 1 := by decide

/-- Arrows of chains with one step agree when their values on the step do. -/
theorem nerveArrow_congr {a b a' b' : Chain M ⦋1⦌} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (h : HEq (f.app zero_le_one) (g.app zero_le_one)) :
    nerveArrow f = nerveArrow g := by
  subst ha hb
  rw [show f = g from Chain.hom_ext fun {_ _} h' => Chain.app_eq_of_edges (fun r => by
    obtain rfl : r = 0 := Subsingleton.elim _ _
    exact eq_of_heq h) h']

/-- Composites of arrows of chains with one step are read on the step. -/
theorem isComposite_of_app {a b b' c a' c' : Chain M ⦋1⦌} {f : a ⟶ b} {g : b' ⟶ c}
    {k : a' ⟶ c'} (ha : a = a') (hb : b = b') (hc : c = c')
    (h : HEq (f.app zero_le_one ≫ eqToHom (congrArg (fun X => Chain.obj X zero_le_one) hb) ≫
      g.app zero_le_one) (k.app zero_le_one)) :
    HoArrow.IsComposite (nerveArrow f) (nerveArrow g) (nerveArrow k) := by
  subst hb
  rw [eqToHom_refl, Category.id_comp] at h
  rw [← nerveArrow_congr (f := f ≫ g) ha hc h]
  exact isComposite_nerveArrow f g

/-- A morphism of chains with two steps from its values on the steps. -/
theorem exists_hom_two {s t : Chain M ⦋2⦌}
    (f : s.obj (show (0 : Fin 3) ≤ 1 by decide) ⟶ t.obj (show (0 : Fin 3) ≤ 1 by decide))
    (g : s.obj (show (1 : Fin 3) ≤ 2 by decide) ⟶ t.obj (show (1 : Fin 3) ≤ 2 by decide)) :
    ∃ φ : s ⟶ t, φ.app (show (0 : Fin 3) ≤ 1 by decide) = f ∧
      φ.app (show (1 : Fin 3) ≤ 2 by decide) = g ∧
      φ.app (show (0 : Fin 3) ≤ 2 by decide) =
        (s.mul (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)).inv ≫
          (f ⊗ₘ g) ≫
            (t.mul (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)).hom := by
  obtain ⟨φ, hφ⟩ := Chain.exists_hom_edges (X := s) (Y := t) (Fin.cons f (Fin.cons g finZeroElim))
  have h₀ : φ.app (show (0 : Fin 3) ≤ 1 by decide) = f := congrFun hφ 0
  have h₁ : φ.app (show (1 : Fin 3) ≤ 2 by decide) = g := congrFun hφ 1
  refine ⟨φ, h₀, h₁, ?_⟩
  rw [← h₀, ← h₁]
  exact (Iso.eq_inv_comp _).2 (φ.mul_app _ _)

/-- An identity arrow of a chain with one step. -/
theorem id_eq_nerveArrow {a b e : Chain M ⦋1⦌} {f : a ⟶ b} (ha : a = e) (hb : b = e)
    (h : HEq (f.app zero_le_one) (𝟙 (e.obj zero_le_one))) :
    nerveArrow f = HoArrow.id (isoNervePoint e) := by
  rw [← nerveArrow_id]
  exact nerveArrow_congr ha hb h

/-- A face of a vertex. -/
theorem map_point {m n : SimplexCategory} (θ : m ⟶ n) (X : Chain M n) :
    (((chainCells M).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) (isoNervePoint X) =
      isoNervePoint ((Chain.restrict θ).obj X) :=
  isoNerveMap_app_isoNervePoint (Chain.restrict θ) X

/-- The value of an equality of chains on an interval. -/
theorem app_eqToHom {n : SimplexCategory} {X Y : Chain M n} (e : X = Y) {i j : Fin (n.len + 1)}
    (h : i ≤ j) : (eqToHom e).app h = eqToHom (congrArg (fun Z => Chain.obj Z h) e) := by
  subst e
  rfl

variable (W : Chain M ⦋4⦌)

/-- An edge of a face is the edge of the same vertices. -/
theorem face_eq {m n : SimplexCategory} (δ : m ⟶ n) (θ : n ⟶ ⦋4⦌) (θ' : m ⟶ ⦋4⦌)
    (h : ∀ i, θ.toOrderHom (δ.toOrderHom i) = θ'.toOrderHom i) :
    (Chain.restrict δ).obj ((Chain.restrict θ).obj W) = (Chain.restrict θ').obj W := by
  obtain rfl : δ ≫ θ = θ' := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
  rfl

/-- Two faces with the same vertices are equal. -/
theorem face_eq_face {m n n' : SimplexCategory} (δ : m ⟶ n) (θ : n ⟶ ⦋4⦌) (δ' : m ⟶ n')
    (θ' : n' ⟶ ⦋4⦌) (h : ∀ i, θ.toOrderHom (δ.toOrderHom i) = θ'.toOrderHom (δ'.toOrderHom i)) :
    (Chain.restrict δ).obj ((Chain.restrict θ).obj W) =
      (Chain.restrict δ').obj ((Chain.restrict θ').obj W) :=
  face_eq W δ θ (δ' ≫ θ') h

/-- The triangle of a chain of four steps. -/
abbrev tri (a b c : Fin 5) : Chain M ⦋2⦌ :=
  (Chain.restrict (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left)).obj W

/-- The edge of a chain of four steps. -/
abbrev edge (a b : Fin 5) : Chain M ⦋1⦌ :=
  (Chain.restrict (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left)).obj W

/-- A chain of four steps with a pairing of its middle steps, repeated outside, presents an
adjunction. -/
theorem isAdjunctionCell (c : 𝟙_ M ⟶ W.obj (show (1 : Fin 5) ≤ 2 by decide) ⊗
      W.obj (show (2 : Fin 5) ≤ 3 by decide))
    (d : W.obj (show (2 : Fin 5) ≤ 3 by decide) ⊗ W.obj (show (1 : Fin 5) ≤ 2 by decide) ⟶ 𝟙_ M)
    (hl : (λ_ _).inv ≫ c ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ d ≫ (ρ_ _).hom = 𝟙 _)
    (hr : (ρ_ _).inv ≫ _ ◁ c ≫ (α_ _ _ _).inv ≫ d ▷ _ ≫ (λ_ _).hom = 𝟙 _)
    (p : W.obj (show (0 : Fin 5) ≤ 1 by decide) ≅ W.obj (show (2 : Fin 5) ≤ 3 by decide))
    (q : W.obj (show (3 : Fin 5) ≤ 4 by decide) ≅ W.obj (show (1 : Fin 5) ≤ 2 by decide)) :
    AdmitsAdjoints.IsAdjunctionCell (chainCells M) (isoNervePoint W) := by
  refine (unitCounitCell_iff_adjunctionArrows _).2 ?_
  let η := (W.unit 1).inv ≫ c ≫
    (W.mul (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide)).hom
  let η' := (W.unit 3).inv ≫ c ≫
    (W.mul (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide)).hom
  let ε := (W.mul (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 2 by decide)).inv ≫
    p.hom ▷ _ ≫ d ≫ (W.unit 2).hom
  let ε' := (W.mul (show (2 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide)).inv ≫
    _ ◁ q.hom ≫ d ≫ (W.unit 2).hom
  obtain ⟨A, hA₀, hA₁, hA⟩ := exists_hom_two (s := tri W 3 3 4) (t := tri W 1 3 4) η' (𝟙 _)
  obtain ⟨B, hB₀, hB₁, hB⟩ := exists_hom_two (s := tri W 1 2 4) (t := tri W 1 2 2) (𝟙 _) ε'
  obtain ⟨C, hC₀, hC₁, hC⟩ := exists_hom_two (s := tri W 0 1 1) (t := tri W 0 1 3) (𝟙 _) η
  obtain ⟨D, hD₀, hD₁, hD⟩ := exists_hom_two (s := tri W 0 2 3) (t := tri W 2 2 3) ε (𝟙 _)
  obtain ⟨T, hT₀, hT₁, hT⟩ := exists_hom_two (s := tri W 0 1 2) (t := tri W 2 3 4) p.hom q.inv
  obtain ⟨T', hT'₀, hT'₁, hT'⟩ := exists_hom_two (s := tri W 2 3 4) (t := tri W 0 1 2) p.inv q.hom
  have hTT : ∀ {s t : Chain M ⦋2⦌} (u : s ⟶ t) (v : t ⟶ s),
      u.app (show (0 : Fin 3) ≤ 1 by decide) ≫ v.app (show (0 : Fin 3) ≤ 1 by decide) = 𝟙 _ →
      u.app (show (1 : Fin 3) ≤ 2 by decide) ≫ v.app (show (1 : Fin 3) ≤ 2 by decide) = 𝟙 _ →
        u ≫ v = 𝟙 s := fun u v h₀ h₁ => Chain.hom_ext fun h => Chain.app_eq_of_edges
      (fun r => Fin.cases h₀ (Fin.cases h₁ finZeroElim) r) h
  have hu : T'.app (le_refl (1 : Fin 3)) = (W.unit 3).inv ≫ (W.unit 1).hom :=
    (Iso.eq_inv_comp _).2 (T'.unit_app 1)
  refine ⟨nerveArrow A, nerveArrow B, nerveArrow C, nerveArrow D, nerveArrow T, nerveArrow T',
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 10 first
    | exact (src_nerveArrow _).trans (map_point _ W).symm
    | exact (tgt_nerveArrow _).trans (map_point _ W).symm
  · exact isComposite_id_src (hTT T T' (by rw [hT₀, hT'₀]; exact p.hom_inv_id)
      (by rw [hT₁, hT'₁]; exact q.inv_hom_id))
  · exact isComposite_id_tgt (hTT T' T (by rw [hT₀, hT'₀]; exact p.inv_hom_id)
      (by rw [hT₁, hT'₁]; exact q.hom_inv_id))
  · refine (map_nerveArrow _ A).trans ((id_eq_nerveArrow (e := edge W 3 4) ?_ ?_ ?_).trans
      (congrArg _ (map_point _ W).symm))
    · exact face_eq W _ _ _ (fun i => by fin_cases i <;> rfl)
    · exact face_eq W _ _ _ (fun i => by fin_cases i <;> rfl)
    · exact heq_of_eq hA₁
  · refine (map_nerveArrow _ B).trans ((id_eq_nerveArrow (e := edge W 1 2) ?_ ?_ ?_).trans
      (congrArg _ (map_point _ W).symm))
    · exact face_eq W _ _ _ (fun i => by fin_cases i <;> rfl)
    · exact face_eq W _ _ _ (fun i => by fin_cases i <;> rfl)
    · exact heq_of_eq hB₀
  · refine (map_nerveArrow _ C).trans ((id_eq_nerveArrow (e := edge W 0 1) ?_ ?_ ?_).trans
      (congrArg _ (map_point _ W).symm))
    · exact face_eq W _ _ _ (fun i => by fin_cases i <;> rfl)
    · exact face_eq W _ _ _ (fun i => by fin_cases i <;> rfl)
    · exact heq_of_eq hC₀
  · refine (map_nerveArrow _ D).trans ((id_eq_nerveArrow (e := edge W 2 3) ?_ ?_ ?_).trans
      (congrArg _ (map_point _ W).symm))
    · exact face_eq W _ _ _ (fun i => by fin_cases i <;> rfl)
    · exact face_eq W _ _ _ (fun i => by fin_cases i <;> rfl)
    · exact heq_of_eq hD₁
  · erw [map_nerveArrow, map_nerveArrow, map_nerveArrow, map_nerveArrow, map_nerveArrow]
    refine isComposite_of_app ?_ ?_ ?_ (heq_of_eq ?_)
    any_goals first
      | exact face_eq_face W _ _ _ _ (fun i => by fin_cases i <;> rfl)
      | exact face_eq_face W (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 ≫ SimplexCategory.δ 0) _ _ _
          (fun i => by fin_cases i <;> rfl)
    change T'.app (le_refl (1 : Fin 3)) ≫ 𝟙 _ ≫ C.app (show (1 : Fin 3) ≤ 2 by decide) =
      A.app (show (0 : Fin 3) ≤ 1 by decide)
    refine Eq.trans ?_ (unit_copy (W.unit 1) (W.unit 3) _ |>.trans hA₀.symm)
    exact congrArg₂ (fun x y => x ≫ 𝟙 (W.obj (le_refl (1 : Fin 5))) ≫ y) hu hC₁
  · erw [map_nerveArrow, map_nerveArrow, map_nerveArrow]
    refine isComposite_of_app ?_ ?_ ?_ (heq_of_eq ?_)
    any_goals exact face_eq_face W _ _ _ _ (fun i => by fin_cases i <;> rfl)
    change T'.app (show (0 : Fin 3) ≤ 2 by decide) ≫ 𝟙 _ ≫
      D.app (show (0 : Fin 3) ≤ 1 by decide) = B.app (show (1 : Fin 3) ≤ 2 by decide)
    refine Eq.trans ?_ ((counit_copy p q
      (W.mul (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 2 by decide))
      (W.mul (show (2 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide)) d
      (W.unit 2)).trans hB₁.symm)
    exact congrArg₂ (fun x y => x ≫ 𝟙 (W.obj (show (0 : Fin 5) ≤ 2 by decide)) ≫ y) hT' hD₀
  · let fA := (Chain.restrict (SimplexCategory.δ (1 : Fin 3))).map A
    let fB := (Chain.restrict (SimplexCategory.δ (1 : Fin 3))).map B
    have hab : (Chain.restrict (SimplexCategory.δ (1 : Fin 3))).obj (tri W 1 3 4) =
        (Chain.restrict (SimplexCategory.δ (1 : Fin 3))).obj (tri W 1 2 4) :=
      face_eq_face W _ _ _ _ (fun i => by fin_cases i <;> rfl)
    refine ⟨nerveArrow (fA ≫ eqToHom hab ≫ fB), ?_, ?_⟩
    · erw [map_nerveArrow, map_nerveArrow]
      exact isComposite_nerveArrow_eqToHom fA fB hab
    · refine (congrArg₂ (fun x y => HoArrow.IsComposite x _ y) (map_nerveArrow _ T)
        ((congrArg HoArrow.id (map_point _ W)).trans (nerveArrow_id _).symm)).mpr ?_
      refine isComposite_of_app ?_ ?_ ?_ (heq_of_eq ?_)
      any_goals exact face_eq W _ _ _ (fun i => by fin_cases i <;> rfl)
      any_goals exact face_eq_face W _ _ _ _ (fun i => by fin_cases i <;> rfl)
      simp only [fA, fB, Chain.comp_app, app_eqToHom]
      refine Eq.trans ?_ ((zigzag_left c d q (W.unit 2) (W.unit 3) _ _ _ _ _ _
        (W.left_unit (show (3 : Fin 5) ≤ 4 by decide))
        (W.right_unit (show (1 : Fin 5) ≤ 2 by decide))
        (W.assoc (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide)
          (show (3 : Fin 5) ≤ 4 by decide))).trans hl)
      exact congrArg₂ (fun x y => x ≫ y) hT₁ (congrArg₂ (fun x y => 𝟙 _ ≫ x ≫ 𝟙 _ ≫ y) hA hB)
  · let fC := (Chain.restrict (SimplexCategory.δ (1 : Fin 3))).map C
    let fD := (Chain.restrict (SimplexCategory.δ (1 : Fin 3))).map D
    have hcd : (Chain.restrict (SimplexCategory.δ (1 : Fin 3))).obj (tri W 0 1 3) =
        (Chain.restrict (SimplexCategory.δ (1 : Fin 3))).obj (tri W 0 2 3) :=
      face_eq_face W _ _ _ _ (fun i => by fin_cases i <;> rfl)
    refine ⟨nerveArrow (fC ≫ eqToHom hcd ≫ fD), ?_, ?_⟩
    · erw [map_nerveArrow, map_nerveArrow]
      exact isComposite_nerveArrow_eqToHom fC fD hcd
    · refine (congrArg₂ (fun x y => HoArrow.IsComposite _ x y) (map_nerveArrow _ T')
        ((congrArg HoArrow.id (map_point _ W)).trans (nerveArrow_id _).symm)).mpr ?_
      refine isComposite_of_app ?_ ?_ ?_ (heq_of_eq ?_)
      any_goals exact face_eq W _ _ _ (fun i => by fin_cases i <;> rfl)
      any_goals exact face_eq_face W _ _ _ _ (fun i => by fin_cases i <;> rfl)
      simp only [fC, fD, Chain.comp_app, app_eqToHom]
      refine Eq.trans ?_ ((zigzag_right c d p (W.unit 1) (W.unit 2) _ _ _ _ _ _
        (W.right_unit (show (0 : Fin 5) ≤ 1 by decide))
        (W.left_unit (show (2 : Fin 5) ≤ 3 by decide))
        (W.assoc (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 2 by decide)
          (show (2 : Fin 5) ≤ 3 by decide))).trans ((congrArg (p.hom ≫ · ≫ p.inv) hr).trans
            ((congrArg (p.hom ≫ ·) (Category.id_comp _)).trans p.hom_inv_id)))
      exact congrArg₂ (fun x y => x ≫ 𝟙 _ ≫ y)
        (congrArg₂ (fun x y => x ≫ 𝟙 _ ≫ y) hC hD) hT'₀

end chainCells

variable (M) in
/-- The value on the step, as an equivalence. -/
theorem isEquivalence_eval_step : (Chain.eval M chainCells.zero_le_one).IsEquivalence :=
  have := Chain.isEquivalence_edges (M := M) (n := ⦋1⦌)
  have : (CategoryTheory.Pi.eval (fun _ : Fin ⦋1⦌.len => M) (0 : Fin 1)).IsEquivalence :=
    { faithful := ⟨fun h => funext fun r => by
        obtain rfl : r = (0 : Fin 1) := Subsingleton.elim _ _
        exact h⟩
      full := ⟨fun f => ⟨fun r => eqToHom (congrArg _ (Subsingleton.elim r (0 : Fin 1))) ≫ f ≫
        eqToHom (congrArg _ (Subsingleton.elim (0 : Fin 1) r)),
          (Category.id_comp _).trans (Category.comp_id f)⟩⟩
      essSurj := ⟨fun y => ⟨fun _ => y, ⟨Iso.refl _⟩⟩⟩ }
  inferInstanceAs (Chain.edges M ⦋1⦌ ⋙
    CategoryTheory.Pi.eval (fun _ : Fin ⦋1⦌.len => M) (0 : Fin 1)).IsEquivalence

/-- **An exact pairing of their values on the step makes two 1-morphisms adjoint.** -/
theorem isAdjointPair_chainCells (l r : ((chainCells M _⦋1⦌) _⦋0⦌) _⦋0⦌) {x y : M}
    (h : ExactPairing x y) (hl : (isoNerveObj l).obj chainCells.zero_le_one ≅ x)
    (hr : (isoNerveObj r).obj chainCells.zero_le_one ≅ y) :
    AdmitsAdjoints.IsAdjointPair (chainCells M) l r := by
  let a := (isoNerveObj l).obj chainCells.zero_le_one
  let b := (isoNerveObj r).obj chainCells.zero_le_one
  have := h
  let h' : ExactPairing a b := exactPairingCongr hl hr
  obtain ⟨W, ⟨e⟩⟩ := Chain.exists_obj_edges (n := ⦋4⦌) (M := M) ![b, a, b, a]
  let e₁ : W.obj (show (0 : Fin 5) ≤ 1 by decide) ≅ b := Pi.eval _ (0 : Fin 4) |>.mapIso e
  let e₂ : W.obj (show (1 : Fin 5) ≤ 2 by decide) ≅ a := Pi.eval _ (1 : Fin 4) |>.mapIso e
  let e₃ : W.obj (show (2 : Fin 5) ≤ 3 by decide) ≅ b := Pi.eval _ (2 : Fin 4) |>.mapIso e
  let e₄ : W.obj (show (3 : Fin 5) ≤ 4 by decide) ≅ a := Pi.eval _ (3 : Fin 4) |>.mapIso e
  let hW : ExactPairing (W.obj (show (1 : Fin 5) ≤ 2 by decide))
      (W.obj (show (2 : Fin 5) ≤ 3 by decide)) := exactPairingCongr e₂ e₃
  have := isEquivalence_eval_step M
  let v := Chain.eval M chainCells.zero_le_one
  refine ⟨isoNervePoint W, chainCells.isAdjunctionCell W (η_ _ _) (ε_ _ _) ?_ ?_
    (e₁ ≪≫ e₃.symm) (e₄ ≪≫ e₂.symm), ⟨nerveArrow (v.preimageIso (X := isoNerveObj l)
      (Y := chainCells.edge W 1 2) e₂.symm).hom, ?_, ?_, ?_⟩,
    ⟨nerveArrow (v.preimageIso (X := isoNerveObj r) (Y := chainCells.edge W 2 3) e₃.symm).hom,
      ?_, ?_, ?_⟩⟩
  · rw [ExactPairing.evaluation_coevaluation_assoc]
    simp
  · rw [ExactPairing.coevaluation_evaluation_assoc]
    simp
  · exact isIso_nerveArrow _
  · exact (src_nerveArrow _).trans (isoNervePoint_isoNerveObj l)
  · exact (tgt_nerveArrow _).trans (chainCells.map_point _ W).symm
  · exact isIso_nerveArrow _
  · exact (src_nerveArrow _).trans (isoNervePoint_isoNerveObj r)
  · exact (tgt_nerveArrow _).trans (chainCells.map_point _ W).symm

/-- **In a rigid category every 1-morphism of the chains has both adjoints.** -/
theorem exists_isAdjointPair_chainCells [RigidCategory M]
    (f : ((chainCells M _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (∃ l, AdmitsAdjoints.IsAdjointPair (chainCells M) l f) ∧
      ∃ r, AdmitsAdjoints.IsAdjointPair (chainCells M) f r := by
  have := isEquivalence_eval_step M
  let v := Chain.eval M chainCells.zero_le_one
  let z := (isoNerveObj f).obj chainCells.zero_le_one
  exact ⟨⟨isoNervePoint (v.objPreimage (ᘁz)), isAdjointPair_chainCells _ f inferInstance
      (v.objObjPreimageIso (ᘁz)) (Iso.refl _)⟩,
    ⟨isoNervePoint (v.objPreimage (zᘁ)), isAdjointPair_chainCells f _ inferInstance (Iso.refl _)
      (v.objObjPreimageIso (zᘁ))⟩⟩

end HigherFusion

end
