/-
Rings round a vertex close its sides.
-/
import Canon.Lemmas.LatticeConjectures.Modular.OpenComposeEdge
import Canon.Lemmas.LatticeConjectures.Modular.MirrorVertex
import Canon.Lemmas.LatticeConjectures.Modular.RingBend
import Canon.Lemmas.LatticeConjectures.Modular.KillVertex

/-!
# Rings round a vertex

An open edge on the root of an open vertex, a cap of the root and mirrored edges on the two legs
leave an open vertex without strands on its sides: the word is bent sheet by sheet and the ends
of the three edges join the corners. Closing the legs then kills the corners.

## Main definitions and results

* `LatticeConjectures.Modular.openVertex_capLegs`: caps at both ends of the legs join the corners.
* `LatticeConjectures.Modular.mirrorEdge_eq`: a mirrored edge is a bent word capped at both ends.
* `LatticeConjectures.Modular.ringVertex_eq_openVertex`: rings round a vertex close its sides.
* `LatticeConjectures.Modular.sum_qdim_mul_qtrace_ringVertex`: killing at a vertex with rings.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {p k L S E R K₀ A K₁ B K₂ La Ea Lb Eb : C × C}

/-- A first cap on a word passes the cap of its last factor. -/
@[reassoc]
theorem capLast_comp_capFirst (φ : (tensor C).obj k ⟶ 𝟙_ C)
    (κ : (tensor C).obj E ⟶ 𝟙_ C) (p : C × C) (a : C) :
    capLast (k ⊗ p) κ a ≫ capFirst φ p a =
      (tensor C).map (α_ k p E).hom ▷ a ≫ capFirst φ (p ⊗ E) a ≫ capLast p κ a := by
  rw [capLast_eq, capLast_eq, Category.assoc, capFirst_naturality, capFirst_append_assoc]

/-- Two caps on the last factors, one after the other, are the paired cap. -/
@[reassoc]
theorem capLast_comp_capLast (κ' : (tensor C).obj k ⟶ 𝟙_ C)
    (κ : (tensor C).obj E ⟶ 𝟙_ C) (p : C × C) (a : C) :
    capLast (p ⊗ k) κ a ≫ capLast p κ' a =
      (tensor C).map (α_ p k E).hom ▷ a ≫ capLast p (pairCap κ' κ) a := by
  conv_lhs => rw [capLast_eq, Category.assoc]
  exact capLast_append p κ' κ a

/-- The rebracketing that hands the two ends of each leg to the corners. -/
def legsShuffle (K₀ La A Ea K₁ Lb B Eb K₂ : C × C) :
    K₀ ⊗ ((La ⊗ (A ⊗ Ea)) ⊗ (K₁ ⊗ ((Lb ⊗ (B ⊗ Eb)) ⊗ K₂))) ⟶
      (K₀ ⊗ La) ⊗ (A ⊗ ((Ea ⊗ (K₁ ⊗ Lb)) ⊗ (B ⊗ (Eb ⊗ K₂)))) :=
  K₀ ◁ ((α_ La _ _).hom ≫ La ◁ ((α_ A Ea _).hom ≫
    A ◁ (Ea ◁ (K₁ ◁ ((α_ Lb _ K₂).hom ≫ Lb ◁ (α_ B Eb K₂).hom) ≫ (α_ K₁ Lb _).inv) ≫
      (α_ Ea _ _).inv))) ≫ (α_ K₀ La _).inv

/-- Caps at both ends of both legs of an open vertex join the corners. -/
theorem openVertex_capLegs
    (n : 𝟙_ (C × C) ⟶
      R ⊗ (K₀ ⊗ ((La ⊗ (A ⊗ Ea)) ⊗ (K₁ ⊗ ((Lb ⊗ (B ⊗ Eb)) ⊗ K₂)))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (φa : (tensor C).obj La ⟶ 𝟙_ C)
    (κa : (tensor C).obj Ea ⟶ 𝟙_ C) (φb : (tensor C).obj Lb ⟶ 𝟙_ C)
    (κb : (tensor C).obj Eb ⟶ 𝟙_ C) (a b : C) :
    openVertex n κ₀ κ₁ κ₂ a b ≫ (tensor C).obj R ◁
        ((capFirst φa _ a ≫ capLast A κa a) ⊗ₘ (capFirst φb _ b ≫ capLast B κb b)) =
      openVertex (n ≫ R ◁ legsShuffle K₀ La A Ea K₁ Lb B Eb K₂) (pairCap κ₀ φa)
        (pairCap κa (pairCap κ₁ φb)) (pairCap κb κ₂) a b := by
  have right : capFirst κa (K₁ ⊗ ((Lb ⊗ (B ⊗ Eb)) ⊗ K₂)) b ≫ capFirst κ₁ _ b ≫
      capLast (Lb ⊗ (B ⊗ Eb)) κ₂ b ≫ capFirst φb _ b ≫ capLast B κb b =
    (tensor C).map (Ea ◁ (K₁ ◁ ((α_ Lb _ K₂).hom ≫ Lb ◁ (α_ B Eb K₂).hom) ≫
        (α_ K₁ Lb _).inv) ≫ (α_ Ea _ _).inv) ▷ b ≫
      capFirst (pairCap κa (pairCap κ₁ φb)) _ b ≫ capLast B (pairCap κb κ₂) b := by
    simp only [Functor.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, capFirst_pairCap_assoc, capFirst_whiskerLeft_assoc]
    rw [capLast_comp_capFirst_assoc, capLast_comp_capLast]
  have body : vertexBody κ₀ (La ⊗ (A ⊗ Ea)) κ₁ (Lb ⊗ (B ⊗ Eb)) κ₂ a b ≫
      ((capFirst φa _ a ≫ capLast A κa a) ⊗ₘ (capFirst φb _ b ≫ capLast B κb b)) =
    (tensor C).map (legsShuffle K₀ La A Ea K₁ Lb B Eb K₂) ▷ (a ⊗ b) ≫
      vertexBody (pairCap κ₀ φa) A (pairCap κa (pairCap κ₁ φb)) B (pairCap κb κ₂) a b := by
    rw [vertexBody, Category.assoc, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, tensorHom_def, comp_whiskerRight, Category.assoc,
      passFirst_comp_capFirst_assoc, passFirst_comp_capLast_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [right]
    simp only [legsShuffle, vertexBody, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
      comp_whiskerRight, Category.assoc, capFirst_whiskerLeft_assoc, passFirst_whiskerLeft_assoc,
      capFirst_pairCap_assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp, capFirst_whiskerLeft_assoc,
      capFirst_pairCap_assoc]
  rw [openVertex, openVertex, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    body, create_map, Category.assoc, split_whiskerLeft_assoc,
    ← MonoidalCategory.whiskerLeft_comp]

/-- A first factor read off beside an empty word. -/
theorem map_rightUnitor_inv_split (S : C × C) (a : C) :
    (tensor C).map (ρ_ S).inv ▷ a ≫ split S (𝟙_ (C × C)) a =
      (tensor C).obj S ◁ ((λ_ a).inv ≫ ε (tensor C) ▷ a) := by
  rw [Functor.Monoidal.map_rightUnitor_inv, split, ← comp_whiskerRight_assoc, Category.assoc,
    Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  monoidal

/-- The cap of a side and an end that a mirrored edge makes of its word and its cup at the other
end. -/
def mirrorCap (m : L ⊗ p ⟶ 𝟙_ (C × C)) (γ : 𝟙_ C ⟶ (tensor C).obj L) :
    (tensor C).obj p ⟶ 𝟙_ C :=
  (λ_ _).inv ≫ γ ▷ _ ≫ μ (tensor C) L p ≫ (tensor C).map m ≫ η (tensor C)

/-- The cap that a cup behind an object becomes when it is bent. -/
def bentCap (E q : C × C) [ExactPairing E q] (γ : 𝟙_ C ⟶ (tensor C).obj E) :
    (tensor C).obj q ⟶ 𝟙_ C :=
  ((ρ_ _).inv ≫ (tensor C).obj q ◁ γ) ≫ mapCap (tensor C) (ε_ E q)

/-- The word that bends one end of an edge. -/
def bendWord (S E q : C × C) [ExactPairing E q] : S ⟶ (S ⊗ E) ⊗ (𝟙_ (C × C) ⊗ q) :=
  (ρ_ S).inv ≫ S ◁ η_ E q ≫ (α_ S E q).inv ≫ (S ⊗ E) ◁ (λ_ q).inv

/-- A mirrored edge is its bent side, capped at both ends. -/
theorem mirrorEdge_eq (m : L ⊗ (S ⊗ E) ⟶ 𝟙_ (C × C)) (γL : 𝟙_ C ⟶ (tensor C).obj L)
    (γR : 𝟙_ C ⟶ (tensor C).obj E) (q : C × C) [ExactPairing E q] (a : C) :
    mirrorEdge m γL γR a =
      (tensor C).map (bendWord S E q) ▷ a ≫
        (capFirst (mirrorCap m γL) _ a ≫ capLast (𝟙_ (C × C)) (bentCap E q γR) a) ≫
          η (tensor C) ▷ a ≫ (λ_ a).hom := by
  have front : cupFirst γL (S ⊗ E) a ≫ annihilate m a =
      mirrorCap m γL ▷ a ≫ (λ_ a).hom := by
    rw [cupFirst, annihilate, merge, mirrorCap]
    monoidal
  have back : ∀ {y : C} (f : y ⟶ a),
      (tensor C).obj S ◁ (tensor C).obj E ◁ f ≫ merge S E a =
        merge S E y ≫ (tensor C).obj (S ⊗ E) ◁ f := fun f => by
    rw [merge, merge, associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc]
  have merged : ∀ y : C, split S E y ≫ merge S E y = 𝟙 _ := fun y => by
    rw [split, merge, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      Functor.Monoidal.δ_μ, id_whiskerRight]
  symm
  calc
    _ = (tensor C).map (ρ_ S).inv ▷ a ≫ (tensor C).map (S ◁ η_ E q) ▷ a ≫
        (tensor C).map (α_ S E q).inv ▷ a ≫ split (S ⊗ E) q a ≫
          (split S E _ ≫ merge S E _) ≫ mirrorCap m γL ▷ _ ≫ (λ_ _).hom ≫
            passCap (P := q.1) (Q := q.2) (bentCap E q γR) a := by
      simp only [Category.assoc, capLast_unit_comp]
      simp only [bendWord, capFirst, Functor.map_comp, comp_whiskerRight, Category.assoc,
        split_whiskerLeft_assoc, whiskerLeft_cap_assoc, reassoc_of% merged]
      rw [← comp_whiskerRight_assoc ((tensor C).map (λ_ q).inv), ← Functor.map_comp,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp]
    _ = (tensor C).obj S ◁ ((λ_ a).inv ≫ ε (tensor C) ▷ a ≫ (tensor C).map (η_ E q) ▷ a ≫
          split E q a ≫ (tensor C).obj E ◁ passCap (P := q.1) (Q := q.2) (bentCap E q γR) a) ≫
        merge S E a ≫ mirrorCap m γL ▷ a ≫ (λ_ a).hom := by
      rw [Category.assoc, split_assoc_inv_assoc, split_whiskerLeft_assoc,
        reassoc_of% map_rightUnitor_inv_split, ← whiskerLeft_cap]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% back]
    _ = _ := by
      rw [mirrorEdge, front, cupLast, Category.assoc,
        show (ρ_ a).inv ≫ a ◁ γR ≫ (half E a).inv = passCup γR a from rfl,
        passCup_eq_passCap q γR a, mapCup, split, bentCap]
      simp only [comp_whiskerRight, Category.assoc]
      rfl

variable {LR SR ER LA EA LB EB qA qB : C × C} [ExactPairing EA qA] [ExactPairing EB qB]

/-- The word of an open vertex with rings on its three edges. -/
def ringVertexWord (eR : 𝟙_ (C × C) ⟶ LR ⊗ (SR ⊗ ER))
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) (ev : SR ⊗ R ⟶ 𝟙_ (C × C))
    (EA qA EB qB : C × C) [ExactPairing EA qA] [ExactPairing EB qB] :
    𝟙_ (C × C) ⟶ 𝟙_ (C × C) ⊗ (((LR ⊗ K₀) ⊗ (A ⊗ EA)) ⊗ (𝟙_ (C × C) ⊗
      ((qA ⊗ (K₁ ⊗ (B ⊗ EB))) ⊗ (𝟙_ (C × C) ⊗ (qB ⊗ (K₂ ⊗ ER)))))) :=
  (((λ_ _).inv ≫ (eR ⊗ₘ n) ≫ rootEdgeShuffle LR SR ER R K₀ A K₁ B K₂) ≫
    (ev ⊗ₘ (𝟙 (LR ⊗ K₀) ⊗ₘ
      (bendWord A EA qA ⊗ₘ (𝟙 K₁ ⊗ₘ (bendWord B EB qB ⊗ₘ 𝟙 (K₂ ⊗ ER))))))) ≫
    𝟙_ (C × C) ◁ legsShuffle _ _ _ _ _ _ _ _ _

/-- A ring on the root of an open vertex, its cap and mirrored rings on the legs leave an open
vertex without strands on its sides. -/
theorem ringVertex_eq_openVertex (eR : 𝟙_ (C × C) ⟶ LR ⊗ (SR ⊗ ER))
    (κL : (tensor C).obj LR ⟶ 𝟙_ C) (κR : (tensor C).obj ER ⟶ 𝟙_ C)
    (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (ev : SR ⊗ R ⟶ 𝟙_ (C × C))
    (mA : LA ⊗ (A ⊗ EA) ⟶ 𝟙_ (C × C)) (γLA : 𝟙_ C ⟶ (tensor C).obj LA)
    (γRA : 𝟙_ C ⟶ (tensor C).obj EA) (mB : LB ⊗ (B ⊗ EB) ⟶ 𝟙_ (C × C))
    (γLB : 𝟙_ C ⟶ (tensor C).obj LB) (γRB : 𝟙_ C ⟶ (tensor C).obj EB) (a b : C) :
    openEdge eR κL κR (a ⊗ b) ≫ (tensor C).obj SR ◁ openVertex n κ₀ κ₁ κ₂ a b ≫
        (α_ _ _ _).inv ≫ (μ (tensor C) SR R ≫ (tensor C).map ev ≫ η (tensor C)) ▷ _ ≫
          (λ_ _).hom ≫ (mirrorEdge mA γLA γRA a ⊗ₘ mirrorEdge mB γLB γRB b) =
      openVertex (ringVertexWord eR n ev EA qA EB qB) (pairCap (pairCap κL κ₀) (mirrorCap mA γLA))
          (pairCap (bentCap EA qA γRA) (pairCap κ₁ (mirrorCap mB γLB)))
          (pairCap (bentCap EB qB γRB) (pairCap κ₂ κR)) a b ≫
        (η (tensor C) ⊗ₘ ((η (tensor C) ▷ a ≫ (λ_ a).hom) ⊗ₘ (η (tensor C) ▷ b ≫ (λ_ b).hom))) ≫
          (λ_ (a ⊗ b)).hom := by
  have unit : ∀ {y z : C} (f : y ⟶ z),
      ((tensor C).map ev ≫ η (tensor C)) ▷ y ≫ (λ_ y).hom ≫ f =
        ((tensor C).map ev ⊗ₘ f) ≫ η (tensor C) ▷ z ≫ (λ_ z).hom := fun f => by
    rw [tensorHom_def, Category.assoc, whiskerLeft_cap, comp_whiskerRight_assoc]
  rw [ringVertexWord, ← openVertex_capLegs, openVertex_map, mirrorEdge_eq mA γLA γRA qA,
    mirrorEdge_eq mB γLB γRB qB, reassoc_of% openEdge_comp_openVertex, split]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ_assoc, unit, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  congr 1
  simp only [tensorHom_comp_tensorHom, Category.assoc]
  rw [← tensorHom_id (η (tensor C)) (a ⊗ b), tensorHom_comp_tensorHom_assoc, Category.comp_id]

end Braided

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  {LR SR ER R K₀ A K₁ B' K₂ LA EA LB EB qA qB : T.Obj × T.Obj}
  [ExactPairing EA qA] [ExactPairing EB qB]

/-- Killing at a vertex with rings on its edges: the quantum traces, weighted by the dimensions
of the legs, give `D⁴` times the three corners paired through their vacuum summands. -/
theorem sum_qdim_mul_qtrace_ringVertex (hB : B.IsNondegenerate)
    (eR : 𝟙_ (T.Obj × T.Obj) ⟶ LR ⊗ (SR ⊗ ER))
    (κL : LR.1 ⊗ LR.2 ⟶ 𝟙_ T.Obj) (κR : ER.1 ⊗ ER.2 ⟶ 𝟙_ T.Obj)
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B' ⊗ K₂)))))
    (κ₀ : K₀.1 ⊗ K₀.2 ⟶ 𝟙_ T.Obj) (κ₁ : K₁.1 ⊗ K₁.2 ⟶ 𝟙_ T.Obj)
    (κ₂ : K₂.1 ⊗ K₂.2 ⟶ 𝟙_ T.Obj) (ev : SR ⊗ R ⟶ 𝟙_ (T.Obj × T.Obj))
    (mA : LA ⊗ (A ⊗ EA) ⟶ 𝟙_ (T.Obj × T.Obj)) (γLA : 𝟙_ T.Obj ⟶ LA.1 ⊗ LA.2)
    (γRA : 𝟙_ T.Obj ⟶ EA.1 ⊗ EA.2) (mB : LB ⊗ (B' ⊗ EB) ⟶ 𝟙_ (T.Obj × T.Obj))
    (γLB : 𝟙_ T.Obj ⟶ LB.1 ⊗ LB.2) (γRB : 𝟙_ T.Obj ⟶ EB.1 ⊗ EB.2) :
    letI := B.braidedCategory
    let k₀ := pairCap (pairCap κL κ₀) (mirrorCap mA γLA)
    let k₁ := pairCap (bentCap EA qA γRA) (pairCap κ₁ (mirrorCap mB γLB))
    let k₂ := pairCap (bentCap EB qB γRB) (pairCap κ₂ κR)
    ∑ a, ∑ b, ((T.qdim a : ℂ) * T.qdim b) *
        qtrace (openEdge eR κL κR (simpleObj T a ⊗ simpleObj T b) ≫
          (tensor T.Obj).obj SR ◁ openVertex n κ₀ κ₁ κ₂ (simpleObj T a) (simpleObj T b) ≫
          (α_ _ _ _).inv ≫
            (μ (tensor T.Obj) SR R ≫ (tensor T.Obj).map ev ≫ η (tensor T.Obj)) ▷ _ ≫
          (λ_ _).hom ≫
            (mirrorEdge mA γLA γRA (simpleObj T a) ⊗ₘ mirrorEdge mB γLB γRB (simpleObj T b))) =
      (((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) * ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ)) *
        qtrace (ε (tensor T.Obj) ≫
          (tensor T.Obj).map ((ringVertexWord eR n ev EA qA EB qB ≫ (λ_ _).hom ≫
              ((LR ⊗ K₀) ⊗ (A ⊗ EA)) ◁ ((λ_ _).hom ≫
                (qA ⊗ (K₁ ⊗ (B' ⊗ EB))) ◁ (λ_ (qB ⊗ (K₂ ⊗ ER))).hom)) ≫
            (vacuumPair _ ⊗ₘ vacuumPair _ ⊗ₘ vacuumPair _)) ≫
            δ (tensor T.Obj) _ _ ≫ k₀ ▷ _ ≫ (λ_ _).hom ≫
              δ (tensor T.Obj) _ _ ≫ k₁ ▷ _ ≫ (λ_ _).hom ≫ k₂) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  intro k₀ k₁ k₂
  simp only [ringVertex_eq_openVertex (qA := qA) (qB := qB)]
  exact sum_qdim_mul_qtrace_openVertex B hB _ k₀ k₁ k₂

end LatticeConjectures.Modular
