import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Cancellation in iterated mapping cones

Homotopy equivalences that remove split summands from mapping cones, and the symmetry of the
iterated cone of a five-term diagram `L, A → B ⊕ X → Y`.

## Main definitions

* `CochainComplex.mappingCone.splitHomotopyEquiv`: the cone of a split inclusion is its complement.
* `CochainComplex.mappingCone.crossLift`: the map from `L⟦1⟧` to the cone of a commutative square
  given by a pair of maps from `L` to the two middle corners.
* `CochainComplex.mappingCone.crossHomotopyEquiv`: when the square splits, this map is a homotopy
  equivalence from the corner.
* `CochainComplex.mappingCone.crossSwapIso`: the cone of `crossLift` is symmetric.
-/

open CategoryTheory Limits CochainComplex.HomComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

namespace CochainComplex.mappingCone

/-- The cone of a split inclusion `f` is homotopy equivalent to its complement. -/
noncomputable def splitHomotopyEquiv {A X B : CochainComplex C ℤ} (f : A ⟶ X) (g : X ⟶ B)
    (r : X ⟶ A) (t : B ⟶ X) (hfr : f ≫ r = 𝟙 A) (htg : t ≫ g = 𝟙 B) (hfg : f ≫ g = 0)
    (h : r ≫ f + g ≫ t = 𝟙 X) :
    HomotopyEquiv B (mappingCone f) where
  hom := t ≫ inr f
  inv := desc f 0 g (by simp [hfg])
  homotopyHomInvId := Homotopy.ofEq (by simp [htg])
  homotopyInvHomId := descHomotopy f _ _ 0 (-(Cochain.ofHom r).comp (inl f) (zero_add _))
    (by
      have h₀ : (Cochain.ofHom f).comp ((Cochain.ofHom r).comp (inl f) (zero_add (-1)))
          (zero_add (-1)) = inl f := by
        rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp, hfr,
          Cochain.id_comp]
      have h₁ : (inl f).comp (Cochain.ofHom (desc f 0 g (by simp [hfg]) ≫ t ≫ inr f))
          (add_zero (-1)) = 0 := by
        ext p q hpq
        simp
      rw [h₁]
      simp [h₀, Cochain.comp_neg])
    (by
      have hgt : g ≫ t = 𝟙 X - r ≫ f := eq_sub_of_add_eq' h
      simp [reassoc_of% hgt]
      abel)

variable {A B X Y L : CochainComplex C ℤ} (φ : A ⟶ B) (g : X ⟶ Y) (a : A ⟶ X) (b : B ⟶ Y)
  (comm : φ ≫ b = a ≫ g) (u : L ⟶ B) (v : L ⟶ X) (huv : u ≫ b = v ≫ g)

/-- The map `L⟦1⟧ ⟶ mappingCone (map φ g a b comm)` given by `u` and `v`. -/
noncomputable def crossLift (huv : u ≫ b = v ≫ g) :
    L⟦(1 : ℤ)⟧ ⟶ mappingCone (map φ g a b comm) :=
  lift _ ((Cocycle.ofHom (u ≫ inr φ)).leftShift 1 1 (zero_add 1))
    (((Cochain.ofHom v).comp (inl g) (zero_add _)).leftShift 1 0 (neg_add_cancel 1)) (by
      have h₁ : inr φ ≫ map φ g a b comm = b ≫ inr g := by simp [map]
      simp only [Cochain.δ_leftShift _ 1 0 1 (neg_add_cancel 1) 0 (zero_add 1), 
        Cocycle.leftShift_coe, Cocycle.ofHom_coe, δ_zero_cochain_comp _ _ _ (neg_add_cancel 1),
        ← Cochain.leftShift_comp_zero_cochain, ← Cochain.ofHom_comp, δ_inl, Category.assoc, h₁,
        reassoc_of% huv, δ_ofHom, Cochain.zero_comp, smul_zero, add_zero, Int.negOnePow_one,
        Units.neg_smul, one_smul, neg_add_cancel])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem crossLift_f (n : ℤ) :
    (crossLift φ g a b comm u v huv).f n =
      -(u.f (n + 1) ≫ (inr φ).f (n + 1) ≫ (inl (map φ g a b comm)).v (n + 1) n (by lia)) +
        v.f (n + 1) ≫ (inl g).v (n + 1) n (by lia) ≫ (inr (map φ g a b comm)).f n := by
  rw [crossLift, lift_f _ _ _ _ n (n + 1) rfl]
  simp [Cochain.leftShift_v _ 1 1 (zero_add 1) n (n + 1) rfl (n + 1) (by lia),
    Cochain.leftShift_v _ 1 0 (neg_add_cancel 1) n n (add_zero n) (n + 1) (by lia),
    shiftFunctorObjXIso]

section map

variable {A' B' X' Y' L' : CochainComplex C ℤ} (φ' : A' ⟶ B') (g' : X' ⟶ Y') (a' : A' ⟶ X')
  (b' : B' ⟶ Y') (comm' : φ' ≫ b' = a' ≫ g') (u' : L' ⟶ B') (v' : L' ⟶ X')
  (huv' : u' ≫ b' = v' ≫ g')
  (α : A ⟶ A') (β : B ⟶ B') (ξ : X ⟶ X') (η : Y ⟶ Y') (μ : L ⟶ L')
  (hφ : φ ≫ β = α ≫ φ') (hg : g ≫ η = ξ ≫ g')
  (h : map φ g a b comm ≫ map g g' ξ η hg = map φ φ' α β hφ ≫ map φ' g' a' b' comm')

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- `crossLift` commutes with maps of diagrams. -/
theorem crossLift_map (hu : u ≫ β = μ ≫ u') (hv : v ≫ ξ = μ ≫ v') :
    crossLift φ g a b comm u v huv ≫ map _ _ (map φ φ' α β hφ) (map g g' ξ η hg) h =
      μ⟦(1 : ℤ)⟧' ≫ crossLift φ' g' a' b' comm' u' v' huv' := by
  ext n
  have hu' : ∀ p, u.f p ≫ β.f p = μ.f p ≫ u'.f p := fun p => by
    simp only [← HomologicalComplex.comp_f, hu]
  have hv' : ∀ p, v.f p ≫ ξ.f p = μ.f p ≫ v'.f p := fun p => by
    simp only [← HomologicalComplex.comp_f, hv]
  simp [crossLift_f, map, reassoc_of% hu', reassoc_of% hv']

end map

section split

variable (r : X ⟶ A) (t : Y ⟶ X) (har : a ≫ r = 𝟙 A) (htg : t ≫ g = 𝟙 Y) (htr : t ≫ r = 0)
  (hsum : r ≫ (a - a ≫ g ≫ t) + g ≫ t = 𝟙 X)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- If `X` is the sum of a copy of `A` and one of `Y`, the cone of the square is `B⟦1⟧`. -/
noncomputable def crossHomotopyEquiv :
    HomotopyEquiv (B⟦(1 : ℤ)⟧) (mappingCone (map φ g a b comm)) where
  hom := crossLift φ g a b comm (𝟙 B) (b ≫ t) (by simp [htg])
  inv := desc _ (-(snd φ).rightShift 1 (-1) (neg_add_cancel 1))
    ((triangle g).mor₃ ≫ (r ≫ φ)⟦(1 : ℤ)⟧' ) (by
      ext n
      have har' : ∀ p, a.f p ≫ r.f p = 𝟙 _ := fun p => by
        simp only [← HomologicalComplex.comp_f, har, HomologicalComplex.id_f]
      simp [Cochain.δ_rightShift _ 1 (-1) 0 (neg_add_cancel 1) 1 (zero_add 1), map,
        Cochain.rightShift_v _ 1 0 (zero_add 1) n n (add_zero n) (n + 1) rfl,
        ext_from_iff φ (n + 1) n rfl, reassoc_of% har', shiftFunctorObjXIso, shiftFunctor_map_f',
        shiftFunctor_obj_X'])
  homotopyHomInvId := Homotopy.ofEq (by
    ext n
    have htr' : ∀ p, t.f p ≫ r.f p = 0 := fun p => by
      simp only [← HomologicalComplex.comp_f, htr, HomologicalComplex.zero_f]
    simp [crossLift_f,
      Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1) (n + 1) n (by lia) (n + 1) (by lia),
      reassoc_of% htr', shiftFunctorObjXIso, shiftFunctor_map_f', shiftFunctor_obj_X'])
  homotopyInvHomId := (descHomotopy _ (𝟙 _) _ 0
    (descCochain g ((Cochain.ofHom r).comp
        ((inl φ).comp (inl (map φ g a b comm)) (show -1 + -1 = -2 by rfl)) (zero_add _))
      ((Cochain.ofHom t).comp ((inl g).comp (Cochain.ofHom (inr (map φ g a b comm))) (add_zero _))
        (zero_add _)) (show -2 + 1 = -1 by rfl))
    (by
      ext p q hpq
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by lia⟩
      obtain rfl : q = n := by lia
      have har' : ∀ p, a.f p ≫ r.f p = 𝟙 _ := fun p => by
        simp only [← HomologicalComplex.comp_f, har, HomologicalComplex.id_f]
      simp [ext_from_iff φ (q + 1 + 1) (q + 1) rfl, crossLift_f, map,
        Cochain.comp_v _ _ (show -1 + -1 = -2 by rfl) (q + 1 + 1) (q + 1) q (by lia) (by lia),
        Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1) (q + 1) q (by lia) (q + 1) (by lia),
        reassoc_of% har', shiftFunctorObjXIso])
    (by
      ext p
      have hsum' : r.f (p + 1) ≫ (a.f (p + 1) - a.f (p + 1) ≫ g.f (p + 1) ≫ t.f (p + 1)) +
          g.f (p + 1) ≫ t.f (p + 1) = 𝟙 _ := by
        simpa using HomologicalComplex.congr_hom hsum (p + 1)
      have htg' : ∀ p, t.f p ≫ g.f p = 𝟙 _ := fun p => by
        simp only [← HomologicalComplex.comp_f, htg, HomologicalComplex.id_f]
      have hc : ∀ p, φ.f p ≫ b.f p = a.f p ≫ g.f p := fun p => by
        simp only [← HomologicalComplex.comp_f, comm]
      simp only [Cochain.ofHom_v, Cochain.add_v, δ_descCochain g _ _ _ 0 (neg_add_cancel 1),
        δ_zero_cochain_comp _ _ _ (neg_add_cancel 1), δ_zero_cochain_comp _ _ _ (show -2 + 1 = -1 from rfl),
        δ_comp (inl φ) (inl (map φ g a b comm)) (show -1 + -1 = -2 by rfl) 0 0 (-1) rfl (neg_add_cancel 1) (neg_add_cancel 1),
        δ_inl, δ_ofHom, Cochain.comp_zero_cochain_v]
      simp [ext_from_iff g (p + 1) p rfl, crossLift_f, map,
        Cochain.comp_v _ _ (show (1 : ℤ) + -1 = 0 by rfl) p (p + 1) p rfl (by lia),
        shiftFunctorObjXIso, reassoc_of% htg', reassoc_of% hc]
      refine (Category.id_comp _).symm.trans ?_
      rw [← hsum']
      simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_sub,
        Category.assoc]
      abel)).symm

end split

section swap

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The relabelling of the cone of `crossLift` under the exchange of the two middle corners. -/
noncomputable def crossSwap :
    mappingCone (crossLift φ g a b comm u v huv) ⟶
      mappingCone (crossLift v b u g huv.symm a φ comm.symm) :=
  desc _
    ((((inl v).comp (inl (map v b u g huv.symm)) (show -1 + -1 = -2 by rfl)).comp
      (Cochain.ofHom (inr (crossLift v b u g huv.symm a φ comm.symm))) (add_zero _)).leftShift 1
        (-1) (show -2 + 1 = -1 by rfl))
    (desc _
      (descCochain φ
        (-((Cochain.ofHom (𝟙 A)).rightShift 1 (-1) (neg_add_cancel 1)).comp
          (inl (crossLift v b u g huv.symm a φ comm.symm)) (show -1 + -1 = -2 by rfl))
        ((inl b).comp (Cochain.ofHom (inr (map v b u g huv.symm) ≫
          inr (crossLift v b u g huv.symm a φ comm.symm))) (add_zero _))
        (show -2 + 1 = -1 by rfl))
      (desc g ((Cochain.ofHom (inr v)).comp ((inl (map v b u g huv.symm)).comp
          (Cochain.ofHom (inr (crossLift v b u g huv.symm a φ comm.symm))) (add_zero _))
          (zero_add _))
        (inr b ≫ inr (map v b u g huv.symm) ≫
          inr (crossLift v b u g huv.symm a φ comm.symm)) (by
          ext p
          simp [δ_zero_cochain_comp _ _ _ (neg_add_cancel 1), map]))
      (by
        ext p
        simp only [δ_descCochain φ _ _ _ 0 (neg_add_cancel 1), Cochain.add_v, Cochain.ofHom_v]
        simp [δ_comp ((Cochain.ofHom (𝟙 A)).rightShift 1 (-1) (neg_add_cancel 1))
            (inl (crossLift v b u g huv.symm a φ comm.symm)) (show -1 + -1 = -2 by rfl) 0 0 (-1)
            rfl (neg_add_cancel 1) (neg_add_cancel 1),
          Cochain.δ_rightShift _ 1 (-1) 0 (neg_add_cancel 1) 1 (zero_add 1),
          Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1) (p + 1) p (by lia) (p + 1) (by lia),
          Cochain.comp_v _ _ (show (1 : ℤ) + -1 = 0 by rfl) p (p + 1) p rfl (by lia),
          δ_comp_zero_cochain _ _ _ (neg_add_cancel 1), ← Cochain.ofHom_comp,
          crossLift_f, map, ext_from_iff φ (p + 1) p rfl, shiftFunctorObjXIso]))
    (by
      ext p
      simp only [Cochain.δ_leftShift _ 1 (-1) 0 (show -2 + 1 = -1 by rfl) (-1) (neg_add_cancel 1),
        δ_comp_zero_cochain _ _ _ (show -2 + 1 = -1 by rfl),
        δ_comp (inl v) (inl (map v b u g huv.symm)) (show -1 + -1 = -2 by rfl) 0 0 (-1) rfl
          (neg_add_cancel 1) (neg_add_cancel 1), δ_inl, δ_ofHom]
      simp [Cochain.leftShift_v _ 1 0 (neg_add_cancel 1) p p (add_zero p) (p + 1) (by lia),
        crossLift_f, map, shiftFunctorObjXIso])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem crossSwap_crossSwap :
    crossSwap φ g a b comm u v huv ≫ crossSwap v b u g huv.symm a φ comm.symm = 𝟙 _ := by
  ext n
  simp [crossSwap, ext_from_iff _ (n + 1) n rfl,
    Cochain.leftShift_v _ 1 (-1) (show -2 + 1 = -1 by rfl) (n + 1) n (by lia) (n + 1 + 1) (by lia),
    Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1) (n + 1 + 1) (n + 1) (by lia) (n + 1 + 1)
      (by lia),
    Cochain.comp_v _ _ (show -1 + -1 = -2 by rfl) (n + 1 + 1) (n + 1) n (by lia) (by lia),
    ext_from_iff φ (n + 1 + 1) (n + 1) rfl, shiftFunctorObjXIso]

/-- The cone of `crossLift` is symmetric in the two middle corners. -/
@[simps]
noncomputable def crossSwapIso :
    mappingCone (crossLift φ g a b comm u v huv) ≅
      mappingCone (crossLift v b u g huv.symm a φ comm.symm) where
  hom := crossSwap φ g a b comm u v huv
  inv := crossSwap v b u g huv.symm a φ comm.symm
  hom_inv_id := crossSwap_crossSwap φ g a b comm u v huv
  inv_hom_id := crossSwap_crossSwap v b u g huv.symm a φ comm.symm

end swap

end CochainComplex.mappingCone
