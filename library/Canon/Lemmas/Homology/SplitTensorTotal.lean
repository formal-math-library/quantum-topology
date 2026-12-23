import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The total complex of a bifunctor on two complexes split into finitely many pieces

Two cochain complexes are given whose terms are split into finitely many pieces, as for the
complexes of two cubes.  A third complex whose pieces are the values of a biadditive bifunctor on
pairs of pieces, and whose differential has the entries of the tensor product with Koszul signs, is
isomorphic to the total complex of the bifunctor on the two complexes.
-/

open CategoryTheory Limits

namespace SplitTensorTotal

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D]

/-- A finite family of pieces `V a` in degrees `deg a` into which a graded object `X` splits. -/
structure Splitting {C : Type*} [Category* C] [Preadditive C] (X : ℤ → C) (α : Type*)
    [Fintype α] (deg : α → ℤ) (V : α → C) where
  /-- The inclusion of a piece. -/
  inj : ∀ a p, V a ⟶ X p
  /-- The projection to a piece. -/
  proj : ∀ a p, X p ⟶ V a
  /-- A piece is a summand of the term of its degree. -/
  inj_proj : ∀ a p, deg a = p → inj a p ≫ proj a p = 𝟙 _
  /-- Different pieces are orthogonal. -/
  inj_proj_ne : ∀ a b p, a ≠ b → inj a p ≫ proj b p = 0
  /-- A piece lies in its degree alone. -/
  inj_eq_zero : ∀ a p, deg a ≠ p → inj a p = 0
  /-- The pieces exhaust every term. -/
  total : ∀ p, ∑ a, proj a p ≫ inj a p = 𝟙 _

namespace Splitting

variable {C : Type*} [Category* C] [Preadditive C] {X : ℤ → C} {α : Type*} [Fintype α]
  {deg : α → ℤ} {V : α → C} (s : Splitting X α deg V)

/-- Two maps into a split term are equal when their components are. -/
theorem hom_ext {Z : C} {p : ℤ} {f g : Z ⟶ X p}
    (h : ∀ a, deg a = p → f ≫ s.proj a p = g ≫ s.proj a p) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← s.total p, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : deg a = p
  · rw [← Category.assoc, h a ha, Category.assoc]
  · simp [s.inj_eq_zero a p ha]

end Splitting

variable {K : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ} {N : CochainComplex D ℤ}
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  {α β : Type*} [Fintype α] [Fintype β] {dK : α → ℤ} {dL : β → ℤ}
  {V : α → C₁} {W : β → C₂} {U : α × β → D}
  (sK : Splitting K.X α dK V) (sL : Splitting L.X β dL W)
  (sN : Splitting N.X (α × β) (fun x => dK x.1 + dL x.2) U)
  (e : ∀ a b, (F.obj (V a)).obj (W b) ≅ U (a, b))

/-- The component of the comparison on the bidegree `(p, q)`. -/
def component (p q n : ℤ) : (F.obj (K.X p)).obj (L.X q) ⟶ N.X n :=
  ∑ a, ∑ b, (F.map (sK.proj a p)).app (L.X q) ≫ (F.obj (V a)).map (sL.proj b q) ≫
    (e a b).hom ≫ sN.inj (a, b) n

omit [Preadditive C₁] [Preadditive C₂] [Preadditive D] [F.Additive]
  [∀ X, (F.obj X).Additive] in
/-- Exchanging the two arguments. -/
theorem map_app_comm {X X' : C₁} {Y Y' : C₂} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.obj X).map g ≫ (F.map f).app Y' = (F.map f).app Y ≫ (F.obj X').map g :=
  (F.map f).naturality g

/-- Two maps out of a bidegree are equal when they are equal on all pieces. -/
theorem bidegree_hom_ext {Z : D} {p q : ℤ} {f g : (F.obj (K.X p)).obj (L.X q) ⟶ Z}
    (h : ∀ a b, dK a = p → dL b = q →
      (F.map (sK.inj a p)).app (W b) ≫ (F.obj (K.X p)).map (sL.inj b q) ≫ f =
        (F.map (sK.inj a p)).app (W b) ≫ (F.obj (K.X p)).map (sL.inj b q) ≫ g) : f = g := by
  have h1 : 𝟙 ((F.obj (K.X p)).obj (L.X q)) = ∑ a, ∑ b,
      ((F.map (sK.proj a p)).app (L.X q) ≫ (F.obj (V a)).map (sL.proj b q)) ≫
        (F.map (sK.inj a p)).app (W b) ≫ (F.obj (K.X p)).map (sL.inj b q) := by
    have hK : ∀ b, (F.obj (K.X p)).map (sL.proj b q) =
        ∑ a, ((F.obj (K.X p)).map (sL.proj b q) ≫ (F.map (sK.proj a p)).app (W b)) ≫
          (F.map (sK.inj a p)).app (W b) := fun b => by
      simp only [Category.assoc, ← NatTrans.comp_app, ← F.map_comp, ← Preadditive.comp_sum,
        ← NatTrans.app_sum, ← F.map_sum, sK.total, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.comp_id]
    calc 𝟙 ((F.obj (K.X p)).obj (L.X q))
        = ∑ b, (F.obj (K.X p)).map (sL.proj b q) ≫ (F.obj (K.X p)).map (sL.inj b q) := by
          simp only [← Functor.map_comp, ← Functor.map_sum, sL.total, CategoryTheory.Functor.map_id]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          conv_lhs => rw [hK b]
          simp only [Preadditive.sum_comp, Category.assoc]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Category.assoc ((F.obj (K.X p)).map (sL.proj b q)), map_app_comm F, Category.assoc]
  rw [← Category.id_comp f, ← Category.id_comp g, h1, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : dK a = p
  · by_cases hb : dL b = q
    · simp only [Category.assoc]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (h a b ha hb))
    · simp [sL.inj_eq_zero b q hb]
  · simp [sK.inj_eq_zero a p ha]

/-- The component on a piece is the chosen comparison of the piece. -/
theorem inj_component {a : α} {b : β} {p q : ℤ} (ha : dK a = p) (hb : dL b = q) (n : ℤ) :
    (F.map (sK.inj a p)).app (W b) ≫ (F.obj (K.X p)).map (sL.inj b q) ≫
        component F sK sL sN e p q n = (e a b).hom ≫ sN.inj (a, b) n := by
  simp only [component, Preadditive.comp_sum]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [← Category.assoc ((F.obj (K.X p)).map (sL.inj b q)), map_app_comm F, Category.assoc,
      ← Category.assoc ((F.map (sK.inj a p)).app (W b)), ← NatTrans.comp_app, ← F.map_comp,
      sK.inj_proj a p ha, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      ← Category.assoc ((F.obj (V a)).map (sL.inj b q)), ← Functor.map_comp,
      sL.inj_proj b q hb, CategoryTheory.Functor.map_id, Category.id_comp]
  · intro b' _ hb'
    rw [← Category.assoc ((F.obj (K.X p)).map (sL.inj b q)), map_app_comm F, Category.assoc,
      ← Category.assoc ((F.obj (V a)).map (sL.inj b q)), ← Functor.map_comp,
      sL.inj_proj_ne b b' q (Ne.symm hb')]
    simp
  · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [← Category.assoc ((F.obj (K.X p)).map (sL.inj b q)), map_app_comm F, Category.assoc,
      ← Category.assoc ((F.map (sK.inj a p)).app (W b)), ← NatTrans.comp_app, ← F.map_comp,
      sK.inj_proj_ne a a' p (Ne.symm ha')]
    simp
  · simp

variable [HomologicalComplex.HasMapBifunctor K L F (ComplexShape.up ℤ)]

open HomologicalComplex in
/-- The isomorphism in each degree. -/
noncomputable def isoX (n : ℤ) : (mapBifunctor K L F (ComplexShape.up ℤ)).X n ≅ N.X n where
  hom := mapBifunctorDesc fun p q _ => component F sK sL sN e p q n
  inv := ∑ a, ∑ b, sN.proj (a, b) n ≫ (e a b).inv ≫ (F.map (sK.inj a (dK a))).app (W b) ≫
    (F.obj (K.X (dK a))).map (sL.inj b (dL b)) ≫
      ιMapBifunctorOrZero K L F (ComplexShape.up ℤ) (dK a) (dL b) n
  hom_inv_id := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    rw [ι_mapBifunctorDesc_assoc, Category.comp_id]
    refine bidegree_hom_ext F sK sL fun a b ha hb => ?_
    rw [← Category.assoc ((F.obj (K.X p)).map (sL.inj b q)), ← Category.assoc,
      inj_component F sK sL sN e ha hb, Preadditive.comp_sum, Finset.sum_eq_single a]
    · rw [Preadditive.comp_sum, Finset.sum_eq_single b]
      · have hn : dK a + dL b = n := by subst ha hb; exact hpq
        rw [Category.assoc, ← Category.assoc (sN.inj (a, b) n), sN.inj_proj _ _ hn,
          Category.id_comp, Iso.hom_inv_id_assoc, ← ιMapBifunctorOrZero_eq K L F _ p q n hpq]
        subst ha hb
        rfl
      · intro b' _ hb'
        simp [← Category.assoc (sN.inj (a, b) n),
          sN.inj_proj_ne (a, b) (a, b') n (by simp [Ne.symm hb'])]
      · simp
    · intro a' _ ha'
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun b' _ => ?_
      simp [← Category.assoc (sN.inj (a, b) n),
        sN.inj_proj_ne (a, b) (a', b') n (by simp [Ne.symm ha'])]
    · simp
  inv_hom_id := by
    simp only [Preadditive.sum_comp, Category.assoc]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_).trans
      ((Fintype.sum_prod_type fun x : α × β => sN.proj x n ≫ sN.inj x n).symm.trans (sN.total n))
    by_cases hn : dK a + dL b = n
    · rw [ιMapBifunctorOrZero_eq K L F _ _ _ _ hn, ι_mapBifunctorDesc,
        inj_component F sK sL sN e rfl rfl, Iso.inv_hom_id_assoc]
    · rw [ιMapBifunctorOrZero_eq_zero K L F _ _ _ _ hn, sN.inj_eq_zero (a, b) n hn]
      simp

variable [DecidableEq α] [DecidableEq β]

open HomologicalComplex in
/-- The comparison is an isomorphism of complexes when the entries of the differential of `N`
between pieces are those of a tensor product with Koszul signs. -/
noncomputable def iso
    (hd : ∀ a b a' b', dK a' + dL b' = dK a + dL b + 1 →
      (e a b).hom ≫ sN.inj (a, b) (dK a + dL b) ≫ N.d (dK a + dL b) (dK a + dL b + 1) ≫
          sN.proj (a', b') (dK a + dL b + 1) =
        (if h : b = b' then
          (F.map (sK.inj a (dK a) ≫ K.d (dK a) (dK a + 1) ≫ sK.proj a' (dK a + 1))).app (W b) ≫
            eqToHom (congrArg (fun b => (F.obj (V a')).obj (W b)) h) ≫ (e a' b').hom else 0) +
        (dK a).negOnePow • (if h : a = a' then
          (F.obj (V a)).map (sL.inj b (dL b) ≫ L.d (dL b) (dL b + 1) ≫ sL.proj b' (dL b + 1)) ≫
            eqToHom (congrArg (fun a => (F.obj (V a)).obj (W b')) h) ≫ (e a' b').hom else 0)) :
    mapBifunctor K L F (ComplexShape.up ℤ) ≅ N :=
  Hom.isoOfComponents (isoX F sK sL sN e) fun n n' hnn => by
    obtain rfl : n + 1 = n' := hnn
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    obtain rfl : p + q = n := hpq
    dsimp only [isoX]
    rw [ι_mapBifunctorDesc_assoc, mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
      mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc,
      mapBifunctor.d₁_eq K L F _ (i₁' := p + 1) rfl q _ (add_right_comm p 1 q),
      mapBifunctor.d₂_eq K L F _ p (i₂' := q + 1) rfl _ (add_assoc p q 1).symm]
    simp only [Linear.units_smul_comp, Category.assoc, ι_mapBifunctorDesc]
    refine bidegree_hom_ext F sK sL fun a b ha hb => ?_
    subst ha hb
    rw [← Category.assoc ((F.obj (K.X (dK a))).map (sL.inj b (dL b))), ← Category.assoc,
      inj_component F sK sL sN e rfl rfl, Category.assoc]
    refine sN.hom_ext fun x hx => ?_
    obtain ⟨a', b'⟩ := x
    rw [Category.assoc, Category.assoc, hd a b a' b' hx]
    simp only [show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (dK a, dL b) = 1 from rfl, one_smul,
      show ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (dK a, dL b) = (dK a).negOnePow from rfl,
      Preadditive.comp_add, Preadditive.add_comp, Linear.comp_units_smul, Linear.units_smul_comp,
      Category.assoc]
    have hcomp : ∀ p' q', component F sK sL sN e p' q' (dK a + dL b + 1) ≫
        sN.proj (a', b') (dK a + dL b + 1) =
        (F.map (sK.proj a' p')).app (L.X q') ≫ (F.obj (V a')).map (sL.proj b' q') ≫
          (e a' b').hom := fun p' q' => by
      simp only [component, Preadditive.sum_comp, Category.assoc]
      rw [Finset.sum_eq_single a', Finset.sum_eq_single b']
      · rw [sN.inj_proj _ _ hx, Category.comp_id]
      · intro c _ hc
        rw [sN.inj_proj_ne (a', c) (a', b') _ (by simp [hc])]
        simp
      · simp
      · intro c _ hc
        refine Finset.sum_eq_zero fun c' _ => ?_
        rw [sN.inj_proj_ne (c, c') (a', b') _ (by simp [hc])]
        simp
      · simp
    rw [hcomp, hcomp]
    congr 1
    · have lhs : (F.map (sK.inj a (dK a))).app (W b) ≫
          (F.obj (K.X (dK a))).map (sL.inj b (dL b)) ≫
            (F.map (K.d (dK a) (dK a + 1))).app (L.X (dL b)) ≫
              (F.map (sK.proj a' (dK a + 1))).app (L.X (dL b)) ≫
                (F.obj (V a')).map (sL.proj b' (dL b)) ≫ (e a' b').hom =
          (F.map (sK.inj a (dK a) ≫ K.d (dK a) (dK a + 1) ≫ sK.proj a' (dK a + 1))).app (W b) ≫
            (F.obj (V a')).map (sL.inj b (dL b) ≫ sL.proj b' (dL b)) ≫ (e a' b').hom := by
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        congr 1
        simp only [← Category.assoc, ← map_app_comm F]
        simp only [Category.assoc]
        congr 1
        rw [← Category.assoc, map_app_comm F, Category.assoc, ← Category.assoc ((F.obj _).map _),
          map_app_comm F, Category.assoc]
      rw [lhs]
      split_ifs with h
      · subst h
        rw [sL.inj_proj b _ rfl, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_refl,
          Category.id_comp]
      · rw [sL.inj_proj_ne b b' _ h, Functor.map_zero, zero_comp, comp_zero]
    · congr 1
      have lhs : (F.map (sK.inj a (dK a))).app (W b) ≫
          (F.obj (K.X (dK a))).map (sL.inj b (dL b)) ≫
            (F.obj (K.X (dK a))).map (L.d (dL b) (dL b + 1)) ≫
              (F.map (sK.proj a' (dK a))).app (L.X (dL b + 1)) ≫
                (F.obj (V a')).map (sL.proj b' (dL b + 1)) ≫ (e a' b').hom =
          (F.map (sK.inj a (dK a) ≫ sK.proj a' (dK a))).app (W b) ≫
            (F.obj (V a')).map (sL.inj b (dL b) ≫ L.d (dL b) (dL b + 1) ≫
              sL.proj b' (dL b + 1)) ≫ (e a' b').hom := by
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        congr 1
        rw [← Category.assoc ((F.obj (K.X (dK a))).map (L.d (dL b) (dL b + 1))), map_app_comm F,
          Category.assoc, ← Category.assoc ((F.obj (K.X (dK a))).map (sL.inj b (dL b))),
          map_app_comm F, Category.assoc]
      rw [lhs]
      split_ifs with h
      · subst h
        rw [sK.inj_proj a _ rfl, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
          eqToHom_refl, Category.id_comp]
      · rw [sK.inj_proj_ne a a' _ h, Functor.map_zero, NatTrans.app_zero, zero_comp]

end SplitTensorTotal
