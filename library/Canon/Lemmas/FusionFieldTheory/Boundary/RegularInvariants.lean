/-
The components of objects at the regular boundary of graded vector spaces.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularTranslations
import Canon.Lemmas.FusionFieldTheory.Dualizable.SplitProduct
import Canon.Lemmas.TensorCat.Dual.Generation
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.TwistedGroupCategory

/-!
# The components of the regular boundary

Let `E = C ⊠ Cᵐᵒᵖ` for `C = Vec_G^ω`. Every object of `E` is cut out by pairs of lines, and pairs
of different degrees have no maps between them. If an object receives, for each degree
`b`, only one pair `(a b, b)`, and this one once, it is their orthogonal sum. A translation by
`(x, g)` carries only the pair of second degree one to that of second degree `g`.

* `FusionFieldTheory.Boundary.pair_hom_eq_zero`: no maps between different degrees.
* `FusionFieldTheory.Boundary.exists_eq_smul_id_pair`: a pair has scalar endomorphisms.
* `FusionFieldTheory.Boundary.exists_sum_pairs`: pairs of lines exhaust `E`.
* `FusionFieldTheory.Boundary.exists_pair_components`: the components.
* `FusionFieldTheory.Boundary.translation_hom_eq_zero`: translations of the components.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
  TensorCat.VecG MonoidalOpposite

open scoped MonoidalRightAction TensorProduct

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w v

section Deligne

variable {k : Type w} [Field k]

/-- In a Deligne tensor product a pair of objects with scalar endomorphisms has scalar
endomorphisms. -/
private theorem exists_eq_smul_id_of_pair {M N L : Type (v + 1)} [Category.{v} M] [Preadditive M]
    [Linear k M] [IsFiniteAbelian k M] [Category.{v} N] [Preadditive N] [Linear k N]
    [IsFiniteAbelian k N] [Category.{v} L] [Preadditive L] [Linear k L] {T : M ⥤ N ⥤ L}
    (hT : IsDeligneTensorProduct k T) (S : M) (S' : N)
    (hS : ∀ x : S ⟶ S, ∃ c : k, x = c • 𝟙 S) (hS' : ∀ x : S' ⟶ S', ∃ c : k, x = c • 𝟙 S')
    (φ : (T.obj S).obj S' ⟶ (T.obj S).obj S') : ∃ c : k, φ = c • 𝟙 _ := by
  obtain ⟨a, ha⟩ := hT.abelian
  subst ha
  obtain ⟨ε, -⟩ := hT.exists_linearEquiv_hom S S S' S'
  by_cases h : 𝟙 ((T.obj S).obj S') = 0
  · exact ⟨0, by rw [← Category.comp_id φ, h, Limits.comp_zero, zero_smul]⟩
  have hle : Module.finrank k ((T.obj S).obj S' ⟶ (T.obj S).obj S') ≤ 1 := by
    rw [← ε.finrank_eq, Module.finrank_tensorProduct]
    exact Nat.mul_le_mul (finrank_le_one (𝟙 S) fun x => (hS x).imp fun c hc => hc.symm)
      (finrank_le_one (𝟙 S') fun x => (hS' x).imp fun c hc => hc.symm)
  have : Module.Finite k (S ⟶ S) := Module.Finite.of_surjective
    (LinearMap.toSpanSingleton k _ (𝟙 S)) fun x => (hS x).imp fun c hc => hc.symm
  have : Module.Finite k (S' ⟶ S') := Module.Finite.of_surjective
    (LinearMap.toSpanSingleton k _ (𝟙 S')) fun x => (hS' x).imp fun c hc => hc.symm
  have : FiniteDimensional k ((T.obj S).obj S' ⟶ (T.obj S).obj S') := Module.Finite.equiv ε
  have h1 : Module.finrank k ((T.obj S).obj S' ⟶ (T.obj S).obj S') = 1 :=
    le_antisymm hle (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, h⟩)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h).1 h1 φ
  exact ⟨c, hc.symm⟩

end Deligne

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)

/-- Pairs of lines of different degrees have no maps between them. -/
theorem pair_hom_eq_zero {a b a' b' : G} (h : a ≠ a' ∨ b ≠ b')
    (x : P.functor.obj (single k ω a, mop (single k ω b)) ⟶
      P.functor.obj (single k ω a', mop (single k ω b'))) : x = 0 := by
  let C := VecG.finTensorCat k ω
  let _ : Preadditive C.carrierᴹᵒᵖ := mopPreadditiveStructure C.carrier
  let _ : Linear k C.carrierᴹᵒᵖ := mopLinearStructure C.carrier k
  obtain ⟨ε, -⟩ := P.isDeligneTensorProduct.exists_linearEquiv_hom (k := k)
    (single k ω a : C.carrier) (single k ω a' : C.carrier)
    (mop (single k ω b) : C.mop.carrier) (mop (single k ω b') : C.mop.carrier)
  have hz : ∀ (f : (single k ω a : C.carrier) ⟶ single k ω a')
      (f' : (mop (single k ω b) : C.mop.carrier) ⟶ mop (single k ω b')), f ⊗ₜ[k] f' = 0 :=
    fun f f' => h.elim (fun ha => by rw [single_hom_eq_zero ha f]; exact TensorProduct.zero_tmul _ f')
      fun hb => by
        rw [show f' = 0 from (unmopEquiv C.carrier).functor.map_injective
          ((single_hom_eq_zero hb _).trans (single_hom_eq_zero hb _).symm)]
        exact TensorProduct.tmul_zero _ f
  have : Subsingleton (((single k ω a : C.carrier) ⟶ single k ω a') ⊗[k]
      ((mop (single k ω b) : C.mop.carrier) ⟶ mop (single k ω b'))) :=
    ⟨fun t t' => by
      suffices h0 : ∀ t : ((single k ω a : C.carrier) ⟶ single k ω a') ⊗[k]
          ((mop (single k ω b) : C.mop.carrier) ⟶ mop (single k ω b')), t = 0 by rw [h0 t, h0 t']
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul f f' => exact hz f f'
      | add t t' ht ht' => rw [ht, ht', add_zero]⟩
  exact (ε.symm.injective (this.allEq _ _) : x = 0)

/-- A pair of lines has only scalar endomorphisms. -/
theorem exists_eq_smul_id_pair (a b : G)
    (φ : P.functor.obj (single k ω a, mop (single k ω b)) ⟶
      P.functor.obj (single k ω a, mop (single k ω b))) : ∃ x : k, φ = x • 𝟙 _ := by
  let C := VecG.finTensorCat k ω
  let S : C.carrier := single k ω a
  let S' : C.mop.carrier := mop (single k ω b)
  have hS : ∀ x : S ⟶ S, ∃ c : k, x = c • 𝟙 S := fun x => ⟨_, single_hom_eq_smul_id x⟩
  let _ : Preadditive C.carrierᴹᵒᵖ := mopPreadditiveStructure C.carrier
  let _ : Linear k C.carrierᴹᵒᵖ := mopLinearStructure C.carrier k
  let F : C.mop.carrier ⥤ C.carrier := (unmopEquiv C.carrier).functor
  have : F.Additive := unmopFunctor_additive C.carrier
  have : F.Linear k := unmopFunctor_linear C.carrier k
  have : F.IsEquivalence := (unmopEquiv C.carrier).isEquivalence_functor
  refine exists_eq_smul_id_of_pair P.isDeligneTensorProduct S S' hS (fun x => ?_) φ
  obtain ⟨c, hc⟩ : ∃ c : k, F.map x = c • 𝟙 _ := ⟨_, single_hom_eq_smul_id (F.map x)⟩
  exact ⟨c, F.map_injective (by rw [hc, F.map_smul, F.map_id]; rfl)⟩

/-- Every object of the product is cut out by pairs of lines. -/
theorem exists_sum_pairs [IsSemisimple E.carrier] (e : E.carrier) :
    ∃ (J : Type) (_ : Fintype J) (a b : J → G)
      (p : ∀ j, e ⟶ P.functor.obj (single k ω (a j), mop (single k ω (b j))))
      (i : ∀ j, P.functor.obj (single k ω (a j), mop (single k ω (b j))) ⟶ e),
      ∑ j, p j ≫ i j = 𝟙 e := by
  classical
  let C := VecG.finTensorCat k ω
  let _ : Preadditive C.carrierᴹᵒᵖ := mopPreadditiveStructure C.carrier
  let T := Functor.curry.obj P.functor
  have hT : IsDeligneTensorProduct k T := P.isDeligneTensorProduct
  obtain ⟨m, n, q, hq⟩ := hT.exists_epi e
  obtain ⟨⟨s, hs⟩⟩ := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k q
  let X : VecG k ω := m
  let Y : VecG k ω := unmop (show C.carrierᴹᵒᵖ from n)
  have : (T.obj m).Additive := (hT.isRightExactBilinear.1 m).1
  have hY : ∑ y, (show (mop Y : C.mop.carrier) ⟶ mop Y from (proj Y y ≫ incl Y y).mop) =
      𝟙 (mop Y : C.mop.carrier) :=
    (unmopEquiv C.carrier).functor.map_injective (by
      have : (unmopEquiv C.carrier).functor.Additive := unmopFunctor_additive C.carrier
      rw [Functor.map_sum, CategoryTheory.Functor.map_id]
      exact proj_incl_total Y)
  let sX (x : X.ι) : C.carrier := single k ω (X.deg x)
  let sY (y : Y.ι) : C.mop.carrier := mop (single k ω (Y.deg y))
  let ix (x : X.ι) : sX x ⟶ m := incl X x
  let px (x : X.ι) : m ⟶ sX x := proj X x
  let iy (y : Y.ι) : sY y ⟶ n := (incl Y y).mop
  let py (y : Y.ι) : n ⟶ sY y := (proj Y y).mop
  have hx : ∑ x, px x ≫ ix x = 𝟙 m := proj_incl_total X
  have hy : ∑ y, py y ≫ iy y = 𝟙 n := hY
  have h1 : ∀ p : X.ι × Y.ι, ((T.map (px p.1)).app n ≫ (T.obj (sX p.1)).map (py p.2)) ≫
      (T.map (ix p.1)).app (sY p.2) ≫ (T.obj m).map (iy p.2) =
      (T.map (px p.1 ≫ ix p.1)).app n ≫ (T.obj m).map (py p.2 ≫ iy p.2) := fun p => by
    rw [T.map_comp, NatTrans.comp_app, Functor.map_comp]
    simp only [Category.assoc]
    simp only [← NatTrans.naturality_assoc]
  have : (T.flip.obj n).Additive := (hT.isRightExactBilinear.2 n).1
  have hsum : ∑ p : X.ι × Y.ι, ((T.map (px p.1)).app n ≫ (T.obj (sX p.1)).map (py p.2)) ≫
      (T.map (ix p.1)).app (sY p.2) ≫ (T.obj m).map (iy p.2) = 𝟙 ((T.obj m).obj n) := by
    refine (Finset.sum_congr rfl fun p _ => h1 p).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [← Preadditive.comp_sum, ← Functor.map_sum, hy, CategoryTheory.Functor.map_id,
      Category.comp_id]
    show ∑ x, (T.flip.obj n).map (px x ≫ ix x) = _
    rw [← Functor.map_sum, hx]
    exact (T.flip.obj n).map_id m
  refine ⟨X.ι × Y.ι, inferInstance, fun p => X.deg p.1, fun p => Y.deg p.2,
    fun p => s ≫ (T.map (px p.1)).app n ≫ (T.obj (sX p.1)).map (py p.2),
    fun p => ((T.map (ix p.1)).app (sY p.2) ≫ (T.obj m).map (iy p.2)) ≫ q, ?_⟩
  have h := congrArg (fun t => s ≫ t ≫ q) hsum
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp, Category.assoc] at h
  refine (Finset.sum_congr rfl fun p _ => ?_).trans (h.trans hs)
  exact (Category.assoc _ _ _).trans (congrArg (s ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))

/-- An object that receives one pair of each second degree, once, is the sum of these pairs. -/
theorem exists_pair_components [Fintype G] [IsSemisimple E.carrier] {e : E.carrier} (a : G → G)
    (ι : ∀ b, P.functor.obj (single k ω (a b), mop (single k ω b)) ⟶ e)
    (honly : ∀ a' b, a' ≠ a b →
      ∀ x : P.functor.obj (single k ω a', mop (single k ω b)) ⟶ e, x = 0)
    (hline : ∀ b (x : P.functor.obj (single k ω (a b), mop (single k ω b)) ⟶ e),
      ∃ r : k, x = r • ι b) (hne : ∀ b, ι b ≠ 0) :
    ∃ π : ∀ b, e ⟶ P.functor.obj (single k ω (a b), mop (single k ω b)),
      ∑ b, π b ≫ ι b = 𝟙 e ∧ (∀ b, ι b ≫ π b = 𝟙 _) ∧
        ∀ b b', b ≠ b' → ι b ≫ π b' = 0 := by
  classical
  obtain ⟨J, _, a', b', p, i, hsum⟩ := exists_sum_pairs P e
  have key : ∀ j, ∃ t : e ⟶ P.functor.obj (single k ω (a (b' j)), mop (single k ω (b' j))),
      p j ≫ i j = t ≫ ι (b' j) := fun j => by
    by_cases hj : a' j = a (b' j)
    · let c : P.functor.obj (single k ω (a (b' j)), mop (single k ω (b' j))) ⟶
          P.functor.obj (single k ω (a' j), mop (single k ω (b' j))) :=
        eqToHom (by rw [hj])
      obtain ⟨r, hr⟩ := hline (b' j) (c ≫ i j)
      refine ⟨p j ≫ eqToHom (by rw [hj]) ≫ (r • 𝟙 _), ?_⟩
      rw [Category.assoc, Category.assoc, Linear.smul_comp, Category.id_comp, ← hr]
      simp [c]
    · exact ⟨0, by rw [honly _ _ hj (i j), comp_zero, zero_comp]⟩
  choose t ht using key
  let π (b : G) : e ⟶ P.functor.obj (single k ω (a b), mop (single k ω b)) :=
    ∑ j, if h : b' j = b then t j ≫ eqToHom (by rw [h]) else 0
  have horth : ∀ b b'', b ≠ b'' → ι b ≫ π b'' = 0 := fun b b'' h => pair_hom_eq_zero P (Or.inr h) _
  suffices htot : ∑ b, π b ≫ ι b = 𝟙 e by
    refine ⟨π, htot, fun b => ?_, horth⟩
    obtain ⟨r, hr⟩ := exists_eq_smul_id_pair P (a b) b (ι b ≫ π b)
    have h1 : (ι b ≫ π b) ≫ ι b = ι b := by
      conv_rhs => rw [← Category.comp_id (ι b), ← htot, Preadditive.comp_sum,
        Finset.sum_eq_single b (fun b'' _ h => by rw [reassoc_of% (horth b b'' h.symm), zero_comp])
          (fun h => absurd (Finset.mem_univ _) h)]
      rw [Category.assoc]
    rw [hr, Linear.smul_comp, Category.id_comp] at h1
    rw [hr, show r = 1 from smul_left_injective k (hne b) (h1.trans (one_smul k _).symm),
      one_smul]
  simp only [π, Preadditive.sum_comp]
  rw [Finset.sum_comm, ← hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (b' j) (fun b _ hb => by rw [dif_neg (Ne.symm hb), zero_comp])
    (fun h => absurd (Finset.mem_univ _) h), dif_pos rfl, ht j]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A translation by a pair with second degree `g` has no maps from a pair of second degree
`b ≠ 1` to one of second degree `g`. -/
theorem translation_hom_eq_zero (f : vectRegular E ⟶ vectRegular E) {x g : G}
    (ef : f.toFunctor.obj (𝟙_ E.carrier) ≅ P.functor.obj (single k ω x, mop (single k ω g)))
    {a b a' : G} (hb : b ≠ 1)
    (φ : (show E.carrier from f.toFunctor.obj (P.functor.obj (single k ω a, mop (single k ω b)))) ⟶
      P.functor.obj (single k ω a', mop (single k ω g))) : φ = 0 := by
  let pr (x y : G) : E.carrier := P.functor.obj (single k ω x, mop (single k ω y))
  obtain ⟨lh⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) x a
  obtain ⟨lg⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) b g
  let F : E.carrier ⥤ E.carrier := f.toFunctor
  let _ : F.RightLinear E.carrier := f.rightLinear
  let e₁ : F.obj (pr a b) ≅ F.obj (𝟙_ E.carrier) ⊗ pr a b :=
    F.mapIso (MonoidalCategory.leftUnitor _).symm ≪≫
      (Functor.RightLinear.μᵣIso F (𝟙_ E.carrier) (pr a b)).symm
  let e₂ : pr x g ⊗ pr a b ≅ pr (x * a) (b * g) :=
    Functor.Monoidal.μIso P.functor _ _ ≪≫ P.functor.mapIso (lh.prod (lg.mop))
  let e₃ : F.obj (pr a b) ≅ pr (x * a) (b * g) :=
    e₁ ≪≫ whiskerRightIso (show F.obj (𝟙_ E.carrier) ≅ pr x g from ef) _ ≪≫ e₂
  exact (cancel_epi e₃.inv).1 ((pair_hom_eq_zero P
    (Or.inr fun hbg => hb (mul_eq_right.1 hbg)) (e₃.inv ≫ φ)).trans comp_zero.symm)

end FusionFieldTheory.Boundary
