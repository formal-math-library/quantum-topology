import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.CategoryTheory.Triangulated.TriangleShift
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Extensions along an adjunction of shifted degree

Let `G` be exact with a right adjoint `R` on derived categories and `P`, `P'` exact functors with
`P M ≅ (R (P' M))⟦q⟧` in degree zero, naturally. The adjunct classes `τ_M ∈ Ext^q(G P M, P' M)` are
natural, commute up to `(-1)^q` with the class of every short exact sequence and are universal:
`y ↦ G y · τ_M` identifies `Ext^m(O, P M)` with `Ext^{m+q}(G O, P' M)`.

## Main results

* `LanglandsSatake.exists_adjointClass`
* `LanglandsSatake.comp_commutes_of_signed`
-/

noncomputable section

universe w w' w'' t t' v v' v'' u u' u''

open CategoryTheory Limits Pretriangulated DerivedCategory CategoryTheory.Abelian

namespace LanglandsSatake

variable {B : Type u''} [Category.{v''} B] [Abelian B]

section Intertwine

variable {C : Type u'} [Category.{v'} C] [Abelian C] [HasDerivedCategory.{t'} C]
  (F F' : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] {q : ℤ}
  (η : ∀ M : B, ShiftedHom ((singleFunctor C 0).obj (F.obj M))
    ((singleFunctor C 0).obj (F'.obj M)) q)
  (hη : ∀ {M N : B} (f : M ⟶ N), (singleFunctor C 0).map (F.map f) ≫ η N =
    η M ≫ ((singleFunctor C 0).map (F'.map f))⟦q⟧' )
  (hzero : ∀ {M N : B} (x : ((singleFunctor C 0).obj (F.obj M))⟦(1 : ℤ)⟧ ⟶
    ((singleFunctor C 0).obj (F'.obj N))⟦q⟧), x = 0)

include hη hzero in
/-- A natural class of degree `q` between exact functors commutes up to the sign of `q` with the
connecting maps, when no class of degree `q - 1` joins their values. -/
theorem signed_singleδ {S : ShortComplex B} (hS : S.ShortExact) {l : ℤ} (hl : q + 1 = l)
    (hl' : 1 + q = l) :
    ShiftedHom.comp (hS.map_of_exact F).singleδ (η S.X₁) hl =
      q.negOnePow • ShiftedHom.comp (η S.X₃) (hS.map_of_exact F').singleδ hl' := by
  subst hl'
  let T₁ := (hS.map_of_exact F).singleTriangle
  let T₂ := (Triangle.shiftFunctor (DerivedCategory C) q).obj
    (hS.map_of_exact F').singleTriangle
  have h₁ : T₁ ∈ distTriang _ := (hS.map_of_exact F).singleTriangle_distinguished
  have h₂ : T₂ ∈ distTriang _ :=
    Triangle.shift_distinguished _ (hS.map_of_exact F').singleTriangle_distinguished q
  let a : T₁.obj₁ ⟶ T₂.obj₁ := η S.X₁
  let b : T₁.obj₂ ⟶ T₂.obj₂ := q.negOnePow • η S.X₂
  let e : T₁.obj₃ ⟶ T₂.obj₃ := η S.X₃
  obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism _ _ h₁ h₂ a b (by
    change (singleFunctor C 0).map (F.map S.f) ≫ (q.negOnePow • η S.X₂) =
      η S.X₁ ≫ (q.negOnePow • ((singleFunctor C 0).map (F'.map S.f))⟦q⟧' )
    rw [Linear.comp_units_smul, Linear.comp_units_smul, hη])
  have hc : c = e := by
    have h0 : T₁.mor₂ ≫ (c - e) = 0 := by
      rw [Preadditive.comp_sub, hc₂]
      change (q.negOnePow • η S.X₂) ≫
          (q.negOnePow • ((singleFunctor C 0).map (F'.map S.g))⟦q⟧' ) -
        (singleFunctor C 0).map (F.map S.g) ≫ η S.X₃ = 0
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, ← hη,
        ← Int.negOnePow_add, Int.negOnePow_even _ ⟨q, rfl⟩, one_smul, sub_self]
    obtain ⟨x, hx⟩ := Triangle.yoneda_exact₃ T₁ h₁ (c - e) h0
    have hx0 : x = 0 := hzero (M := S.X₁) (N := S.X₃) x
    rw [hx0, comp_zero] at hx
    exact sub_eq_zero.1 hx
  subst hc
  have h : (hS.map_of_exact F).singleδ ≫ (η S.X₁)⟦(1 : ℤ)⟧' =
      η S.X₃ ≫ (q.negOnePow • (hS.map_of_exact F').singleδ⟦q⟧' ≫
        (shiftFunctorComm (DerivedCategory C) 1 q).hom.app _) := hc₃
  erw [Linear.comp_units_smul] at h
  unfold ShiftedHom.comp
  erw [reassoc_of% h, Linear.units_smul_comp]
  congr 1
  rw [shiftFunctorComm_eq (DerivedCategory C) 1 q (1 + q) rfl]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rfl

end Intertwine

/-- Two classes of degree one that commute up to the same sign with natural classes have a
composite that commutes exactly with them. -/
theorem comp_commutes_of_signed {C : Type u'} [Category.{v'} C] [Abelian C] [HasExt.{w'} C]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} {q : ℕ} {a : Ext X₁ X₂ 1} {b : Ext X₂ X₃ 1} {a' : Ext Y₁ Y₂ 1}
    {b' : Ext Y₂ Y₃ 1} {t₁ : Ext X₁ Y₁ q} {t₂ : Ext X₂ Y₂ q} {t₃ : Ext X₃ Y₃ q} (s : ℤ)
    (hs : s * s = 1) (ha : a.comp t₂ (add_comm 1 q) = s • t₁.comp a' rfl)
    (hb : b.comp t₃ (add_comm 1 q) = s • t₂.comp b' rfl) :
    (a.comp b (rfl : 1 + 1 = 2)).comp t₃ (add_comm 2 q) =
      t₁.comp (a'.comp b' (rfl : 1 + 1 = 2)) rfl := by
  have hl : ∀ {X Y Z : C} {i j l : ℕ} (x : Ext X Y i) (y : Ext Y Z j) (h : i + j = l),
      (s • x).comp y h = s • x.comp y h := fun x y h =>
    map_zsmul ((Ext.bilinearComp _ _ _ _ _ _ h).flip y) s x
  have hr : ∀ {X Y Z : C} {i j l : ℕ} (x : Ext X Y i) (y : Ext Y Z j) (h : i + j = l),
      x.comp (s • y) h = s • x.comp y h := fun x y h =>
    map_zsmul (Ext.bilinearComp _ _ _ _ _ _ h x) s y
  rw [Ext.comp_assoc a b t₃ (rfl : 1 + 1 = 2) (add_comm 1 q) (by omega), hb, hr,
    ← Ext.comp_assoc a t₂ b' (add_comm 1 q) rfl (by omega), ha, hl, smul_smul, hs, one_smul,
    Ext.comp_assoc t₁ a' b' rfl (rfl : 1 + 1 = 2) (by omega)]

section Adjoint

variable [HasExt.{w''} B] {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A]
  [HasExt.{w} A]
  {C : Type u'} [Category.{v'} C] [Abelian C] [HasDerivedCategory.{t'} C] [HasExt.{w'} C]
  {G : A ⥤ C} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {R : DerivedCategory C ⥤ DerivedCategory A} [R.CommShift ℤ]
  (adj : G.mapDerivedCategory ⊣ R) (P : B ⥤ A) [P.Additive] [PreservesFiniteLimits P]
  [PreservesFiniteColimits P] (P' : B ⥤ C) [P'.Additive] [PreservesFiniteLimits P']
  [PreservesFiniteColimits P'] {q : ℕ}
  (e : P ⋙ singleFunctor A 0 ≅ P' ⋙ singleFunctor C 0 ⋙ R ⋙ shiftFunctor _ (q : ℤ))

include adj e in
/-- The adjunct classes of `P M ≅ (R (P' M))⟦q⟧`: natural, commuting up to sign with the classes of
short exact sequences, and universal among classes out of the values of `G`. -/
theorem exists_adjointClass :
    ∃ τ : ∀ M : B, Ext (G.obj (P.obj M)) (P'.obj M) q,
      (∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (G.map (P.map f))).comp (τ N) (zero_add q) =
        (τ M).comp (Ext.mk₀ (P'.map f)) (add_zero q)) ∧
      (∀ {S : ShortComplex B} (hS : S.ShortExact),
        ((hS.extClass.mapExactFunctor P).mapExactFunctor G).comp (τ S.X₁) (add_comm 1 q) =
          ((-1 : ℤ) ^ q) • (τ S.X₃).comp (hS.extClass.mapExactFunctor P') rfl) ∧
      ∀ (O : A) (M : B) (m l : ℕ) (h : m + q = l), Function.Bijective
        fun y : Ext O (P.obj M) m => (y.mapExactFunctor G).comp (τ M) h := by
  have := comp_preservesFiniteLimits P G
  have := comp_preservesFiniteColimits P G
  let ι := G.mapDerivedCategorySingleFunctor 0
  -- the adjuncts in the derived category
  let θ : ∀ M : B, G.mapDerivedCategory.obj ((singleFunctor A 0).obj (P.obj M)) ⟶
      ((singleFunctor C 0).obj (P'.obj M))⟦(q : ℤ)⟧ := fun M =>
    (adj.homEquiv _ _).symm (e.hom.app M ≫
      (R.commShiftIso (q : ℤ)).inv.app ((singleFunctor C 0).obj (P'.obj M)))
  have hθ : ∀ {M N : B} (f : M ⟶ N),
      G.mapDerivedCategory.map ((singleFunctor A 0).map (P.map f)) ≫ θ N =
        θ M ≫ ((singleFunctor C 0).map (P'.map f))⟦(q : ℤ)⟧' := by
    intro M N f
    simp only [θ]
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
    congr 1
    have h1 := e.hom.naturality f
    have h2 := (R.commShiftIso (q : ℤ)).inv.naturality ((singleFunctor C 0).map (P'.map f))
    dsimp at h1 h2 ⊢
    rw [reassoc_of% h1, Category.assoc, h2]
  -- composing with them is bijective
  have hbase : ∀ (Z : DerivedCategory A) (M : B), Function.Bijective
      fun x : Z ⟶ (singleFunctor A 0).obj (P.obj M) => G.mapDerivedCategory.map x ≫ θ M := by
    intro Z M
    have h : (fun x : Z ⟶ (singleFunctor A 0).obj (P.obj M) =>
        G.mapDerivedCategory.map x ≫ θ M) =
          ((e.app M ≪≫ ((R.commShiftIso (q : ℤ)).app
            ((singleFunctor C 0).obj (P'.obj M))).symm).homToEquiv (Z := Z)).trans
            (adj.homEquiv _ _).symm := by
      funext x
      exact (adj.homEquiv_naturality_left_symm x _).symm
    rw [h]
    exact Equiv.bijective _
  let η : ∀ M : B, ShiftedHom ((singleFunctor C 0).obj (G.obj (P.obj M)))
      ((singleFunctor C 0).obj (P'.obj M)) (q : ℤ) := fun M => ι.inv.app (P.obj M) ≫ θ M
  let τ : ∀ M : B, Ext (G.obj (P.obj M)) (P'.obj M) q := fun M => Ext.homEquiv.symm (η M)
  have hτ : ∀ M, (τ M).hom = η M := fun M => Ext.homEquiv.apply_symm_apply (η M)
  have hη : ∀ {M N : B} (f : M ⟶ N),
      (singleFunctor C 0).map ((P ⋙ G).map f) ≫ η N =
        η M ≫ ((singleFunctor C 0).map (P'.map f))⟦(q : ℤ)⟧' := by
    intro M N f
    have h := ι.inv.naturality (P.map f)
    dsimp [η] at h ⊢
    rw [reassoc_of% h, hθ, Category.assoc]
  have hzero : ∀ {M N : B} (x : ((singleFunctor C 0).obj ((P ⋙ G).obj M))⟦(1 : ℤ)⟧ ⟶
      ((singleFunctor C 0).obj (P'.obj N))⟦(q : ℤ)⟧), x = 0 := by
    intro M N x
    let f := (G.mapDerivedCategory.commShiftIso (1 : ℤ)).app ((singleFunctor A 0).obj (P.obj M)) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (ι.app (P.obj M))
    obtain ⟨y, hy⟩ := (hbase _ N).2 (f.hom ≫ x)
    have : TStructure.t.IsLE (((singleFunctor A 0).obj (P.obj M))⟦(1 : ℤ)⟧) (-1) :=
      TStructure.t.isLE_shift _ 0 1 (-1) (by omega)
    have hy0 : y = 0 := TStructure.t.zero y (-1) 0 (by omega)
    rw [← cancel_epi f.hom, comp_zero, ← hy, hy0]
    simp
  refine ⟨τ, fun {M N} f => Ext.ext ?_, fun {S} hS => Ext.ext ?_, fun O M m l h => ?_⟩
  · simp only [Ext.comp_hom, Ext.mk₀_hom, hτ, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
    exact hη f
  · have hsmul : ∀ {X Y : C} {n : ℕ} (a : ℤ) (x : Ext X Y n), (a • x).hom = a • x.hom :=
      fun a x => map_zsmul Ext.homAddEquiv a x
    rw [hsmul, Ext.comp_hom, Ext.comp_hom, hτ, hτ, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_extClass]
    erw [Ext.mapExactFunctor_extClass, ShortComplex.ShortExact.extClass_hom,
      ShortComplex.ShortExact.extClass_hom]
    have hs := signed_singleδ (P ⋙ G) P' η hη hzero hS (l := ((q + 1 : ℕ) : ℤ))
      (by omega) (by omega)
    rw [Units.smul_def, Int.negOnePow_def] at hs
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hs
    exact hs
  · -- transport of the bijection to classes of degree `m`
    let Z := (singleFunctor A 0).obj O
    let T := (singleFunctor A 0).obj (P.obj M)
    have key : Function.Bijective fun y : ShiftedHom Z T (m : ℤ) =>
        (y.map G.mapDerivedCategory).comp (θ M : ShiftedHom (G.mapDerivedCategory.obj T)
          ((singleFunctor C 0).obj (P'.obj M)) (q : ℤ)) (by omega : (q : ℤ) + m = l) := by
      let Z' := Z⟦-(m : ℤ)⟧
      let u : Z'⟦(m : ℤ)⟧ ≅ Z := (shiftEquiv (DerivedCategory A) (m : ℤ)).counitIso.app Z
      let v := (shiftFunctorAdd' (DerivedCategory C) (q : ℤ) m l (by omega)).app
        ((singleFunctor C 0).obj (P'.obj M))
      let w := (G.mapDerivedCategory.commShiftIso (m : ℤ)).app Z'
      let E : (Z ⟶ T⟦(m : ℤ)⟧) ≃ (G.mapDerivedCategory.obj Z ⟶
          ((singleFunctor C 0).obj (P'.obj M))⟦(l : ℤ)⟧) :=
        (u.symm.homFromEquiv).trans (((shiftEquiv (DerivedCategory A) (m : ℤ)).fullyFaithfulFunctor.homEquiv
          (X := Z') (Y := T)).symm.trans
          ((Equiv.ofBijective _ (hbase Z' M)).trans
          (((shiftEquiv (DerivedCategory C) (m : ℤ)).fullyFaithfulFunctor.homEquiv).trans
          (((G.mapDerivedCategory.mapIso u).symm ≪≫ w).symm.homCongr v.symm))))
      convert E.bijective using 1
      funext y
      obtain ⟨y', hy'⟩ := (shiftFunctor (DerivedCategory A) (m : ℤ)).map_surjective (u.hom ≫ y)
      have hy : y = u.inv ≫ y'⟦(m : ℤ)⟧' := by rw [hy', Iso.inv_hom_id_assoc]
      subst hy
      have hn := (G.mapDerivedCategory.commShiftIso (m : ℤ)).hom.naturality y'
      dsimp at hn
      have hE : ((shiftEquiv (DerivedCategory A) (m : ℤ)).fullyFaithfulFunctor.homEquiv
          (X := Z') (Y := T)).symm (u.symm.homFromEquiv (u.inv ≫ y'⟦(m : ℤ)⟧' )) = y' := by
        refine (Equiv.symm_apply_eq _).2 ?_
        exact u.hom_inv_id_assoc _
      refine Eq.trans ?_ (congrArg (fun x => ((G.mapDerivedCategory.mapIso u).symm ≪≫ w).symm.homCongr
        v.symm ((G.mapDerivedCategory.map x ≫ θ M)⟦(m : ℤ)⟧' )) hE).symm
      simp only [w, v, ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc]
      rw [reassoc_of% hn]
      simp [T]
    let L := (singleFunctor C 0).obj (G.obj O)
    have h2 : (fun y : Ext O (P.obj M) m => ((y.mapExactFunctor G).comp (τ M) h).hom) =
        fun y : Ext O (P.obj M) m => ι.inv.app O ≫
          (y.hom.map G.mapDerivedCategory).comp (θ M : ShiftedHom (G.mapDerivedCategory.obj T)
            ((singleFunctor C 0).obj (P'.obj M)) (q : ℤ)) (by omega : (q : ℤ) + m = l) := by
      funext y
      rw [Ext.comp_hom, Ext.mapExactFunctor_hom, hτ]
      simp only [ShiftedHom.comp, η, ι, Category.assoc, ← Functor.map_comp_assoc,
        Iso.hom_inv_id_app_assoc]
    have h3 : Function.Bijective
        (fun y : Ext O (P.obj M) m => ((y.mapExactFunctor G).comp (τ M) h).hom) := by
      rw [h2]
      exact ((ι.app O).homFromEquiv).bijective.comp
        (key.comp (Ext.homEquiv (X := O) (Y := P.obj M) (n := m)).bijective)
    exact ((Ext.homEquiv (X := G.obj O) (Y := P'.obj M) (n := l)).bijective.of_comp_iff' _).1 h3

end Adjoint

end LanglandsSatake

end
