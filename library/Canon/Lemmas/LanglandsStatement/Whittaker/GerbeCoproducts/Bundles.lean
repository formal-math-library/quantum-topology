import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Diagonal
import Canon.Lemmas.LanglandsStatement.Whittaker.BunCharts
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Coproduct

/-!
# Coproducts of bundles over algebras

Two bundles on a smooth projective curve over algebras `R` and `S` have a coproduct: the universal
isomorphism of their pullbacks to `R ⊗ S`, over an algebra of finite type over `R ⊗ S`.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_coproduct_of_universalPair`: coproducts from universal
  pairs over tensor products of algebras.
* `ClassicalLanglands.BunPoint.exists_coproduct`: the coproduct.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TensorProduct BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands.BunPoint

/-- An algebra of finite type over the tensor product of two algebras of finite type is of finite
type. -/
theorem finiteType_of_productMap {k A B C : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] {f : A →ₐ[k] C} {g : B →ₐ[k] C}
    (h : (Algebra.TensorProduct.productMap f g).toRingHom.FiniteType) : Algebra.FiniteType k C := by
  have h2 : Algebra.FiniteType k (A ⊗[k] B) :=
    Algebra.FiniteType.trans (R := k) (S := A) ‹_› inferInstance
  have hk := h.comp (RingHom.finiteType_algebraMap.2 h2)
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at hk
  exact RingHom.finiteType_algebraMap.1 hk

section Family

variable {K : CommRingCat.{u}} {X G : Over (Spec K)} [GrpObj G]

/-- The map of families of a composite. -/
theorem familyMap_comp {A D E : BunPoint X G} (m : A ⟶ D) (n : D ⟶ E) :
    familyMap (m ≫ n) = familyMap n ≫ familyMap m := by
  refine Bun.Hom.ext' ?_ ?_
  · change (algSpec K).map (m.map ≫ n.map).op = _
    rw [op_comp, Functor.map_comp]
    rfl
  · change (m ≫ n).torsor.hom = n.torsor.hom ≫ m.torsor.hom
    rfl

/-- A morphism of points is determined by its map of families. -/
theorem familyMap_injective {A D : BunPoint X G} {m n : A ⟶ D} (h : familyMap m = familyMap n) :
    m = n :=
  Hom.ext (Quiver.Hom.op_inj ((algSpec K).map_injective (congrArg Bun.Hom.base h)))
    (congrArg (fun φ : family D ⟶ family A => φ.map.hom) h)

end Family

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Two bundles over one algebra have a pair of morphisms from them over one map of algebras, of
finite type, that is universal among such pairs. -/
theorem exists_universalPair {P : CommAlgCat.{u} k}
    (E E' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op P))) :
    ∃ (c : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (p : (⟨P, E⟩ : BunPoint X _) ⟶ c) (q : (⟨P, E'⟩ : BunPoint X _) ⟶ c),
      p.map = q.map ∧ p.map.hom.toRingHom.FiniteType ∧
      ∀ {D : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
        (f : (⟨P, E⟩ : BunPoint X _) ⟶ D) (g : (⟨P, E'⟩ : BunPoint X _) ⟶ D),
        f.map = g.map → ∃! t : c ⟶ D, p ≫ t = f ∧ q ≫ t = g := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨x, hx⟩ := CurveBridge.exists_isClosed_singleton X.hom
  obtain ⟨C, -⟩ := Picard.exists_twoChartCover_notMem X.hom ⟨x, hx⟩
  obtain ⟨c₀, φ, ψ, hφψ, haff, hft, huniv⟩ := Bun.exists_universalPair
    (family (⟨P, E⟩ : BunPoint X _)) (family (⟨P, E'⟩ : BunPoint X _)) rfl
    (inferInstanceAs (IsAffine (Spec _))) C
  replace hφψ : φ.base = ψ.base := (Category.comp_id _).symm.trans hφψ
  have : IsAffine c₀.base.left :=
    have : IsAffineHom φ.base.left := haff
    have : IsAffine (family (⟨P, E⟩ : BunPoint X _)).base.left :=
      inferInstanceAs (IsAffine (Spec _))
    isAffine_of_isAffineHom φ.base.left
  obtain ⟨W, _, _, ⟨e⟩⟩ := Bun.exists_specIso c₀.base
  let c : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
    ⟨CommAlgCat.of k W, c₀.torsor.pullback (X ◁ e.hom)⟩
  let γ : family c ⟶ c₀ := ⟨e.hom, .ofPullback _ _⟩
  have : IsIso γ :=
    have : IsIso (Bun.toBase.map γ) := inferInstanceAs (IsIso e.hom)
    Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) γ
  let φ' : family c ⟶ family (⟨P, E⟩ : BunPoint X _) := γ ≫ φ
  obtain ⟨p, hp⟩ := exists_familyMap_eq φ'
  let ψ' : family c ⟶ family (⟨P, E'⟩ : BunPoint X _) := γ ≫ ψ
  obtain ⟨q, hq⟩ := exists_familyMap_eq ψ'
  have hpb : (algSpec (CommRingCat.of k)).map p.map.op = γ.base ≫ φ.base :=
    congrArg Bun.Hom.base hp
  have hqb : (algSpec (CommRingCat.of k)).map q.map.op = γ.base ≫ ψ.base :=
    congrArg Bun.Hom.base hq
  refine ⟨c, p, q, ?_, ?_, fun {D} f g hfg => ?_⟩
  · exact Quiver.Hom.op_inj ((algSpec _).map_injective
      (hpb.trans ((congrArg (γ.base ≫ ·) hφψ).trans hqb.symm)))
  · have : LocallyOfFiniteType φ.base.left := hft
    have : IsIso γ.base.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    have hloc : LocallyOfFiniteType ((algSpec (CommRingCat.of k)).map p.map.op).left := by
      rw [hpb]
      exact inferInstanceAs (LocallyOfFiniteType (γ.base.left ≫ φ.base.left))
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hloc
  have hD : IsAffine (Bun.toBase.obj (family D)).left := isAffine_Spec _
  have hb : (familyMap f).base = (familyMap g).base := by
    change (algSpec _).map f.map.op = (algSpec _).map g.map.op
    rw [hfg]
  have hb' : Bun.toBase.map (familyMap f) ≫ eqToHom rfl = Bun.toBase.map (familyMap g) := by
    rw [eqToHom_refl]
    exact (Category.comp_id _).trans hb
  obtain ⟨χ, ⟨hχφ, hχψ⟩, hχu⟩ := huniv (family D) (familyMap f) (familyMap g) hD hb'
  let χ' : family D ⟶ family c := χ ≫ inv γ
  obtain ⟨t, ht⟩ := exists_familyMap_eq χ'
  have hp' : familyMap p = γ ≫ φ := hp
  have hq' : familyMap q = γ ≫ ψ := hq
  have ht' : familyMap t = χ ≫ inv γ := ht
  refine ⟨t, ⟨familyMap_injective ?_, familyMap_injective ?_⟩,
    fun t' ⟨ht₁, ht₂⟩ => familyMap_injective ?_⟩
  · rw [familyMap_comp, hp', ht', Category.assoc, IsIso.inv_hom_id_assoc, hχφ]
  · rw [familyMap_comp, hq', ht', Category.assoc, IsIso.inv_hom_id_assoc, hχψ]
  have hγ : familyMap t' ≫ γ = χ := hχu _ ⟨by
    rw [← ht₁, familyMap_comp, hp', Category.assoc], by
    rw [← ht₂, familyMap_comp, hq', Category.assoc]⟩
  rw [ht', ← hγ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end ClassicalLanglands.BunPoint

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- The tensor product of two algebras is their coproduct. -/
theorem existsUnique_tensor_desc {A B R : CommAlgCat.{u} k} (f : A ⟶ R) (g : B ⟶ R) :
    ∃! h : CommAlgCat.of k (A ⊗[k] B) ⟶ R,
      CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ h = f ∧
        CommAlgCat.ofHom Algebra.TensorProduct.includeRight ≫ h = g := by
  refine ⟨CommAlgCat.ofHom (Algebra.TensorProduct.productMap f.hom g.hom),
    ⟨CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _),
      CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)⟩, ?_⟩
  rintro h ⟨rfl, rfl⟩
  exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext
    (Algebra.TensorProduct.productMap_left _ _).symm
    (Algebra.TensorProduct.productMap_right _ _).symm)

/-- Two points have a coproduct when their lifts `A` and `B` to the tensor product of their
algebras have a universal pair of morphisms over one map of algebras; the algebra of the coproduct
is then that of the pair. -/
theorem exists_coproduct_of_universalPair (S : ClassicalPrestack k) {a b A B c : S.obj}
    {T : CommAlgCat.{u} k} (ιa : S.p.obj a ⟶ T) (ιb : S.p.obj b ⟶ T)
    (hT : ∀ {R : CommAlgCat.{u} k} (f : S.p.obj a ⟶ R) (g : S.p.obj b ⟶ R),
      ∃! h : T ⟶ R, ιa ≫ h = f ∧ ιb ≫ h = g)
    (eA : T ≅ S.p.obj A) (eB : T ≅ S.p.obj B) (α : a ⟶ A) (β : b ⟶ B)
    (hα : S.p.map α = ιa ≫ eA.hom) (hβ : S.p.map β = ιb ≫ eB.hom) (p : A ⟶ c) (q : B ⟶ c)
    (hpq : eA.hom ≫ S.p.map p = eB.hom ≫ S.p.map q)
    (huniv : ∀ {z : S.obj} (f : A ⟶ z) (g : B ⟶ z),
      eA.hom ≫ S.p.map f = eB.hom ≫ S.p.map g → ∃! t : c ⟶ z, p ≫ t = f ∧ q ≫ t = g)
    {z : S.obj} (f : a ⟶ z) (g : b ⟶ z) :
    ∃! t : c ⟶ z, (α ≫ p) ≫ t = f ∧ (β ≫ q) ≫ t = g := by
  obtain ⟨h, ⟨hha, hhb⟩, hhu⟩ := hT (S.p.map f) (S.p.map g)
  obtain ⟨f', hf', hαf⟩ := S.exists_factor α f (eA.inv ≫ h)
    (by rw [hα, Category.assoc, Iso.hom_inv_id_assoc, hha])
  obtain ⟨g', hg', hβg⟩ := S.exists_factor β g (eB.inv ≫ h)
    (by rw [hβ, Category.assoc, Iso.hom_inv_id_assoc, hhb])
  obtain ⟨t, ⟨htp, htq⟩, htu⟩ := huniv f' g'
    (by rw [hf', hg', Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc])
  refine ⟨t, ⟨by rw [Category.assoc, htp, hαf], by rw [Category.assoc, htq, hβg]⟩,
    fun t' ⟨ht₁, ht₂⟩ => ?_⟩
  rw [Category.assoc] at ht₁ ht₂
  have hh : eA.hom ≫ S.p.map (p ≫ t') = h := hhu _ ⟨by
    rw [← Category.assoc, ← hα, ← S.p.map_comp, ht₁], by
    rw [← ht₂, S.p.map_comp β, hβ, S.p.map_comp, S.p.map_comp, reassoc_of% hpq, Category.assoc]⟩
  refine htu t' ⟨S.hom_ext_of_factor α ?_ (ht₁.trans hαf.symm),
    S.hom_ext_of_factor β ?_ (ht₂.trans hβg.symm)⟩
  · rw [hf', ← hh, Iso.inv_hom_id_assoc]
  · rw [hg', ← hh, S.p.map_comp p, reassoc_of% hpq, ← S.p.map_comp, Iso.inv_hom_id_assoc]

end DerivedGeometry.ClassicalPrestack

namespace ClassicalLanglands.BunPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Coproducts of bundles.** Two bundles have a coproduct, over an algebra of finite type over
the tensor product of their algebras. -/
theorem exists_coproduct
    (a b : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    ∃ (c : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (m : a ⟶ c) (n : b ⟶ c),
      (∀ {D : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (f : a ⟶ D)
        (g : b ⟶ D), ∃! t : c ⟶ D, m ≫ t = f ∧ n ≫ t = g) ∧
      (Algebra.TensorProduct.productMap m.map.hom n.map.hom).toRingHom.FiniteType := by
  let P : CommAlgCat.{u} (CommRingCat.of k) :=
    CommAlgCat.of _ (a.algebra ⊗[(CommRingCat.of k : Type u)] b.algebra)
  let ia : a.algebra ⟶ P := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let ib : b.algebra ⟶ P := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  obtain ⟨c, p, q, hpq, hft, huniv⟩ := exists_universalPair
    (a.torsor.pullback (X ◁ (algSpec _).map ia.op)) (b.torsor.pullback (X ◁ (algSpec _).map ib.op))
  let A : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
    ⟨P, a.torsor.pullback (X ◁ (algSpec _).map ia.op)⟩
  let B : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
    ⟨P, b.torsor.pullback (X ◁ (algSpec _).map ib.op)⟩
  let α : a ⟶ A := { map := ia, torsor := .ofPullback _ _ }
  let β : b ⟶ B := { map := ib, torsor := .ofPullback _ _ }
  refine ⟨c, α ≫ p, β ≫ q, fun {D} f g => ?_, ?_⟩
  · exact (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      ).exists_coproduct_of_universalPair (A := A) (B := B) ia ib
      (fun f' g' => DerivedGeometry.ClassicalPrestack.existsUnique_tensor_desc f' g')
      (Iso.refl P) (Iso.refl P) α β (Category.comp_id ia).symm (Category.comp_id ib).symm p q
      ((Category.id_comp _).trans (hpq.trans (Category.id_comp _).symm))
      (fun f' g' hfg => huniv f' g' ((Category.id_comp _).symm.trans
        (hfg.trans (Category.id_comp _)))) f g
  have hprod : Algebra.TensorProduct.productMap (α ≫ p).map.hom (β ≫ q).map.hom = p.map.hom := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · exact (Algebra.TensorProduct.productMap_left _ _).trans rfl
    · exact (Algebra.TensorProduct.productMap_right _ _).trans
        (congrArg (fun l : P ⟶ c.algebra => (ib ≫ l).hom) hpq.symm)
  rw [hprod]
  exact hft

end ClassicalLanglands.BunPoint

end
