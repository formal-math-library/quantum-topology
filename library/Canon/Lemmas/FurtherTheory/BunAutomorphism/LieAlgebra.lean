/-
The infinitesimal automorphisms of a bundle as a Lie algebra.
-/
import Canon.Lemmas.FurtherTheory.BunAutomorphism.Lie
import Canon.Lemmas.FurtherTheory.BunAutomorphism.PairParameters
import Canon.StatementNotions.AdjointSectionBracket

/-!
# The Lie algebra of the automorphism group of a bundle

For a torsor `E` on a quasi-compact quasi-separated scheme the identification of the sections of
`ad E` with the infinitesimal automorphisms carries multiples and pointwise brackets of sections
to the multiples and brackets of the Lie algebra of the automorphism group.

## Main results

* `ClassicalLanglands.FurtherTheory.exists_lieEquiv_infinitesimalAut`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open WithConv HopfAlgebra
open scoped MonObj

namespace ClassicalLanglands.FurtherTheory

variable {k : Type u} [Field k]

section Base

variable {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A map of families over `β` is also over `β` composed with an equality of the sources. -/
theorem isHomLift_eqToHom_comp {a b : Bun X G} {S R : Over (Spec (CommRingCat.of k))} (β : S ⟶ R)
    (φ : a ⟶ b) (hS : a.base = S) [Bun.toBase.IsHomLift β φ] :
    Bun.toBase.IsHomLift (eqToHom hS ≫ β) φ := by
  have hR : b.base = R := IsHomLift.codomain_eq Bun.toBase β φ
  refine IsHomLift.of_fac' Bun.toBase _ φ rfl hR ?_
  rw [IsHomLift.fac' Bun.toBase β φ]
  exact ((Category.id_comp _).trans (Category.assoc _ _ _)).symm

/-- The converse. -/
theorem isHomLift_of_eqToHom_comp {a b : Bun X G} {S R : Over (Spec (CommRingCat.of k))}
    (β : S ⟶ R) (φ : a ⟶ b) (hS : a.base = S) [Bun.toBase.IsHomLift (eqToHom hS ≫ β) φ] :
    Bun.toBase.IsHomLift β φ := by
  have hR : b.base = R := IsHomLift.codomain_eq Bun.toBase (eqToHom hS ≫ β) φ
  refine IsHomLift.of_fac' Bun.toBase _ φ hS hR ?_
  rw [IsHomLift.fac' Bun.toBase (eqToHom hS ≫ β) φ]
  exact (Category.id_comp _).trans (Category.assoc _ _ _)

/-- An endomorphism over an identity has the identity as map of bases. -/
theorem base_eq_id_of_isHomLift {a : Bun X G} {S : Over (Spec (CommRingCat.of k))} (f : a ⟶ a)
    [Bun.toBase.IsHomLift (𝟙 S) f] : f.base = 𝟙 a.base := by
  have h := IsHomLift.fac' Bun.toBase (𝟙 S) f
  rw [Category.id_comp, eqToHom_trans, eqToHom_refl] at h
  exact h

/-- An endomorphism with identity map of bases is over every identity. -/
theorem isHomLift_id_of_base_eq_id {a : Bun X G} {S : Over (Spec (CommRingCat.of k))} (f : a ⟶ a)
    (hS : a.base = S) (hf : f.base = 𝟙 a.base) : Bun.toBase.IsHomLift (𝟙 S) f := by
  refine IsHomLift.of_fac' Bun.toBase _ f hS hS ?_
  refine hf.trans ?_
  rw [Category.id_comp]
  exact (eqToHom_trans hS hS.symm).symm.trans rfl

variable {E : SchemeTorsor G X}

/-- A map of families to the point of `E` is the projection of a cartesian square over `X`. -/
theorem isPullback_comp_pointProjection {a : Bun X G} (ψ : a ⟶ Bun.ofTorsor E) :
    IsPullback (ψ.map.hom ≫ Bun.pointProjection E) a.torsor.proj E.proj (fst X a.base) :=
  (whiskerLeft_fst X ψ.base) ▸
    (ψ.map.comp (SchemeTorsor.MapOver.ofPullback E (fst X (pointBase k)))).isPullback

end Base

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X}

/-- A scalar multiplies the function of a section. -/
theorem sectionFunction_scalar_smul (c : k) (s : Γ(E.adjointBundle, ⊤)) :
    E.sectionFunction (X.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) • s) =
      c • E.sectionFunction s := by
  show (show totalSections X.hom E.proj.left ⊤ from (E.proj.left.app ⊤).hom
    (X.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) •
      E.sectionFunction s = _
  rw [← algebraMap_smul (totalSections X.hom E.proj.left ⊤) c (E.sectionFunction s)]
  refine congrArg (· • E.sectionFunction s) ?_
  show _ = ((E.proj.left ≫ X.hom).appLE ⊤ _ le_top).hom _
  show (X.hom.appTop ≫ E.proj.left.app ⊤).hom _ = _
  refine congrArg (fun φ : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(E.tot.left, E.proj.left ⁻¹ᵁ ⊤) ↦
    φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) ?_
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
  exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _

variable (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E))

omit [Algebra.FiniteType k H] in
/-- A trivial deformation has the endomorphism `ε ↦ c ε`. -/
theorem exists_rescale (c : k) :
    ∃ φ : t.obj ⟶ t.obj,
      Bun.toBase.IsHomLift (squareZeroMap k (c • LinearMap.id (R := k) (M := k))) φ ∧
        φ ≫ t.retraction = t.retraction := by
  have := t.retraction_isStronglyCartesian
  obtain ⟨φ, ⟨hφ, h⟩, -⟩ := Functor.IsStronglyCartesian.universal_property Bun.toBase
    (squareZeroToPoint k k) t.retraction (squareZeroMap k (c • LinearMap.id (R := k) (M := k)))
    (squareZeroToPoint k k) (eq_of_pointBase _ _) t.retraction
  exact ⟨φ, hφ, h⟩

variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]

omit [CompactSpace X.left] [QuasiSeparatedSpace X.left] in
/-- The parameter `ε ε'` is the product of the parameters `ε` and `ε'`. -/
theorem epsilonFunction_pairToDualNumbers_mul {W : Over (Spec (CommRingCat.of k))}
    (γ : W ⟶ StatementNotions.dualNumberPairBase k) :
    epsilonFunction (γ ≫ StatementNotions.pairToDualNumbers k
        (StatementNotions.firstParameter k * StatementNotions.secondParameter k)
        (StatementNotions.parameters_mul_self k)) =
      epsilonFunction (γ ≫ StatementNotions.pairToDualNumbers k (StatementNotions.firstParameter k)
          (StatementNotions.firstParameter_mul_self k)) *
        epsilonFunction (γ ≫ StatementNotions.pairToDualNumbers k (StatementNotions.secondParameter k)
          (StatementNotions.secondParameter_mul_self k)) := by
  simp only [← globalMap_epsilonFunction, epsilonFunction_pairToDualNumbers, ← map_mul]

/-- Over `k[ε, ε']` the automorphism of a section at the parameter `ε ε'` determines the
section. -/
theorem eq_of_comp_translateBySection_eq
    {a : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (hS : a.base = StatementNotions.dualNumberPairBase k) (φ : a ⟶ t.obj)
    (hφ : Bun.toBase.IsHomLift (StatementNotions.pairToDualNumbers k
      (StatementNotions.firstParameter k * StatementNotions.secondParameter k)
      (StatementNotions.parameters_mul_self k)) φ)
    (s s' : Γ(E.adjointBundle, ⊤)) (α : a ⟶ a) (hα : α.base = 𝟙 a.base)
    (h : α.map.hom ≫ φ.map.hom = φ.map.hom ≫ Bun.translateBySection t s)
    (h' : α.map.hom ≫ φ.map.hom = φ.map.hom ≫ Bun.translateBySection t s') : s = s' := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  have : IsAffineHom G.hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  have := E.isAffineHom_proj
  have : CompactSpace E.tot.left := QuasiCompact.compactSpace_of_compactSpace E.proj.left
  have : QuasiSeparatedSpace E.tot.left := quasiSeparatedSpace_of_quasiSeparated E.proj.left
  let x := StatementNotions.firstParameter k * StatementNotions.secondParameter k
  let β : a.base ⟶ squareZeroBase k k := eqToHom hS ≫
    StatementNotions.pairToDualNumbers k x (StatementNotions.parameters_mul_self k)
  have hβ : Bun.toBase.IsHomLift β φ := isHomLift_eqToHom_comp _ φ hS
  let q := (φ ≫ t.retraction).map.hom ≫ Bun.pointProjection E
  have hp := (a.torsor.existsUnique_translate α.map.hom
      (by rw [α.map.isPullback.w, hα, MonoidalCategory.whiskerLeft_id, Category.comp_id])).unique
    (lift_eq_infinitesimalTranslation t β φ hβ _ rfl s α hα h).symm
    (lift_eq_infinitesimalTranslation t β φ hβ _ rfl s' α hα h').symm
  rw [infinitesimalTranslation_eq_point, infinitesimalTranslation_eq_point] at hp
  have hp' := congrArg (fun g : WithConv (H →ₐ[k] globalFunctions a.torsor.tot) ↦
    toConv g.ofConv.toLinearMap) ((globalPointsEquiv (H := H) a.torsor.tot).injective hp)
  simp only [toLinearMap_infinitesimalPointHom, add_right_inj] at hp'
  -- a map from `(E × Spec k[ε]) × Spec k[ε']`
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_map_to_dualNumberPairBase
    (Z := (E.tot ⊗ squareZeroBase k k) ⊗ squareZeroBase k k)
    (epsilonFunction_mul_self (fst (E.tot ⊗ squareZeroBase k k) (squareZeroBase k k) ≫ snd _ _))
    (epsilonFunction_mul_self (snd (E.tot ⊗ squareZeroBase k k) (squareZeroBase k k)))
  let π := fst (E.tot ⊗ squareZeroBase k k) (squareZeroBase k k) ≫ fst _ _
  let j := (isPullback_comp_pointProjection (φ ≫ t.retraction)).lift π
    (lift (π ≫ E.proj) (γ ≫ eqToHom hS.symm)) (by rw [lift_fst])
  have hjq : j ≫ q = π := IsPullback.lift_fst _ _ _ _
  have hjp : j ≫ a.torsor.proj = lift (π ≫ E.proj) (γ ≫ eqToHom hS.symm) :=
    IsPullback.lift_snd _ _ _ _
  have hpar : globalMap j (parameter β) =
      epsilonFunction (fst (E.tot ⊗ squareZeroBase k k) (squareZeroBase k k) ≫ snd _ _) *
        epsilonFunction (snd (E.tot ⊗ squareZeroBase k k) (squareZeroBase k k)) := by
    rw [parameter, ← globalMap_comp, reassoc_of% hjp, lift_snd, globalMap_epsilonFunction,
      show (γ ≫ eqToHom hS.symm) ≫ β = γ ≫ StatementNotions.pairToDualNumbers k x
        (StatementNotions.parameters_mul_self k) by simp [β],
      ← globalMap_epsilonFunction, epsilonFunction_pairToDualNumbers, map_mul, map_mul, hγ₁, hγ₂]
  refine Subtype.ext (sectionForm_injective (k := k) (H := H) (LinearMap.ext fun y ↦
    (bijective_totalFunctions E).1 (eq_of_epsilonFunction_mul_mul_eq ?_)))
  have hy := congrArg (fun F : WithConv (H →ₗ[k] globalFunctions a.torsor.tot) ↦
    globalMap j (F.ofConv y)) hp'
  simp only [scale, pulledForm, ofConv_toConv, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    map_mul, hpar] at hy
  have hfun : ∀ b, globalMap j (SchemeTorsor.functionsMap q b) =
      globalMap π (totalFunctions E b) := fun b ↦ by
    rw [← globalMap_totalFunctions, ← globalMap_comp, hjq]
  exact (congrArg (_ * ·) (hfun _)).symm.trans (hy.trans (congrArg (_ * ·) (hfun _)))

/-- The infinitesimal automorphisms of a trivial deformation of a torsor `E` are the global
sections of `ad E`, with the same sums, multiples and brackets. -/
theorem exists_lieEquiv_infinitesimalAut :
    ∃ e : Γ(E.adjointBundle, ⊤) ≃ t.toDeformation.infinitesimalAut,
      (∀ s, (e s).1.hom.map.hom = Bun.translateBySection t s) ∧
        (∀ s s', e (s + s') = e s * e s') ∧
        (∀ (c : k) s, StatementNotions.IsInfinitesimalSMul t c (e s)
          (e (X.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) • s))) ∧
        ∀ s s' s'', StatementNotions.IsInfinitesimalBracket t (e s) (e s') (e s'') ↔
          s'' = StatementNotions.adjointSectionBracket E s s' := by
  obtain ⟨e, he, hadd⟩ := Bun.exists_equiv_infinitesimalAut t
  have := t.isHomLift
  have hbase : ∀ s, (e s).1.hom.base = 𝟙 t.obj.base := fun s ↦ by
    have : Bun.toBase.IsHomLift (𝟙 (squareZeroBase k k)) (e s).1.hom := (e s).2.1
    exact base_eq_id_of_isHomLift (S := squareZeroBase k k) _
  have hhom : ∀ {a : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
      {φ : a ⟶ t.obj} {α : a ⟶ a} {s}, α ≫ φ = φ ≫ (e s).1.hom →
        α.map.hom ≫ φ.map.hom = φ.map.hom ≫ Bun.translateBySection t s := fun {_ φ _ s} h ↦
    (congrArg (fun f : _ ⟶ t.obj ↦ f.map.hom) h).trans (congrArg (φ.map.hom ≫ ·) (he s))
  refine ⟨e, he, hadd, fun c s ↦ ?_, fun s s' s'' ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨φ, hφ, hr⟩ := exists_rescale t c
    refine ⟨φ, hφ, hr, Bun.Hom.ext' ?_ ?_⟩
    · rw [Bun.comp_base, Bun.comp_base, hbase, hbase, Category.id_comp, Category.comp_id]
    · rw [Bun.comp_hom, Bun.comp_hom, he, he]
      exact translateBySection_comp_of_smul t c φ hφ hr s _ (sectionFunction_scalar_smul c s)
  · rintro ⟨D, r, φ, φ', φ'', a, b, c, hr, hφ, hφ', hφ'', hφr, hφr', hφr'', ha, hae, hb, hbe,
      hc, hce, hcomm⟩
    have hS : D.base = StatementNotions.dualNumberPairBase k :=
      IsHomLift.domain_eq Bun.toBase (StatementNotions.pairToPoint k) r
    have hab := base_eq_id_of_isHomLift (S := StatementNotions.dualNumberPairBase k) a.hom
    have hbb := base_eq_id_of_isHomLift (S := StatementNotions.dualNumberPairBase k) b.hom
    have hcb := base_eq_id_of_isHomLift (S := StatementNotions.dualNumberPairBase k) c.hom
    obtain ⟨d, ⟨hdb, hde⟩, -⟩ := existsUnique_lift φ''
      (e (StatementNotions.adjointSectionBracket E s s')).1 (hbase _)
    have hd : a * b * a⁻¹ * b⁻¹ = d := commutator_eq_lift_bracket t _ _ _
      (epsilonFunction_pairToDualNumbers_mul (eqToHom hS))
      φ φ' φ'' (isHomLift_eqToHom_comp _ φ hS) (isHomLift_eqToHom_comp _ φ' hS)
      (isHomLift_eqToHom_comp _ φ'' hS) (hφr.trans hφr''.symm) (hφr'.trans hφr''.symm) s s' _ rfl
      a b d hab hbb hdb (hhom hae) (hhom hbe) (hhom hde)
    rw [← hd, hcomm] at hde
    exact eq_of_comp_translateBySection_eq t hS φ'' hφ'' s'' _ c.hom hcb (hhom hce) (hhom hde)
  · rintro rfl
    obtain ⟨D, hS, r, huniv⟩ := exists_trivialFamily (E := E) (StatementNotions.dualNumberPairBase k)
    have hex : ∀ (x : DualNumber (DualNumber k)) (hx : x * x = 0), ∃ φ : D ⟶ t.obj,
        Bun.toBase.IsHomLift (StatementNotions.pairToDualNumbers k x hx) φ ∧
          φ ≫ t.retraction = r := fun x hx ↦ by
      obtain ⟨φ, ⟨hφ, h⟩, -⟩ := huniv t (eqToHom hS ≫ StatementNotions.pairToDualNumbers k x hx)
      exact ⟨φ, isHomLift_of_eqToHom_comp _ φ hS, h⟩
    obtain ⟨φ, hφ, hφr⟩ := hex (StatementNotions.firstParameter k)
      (StatementNotions.firstParameter_mul_self k)
    obtain ⟨φ', hφ', hφr'⟩ := hex (StatementNotions.secondParameter k)
      (StatementNotions.secondParameter_mul_self k)
    obtain ⟨φ'', hφ'', hφr''⟩ := hex
      (StatementNotions.firstParameter k * StatementNotions.secondParameter k)
      (StatementNotions.parameters_mul_self k)
    obtain ⟨a, ⟨hab, hae⟩, -⟩ := existsUnique_lift φ (e s).1 (hbase _)
    obtain ⟨b, ⟨hbb, hbe⟩, -⟩ := existsUnique_lift φ' (e s').1 (hbase _)
    obtain ⟨c, ⟨hcb, hce⟩, -⟩ := existsUnique_lift φ''
      (e (StatementNotions.adjointSectionBracket E s s')).1 (hbase _)
    have hr : Bun.toBase.IsHomLift (StatementNotions.pairToPoint k) r :=
      IsHomLift.of_fac' Bun.toBase _ r hS rfl (eq_of_pointBase _ _)
    refine ⟨D, r, φ, φ', φ'', a, b, c, inferInstance, hφ, hφ', hφ'', hφr, hφr', hφr'',
      isHomLift_id_of_base_eq_id _ hS hab, hae, isHomLift_id_of_base_eq_id _ hS hbb, hbe,
      isHomLift_id_of_base_eq_id _ hS hcb, hce, ?_⟩
    exact commutator_eq_lift_bracket t _ _ _
      (epsilonFunction_pairToDualNumbers_mul (eqToHom hS))
      φ φ' φ'' (isHomLift_eqToHom_comp _ φ hS) (isHomLift_eqToHom_comp _ φ' hS)
      (isHomLift_eqToHom_comp _ φ'' hS) (hφr.trans hφr''.symm) (hφr'.trans hφr''.symm) s s' _ rfl
      a b c hab hbb hcb (hhom hae) (hhom hbe) (hhom hce)

end ClassicalLanglands.FurtherTheory

end
