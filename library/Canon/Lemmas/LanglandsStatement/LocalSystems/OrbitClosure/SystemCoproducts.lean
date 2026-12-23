import Canon.Lemmas.CategoryTheory.CoproductPushout
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Cover
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.EquivariantDiagram

/-!
# Coproducts with equivariant systems

The coproduct of two families of local systems consists of their isomorphisms.  If one of them is
framed and equivariant, then the group acts on the coproduct.

## Main results

* `LanglandsSpectral.TwoChartSystem.existsUnique_factor`: maps of systems are changes of parameters.
* `LanglandsSpectral.TwoChartSystem.isUniversalPair_of_isColimit`: coproducts are universal pairs.
* `LanglandsSpectral.TwoChartSystem.exists_actionArrow`: the action on the coproduct.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)

namespace CommAlgCat

variable {k : Type u} [CommRing k] {B W H : Type u} [CommRing B] [CommRing W] [CommRing H]
  [Algebra k B] [Algebra k W] [Algebra k H]

theorem isPushout_includeLeft (f : B →ₐ[k] W) :
    IsPushout (CommAlgCat.ofHom f)
      (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] H))
      (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : W →ₐ[k] W ⊗[k] H))
      (CommAlgCat.ofHom (Algebra.TensorProduct.map f (AlgHom.id k H))) := by
  refine ⟨⟨CommAlgCat.hom_ext (AlgHom.ext fun x => by simp)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => CommAlgCat.ofHom (Algebra.TensorProduct.lift s.inl.hom
      (s.inr.hom.comp Algebra.TensorProduct.includeRight) fun _ _ => Commute.all _ _))
    (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · exact CommAlgCat.hom_ext (AlgHom.ext fun x => by simp)
  · refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_)
      (AlgHom.ext fun x => ?_))
    · have := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom s.condition) x
      simpa [← Algebra.TensorProduct.one_def] using this
    · simp
  · refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_)
      (AlgHom.ext fun x => ?_))
    · have := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₁) x
      simpa using this
    · have := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₂) (1 ⊗ₜ x)
      simpa using this

end CommAlgCat

namespace LanglandsSpectral.TwoChartSystem

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {F : C.CoordinateFields} {N N' U V Z : TwoChartSystem H F}

/-- **Maps of systems are changes of parameters**: a map out of the source factors through a map
over every factorisation of the map of algebras. -/
theorem existsUnique_factor (c : N ⟶ N') (z : N ⟶ Z)
    {χ : (algebra H F).obj N' ⟶ (algebra H F).obj Z}
    (h : (algebra H F).map c ≫ χ = (algebra H F).map z) :
    ∃! m : N' ⟶ Z, c ≫ m = z ∧ (algebra H F).map m = χ := by
  obtain ⟨e, he⟩ :=
    c.1.map.exists_agrees_factor (χ := χ.hom) (congrArg CommAlgCat.Hom.hom h) z.1.map
  have he' : (e.comp c.1.map).maps = z.1.map.maps := Prod.ext he.2.1 (Prod.ext he.2.2.1 he.2.2.2)
  refine ⟨⟨⟨χ, e⟩, c.2.of_comp he' z.2⟩, ⟨Subtype.ext (ChartFamily.hom_ext_of_agrees he), rfl⟩,
    fun m ⟨hm, hm'⟩ => Subtype.ext (ChartFamily.hom_ext_of_agrees
      (c.1.map.agrees_of_comp (congrArg CommAlgCat.Hom.hom hm') ?_))⟩
  have h₁ : (c ≫ m).1.map.Agrees z.1.map := by
    rw [hm]
    exact Hom.agrees_rfl _
  exact h₁.trans he.symm

/-- **Coproducts of systems** are universal pairs of maps of families. -/
theorem isUniversalPair_of_isColimit {u : N ⟶ V} {v : U ⟶ V}
    (h : IsColimit (BinaryCofan.mk u v)) :
    IsUniversalPair u.1.map v.1.map N.connection U.connection V.connection where
  carries_left := u.2
  carries_right := v.2
  existsUnique {A} _ _ f' g' V' D' u' v' hu' hv' := by
    let u₁ : N ⟶ of D' := ⟨⟨CommAlgCat.ofHom f', u'⟩, hu'⟩
    let v₁ : U ⟶ of D' := ⟨⟨CommAlgCat.ofHom g', v'⟩, hv'⟩
    obtain ⟨n, hn, hn'⟩ : ∃ n : V ⟶ of D', u ≫ n = u₁ ∧ v ≫ n = v₁ :=
      ⟨_, (BinaryCofan.IsColimit.desc' h u₁ v₁).2⟩
    refine ⟨n.1.base.hom, ⟨congrArg (fun m : N ⟶ of D' => m.1.base.hom) hn,
      congrArg (fun m : U ⟶ of D' => m.1.base.hom) hn', n.1.map,
      congrArg (fun m : N ⟶ of D' => m.1.map.maps) hn,
      congrArg (fun m : U ⟶ of D' => m.1.map.maps) hn'⟩, fun χ ⟨hf, hg, e, he, he'⟩ => ?_⟩
    let n' : V ⟶ of D' := ⟨⟨CommAlgCat.ofHom χ, e⟩, u.2.of_comp he hu'⟩
    have h₁ : n' = n := by
      refine BinaryCofan.IsColimit.hom_ext h ?_ ?_
      · refine Eq.trans (b := u₁) ?_ hn.symm
        exact Subtype.ext (ChartFamily.hom_ext_of_agrees ⟨hf, congrArg (·.1) he,
          congrArg (·.2.1) he, congrArg (·.2.2) he⟩)
      · refine Eq.trans (b := v₁) ?_ hn'.symm
        exact Subtype.ext (ChartFamily.hom_ext_of_agrees ⟨hg, congrArg (·.1) he',
          congrArg (·.2.1) he', congrArg (·.2.2) he'⟩)
    exact congrArg (fun m : V ⟶ of D' => m.1.base.hom) h₁

section Action

variable {B : Type u} [CommRing B] [Algebra k B] {T : TwoChartTorsor H C B} {D : T.Connection F}
  {w : C.A →ₐ[k] k} {φ : T.FrameAt w} {ρ : B →ₐ[k] B ⊗[k] H} {T₂ : TwoChartTorsor H C (B ⊗[k] H)}
  {D₂ : T₂.Connection F} {φ₂ : T₂.FrameAt w} {c : Hom Algebra.TensorProduct.includeLeft T T₂}
  {e : Hom ρ T T₂} (hc : c.Carries D D₂) (he : e.Carries D D₂) (hcφ : c.IsTwist φ φ₂)
  (heφ : e.CarriesFrame φ φ₂) {u : of D ⟶ V} {v : U ⟶ V} (h : IsColimit (BinaryCofan.mk u v))
  {φV : V.toChartFamily.family.FrameAt w} (hφ : u.1.map.CarriesFrame φ φV)

include hcφ heφ h hφ

/-- **The group acts on the coproduct** of an equivariant system with another one. -/
theorem exists_actionArrow :
    ∃ (T' : TwoChartTorsor H C (V.toChartFamily.base ⊗[k] H)) (D' : T'.Connection F)
      (m n : V ⟶ of D') (a : of D₂ ⟶ of D'),
      m.1.base.hom = Algebra.TensorProduct.includeLeft ∧
      a.1.base.hom = Algebra.TensorProduct.map u.1.base.hom (AlgHom.id k H) ∧
      ofHom c hc ≫ a = u ≫ m ∧ u ≫ n = ofHom e he ≫ a ∧ v ≫ n = v ≫ m ∧
      ∀ x, n.1.base.hom (φV.toAlgHom (v.1.map.map x)) =
        (φV.toAlgHom.comp v.1.map.map).toLinearMap.rTensor H
          (U.toChartFamily.family.P.coaction.coact x) := by
  obtain ⟨T', D', φ', m, hm, hmφ⟩ := exists_isTwist V.connection φV
  have hχ : (Algebra.TensorProduct.map u.1.base.hom (AlgHom.id k H)).comp
      Algebra.TensorProduct.includeLeft = Algebra.TensorProduct.includeLeft.comp u.1.base.hom :=
    AlgHom.ext fun x => by simp
  obtain ⟨a, ⟨ha, haα⟩, -⟩ := existsUnique_factor (ofHom c hc) (u ≫ ofHom m hm)
    (χ := CommAlgCat.ofHom (Algebra.TensorProduct.map u.1.base.hom (AlgHom.id k H)))
    (CommAlgCat.hom_ext hχ)
  obtain ⟨n, hn, hn'⟩ : ∃ n : V ⟶ of D', u ≫ n = ofHom e he ≫ a ∧ v ≫ n = v ≫ ofHom m hm :=
    ⟨_, (BinaryCofan.IsColimit.desc' h _ _).2⟩
  refine ⟨T', D', ofHom m hm, n, a, rfl, congrArg CommAlgCat.Hom.hom haα, ha, hn, hn', fun x => ?_⟩
  have haφ : a.1.map.CarriesFrame φ₂ φ' := fun x =>
    (hφ.of_isTwist hcφ hmφ (a₂ := a.1.map.copy (congrArg CommAlgCat.Hom.hom haα).symm)
      (congrArg (fun m : of D ⟶ of D' => m.1.map.maps) ha) x).trans
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom haα).symm _)
  have hnφ : n.1.map.CarriesFrame φV φ' := u.1.map.carriesFrame_of_apply fun x => by
    have hx : n.1.map.map (u.1.map.map x) = a.1.map.map (e.map x) :=
      congrArg (fun m : of D ⟶ of D' => m.1.map.map x) hn
    rw [hx, haφ, heφ, hφ]
    exact congrArg (fun m : of D ⟶ of D' => m.1.base.hom (φ.toAlgHom x)) hn.symm
  have hx : n.1.map.map (v.1.map.map x) = m.map (v.1.map.map x) :=
    congrArg (fun m : U ⟶ of D' => m.1.map.map x) hn'
  exact (hnφ _).symm.trans ((congrArg φ'.toAlgHom hx).trans
    ((hmφ _).trans (v.1.map.rTensor_coact _ x)))

end Action

end LanglandsSpectral.TwoChartSystem
