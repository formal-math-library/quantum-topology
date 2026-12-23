import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TensorPowClass
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.FrameTensor
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.OpenCover
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Sections
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameGenerators
import Canon.Lemmas.FurtherProofs.BundleQuotient.GeneratorGluing
import Canon.Lemmas.FurtherProofs.BundleQuotient.SemistableFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaAtlas

/-!
# Theta functions as sections of a line bundle on the stack

Let a line bundle on the stack of bundles have generators for the frames of sections of a twisted
bundle, which change by the inverse of the determinant when the frame does. The determinants of the
values of a frame at the marked points change by a power of the same determinant. So their products
with a power of the generator do not depend on the frame and are sections of a power of the line
bundle. Their ratios are the squares of the ratios of the atlas of the stack of semistable bundles.

## Main definitions

* `BundleQuotient.Setting.FrameGenerators.thetaSection`: the products for a family and a frame.

## Main results

* `BundleQuotient.Setting.FrameGenerators.restrictSection_thetaSection_eq`: they do not depend on
  the frame.
* `BundleQuotient.Setting.IsThetaAtlas.exists_iso`: the line bundle with these sections.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor Model exists_algebra_hom exists_model_hom)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

namespace BundleQuotient.Setting

/-- A family with a frame with an invertible determinant has no first cohomology. -/
theorem IsThetaFrame.surjective {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing R] [Algebra k R] {C : TwoChartCurve k} {D : Setting C H} {T : TwoChartTorsor H C R}
    {l w} (hw : D.IsThetaFrame l T w) : Function.Surjective (T.cech D.c D.m) :=
  TwoChartTorsor.surjective_cech_mono hw.surjective_cech (sub_le_self _ zero_le_one)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {D : Setting C.toTwoChartCurve H}
  {G : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}

namespace FrameGenerators

variable (F : D.FrameGenerators G) {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {T : TwoChartTorsor H C.toTwoChartCurve R}
  {T' : TwoChartTorsor H C.toTwoChartCurve R'} (M : Model T) (M' : Model T')
  (l : Fin (D.r * D.e) → Fin D.r → k)

/-- The elements of the ring of parameters as functions on the base of a family. -/
def baseFunction (M : Model T) : R →+* Γ((Bun.toBase.obj M.obj).left, ⊤) :=
  (Scheme.ΓSpecIso (.of R)).inv.hom

/-- The multiple of a power of the generator of a frame by the determinant of the values. -/
def thetaSection (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c)
    (G₀ : Matrix (Fin D.a) (Fin D.a) (R ⊗[k] C.toTwoChartCurve.A₀)) :
    Γ((G.tensorPow (2 * D.r)).obj M.obj, ⊤) :=
  baseFunction M (D.theta l l G₀) • StackModule.powSection G (F.gen M w) (2 * D.r)

variable {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {G₀ G₁}

/-- The section does not depend on the frame. -/
theorem thetaSection_eq (h : Function.Surjective (T.cech D.c D.m)) (hw : T.IsFrame D.c D.m w)
    (hG : T.IsGram D.σ w G₀ G₁) {w' : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    (hw' : T.IsFrame D.c D.m w') {G₀' G₁'} (hG' : T.IsGram D.σ w' G₀' G₁') :
    F.thetaSection M l w G₀ = F.thetaSection M l w' G₀' := by
  obtain ⟨g, hg, hgw⟩ := hw.exists_isUnit_matrix hw'
  have h₁ : F.gen M w = baseFunction M g.det • F.gen M w' :=
    (show D.changeFrame w g = w' from funext hgw) ▸ F.gen_eq_smul M h hw hg
  rw [thetaSection, thetaSection, h₁, StackModule.powSection_smul, smul_smul,
    (hG'.unique (hG.mul_mul hgw)).1, theta_mul_mul, map_mul, map_pow,
    mul_comm (baseFunction M (D.theta l l G₀))]

/-- The section commutes with changes of parameters. -/
theorem restrictSection_thetaSection {f : R →ₐ[k] R'} (φ : TwoChartTorsor.Hom f T T')
    (h : Function.Surjective (T.cech D.c D.m)) (hw : T.IsFrame D.c D.m w) :
    restrictSection (G.tensorPow (2 * D.r)) (M.map M' φ) (F.thetaSection M l w G₀) =
      F.thetaSection M' l (φ.mapPair ∘ w)
        (G₀.map (Algebra.TensorProduct.map f (AlgHom.id k C.toTwoChartCurve.A₀))) := by
  rw [thetaSection, restrictSection_smul, StackModule.restrictSection_powSection,
    F.restrictSection_gen M M' φ h hw, thetaSection, theta_map]
  congr 1
  exact congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom))
    (D.theta l l G₀)).symm

/-- **Maps of families take the sections to each other, for all frames.** -/
theorem restrictSection_thetaSection_eq (h : Function.Surjective (T.cech D.c D.m))
    (hw : T.IsFrame D.c D.m w) (hG : T.IsGram D.σ w G₀ G₁) (f : M'.obj ⟶ M.obj)
    {w' : Fin D.a → T'.P₀.rows D.c × T'.P₁.rows D.c} (hw' : T'.IsFrame D.c D.m w') {G₀' G₁'}
    (hG' : T'.IsGram D.σ w' G₀' G₁') :
    restrictSection (G.tensorPow (2 * D.r)) f (F.thetaSection M l w G₀) =
      F.thetaSection M' l w' G₀' := by
  obtain ⟨f, φ, rfl⟩ := M.exists_map M' f
  rw [F.restrictSection_thetaSection M M' l φ h hw]
  exact F.thetaSection_eq M' l (φ.surjective_cech D.isComatrix h) (φ.isFrame D.isComatrix h hw)
    (hG.map φ) hw' hG'

end FrameGenerators

variable [CharZero k] {L : Type u} [CommRing L] [HopfAlgebra k L]
  {g : Fin D.a → Fin D.a → L} {ι : Type u} {l : ι → Fin (D.r * D.e) → Fin D.r → k}
  {A : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
    Bun.toBase) ι}

/-- **Semistable families have frames for the charts on a basis of open sets.** -/
theorem IsThetaAtlas.exists_isThetaFrame (hA : D.IsThetaAtlas l g A) (hA' : A.IsAtlas)
    (y : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)))
    (x : y.obj.base.left) (U : y.obj.base.left.Opens) (hx : x ∈ U) :
    ∃ (i : ι) (R : Type u) (_ : CommRing R) (_ : Algebra k R)
      (T : TwoChartTorsor H C.toTwoChartCurve R) (M : Model T) (u : M.obj ⟶ y.obj) (w : _),
      D.IsThetaFrame (l i) T w ∧ IsOpenImmersion u.base.left ∧ x ∈ Set.range u.base.left ∧
        Set.range u.base.left ⊆ U := by
  obtain ⟨i, z, f, h, hf, p, rfl⟩ := hA'.exists_hom y x
  obtain ⟨_, ⟨W, hW, rfl⟩, hp, hWU⟩ := z.obj.base.left.isBasis_affineOpens.exists_subset_of_mem_open
    (show p ∈ f.hom.base.left ⁻¹ᵁ U from hx) (f.hom.base.left ⁻¹ᵁ U).isOpen
  replace hW : IsAffineOpen W := hW
  obtain ⟨_, j, hj⟩ := exists_algebra_hom (S := z.obj.base) hW.fromSpec
  obtain ⟨T, M, u, rfl⟩ := exists_model_hom C z.obj j
  obtain ⟨U₀, v, M₀, φ, -, hU, -, -⟩ := hA.exists_model i
  obtain ⟨b, ψ, -⟩ := M₀.exists_map M (u ≫ h.hom ≫ φ.inv)
  have hu : (u ≫ f.hom).base.left = hW.fromSpec ≫ f.hom.base.left :=
    congrArg (· ≫ f.hom.base.left) hj
  have : IsOpenImmersion f.hom.base.left := hf
  refine ⟨i, _, _, _, T, M, u ≫ f.hom, _, hU.isThetaFrame.map ψ, ?_, ?_, ?_⟩
  · rw [hu]
    exact IsOpenImmersion.comp hW.fromSpec f.hom.base.left
  · rw [hu]
    obtain ⟨q, rfl⟩ : p ∈ Set.range hW.fromSpec := hW.range_fromSpec.ge hp
    exact ⟨q, rfl⟩
  · rw [hu]
    rintro _ ⟨q, rfl⟩
    exact hWU (hW.range_fromSpec.le ⟨q, rfl⟩)

variable {P : StackModule (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
    Bun.toBase)}
  {σ : ι → ∀ y, Γ(P.obj y, ⊤)}

/-- **The ratios of the theta functions** are the squares of the ratios of the atlas. -/
theorem IsThetaAtlas.exists_eq_smul (hA : D.IsThetaAtlas l g A) (hD : D.DetectsSemistable)
    (hP : ∀ i, σ i ∈ P.sections)
    (hσ' : ∀ i j, σ j (A.obj i) = A.ratioFunction i j • σ i (A.obj i))
    (hG : G.IsLineBundle) (F : D.FrameGenerators G) {R R' : Type u} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] {T : TwoChartTorsor H C.toTwoChartCurve R}
    {T' : TwoChartTorsor H C.toTwoChartCurve R'} (M : Model T) (M' : Model T') {w w'} {j : ι}
    {G₀ G₁ G₀' G₁'} (h : Function.Surjective (T.cech D.c D.m)) (hw : T.IsFrame D.c D.m w)
    (hw₀ : T.IsGram D.σ w G₀ G₁) (hw' : D.IsThetaFrame (l j) T' w')
    (hw₀' : T'.IsGram D.σ w' G₀' G₁')
    {z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H))}
    (v : z.obj ≅ M'.obj) (f : z.obj ⟶ M.obj) (i : ι) :
    ∃ r : Γ((Bun.toBase.obj z.obj).left, ⊤), σ i z = r • σ j z ∧
      restrictSection (G.tensorPow (2 * D.r)) f (F.thetaSection M (l i) w G₀) =
        r ^ 2 • restrictSection (G.tensorPow (2 * D.r)) v.hom (F.thetaSection M' (l j) w' G₀') := by
  have hM' := hasSemistableAdjoint_of_isThetaFrame hD M' hw'
  obtain ⟨u, b, hu, hb⟩ := hA.exists_liesOver M' hM' hw'
  let v' : z ⟶ ⟨M'.obj, hM'⟩ := ObjectProperty.homMk v.hom
  have h₁ := StackModule.eq_smul_of_hom (v' ≫ u) (hP j) (hP i) (hσ' j i)
  have h₂ : (Bun.toBase.map v.hom).left.appTop
      (FrameGenerators.baseFunction M' (b (A.ratio j i))) =
        ((ObjectProperty.ι Bun.HasSemistableAdjoint ⋙ Bun.toBase).map (v' ≫ u)).left.appTop
          (A.ratioFunction j i) := by
    refine (Scheme.appTop_ΓSpecIso_inv_of_comp_eq (φ := CommRingCat.ofHom b.toRingHom) ?_ _).symm
    refine ((congrArg (· ≫ A.toBase j) (congrArg CommaMorphism.left
      ((ObjectProperty.ι Bun.HasSemistableAdjoint ⋙ Bun.toBase).map_comp v' u))).trans
        (Category.assoc _ _ _)).trans
          (congrArg ((Bun.toBase.map v.hom).left ≫ ·) (hu.left.trans ?_))
    exact Category.id_comp _
  have h₃ : D.theta (l i) (l i) G₀' = b (A.ratio j i) ^ 2 * D.theta (l j) (l j) G₀' := by
    have h := D.theta_mul_theta hw₀' (l i) (l i) (l j) (l j)
    rw [D.theta_comm hw₀' (l := l j) (l' := l i), ← hb i _ _ hw₀'] at h
    exact (hw'.isUnit_theta _ _ hw₀').mul_right_cancel (h.trans (by ring))
  have h₄ : F.thetaSection M' (l i) w' G₀' =
      FrameGenerators.baseFunction M' (b (A.ratio j i)) ^ 2 • F.thetaSection M' (l j) w' G₀' := by
    rw [FrameGenerators.thetaSection, FrameGenerators.thetaSection, smul_smul, h₃, map_mul, map_pow]
  refine ⟨_, h₁, ?_⟩
  rw [← h₂]
  conv_lhs => rw [← v.hom_inv_id_assoc f]
  rw [restrictSection_comp _ (hG.tensorPow _), F.restrictSection_thetaSection_eq M M' (l i) h hw hw₀
    _ hw'.isFrame hw₀', h₄, restrictSection_smul, map_pow]

/-- For an object with a frame for a chart: the square of the section of `P` for the chart, and the
multiple of a power of the generator of the frame by the determinant of the values. -/
def IsThetaPair (l : ι → Fin (D.r * D.e) → Fin D.r → k) (σ : ι → ∀ y, Γ(P.obj y, ⊤))
    (F : D.FrameGenerators G)
    (z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)))
    (s : Γ((P.tensorPow 2).obj z, ⊤))
    (s' : Γ((G.tensorPow (2 * D.r)).obj z.obj, ⊤)) : Prop :=
  ∃ (i : ι) (R : Type u) (_ : CommRing R) (_ : Algebra k R)
    (T : TwoChartTorsor H C.toTwoChartCurve R) (M : Model T) (v : z.obj ≅ M.obj) (w : _)
    (G₀ : _) (G₁ : _), D.IsThetaFrame (l i) T w ∧ T.IsGram D.σ w G₀ G₁ ∧
      s = P.powSection (σ i z) 2 ∧
      s' = restrictSection (G.tensorPow (2 * D.r)) v.hom (F.thetaSection M (l i) w G₀)

/-- Both sections generate. -/
theorem IsThetaPair.isGenerator (hA : D.IsThetaAtlas l g A) (hD : D.DetectsSemistable)
    (hP : ∀ i, σ i ∈ P.sections)
    (hσ : ∀ i, Scheme.Modules.IsGenerator (P.obj (A.obj i)) (σ i (A.obj i)))
    (hG : G.IsLineBundle) {F : D.FrameGenerators G}
    {z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H))} {s s'}
    (h : IsThetaPair l σ F z s s') :
    Scheme.Modules.IsGenerator _ s ∧ Scheme.Modules.IsGenerator _ s' := by
  obtain ⟨i, R, _, _, T, M, v, w, G₀, G₁, hw, hw₀, rfl, rfl⟩ := h
  have hM := hasSemistableAdjoint_of_isThetaFrame hD M hw
  obtain ⟨u, -, -, -⟩ := hA.exists_liesOver M hM hw
  let v' : z ⟶ ⟨M.obj, hM⟩ := ObjectProperty.homMk v.hom
  refine ⟨StackModule.isGenerator_powSection
    (StackModule.isGenerator_of_hom (v' ≫ u) (hP i) (hσ i)) 2,
    isGenerator_restrictSection (hG.tensorPow _) v.hom ?_⟩
  exact (StackModule.isGenerator_powSection (F.isGenerator M hw.surjective hw.isFrame) _).smul
    ((hw.isUnit_theta _ _ hw₀).map _)

/-- Both sections change by the same functions along maps of families. -/
theorem IsThetaPair.restrictSection_eq (hA : D.IsThetaAtlas l g A) (hD : D.DetectsSemistable)
    (hP : ∀ i, σ i ∈ P.sections)
    (hσ : ∀ i, Scheme.Modules.IsGenerator (P.obj (A.obj i)) (σ i (A.obj i)))
    (hσ' : ∀ i j, σ j (A.obj i) = A.ratioFunction i j • σ i (A.obj i))
    (hG : G.IsLineBundle) {F : D.FrameGenerators G}
    {z y : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H))} (f : z ⟶ y)
    {t t' s s'} (ht : IsThetaPair l σ F z t t') (hs : IsThetaPair l σ F y s s')
    (r : Γ((Bun.toBase.obj z.obj).left, ⊤))
    (hr : restrictSection (P.tensorPow 2) f s = r • t) :
    restrictSection (G.tensorPow (2 * D.r)) f.hom s' = r • t' := by
  have ht₁ := (ht.isGenerator hA hD hP hσ hG).1
  obtain ⟨j, R', _, _, T', M', v', w', G₀', G₁', hw', hw₀', rfl, rfl⟩ := ht
  obtain ⟨i, R, _, _, T, M, v, w, G₀, G₁, hw, hw₀, rfl, rfl⟩ := hs
  obtain ⟨ρ, h₁, h₂⟩ := hA.exists_eq_smul hD hP hσ' hG F M M' hw.surjective hw.isFrame hw₀ hw' hw₀'
    v' (f.hom ≫ v.hom) i
  have hr' : ρ ^ 2 = r := by
    refine ht₁.smul_injective ?_
    rw [← hr, StackModule.restrictSection_powSection, StackModule.mem_sections_iff.1 (hP i), h₁,
      StackModule.powSection_smul]
  rw [← hr']
  exact (restrictSection_comp f.hom (hG.tensorPow _) v.hom _).symm.trans h₂

/-- **The theta functions are sections of a power of a line bundle generated by frames**, over
all families with a frame, semistable or not. -/
theorem IsThetaAtlas.exists_iso (hA : D.IsThetaAtlas l g A) (hD : D.DetectsSemistable)
    (hA' : A.IsAtlas) (hL : P.IsLineBundle) (hP : ∀ i, σ i ∈ P.sections)
    (hσ : ∀ i, Scheme.Modules.IsGenerator (P.obj (A.obj i)) (σ i (A.obj i)))
    (hσ' : ∀ i j, σ j (A.obj i) = A.ratioFunction i j • σ i (A.obj i))
    (hG : G.IsLineBundle) (F : D.FrameGenerators G) :
    ∃ φ : P.tensorPow 2 ≅
        (G.tensorPow (2 * D.r)).pullback (ObjectProperty.ι Bun.HasSemistableAdjoint),
      ∀ {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R}
        (M : Model T) {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {G₀ G₁},
        Function.Surjective (T.cech D.c D.m) → T.IsFrame D.c D.m w → T.IsGram D.σ w G₀ G₁ →
          ∀ (i : ι)
            (z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)))
            (f : z.obj ⟶ M.obj), (φ.hom.app z).app ⊤ (P.powSection (σ i z) 2) =
              restrictSection (G.tensorPow (2 * D.r)) f
                ((show Γ((Bun.toBase.obj M.obj).left, ⊤) from
                  (Scheme.ΓSpecIso (.of R)).inv (D.theta (l i) (l i) G₀)) •
                    StackModule.powSection G (F.gen M w) (2 * D.r)) := by
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  have hL' : ((G.tensorPow (2 * D.r)).pullback
      (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)))).IsLineBundle :=
    (hG.tensorPow _).pullback_coherent _
  obtain ⟨φ, hφ⟩ := StackModule.exists_iso_of_generators
    (hL.tensorPow 2) hL' (IsThetaPair l σ F) (fun h ↦ h.isGenerator hA hD hP hσ hG)
    (fun f _ _ _ _ ht hs r hr ↦ ht.restrictSection_eq hA hD hP hσ hσ' hG f hs r hr)
    (fun y x U hx ↦ by
      obtain ⟨i, R, _, _, T, M, u, w, hw, hu, hxu, hU⟩ := hA.exists_isThetaFrame hA' y x U hx
      obtain ⟨G₀, G₁, hw₀⟩ := T.exists_isGram D.isSelfPairing w
      exact ⟨⟨M.obj, hasSemistableAdjoint_of_isThetaFrame hD M hw⟩, ObjectProperty.homMk u, _, _,
        ⟨i, R, _, _, T, M, Iso.refl _, w, G₀, G₁, hw, hw₀, rfl, rfl⟩, hu, hxu, hU⟩)
  refine ⟨φ, fun {R _ _ T} M {w G₀ G₁} h hw hw₀ i z f ↦ StackModule.eq_of_openCover fun x ↦ ?_⟩
  obtain ⟨j, R', _, _, T', M', u, w', hw', hu, hxu, -⟩ := hA.exists_isThetaFrame hA' z x ⊤ trivial
  obtain ⟨G₀', G₁', hw₀'⟩ := T'.exists_isGram D.isSelfPairing w'
  let z' : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)) :=
    ⟨M'.obj, hasSemistableAdjoint_of_isThetaFrame hD M' hw'⟩
  obtain ⟨ρ, h₁, h₂⟩ := hA.exists_eq_smul hD hP hσ' hG F M M' h hw hw₀ hw' hw₀' (z := z')
    (Iso.refl _) (u ≫ f) i
  refine ⟨z', ObjectProperty.homMk u, hu, hxu, ?_⟩
  rw [restrictSection_naturality, StackModule.restrictSection_powSection,
    StackModule.mem_sections_iff.1 (hP i), h₁, StackModule.powSection_smul,
    Scheme.Modules.Hom.app_smul,
    hφ ⟨j, R', _, _, T', M', Iso.refl _, w', G₀', G₁', hw', hw₀', rfl, rfl⟩]
  exact h₂.symm.trans (restrictSection_comp u (hG.tensorPow _) f _)

end BundleQuotient.Setting
