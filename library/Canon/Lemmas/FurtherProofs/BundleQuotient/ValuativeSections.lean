/-
Sections of a line bundle on the stack of bundles over valuation rings.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaGluing
import Canon.Lemmas.FurtherProofs.BundleQuotient.ValuativePoints
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Sections over valuation rings

Let a power of a line bundle on the stack of bundles be a power of a line bundle that is generated
by frames, and let the moduli space be universally closed. Then a section over the semistable
bundles extends to every family over a valuation ring with a frame and a semistable generic member,
semistable or not: near the image in the moduli space a power of the section is a function of the
moduli space times a power of the section given by the determinant of the frame, and this exists
over the whole family.

## Main results

* `BundleQuotient.Setting.IsThetaAtlas.exists_mem_invariants`: sections on a chart.
* `BundleQuotient.Setting.IsThetaAtlas.exists_restrictSection_eq`: sections over a valuation ring.
-/

noncomputable section

universe u v w

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)

/-- Sections of a module over a part of a stack are compatible with restriction. -/
theorem AlgebraicGeometry.StackModule.restrictSection_of_mem_sections {B : Scheme.{u}} {Y : Type w}
    [Category.{v} Y] {π : Y ⥤ Over B} {L : StackModule π} {P : ObjectProperty Y}
    {s : ∀ z, Γ((L.pullback P.ι).obj z, ⊤)} (hs : s ∈ (L.pullback P.ι).sections)
    {y z : P.FullSubcategory} (f : z.obj ⟶ y.obj) : restrictSection L f (s y) = s z :=
  StackModule.map_pullbackSectionHom hs (ObjectProperty.homMk f)

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {G B : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}

section Functions

open FrameGenerators (baseFunction)

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {T : TwoChartTorsor H C.toTwoChartCurve R} {T' : TwoChartTorsor H C.toTwoChartCurve R'}
  (M : Model T) (M' : Model T')

/-- The parameters are the functions on the base of a family. -/
theorem bijective_baseFunction : Function.Bijective (baseFunction M) :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv

/-- The sections over a family are the multiples of a generator. -/
theorem existsUnique_eq_baseFunction_smul {e : Γ(B.obj M.obj, ⊤)}
    (he : Scheme.Modules.IsGenerator _ e) (x : Γ(B.obj M.obj, ⊤)) :
    ∃! r, baseFunction M r • e = x := by
  refine ((he ⊤ le_rfl).comp (bijective_baseFunction M)).existsUnique x |>.imp fun r hr ↦ ?_
  simpa using hr

/-- The restriction of a multiple. -/
theorem restrictSection_baseFunction_smul {f : R →ₐ[k] R'} (φ : TwoChartTorsor.Hom f T T') (r : R)
    (x : Γ(B.obj M.obj, ⊤)) : restrictSection B (M.map M' φ) (baseFunction M r • x) =
      baseFunction M' (f r) • restrictSection B (M.map M' φ) x := by
  rw [restrictSection_smul]
  congr 1
  exact congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)) r).symm

/-- A section over the fractions of an integrally closed ring with a power that extends. -/
theorem exists_restrictSection_eq_of_pow {O K : Type u} [CommRing O] [IsDomain O] [IsLocalRing O]
    [IsIntegrallyClosed O] [Algebra k O] [Field K] [Algebra k K] [Algebra O K] [IsScalarTower k O K]
    [IsFractionRing O K] {T : TwoChartTorsor H C.toTwoChartCurve O} (M : Model T)
    {T' : TwoChartTorsor H C.toTwoChartCurve K} (M' : Model T')
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k O K) T T') (hB : B.IsLineBundle)
    (hG : G.IsLineBundle) {n : ℕ} (hn : 0 < n) (φ : B.tensorPow n ≅ G) {s : Γ(B.obj M'.obj, ⊤)}
    {x : Γ(G.obj M.obj, ⊤)} (hx : (φ.hom.app M'.obj).app ⊤ (StackModule.powSection B s n) =
      restrictSection G (M.map M' h) x) :
    ∃ t : Γ(B.obj M.obj, ⊤), restrictSection B (M.map M' h) t = s := by
  obtain ⟨U, hU, e, he⟩ := (StatementNotions.isInvertible_of_rank_one
    (hB.isLocallyFree M.obj)).exists_isGenerator (IsLocalRing.closedPoint O)
  obtain rfl : U = ⊤ := IsLocalRing.closed_point_mem_iff.mp hU
  obtain ⟨f, rfl, -⟩ := existsUnique_eq_baseFunction_smul M'
    (isGenerator_restrictSection hB (M.map M' h) he) s
  have : IsIso (φ.hom.app M.obj) :=
    ⟨φ.inv.app _, congr(($(φ.hom_inv_id)).app _), congr(($(φ.inv_hom_id)).app _)⟩
  have hE : Scheme.Modules.IsGenerator _
      ((φ.hom.app M.obj).app ⊤ (StackModule.powSection B e n)) :=
    (StackModule.isGenerator_powSection he n).map _
  obtain ⟨d, rfl, -⟩ := existsUnique_eq_baseFunction_smul M hE x
  rw [StackModule.powSection_smul, Scheme.Modules.Hom.app_smul, ← map_pow,
    ← StackModule.restrictSection_powSection, ← restrictSection_naturality,
    restrictSection_baseFunction_smul] at hx
  have hd := (bijective_baseFunction M').1
    ((isGenerator_restrictSection hG (M.map M' h) hE).smul_injective hx)
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := O) hn
    (hd ▸ isIntegral_algebraMap : IsIntegral O (f ^ n))
  exact ⟨baseFunction M y • e, restrictSection_baseFunction_smul M M' h y e⟩

end Functions

variable {D : Setting C.toTwoChartCurve H}

/-- The section of a frame with an invertible determinant is a generator. -/
theorem FrameGenerators.isGenerator_thetaSection (F : D.FrameGenerators G) {R : Type u} [CommRing R]
    [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T) {l w}
    (hw : D.IsThetaFrame l T w) {G₀ G₁} (hG : T.IsGram D.σ w G₀ G₁) :
    Scheme.Modules.IsGenerator _ (F.thetaSection M l w G₀) :=
  (StackModule.isGenerator_powSection (F.isGenerator M hw.surjective hw.isFrame) _).smul
    ((hw.isUnit_theta _ _ hG).map _)

variable [CharZero k] {L : Type u} [CommRing L] [HopfAlgebra k L]
  {g : Fin D.a → Fin D.a → L} {ι : Type u} {l : ι → Fin (D.r * D.e) → Fin D.r → k}
  {A : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
    Bun.toBase) ι}

/-- **Sections on a chart** are invariant functions times a power of the section of a frame. -/
theorem IsThetaAtlas.exists_mem_invariants (hA : D.IsThetaAtlas l g A) (hD : D.DetectsSemistable)
    (F : D.FrameGenerators G) (a : ℕ)
    {s : ∀ z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)),
      Γ(((G.tensorPow (2 * D.r)).tensorPow a).obj z.obj, ⊤)}
    (hs : ∀ {y z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H))}
      (f : z.obj ⟶ y.obj), restrictSection _ f (s y) = s z) (i : ι) :
    ∃ c ∈ A.invariants i, ∀ {R : Type u} [CommRing R] [Algebra k R]
      {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T) (hM : Bun.HasSemistableAdjoint M.obj)
      {f : (⟨M.obj, hM⟩ : ObjectProperty.FullSubcategory _) ⟶ A.obj i} {b : A.B i →ₐ[k] R}
      {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {G₀ G₁}, A.LiesOver (Iso.refl _) f b →
        T.IsFrame D.c D.m w → T.IsGram D.σ w G₀ G₁ → s ⟨M.obj, hM⟩ =
          FrameGenerators.baseFunction M (b c) •
            StackModule.powSection (G.tensorPow (2 * D.r)) (F.thetaSection M (l i) w G₀) a := by
  obtain ⟨U, v, M₀, φ, hφ, hU, hv, -⟩ := hA.exists_model i
  obtain ⟨G₀, G₁, hG₀⟩ := U.exists_isGram D.isSelfPairing v
  have hM₀ := hasSemistableAdjoint_of_isThetaFrame hD M₀ hU.isThetaFrame
  obtain ⟨c, hc, -⟩ := existsUnique_eq_baseFunction_smul M₀ (StackModule.isGenerator_powSection
    (F.isGenerator_thetaSection M₀ hU.isThetaFrame hG₀) a) (s ⟨M₀.obj, hM₀⟩)
  have key {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R}
      (M : Model T) (hM : Bun.HasSemistableAdjoint M.obj) {b : A.B i →ₐ[k] R}
      (ψ : TwoChartTorsor.Hom b U T) {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {E₀ E₁}
      (hw : T.IsFrame D.c D.m w) (hE : T.IsGram D.σ w E₀ E₁) : s ⟨M.obj, hM⟩ =
        FrameGenerators.baseFunction M (b c) •
          StackModule.powSection (G.tensorPow (2 * D.r)) (F.thetaSection M (l i) w E₀) a := by
    rw [← hs (y := ⟨M₀.obj, hM₀⟩) (M₀.map M ψ), ← hc, restrictSection_baseFunction_smul,
      StackModule.restrictSection_powSection, F.restrictSection_thetaSection_eq M₀ M (l i)
        hU.isThetaFrame.surjective hU.isThetaFrame.isFrame hG₀ _ hw hE]
  refine ⟨c, ?_, fun {R _ _ T} M hM {f b w G₀ G₁} hf hw hw₀ ↦ ?_⟩
  · obtain ⟨T, ⟨ψ⟩⟩ := U.exists_hom
      (Algebra.TensorProduct.includeLeft : A.B i →ₐ[k] A.B i ⊗[k] L)
    obtain ⟨ψ', -⟩ := hv _ _ (Algebra.TensorProduct.includeRight : L →ₐ[k] A.B i ⊗[k] L) T ψ
    obtain ⟨M⟩ := BunG.nonempty_model T
    have hw := hU.isThetaFrame.map ψ
    have hM := hasSemistableAdjoint_of_isThetaFrame hD M hw
    obtain ⟨E₀, E₁, hE⟩ := T.exists_isGram D.isSelfPairing (ψ.mapPair ∘ v)
    have h := (key M hM ψ' hw.isFrame hE).symm.trans (key M hM ψ hw.isFrame hE)
    exact (DFunLike.congr_fun
      ((A.isAlgebraCoaction i).translate_includeLeft (AlgHom.id k _)) c).symm.trans
        ((bijective_baseFunction M).1 ((StackModule.isGenerator_powSection
          (F.isGenerator_thetaSection M hw hE) a).smul_injective h))
  · obtain ⟨ψ⟩ := nonempty_hom_of_liesOver M₀ φ hφ M (z := ⟨M.obj, hM⟩) (𝟙 _) rfl hf
    exact key M hM ψ hw hw₀

/-- **Sections over the semistable families extend over a valuation ring**, if the family has a
frame. -/
theorem IsThetaAtlas.exists_restrictSection_eq (hA : D.IsThetaAtlas l g A)
    (hD : D.DetectsSemistable) (hA' : A.IsAtlas) {Q : A.Quotient} [UniversallyClosed Q.pt.hom]
    [QuasiCompact Q.pt.hom] (hG : G.IsLineBundle) (F : D.FrameGenerators G) (hB : B.IsLineBundle)
    {a b : ℕ} (hb : 0 < b)
    (hi : Nonempty (B.tensorPow b ≅ (G.tensorPow (2 * D.r)).tensorPow a))
    {O K : Type u} [CommRing O] [IsDomain O] [ValuationRing O] [Algebra k O] [Field K] [Algebra k K]
    [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K]
    {T : TwoChartTorsor H C.toTwoChartCurve O} (M : Model T)
    (hT : Function.Surjective (T.cech D.c D.m)) {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    (hv : T.IsFrame D.c D.m v) {T' : TwoChartTorsor H C.toTwoChartCurve K} (M' : Model T')
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k O K) T T')
    (hM' : Bun.HasSemistableAdjoint M'.obj)
    {s : ∀ z,
      Γ((B.pullback (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)))).obj z, ⊤)}
    (hs : s ∈ (B.pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)).sections) :
    ∃ t : Γ(B.obj M.obj, ⊤), restrictSection B (M.map M' h) t = s ⟨M'.obj, hM'⟩ := by
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  let z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)) :=
    ⟨M'.obj, hM'⟩
  obtain ⟨φ⟩ := hi
  obtain ⟨i, c₀, hc₀⟩ := Q.exists_algHom_of_valuationRing (K := K) (O := O) (z := z) (Iso.refl _)
  have : Subsingleton ((ObjectProperty.ι Bun.HasSemistableAdjoint ⋙ Bun.toBase).obj z).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨f⟩ := Q.nonempty_hom_chart hA' (z := z) (s := IsLocalRing.closedPoint K)
    ⟨(algHomEquivSpec ((IsScalarTower.toAlgHom k O K).comp c₀)).left (IsLocalRing.closedPoint K),
      congr($(congrArg Over.Hom.left hc₀.symm) (IsLocalRing.closedPoint K))⟩
  obtain ⟨b₀, hb₀⟩ := QuotientCharts.exists_liesOver (Iso.refl _) f
  have hbc : b₀.comp (A.invariants i).val = (IsScalarTower.toAlgHom k O K).comp c₀ := by
    have := Q.isOpenImmersion i
    have := Over.mono_of_mono_left (Q.chart i)
    refine algHomEquivSpec.injective ((cancel_mono (Q.chart i)).mp ?_)
    exact (cancel_epi (Iso.refl _).hom).1 ((Q.q_app hb₀).symm.trans hc₀)
  obtain ⟨G₀, G₁, hG₀⟩ := T.exists_isGram D.isSelfPairing v
  obtain ⟨c, hc, hc'⟩ := hA.exists_mem_invariants hD F a
    (s := fun z ↦ (φ.hom.app z.obj).app ⊤ (StackModule.powSection B (s z) b))
    (fun {y z} f ↦ (restrictSection_naturality f φ.hom _).trans <| congrArg _ <|
      (StackModule.restrictSection_powSection f (s y) b).trans <|
        congrArg (StackModule.powSection B · b) <|
          StackModule.restrictSection_of_mem_sections hs f) i
  have h₁ := hc' M' hM' hb₀ (h.isFrame D.isComatrix hT hv) (hG₀.map h)
  have hc₁ : b₀ c = IsScalarTower.toAlgHom k O K (c₀ ⟨c, hc⟩) := DFunLike.congr_fun hbc ⟨c, hc⟩
  refine exists_restrictSection_eq_of_pow M M' h hB ((hG.tensorPow _).tensorPow a) hb φ
    (x := FrameGenerators.baseFunction M (c₀ ⟨c, hc⟩) •
      StackModule.powSection (G.tensorPow (2 * D.r)) (F.thetaSection M (l i) v G₀) a) (h₁.trans ?_)
  rw [restrictSection_baseFunction_smul, StackModule.restrictSection_powSection,
    F.restrictSection_thetaSection M M' (l i) h hT hv, hc₁]

end BundleQuotient.Setting
