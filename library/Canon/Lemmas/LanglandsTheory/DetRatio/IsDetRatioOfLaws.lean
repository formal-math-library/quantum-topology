import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.LanglandsTheory.DetRatio.BaseCutMap
import Canon.Lemmas.LanglandsTheory.DetRatio.LineValues
import Canon.Lemmas.LanglandsTheory.DetRatio.RatioFamily
import Canon.Lemmas.LanglandsTheory.DetRatio.RunPrecomp

/-!
# Ratios of a determinant line from the laws of ratios of runs

A determinant line has values at resolutions on two charts covering the curve.  So the family of
maps sending each map of values to the ratio of its base change along the run, which spans and
respects maps of chains on the curve, is a family of ratios as soon as ratios of runs respect maps
of chains on discs and the composition of runs.

## Main results

* `LanglandsTheory.exists_twoAffineCover`, `LanglandsTheory.exists_isDetRatio_of_laws`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

variable (X) in
/-- Two affine opens cover the curve. -/
theorem exists_twoAffineCover : ∃ U₀ U₁ : X.left.affineOpens, U₀.1 ⊔ U₁.1 = ⊤ := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨x, hx⟩ := CurveBridge.exists_isClosed_singleton X.hom
  obtain ⟨C, -⟩ := Picard.exists_twoChartCover_notMem X.hom ⟨x, hx⟩
  exact ⟨⟨C.U₀, C.isAffineOpen₀⟩, ⟨C.U₁, C.isAffineOpen₁⟩, C.sup_eq_top⟩

variable {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Ratios of runs give ratios of the line**, once they respect maps of chains on discs and
composition of runs. -/
theorem exists_isDetRatio_of_laws [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (hL : IsDetLine L)
    (hpostcomp : ∀ {U₀ U₁ : X.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁)
      {A : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}
      (f : CrossChain A B) (h : B ⟶ B') {D : RootSet B.chain.operation}
      {D' : RootSet B'.chain.operation}
      (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
      {a : f.LineRatio L D.before D.after rfl rfl}
      {a' : (f.postcomp h).LineRatio L D'.before D'.after rfl rfl}
      {b : L.module (baseCutPoint f D.before rfl) →ₗ[B.chain.algebra]
        L.module (baseCutPoint f D.after rfl)}
      {b' : L.module (baseCutPoint (f.postcomp h) D'.before rfl) →ₗ[B'.chain.algebra]
        L.module (baseCutPoint (f.postcomp h) D'.after rfl)}
      {ω : B.chain.RunDet D} {ω' : B'.chain.RunDet D'},
      L.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) a b →
        L.Carries (toBaseCut (f.postcomp h) D'.before rfl) (toBaseCut (f.postcomp h) D'.after rfl)
          a' b' →
        IsRunRatio hcov ev f D b ω → IsRunRatio hcov ev (f.postcomp h) D' b' ω' →
        L.Carries (f.postcompCutMap h hD.before_le_lift D'.labels_nonempty rfl rfl)
          (f.postcompCutMap h hD.after_le_lift D'.labels_nonempty rfl rfl) a a' →
        ∀ z, ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD ω z ↔ z = ω')
    (hsplit : ∀ {U₀ U₁ : X.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁)
      {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
      (f : CrossChain A B) {D₁ D₂ D₃ : RootSet B.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
      {a₀ : f.LineRatio L D₃.before h.middle rfl rfl}
      {c₀ : f.LineRatio L h.middle D₃.after rfl rfl}
      {a : f.LineRatio L D₁.before D₁.after rfl rfl} {c : f.LineRatio L D₂.before D₂.after rfl rfl}
      {b₁ : L.module (baseCutPoint f D₁.before rfl) →ₗ[B.chain.algebra]
        L.module (baseCutPoint f D₁.after rfl)}
      {b₂ : L.module (baseCutPoint f D₂.before rfl) →ₗ[B.chain.algebra]
        L.module (baseCutPoint f D₂.after rfl)}
      {b₃ : L.module (baseCutPoint f D₃.before rfl) →ₗ[B.chain.algebra]
        L.module (baseCutPoint f D₃.after rfl)}
      {ω₁ : B.chain.RunDet D₁} {ω₂ : B.chain.RunDet D₂} {ω₃ : B.chain.RunDet D₃},
      L.Carries (f.restrictCutMap h.before_le_left D₁.labels_nonempty rfl rfl)
          (f.restrictCutMap h.middle_le_left D₁.labels_nonempty rfl rfl) a₀ a →
        L.Carries (f.restrictCutMap h.middle_le_right D₂.labels_nonempty rfl rfl)
          (f.restrictCutMap h.after_le_right D₂.labels_nonempty rfl rfl) c₀ c →
        L.Carries (toBaseCut f D₁.before rfl) (toBaseCut f D₁.after rfl) a b₁ →
        L.Carries (toBaseCut f D₂.before rfl) (toBaseCut f D₂.after rfl) c b₂ →
        L.Carries (toBaseCut f D₃.before rfl) (toBaseCut f D₃.after rfl) (c₀ ∘ₗ a₀) b₃ →
        IsRunRatio hcov ev f D₁ b₁ ω₁ → IsRunRatio hcov ev f D₂ b₂ ω₂ →
        IsRunRatio hcov ev f D₃ b₃ ω₃ → B.chain.IsRunComposite h ω₁ ω₂ ω₃) :
    ∃ χ : RatioFamily.{u, w} L, IsDetRatio χ := by
  obtain ⟨U₀, U₁, hcov⟩ := exists_twoAffineCover X
  obtain ⟨ev⟩ := exists_detEval hL hcov
  choose χ hχ using fun (A : GlobalChain.{u, w} X (hopfGroup k H))
    (B : ColourChain.{u, w} X (hopfGroup k H)) => exists_ratioMap hcov ev hH (A := A) (B := B)
  refine ⟨⟨fun f D => χ _ _ f D, fun f D => (hχ _ _ f D).1, ?_, ?_, ?_⟩, ⟨hL⟩⟩
  · intro A A' B f g D a b hab
    obtain ⟨b₁, hb₁, -⟩ := existsUnique_carries_toBaseCut (f.precomp g) L a
    obtain ⟨b₂, hb₂, -⟩ := existsUnique_carries_toBaseCut f L b
    exact IsRunRatio.eq_of_carries_precomp f g hH hb₁ hb₂ ((hχ _ _ _ D).2 a b₁ hb₁)
      ((hχ _ _ _ D).2 b b₂ hb₂) hab
  · intro A B B' f h D D' hD a a' hab
    obtain ⟨b₁, hb₁, -⟩ := existsUnique_carries_toBaseCut f L a
    obtain ⟨b₂, hb₂, -⟩ := existsUnique_carries_toBaseCut (f.postcomp h) L a'
    exact hpostcomp hcov ev f h hD hb₁ hb₂ ((hχ _ _ _ D).2 a b₁ hb₁)
      ((hχ _ _ _ D').2 a' b₂ hb₂) hab
  · intro A B f D₁ D₂ D₃ h a₀ c₀ a c ha hc
    obtain ⟨b₁, hb₁, -⟩ := existsUnique_carries_toBaseCut f L a
    obtain ⟨b₂, hb₂, -⟩ := existsUnique_carries_toBaseCut f L c
    obtain ⟨b₃, hb₃, -⟩ := existsUnique_carries_toBaseCut f L (c₀ ∘ₗ a₀)
    exact hsplit hcov ev f h ha hc hb₁ hb₂ hb₃ ((hχ _ _ _ D₁).2 a b₁ hb₁)
      ((hχ _ _ _ D₂).2 c b₂ hb₂) ((hχ _ _ _ D₃).2 _ b₃ hb₃)

end LanglandsTheory
