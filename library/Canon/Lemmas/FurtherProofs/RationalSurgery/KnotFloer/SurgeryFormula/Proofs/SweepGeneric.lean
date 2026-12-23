/-
The three moves of a sweep at generic choices.
-/
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepInputs
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SeamGeneric

/-!
# A sweep at generic choices

A move has its inputs at every bound when the paths and families of its pairs and triples are in
generic sets and one family of the last triple carries the product.  The moves of a sweep share
the pair of the first family and the second curve, and neighbours share one triple, while the
outer triples of the first and the last move are one.  So for paths of the three outer pairs in
generic sets every family of the outer triple in two generic sets extends to the inputs of the
whole sweep at all bounds.

## Main definitions

* `KnotFloer.SurgeryFormula.HasGenericMove`: a move at generic choices.

## Main results

* `KnotFloer.SurgeryFormula.hasGenericMove_of_quadruple`: such a move from its quadruple.
* `KnotFloer.SurgeryFormula.exists_generic_sweep`: the sweep.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- *A move at generic choices*: at paths near the complex structure in some generic sets, the
families of the three triples of the first family in generic sets have, with one family of the last
triple, the inputs of the move at every bound. -/
def HasGenericMove (a δ β β' : Fin d → Circle → S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (w : Fin 3 → S) (x : Gen δ β) (x' : Gen δ β') (τ : Gen β β') (ℓ : ZMod 0) : Prop :=
  ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
    ∃ (ha₁ : ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ δ) B V g J)
      (ha₂ : ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ β) B V g J)
      (ha₃ : ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ β') B V g J)
      (h₁₂ : ∃ J, IsNearlySymmetric (range ∘ δ) (range ∘ β) B V g J)
      (h₁₃ : ∃ J, IsNearlySymmetric (range ∘ δ) (range ∘ β') B V g J)
      (h₂₃ : ∃ J, IsNearlySymmetric (range ∘ β) (range ∘ β') B V g J)
      (Sa₁ Sa₂ Sa₃ S₁₂ S₁₃ S₂₃ : (ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop),
      (HeegaardFloer.HoldsForGenericPath ha₁ Sa₁ ∧ HeegaardFloer.HoldsForGenericPath ha₂ Sa₂ ∧
        HeegaardFloer.HoldsForGenericPath ha₃ Sa₃ ∧ HeegaardFloer.HoldsForGenericPath h₁₂ S₁₂ ∧
        HeegaardFloer.HoldsForGenericPath h₁₃ S₁₃ ∧ HeegaardFloer.HoldsForGenericPath h₂₃ S₂₃) ∧
      ∀ Ja ∈ O, ∀ Jaβ ∈ O, ∀ Jaβ' ∈ O, ∀ Jδβ ∈ O, ∀ Jδβ' ∈ O, ∀ Jm ∈ O,
        (∀ J ∈ [Ja, Jaβ, Jaβ', Jδβ, Jδβ', Jm],
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) →
        Sa₁ Ja → Sa₂ Jaβ → Sa₃ Jaβ' → S₁₂ Jδβ → S₁₃ Jδβ' → S₂₃ Jm →
      ∃ FK FK' FT : (ℂ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop,
        (HoldsForGenericTriangleFamily (range ∘ a) (range ∘ δ) (range ∘ β) B V g Ja Jδβ Jaβ FK ∧
          HoldsForGenericTriangleFamily (range ∘ a) (range ∘ δ) (range ∘ β') B V g Ja Jδβ' Jaβ'
            FK' ∧
          HoldsForGenericTriangleFamily (range ∘ a) (range ∘ β) (range ∘ β') B V g Jaβ Jm Jaβ'
            FT) ∧
        ∃ P, ∀ K K' T, FK K → FK' K' → FT T → ∀ N : ℕ,
          MoveInputs N 0 a δ β β' w Ja Jaβ Jaβ' Jδβ Jm K K' T P x x' τ ℓ

section Quadruple

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M) (m₀ : Fin M.k) [CompactSpace M.Surface]
  {a δ β β' : Fin M.d → Circle → M.Surface} {B : Set M.Surface}
  {V : Set (SymmetricProductSpace M.Surface M.d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : M.Surface => TangentSpace 𝓘(ℝ, ℂ) p}

/-- **A move at generic choices from its quadruple**, where the corners are cycles at generic
paths and every generic set of families of the last triple meets those with the product. -/
theorem hasGenericMove_of_quadruple [Fact (1 ≤ (3 : ℝ≥0∞))] (I : MinusParity.SystemInputs)
    (hk : M.k = 1) (hadm : M.IsAdmissible) (hfacts : Plus.HasPlusTriangleFacts) (ha : M.curve 0 = a)
    (hδ : M.curve 1 = δ) (hβ : M.curve 2 = β) (hβ' : M.curve 3 = β') (hB : Δ.marked = B)
    (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g) {p₁ p₂ : M.Surface}
    (hp₁ : ∀ i, p₁ ∉ circleSet (M.curve i)) (hp₂ : ∀ i, p₂ ∉ circleSet (M.curve i))
    {h₁₂ : ∃ J, IsNearlySymmetric (range ∘ δ) (range ∘ β) B V g J}
    {h₂₃ : ∃ J, IsNearlySymmetric (range ∘ β) (range ∘ β') B V g J}
    {x : Gen δ β} {x' : Gen δ β'} {τ : Gen β β'} {ℓ : ZMod 0}
    (hx : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      HeegaardFloer.HoldsForGenericPath h₁₂ fun J => J ∈ O →
        ∀ N y, discSum (twistedValue N 0) δ β ![M.w m₀, p₁, p₂] J x y = 0)
    (hτ : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      HeegaardFloer.HoldsForGenericPath h₂₃ fun J => J ∈ O →
        ∀ N y, discSum (twistedValue N 0) β β' ![M.w m₀, p₁, p₂] J τ y = 0)
    (hprod : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ δ) (range ∘ β) (range ∘ β') B V g J₁ J₂ J₃
            Q →
          ∃ L, Q L ∧ ∀ N y [Decidable (y = x')],
            triangleSum (twistedValue N 0) δ β β' ![M.w m₀, p₁, p₂] L x τ y =
              if y = x' then AddMonoidAlgebra.single ℓ 1 else 0) :
    HasGenericMove a δ β β' B V g ![M.w m₀, p₁, p₂] x x' τ ℓ := by
  obtain ⟨ha₁, ha₂, ha₃, k₁₂, k₁₃, k₂₃, Sa₁, Sa₂, Sa₃, S₁₂, S₁₃, S₂₃,
    ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩, hQ⟩ :=
      exists_generic_move Δ m₀ I hk hadm hfacts ha hδ hβ hβ' hB hV hg hp₁ hp₂
  obtain ⟨O₁, hO₁, hx⟩ := hx
  obtain ⟨O₂, hO₂, hτ⟩ := hτ
  obtain ⟨O₃, hO₃, hprod⟩ := hprod
  refine ⟨O₁ ∩ O₂ ∩ O₃, Filter.inter_mem (Filter.inter_mem hO₁ hO₂) hO₃, ha₁, ha₂, ha₃, k₁₂, k₁₃,
    k₂₃, Sa₁, Sa₂, Sa₃, _, S₁₃, _,
    ⟨g₁, g₂, g₃, g₄.and_of_compactSpace hx, g₅, g₆.and_of_compactSpace hτ⟩,
    fun Ja _ Jaβ _ Jaβ' _ Jδβ o₄ Jδβ' o₅ Jm o₆ hpath s₁ s₂ s₃ s₄ s₅ s₆ => ?_⟩
  obtain ⟨FK, FK', FT, FP, ⟨f₁, f₂, f₃, f₄⟩, hin⟩ :=
    hQ Ja Jaβ Jaβ' Jδβ Jδβ' Jm hpath s₁ s₂ s₃ s₄.1 s₅ s₆.1
  have p₄ := hpath Jδβ (.tail _ (.tail _ (.tail _ (.head _))))
  have p₅ := hpath Jδβ' (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have p₆ := hpath Jm (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  obtain ⟨P, hP, hPN⟩ := hprod Jδβ o₄.2 Jm o₆.2 Jδβ' o₅.2 p₄ p₆ p₅ FP f₄
  exact ⟨FK, FK', FT, ⟨f₁, f₂, f₃⟩, P, fun K K' T hK hK' hT N =>
    hin K K' T P hK hK' hT hP (s₄.2 o₄.1.1 N) (s₆.2 o₆.1.2 N) (hPN N)⟩

end Quadruple

variable [CompactSpace S] {a δ β₀ β₁ β₂ : Fin d → Circle → S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- One path near the complex structure in a generic set. -/
private theorem exists_path_mem {a b : Fin d → Set S}
    {h : ∃ J, IsNearlySymmetric a b B V g J}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)))
    {P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : HeegaardFloer.HoldsForGenericPath h P) :
    ∃ J, J ∈ O ∧ IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ∧ P J := by
  obtain ⟨J, hJ, hJP⟩ := HS.exists_paths_of_common_data h.choose_spec.1.2.2.1
    h.choose_spec.1.2.2.2.1 hO (fun _ : Unit => ()) (fun _ => h) (fun _ => hP)
  exact ⟨J (), (hJ ()).1, (hJ ()).2, hJP ()⟩

/-- **A sweep at generic choices.**  If its three moves hold at generic choices, then for paths of
the outer pairs in generic sets there are two generic sets of families of the outer triple whose
common families extend to the inputs of the sweep at every bound. -/
theorem exists_generic_sweep {wz ww : Fin 3 → S} {x₀ x₃ : Gen δ β₀} {x₁ : Gen δ β₁}
    {x₂ : Gen δ β₂} {τ₁ : Gen β₀ β₁} {τ₂ : Gen β₁ β₂} {τ₃ : Gen β₂ β₀} {ℓ : ZMod 0}
    (h₁ : HasGenericMove a δ β₀ β₁ B V g wz x₀ x₁ τ₁ 0)
    (h₂ : HasGenericMove a δ β₁ β₂ B V g wz x₁ x₂ τ₂ 0)
    (h₃ : HasGenericMove a δ β₂ β₀ B V g ww x₂ x₃ τ₃ ℓ) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
      ∃ (ha : ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ δ) B V g J)
        (h₀ : ∃ J, IsNearlySymmetric (range ∘ δ) (range ∘ β₀) B V g J)
        (hc : ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ β₀) B V g J)
        (Sa S₀ Sc : (ℝ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop),
        (HeegaardFloer.HoldsForGenericPath ha Sa ∧ HeegaardFloer.HoldsForGenericPath h₀ S₀ ∧
          HeegaardFloer.HoldsForGenericPath hc Sc) ∧
        ∀ Ja ∈ O, ∀ J₀ ∈ O, ∀ Jc ∈ O,
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Ja →
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀ →
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jc → Sa Ja → S₀ J₀ → Sc Jc →
        ∃ F : Bool → (ℂ → ∀ x : SymmetricProductSpace S d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop,
          (∀ b, HoldsForGenericTriangleFamily (range ∘ a) (range ∘ δ) (range ∘ β₀) B V g
            Ja J₀ Jc (F b)) ∧
          ∀ L, (∀ b, F b L) → ∃ Ja₁ Ja₂ J₁ J₂ J₀₁ J₁₂ J₂₃ K₁ K₂ T₁ T₂ T₃ P₁ P₂ P₃, ∀ N : ℕ,
            SweepInputs N 0 a δ β₀ β₁ β₂ β₀ wz ww Ja Jc Ja₁ Ja₂ Jc J₀ J₁ J₂ J₀₁ J₁₂ J₂₃
              L K₁ K₂ L T₁ T₂ T₃ P₁ P₂ P₃ x₀ x₁ x₂ x₃ τ₁ τ₂ τ₃ ℓ := by
  obtain ⟨O₁, hO₁, a₁, a₂, a₃, k₁₂, k₁₃, k₂₃, A₁, A₂, A₃, B₁, B₂, B₃,
    ⟨gA₁, gA₂, gA₃, gB₁, gB₂, gB₃⟩, hm₁⟩ := h₁
  obtain ⟨O₂, hO₂, b₁, b₂, b₃, l₁₂, l₁₃, l₂₃, A₁', A₂', A₃', B₁', B₂', B₃',
    ⟨gA₁', gA₂', gA₃', gB₁', gB₂', gB₃'⟩, hm₂⟩ := h₂
  obtain ⟨O₃, hO₃, c₁, c₂, c₃, r₁₂, r₁₃, r₂₃, A₁'', A₂'', A₃'', B₁'', B₂'', B₃'',
    ⟨gA₁'', gA₂'', gA₃'', gB₁'', gB₂'', gB₃''⟩, hm₃⟩ := h₃
  have hO : O₁ ∩ O₂ ∩ O₃ ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) :=
    Filter.inter_mem (Filter.inter_mem hO₁ hO₂) hO₃
  refine ⟨O₁ ∩ O₂ ∩ O₃, hO, a₁, k₁₂, a₂, _, _, _,
    ⟨(gA₁.and_of_compactSpace gA₁').and_of_compactSpace gA₁'',
      gB₁.and_of_compactSpace gB₂'', gA₂.and_of_compactSpace gA₃''⟩,
    fun Ja oa J₀ o₀ Jc oc pa p₀ pc sa s₀ sc => ?_⟩
  obtain ⟨Ja₁, oa₁, pa₁, sa₁⟩ := exists_path_mem hO (gA₃.and_of_compactSpace gA₂')
  obtain ⟨Ja₂, oa₂, pa₂, sa₂⟩ := exists_path_mem hO (gA₃'.and_of_compactSpace gA₂'')
  obtain ⟨J₁, o₁, p₁, s₁⟩ := exists_path_mem hO (gB₂.and_of_compactSpace gB₁')
  obtain ⟨J₂, o₂, p₂, s₂⟩ := exists_path_mem hO (gB₂'.and_of_compactSpace gB₁'')
  obtain ⟨J₀₁, o₀₁, p₀₁, s₀₁⟩ := exists_path_mem hO gB₃
  obtain ⟨J₁₂, o₁₂, p₁₂, s₁₂⟩ := exists_path_mem hO gB₃'
  obtain ⟨J₂₃, o₂₃, p₂₃, s₂₃⟩ := exists_path_mem hO gB₃''
  obtain ⟨FK, FK₁, FT₁, ⟨f₀, f₁, ft₁⟩, P₁, hin₁⟩ := hm₁ Ja oa.1.1 Jc oc.1.1 Ja₁ oa₁.1.1
    J₀ o₀.1.1 J₁ o₁.1.1 J₀₁ o₀₁.1.1 (by intro J hJ; fin_cases hJ <;> assumption) sa.1.1 sc.1 sa₁.1
    s₀.1 s₁.1 s₀₁
  obtain ⟨FK₁', FK₂, FT₂, ⟨f₁', f₂, ft₂⟩, P₂, hin₂⟩ := hm₂ Ja oa.1.2 Ja₁ oa₁.1.2 Ja₂ oa₂.1.2
    J₁ o₁.1.2 J₂ o₂.1.2 J₁₂ o₁₂.1.2 (by intro J hJ; fin_cases hJ <;> assumption) sa.1.2 sa₁.2 sa₂.1
    s₁.2 s₂.1 s₁₂
  obtain ⟨FK₂', FK', FT₃, ⟨f₂', f₃, ft₃⟩, P₃, hin₃⟩ := hm₃ Ja oa.2 Ja₂ oa₂.2 Jc oc.2
    J₂ o₂.2 J₀ o₀.2 J₂₃ o₂₃.2 (by intro J hJ; fin_cases hJ <;> assumption) sa.2 sa₂.2 sc.2
    s₂.2 s₀.2 s₂₃
  refine ⟨fun b => bif b then FK else FK', fun b => by cases b <;> assumption, fun L hL => ?_⟩
  obtain ⟨K₁, hK₁⟩ := exists_family_forall a₁ k₁₃ pa p₁ pa₁
    (F := fun b => bif b then FK₁ else FK₁') fun b => by cases b <;> assumption
  obtain ⟨K₂, hK₂⟩ := exists_family_forall a₁ l₁₃ pa p₂ pa₂
    (F := fun b => bif b then FK₂ else FK₂') fun b => by cases b <;> assumption
  obtain ⟨T₁, hT₁⟩ := exists_family_forall a₂ k₂₃ pc p₀₁ pa₁ (fun _ : Unit => ft₁)
  obtain ⟨T₂, hT₂⟩ := exists_family_forall a₃ l₂₃ pa₁ p₁₂ pa₂ (fun _ : Unit => ft₂)
  obtain ⟨T₃, hT₃⟩ := exists_family_forall c₂ r₂₃ pa₂ p₂₃ pc (fun _ : Unit => ft₃)
  exact ⟨Ja₁, Ja₂, J₁, J₂, J₀₁, J₁₂, J₂₃, K₁, K₂, T₁, T₂, T₃, P₁, P₂, P₃, fun N =>
    ⟨fun N' => hin₁ L K₁ T₁ (hL true) (hK₁ true) (hT₁ ()) N',
      fun N' => hin₂ K₁ K₂ T₂ (hK₁ false) (hK₂ true) (hT₂ ()) N',
      hin₃ K₂ L T₃ (hK₂ false) (hL false) (hT₃ ()) N⟩⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
