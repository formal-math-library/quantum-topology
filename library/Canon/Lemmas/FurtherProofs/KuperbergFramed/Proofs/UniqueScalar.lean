/-
A framed three-manifold has one scalar of Kuperberg's invariant.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.Circles
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentStage
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.CarriedStage
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FamilyStep
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FirstStage
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SameElement
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Stages.CommonStageOfSides

/-!
# The scalar of a framing is unique

Two framed Heegaard diagrams of one framed manifold are two stages at one point. Moves which keep
the scalars lead from both to a common stage, and a stage has only one scalar for every class of
framings.

## Main results

* `IsStageValue.eq`: a stage has one scalar.
* `FurtherProofs.KuperbergFramed.isFramedValue_unique`: a framing has one scalar.
-/

open CategoryTheory MonoidalCategory Set Function Kuperberg Manifold FloerAnalysis.MOV
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L}
  {X : Canon.ClosedOrientedManifold 3}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {A B : Stage X}
  {z z' : End (𝟙_ C)}

/-- Smooth circles on the same sets whose base points avoid finitely many points. -/
theorem exists_smooth_range_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
    {a : Fin g → Circle → M} (ha : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (a i)) {S : Set M}
    (hS : ∀ i, (range (a i) ∩ S).Finite) :
    ∃ a' : Fin g → Circle → M, (∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (a' i)) ∧
      (∀ i, range (a' i) = range (a i)) ∧ ∀ i, a' i 1 ∉ S := by
  have h : ∀ i, ∃ c : Circle, a i c ∉ S := fun i => by
    by_contra! hc
    have : Nontrivial Circle := ⟨⟨_, _, Circle.exp_pi_ne_one⟩⟩
    have : Infinite Circle := PreconnectedSpace.infinite
    have h1 : (univ : Set Circle).Finite := ((hS i).preimage
      (ha i).isEmbedding.injective.injOn).subset fun c _ => ⟨⟨c, rfl⟩, hc c⟩
    exact infinite_univ h1
  choose c hc using h
  refine ⟨fun i w => a i (c i * w), fun i => ?_, fun i => ?_, fun i => by simpa using hc i⟩
  · let φ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
      ⟨Equiv.mulLeft (c i), contMDiff_mul_left, contMDiff_mul_left⟩
    exact (ha i).comp_diffeomorph φ
  · exact (MulAction.surjective (c i)).range_comp (a i)

attribute [local instance] opHopfObj in
/-- **A stage has one scalar** for every class of framings. -/
theorem IsStageValue.eq [ConnectedSpace X.carrier] (hz : IsStageValue P F A z)
    (hz' : IsStageValue P F A z') : z = z' := by
  obtain ⟨F₁, h, α, β, χ, hF₁, hlow, hupp, hα, hβ, hχ, hL⟩ := hz
  obtain ⟨F₂, h', α', β', χ', hF₂, hlow', hupp', hα', hβ', hχ', hL'⟩ := hz'
  obtain ⟨-, θl, ϑl, ψl, θu, ϑu, ψu, hC, -⟩ := id hL
  -- one function for the surface
  have hL' := hL'.congr_sides (h' := h) hC.contMDiff (fun p hp h0 => by
    obtain ⟨i, hi⟩ := hC.regular p hp
    exact hi (by rw [frameGradient, h0]; rfl)) fun p => by
      have h1 : h p ≤ 0 ↔ h' p ≤ 0 := Set.ext_iff.1 (hlow.symm.trans hlow') p
      have h2 : 0 ≤ h p ↔ 0 ≤ h' p := Set.ext_iff.1 (hupp.symm.trans hupp') p
      rcases lt_trichotomy (h p) 0 with h3 | h3 | h3
      · rw [sign_neg h3, sign_neg (not_le.1 fun h4 => h3.not_ge (h2.2 h4))]
      · rw [h3, sign_zero, le_antisymm (h1.1 h3.le) (h2.1 h3.ge), sign_zero]
      · rw [sign_pos h3, sign_pos (not_le.1 fun h4 => h3.not_ge (h1.2 h4))]
  -- common smooth circles with base points off those of the other side
  obtain ⟨a₀, ha₀, -⟩ := hL.exists_smoothCircles
  obtain ⟨b₀, hb₀, -⟩ := (isLooseElement_op_iff.2 hL).exists_smoothCircles
  obtain ⟨hfin, -⟩ := hL.finite_common
  obtain ⟨a, ha, har, ha1⟩ := exists_smooth_range_eq (S := ⋃ j, range (β j)) (fun i => (ha₀ i).1)
    fun i => hfin.subset fun p hp => ⟨⟨i, (ha₀ i).2 ▸ hp.1⟩, mem_iUnion.1 hp.2⟩
  obtain ⟨b, hb, hbr, hb1⟩ := exists_smooth_range_eq (S := ⋃ i, range (α i)) (fun j => (hb₀ j).1)
    fun j => hfin.subset fun p hp => ⟨mem_iUnion.1 hp.2, ⟨j, (hb₀ j).2 ▸ hp.1⟩⟩
  have har' : ∀ i, range (a i) = range (α i) := fun i => (har i).trans (ha₀ i).2
  have hbr' : ∀ j, range (b j) = range (β j) := fun j => (hbr j).trans (hb₀ j).2
  have hab : ∀ i j w, a i 1 ≠ b j w := fun i j w hw =>
    ha1 i (mem_iUnion.2 ⟨j, hbr' j ▸ ⟨w, hw.symm⟩⟩)
  have hba : ∀ i j w, b j 1 ≠ a i w := fun i j w hw =>
    hb1 j (mem_iUnion.2 ⟨i, har' i ▸ ⟨w, hw.symm⟩⟩)
  have hba' : ∀ {c : Circle → X.carrier}, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c →
      IsBasedCircle (𝓡 3) c := fun hc => by simpa using isBasedCircle_mul hc 1
  obtain ⟨G₁, hG₁, hL₁⟩ := hL.exists_of_range_range_eq (fun i => hba' (ha i)) (fun j => hba' (hb j))
    (congrArg range (funext har')) (congrArg range (funext hbr')) hab hba
  obtain ⟨G₂, hG₂, hL₂⟩ := hL'.exists_of_range_range_eq (fun i => hba' (ha i))
    (fun j => hba' (hb j)) ((congrArg range (funext har')).trans (hα.trans hα'.symm))
    ((congrArg range (funext hbr')).trans (hβ.trans hβ'.symm)) hab hba
  -- one chart around the marked point
  have h0 : χ 0 = χ' 0 := singleton_injective (hχ.symm.trans hχ')
  obtain ⟨r, hr, hr1, G₃, hG₃, hL₃⟩ := hL₂.exists_chart hL₁.1.chart h0
  obtain ⟨G₄, hG₄, hL₄⟩ := hL₁.exists_shrink hr hr1
  exact hL₄.eq_of_framingHomotopic hL₃
    (hG₄.symm.trans (hG₁.symm.trans (hF₁.symm.trans (hF₂.trans (hG₂.trans hG₃))))) ha hb

/-- **The scalar stays along moves forwards.** -/
theorem IsStageValue.of_reflTransGen [ConnectedSpace X.carrier] {S : Set X.carrier}
    (h : IsStageValue P F A z) (hAB : Relation.ReflTransGen (IsForwardStep S) A B) :
    IsStageValue P F B z := by
  induction hAB with
  | refl => exact h
  | tail _ hs ih =>
    rcases hs with hs | hs | hs
    exacts [ih.carried hs, ih.familyStep hs, ih.bendStep hs]

/-- **A framing has one scalar.** -/
theorem isFramedValue_unique [ConnectedSpace X.carrier] {k : Type*} [Field k] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (hk : Injective fun a : k => a • 𝟙 (𝟙_ C))
    {z z' : k} (hz : P.IsFramedValue k (.ofOther X.orientation) F z)
    (hz' : P.IsFramedValue k (.ofOther X.orientation) F z') : z = z' := by
  obtain ⟨w⟩ := (inferInstance : Nonempty X.carrier)
  obtain ⟨A, hA, hAz⟩ := exists_isStageValue hz w
  obtain ⟨B, hB, hBz⟩ := exists_isStageValue hz' w
  obtain ⟨E, hAE, hBE⟩ := exists_common_stage hAz.isSide hBz.isSide hA hB
  exact hk ((hAz.of_reflTransGen hAE).eq (hBz.of_reflTransGen hBE))

end FurtherProofs.KuperbergFramed
