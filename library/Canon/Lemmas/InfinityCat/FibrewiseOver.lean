import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FamilyTransport
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence

/-!
# Fibrewise weak equivalences of left fibrations are equivalences over the base

A map of left fibrations that is a weak equivalence on every fibre has an inverse up to homotopies
over the base.  Such a homotopy is a natural equivalence over the base, as the fibres are Kan
complexes, and it can be reversed, as the start of a vertical path is a trivial fibration.

See more: Lurie, *Higher topos theory*, Remark 2.2.3.3.

## Main results

* `SSet.leftFibrations.areNaturallyEquivalentOver`
* `SSet.leftFibrations.exists_reverse_over`
* `SSet.leftFibrations.isEquivalenceOver_of_fibrewise`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet.modelCategoryQuillen

noncomputable section

namespace SSet

variable {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

namespace leftFibrations

/-- The fibre of a left fibration over a vertex is a Kan complex. -/
theorem kanComplex_vertexFibre (hp : leftFibrations p) (b : B _⦋0⦌) :
    KanComplex (InfinityCat.fibre p b : SSet.{u}) := by
  have hl : leftFibrations (stdSimplex.isTerminalObj₀.from (InfinityCat.fibre p b : SSet.{u})) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (InfinityCat.isPullback_fibre_const p b) hp
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have := hl.fibration_of_kanComplex
  exact CobordismProgram.kanComplex_of_fibration
    (stdSimplex.isTerminalObj₀.from (InfinityCat.fibre p b : SSet.{u}))

/-- A homotopy over the base of maps into a left fibration is a natural equivalence over it. -/
theorem areNaturallyEquivalentOver (hq : leftFibrations q) {F G : X ⟶ Y}
    (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hb : h ≫ q = fst _ _ ≫ F ≫ q) : InfinityCat.AreNaturallyEquivalentOver q F G := by
  refine ⟨hq.innerFibration, h, h₀, h₁, hb, fun k ↦ ?_⟩
  have := hq.kanComplex_vertexFibre ((F ≫ q).app _ k)
  exact ⟨⟨_, InfinityCat.mem_fibre_of_app_eq (SimplexCategory.σ 0)
    (InfinityCat.app_component_eq hb k)⟩, rfl,
    InfinityCat.isInvertibleEdge_of_kanComplex _⟩

/-- A homotopy over the base of maps into a left fibration can be reversed over the base. -/
theorem exists_reverse_over (hq : leftFibrations q) {F G : X ⟶ Y} {c : X ⟶ B}
    (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hb : h ≫ q = fst _ _ ≫ c) :
    ∃ h' : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ h' = G ∧ ι₁ ≫ h' = F ∧ h' ≫ q = fst _ _ ≫ c := by
  let ψ : X ⟶ VerticalPath q := VerticalPath.curry q h hb
  have hψs : ψ ≫ VerticalPath.source q = F := by
    rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, h₀]
  have hψt : ψ ≫ VerticalPath.target q = G := by
    rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, h₁]
  -- two lifts of the start are homotopic over it
  let φ : X ⟶ VerticalPath q := F ≫ VerticalPath.refl q
  have hφs : φ ≫ VerticalPath.source q = F := by
    rw [Category.assoc, VerticalPath.refl_source, Category.comp_id]
  have hφt : φ ≫ VerticalPath.target q = F := by
    rw [Category.assoc, VerticalPath.refl_target, Category.comp_id]
  obtain ⟨H, hH, H₀, H₁⟩ := FusionFieldTheory.exists_homotopy_over (VerticalPath.source q)
    (fun i _ ↦ hq.rlp_monomorphisms_source i (MorphismProperty.monomorphisms.infer_property i))
    ψ φ (fst _ _ ≫ F) (by rw [ι₀_fst_assoc, hψs]) (by rw [ι₁_fst_assoc, hφs])
  refine ⟨H ≫ VerticalPath.target q, by rw [reassoc_of% H₀, hψt],
    by rw [reassoc_of% H₁, hφt], ?_⟩
  have hc : F ≫ q = c := by rw [← h₀, Category.assoc, hb, ι₀_fst_assoc]
  rw [Category.assoc, VerticalPath.target_comp, ← VerticalPath.source_comp, reassoc_of% hH, hc]

/-- A map of left fibrations that is a weak equivalence on the fibres is an equivalence over the
base. -/
theorem isEquivalenceOver_of_fibrewise (hp : leftFibrations p) (hq : leftFibrations q)
    (f : X ⟶ Y) (hf : f ≫ q = p)
    (hfib : ∀ b : B _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map p (SSet.const (X := Δ[0]) b) q (SSet.const b) f (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    InfinityCat.IsEquivalenceOver p q f := by
  obtain ⟨g, hg, ⟨Φ, Φ₀, Φ₁, hΦ⟩, Ψ, Ψ₀, Ψ₁, hΨ⟩ := exists_inverse_over hp hq f hf hfib
  obtain ⟨Φ', Φ'₀, Φ'₁, hΦ'⟩ := hp.exists_reverse_over Φ Φ₀ Φ₁ hΦ
  obtain ⟨Ψ', Ψ'₀, Ψ'₁, hΨ'⟩ := hq.exists_reverse_over Ψ Ψ₀ Ψ₁ hΨ
  exact ⟨hf, g, hg, hp.areNaturallyEquivalentOver Φ' Φ'₀ Φ'₁ (by rw [hΦ', Category.id_comp]),
    hq.areNaturallyEquivalentOver Ψ' Ψ'₀ Ψ'₁ (by rw [hΨ', Category.assoc, hf, hg])⟩

end leftFibrations

end SSet
