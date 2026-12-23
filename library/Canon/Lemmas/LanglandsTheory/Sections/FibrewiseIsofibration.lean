import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# Isofibrations from the fibres

A map over a base between families, of which the source is a coCartesian fibration, is an
isofibration as soon as it is an inner fibration and an isofibration on every fibre: an invertible
edge below is an invertible lift of its image in the base followed by an invertible edge of a
fibre.

## Main results

* `LanglandsTheory.Sections.isIsofibration_of_fibrewise`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace LanglandsTheory.Sections

variable {X B S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {ρ : B ⟶ S}

/-- **An inner fibration that is fibrewise an isofibration is one**, over a base on which the
source is a coCartesian fibration. -/
theorem isIsofibration_of_fibrewise (L : X ⟶ B) (h : L ≫ ρ = p) [InnerFibration L]
    [InnerFibration ρ] (hp : IsCoCartesianFibration p)
    (hf : ∀ s, InfinityCat.IsIsofibration (fibreMap L h s)) :
    InfinityCat.IsIsofibration L := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory B := quasicategory_of_innerFibration ρ
  refine ⟨inferInstance, inferInstance, inferInstance, fun x y f ⟨I⟩ => ?_⟩
  subst h
  -- lift the image in the base
  obtain ⟨x₁, d, hd, hdp⟩ := (isIsofibration_of_isCoCartesianFibration hp).2.2.2 x (ρ.app _ y)
    (f.map ρ) ⟨I.map ρ⟩
  have hdB : IsCoCartesianEdge ρ (L.app _ d.edge) := isCoCartesianEdge_of_isInvertibleEdge
    ‹InnerFibration ρ› (d.map L) ((isInvertibleEdge_iff_isIso_homMk (d.map L)).2
      (isIso_homMk_of_invStruct (hd.some.map L)))
  -- what is left lies in the fibre
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hdB.exists_two_simplex f.edge
    (f.src_eq.trans ((d.map L).src_eq).symm) (S.σ 1 (ρ.app _ f.edge))
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hdp.symm) (δ_comp_σ_self_apply (1 : Fin 2) _)
  have hy : (B.δ 0 (B.δ 0 σ)) = y :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
      ((congrArg _ hσ₁).trans f.tgt_eq)
  have hx₁ : B.δ 1 (B.δ 0 σ) = L.app _ x₁ :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      ((congrArg _ hσ₂).trans (d.map L).tgt_eq)
  let g : Edge (L.app _ x₁) y := Edge.mk (B.δ 0 σ) hx₁ hy
  have hg₀ : ρ.app _ g.edge = S.σ 0 (ρ.app _ y) := by
    refine (δ_naturality_apply ρ 0 σ).trans ((congrArg (S.δ 0) hσ).trans ?_)
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg (S.σ 0) (f.map ρ).tgt_eq)
  have c : Edge.CompStruct (d.map L) g f := Edge.CompStruct.mk σ hσ₂ rfl hσ₁
  have hgi : IsInvertibleEdge g := by
    refine (isInvertibleEdge_iff_edge g).2 ((isInvertibleEdge_iff_isIso_homMk g).2 ?_)
    have : IsIso (Truncated.HomotopyCategory.homMk (d.map L).toTruncated) :=
      isIso_homMk_of_invStruct (hd.some.map L)
    have : IsIso (Truncated.HomotopyCategory.homMk f.toTruncated) := isIso_homMk_of_invStruct I
    exact IsIso.of_isIso_fac_left ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c⟩)
  -- lift it in the fibre
  obtain ⟨e₀, he₀, he₀i⟩ := exists_invertible_fibre_edge hgi hg₀
  have hxs : x₁ ∈ (fibre (L ≫ ρ) (ρ.app _ y)).obj _ := by
    refine mem_fibre_of_app_eq (𝟙 _) ?_
    have := congrArg (S.δ 1) hg₀
    rw [← δ_naturality_apply, g.src_eq] at this
    simpa using this.trans (δ_comp_σ_succ_apply (0 : Fin 1) _)
  let x₁' : (fibre (L ≫ ρ) (ρ.app _ y) : SSet.{u}) _⦋0⦌ := ⟨x₁, hxs⟩
  let y' : (fibre ρ (ρ.app _ y) : SSet.{u}) _⦋0⦌ := ⟨y, mem_fibre_of_app_eq (𝟙 _) (by simp)⟩
  let g' : Edge ((fibreMap L rfl (ρ.app _ y)).app _ x₁') y' :=
    Edge.mk e₀ (Subtype.ext ((congrArg (B.δ 1) he₀).trans hx₁))
      (Subtype.ext ((congrArg (B.δ 0) he₀).trans hy))
  obtain ⟨x', e', ⟨J⟩, he'⟩ := (hf (ρ.app _ y)).2.2.2 x₁' y' g'
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' e₀) (f' := g') rfl he₀i).nonempty_invStruct
  have he'L : L.app _ e'.edge.1 = g.edge := (congrArg Subtype.val he').trans he₀
  -- compose
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_two_simplex_of_innerFibration ‹InnerFibration L› d.edge
    e'.edge.1 (d.tgt_eq.trans (congrArg Subtype.val e'.src_eq).symm) σ hσ₂ he'L.symm
  let e : Edge x x'.1 := Edge.mk (X.δ 1 τ)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ).symm.trans
      ((congrArg _ hτ₂).trans d.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).trans
      ((congrArg _ hτ₀).trans (congrArg Subtype.val e'.tgt_eq)))
  refine ⟨x'.1, e, ?_, ?_⟩
  · have h₁ : IsIso (Truncated.HomotopyCategory.homMk d.toTruncated) :=
      isIso_homMk_of_invStruct hd.some
    have h₂ : IsIso (Truncated.HomotopyCategory.homMk (e'.map (fibre _ _).ι).toTruncated) :=
      isIso_homMk_of_invStruct (J.map _)
    refine nonempty_invStruct_of_isIso_homMk e ?_
    have hc := (TwoCells.nonempty_compStruct_iff d (e'.map (fibre _ _).ι) e).1
      ⟨Edge.CompStruct.mk τ hτ₂ hτ₀ rfl⟩
    exact hc ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂
  · exact (δ_naturality_apply L 1 τ).trans ((congrArg _ hτ).trans hσ₁)

end LanglandsTheory.Sections

end
