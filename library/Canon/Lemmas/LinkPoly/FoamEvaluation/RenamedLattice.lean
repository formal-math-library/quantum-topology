/-
Colour vectors of renamed webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenWeightRenamed

/-!
# Colour vectors under renaming

Divided by the factors of the coloured webs, with data that the renaming moves, the colour vector
of a renamed foam is that of the foam.

* `GlFoam.PlaneWeb.IsRenaming.colourVector_renameInto`: the transport.
-/

namespace GlFoam

open Triangulation

set_option maxSynthPendingDepth 3

variable {N : ℕ} {π : ℝ × ℝ ≃ ℝ × ℝ} {Γ Γ' : PlaneWeb}

/-- A relabelling by a bijection of the plane reads the same pigments on the renamed top web. -/
theorem SlabFoam.topPigments_colouringEquiv {Γ₀ Δ₀ : PlaneWeb} {X : SlabFoam Γ₀ Γ}
    {X' : SlabFoam Δ₀ Γ'} (e : X.toFoam.Relabelling X'.toFoam) (he : e.point = planeMap π)
    (σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges) (ht : ∀ a, Γ'.tail (σ a) = π (Γ.tail a))
    (hh : ∀ a, Γ'.head (σ a) = π (Γ.head a)) (x : Colouring N X.toFoam) :
    X'.topPigments (e.colouringEquiv N x) = X.topPigments x ∘ σ.symm := by
  funext b
  obtain ⟨a, rfl⟩ := σ.surjective b
  obtain ⟨h₀, h₁, -⟩ := X.topSide_spec a
  have t₀ : tail X'.vertex (e.side (X.topSide a)) = (Γ'.tail (σ a), 1) := by
    rw [e.tail_side, h₀, he, ht]
    rfl
  have t₁ : head X'.vertex (e.side (X.topSide a)) = (Γ'.head (σ a), 1) := by
    rw [e.head_side, h₁, he, hh]
    rfl
  obtain ⟨a', ha'⟩ := X'.exists_topSide.choose_spec.2.1 (e.side (X.topSide a))
    (congrArg Prod.snd t₀) (congrArg Prod.snd t₁)
  have hb : X'.topSide a' = e.side (X.topSide a) := ha'.symm
  obtain rfl : a' = σ a := Γ'.eq_of_ends (by
    obtain ⟨b₀, b₁, -⟩ := X'.topSide_spec a'
    rw [hb] at b₀ b₁
    rw [(Prod.mk.inj (b₀.symm.trans t₀)).1, (Prod.mk.inj (b₁.symm.trans t₁)).1])
  show (e.colouringEquiv N x).pigments (X'.topSide _).1 = X.topPigments x (σ.symm (σ a))
  rw [hb, e.side_fst, e.pigments_colouringEquiv, Equiv.symm_apply_apply]
  rfl

namespace PlaneWeb.IsRenaming

/-- **Transport.**  Gauged by factors with moved data, the colour vector of a renamed foam is
that of the foam. -/
theorem colourVector_renameInto (hπ : IsRenaming π Γ Γ') (hΓ : IsDualWeb N Γ)
    (hΓ' : IsDualWeb N Γ') (σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges)
    (ht : ∀ a, Γ'.tail (σ a) = π (Γ.tail a)) (hh : ∀ a, Γ'.head (σ a) = π (Γ.head a))
    (L : (Fin Γ.numEdges → Finset (Fin N)) → LevelData N)
    (hL : ∀ γ, Γ.IsColouring γ → (L γ).Fits γ ∧ ((L γ).moved π).Fits (γ ∘ σ.symm))
    (F : FoamBetween PlaneWeb.empty Γ) (γ' : Fin Γ'.numEdges → Finset (Fin N)) :
    SlabFoam.colourVector N (renameInto hπ F) γ' =
      SlabFoam.levelGauge ((L (γ' ∘ σ)).moved π) γ' /
        SlabFoam.levelGauge (L (γ' ∘ σ)) (γ' ∘ σ) *
          FoamBetween.colourVector N F (γ' ∘ σ) := by
  classical
  let g := fun γ : Fin Γ.numEdges → Finset (Fin N) => SlabFoam.levelGauge (L γ) γ
  let g' := fun γ' : Fin Γ'.numEdges → Finset (Fin N) =>
    SlabFoam.levelGauge ((L (γ' ∘ σ)).moved π) γ'
  obtain ⟨e, he, hnum⟩ := isRenamed_mapVertices (π := π) F.toSlab.toDecoratedFoam
  have htop : ∀ x, (renameInto hπ F).topPigments (e.colouringEquiv N x) =
      F.topPigments x ∘ σ.symm := fun x =>
    SlabFoam.topPigments_colouringEquiv (X := F.toSlab) (X' := renameInto hπ F) e he σ ht hh x
  show ∑ y ∈ _, _ = g' γ' / g (γ' ∘ σ) * ∑ x ∈ _, _
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_equiv (e.colouringEquiv N) (fun x => ?_) fun x hx => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    erw [htop]
    constructor <;> intro hx
    · rw [hx, Function.comp_assoc, σ.self_comp_symm, Function.comp_id]
    · rw [← hx, Function.comp_assoc, σ.symm_comp_self, Function.comp_id]
  · have hx' : F.topPigments x = γ' ∘ σ := (Finset.mem_filter.1 hx).2
    have htop' : (renameInto hπ F).topPigments (e.colouringEquiv N x) = γ' := by
      rw [htop, hx', Function.comp_assoc, σ.self_comp_symm, Function.comp_id]
    have hcol : Γ.IsColouring (γ' ∘ σ) := hx' ▸ F.isColouring_topPigments x
    obtain ⟨h₀, h₁⟩ := hL _ hcol
    have hγ := hΓ.isFillable _ hcol
    have hγ' : FoamBetween.IsFillable γ' :=
      hΓ'.isFillable _ (htop' ▸ SlabFoam.isColouring_topPigments _ _)
    rw [Function.comp_assoc, σ.self_comp_symm, Function.comp_id] at h₁
    have k₁ := SlabFoam.lowerWeight_eq_levelGauge_mul (L := L (γ' ∘ σ)) F x hx'
      hγ h₀.parity fun i j hij => by
        obtain ⟨a, b⟩ := F.toSlab.endsAt_startsAt_top x (i := i) (j := j)
        erw [a, b, show F.toSlab.topPigments x = γ' ∘ σ from hx']
        exact h₀.refs i j hij
    have k₂ := (renameInto hπ F).lowerWeight_eq_levelGauge_mul_openWeight
      (L := (L (γ' ∘ σ)).moved π) (e.colouringEquiv N x) (htop'.symm ▸ hγ')
      (htop'.symm ▸ h₁)
    have k₃ := e.openWeight_colouringEquiv he x (LevelData.empty N) (L (γ' ∘ σ))
    rw [LevelData.moved_empty] at k₃
    rw [htop'] at k₂
    erw [k₃] at k₂
    erw [k₂, hnum N x, k₁]
    have hne : g (γ' ∘ σ) ≠ 0 := SlabFoam.levelGauge_ne_zero hγ
    show g' γ' / g (γ' ∘ σ) * (_ * (g (γ' ∘ σ) * _)) = _ * (g' γ' * _)
    field_simp

end PlaneWeb.IsRenaming

end GlFoam
