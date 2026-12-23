/-
Colourings of a foam whose vertices are moved.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamTransfer
import Canon.Lemmas.LinkPoly.FoamEvaluation.EvaluationIso
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweepOrder

/-!
# Moved foams carry colourings

A foam that is a relabelling of one that carries colourings, with the lower web kept and the
segments of the upper web renamed, carries the colourings too, renamed likewise.

* `GlFoam.CarriesColourings.of_relabelling`: the statement.
-/

namespace GlFoam

open Triangulation FoamBetween

variable {N : ℕ} {Γ Δ Δ' : PlaneWeb} {F : FoamBetween Γ Δ} {W : FoamBetween Γ Δ'}
  {φ : (Fin Γ.numEdges → Finset (Fin N)) → Fin Δ.numEdges → Finset (Fin N)}
  {σ : Fin Δ.numEdges ≃ Fin Δ'.numEdges} {f : ℝ × ℝ → ℝ × ℝ}

/-- A relabelling that keeps the lower web reads the same pigments there. -/
theorem bottomPigments_colouringEquiv (R : F.toFoam.Relabelling W.toFoam)
    (hlow : ∀ p ∈ Γ.points, R.point (p, 0) = (p, 0)) (c : Colouring N F.toFoam) :
    W.bottomPigments (R.colouringEquiv N c) = F.bottomPigments c := by
  funext e
  obtain ⟨h₀, h₁, -⟩ := F.bottomSide_spec e
  have t₀ : tail W.vertex (R.side (F.bottomSide e)) = (Γ.head e, 0) := by
    rw [R.tail_side, h₀, hlow _ (Γ.head_mem_points e)]
  have t₁ : head W.vertex (R.side (F.bottomSide e)) = (Γ.tail e, 0) := by
    rw [R.head_side, h₁, hlow _ (Γ.tail_mem_points e)]
  obtain ⟨e', he'⟩ := (exists_bottomSide W).choose_spec.2.1 (R.side (F.bottomSide e))
    (congrArg Prod.snd t₀) (congrArg Prod.snd t₁)
  have hb : W.bottomSide e' = R.side (F.bottomSide e) := he'.symm
  obtain rfl : e' = e := Γ.eq_of_ends (by
    obtain ⟨b₀, b₁, -⟩ := W.bottomSide_spec e'
    rw [hb] at b₀ b₁
    rw [(Prod.mk.inj (b₀.symm.trans t₀)).1, (Prod.mk.inj (b₁.symm.trans t₁)).1])
  show (R.colouringEquiv N c).pigments (W.bottomSide e').1 = c.pigments _
  rw [hb, R.side_fst, R.pigments_colouringEquiv]

/-- A relabelling that renames the segments of the upper web reads the same pigments there. -/
theorem topPigments_colouringEquiv (R : F.toFoam.Relabelling W.toFoam)
    (hup : ∀ p ∈ Δ.points, R.point (p, 1) = (f p, 1))
    (ht : ∀ e, Δ'.tail (σ e) = f (Δ.tail e)) (hh : ∀ e, Δ'.head (σ e) = f (Δ.head e))
    (c : Colouring N F.toFoam) :
    W.topPigments (R.colouringEquiv N c) = F.topPigments c ∘ σ.symm := by
  funext e₁
  obtain ⟨e, rfl⟩ := σ.surjective e₁
  obtain ⟨h₀, h₁, -⟩ := F.topSide_spec e
  have t₀ : tail W.vertex (R.side (F.topSide e)) = (Δ'.tail (σ e), 1) := by
    rw [R.tail_side, h₀, hup _ (Δ.tail_mem_points e), ht]
  have t₁ : head W.vertex (R.side (F.topSide e)) = (Δ'.head (σ e), 1) := by
    rw [R.head_side, h₁, hup _ (Δ.head_mem_points e), hh]
  obtain ⟨e', he'⟩ := W.exists_topSide.choose_spec.2.1 (R.side (F.topSide e))
    (congrArg Prod.snd t₀) (congrArg Prod.snd t₁)
  have hb : W.topSide e' = R.side (F.topSide e) := he'.symm
  obtain rfl : e' = σ e := Δ'.eq_of_ends (by
    obtain ⟨b₀, b₁, -⟩ := W.topSide_spec e'
    rw [hb] at b₀ b₁
    rw [(Prod.mk.inj (b₀.symm.trans t₀)).1, (Prod.mk.inj (b₁.symm.trans t₁)).1])
  show (R.colouringEquiv N c).pigments (W.topSide _).1 = F.topPigments c (σ.symm (σ e))
  rw [hb, R.side_fst, R.pigments_colouringEquiv, Equiv.symm_apply_apply]
  rfl

/-- **Moved foams carry colourings.** -/
theorem CarriesColourings.of_relabelling (hF : CarriesColourings F φ)
    (R : F.toFoam.Relabelling W.toFoam) (hlow : ∀ p ∈ Γ.points, R.point (p, 0) = (p, 0))
    (hup : ∀ p ∈ Δ.points, R.point (p, 1) = (f p, 1))
    (ht : ∀ e, Δ'.tail (σ e) = f (Δ.tail e)) (hh : ∀ e, Δ'.head (σ e) = f (Δ.head e))
    (hdec : ∀ x, W.decoration x = 1) :
    CarriesColourings W fun γ => φ γ ∘ σ.symm where
  top_eq c := by
    obtain ⟨c, rfl⟩ := (R.colouringEquiv N).surjective c
    rw [topPigments_colouringEquiv R hup ht hh, bottomPigments_colouringEquiv R hlow, hF.top_eq]
  eq_of_bottom c c' e := by
    obtain ⟨c, rfl⟩ := (R.colouringEquiv N).surjective c
    obtain ⟨c', rfl⟩ := (R.colouringEquiv N).surjective c'
    rw [bottomPigments_colouringEquiv R hlow, bottomPigments_colouringEquiv R hlow] at e
    rw [hF.eq_of_bottom c c' e]
  exists_bottom γ hγ := by
    obtain ⟨c, hc⟩ := hF.exists_bottom γ hγ
    exact ⟨R.colouringEquiv N c, (bottomPigments_colouringEquiv R hlow c).trans hc⟩
  eulerChar_eq_zero c i j := by
    obtain ⟨c, rfl⟩ := (R.colouringEquiv N).surjective c
    rw [R.bichrome_colouringEquiv, R.eulerChar_map, hF.eulerChar_eq_zero]
  decoration_eq_one := hdec

end GlFoam
