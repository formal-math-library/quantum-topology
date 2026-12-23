import Canon.InfinityCat.ExchangeMap
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianTargets
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Edges that a transport inverts

If an associated functor inverts an edge of a fibre, every composite of the edge with a
coCartesian edge over the arrow is coCartesian.

* `InfinityCat.IsAssociatedFunctor.isCoCartesianEdge_of_compStruct`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat.LocalizationExistence (pairEdge homMk_square isInvertibleEdge_app)

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

open Truncated.HomotopyCategory in
/-- A composite of an inverted edge and a coCartesian edge over the arrow is coCartesian. -/
theorem IsAssociatedFunctor.isCoCartesianEdge_of_compStruct [Quasicategory S]
    (hp : IsCoCartesianFibration p) {s t : S _⦋0⦌} {f : SSet.Edge s t}
    {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    {x y : (fibre p s : SSet.{u}) _⦋0⦌} (L : SSet.Edge x y)
    (hL : (fibre p t : SSet.{u}).IsInvertibleEdge (L.map F).edge)
    {a b c : X _⦋0⦌} {l : SSet.Edge a b} {e : SSet.Edge b c} {g : SSet.Edge a c}
    (hl : l.edge = L.edge.1) (he : IsCoCartesianEdge p e.edge) (pe : p.app _ e.edge = f.edge)
    (hg : Nonempty (SSet.Edge.CompStruct l e g)) : IsCoCartesianEdge p g.edge := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨h, ⟨hhp, hc⟩, h₀, h₁⟩ := hF
  let A : SSet.{u} := fibre p s
  let q : SSet.Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) := SSet.Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
  let L₀ := (pairEdge L (SSet.Edge.id (stdSimplex.obj₀Equiv.symm 0))).map h
  let L₁ := (pairEdge L (SSet.Edge.id (stdSimplex.obj₀Equiv.symm 1))).map h
  let side := fun z : A _⦋0⦌ => (pairEdge (SSet.Edge.id z) q).map h
  have end₀ : L₀.edge = L.edge.1 := by
    refine Eq.trans ?_ (congrArg (fun φ : A ⟶ X => φ.app _ L.edge) h₀)
    exact congrArg (h.app _) (Prod.ext rfl (const_app_one (K := Δ[1]) _ L.edge).symm)
  have end₁ : L₁.edge = (F.app _ L.edge).1 := by
    refine Eq.trans ?_ (congrArg (fun φ : A ⟶ X => φ.app _ L.edge) h₁)
    exact congrArg (h.app _) (Prod.ext rfl (const_app_one (K := Δ[1]) _ L.edge).symm)
  have hside : ∀ z : A _⦋0⦌, IsCoCartesianEdge p (side z).edge ∧
      p.app _ (side z).edge = f.edge := fun z => by
    refine ⟨?_, ?_⟩
    · have := hc z
      rwa [component_eq_app_σ] at this
    · refine (congrArg (fun φ : A ⊗ Δ[1] ⟶ S => φ.app _ (pairEdge (SSet.Edge.id z) q).edge)
        hhp).trans ?_
      exact (SSet.yonedaEquiv_comp (𝟙 Δ[1]) (SSet.yonedaEquiv.symm f.edge)).symm.trans
        (by rw [Category.id_comp, Equiv.apply_symm_apply])
  obtain rfl : h.app _ (x, stdSimplex.obj₀Equiv.symm 0) = a :=
    L₀.src_eq.symm.trans ((congrArg _ (end₀.trans hl.symm)).trans l.src_eq)
  obtain rfl : h.app _ (y, stdSimplex.obj₀Equiv.symm 0) = b :=
    L₀.tgt_eq.symm.trans ((congrArg _ (end₀.trans hl.symm)).trans l.tgt_eq)
  obtain rfl : l = L₀ := SSet.Edge.ext (hl.trans end₀.symm)
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := (hside y).1.exists_two_simplex e.edge
    (e.src_eq.trans (side y).src_eq.symm) (S.σ 1 (p.app _ (side y).edge))
    (S.δ_comp_σ_succ_apply (1 : Fin 2) _)
    ((S.δ_comp_σ_self_apply (1 : Fin 2) _).trans ((hside y).2.trans pe.symm))
  have hk₁ : X.δ 1 (X.δ 0 σ) = h.app _ (y, stdSimplex.obj₀Equiv.symm 1) :=
    ((X.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      (congrArg (X.δ 0) hσ₂)).trans (side y).tgt_eq
  have hk₀ : X.δ 0 (X.δ 0 σ) = c :=
    ((X.δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans (congrArg (X.δ 0) hσ₁)).trans e.tgt_eq
  let k := SSet.Edge.mk (X.δ 0 σ) hk₁ hk₀
  have hk : IsCoCartesianEdge p k.edge :=
    IsCoCartesianEdge.second_of_triangle hp.1 σ (hσ₂.symm ▸ (hside y).1) (hσ₁.symm ▸ he)
  have hske : homMk (side y).toTruncated ≫ homMk k.toTruncated = homMk e.toTruncated :=
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk σ hσ₂ rfl hσ₁⟩
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (homMk (side x).toTruncated ≫ homMk L₁.toTruncated)
  have hdc : IsCoCartesianEdge p d.edge := by
    obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff (side x) L₁ d).2 hd.symm
    have := IsCoCartesianEdge.long_of_triangle hp.1 τ.simplex (τ.d₂.symm ▸ (hside x).1)
      (τ.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp.1 L₁
        (end₁.symm ▸ isInvertibleEdge_app (fibre p t).ι hL))
    rwa [τ.d₁] at this
  obtain ⟨υ⟩ := (TwoCells.nonempty_compStruct_iff d k g).2 (by
    rw [hd, ← homMk_square h L q, Category.assoc, hske]
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1 hg)
  have := IsCoCartesianEdge.long_of_triangle hp.1 υ.simplex (υ.d₂.symm ▸ hdc) (υ.d₀.symm ▸ hk)
  rwa [υ.d₁] at this

end InfinityCat
