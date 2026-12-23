import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# CoCartesian edges over invertible edges

For an inner fibration over a quasicategory, a coCartesian edge whose image is invertible is
invertible: an inverse of the image lifts to a coCartesian left inverse.

## Main results

* `InfinityCat.IsCoCartesianEdge.isInvertibleEdge_of_base`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A coCartesian edge over an edge with a left inverse has a coCartesian left inverse over that
left inverse. -/
theorem IsCoCartesianEdge.exists_inverse_over [Quasicategory S] (hp : InnerFibration p)
    {x y : X _⦋0⦌} (e : Edge x y) (he : IsCoCartesianEdge p e.edge) (τ : S _⦋2⦌)
    (h₂ : S.δ 2 τ = p.app _ e.edge) (h₁ : S.δ 1 τ = S.σ 0 (p.app _ x)) :
    ∃ g : Edge y x, Nonempty (Edge.CompStruct e g (Edge.id x)) ∧
      p.app _ g.edge = S.δ 0 τ ∧ IsCoCartesianEdge p g.edge := by
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex (X.σ 0 x)
    ((δ_comp_σ_succ_apply 0 x).trans e.src_eq.symm) τ h₂
    (h₁.trans (σ_naturality_apply p 0 x).symm)
  let g : Edge y x := Edge.mk (X.δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      ((congrArg (X.δ 0) hσ₂).trans e.tgt_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
      ((congrArg (X.δ 0) hσ₁).trans (δ_comp_σ_self_apply 0 x)))
  refine ⟨g, ⟨Edge.CompStruct.mk σ hσ₂ rfl hσ₁⟩, ?_, ?_⟩
  · change p.app _ (X.δ 0 σ) = _
    rw [δ_naturality_apply, hσ]
  · exact IsCoCartesianEdge.second_of_triangle hp σ (by rw [hσ₂]; exact he)
      (by rw [hσ₁]; exact isCoCartesianEdge_σ hp x)

/-- A coCartesian edge over an invertible edge is invertible. -/
theorem IsCoCartesianEdge.isInvertibleEdge_of_base [Quasicategory S] (hp : InnerFibration p)
    {x y : X _⦋0⦌} (e : Edge x y) (he : IsCoCartesianEdge p e.edge)
    (hb : S.IsInvertibleEdge (p.app _ e.edge)) : X.IsInvertibleEdge e.edge := by
  have := hp
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨I₀⟩ := hb
  let I : (e.map p).InvStruct := I₀.ofEq rfl
  obtain ⟨g, ⟨sg⟩, hg, hgco⟩ :=
    he.exists_inverse_over hp e I.homInvId.simplex I.homInvId.d₂ I.homInvId.d₁
  obtain ⟨f, ⟨sf⟩, -, -⟩ := hgco.exists_inverse_over hp g I.invHomId.simplex
    (I.invHomId.d₂.trans (I.homInvId.d₀.symm.trans hg.symm)) I.invHomId.d₁
  obtain ⟨J⟩ := SSet.isInvertibleEdge_of_left_right g sf sg
  rw [SSet.isInvertibleEdge_iff_isIso_homMk]
  have hgiso := SSet.isIso_homMk_of_invStruct (e := g) (J.ofEq rfl)
  have h := (Truncated.HomotopyCategory.homMk_comp_homMk sg.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  rw [IsIso.eq_inv_of_inv_hom_id h]
  infer_instance

end InfinityCat
