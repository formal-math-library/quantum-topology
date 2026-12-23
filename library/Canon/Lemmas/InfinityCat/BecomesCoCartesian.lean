import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransport
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Edges that become coCartesian along an edge of the base

An edge becomes coCartesian along an edge `φ` of the base if it is coCartesian when followed by a
coCartesian edge over `φ`, that is, when transport along `φ` makes it coCartesian.

## Main definitions and results

* `InfinityCat.BecomesCoCartesian`
* `InfinityCat.BecomesCoCartesian.atEnd_one`: transport along a coCartesian homotopy.
* `InfinityCat.BecomesCoCartesian.second_of_triangle`: cancellation.
* `InfinityCat.BecomesCoCartesian.long_of_triangle`: composition.
* `InfinityCat.BecomesCoCartesian.of_areNaturallyEquivalentOver`: invariance.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

/-- An edge becomes coCartesian along an edge `φ` of the base if it is coCartesian when followed
by a coCartesian edge over `φ`. -/
def BecomesCoCartesian {X S : SSet.{w}} (p : X ⟶ S) (e : X _⦋1⦌) (φ : S _⦋1⦌) : Prop :=
  ∀ σ : X _⦋2⦌, X.δ 2 σ = e → p.app _ (X.δ 0 σ) = φ → IsCoCartesianEdge p (X.δ 0 σ) →
    IsCoCartesianEdge p (X.δ 1 σ)

/-- The two triangles of the square that a homotopy spans at an edge. -/
theorem exists_homotopy_triangles {K X : SSet.{w}} (l : Δ[1] ⊗ K ⟶ X) (e : K _⦋1⦌) :
    ∃ σ τ : X _⦋2⦌, X.δ 2 σ = (atEnd 0 l).app _ e ∧ X.δ 0 σ = component l (K.δ 0 e) ∧
      X.δ 2 τ = component l (K.δ 1 e) ∧ X.δ 0 τ = (atEnd 1 l).app _ e ∧ X.δ 1 σ = X.δ 1 τ := by
  let s : (Δ[1] : SSet.{w}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hδ : ∀ (j : Fin 3) (a : (Δ[1] : SSet.{w}) _⦋2⦌) (b : K _⦋2⦌),
      X.δ j (l.app _ (a, b)) = l.app _ ((Δ[1] : SSet.{w}).δ j a, K.δ j b) := fun j a b ↦
    (δ_naturality_apply l j ((a, b) : (Δ[1] ⊗ K : SSet.{w}) _⦋2⦌)).symm
  have hc : ∀ k : K _⦋0⦌, component l k = l.app _ (s, K.σ 0 k) := fun k ↦
    congrArg (l.app _) (Prod.ext rfl
      (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ ↦ K.map r.op k) (Subsingleton.elim _ _)))
  refine ⟨l.app _ ((Δ[1] : SSet.{w}).σ 0 s, K.σ 1 e), l.app _ ((Δ[1] : SSet.{w}).σ 1 s, K.σ 0 e),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (hδ 2 _ _).trans (congrArg (l.app _) (Prod.ext ?_ (δ_comp_σ_succ_apply (i := 1) e)))
    exact SSet.stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · rw [hδ, hc]
    refine congrArg (l.app _) (Prod.ext ?_ (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e))
    exact SSet.stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · rw [hδ, hc]
    refine congrArg (l.app _) (Prod.ext ?_
      (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e))
    exact SSet.stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · refine (hδ 0 _ _).trans (congrArg (l.app _) (Prod.ext ?_ (δ_comp_σ_self_apply (i := 0) e)))
    exact SSet.stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · rw [hδ, hδ]
    refine congrArg (l.app _) (Prod.ext ?_
      ((δ_comp_σ_self_apply (i := 1) e).trans (δ_comp_σ_succ_apply (i := 0) e).symm))
    exact SSet.stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl

variable {X S : SSet.{w}} {p : X ⟶ S} [Quasicategory S]

/-- A coCartesian edge stays coCartesian along every edge of the base. -/
theorem IsCoCartesianEdge.becomesCoCartesian [InnerFibration p] {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) (φ : S _⦋1⦌) : BecomesCoCartesian p e φ :=
  fun σ h₂ _ h₀ ↦ IsCoCartesianEdge.long_of_triangle inferInstance σ (h₂ ▸ he) h₀

/-- The edges at the end of a coCartesian homotopy are coCartesian when those at its start become
coCartesian along it. -/
theorem BecomesCoCartesian.atEnd_one [InnerFibration p] {K : SSet.{w}}
    {l : Δ[1] ⊗ K ⟶ X} (hl : ∀ k, IsCoCartesianEdge p (component l k)) {e : K _⦋1⦌}
    (h : BecomesCoCartesian p ((atEnd 0 l).app _ e) (p.app _ (component l (K.δ 0 e)))) :
    IsCoCartesianEdge p ((atEnd 1 l).app _ e) := by
  obtain ⟨σ, τ, hσ₂, hσ₀, hτ₂, hτ₀, h₁⟩ := exists_homotopy_triangles l e
  rw [← hτ₀]
  refine IsCoCartesianEdge.second_of_triangle inferInstance τ (hτ₂ ▸ hl _) (h₁ ▸ h σ hσ₂ ?_ ?_)
  · rw [hσ₀]
  · rw [hσ₀]
    exact hl _

/-- Reassociation of two triangles of a quasicategory, the second one on the last edge of the
first. -/
theorem exists_reassociated_triangles {X : SSet.{w}} [Quasicategory X] (σ ρ : X _⦋2⦌)
    (h : X.δ 1 ρ = X.δ 0 σ) :
    ∃ σ' τ : X _⦋2⦌, X.δ 2 σ' = X.δ 2 σ ∧ X.δ 0 σ' = X.δ 2 ρ ∧
      X.δ 2 τ = X.δ 1 σ' ∧ X.δ 0 τ = X.δ 0 ρ ∧ X.δ 1 τ = X.δ 1 σ := by
  obtain ⟨d, ⟨σ'⟩⟩ := exists_compStruct (Edge.mk' (X.δ 2 σ)) ((Edge.mk' (X.δ 2 ρ)).ofEq
    (((δ_comp_δ_self_apply (i := (1 : Fin 2)) ρ).symm.trans (congrArg (X.δ 1) h)).trans
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm) rfl)
  obtain ⟨Z, hZ₀, hZ₂, hZ₃⟩ := exists_tetrahedron₁ ρ σ σ'.simplex σ'.d₀.symm h σ'.d₂.symm
  exact ⟨σ'.simplex, X.δ 1 Z, σ'.d₂, σ'.d₀,
    (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) Z).symm.trans (congrArg (X.δ 1) hZ₃),
    (δ_comp_δ_self_apply (i := (0 : Fin 3)) Z).symm.trans (congrArg (X.δ 0) hZ₀),
    (δ_comp_δ_self_apply (i := (1 : Fin 3)) Z).trans (congrArg (X.δ 1) hZ₂)⟩

/-- **Cancellation.**  The last edge of a triangle is coCartesian if the long edge is and the first
one becomes coCartesian along the last one. -/
theorem BecomesCoCartesian.second_of_triangle (hp : IsCoCartesianFibration p) (t : X _⦋2⦌)
    (h : BecomesCoCartesian p (X.δ 2 t) (p.app _ (X.δ 0 t))) (h₁ : IsCoCartesianEdge p (X.δ 1 t)) :
    IsCoCartesianEdge p (X.δ 0 t) := by
  have := hp.1
  have := quasicategory_of_innerFibration p
  obtain ⟨c, hc₁, hcp, hc⟩ := hp.2 (X.δ 1 (X.δ 0 t)) (p.app _ (X.δ 0 t))
    (δ_naturality_apply p 1 _).symm
  obtain ⟨ρ, hρ₂, hρ₁, -⟩ := hc.exists_two_simplex (X.δ 0 t) hc₁.symm (S.σ 1 (p.app _ (X.δ 0 t)))
    ((δ_comp_σ_succ_apply 1 _).trans hcp.symm) (δ_comp_σ_self_apply 1 _)
  obtain ⟨σ, τ, hσ₂, hσ₀, hτ₂, hτ₀, hτ₁⟩ := exists_reassociated_triangles t ρ hρ₁
  rw [hρ₂] at hσ₀
  rw [← hρ₁]
  refine IsCoCartesianEdge.long_of_triangle hp.1 ρ (hρ₂ ▸ hc) (hτ₀ ▸
    IsCoCartesianEdge.second_of_triangle hp.1 τ (hτ₂ ▸ h σ hσ₂ ?_ ?_) (hτ₁ ▸ h₁))
  · rw [hσ₀, hcp]
  · rw [hσ₀]
    exact hc

/-- An edge that becomes coCartesian along the first edge of a triangle of the base becomes
coCartesian along the long one. -/
theorem BecomesCoCartesian.long_of_triangle (hp : IsCoCartesianFibration p) {e : X _⦋1⦌}
    (t : S _⦋2⦌) (h : BecomesCoCartesian p e (S.δ 2 t)) : BecomesCoCartesian p e (S.δ 1 t) := by
  intro σ hσ₂ hσt hσ₀
  have := hp.1
  have := quasicategory_of_innerFibration p
  obtain ⟨c, hc₁, hcp, hc⟩ := hp.2 (X.δ 1 (X.δ 0 σ)) (S.δ 2 t) (by
    rw [δ_naturality_apply, hσt]
    exact (δ_comp_δ_self_apply (i := (1 : Fin 2)) t).symm)
  obtain ⟨ρ, hρ₂, hρ₁, -⟩ := hc.exists_two_simplex (X.δ 0 σ) hc₁.symm t hcp.symm hσt.symm
  obtain ⟨σ', τ, hσ'₂, hσ'₀, hτ₂, hτ₀, hτ₁⟩ := exists_reassociated_triangles σ ρ hρ₁
  rw [hρ₂] at hσ'₀
  have hρ₀ := IsCoCartesianEdge.second_of_triangle hp.1 ρ (hρ₂ ▸ hc) (hρ₁ ▸ hσ₀)
  rw [← hτ₁]
  refine IsCoCartesianEdge.long_of_triangle hp.1 τ (hτ₂ ▸ h σ' (hσ'₂.trans hσ₂) ?_ ?_) (hτ₀ ▸ hρ₀)
  · rw [hσ'₀, hcp]
  · rw [hσ'₀]
    exact hc

/-- **Invariance** under natural equivalence over the base. -/
theorem BecomesCoCartesian.of_areNaturallyEquivalentOver (hp : IsCoCartesianFibration p)
    {K : SSet.{w}} {f g : K ⟶ X} (h : AreNaturallyEquivalentOver p f g) {e : K _⦋1⦌} {φ : S _⦋1⦌}
    (hg : BecomesCoCartesian p (g.app _ e) φ) : BecomesCoCartesian p (f.app _ e) φ := by
  intro σ hσ₂ hσφ hσ₀
  have := hp.1
  have := quasicategory_of_innerFibration p
  obtain ⟨H, H₀, H₁, Hp, Hi⟩ := h.exists_invertibleTransformation
  let i : (Δ[1] : SSet.{w}) ⟶ Δ[2] := stdSimplex.δ 2
  let a := SSet.yonedaEquiv.symm σ
  let A := Subcomplex.range i
  let s : (A : SSet.{w}) ⟶ K := inv (Subcomplex.toRange i) ≫ SSet.yonedaEquiv.symm e
  have hi : i ≫ a = SSet.yonedaEquiv.symm e ≫ f := by
    rw [yonedaEquiv_symm_comp, ← hσ₂]
    exact δ_comp_yonedaEquiv_symm _ _
  have hs : s ≫ f = A.ι ≫ a := by
    rw [← cancel_epi (Subcomplex.toRange i)]
    simp only [s, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← hi]
    rfl
  obtain ⟨G, hG, hG₀, hGp, hGc⟩ := exists_coCartesian_homotopy_extension (p := p) A (s ▷ Δ[1] ≫ H) a
    (fst _ _ ≫ a ≫ p) (by rw [ι₀_comp_assoc, H₀, hs])
    (by rw [Category.assoc, Hp, whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc s,
      hs, Category.assoc]) (ι₀_fst_assoc _ _).symm
    (fun k ↦ by
      rw [lift_whiskerRight_assoc, const_comp]
      exact isCoCartesianEdge_of_isInvertibleEdge hp.1 _ ((isInvertibleEdge_iff_edge _).1 (Hi _)))
    fun b _ ↦ ⟨X.σ 0 (a.app _ b), δ_comp_σ_succ_apply 0 _,
      (σ_naturality_apply p 0 _).trans (component_fst_comp (a ≫ p) b).symm,
      isCoCartesianEdge_of_invStruct p ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
  let t : (Δ[2] : SSet.{w}) _⦋2⦌ := SSet.yonedaEquiv (𝟙 _)
  have ha (j : Fin 3) : a.app _ ((Δ[2] : SSet.{w}).δ j t) = X.δ j σ :=
    (δ_naturality_apply a j t).trans (congrArg (X.δ j) (yonedaEquiv_symm_app_id σ))
  have ht₂ : (ι₁ ≫ G).app _ ((Δ[2] : SSet.{w}).δ 2 t) = g.app _ e := by
    have h₁ : i ≫ ι₁ ≫ G = SSet.yonedaEquiv.symm e ≫ g := by
      have e₁ : i ≫ ι₁ ≫ G = Subcomplex.toRange i ≫ ι₁ ≫ A.ι ▷ Δ[1] ≫ G := rfl
      rw [e₁, hG, ι₁_comp_assoc, H₁]
      simp only [s, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [δ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp,
      ← stdSimplex.yonedaEquiv_δ_comp]
    exact (congrArg SSet.yonedaEquiv (h₁.trans (yonedaEquiv_symm_comp _ _))).trans
      (Equiv.apply_symm_apply _ _)
  have key := hg ((ι₁ ≫ G).app _ t) ((δ_naturality_apply _ 2 t).symm.trans ht₂) (by
    rw [← δ_naturality_apply, ← NatTrans.comp_app_apply, Category.assoc, hGp, ι₁_fst_assoc,
      NatTrans.comp_app_apply, ha]
    exact hσφ) (by
    rw [← δ_naturality_apply]
    exact isCoCartesianEdge_app_end hp.1 G _ (by rw [hG₀, ha]; exact hσ₀) hGc)
  rw [← ha, ← hG₀, Straightening.isCoCartesianEdge_iff_of_verticalHomotopy hp G _ hGp hGc,
    δ_naturality_apply]
  exact key

end InfinityCat
