import Canon.Lemmas.InfinityCat.FreeSections.Reflection
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Homotopies over the base of a left fibration

The components of a homotopy over the base of a left fibration are invertible.  So two homotopies
out of one functor give an isomorphism of their ends over the base.

## Main results

* `InfinityCat.exists_iso_of_homotopies`: the isomorphism, with its components.
* `InfinityCat.exists_edge_over_of_edges`: edges with equal images, compared over a point.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo homotopyHo)

noncomputable section

namespace InfinityCat

section

variable {K D A : SSet.{w}} [Quasicategory D] [Quasicategory A] {p : D ⟶ A} (hp : leftFibrations p)

include hp in
/-- An edge of a left fibration over a degenerate edge is invertible, over an identity. -/
theorem isIso_homMk_of_map_degenerate {a b : D _⦋0⦌} (e : Edge a b) {r : A _⦋0⦌}
    (h : p.app _ e.edge = A.σ 0 r) : IsIso (HomotopyCategory.homMk e.toTruncated) ∧
      ∃ h, (mapHo p).map (HomotopyCategory.homMk e.toTruncated) = eqToHom h := by
  have ha : p.app _ a = r := by
    rw [← e.src_eq, δ_naturality_apply, h]
    exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) r
  have hb : p.app _ b = r := by
    rw [← e.tgt_eq, δ_naturality_apply, h]
    exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) r
  have he := FreeSections.homMk_eq_eqToHom_of_degenerate (ha.trans hb.symm) (e.map p)
    (h.trans (congrArg (A.σ 0) ha.symm))
  refine ⟨(isInvertibleEdge_iff_isIso_homMk e).1 (hp.isInvertibleEdge_of_map
    ((isInvertibleEdge_iff_isIso_homMk (e.map p)).2 (he ▸ inferInstance))),
    congrArg HomotopyCategory.mk (ha.trans hb.symm), ?_⟩
  exact (Truncated.mapHomotopyCategory_homMk _ _).trans he

variable {F G : K ⟶ D} {H : K ⊗ Δ[1] ⟶ D} (H₀ : ι₀ ≫ H = F) (H₁ : ι₁ ≫ H = G)
  (hH : H ≫ p = fst _ _ ≫ F ≫ p)

include hH

omit [Quasicategory D] [Quasicategory A] in
/-- The components of a homotopy over the base lie over degenerate edges. -/
theorem app_component_edge (x : K _⦋0⦌) :
    p.app _ (MapEdge.component H H₀ H₁ x).edge = A.σ 0 ((F ≫ p).app _ x) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  rw [Category.assoc, hH, lift_fst_assoc, const_comp]
  exact SSet.yonedaEquiv_const_one _

include hp in
/-- The transformation of a homotopy over the base of a left fibration is invertible. -/
theorem isIso_homotopyHo : IsIso (homotopyHo H H₀ H₁) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun y => ?_
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective y
  exact (isIso_homMk_of_map_degenerate hp _ (app_component_edge H₀ H₁ hH x)).1

end

/-- **Two homotopies over the base out of one functor** to a left fibration give an isomorphism of
their ends over the base. -/
theorem exists_iso_of_homotopies {C : Type u} [Category.{v} C] {D A : SSet.{max u v}}
    [Quasicategory D] [Quasicategory A] {p : D ⟶ A} (hp : leftFibrations p)
    {F G G' : nerve C ⟶ D} {H H' : nerve C ⊗ Δ[1] ⟶ D}
    (H₀ : ι₀ ≫ H = F) (H₁ : ι₁ ≫ H = G) (hH : H ≫ p = fst _ _ ≫ F ≫ p)
    (H₀' : ι₀ ≫ H' = F) (H₁' : ι₁ ≫ H' = G') (hH' : H' ≫ p = fst _ _ ≫ F ≫ p) :
    ∃ θ : nerveToHo ⋙ mapHo G ≅ nerveToHo ⋙ mapHo G',
      (∀ c, ∃ h, (mapHo p).map (θ.hom.app c) = eqToHom h) ∧
      ∀ c, HomotopyCategory.homMk (MapEdge.component H H₀ H₁ (nerveEquiv.symm c)).toTruncated ≫
        θ.hom.app c = HomotopyCategory.homMk
          (MapEdge.component H' H₀' H₁' (nerveEquiv.symm c)).toTruncated := by
  have := isIso_homotopyHo hp H₀ H₁ hH
  have := isIso_homotopyHo hp H₀' H₁' hH'
  let α := asIso (homotopyHo H H₀ H₁)
  let β := asIso (homotopyHo H' H₀' H₁')
  let θ := Functor.isoWhiskerLeft nerveToHo (α.symm ≪≫ β)
  have hα : ∀ c, HomotopyCategory.homMk
      (MapEdge.component H H₀ H₁ (nerveEquiv.symm c)).toTruncated ≫ θ.hom.app c =
        HomotopyCategory.homMk (MapEdge.component H' H₀' H₁' (nerveEquiv.symm c)).toTruncated :=
    fun c => α.hom_inv_id_app_assoc (nerveToHo.obj c) (β.hom.app (nerveToHo.obj c))
  refine ⟨θ, fun c => ?_, hα⟩
  obtain ⟨-, h₁, e₁⟩ := isIso_homMk_of_map_degenerate hp _
    (app_component_edge H₀ H₁ hH (nerveEquiv.symm c))
  obtain ⟨-, h₂, e₂⟩ := isIso_homMk_of_map_degenerate hp _
    (app_component_edge H₀' H₁' hH' (nerveEquiv.symm c))
  have h := (Functor.map_comp _ _ _).symm.trans ((congrArg (mapHo p).map (hα c)).trans e₂)
  exact ⟨h₁.symm.trans h₂, ((eqToHom_comp_iff _ _ _).1 ((congrArg (· ≫ _) e₁).symm.trans h)).trans
    (eqToHom_trans _ _)⟩

/-- **Edges with equal images.**  Given edges `m` and `δ` over one edge of the base and an edge `κ`
over a point to the end of `m`, there is an edge over the point to the end of `δ` such that a
morphism that carries it to `κ` carries `δ` to `m`. -/
theorem exists_edge_over_of_edges {D A : SSet.{w}} [Quasicategory D] [Quasicategory A]
    {p : D ⟶ A} (hp : leftFibrations p) {a b c y : D _⦋0⦌} (κ : Edge a b) {r : A _⦋0⦌}
    (hκ : p.app _ κ.edge = A.σ 0 r) (m : Edge y b) (δ : Edge y c)
    (h : p.app _ δ.edge = p.app _ m.edge) :
    ∃ ε : Edge a c, p.app _ ε.edge = A.σ 0 r ∧
      ∀ t : HomotopyCategory.mk (V := (truncation 2).obj D) c ⟶ HomotopyCategory.mk b,
        HomotopyCategory.homMk ε.toTruncated ≫ t = HomotopyCategory.homMk κ.toTruncated →
        HomotopyCategory.homMk δ.toTruncated ≫ t = HomotopyCategory.homMk m.toTruncated := by
  have := hp.innerFibration
  have hb : p.app _ b = r := by
    rw [← κ.tgt_eq, δ_naturality_apply, hκ]
    exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) r
  have := (isIso_homMk_of_map_degenerate hp κ hκ).1
  obtain ⟨τ, t₂, t₁, ht⟩ := hp.exists_triangle m.edge δ.edge (A.σ 1 (p.app _ m.edge))
    (m.src_eq.trans δ.src_eq.symm) (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
    ((SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans h.symm)
  let γ : Edge b c := Edge.mk (D.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (D.δ 0) t₂).trans m.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (D.δ 0) t₁).trans δ.tgt_eq))
  have hγ : p.app _ γ.edge = A.σ 0 r := by
    refine (δ_naturality_apply p 0 τ).trans ((congrArg (A.δ 0) ht).trans ?_)
    refine (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans ?_
    rw [← δ_naturality_apply, m.tgt_eq, hb]
  obtain ⟨σ, s₂, s₀, hσ⟩ := exists_triangle_over p κ.edge γ.edge
    (κ.tgt_eq.trans γ.src_eq.symm) (A.σ 0 (A.σ 0 r))
    ((SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      ((congrArg (A.σ 0) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) r)).trans hκ.symm))
    ((SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) _).trans hγ.symm)
  let ε : Edge a c := Edge.mk (D.δ 1 σ)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm.trans
      ((congrArg (D.δ 1) s₂).trans κ.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).trans
      ((congrArg (D.δ 0) s₀).trans γ.tgt_eq))
  have h₁ := (TwoCells.nonempty_compStruct_iff m γ δ).1 ⟨Edge.CompStruct.mk τ t₂ rfl t₁⟩
  have h₂ := (TwoCells.nonempty_compStruct_iff κ γ ε).1 ⟨Edge.CompStruct.mk σ s₂ s₀ rfl⟩
  refine ⟨ε, (δ_naturality_apply p 1 σ).trans ((congrArg (A.δ 1) hσ).trans
    (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) _)), fun t ht => ?_⟩
  have h₃ : HomotopyCategory.homMk γ.toTruncated ≫ t = 𝟙 _ := by
    rw [← cancel_epi (HomotopyCategory.homMk κ.toTruncated), ← Category.assoc, h₂, ht,
      Category.comp_id]
  rw [← h₁, Category.assoc, h₃, Category.comp_id]

end InfinityCat

end
