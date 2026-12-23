import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Comparison with a Cartesian transformation

Let `h` be a transformation over an edge `f : s ⟶ t` from `G` to the inclusion of the fibre over
`t` with Cartesian components.  A family of arrows over `f` factors through `h` by a family of
arrows of the fibre over `s`, and an arrow is Cartesian exactly when its factor is invertible
(Lurie, *Higher topos theory*, Proposition 2.4.1.7 and Remark 2.4.1.4).

## Main results

* `InfinityCat.exists_cartesian_comparison`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {R S K : SSet.{u}} {p : R ⟶ S} [InnerFibration p]

/-- The side opposite to the last vertex of the first degeneracy is constant. -/
theorem edge_δ_two_σ_zero : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ _) =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.yonedaEquiv.injective
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  exact (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((2 : Fin 3).succAbove r) = 0) l

/-- **The comparison with a Cartesian transformation.** -/
theorem exists_cartesian_comparison [Quasicategory S] {s t : S _⦋0⦌} (f : Edge s t)
    (G : (fibre p t : SSet.{u}) ⟶ fibre p s) (h : (fibre p t : SSet.{u}) ⊗ Δ[1] ⟶ R)
    (hp : h ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (h₀ : ι₀ ≫ h = G ≫ (fibre p s).ι) (h₁ : ι₁ ≫ h = (fibre p t).ι)
    (hh : ∀ d, SSet.IsCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ h)))
    (c : K ⊗ Δ[1] ⟶ R) (hc : c ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (a : K ⟶ fibre p t) (hc₁ : ι₁ ≫ c = a ≫ (fibre p t).ι)
    (b₀ : K ⟶ fibre p s) (hc₀ : ι₀ ≫ c = b₀ ≫ (fibre p s).ι) :
    ∃ η : K ⊗ Δ[1] ⟶ fibre p s, ι₀ ≫ η = b₀ ∧ ι₁ ≫ η = a ≫ G ∧
      ∀ k, (IsInvertibleEdge
          (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ η))) ↔
        SSet.IsCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c))) := by
  have : InnerFibration (opFunctor.map p) := SSet.JoyalHorn.innerFibration_op
  have : Quasicategory R := quasicategory_of_innerFibration p
  have := quasicategory_fibre p s
  let e := SSet.yonedaEquiv.symm f.edge
  have hb : a ▷ Δ[1] ≫ h ≫ p = snd _ _ ≫ e := by rw [hp, whiskerRight_snd_assoc]
  have hbk : ∀ k, lift (SSet.const k) (𝟙 Δ[1]) ≫ a ▷ Δ[1] ≫ h =
      lift (SSet.const (a.app _ k)) (𝟙 Δ[1]) ≫ h := fun k => by
    rw [lift_whiskerRight_assoc, const_comp]
  obtain ⟨σ, hσ₀, hσ₁, hσp⟩ := exists_prism_of_cartesian (q := p) inferInstance
    (a ▷ Δ[1] ≫ h) c (by rw [ι₁_comp_assoc, h₁, hc₁])
    (fun k => (isCartesianEdge_iff_isCoCartesianEdge_op _).1 (by rw [hbk]; exact hh _))
    (snd _ _ ≫ stdSimplex.σ 0 ≫ e)
    (by
      rw [Category.assoc, hb, whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 0)]
      erw [CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (i := (0 : Fin 2))]
      rfl)
    (by
      rw [hc, whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 1)]
      erw [CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (i := (0 : Fin 2))]
      rfl)
  let v := K ◁ stdSimplex.δ (2 : Fin 3) ≫ σ
  have hv : v ≫ p = SSet.const s := by
    rw [Category.assoc, hσp, whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 2),
      edge_δ_two_σ_zero, const_comp, comp_const, yonedaEquiv_symm_app_zero, f.src_eq]
  let η : K ⊗ Δ[1] ⟶ fibre p s := Subcomplex.lift v (range_le_fibre p s v hv)
  have hη : η ≫ (fibre p s).ι = v := Subcomplex.lift_ι _ _
  have hη₀ : ι₀ ≫ η = b₀ := by
    rw [← cancel_mono (fibre p s).ι, Category.assoc, hη, ← hc₀, ← hσ₁]
    simp only [v, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerLeft_snd, ι₀_snd_assoc,
      ι₀_snd_assoc, const_comp, const_comp]
    exact congrArg SSet.const (SSet.stdSimplex.ext _ _ fun i => rfl)
  have hη₁ : ι₁ ≫ η = a ≫ G := by
    rw [← cancel_mono (fibre p s).ι, Category.assoc, hη, Category.assoc, ← h₀,
      ← ι₀_comp_assoc, ← hσ₀]
    simp only [v, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerLeft_snd, ι₁_snd_assoc,
      ι₀_snd_assoc, const_comp, const_comp]
    exact congrArg SSet.const (SSet.stdSimplex.ext _ _ fun i => rfl)
  refine ⟨η, hη₀, hη₁, fun k => ?_⟩
  let τ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
  let m := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ η)
  have face : ∀ i : Fin 3, R.δ i τ =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := fun i => by
    rw [← yonedaEquiv_δ_comp, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc,
      comp_lift, comp_const, Category.comp_id]
  have hf₀ : SSet.IsCartesianEdge p (R.δ 0 τ) := by
    rw [face, hσ₀, hbk]
    exact hh _
  have hf₂ : R.δ 2 τ = m.1 := by
    rw [face]
    exact congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ)) hη.symm
  have hf₁ : R.δ 1 τ = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c) := by
    rw [face, hσ₁]
  rw [← hf₁]
  constructor
  · intro hm
    refine IsCartesianEdge.long_of_triangle inferInstance τ hf₀ ?_
    rw [hf₂]
    exact isCartesianEdge_of_isInvertibleEdge inferInstance _ (hm.map (fibre p s).ι)
  · intro hc'
    have hm := IsCartesianEdge.first_of_triangle inferInstance τ hf₀ hc'
    rw [hf₂] at hm
    have hms : p.app _ m.1 = S.σ 0 s := (congrArg (fun φ => φ.app (op ⦋1⦌) m)
      (fibre_ι_comp p s)).trans (congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
        S.map φ.op s) (Subsingleton.elim _ _))
    refine isInvertibleEdge_subcomplex p (fibre p s) (Edge.mk' m) hms (fun {n} z hz _ => ?_)
      (IsCartesianEdge.isInvertibleEdge_of_degenerate inferInstance
        ((Edge.mk' m).map (fibre p s).ι) hm hms)
    exact (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨SimplexCategory.const _ _ 0, hz.symm⟩

end InfinityCat
