import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.StronglyInitialExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Contracting onto a strongly initial vertex

A simplicial set with a strongly initial vertex `v` has a homotopy from the constant map at `v` to
the identity which is stationary at `v`: the homotopy is given on the two ends and on `v × Δ¹`,
and every other simplex of the cylinder starts at the end `0`, where the value is `v`.  In particular
the inclusion of `v` is left anodyne.

## Main results

* `InfinityCat.IsStronglyInitial.exists_contraction`.
* `InfinityCat.IsStronglyInitial.leftAnodyne`: the inclusion of the vertex is left anodyne.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A strongly initial vertex is the start of a homotopy to the identity, stationary at it. -/
theorem IsStronglyInitial.exists_contraction {X : SSet.{u}} {v : X _⦋0⦌}
    (hv : IsStronglyInitial v) :
    ∃ H : X ⊗ Δ[1] ⟶ X, ι₀ ≫ H = SSet.const v ∧ ι₁ ≫ H = 𝟙 X ∧
      lift (SSet.const v) (𝟙 Δ[1]) ≫ H = SSet.const v := by
  classical
  let pt : ∀ d : SimplexCategoryᵒᵖ, X.obj d := fun d =>
    X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op v
  have hpt : ∀ {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d'), X.map f (pt d) = pt d' := fun {d d'} f =>
    (Functor.map_comp_apply X _ f v).symm.trans (congrArg (fun g => X.map g v)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
  let A : (X ⊗ Δ[1]).Subcomplex :=
    { obj := fun d => {z | (∀ i, stdSimplex.asOrderHom z.2 i = 0) ∨
        (∀ i, stdSimplex.asOrderHom z.2 i = 1) ∨ z.1 = pt d}
      map := fun f z hz => by
        rcases hz with h | h | h
        · exact Or.inl fun i => h _
        · exact Or.inr (Or.inl fun i => h _)
        · exact Or.inr (Or.inr ((congrArg (X.map f) h).trans (hpt f))) }
  let f : (A : SSet.{u}) ⟶ X :=
    { app := fun d => ↾fun z =>
        if ∀ i, stdSimplex.asOrderHom z.1.2 i = 1 then z.1.1 else pt d
      naturality := fun d d' g => by
        apply ConcreteCategory.hom_ext
        intro z
        obtain ⟨⟨x, t⟩, hz⟩ := z
        change (if ∀ i, stdSimplex.asOrderHom t (g.unop.toOrderHom i) = 1 then X.map g x
          else pt d') = X.map g (if ∀ i, stdSimplex.asOrderHom t i = 1 then x else pt d)
        rcases hz with h | h | h
        · rw [if_neg fun h' => absurd ((h _).symm.trans (h' 0)) (by decide),
            if_neg fun h' => absurd ((h _).symm.trans (h' 0)) (by decide), hpt]
        · rw [if_pos fun i => h _, if_pos h]
        · obtain rfl : x = pt d := h
          simp only [hpt, ite_self] }
  have hA : ∀ z : (X ⊗ Δ[1]) _⦋0⦌, z ∈ A.obj (op ⦋0⦌) := fun z => by
    have hu : ∀ i : Fin 1, stdSimplex.asOrderHom z.2 i = stdSimplex.asOrderHom z.2 0 := fun i =>
      congrArg _ (Subsingleton.elim i 0)
    rcases Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom z.2 0, rfl⟩ with h | h
    · exact Or.inl fun i => (hu i).trans h
    · exact Or.inr (Or.inl fun i => (hu i).trans h)
  obtain ⟨H, hH⟩ := hv.exists_extension A hA f fun n b _ hb => by
    have h₀ : stdSimplex.asOrderHom b.2 0 = 0 := by
      rcases Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom b.2 0, rfl⟩ with h | h
      · exact h
      · exact absurd (Or.inr (Or.inl fun i => le_antisymm (Fin.le_last _)
          (h.symm.le.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i))))) hb
    refine (if_neg fun h => absurd ((h 0).symm.trans h₀) (by decide)).trans ?_
    exact (congrArg (fun g => X.map g v) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))).trans (Functor.map_id_apply X _ v)
  have hval : ∀ {d : SimplexCategoryᵒᵖ} (z : (X ⊗ Δ[1]).obj d) (hz : z ∈ A.obj d),
      H.app d z = if ∀ i, stdSimplex.asOrderHom z.2 i = 1 then z.1 else pt d := fun z hz =>
    congrArg (fun g : (A : SSet.{u}) ⟶ X => g.app _ ⟨z, hz⟩) hH
  refine ⟨H, ?_, ?_, ?_⟩ <;> ext d x
  · refine (hval _ (Or.inl fun _ => rfl)).trans (if_neg fun h => ?_)
    exact (by decide : (0 : Fin 2) ≠ 1) (h 0)
  · exact (hval _ (Or.inr (Or.inl fun _ => rfl))).trans (if_pos fun _ => rfl)
  · exact (hval _ (Or.inr (Or.inr rfl))).trans (ite_self _)

/-- The inclusion of a strongly initial vertex is left anodyne. -/
theorem IsStronglyInitial.leftAnodyne {X : SSet.{u}} {v : X _⦋0⦌} (hv : IsStronglyInitial v) :
    SSet.leftAnodyne (SSet.yonedaEquiv.symm v) := by
  obtain ⟨H, h₀, h₁, hv'⟩ := hv.exists_contraction
  have hc : SSet.yonedaEquiv.symm v = (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) :=
    SSet.yonedaEquiv_symm_zero v
  have : Mono (SSet.yonedaEquiv.symm v) := by
    have : ∀ m, Mono ((SSet.yonedaEquiv.symm v).app m) := fun m => (mono_iff_injective _).2
      fun a b _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  refine leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from X) H
    (stdSimplex.isTerminalObj₀.from _) (by rw [h₀, hc, comp_const]) h₁ ?_
  rw [hc, comp_const, show (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) ▷ Δ[1] =
    snd _ _ ≫ lift (SSet.const v) (𝟙 _) from by ext : 1 <;> simp [comp_const], Category.assoc, hv',
    comp_const]

end InfinityCat
