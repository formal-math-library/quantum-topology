import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ColimitFamily
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport

/-!
# Relative initiality under invertible edges and homotopies

Being initial over a map passes along invertible edges, and it is reflected by a map that has a
left inverse up to an invertible homotopy compatible with one on the base.  Over the point
this is the invariance of colimit cocones (compare Lurie, *Higher topos theory*,
Proposition 4.3.1.5).

## Main results

* `InfinityCat.IsInitialOver.of_invertible_edge`: invariance along an invertible edge.
* `InfinityCat.IsInitialOver.of_homotopy_retraction`: reflection along a homotopy retraction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {Z Z' Y Y' : SSet.{u}} {π : Z ⟶ Y} {π' : Z' ⟶ Y'}

/-- **Being initial over a map passes along an invertible edge.** -/
theorem IsInitialOver.of_invertible_edge [InnerFibration π] [Quasicategory Z] [Quasicategory Y]
    {z z' : Z _⦋0⦌} (e : Edge z z') (he : IsInvertibleEdge e) (hz : IsInitialOver π z) :
    IsInitialOver π z' := by
  classical
  intro n σ τ hστ hσ
  let B : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let b₀ : B _⦋0⦌ := boundaryVertex n 0
  -- an invertible edge into each vertex of the boundary, `e` at the first
  let f : B _⦋0⦌ → Z _⦋1⦌ := fun b => if b = b₀ then e.edge else Z.σ 0 (σ.app _ b)
  have hf₀ : ∀ b, Z.δ 0 (f b) = σ.app _ b := fun b => by
    by_cases h : b = b₀
    · subst h
      rw [hσ]
      simp only [f, if_true]
      exact e.tgt_eq
    · simp only [f, if_neg h]
      exact δ_comp_σ_self_apply (i := (0 : Fin 1)) _
  have hfi : ∀ b, IsInvertibleEdge (Edge.mk' (f b)) := fun b => by
    by_cases h : b = b₀
    · exact isInvertibleEdge_of_edge_eq (f := e) (if_pos h).symm he
    · exact isInvertibleEdge_of_edge_eq (f := Edge.id (σ.app _ b)) (if_neg h).symm
        (isInvertibleEdge_id _)
  choose v hv using fun b => exists_ihomEdge_eq (f b)
  obtain ⟨φ, hφ⟩ := exists_hom_vertexSkeleton v
  let A : B.Subcomplex := vertexSkeleton B
  have hA : ∀ b, b ∈ A.obj (op ⦋0⦌) := mem_vertexSkeleton
  have hφv : ∀ b, φ.app _ ⟨b, hA b⟩ = v b := fun b => by
    have hb : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
      congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 _))
    have h := hφ (op ⦋0⦌) b (by simp only [unop_op, hb, Functor.map_id_apply]; exact hA b)
    simp only [unop_op, hb, Functor.map_id_apply] at h
    exact h
  have hend : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ uncurry φ = A.ι ≫ σ := by
    rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
    ext d ⟨x, k, rfl⟩
    refine Eq.trans ?_ ((NatTrans.naturality_apply σ _ k).trans
      (congrArg _ (hf₀ k).symm)).symm
    have e₁ := NatTrans.naturality_apply
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) φ ≫ (ihom.ev Δ[1]).app Z)
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (⟨k, hA k⟩ : (A : SSet.{u}) _⦋0⦌)
    refine e₁.trans (congrArg _ ?_)
    rw [← hv k, ihomEdge_δ_zero_eq, ← hφv]
    rfl
  have hcomp : ∀ b, IsInvertibleEdge (Edge.mk' (cylinderEdge (uncurry φ) ⟨b, hA b⟩)) := fun b => by
    rw [show cylinderEdge (uncurry φ) ⟨b, hA b⟩ = f b from
      (ihomEdge_app φ ⟨b, hA b⟩).symm.trans ((congrArg ihomEdge (hφv b)).trans (hv b))]
    exact hfi b
  obtain ⟨c, hc, hc₁⟩ := exists_extension_one_of_invertible A hA (uncurry φ) σ hend
    fun m b _ _ => IsInvertibleEdge.nonempty_invStruct (hcomp _)
  have hcc : ∀ b, cylinderEdge c b = cylinderEdge (uncurry φ) ⟨b, hA b⟩ := fun b => by
    rw [← hc]
    exact (cylinderEdge_whiskerLeft A.ι c ⟨b, hA b⟩).symm
  have hvert : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨H, hH, hH₁⟩ := exists_extension_one_of_invertible (∂Δ[n + 1] : Subcomplex.{u} _) hvert
    (c ≫ π) τ (by rw [← Category.assoc, hc₁, hστ])
    fun m b _ _ => by
      let k : B _⦋0⦌ := ⟨_, hvert ((Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b)⟩
      refine IsInvertibleEdge.nonempty_invStruct (isInvertibleEdge_of_edge_eq
        (f := (Edge.mk' (cylinderEdge (uncurry φ) ⟨k, hA k⟩)).map π) ?_ ((hcomp k).map π))
      exact (congrArg (π.app _) (hcc k).symm).trans (cylinderEdge_comp c π k).symm
  obtain ⟨l₀, hl₀, hl₀π⟩ := hz n (endIncl 0 B ≫ c) (endIncl 0 _ ≫ H) (by
      rw [Category.assoc, ← hH, ← endIncl_naturality_assoc]) (by
      refine (δ_one_cylinderEdge c b₀).symm.trans ?_
      rw [hcc, show cylinderEdge (uncurry φ) ⟨b₀, hA b₀⟩ = f b₀ from
        (ihomEdge_app φ ⟨b₀, hA b₀⟩).symm.trans ((congrArg ihomEdge (hφv b₀)).trans (hv b₀))]
      simp only [f, if_true]
      exact e.src_eq)
  obtain ⟨l, hl, -, hlπ⟩ := exists_lift_homotopy_zero (p := π) (∂Δ[n + 1] : Subcomplex.{u} _)
    hvert c l₀ H hl₀.symm hH.symm hl₀π
    fun m b _ _ => by
      let k : B _⦋0⦌ := ⟨_, hvert ((Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b)⟩
      exact isCoCartesianEdge_of_invStruct π (IsInvertibleEdge.nonempty_invStruct
        (isInvertibleEdge_of_edge_eq (f := Edge.mk' (cylinderEdge (uncurry φ) ⟨k, hA k⟩))
          (hcc k).symm (hcomp k)))
  refine ⟨endIncl 1 _ ≫ l, ?_, ?_⟩
  · rw [endIncl_naturality_assoc, hl]
    exact hc₁
  · rw [Category.assoc, hlπ]
    exact hH₁

/-- **Reflection along a homotopy retraction.**  A vertex is initial over `π` when its image is
initial over `π'` and the maps back compose to maps that invertible homotopies, compatible with
`π`, join to the identities. -/
theorem IsInitialOver.of_homotopy_retraction [InnerFibration π] [Quasicategory Z]
    [Quasicategory Y] (g : Z ⟶ Z') (gY : Y ⟶ Y') (hg : g ≫ π' = π ≫ gY) (h : Z' ⟶ Z)
    (hY : Y' ⟶ Y) (hh : h ≫ π = π' ≫ hY) (Θ : Δ[1] ⊗ Z ⟶ Z) (ΘY : Δ[1] ⊗ Y ⟶ Y)
    (hΘ : Θ ≫ π = Δ[1] ◁ π ≫ ΘY) (hΘ₀ : endIncl 0 Z ≫ Θ = 𝟙 Z)
    (hΘ₁ : endIncl 1 Z ≫ Θ = g ≫ h) (hΘY₀ : endIncl 0 Y ≫ ΘY = 𝟙 Y)
    (hΘY₁ : endIncl 1 Y ≫ ΘY = gY ≫ hY)
    (hinv : ∀ k, IsInvertibleEdge (Edge.mk' (cylinderEdge Θ k))) {z : Z _⦋0⦌}
    (hz : IsInitialOver π' (g.app _ z)) : IsInitialOver π z := by
  intro n σ τ hστ hσ
  obtain ⟨l, hl, hlπ⟩ := hz n (σ ≫ g) (τ ≫ gY)
    (by rw [Category.assoc, hg, ← Category.assoc, hστ, Category.assoc])
    (by rw [← hσ]; rfl)
  have hvert : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨w, hw, -, hwπ⟩ := exists_lift_homotopy_one (p := π) (∂Δ[n + 1] : Subcomplex.{u} _)
    hvert (Δ[1] ◁ σ ≫ Θ) (l ≫ h) (Δ[1] ◁ τ ≫ ΘY)
    (by
      rw [← endIncl_naturality_assoc, hΘ₁, ← Category.assoc σ, ← hl, Category.assoc])
    (by
      rw [Category.assoc, hΘ, ← whiskerLeft_comp_assoc, hστ, whiskerLeft_comp_assoc])
    (by
      rw [Category.assoc, hh, ← Category.assoc, hlπ, ← endIncl_naturality_assoc, hΘY₁,
        Category.assoc])
    fun m b _ _ => IsInvertibleEdge.nonempty_invStruct (by
      let k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨_, hvert ((Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b)⟩
      exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (cylinderEdge Θ (σ.app _ k)))
        (cylinderEdge_whiskerLeft σ Θ k).symm (hinv _))
  refine ⟨endIncl 0 _ ≫ w, ?_, ?_⟩
  · rw [endIncl_naturality_assoc, hw, ← endIncl_naturality_assoc, hΘ₀, Category.comp_id]
  · rw [Category.assoc, hwπ, ← endIncl_naturality_assoc, hΘY₀, Category.comp_id]

end InfinityCat
