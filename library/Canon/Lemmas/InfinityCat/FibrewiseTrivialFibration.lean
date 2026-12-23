import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.PrismLifting

/-!
# Trivial fibrations between coCartesian fibrations are detected on the fibres

An inner fibration `φ : X ⟶ Y` between coCartesian fibrations over a quasicategory, preserving
coCartesian edges, lifts against every monomorphism as soon as all maps of fibres do (Lurie,
*Higher topos theory*, the argument of 2.4.4.4).  A boundary over a simplex of `Y` is transported
to the fibre over the last vertex, filled there, and the filler is pulled back along the
transport, whose component at the last vertex is invertible.

## Main results

* `InfinityCat.simplexToLast`: the homotopy of `Δ[n]` from the identity to the last vertex.
* `InfinityCat.exists_lift_simplex_of_fibre`: filling a boundary over a simplex.
* `InfinityCat.rlp_monomorphisms_of_fibrewise`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MorphismProperty

namespace InfinityCat

/-- The homotopy of `Δ[n]` from the identity to the constant map at the last vertex. -/
noncomputable def simplexToLast (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app m := ↾fun z => stdSimplex.objMk
    ⟨fun i => if stdSimplex.asOrderHom z.2 i = 0 then stdSimplex.asOrderHom z.1 i else Fin.last n,
      fun i j hij => by
        rcases eq_or_ne (stdSimplex.asOrderHom z.2 j) 0 with hj | hj
        · have hi : stdSimplex.asOrderHom z.2 i = 0 :=
            le_antisymm (((stdSimplex.asOrderHom z.2).monotone hij).trans hj.le) (Fin.zero_le _)
          simp only [hi, hj, if_true]
          exact (stdSimplex.asOrderHom z.1).monotone hij
        · simp only [hj, if_false]
          exact Fin.le_last _⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The homotopy starts at the identity. -/
theorem ι₀_simplexToLast (n : ℕ) : ι₀ ≫ simplexToLast.{u} n = 𝟙 _ := by
  ext ⟨⟨m⟩⟩ x i
  rfl

/-- The homotopy ends at the last vertex. -/
theorem ι₁_simplexToLast (n : ℕ) :
    ι₁ ≫ simplexToLast.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  ext ⟨⟨m⟩⟩ x i
  rfl

/-- The component of the homotopy at the last vertex is constant. -/
theorem lift_last_simplexToLast (n : ℕ) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 Δ[1]) ≫ simplexToLast.{u} n =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  ext ⟨⟨m⟩⟩ x i
  exact congrArg Fin.val (ite_self _)

variable {X Y S : SSet.{u}} {φ : X ⟶ Y} {qX : X ⟶ S} {qY : Y ⟶ S}

/-- Over a simplex of `Y` a boundary in `X` fills as soon as the map of the fibres over its last
vertex lifts against monomorphisms. -/
theorem exists_lift_simplex_of_fibre [Quasicategory S] [InnerFibration φ] (h : φ ≫ qY = qX)
    (hX : IsCoCartesianFibration qX) (hY : IsCoCartesianFibration qY)
    (hφ : ∀ e, IsCoCartesianEdge qX e → IsCoCartesianEdge qY (φ.app _ e)) {n : ℕ}
    (σ₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (τ : Δ[n + 1] ⟶ Y) (w₀ : σ₀ ≫ φ = ∂Δ[n + 1].ι ≫ τ)
    (hfib : (monomorphisms SSet.{u}).rlp (fibreMap φ h
      ((τ ≫ qY).app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))))) :
    ∃ σ : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ σ = σ₀ ∧ σ ≫ φ = τ := by
  have := hY.1
  have : Quasicategory Y := quasicategory_of_innerFibration qY
  -- the homotopy in the base, and the fibre it ends in
  let b : Δ[n + 1] ⟶ S := τ ≫ qY
  let v : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))
  let s : S _⦋0⦌ := b.app _ v
  let H : Δ[n + 1] ⊗ Δ[1] ⟶ S := simplexToLast (n + 1) ≫ b
  have hσ₀ : σ₀ ≫ qX = ∂Δ[n + 1].ι ≫ b := by rw [← h, reassoc_of% w₀]
  -- the lift of the homotopy on the boundary, and its extension downstairs
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := hX.exists_coCartesian_homotopy σ₀ (∂Δ[n + 1].ι ▷ Δ[1] ≫ H) (by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_simplexToLast, Category.id_comp, hσ₀])
  obtain ⟨G, hG₁, hG₂, hG₃, hG₄⟩ := hY.exists_coCartesian_homotopy_of_mono ∂Δ[n + 1].ι τ H (g ≫ φ)
    (by rw [← Category.assoc ι₀, ι₀_simplexToLast, Category.id_comp])
    (by rw [Category.assoc, h, hg₁])
    (by rw [← Category.assoc, hg₂, w₀])
    (fun k => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hφ _ (hg₃ k))
  -- the filler in the last fibre
  have hH₁ : ι₁ ≫ H = SSet.const s := by
    rw [← Category.assoc, ι₁_simplexToLast, const_comp]
  have hτ₁ : (ι₁ ≫ G) ≫ qY = SSet.const s := by rw [Category.assoc, hG₁, hH₁]
  have hσ₁ : (ι₁ ≫ g) ≫ qX = SSet.const s := by
    rw [Category.assoc, hg₁, ι₁_comp_assoc, hH₁, comp_const]
  let τ₁ : Δ[n + 1] ⟶ (fibre qY s : SSet.{u}) := Subcomplex.lift _ (range_le_fibre qY s _ hτ₁)
  let σ₁ : (∂Δ[n + 1] : SSet.{u}) ⟶ (fibre qX s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre qX s _ hσ₁)
  have sq₁ : CommSq σ₁ ∂Δ[n + 1].ι (fibreMap φ h s) τ₁ := ⟨by
    rw [← cancel_mono (fibre qY s).ι, Category.assoc, Category.assoc, fibreMap, Subcomplex.lift_ι,
      Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc, ← hG₂,
      ι₁_comp_assoc]⟩
  have := hfib ∂Δ[n + 1].ι (monomorphisms.infer_property _)
  let w := sq₁.lift ≫ (fibre qX s).ι
  have hw₁ : ∂Δ[n + 1].ι ≫ w = ι₁ ≫ g := by
    rw [← Category.assoc, sq₁.fac_left, Subcomplex.lift_ι]
  have hw₂ : w ≫ φ = ι₁ ≫ G := by
    have e : (sq₁.lift ≫ fibreMap φ h s) ≫ (fibre qY s).ι = τ₁ ≫ (fibre qY s).ι :=
      congrArg (· ≫ (fibre qY s).ι) sq₁.fac_right
    simp only [Category.assoc, fibreMap, Subcomplex.lift_ι, τ₁] at e
    exact (Category.assoc _ _ _).trans e
  -- pull the filler back along the homotopy
  have hswap : ∀ (T : SSet.{u}) (i : Fin 2),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 T) ≫ lift (snd Δ[1] T) (fst Δ[1] T) =
        lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := fun T i => by
    rw [comp_lift, lift_fst, lift_snd]
  have hι₁ : ∀ T : SSet.{u},
      lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = (ι₁ : T ⟶ T ⊗ Δ[1]) := fun T => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, ι₁_fst]
    · rw [lift_snd, ι₁_snd]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_homotopy_one (p := φ) ∂Δ[n + 1]
    (fun y => by rw [boundary_obj_eq_univ 0 (n + 1) n.succ_pos]; exact Set.mem_univ y)
    (lift (snd _ _) (fst _ _) ≫ g) w (lift (snd _ _) (fst _ _) ≫ G)
    (by rw [← Category.assoc, hswap, hι₁, hw₁])
    (by
      rw [Category.assoc, ← hG₂, ← Category.assoc, ← Category.assoc]
      rfl)
    (by rw [← Category.assoc, hswap, hι₁, hw₂])
    (fun m c hc hcA => by
      -- the component at the last vertex lies over a degenerate edge
      let k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        ⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op c, by
          rw [boundary_obj_eq_univ 0 (n + 1) n.succ_pos]; exact Set.mem_univ _⟩
      have hk : k.1 = v := by
        refine SSet.stdSimplex.ext _ _ fun i => ?_
        change c (Fin.last _) = Fin.last (n + 1)
        obtain ⟨j, hj⟩ : ∃ j, stdSimplex.asOrderHom c j = Fin.last (n + 1) :=
          Classical.not_not.1 hcA (Fin.last (n + 1))
        exact le_antisymm (Fin.le_last _) (hj.ge.trans (stdSimplex.monotone_apply c (Fin.le_last j)))
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
      have he := hg₃ k
      have hs : qX.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)) = S.σ 0 s := by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hg₁, lift_whiskerRight_assoc, const_comp,
          show ∂Δ[n + 1].ι.app _ k = v from hk, ← Category.assoc]
        rw [lift_last_simplexToLast, const_comp]
        exact congrArg (fun g => S.map (Quiver.Hom.op g) s)
          (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
      have := hX.1
      obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_of_degenerate he hs
      exact ⟨I.ofEq rfl⟩)
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l, ?_, ?_⟩
  · have h₀ := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ·) hl₁
    simp only [lift_whiskerLeft_assoc, Category.id_comp] at h₀
    rw [← Category.assoc ∂Δ[n + 1].ι, comp_lift, comp_const, Category.comp_id, h₀, ← Category.assoc, hswap]
    exact hg₂
  · rw [Category.assoc, hl₃, ← Category.assoc, hswap]
    exact hG₃

/-- **Fibrewise criterion.**  An inner fibration between coCartesian fibrations over a
quasicategory that preserves coCartesian edges has the right lifting property against
monomorphisms if its maps of fibres have. -/
theorem rlp_monomorphisms_of_fibrewise [Quasicategory S] [InnerFibration φ] (h : φ ≫ qY = qX)
    (hX : IsCoCartesianFibration qX) (hY : IsCoCartesianFibration qY)
    (hφ : ∀ e, IsCoCartesianEdge qX e → IsCoCartesianEdge qY (φ.app _ e))
    (hfib : ∀ s, (monomorphisms SSet.{u}).rlp (fibreMap φ h s)) :
    (monomorphisms SSet.{u}).rlp φ := by
  rw [rlp_monomorphisms]
  rintro A B _ ⟨n⟩
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  obtain _ | n := n
  · -- a vertex of the boundary of nothing: lift in its fibre
    let s : S _⦋0⦌ := qY.app _ (yonedaEquiv τ)
    have hτ : τ ≫ qY = SSet.const s := yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_const])
    have hσ : σ₀ ≫ qX = SSet.const s := by ext
    have sq₀ : CommSq (Subcomplex.lift σ₀ (range_le_fibre qX s _ hσ)) ∂Δ[0].ι (fibreMap φ h s)
        (Subcomplex.lift τ (range_le_fibre qY s _ hτ)) := ⟨by ext⟩
    have := hfib s ∂Δ[0].ι (monomorphisms.infer_property _)
    refine ⟨⟨⟨sq₀.lift ≫ (fibre qX s).ι, ?_, ?_⟩⟩⟩
    · rw [sq₀.fac_left_assoc, Subcomplex.lift_ι]
    · have e := congrArg (· ≫ (fibre qY s).ι) sq₀.fac_right
      simp only [Category.assoc, fibreMap, Subcomplex.lift_ι] at e
      exact (Category.assoc _ _ _).trans e
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_lift_simplex_of_fibre h hX hY hφ σ₀ τ sq.w (hfib _)
  exact ⟨⟨⟨σ, hσ₁, hσ₂⟩⟩⟩

end InfinityCat
