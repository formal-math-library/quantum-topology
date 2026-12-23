import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.PrLLimits.InitialOver
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Calculus of vertices that are initial over a map

Vertices that are initial over a map cancel against inner fibrations and descend along maps with a
section (Lurie, *Higher topos theory*, Propositions 4.3.1.5 and 4.3.2.8, for relatively initial vertices).

## Main results

* `InfinityCat.IsInitialOver.of_section`: descent along a map with a section.
* `InfinityCat.IsInitialOver.of_comp`: cancellation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {Z Y S : SSet.{u}} {π : Z ⟶ Y} {ρ : Y ⟶ S} {z : Z _⦋0⦌}

/-- The simplices of a simplex that avoid the vertex `0`. -/
def avoidingZero (n : ℕ) : (∂Δ[n + 1] : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ k, stdSimplex.asOrderHom x.1 k ≠ 0}
  map _ _ hx _ := hx _

/-- Descent of initial vertices: a vertex that is initial over a map with a section and over its
composite with a second map has an image that is initial over the second map. -/
theorem IsInitialOver.of_section (t : Y ⟶ Z) (ht : t ≫ π = 𝟙 Y) (hπ : IsInitialOver π z)
    (hπρ : IsInitialOver (π ≫ ρ) z) : IsInitialOver ρ (π.app _ z) := by
  intro n σ τ hστ hσ
  let P : (∂Δ[n + 1] : SSet.{u}).Subcomplex := avoidingZero n
  let Q : (∂Δ[n + 1] : SSet.{u}).Subcomplex := Subcomplex.ofSimplex (boundaryVertex n 0)
  have hQ : ∀ {d} {x : (∂Δ[n + 1] : SSet.{u}).obj d}, x ∈ Q.obj d →
      x = (∂Δ[n + 1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (boundaryVertex n 0) := by
    intro d x hx
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    rw [← hf]
    exact congrArg (fun φ => (∂Δ[n + 1] : SSet.{u}).map φ _)
      (congrArg Quiver.Hom.op (SimplexCategory.eq_const_to_zero f))
  obtain ⟨f, hfP, hfQ⟩ := exists_glue P Q (P ⊔ Q) le_rfl (P.ι ≫ σ ≫ t) (const z)
    (fun d x hP hQ' => by
      refine absurd ?_ (hP 0)
      rw [hQ hQ']
      rfl)
  have hA : ∀ b : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ (P ⊔ Q).obj (op ⦋0⦌) := by
    intro b
    by_cases hb : stdSimplex.asOrderHom b.1 0 = 0
    · refine Or.inr ?_
      have e : b = boundaryVertex n 0 := Subtype.ext (stdSimplex.ext _ _ fun i => by
        obtain rfl := Subsingleton.elim (α := Fin 1) i 0
        exact hb)
      rw [e]
      exact Subcomplex.mem_ofSimplex_obj _
    · exact Or.inl fun k => by
        obtain rfl := Subsingleton.elim (α := Fin 1) k 0
        exact hb
  obtain ⟨F, hF, hFπ⟩ := IsInitialOver.exists_extension (π := π) (P ⊔ Q) hA f σ
    (by
      ext d ⟨x, hx⟩
      rcases hx with hP | hQ'
      · refine (congrArg (π.app d) (hfP d x (Or.inl hP) hP)).trans ?_
        exact congrArg (fun φ : Y ⟶ Y => φ.app d (σ.app d x)) ht
      · refine (congrArg (π.app d) (hfQ d x (Or.inr hQ') hQ')).trans ?_
        refine (NatTrans.naturality_apply π _ z).trans ?_
        rw [← hσ, ← NatTrans.naturality_apply σ, ← hQ hQ']
        rfl)
    (fun m b _ hb => by
      have h0 : stdSimplex.asOrderHom b.1 0 = 0 := by
        by_contra h
        refine hb (Or.inl fun k hk => h ?_)
        exact le_antisymm (((stdSimplex.asOrderHom b.1).monotone (Fin.zero_le k)).trans hk.le)
          (Fin.zero_le _)
      have e : (∂Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b =
          boundaryVertex n 0 := Subtype.ext (stdSimplex.ext _ _ fun _ => h0)
      convert hπ using 1
      refine (hfQ _ _ _ (by rw [e]; exact Subcomplex.mem_ofSimplex_obj _)).trans ?_
      exact SSet.const_app_vertex z _)
  have hF0 : F.app _ (boundaryVertex n 0) = z := by
    refine (congrArg (fun φ => φ.app _ ⟨boundaryVertex n 0, hA _⟩) hF).trans ?_
    exact (hfQ _ _ _ (Subcomplex.mem_ofSimplex_obj _)).trans (SSet.const_app_vertex z _)
  obtain ⟨l, hl, hlρ⟩ := hπρ n F τ (by rw [← Category.assoc, hFπ, hστ]) hF0
  exact ⟨l ≫ π, by rw [← Category.assoc, hl, hFπ], by rw [Category.assoc, hlρ]⟩

/-- Cancellation: for an inner fibration over a quasicategory, a vertex initial over the
composite with a map over which its image is initial is initial over the fibration. -/
theorem IsInitialOver.of_comp [InnerFibration π] [Quasicategory Y]
    (hπρ : IsInitialOver (π ≫ ρ) z) (hρ : IsInitialOver ρ (π.app _ z)) : IsInitialOver π z := by
  intro n σ τ hστ hσ
  obtain ⟨τ', hτ', hτ'ρ⟩ := hπρ n σ (τ ≫ ρ) (by rw [← Category.assoc, hστ, Category.assoc]) hσ
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  obtain ⟨f, hf₀, hf₁, hfG⟩ := HomInitial.exists_glue_ends D (snd Δ[1] (D : SSet.{u}) ≫ σ ≫ π)
    (τ' ≫ π) τ
    (by rw [lift_snd_assoc, Category.id_comp, ← Category.assoc, ← hτ'])
    (by rw [lift_snd_assoc, Category.id_comp, hστ])
  let A : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd D
  have hA : ∀ b : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [D, boundary_obj_eq_univ]))
  obtain ⟨H, hH, hHρ⟩ := IsInitialOver.exists_extension (π := ρ) A hA f (snd _ _ ≫ τ ≫ ρ)
    (by
      ext d ⟨⟨t, y⟩, hy⟩
      rcases (Subcomplex.mem_unionProd_iff (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) D (t, y)).1 hy
        with h | h
      · refine (congrArg (ρ.app d) (hfG d _ h)).trans ?_
        exact congrArg (fun φ : (D : SSet.{u}) ⟶ Y => ρ.app d (φ.app d ⟨y, h⟩)) hστ
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (congrArg (ρ.app d) (hf₀ d _ rfl)).trans ?_
          exact congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ S => φ.app d y) hτ'ρ
        · exact congrArg (ρ.app d) (hf₁ d _ rfl))
    (fun m b _ hb => by
      obtain ⟨hbD, hbE⟩ := not_or.1 fun e => hb ((Subcomplex.mem_unionProd_iff _ D b).2 e)
      obtain ⟨i, hi⟩ := not_not.1 hbD 0
      have h0 : stdSimplex.asOrderHom b.2 0 = 0 :=
        le_antisymm (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _)
      have e : ((Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.2) =
          (boundaryVertex n 0).1 := stdSimplex.ext _ _ fun _ => h0
      convert hρ using 1
      refine (hfG _ _ (by simp [D, boundary_obj_eq_univ])).trans ?_
      rw [← hσ]
      exact congrArg (fun w => π.app _ (σ.app _ w)) (Subtype.ext e))
  have hend : ∀ (i : Fin 2) d (y : (Δ[n + 1] : SSet.{u}).obj d),
      ((endSimplex d i, y) : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).obj d) ∈ A.obj d := fun i d y =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hA' : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ D.obj (op ⦋0⦌) := fun b => by
    simp [D, boundary_obj_eq_univ]
  obtain ⟨l, hl, -, hlπ⟩ := exists_lift_homotopy_zero (p := π) D hA' (snd _ _ ≫ σ) τ' H
    (by rw [lift_snd_assoc, Category.id_comp]; exact hτ'.symm)
    (by
      ext d ⟨t, y⟩
      exact ((congrArg (fun φ => φ.app d ⟨(t, y.1), (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl y.2)⟩) hH).trans (hfG d _ y.2)).symm)
    (by
      ext d y
      exact ((congrArg (fun φ => φ.app d ⟨(endSimplex d 0, y), hend 0 d y⟩) hH).trans
        (hf₀ d _ rfl)).symm)
    (fun m b _ _ => by
      let w : (D : SSet.{u}) _⦋0⦌ :=
        ⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hA' _⟩
      refine isCoCartesianEdge_of_invStruct π
        ⟨(Edge.InvStruct.invStructId (σ.app _ w)).ofEq ?_⟩
      rw [Edge.id_edge, lift_snd_assoc]
      refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (const_comp _ _)).symm
      exact (const_app_edge (σ.app _ w)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l, ?_, ?_⟩
  · ext d y
    exact congrArg (fun φ => φ.app d (endSimplex d 1, y)) hl
  · ext d y
    refine (congrArg (fun φ => φ.app d (endSimplex d 1, y)) hlπ).trans ?_
    exact (congrArg (fun φ => φ.app d ⟨(endSimplex d 1, y), hend 1 d y⟩) hH).trans
      (hf₁ d _ rfl)

end InfinityCat
