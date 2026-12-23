import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Spheres in the total space of a right fibration

Let `q : X ⟶ T` be a right fibration over a quasicategory and let `d ≥ 1`. If every map from
`∂Δ[d]` into a fibre of `q` extends to `Δ[d]` inside that fibre, then `q` has the lifting
property against `∂Δ[d] ⟶ Δ[d]`: a boundary over a simplex `σ` of `T` is moved over the first
vertex of `σ` along the contraction of `Δ[d]` to that vertex, filled there, and moved back.
Lurie's proof of *Higher topos theory*, Lemma 2.1.3.4 is the case of contractible fibres.

## Main results

* `InfinityCat.IsRightFibration.invStruct_of_degenerate`: edges of fibres are invertible.
* `InfinityCat.IsRightFibration.exists_lift_boundary_of_first`: the lifting property over a
  simplex whose first vertex has a fibre in which spheres fill.
* `InfinityCat.IsRightFibration.exists_lift_boundary`: the lifting property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X T : SSet.{u}} {q : X ⟶ T}

/-- A right fibration is an inner fibration. -/
theorem IsRightFibration.innerFibration (hq : IsRightFibration q) : InnerFibration q := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨σ, h₁, h₂⟩ := hq _ _ h0 f g sq.w
  exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩

/-- In a right fibration an edge over a degenerate edge has a left inverse over it. -/
theorem IsRightFibration.exists_leftInverse_of_degenerate (hq : IsRightFibration q) {x y : X _⦋0⦌}
    (e : Edge x y) {t : T _⦋0⦌} (h : q.app _ e.edge = T.σ 0 t) :
    ∃ g : Edge y x, Nonempty (Edge.CompStruct g e (Edge.id y)) ∧ q.app _ g.edge = T.σ 0 t := by
  have hy : q.app _ y = t := by
    have h' := congrArg (T.δ 0) h
    rw [← δ_naturality_apply, e.tgt_eq] at h'
    exact h'.trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) t)
  have := hq 1 2 (by decide)
  let F : ∀ j : Fin 3, j ≠ 2 → ((Δ[1] : SSet.{u}) ⟶ X) := fun j _ ↦
    if j = 0 then SSet.yonedaEquiv.symm e.edge else SSet.yonedaEquiv.symm (Edge.id y).edge
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by
      fin_cases j <;> fin_cases k <;> simp_all
    refine SSet.yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    simp only [F, if_pos, if_neg (by decide : (1 : Fin 3) ≠ 0), Equiv.apply_symm_apply]
    exact e.tgt_eq.trans (Edge.id y).tgt_eq.symm
  let τ : (Δ[2] : SSet.{u}) ⟶ T := SSet.const t
  have hτ : ∀ j : Fin 3, stdSimplex.δ j ≫ τ = SSet.yonedaEquiv.symm (T.σ 0 t) := fun j => by
    rw [comp_const, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const]
  obtain ⟨σ, hσ, hσq⟩ := this hF.desc τ (by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hF.ι_desc, ← Category.assoc, horn.ι_ι, hτ]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
    · simp only [F, if_pos, Equiv.apply_symm_apply]
      exact h
    · simp only [F, if_neg (by decide : (1 : Fin 3) ≠ 0), Equiv.apply_symm_apply]
      exact (σ_naturality_apply q (0 : Fin 1) y).trans (congrArg (T.σ 0) hy))
  let s := SSet.yonedaEquiv σ
  have hs : ∀ j hj, X.δ j s = SSet.yonedaEquiv (F j hj) := fun j hj ↦ by
    rw [← hF.ι_desc j hj, ← hσ, ← Category.assoc, horn.ι_ι]
    exact (stdSimplex.yonedaEquiv_δ_comp σ j).symm
  have hs₀ : X.δ 0 s = e.edge := (hs 0 (by decide)).trans (Equiv.apply_symm_apply _ _)
  have hs₁ : X.δ 1 s = (Edge.id y).edge := (hs 1 (by decide)).trans (Equiv.apply_symm_apply _ _)
  refine ⟨Edge.mk (X.δ 2 s) ?_ ?_, ⟨Edge.CompStruct.mk s rfl hs₀ hs₁⟩, ?_⟩
  · exact (X.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 from le_rfl) s).trans
      ((congrArg (X.δ 1) hs₁).trans (Edge.id y).src_eq)
  · exact (X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 from Fin.zero_le _) s).trans
      ((congrArg (X.δ 1) hs₀).trans e.src_eq)
  · change q.app _ (X.δ 2 (SSet.yonedaEquiv σ)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hσq, hτ,
      Equiv.apply_symm_apply]

/-- An edge of a right fibration over a degenerate edge is invertible, the source being a
quasicategory. -/
theorem IsRightFibration.invStruct_of_degenerate [Quasicategory X] (hq : IsRightFibration q)
    {x y : X _⦋0⦌} (e : Edge x y) {t : T _⦋0⦌} (h : q.app _ e.edge = T.σ 0 t) :
    Nonempty e.InvStruct := by
  obtain ⟨g, ⟨cg⟩, hg⟩ := hq.exists_leftInverse_of_degenerate e h
  obtain ⟨l, ⟨cl⟩, -⟩ := hq.exists_leftInverse_of_degenerate g hg
  apply SSet.nonempty_invStruct_of_isIso_homMk
  have hc := (Truncated.HomotopyCategory.homMk_comp_homMk cg.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have hd := (Truncated.HomotopyCategory.homMk_comp_homMk cl.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have : IsIso (Truncated.HomotopyCategory.homMk g.toTruncated) :=
    have : IsSplitMono (Truncated.HomotopyCategory.homMk g.toTruncated) := ⟨⟨⟨_, hc⟩⟩⟩
    have : IsSplitEpi (Truncated.HomotopyCategory.homMk g.toTruncated) := ⟨⟨⟨_, hd⟩⟩⟩
    isIso_of_mono_of_isSplitEpi _
  rw [show Truncated.HomotopyCategory.homMk e.toTruncated =
    inv (Truncated.HomotopyCategory.homMk g.toTruncated) from IsIso.eq_inv_of_hom_inv_id hc]
  infer_instance

/-- The contraction of a simplex to its first vertex. -/
def contractToFirst (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app d := ↾fun sr => stdSimplex.objMk
    ⟨fun l => if stdSimplex.asOrderHom sr.2 l = 0 then 0 else stdSimplex.asOrderHom sr.1 l,
      fun i j hij => by
        have h₁ := (stdSimplex.asOrderHom sr.1).monotone hij
        have h₂ := (stdSimplex.asOrderHom sr.2).monotone hij
        dsimp only
        split_ifs with a b
        · exact le_rfl
        · exact Fin.zero_le _
        · rename_i b
          exact absurd (le_antisymm (b ▸ h₂) (Fin.zero_le _)) a
        · exact h₁⟩
  naturality _ _ _ := rfl

theorem ι₀_contractToFirst (n : ℕ) :
    ι₀ ≫ contractToFirst.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext ⟨⟨d⟩⟩ s i
  rfl

theorem ι₁_contractToFirst (n : ℕ) : ι₁ ≫ contractToFirst.{u} n = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ s i
  rfl

/-- A right fibration over a quasicategory lifts against a boundary over a simplex as soon as
spheres of that dimension fill in its fibre over the first vertex of the simplex. -/
theorem IsRightFibration.exists_lift_boundary_of_first [Quasicategory T] [Quasicategory X]
    (hq : IsRightFibration q) {n : ℕ} (σ : Δ[n + 1] ⟶ T)
    (hfib : ∀ f : (∂Δ[n + 1] : SSet.{u}) ⟶ X,
      f ≫ q = SSet.const (σ.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      ∃ g : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ g = f ∧
        g ≫ q = SSet.const (σ.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (f : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (w : f ≫ q = ∂Δ[n + 1].ι ≫ σ) :
    ∃ g : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ g = f ∧ g ≫ q = σ := by
  have := hq.innerFibration
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let t : T _⦋0⦌ := σ.app _ (stdSimplex.obj₀Equiv.symm 0)
  let H : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ T := contractToFirst (n + 1) ≫ σ
  have hH₀ : ι₀ ≫ H = SSet.const t := by
    rw [← Category.assoc, ι₀_contractToFirst, const_comp]
  have hH₁ : ι₁ ≫ H = σ := by
    rw [← Category.assoc, ι₁_contractToFirst, Category.id_comp]
  -- push the boundary over the first vertex
  have hemp : IsEmpty (((⊥ : (A : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x ↦ x.2.elim⟩
  have hemp' : IsEmpty ((((⊥ : (A : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :=
    ⟨fun x ↦ x.1.2.elim⟩
  obtain ⟨e⟩ := nonempty_hom_of_isEmpty
    (X := ((⊥ : (A : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1]) X
  obtain ⟨L, hL, -, hL₁⟩ := exists_homotopy_lift hq (⊥ : (A : SSet.{u}).Subcomplex).ι
    ((A.ι ▷ Δ[1]) ≫ H) e f (hom_ext_of_isEmpty_vertex _ _)
    (by rw [w, ← Category.assoc, ι₁_comp, Category.assoc, hH₁])
    (hom_ext_of_isEmpty_vertex _ _)
  -- fill there
  obtain ⟨g₀, hg₀, hg₀q⟩ := hfib (ι₀ ≫ L)
    (by rw [Category.assoc, hL, ← Category.assoc, ι₀_comp, Category.assoc, hH₀, comp_const])
  -- move back
  have hA : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (boundary_obj_eq_univ 0 (n + 1) (by omega)).symm ▸ Set.mem_univ b
  have hβ (i : Fin 2) (Z : SSet.{u}) : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Z) ≫
      (β_ Δ[1] Z).hom = lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := rfl
  obtain ⟨l, hl, -, hlq⟩ := exists_lift_homotopy_zero (p := q) A hA ((β_ _ _).hom ≫ L) g₀
    ((β_ _ _).hom ≫ H)
    (by rw [reassoc_of% hβ]; exact hg₀.symm)
    (by rw [Category.assoc, hL, BraidedCategory.braiding_naturality_right_assoc])
    (by rw [hg₀q, ← hH₀, reassoc_of% hβ]; rfl)
    (fun m b hb hbA => by
      have hsurj : Function.Surjective (stdSimplex.asOrderHom b) := by
        by_contra hns
        exact hbA ((mem_boundary_iff_notMem_range b).2 (by
          obtain ⟨j, hj⟩ := not_forall.1 hns
          refine ⟨j, ?_⟩
          rintro ⟨i, hi⟩
          exact hj ⟨i, hi⟩))
      have hb0 : b 0 = 0 := by
        obtain ⟨i, hi⟩ := hsurj 0
        exact le_antisymm ((stdSimplex.monotone_apply b (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _)
      refine isCoCartesianEdge_of_invStruct q ?_
      refine hq.invStruct_of_degenerate _ (t := t) ?_
      let k : (A : SSet.{u}) _⦋0⦌ :=
        ⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hA _⟩
      have hk : k.1 = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.ext _ _ fun i => hb0
      have hconst : lift (𝟙 Δ[1]) (SSet.const k) ≫ (β_ _ _).hom ≫ (A.ι ▷ Δ[1]) ≫
          contractToFirst (n + 1) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        ext ⟨⟨d⟩⟩ r i
        refine congrArg Fin.val
          (show (if _ = (0 : Fin 2) then (0 : Fin (n + 2)) else _) = (0 : Fin (n + 2)) from ?_)
        split_ifs
        · rfl
        · exact hb0
      change q.app _ (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ (β_ _ _).hom ≫ L)) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hL,
        reassoc_of% hconst, const_comp]
      rw [← SSet.yonedaEquiv.apply_symm_apply (T.σ 0 t), ← stdSimplex.σ_comp_yonedaEquiv_symm,
        yonedaEquiv_symm_zero, comp_const])
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l, ?_, ?_⟩
  · have : A.ι ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ Δ[1] ◁ A.ι := rfl
    rw [reassoc_of% this, hl, ← hL₁, reassoc_of% hβ]
    rfl
  · rw [Category.assoc, hlq, ← hH₁, reassoc_of% hβ]
    rfl

/-- A right fibration over a quasicategory lifts against a boundary as soon as spheres of that
dimension in its fibres fill. -/
theorem IsRightFibration.exists_lift_boundary [Quasicategory T] [Quasicategory X]
    (hq : IsRightFibration q) {n : ℕ}
    (hfib : ∀ (t : T _⦋0⦌) (f : (∂Δ[n + 2] : SSet.{u}) ⟶ X), f ≫ q = SSet.const t →
      ∃ g : Δ[n + 2] ⟶ X, ∂Δ[n + 2].ι ≫ g = f ∧ g ≫ q = SSet.const t)
    (f : (∂Δ[n + 2] : SSet.{u}) ⟶ X) (σ : Δ[n + 2] ⟶ T) (w : f ≫ q = ∂Δ[n + 2].ι ≫ σ) :
    ∃ g : Δ[n + 2] ⟶ X, ∂Δ[n + 2].ι ≫ g = f ∧ g ≫ q = σ :=
  hq.exists_lift_boundary_of_first σ (hfib _) f w

end InfinityCat
