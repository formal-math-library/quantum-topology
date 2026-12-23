import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.PrLDuality.CounitFamily

/-!
# The adjunctions of the members of a counit family

A family and its family of right adjoints have a family of units, and at each vertex the members
form an adjunction with the member of that family as unit.

## Main results

* `InfinityCat.IsCounitFamily.exists_unit`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D K : SSet.{u}}

/-- A counit family has a family of units, and its members are adjoint with the members of that
family as units. -/
theorem IsCounitFamily.exists_unit [Quasicategory C] [Quasicategory D]
    {F : C ⊗ K ⟶ D} {G : D ⊗ K ⟶ C} {ε : (D ⊗ K) ⊗ Δ[1] ⟶ D} (h : IsCounitFamily F G ε)
    (hF : IsInvertibleFamily F) :
    ∃ η : (C ⊗ K) ⊗ Δ[1] ⟶ C, ι₀ ≫ η = fst C K ∧ ι₁ ≫ η = lift F (snd C K) ≫ G ∧
      ∀ k, ∃ adj : InfinityCat.Adjunction
        (ObjectProperty.homMk (memberAt F k) : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨D, inferInstance⟩)
        (ObjectProperty.homMk (memberAt G k)),
        adj.unit = (lift (𝟙 C) (SSet.const k) ▷ Δ[1]) ≫ η := by
  let S : D ⊗ K ⟶ arrowsFrom F := arrowsFrom.mk (lift G (snd D K)) ε h.start
  have hSb : S ≫ arrowsFrom.base F = lift G (snd D K) := arrowsFrom.mk_base _ _ _
  have hSp : S ≫ arrowsProj F = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, arrowsProj, lift_fst, ← arrowsFrom.ι₁_homotopy,
        arrowsFrom.homotopy_mk, h.finish, Category.id_comp]
    · rw [Category.assoc, arrowsProj, lift_snd, ← Category.assoc, hSb, lift_snd, Category.id_comp]
  have hSfin : ∀ x, IsFinalOver (arrowsProj F) (S.app _ x) := fun x =>
    isFinalOver_arrowsProj hF (.of_eq
      (ConcreteCategory.congr_hom (NatTrans.congr_app hSb (op ⦋0⦌)) x)
      ((vertexArrow_app_eq_homotopyTrace S x).trans
        (congrArg (homotopyTrace · x) (arrowsFrom.homotopy_mk _ _ h.start))) (h.terminal x))
  obtain ⟨W, hW₀, hW₁, hWp⟩ :=
    arrowsFrom.exists_prism_to_section hSp hSfin (arrowsFrom.idArrow F)
  have hp : arrowsFrom.idArrow F ≫ arrowsProj F = lift F (snd C K) := by
    rw [arrowsProj, comp_lift, arrowsFrom.idArrow_π, ← Category.assoc, arrowsFrom.idArrow_base,
      Category.id_comp]
  rw [hp] at hW₁ hWp
  have hWπ : W ≫ arrowsFrom.π F = fst _ _ ≫ F := by
    have := congrArg (· ≫ fst D K) hWp
    simpa only [Category.assoc, arrowsProj, lift_fst] using this
  have hWk : W ≫ arrowsFrom.base F ≫ snd C K = fst _ _ ≫ snd C K := by
    have := congrArg (· ≫ snd D K) hWp
    simpa only [Category.assoc, arrowsProj, lift_snd] using this
  refine ⟨W ≫ arrowsFrom.base F ≫ fst C K, ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, hW₀, ← Category.assoc, arrowsFrom.idArrow_base, Category.id_comp]
  · rw [← Category.assoc, hW₁, Category.assoc, reassoc_of% hSb, lift_fst]
  · let i : C ⟶ C ⊗ K := lift (𝟙 C) (SSet.const k)
    let j : D ⟶ D ⊗ K := lift (𝟙 D) (SSet.const k)
    let f : C ⟶ D := memberAt F k
    let g : D ⟶ C := memberAt G k
    let H : D ⊗ Δ[1] ⟶ D := (j ▷ Δ[1]) ≫ ε
    have hH₀ : ι₀ ≫ H = g ≫ f := by
      rw [ι₀_comp_assoc, h.start, ← Category.assoc j, comp_lift, lift_snd]
      change lift g (SSet.const k) ≫ F = g ≫ lift (𝟙 C) (SSet.const k) ≫ F
      rw [← Category.assoc g, comp_lift, Category.comp_id, comp_const]
    have hH₁ : ι₁ ≫ H = 𝟙 D := by
      rw [ι₁_comp_assoc, h.finish, lift_fst]
    let s : D ⟶ arrowsFrom f := arrowsFrom.mk g H hH₀
    have hsπ : s ≫ arrowsFrom.π f = 𝟙 D := by
      rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, hH₁]
    have hfin : ∀ d, IsFinalOver (arrowsFrom.π f) (s.app _ d) := fun d => by
      refine isFinalOver_π_of_isTerminalArrow ?_
      rw [show (arrowsFrom.base f).app _ (s.app _ d) = g.app _ d from
        ConcreteCategory.congr_hom (NatTrans.congr_app (arrowsFrom.mk_base g H hH₀) (op ⦋0⦌)) d,
        vertexArrow_app_eq_homotopyTrace, arrowsFrom.homotopy_mk, homotopyTrace_whiskerRight]
      have hd : j.app _ d = (d, k) := Prod.ext rfl (const_app_zero k d)
      have hg : g.app _ d = G.app _ (d, k) := congrArg (fun p => G.app _ p) hd
      rw [hg, hd]
      exact h.terminal (d, k)
    have hV : ((i ▷ Δ[1]) ≫ W) ≫ arrowsFrom.base F =
        ((i ▷ Δ[1]) ≫ W ≫ arrowsFrom.base F ≫ fst C K) ≫ i := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [i, Category.assoc, lift_fst, Category.comp_id]
      · simp only [i, Category.assoc, lift_snd, hWk, whiskerRight_fst_assoc, comp_const]
    let Wk : C ⊗ Δ[1] ⟶ arrowsFrom f :=
      arrowsFrom.mk ((i ▷ Δ[1]) ≫ W ≫ arrowsFrom.base F ≫ fst C K)
        (arrowsFrom.homotopy ((i ▷ Δ[1]) ≫ W)) (by
          rw [arrowsFrom.ι₀_homotopy, hV, Category.assoc])
    have hWk₀ : ι₀ ≫ Wk = arrowsFrom.idArrow f := by
      refine arrowsFrom.hom_ext ?_ ?_
      · rw [Category.assoc, arrowsFrom.mk_base, ι₀_comp_assoc, reassoc_of% hW₀,
          reassoc_of% arrowsFrom.idArrow_base (F := F), lift_fst, arrowsFrom.idArrow_base]
      · rw [arrowsFrom.homotopy_comp, arrowsFrom.homotopy_mk, ← arrowsFrom.homotopy_comp,
          ι₀_comp_assoc, hW₀, arrowsFrom.homotopy_comp, arrowsFrom.homotopy_idArrow,
          arrowsFrom.homotopy_idArrow, whiskerRight_fst_assoc]
    have hWk₁ : ι₁ ≫ Wk = f ≫ s := by
      have e : i ≫ lift F (snd C K) = f ≫ j := by
        rw [comp_lift, lift_snd]
        simp only [j, comp_lift, Category.comp_id, comp_const]
        rfl
      refine arrowsFrom.hom_ext ?_ ?_
      · rw [Category.assoc, arrowsFrom.mk_base, ι₁_comp_assoc, reassoc_of% hW₁, reassoc_of% hSb,
          lift_fst, ← Category.assoc i, e]
        simp only [Category.assoc, arrowsFrom.mk_base, s]
        rfl
      · rw [arrowsFrom.homotopy_comp, arrowsFrom.homotopy_mk, ← arrowsFrom.homotopy_comp,
          ι₁_comp_assoc, hW₁, ← Category.assoc i, e, arrowsFrom.homotopy_comp,
          arrowsFrom.homotopy_mk, arrowsFrom.homotopy_comp, arrowsFrom.homotopy_mk,
          comp_whiskerRight_assoc]
    have hWkπ : Wk ≫ arrowsFrom.π f = fst _ _ ≫ f := by
      rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, arrowsFrom.ι₁_homotopy,
        Category.assoc, hWπ, whiskerRight_fst_assoc]
    let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
    let D' : SSet.QCat.{u} := ⟨D, inferInstance⟩
    let f' : C' ⟶ D' := ObjectProperty.homMk f
    let g' : D' ⟶ C' := ObjectProperty.homMk g
    have hg' : g'.hom = s ≫ arrowsFrom.base f := (arrowsFrom.mk_base g H hH₀).symm
    obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := arrowsFrom.exists_right_prism hsπ hfin hWk₀ hWk₁ hWkπ
    exact ⟨
      { unit := Wk ≫ arrowsFrom.base f
        counit := arrowsFrom.homotopy s
        ι₀_unit := by rw [← Category.assoc, hWk₀, arrowsFrom.idArrow_base]
        ι₁_unit := by
          rw [← Category.assoc, hWk₁, Category.assoc, ← hg']
          rfl
        ι₀_counit := by
          rw [arrowsFrom.ι₀_homotopy, ← hg']
          rfl
        ι₁_counit := (arrowsFrom.ι₁_homotopy s).trans hsπ
        left_triangle := arrowsFrom.exists_left_prism (F := f') (G := g') hsπ hg' hWk₀ hWk₁ hWkπ
        right_triangle := ⟨τ, by rw [hτ₂, ← hg'], by rw [hτ₀, ← hg'], by rw [hτ₁, ← hg']⟩ },
      arrowsFrom.mk_base _ _ _⟩

end InfinityCat
