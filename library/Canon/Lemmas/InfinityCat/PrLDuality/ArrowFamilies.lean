import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.PrLDuality.TerminalArrow

/-!
# Families of arrows out of the values of a family of functors

For a family of functors `F : C ⊗ K ⟶ D` the simplicial set `arrowsFrom F` lies over `D ⊗ K`.  A
vertex of it whose arrow is terminal is final over `D ⊗ K` when the edges of `F` in the direction
of `K` are invertible, so terminal arrows given at the vertices form a family.

## Main results

* `InfinityCat.IsTerminalVertex`: the arrows that are terminal.
* `InfinityCat.isFinalOver_arrowsProj`: such vertices are final over `D ⊗ K`.
* `InfinityCat.exists_arrowsSection`: families of terminal arrows.
* `InfinityCat.isTerminalArrow_of_isStronglyFinal`: strongly final objects over an object are
  terminal arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D K Z : SSet.{u}}

/-- An end of a swapped cylinder. -/
theorem endMap_zero_swap {X : SSet.{u}} (H : Z ⊗ Δ[1] ⟶ X) :
    HomInitial.endMap 0 Z ≫ lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ H = ι₀ ≫ H := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ H) ?_)
  ext d z <;> rfl

/-- The other end of a swapped cylinder. -/
theorem endMap_one_swap {X : SSet.{u}} (H : Z ⊗ Δ[1] ⟶ X) :
    HomInitial.endMap 1 Z ≫ lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ H = ι₁ ≫ H := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ H) ?_)
  ext d z <;> rfl

/-- The target of the edge at a vertex of a cylinder. -/
theorem δ_zero_arrowAt {X : SSet.{u}} (a : Δ[1] ⊗ Z ⟶ X) (b : Z _⦋0⦌) :
    X.δ 0 (arrowAt a b) = (HomInitial.endMap 1 Z ≫ a).app _ b := by
  rw [arrowAt_eq]
  refine (SSet.δ_naturality_apply a 0 _).symm.trans (congrArg (a.app _) (Prod.ext
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl) ?_))
  change Z.map _ (Z.map _ b) = b
  rw [← Functor.map_comp_apply]
  exact (congrArg (fun ψ => Z.map ψ b) (Subsingleton.elim _ (𝟙 _))).trans
    (Functor.map_id_apply Z _ b)

/-- The edge at a vertex of a swapped cylinder is the edge of its restriction to that vertex. -/
theorem arrowAt_swap_comp {X Z' : SSet.{u}} (i : Z' ⟶ Z) (H : Z ⊗ Δ[1] ⟶ X) (b : Z' _⦋0⦌) :
    arrowAt (lift (snd Δ[1] Z') (fst Δ[1] Z') ≫ (i ▷ Δ[1]) ≫ H) b =
      arrowAt (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ H) (i.app _ b) := by
  rw [arrowAt_eq, arrowAt_eq]
  exact congrArg (fun y => H.app _ (y, SSet.yonedaEquiv (𝟙 Δ[1])))
    (NatTrans.naturality_apply i _ b)

/-- The arrow of a vertex of `arrowsFrom`. -/
noncomputable def vertexArrow {f : C ⟶ D} (z : (arrowsFrom f) _⦋0⦌) : D _⦋1⦌ :=
  arrowAt (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫
    arrowsFrom.homotopy (SSet.yonedaEquiv.symm z)) (stdSimplex.obj₀Equiv.symm 0)

/-- The arrow of a value of a map to `arrowsFrom` is the edge of its homotopy. -/
theorem vertexArrow_app {f : C ⟶ D} (s : Z ⟶ arrowsFrom f) (b : Z _⦋0⦌) :
    vertexArrow (s.app _ b) =
      arrowAt (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ arrowsFrom.homotopy s) b := by
  have h : SSet.yonedaEquiv.symm (s.app _ b) = SSet.const b ≫ s := by
    rw [SSet.yonedaEquiv_symm_zero, const_comp]
  rw [vertexArrow, h, arrowsFrom.homotopy_comp, arrowAt_swap_comp, const_app_zero]

/-- The map from `arrowsFrom F` to `D ⊗ K`. -/
noncomputable def arrowsProj (F : C ⊗ K ⟶ D) : arrowsFrom F ⟶ D ⊗ K :=
  lift (arrowsFrom.π F) (arrowsFrom.base F ≫ snd C K)

/-- A vertex of `arrowsFrom F` whose arrow is terminal. -/
def IsTerminalVertex (F : C ⊗ K ⟶ D) (z : (arrowsFrom F) _⦋0⦌) : Prop :=
  IsTerminalArrow (memberAt F ((arrowsFrom.base F).app _ z).2)
    ((arrowsFrom.base F).app _ z).1 (vertexArrow z)

/-- A terminal arrow is final over `D ⊗ K`. -/
theorem isFinalOver_arrowsProj [Quasicategory D] {F : C ⊗ K ⟶ D} (hF : IsInvertibleFamily F)
    {z : (arrowsFrom F) _⦋0⦌} (hz : IsTerminalVertex F z) : IsFinalOver (arrowsProj F) z := by
  intro n σ τ hστ hlast
  let τd : Δ[n + 1] ⟶ D := τ ≫ fst D K
  let τk : Δ[n + 1] ⟶ K := τ ≫ snd D K
  let σc : (∂Δ[n + 1] : SSet.{u}) ⟶ C := σ ≫ arrowsFrom.base F ≫ fst C K
  let last := boundaryVertex.{u} n (Fin.last (n + 1))
  have hk : σ ≫ arrowsFrom.base F ≫ snd C K = ∂Δ[n + 1].ι ≫ τk := by
    have h := congrArg (· ≫ snd D K) hστ
    simpa only [Category.assoc, arrowsProj, lift_snd] using h
  have hd : σ ≫ arrowsFrom.π F = ∂Δ[n + 1].ι ≫ τd := by
    have h := congrArg (· ≫ fst D K) hστ
    simpa only [Category.assoc, arrowsProj, lift_fst] using h
  have hb : σ ≫ arrowsFrom.base F = lift σc (∂Δ[n + 1].ι ≫ τk) := by
    rw [← hk]
    exact CartesianMonoidalCategory.hom_ext _ _
      (by rw [lift_fst, Category.assoc]) (by rw [lift_snd, Category.assoc])
  let a : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ D :=
    lift (snd Δ[1] _) (fst Δ[1] _) ≫ arrowsFrom.homotopy σ
  obtain ⟨τc, l, hτc, hl, hl₀, hl₁⟩ := exists_terminal_arrow_boundary hF τd τk σc a
    (by rw [endMap_zero_swap, arrowsFrom.ι₀_homotopy, hb])
    (by rw [endMap_one_swap, arrowsFrom.ι₁_homotopy, hd])
    (by
      have hk' : τk.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) =
          ((arrowsFrom.base F).app _ z).2 := by
        rw [← hlast]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hk _) last).symm
      rw [hk', ← vertexArrow_app, hlast]
      have hc : σc.app _ last = ((arrowsFrom.base F).app _ z).1 := by
        rw [← hlast]
        rfl
      rw [hc]
      exact hz)
  let H : Δ[n + 1] ⊗ Δ[1] ⟶ D := lift (snd _ Δ[1]) (fst _ Δ[1]) ≫ l
  have hsw : ∀ (Y : SSet.{u}),
      lift (snd Δ[1] Y) (fst Δ[1] Y) ≫ lift (snd Y Δ[1]) (fst Y Δ[1]) = 𝟙 _ := fun Y => by
    rw [comp_lift, lift_fst, lift_snd, lift_fst_snd]
  have hH₀ : ι₀ ≫ H = lift τc τk ≫ F := by
    rw [← endMap_zero_swap, ← Category.assoc (lift (snd Δ[1] _) _), hsw, Category.id_comp, hl₀]
  have hH₁ : ι₁ ≫ H = τd := by
    rw [← endMap_one_swap, ← Category.assoc (lift (snd Δ[1] _) _), hsw, Category.id_comp, hl₁]
  refine ⟨arrowsFrom.mk (lift τc τk) H hH₀, arrowsFrom.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, arrowsFrom.mk_base, hb, comp_lift, hτc]
  · rw [arrowsFrom.homotopy_comp, arrowsFrom.homotopy_mk]
    refine (Eq.trans ?_ (congrArg (lift (snd _ Δ[1]) (fst _ Δ[1]) ≫ ·) hl)).trans ?_
    · rw [← Category.assoc, ← Category.assoc]
      rfl
    · rw [← Category.assoc]
      conv_rhs => rw [← Category.id_comp (arrowsFrom.homotopy σ)]
      rfl
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, arrowsProj, lift_fst, ← arrowsFrom.ι₁_homotopy,
        arrowsFrom.homotopy_mk, hH₁]
    · rw [Category.assoc, arrowsProj, lift_snd, ← Category.assoc, arrowsFrom.mk_base, lift_snd]

/-- A family of terminal arrows given on a simplicial subset with all the vertices extends. -/
theorem exists_arrowsSection_extension [Quasicategory D] {F : C ⊗ K ⟶ D}
    (hF : IsInvertibleFamily F) (A : (D ⊗ K).Subcomplex)
    (hA : ∀ x, x ∈ A.obj (op ⦋0⦌)) (s₀ : (A : SSet.{u}) ⟶ arrowsFrom F)
    (hs₀ : s₀ ≫ arrowsProj F = A.ι) (ht : ∀ x, IsTerminalVertex F (s₀.app _ x)) :
    ∃ s : D ⊗ K ⟶ arrowsFrom F, A.ι ≫ s = s₀ ∧ s ≫ arrowsProj F = 𝟙 _ :=
  IsFinalOver.exists_extension A hA s₀ (𝟙 _) (by rw [hs₀, Category.comp_id])
    fun _ _ _ _ => isFinalOver_arrowsProj hF (ht _)

/-- Terminal arrows at the vertices form a family. -/
theorem exists_arrowsSection [Quasicategory D] {F : C ⊗ K ⟶ D} (hF : IsInvertibleFamily F)
    (m : (D ⊗ K : SSet.{u}) _⦋0⦌ → (arrowsFrom F) _⦋0⦌) (hm : ∀ x, (arrowsProj F).app _ (m x) = x)
    (ht : ∀ x, IsTerminalVertex F (m x)) :
    ∃ s : D ⊗ K ⟶ arrowsFrom F, (∀ x, s.app _ x = m x) ∧ s ≫ arrowsProj F = 𝟙 _ :=
  IsFinalOver.exists_extension_vertices m (𝟙 _) hm fun _ _ _ => isFinalOver_arrowsProj hF (ht _)

/-- Two maps on the interval over a point agree when their edges do. -/
theorem pointCylinder_ext {X : SSet.{u}} {H H' : Δ[0] ⊗ Δ[1] ⟶ X}
    (h : arrowAt (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫ H) (stdSimplex.obj₀Equiv.symm 0) =
      arrowAt (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫ H') (stdSimplex.obj₀Equiv.symm 0)) :
    H = H' := by
  have key : ∀ G : Δ[0] ⊗ Δ[1] ⟶ X, G = snd _ _ ≫ SSet.yonedaEquiv.symm
      (arrowAt (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫ G) (stdSimplex.obj₀Equiv.symm 0)) :=
    fun G => by
    rw [arrowAt, Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc]
    conv_lhs => rw [← Category.id_comp G]
    refine congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rfl
  rw [key H, h, ← key H']

/-- A strongly final object over `d` is a terminal arrow. -/
theorem isTerminalArrow_of_isStronglyFinal {f : C ⟶ D} {d : D _⦋0⦌}
    (u : (overObjects f d) _⦋0⦌) (hu : IsStronglyFinal u) :
    IsTerminalArrow f ((overObjects.base f d).app _ u)
      (arrowAt (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫
        overObjects.homotopy (SSet.yonedaEquiv.symm u)) (stdSimplex.obj₀Equiv.symm 0)) := by
  intro n σ a ha₀ ha₁ hσ hα
  let α := arrowAt (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫
        overObjects.homotopy (SSet.yonedaEquiv.symm u)) (stdSimplex.obj₀Equiv.symm 0)
  have hαd : D.δ 0 α = d := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (overObjects.ι₁_homotopy (SSet.yonedaEquiv.symm u)) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0) |>.trans (const_app_zero d _))
    rw [← endMap_one_swap]
    exact δ_zero_arrowAt _ _
  rw [hαd] at ha₁ ⊢
  have hsw : ∀ (Y : SSet.{u}),
      lift (snd Δ[1] Y) (fst Δ[1] Y) ≫ lift (snd Y Δ[1]) (fst Y Δ[1]) = 𝟙 _ := fun Y => by
    rw [comp_lift, lift_fst, lift_snd, lift_fst_snd]
  let H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ D := lift (snd _ Δ[1]) (fst _ Δ[1]) ≫ a
  have hH₀ : ι₀ ≫ H = σ ≫ f := by
    rw [← endMap_zero_swap, ← Category.assoc (lift (snd Δ[1] _) _), hsw, Category.id_comp, ha₀]
  have hH₁ : ι₁ ≫ H = SSet.const d := by
    rw [← endMap_one_swap, ← Category.assoc (lift (snd Δ[1] _) _), hsw, Category.id_comp, ha₁]
  let g := overObjects.mk σ H hH₀ hH₁
  let last := boundaryVertex.{u} n (Fin.last (n + 1))
  have hg : g.app _ last = u := by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [SSet.yonedaEquiv_symm_zero, ← const_comp last g]
    refine overObjects.hom_ext ?_ (pointCylinder_ext ?_)
    · rw [Category.assoc, overObjects.mk_base, const_comp, hσ, ← const_comp,
        SSet.yonedaEquiv_symm_zero]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, arrowAt_swap_comp, const_app_zero,
        ← Category.assoc, hsw, Category.id_comp, hα]
  obtain ⟨τ, hτ⟩ := hu n g hg
  refine ⟨τ ≫ overObjects.base f d, lift (snd Δ[1] _) (fst Δ[1] _) ≫ overObjects.homotopy τ,
    ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hτ, overObjects.mk_base]
  · have h := congrArg (fun φ => lift (snd Δ[1] _) (fst Δ[1] _) ≫ overObjects.homotopy φ) hτ
    simp only [overObjects.homotopy_comp] at h
    refine (Eq.trans ?_ (h.trans (congrArg (lift (snd Δ[1] _) (fst Δ[1] _) ≫ ·)
      (overObjects.homotopy_mk σ H hH₀ hH₁)))).trans ?_
    · rfl
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ a) (hsw _)).trans (Category.id_comp a))
  · rw [endMap_zero_swap, overObjects.ι₀_homotopy]
  · rw [endMap_one_swap, overObjects.ι₁_homotopy]

end InfinityCat
