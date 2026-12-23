import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.AlgebraicTopology.SimplicialSet.UnitSquare
import Canon.Lemmas.SSet.NerveSquare

/-!
# Squares of terminal objects are pullbacks

In a quasicategory a cone whose apex and diagram consist of terminal objects is a limit cone, since
all the simplices that are new in an extension of a boundary of such cones end at terminal objects.
So a square all whose corners are terminal is a pullback.

## Main results

* `InfinityCat.isFinalCone_of_isHomTerminal`: cones of terminal objects are final.
* `InfinityCat.isPullbackSquare_map_of_isHomTerminal`: squares of terminal objects are pullbacks.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}}

/-- A cone with terminal apex over a diagram of terminal objects is final over its diagram. -/
theorem isFinalCone_of_isHomTerminal [Quasicategory C] {L : SSet.{u}} (h : L ⊗ Δ[1] ⟶ C)
    (x : C _⦋0⦌) (hx : IsHomTerminal C x)
    (hh : ∀ l, IsHomTerminal C ((ι₁ ≫ h).app (op ⦋0⦌) l)) : IsFinalCone h x := by
  intro n G e h₀ h₁ _ he
  obtain ⟨w, hw⟩ := (isStronglyFinal_iff_isHomTerminal x).2 hx n e he
  obtain ⟨g, hg⟩ := exists_hom_boundaryInterval (snd L (Δ[n + 1] : SSet.{u}) ≫ w)
    (fst L Δ[n + 1] ≫ ι₁ ≫ h)
  let S : (L ⊗ Δ[n + 1]).Subcomplex := (⊤ : L.Subcomplex).prod ∂Δ[n + 1]
  let U : ((L ⊗ Δ[n + 1]) ⊗ Δ[1]).Subcomplex := S.unionProd ∂Δ[1]
  let q : (S : SSet.{u}) ⟶ L ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (S.ι ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _)
      (by rintro k _ ⟨y, rfl⟩; exact y.2.2))
  obtain ⟨f, hfg, hfG⟩ : ∃ f : (U : SSet.{u}) ⟶ C,
      Subcomplex.unionProd.ι₁ S ∂Δ[1] ≫ f = g ∧
        Subcomplex.unionProd.ι₂ S ∂Δ[1] ≫ f = q ▷ Δ[1] ≫ G := by
    have sq := Subcomplex.unionProd.isPushout S (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
    refine ⟨sq.desc g (q ▷ Δ[1] ≫ G) ?_, sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
    ext k ⟨y, s⟩
    refine (hg k (y.1, s)).trans ?_
    obtain hs | hs : SSet.stdSimplex.asOrderHom s.1 0 = 0 ∨
        SSet.stdSimplex.asOrderHom s.1 0 = 1 := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) _
    all_goals
      have hs' : ∀ i, SSet.stdSimplex.asOrderHom s.1 i = SSet.stdSimplex.asOrderHom s.1 0 :=
        fun i ↦ by
          by_contra hne
          refine s.2 fun z ↦ ?_
          rcases (show z = SSet.stdSimplex.asOrderHom s.1 i ∨
            z = SSet.stdSimplex.asOrderHom s.1 0 by omega) with hz | hz
          · exact ⟨i, hz.symm⟩
          · exact ⟨0, hz.symm⟩
    · rw [if_pos hs]
      refine (congrArg (fun φ ↦ φ.app k ⟨y.1.2, y.2.2⟩) hw).trans ?_
      refine (congrArg (fun φ ↦ φ.app k (q.app k y)) h₀).symm.trans ?_
      exact congrArg (fun z ↦ G.app k (q.app k y, z))
        (SSet.stdSimplex.ext _ _ fun i ↦ ((hs' i).trans hs).symm)
    · rw [if_neg (by rw [hs]; exact Fin.zero_ne_one.symm)]
      refine (congrArg (fun φ ↦ φ.app k (q.app k y)) h₁).symm.trans ?_
      exact congrArg (fun z ↦ G.app k (q.app k y, z))
        (SSet.stdSimplex.ext _ _ fun i ↦ ((hs' i).trans hs).symm)
  have hA : ∀ b : ((L ⊗ Δ[n + 1]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌, b ∈ U.obj (op ⦋0⦌) := fun b ↦
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by
      rw [boundary_obj_eq_univ 0 1 Nat.one_pos]
      exact Set.mem_univ _))
  obtain ⟨F, hF⟩ := exists_extension_of_isStronglyFinal U hA f fun m b _ hb ↦ by
    obtain ⟨hbs, -⟩ := not_or.1 fun e => hb ((Subcomplex.mem_unionProd_iff _ _ b).2 e)
    have hlast := last_of_notMem_boundary (n := 0) b.2 hbs
    refine (isStronglyFinal_iff_isHomTerminal _).2 ?_
    let v := ((L ⊗ Δ[n + 1]) ⊗ Δ[1]).map
      (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b
    have hv : v.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 1 Nat.one_pos]
      exact Set.mem_univ _
    have hfv : f.app _ ⟨v, hA v⟩ = g.app _ (v.1, ⟨v.2, hv⟩) :=
      congrArg (fun φ ↦ φ.app (op ⦋0⦌) (v.1, ⟨v.2, hv⟩)) hfg
    refine Eq.mpr (congrArg (IsHomTerminal C) (hfv.trans (hg _ _))) ?_
    have h1 : SSet.stdSimplex.asOrderHom v.2 0 = 1 := hlast
    rw [if_neg (by rw [h1]; exact Fin.zero_ne_one.symm)]
    exact hh _
  refine ⟨F, w, ?_, hw, ?_, ?_⟩
  · ext k y
    obtain ⟨⟨l, z⟩, s⟩ := y
    have hS : ((l, z.1) : (L ⊗ Δ[n + 1]).obj k) ∈ S.obj k := ⟨trivial, z.2⟩
    refine (congrArg (fun φ ↦ φ.app k ((Subcomplex.unionProd.ι₂ S ∂Δ[1]).app k
      (⟨(l, z.1), hS⟩, s))) hF).trans ?_
    exact congrArg (fun φ ↦ φ.app k (⟨(l, z.1), hS⟩, s)) hfG
  · ext k y
    let s₀ := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :
      L ⊗ Δ[n + 1] ⟶ Δ[1]).app k y
    have hs : s₀ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k := fun h ↦ by
      obtain ⟨i, hi⟩ := h 1
      exact absurd hi Fin.zero_ne_one
    refine (congrArg (fun φ ↦ φ.app k ((Subcomplex.unionProd.ι₁ S ∂Δ[1]).app k
      (y, ⟨s₀, hs⟩))) hF).trans ?_
    refine (congrArg (fun φ ↦ φ.app k (y, ⟨s₀, hs⟩)) hfg).trans ((hg _ _).trans (if_pos rfl))
  · ext k y
    let s₁ := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :
      L ⊗ Δ[n + 1] ⟶ Δ[1]).app k y
    have hs : s₁ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k := fun h ↦ by
      obtain ⟨i, hi⟩ := h 0
      exact absurd hi Fin.zero_ne_one.symm
    refine (congrArg (fun φ ↦ φ.app k ((Subcomplex.unionProd.ι₁ S ∂Δ[1]).app k
      (y, ⟨s₁, hs⟩))) hF).trans ?_
    refine (((congrArg (fun φ ↦ φ.app k (y, ⟨s₁, hs⟩)) hfg).trans (hg _ _))).trans (if_neg ?_)
    exact (Fin.zero_ne_one (n := 0)).symm

/-- The squares of a cone are those of its cylinder, with the two factors exchanged. -/
theorem coneSquare_eq_coneCylinder {K : SSet.{u}} {p : K ⟶ C} (c : (coneSpace p) _⦋0⦌)
    (e : Δ[1] ⟶ K) : coneSquare c e = lift (snd _ _ ≫ e) (fst _ _) ≫ coneCylinder c := by
  have hl : SSet.yonedaEquiv.symm (coneLegs c) =
      SSet.yonedaEquiv.symm c ≫ pullback.fst _ _ :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl)
  unfold coneSquare
  refine ((congrArg (fun t ↦ uncurry (lift e _ ≫ uncurry t)) hl).trans
    (uncurry_natural_left _ _)).trans ?_
  ext k x
  exact congrArg (fun z ↦ (uncurry (uncurry (SSet.yonedaEquiv.symm c ≫ pullback.fst _ _))).app k
    (x.1, (e.app k x.2, z))) (SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)

/-- The map of the product of the cospan shape and the interval to the square: the apex goes to
the corner `(0, 0)` and the cospan to `(1, 0)`, `(0, 1)` and their common end `(1, 1)`. -/
noncomputable def cospanCylinderToSquare :
    (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] where
  app m := ↾fun x ↦
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      { toFun i := if SSet.stdSimplex.asOrderHom x.2 i = 0 ∨
            SSet.stdSimplex.asOrderHom x.1.1 i = 1 then 0 else 1
        monotone' i j hij := by
          have h₁ := (SSet.stdSimplex.asOrderHom x.1.1).monotone hij
          have h₂ := (SSet.stdSimplex.asOrderHom x.2).monotone hij
          dsimp only
          split_ifs with hi hj hj
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso
            obtain hj | hj := hj
            · exact hi (Or.inl (le_antisymm (hj ▸ h₂) (Fin.zero_le _)))
            · refine x.1.2 (Set.eq_univ_iff_forall.2 fun z ↦ ?_)
              have hi' : SSet.stdSimplex.asOrderHom x.1.1 i = 0 :=
                (by decide : ∀ a b : Fin 3, a ≤ b → b = 1 → a ≠ 1 → a = 0) _ _ h₁ hj
                  fun e ↦ hi (Or.inr e)
              fin_cases z
              exacts [Or.inl ⟨i, hi'⟩, Or.inl ⟨j, hj⟩, Or.inr rfl]
          · exact le_rfl }),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      { toFun i := if SSet.stdSimplex.asOrderHom x.2 i = 0 ∨
            SSet.stdSimplex.asOrderHom x.1.1 i = 0 then 0 else 1
        monotone' i j hij := by
          have h₁ := (SSet.stdSimplex.asOrderHom x.1.1).monotone hij
          have h₂ := (SSet.stdSimplex.asOrderHom x.2).monotone hij
          dsimp only
          split_ifs with hi hj hj
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso
            obtain hj | hj := hj
            · exact hi (Or.inl (le_antisymm (hj ▸ h₂) (Fin.zero_le _)))
            · exact hi (Or.inr (le_antisymm (hj ▸ h₁) (Fin.zero_le _)))
          · exact le_rfl }))
  naturality _ _ _ := rfl

/-- **A square of terminal objects is a pullback.** -/
theorem isPullbackSquare_map_of_isHomTerminal [Quasicategory C] (s : Δ[1] ⊗ Δ[1] ⟶ C)
    (hs : ∀ i j, IsHomTerminal C (s.app _ (unitSquareVertex i j))) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) := by
  have hv : ∀ q, IsHomTerminal C (s.app (op ⦋0⦌) q) := fun q ↦ by
    obtain ⟨a, b⟩ := q
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective a
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b
    exact hs i j
  have h₀ : ι₀ ≫ cospanCylinderToSquare ≫ s =
      SSet.const (s.app _ (unitSquareVertex 0 0)) := by
    rw [← const_comp, ← Category.assoc]
    congr 1
  have h₁ : ι₁ ≫ cospanCylinderToSquare ≫ s =
      hornCospan ((unitSquareEdge 1 0 1 1).map s) ((unitSquareEdge 0 1 1 1).map s) := by
    apply horn₂₂.isPushout.hom_ext
    · rw [hornCospan, IsPushout.inl_desc]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (s.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
        (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
    · rw [hornCospan, IsPushout.inr_desc]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (s.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
        (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
  obtain ⟨c, hc, hca⟩ := exists_coneCylinder_eq _ _ h₀ h₁
  refine ⟨c, ?_, ?_, ?_, ?_, (isLimitCone_iff_isFinalCone c).2
    (isFinalCone_of_isHomTerminal _ _ (by rw [hca]; exact hv _) fun l ↦ by
      rw [hc]; exact hv _)⟩
  all_goals
    rw [coneSquare_eq_coneCylinder, hc, squareTriangle, SSet.yonedaEquiv_comp]
    first
      | exact congrArg (s.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
          (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
      | (refine Eq.trans ?_ (NatTrans.naturality_apply s (SimplexCategory.σ (0 : Fin 2)).op _)
         exact congrArg (s.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
          (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)))

end InfinityCat
