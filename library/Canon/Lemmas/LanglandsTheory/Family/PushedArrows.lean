import Canon.Lemmas.LanglandsTheory.Family.SquareCompletion

/-!
# Initial arrows over an edge from initial arrows of a fibre

An arrow over an edge of the base factors through a coCartesian edge with the same start followed
by an arrow of the fibre at the end.  When that second arrow is strongly initial among the arrows
from its start to values in the fibre, the arrow is strongly initial among those over the same
edge: families of arrows are pushed along the coCartesian edge, filled in the fibre and composed
again.

See more: Lurie, *Higher topos theory*, Proposition 2.4.4.2.

## Main results

* `LanglandsTheory.SquareCompletion.isStronglyInitial_arrowVertex_of_pushed`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.underObjects

noncomputable section

namespace LanglandsTheory.SquareCompletion

variable {C D S : SSet.{u}} {π : C ⟶ S} {R : D ⟶ C}

variable (π R) in
/-- The map between the parts over a vertex of the base. -/
abbrev fibreRestriction (s : S _⦋0⦌) :
    (InfinityCat.fibre (R ≫ π) s : SSet.{u}) ⟶ (InfinityCat.fibre π s : SSet.{u}) :=
  Subcomplex.lift ((InfinityCat.fibre (R ≫ π) s).ι ≫ R)
    (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans (fibre_ι_comp _ _)))

/-- The vertices of the triangle at the times of a square: the end at the end of the second
parameter, else the first parameter. -/
def pushTime : Fin 2 × Fin 2 →o Fin 3 where
  toFun x := if x.2 = 1 then 2 else x.1.castSucc
  monotone' := by
    intro x y h
    revert x y
    decide

/-- The square of a triangle. -/
abbrev pushSquare (t : C _⦋2⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  mapOfPair pushTime ≫ SSet.yonedaEquiv.symm t

/-- The base of the square of a triangle over a degenerate one. -/
theorem pushSquare_comp {t : C _⦋2⦌} {e : S _⦋1⦌} (ht : π.app _ t = S.σ 1 e) :
    pushSquare t ≫ π = mapOfPair maxTime ≫ SSet.yonedaEquiv.symm e := by
  rw [pushSquare, Category.assoc, SSet.yonedaEquiv_symm_comp, ht]
  have key : (mapOfPair pushTime : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 1 =
      mapOfPair maxTime := by
    ext Δ x
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change Fin.predAbove 1 (if stdSimplex.asOrderHom x.2 i = 1 then 2 else
      (stdSimplex.asOrderHom x.1 i).castSucc) =
        max (stdSimplex.asOrderHom x.1 i) (stdSimplex.asOrderHom x.2 i)
    generalize stdSimplex.asOrderHom x.1 i = a
    generalize stdSimplex.asOrderHom x.2 i = b
    revert a b
    decide
  rw [← key, Category.assoc]
  refine congrArg (mapOfPair pushTime ≫ ·) (SSet.yonedaEquiv.injective ?_)
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rw [← SSet.yonedaEquiv_comp, stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]

variable (t : C _⦋2⦌)

/-- At the start of the second parameter the square is the first edge. -/
theorem pushSquare_zero (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) :
    (pushSquare t).app Δ (s, endSimplex Δ 0) = (SSet.yonedaEquiv.symm (C.δ 2 t)).app Δ s := by
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm]
  refine congrArg ((SSet.yonedaEquiv.symm t).app Δ) (SSet.stdSimplex.ext _ _ fun i => ?_)
  change (if (0 : Fin 2) = 1 then (2 : Fin 3) else (stdSimplex.asOrderHom s i).castSucc) =
    Fin.succAbove 2 (stdSimplex.asOrderHom s i)
  generalize stdSimplex.asOrderHom s i = a
  revert a
  decide

/-- At the start of the first parameter the square is the long edge. -/
theorem pushSquare_start (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) :
    (pushSquare t).app Δ (endSimplex Δ 0, s) = (SSet.yonedaEquiv.symm (C.δ 1 t)).app Δ s := by
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm]
  refine congrArg ((SSet.yonedaEquiv.symm t).app Δ) (SSet.stdSimplex.ext _ _ fun i => ?_)
  change (if stdSimplex.asOrderHom s i = 1 then (2 : Fin 3) else (0 : Fin 2).castSucc) =
    Fin.succAbove 1 (stdSimplex.asOrderHom s i)
  generalize stdSimplex.asOrderHom s i = a
  revert a
  decide

/-- At the end of the first parameter the square is the last edge. -/
theorem pushSquare_end (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) :
    (pushSquare t).app Δ (endSimplex Δ 1, s) = (SSet.yonedaEquiv.symm (C.δ 0 t)).app Δ s := by
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm]
  refine congrArg ((SSet.yonedaEquiv.symm t).app Δ) (SSet.stdSimplex.ext _ _ fun i => ?_)
  change (if stdSimplex.asOrderHom s i = 1 then (2 : Fin 3) else (1 : Fin 2).castSucc) =
    Fin.succAbove 0 (stdSimplex.asOrderHom s i)
  generalize stdSimplex.asOrderHom s i = a
  revert a
  decide

variable {c : C _⦋0⦌} {d : D _⦋0⦌} {θ : Edge c (R.app _ d)}

/-- The arrows over the image of `θ` lie over it. -/
theorem homotopy_comp_of_arrowsOverEdge {T : SSet.{u}}
    (f : T ⟶ (arrowsOverEdge π θ : SSet.{u})) :
    homotopy (f ≫ (arrowsOverEdge π θ).ι) ≫ π = snd _ _ ≫ baseEdge π θ := by
  have e : (f ≫ (arrowsOverEdge π θ).ι) ≫ imageArrows π R c =
      SSet.const (ofEdge θ) ≫ imageArrows π R c := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.const_comp]
  have key : ∀ g : T ⟶ underObjects R c, homotopy (g ≫ imageArrows π R c) = homotopy g ≫ π :=
    fun g => by
      rw [homotopy_comp, homotopy_mk, ← Category.assoc, ← homotopy_comp, Category.comp_id]
  exact (key _).symm.trans ((congrArg homotopy e).trans
    ((key _).trans (homotopy_const_ofEdge_comp π θ)))

omit t in
/-- A map to the arrows from `c` to values is that of an edge at a point when its object and its
arrow there are. -/
theorem app_eq_ofEdge {C₁ D₁ T : SSet.{u}} {G : D₁ ⟶ C₁} {x : C₁ _⦋0⦌} {y : D₁ _⦋0⦌}
    (η : Edge x (G.app _ y)) (g : T ⟶ D₁) (H : T ⊗ Δ[1] ⟶ C₁) (h₀ : ι₀ ≫ H = SSet.const x)
    (h₁ : ι₁ ≫ H = g ≫ G) (v : T _⦋0⦌) (hg : g.app _ v = y)
    (hH : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ T) ▷ Δ[1] ≫ H =
      snd _ _ ≫ SSet.yonedaEquiv.symm η.edge) :
    (mk g H h₀ h₁).app _ v = ofEdge η := by
  refine SSet.yonedaEquiv.symm.injective ?_
  have e : ∀ w : (underObjects G x) _⦋0⦌,
      SSet.yonedaEquiv.symm w = (SSet.const w : (Δ[0] : SSet.{u}) ⟶ _) := fun w =>
    SSet.yonedaEquiv_symm_zero w
  rw [e, e, ← SSet.const_comp v]
  refine underObjects.hom_ext ?_ ?_
  · rw [Category.assoc, mk_base, SSet.const_comp, hg]
    exact ((SSet.const_comp _ _).trans (congrArg SSet.const (base_ofEdge η))).symm
  · exact ((homotopy_comp _ _).trans ((congrArg (_ ≫ ·) (homotopy_mk g H h₀ h₁)).trans hH)).trans
      (homotopy_const_ofEdge η _).symm

section Lifts

omit t

variable {X Y : SSet.{u}}

/-- Equal maps have equal values. -/
theorem app_congr {f g : X ⟶ Y} (h : f = g) (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ) :
    f.app Δ x = g.app Δ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) x

variable [InnerFibration π] {T : SSet.{u}} {Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
  {e : (Δ[1] : SSet.{u}) ⟶ C}

/-- The base of a family of squares. -/
abbrev squareBase (π : C ⟶ S) (Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1]) ⟶ S :=
  lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ Q ≫ π

variable (hQ₀ : ∀ (Δ : SimplexCategoryᵒᵖ) (τ : (Δ[1] : SSet.{u}).obj Δ),
    Q.app Δ (endSimplex Δ 0, τ) = e.app Δ τ)
  (hQ₁ : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ),
    Q.app Δ (s, endSimplex Δ 1) = e.app Δ (endSimplex Δ 1))

include hQ₀ hQ₁

/-- Arrows over the image of `e` pushed along the first side of a square, which is the given
square at a point. -/
theorem exists_pushedFamily
    (hco : IsCoCartesianEdge π
      (Q.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), endSimplex (op ⦋1⦌) 0)))
    (v : T _⦋0⦌) (F : T ⟶ D) (h : T ⊗ Δ[1] ⟶ C) (hπ : h ≫ π = snd _ _ ≫ e ≫ π)
    (hh₀ : ι₀ ≫ h = SSet.const c) (hh₁ : ι₁ ≫ h = F ≫ R)
    (hv : ∀ (Δ : SimplexCategoryᵒᵖ) (s y : (Δ[1] : SSet.{u}).obj Δ),
      h.app Δ ((SSet.const v : (Δ[1] : SSet.{u}) ⟶ T).app Δ y, s) = e.app Δ s) :
    ∃ l : (Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1]) ⟶ C, l ≫ π = squareBase π Q T ∧
      atTimeMap 0 (T ⊗ Δ[1]) ≫ l = h ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) (x : T.obj Δ),
        l.app Δ (s, (x, endSimplex Δ 0)) = Q.app Δ (s, endSimplex Δ 0)) ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) (x : T.obj Δ),
        l.app Δ (s, (x, endSimplex Δ 1)) = R.app Δ (F.app Δ x)) ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (s τ y : (Δ[1] : SSet.{u}).obj Δ),
        l.app Δ (s, ((SSet.const v : (Δ[1] : SSet.{u}) ⟶ T).app Δ y, τ)) = Q.app Δ (s, τ) := by
  let V : T.Subcomplex := Subcomplex.ofSimplex v
  let S₁ : ((Δ[1] : SSet.{u}) ⊗ T).Subcomplex := V.preimage (snd _ _)
  have hV : ∀ {Δ : SimplexCategoryᵒᵖ} {z : T.obj Δ}, z ∈ V.obj Δ → ∀ y : (Δ[1] : SSet.{u}).obj Δ,
      z = (SSet.const v : (Δ[1] : SSet.{u}) ⟶ T).app Δ y := fun {Δ z} hz y => by
    obtain ⟨φ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
    obtain rfl := Subsingleton.elim φ (SimplexCategory.const _ _ 0)
    rfl
  have hend : ∀ (Δ : SimplexCategoryᵒᵖ) (x : T.obj Δ),
      h.app Δ (x, endSimplex Δ 1) = R.app Δ (F.app Δ x) := fun Δ x => app_congr hh₁ Δ x
  obtain ⟨G, hGp, hG₀, hG₁, hGS⟩ := exists_glued S₁
    (lift (fst _ _ ≫ S₁.ι ≫ fst _ _) (snd _ _) ≫ Q)
    (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Q)
    (snd _ _ ≫ F ≫ R) (π := π)
    (by ext Δ ⟨⟨s, z⟩, hz⟩; rfl)
    (by
      ext Δ ⟨⟨s, z⟩, hz⟩
      change Q.app Δ (s, endSimplex Δ 1) = R.app Δ (F.app Δ z)
      obtain rfl : z = _ := hV (show z ∈ V.obj Δ from hz) s
      exact ((hQ₁ Δ s).trans (hv Δ (endSimplex Δ 1) s).symm).trans (hend Δ _))
    (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ Q ≫ π)
    (by ext Δ ⟨⟨⟨s, z⟩, hz⟩, τ⟩; rfl)
    (by ext Δ ⟨s, z⟩; rfl)
    (by
      ext Δ ⟨s, z⟩
      change π.app Δ (R.app Δ (F.app Δ z)) = π.app Δ (Q.app Δ (s, endSimplex Δ 1))
      rw [← hend, hQ₁]
      exact app_congr hπ Δ ((z, endSimplex Δ 1) : (T ⊗ (Δ[1] : SSet.{u})).obj Δ))
  let A : (T ⊗ (Δ[1] : SSet.{u})).Subcomplex := V.unionProd ∂Δ[1]
  have hA : ∀ k : (T ⊗ (Δ[1] : SSet.{u})) _⦋0⦌, k ∈ A.obj (op ⦋0⦌) := fun k =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  let g : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ C :=
    Subcomplex.lift (lift (lift (fst _ _) (snd _ _ ≫ A.ι ≫ fst _ _)) (snd _ _ ≫ A.ι ≫ snd _ _))
      (by
        rintro Δ _ ⟨z, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2
          ((Subcomplex.mem_unionProd_iff _ _ _).1 z.2.2)) ≫ G
  obtain ⟨l, hlA, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := π) A hA g h (squareBase π Q T)
    (by
      ext Δ ⟨⟨z, τ⟩, hz⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with hb | hb
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hb
        obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hG₀ Δ _ rfl).trans (Eq.trans ?_ (app_congr hh₀ Δ z).symm)
          exact ((hQ₀ Δ _).trans (hv Δ (endSimplex Δ 0) (endSimplex Δ 0)).symm).trans
            (app_congr hh₀ Δ _)
        · exact (hG₁ Δ _ rfl).trans (hend Δ z).symm
      · refine (hGS Δ ⟨((endSimplex Δ 0, z), τ), (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inr hb)⟩ hb).trans ?_
        obtain rfl : z = _ := hV hb τ
        exact (hQ₀ Δ τ).trans (hv Δ τ τ).symm)
    (by rw [Category.assoc, hGp]; rfl)
    (by
      ext Δ ⟨z, τ⟩
      refine (app_congr hπ Δ ((z, τ) : (T ⊗ (Δ[1] : SSet.{u})).obj Δ)).trans ?_
      exact congrArg (π.app Δ) (hQ₀ Δ τ).symm)
    fun m b _ hb => by
      have hs : b.2 0 = 0 := (endpoints_of_notMem_boundary fun hh =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hh))).1
      refine (congrArg (IsCoCartesianEdge π) ?_).mpr hco
      refine ((SSet.yonedaEquiv_comp _ g).trans
        (congrArg (g.app _) (yonedaEquiv_lift_id_const _))).trans ?_
      exact hG₀ (op ⦋1⦌) _ (SSet.stdSimplex.ext _ _ fun i => hs)
  have hlA' : ∀ {Δ : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj Δ) (z : (A : SSet.{u}).obj Δ),
      l.app Δ (s, z.1) = g.app Δ (s, z) := fun {Δ} s z =>
    app_congr hlA Δ ((s, z) : ((Δ[1] : SSet.{u}) ⊗ (A : SSet.{u})).obj Δ)
  refine ⟨l, hlp, hl₀, fun Δ s x => (hlA' s ⟨_, mem_unionProd_endSimplex V x 0⟩).trans
      (hG₀ Δ _ rfl),
    fun Δ s x => (hlA' s ⟨_, mem_unionProd_endSimplex V x 1⟩).trans (hG₁ Δ _ rfl),
    fun Δ s τ y => ?_⟩
  have hm : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ T).app Δ y ∈ V.obj Δ :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩
  exact (hlA' s ⟨(_, τ), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hm)⟩).trans
    (hGS Δ ⟨((s, _), τ), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hm)⟩ hm)

/-- Arrows of the end composed with the first side of a square, relative to squares on a part. -/
theorem exists_composedFamily [Quasicategory S] (A : T.Subcomplex) (F : T ⟶ D)
    (k : T ⊗ Δ[1] ⟶ C)
    (l : (Δ[1] : SSet.{u}) ⊗ ((A : SSet.{u}) ⊗ Δ[1]) ⟶ C) (hlp : l ≫ π = squareBase π Q A)
    (hl₀ : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) (x : (A : SSet.{u}).obj Δ),
      l.app Δ (s, (x, endSimplex Δ 0)) = Q.app Δ (s, endSimplex Δ 0))
    (hl₁ : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) (x : (A : SSet.{u}).obj Δ),
      l.app Δ (s, (x, endSimplex Δ 1)) = R.app Δ (F.app Δ x.1))
    (hkl : A.ι ▷ Δ[1] ≫ k = atTimeMap 1 _ ≫ l)
    (hkπ : ∀ (Δ : SimplexCategoryᵒᵖ) (x : T.obj Δ) (τ : (Δ[1] : SSet.{u}).obj Δ),
      π.app Δ (k.app Δ (x, τ)) = π.app Δ (Q.app Δ (endSimplex Δ 1, τ)))
    (hQe : ∀ (Δ : SimplexCategoryᵒᵖ) (τ : (Δ[1] : SSet.{u}).obj Δ),
      π.app Δ (Q.app Δ (endSimplex Δ 1, τ)) = π.app Δ (e.app Δ (endSimplex Δ 1)))
    (he₀ : ∀ Δ : SimplexCategoryᵒᵖ, ∀ x : T.obj Δ,
      (SSet.const c : T ⟶ C).app Δ x = e.app Δ (endSimplex Δ 0))
    (hk₀ : ∀ (Δ : SimplexCategoryᵒᵖ) (x : T.obj Δ),
      k.app Δ (x, endSimplex Δ 0) = Q.app Δ (endSimplex Δ 1, endSimplex Δ 0))
    (hk₁ : ι₁ ≫ k = F ≫ R) :
    ∃ h : T ⊗ Δ[1] ⟶ C, h ≫ π = snd _ _ ≫ e ≫ π ∧ ι₀ ≫ h = SSet.const c ∧
      ι₁ ≫ h = F ≫ R ∧ A.ι ▷ Δ[1] ≫ h = atTimeMap 0 _ ≫ l := by
  let S₂ : ((Δ[1] : SSet.{u}) ⊗ T).Subcomplex := A.preimage (snd _ _)
  let toA : (S₂ : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (S₂.ι ≫ snd _ _) (by rintro Δ _ ⟨x, rfl⟩; exact x.2)
  have hend : ∀ (Δ : SimplexCategoryᵒᵖ) (x : T.obj Δ),
      k.app Δ (x, endSimplex Δ 1) = R.app Δ (F.app Δ x) := fun Δ x => app_congr hk₁ Δ x
  obtain ⟨G, hGp, hG₀, hG₁, hGS⟩ := exists_glued S₂
    (lift (fst _ _ ≫ S₂.ι ≫ fst _ _) (lift (fst _ _ ≫ toA) (snd _ _)) ≫ l)
    (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Q)
    (snd _ _ ≫ F ≫ R) (π := π)
    (by ext Δ ⟨⟨s, z⟩, hz⟩; exact hl₀ Δ s ⟨z, hz⟩)
    (by ext Δ ⟨⟨s, z⟩, hz⟩; exact hl₁ Δ s ⟨z, hz⟩)
    (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ Q ≫ π)
    (by
      ext Δ ⟨⟨⟨s, z⟩, hz⟩, τ⟩
      exact app_congr hlp Δ
        ((s, (⟨z, hz⟩, τ)) : ((Δ[1] : SSet.{u}) ⊗ ((A : SSet.{u}) ⊗ Δ[1])).obj Δ))
    (by ext Δ ⟨s, z⟩; rfl)
    (by
      ext Δ ⟨s, z⟩
      change π.app Δ (R.app Δ (F.app Δ z)) = π.app Δ (Q.app Δ (s, endSimplex Δ 1))
      rw [← hend, hkπ, hQe, hQ₁])
  let A₂ : (T ⊗ (Δ[1] : SSet.{u})).Subcomplex := A.unionProd ∂Δ[1]
  have hA₂ : ∀ x : (T ⊗ (Δ[1] : SSet.{u})) _⦋0⦌, x ∈ A₂.obj (op ⦋0⦌) := fun x =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  let g : (Δ[1] : SSet.{u}) ⊗ (A₂ : SSet.{u}) ⟶ C :=
    Subcomplex.lift (lift (lift (fst _ _) (snd _ _ ≫ A₂.ι ≫ fst _ _)) (snd _ _ ≫ A₂.ι ≫ snd _ _))
      (by
        rintro Δ _ ⟨z, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2
          ((Subcomplex.mem_unionProd_iff _ _ _).1 z.2.2)) ≫ G
  obtain ⟨L, hLA, -, hLp⟩ := exists_lift_homotopy_one (p := π) A₂ hA₂ g k (squareBase π Q T)
    (by
      ext Δ ⟨⟨z, τ⟩, hz⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with hb | hb
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hb
        obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · exact (hG₀ Δ _ rfl).trans (hk₀ Δ z).symm
        · exact (hG₁ Δ _ rfl).trans (hend Δ z).symm
      · refine (hGS Δ ⟨((endSimplex Δ 1, z), τ), (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inr hb)⟩ hb).trans ?_
        exact (app_congr hkl Δ ((⟨z, hb⟩, τ) : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ)).symm)
    (by rw [Category.assoc, hGp]; rfl)
    (by ext Δ ⟨z, τ⟩; exact hkπ Δ z τ)
    fun m b _ hb => by
      have hs : b.2 (Fin.last (m + 1)) = 1 := (endpoints_of_notMem_boundary fun hh =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hh))).2
      let z₁ : T _⦋0⦌ := T.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1
      refine ⟨(Edge.InvStruct.invStructId (R.app _ (F.app _ z₁))).ofEq ?_⟩
      refine Eq.trans ?_ ((SSet.yonedaEquiv_comp _ g).trans
        (congrArg (g.app _) (yonedaEquiv_lift_id_const _))).symm
      refine ((hG₁ (op ⦋1⦌) _ (SSet.stdSimplex.ext _ _ fun i => hs)).trans ?_).symm
      exact ((congrArg (R.app _) (σ_naturality_apply F 0 z₁)).trans (σ_naturality_apply R 0 _))
  have hLA' : ∀ {Δ : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj Δ)
      (z : (A₂ : SSet.{u}).obj Δ), L.app Δ (s, z.1) = g.app Δ (s, z) := fun {Δ} s z =>
    app_congr hLA Δ ((s, z) : ((Δ[1] : SSet.{u}) ⊗ (A₂ : SSet.{u})).obj Δ)
  refine ⟨atTimeMap 0 _ ≫ L, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hLp]
    ext Δ ⟨z, τ⟩
    exact congrArg (π.app Δ) (hQ₀ Δ τ)
  · ext Δ z
    exact (hLA' _ ⟨_, mem_unionProd_endSimplex A z 0⟩).trans
      ((hG₀ Δ _ rfl).trans ((hQ₀ Δ _).trans (he₀ Δ z).symm))
  · ext Δ z
    exact (hLA' _ ⟨_, mem_unionProd_endSimplex A z 1⟩).trans (hG₁ Δ _ rfl)
  · ext Δ ⟨⟨z, hz⟩, τ⟩
    exact (hLA' (endSimplex Δ 0) ⟨(z, τ), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr hz)⟩).trans (hGS Δ ⟨((endSimplex Δ 0, z), τ),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz)⟩ hz)

end Lifts

variable {t} [InnerFibration π] [Quasicategory S] {s₁ : S _⦋0⦌}

omit [InnerFibration π] [Quasicategory S] in
/-- The image of the last edge of a triangle over a degenerate one is constant at the end. -/
theorem comp_pushSquare_end (ht : π.app _ t = S.σ 1 (π.app _ θ.edge)) (Δ : SimplexCategoryᵒᵖ)
    (τ : (Δ[1] : SSet.{u}).obj Δ) :
    π.app Δ ((pushSquare t).app Δ (endSimplex Δ 1, τ)) =
      π.app Δ ((SSet.yonedaEquiv.symm θ.edge).app Δ (endSimplex Δ 1)) := by
  refine (app_congr (pushSquare_comp ht) Δ
    ((endSimplex Δ 1, τ) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj Δ)).trans ?_
  refine Eq.trans ?_ (app_congr (SSet.yonedaEquiv_symm_comp θ.edge π) Δ (endSimplex Δ 1)).symm
  exact congrArg ((SSet.yonedaEquiv.symm (π.app _ θ.edge)).app Δ)
    (SSet.stdSimplex.ext _ _ fun _ => max_eq_left (Fin.le_last _))

omit [InnerFibration π] [Quasicategory S] in
/-- The corner at the two ends is the end of the long edge. -/
theorem pushSquare_corner (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) :
    (pushSquare t).app Δ (s, endSimplex Δ 1) =
      (SSet.yonedaEquiv.symm (C.δ 1 t)).app Δ (endSimplex Δ 1) :=
  (congrArg ((SSet.yonedaEquiv.symm t).app Δ)
    (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans (pushSquare_start t Δ (endSimplex Δ 1))

/-- **An arrow that is a coCartesian edge followed by a strongly initial arrow of the fibre is
strongly initial among the arrows over its image.** -/
theorem isStronglyInitial_arrowVertex_of_pushed
    (hd : d ∈ (InfinityCat.fibre (R ≫ π) s₁).obj (op ⦋0⦌))
    {x₁ : (InfinityCat.fibre π s₁ : SSet.{u}) _⦋0⦌}
    (η : Edge x₁ ((fibreRestriction π R s₁).app _ ⟨d, hd⟩))
    (h₀ : C.δ 0 t = η.edge.1) (h₁ : C.δ 1 t = θ.edge)
    (ht : π.app _ t = S.σ 1 (π.app _ θ.edge))
    (hco : IsCoCartesianEdge π (C.δ 2 t)) (hη : IsStronglyInitial (ofEdge η)) :
    IsStronglyInitial (arrowVertex π θ) := by
  intro n σ hσ
  let P : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let v₀ : P _⦋0⦌ := boundaryVertex n 0
  let f := σ ≫ (arrowsOverEdge π θ).ι
  let dP : P ⟶ D := f ≫ base R c
  have hπ : homotopy f ≫ π = snd _ _ ≫ SSet.yonedaEquiv.symm θ.edge ≫ π :=
    (homotopy_comp_of_arrowsOverEdge σ).trans
      (congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp θ.edge π).symm)
  have hhv : ∀ (Δ : SimplexCategoryᵒᵖ) (s y : (Δ[1] : SSet.{u}).obj Δ),
      (homotopy f).app Δ ((SSet.const v₀ : (Δ[1] : SSet.{u}) ⟶ P).app Δ y, s) =
        (SSet.yonedaEquiv.symm θ.edge).app Δ s := fun Δ s y => by
    have e : (SSet.const v₀ : (Δ[1] : SSet.{u}) ⟶ P) ≫ f = SSet.const (ofEdge θ) :=
      (SSet.const_comp _ _).trans (congrArg SSet.const (congrArg Subtype.val hσ))
    exact app_congr ((homotopy_comp _ _).symm.trans ((congrArg homotopy e).trans
      (homotopy_const_ofEdge θ _))) Δ ((y, s) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj Δ)
  have hQ₀ : ∀ (Δ : SimplexCategoryᵒᵖ) (τ : (Δ[1] : SSet.{u}).obj Δ),
      (pushSquare t).app Δ (endSimplex Δ 0, τ) = (SSet.yonedaEquiv.symm θ.edge).app Δ τ :=
    fun Δ τ => by rw [pushSquare_start, h₁]
  have hQ₁ : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ),
      (pushSquare t).app Δ (s, endSimplex Δ 1) =
        (SSet.yonedaEquiv.symm θ.edge).app Δ (endSimplex Δ 1) :=
    fun Δ s => by rw [pushSquare_corner, h₁]
  have hco' : IsCoCartesianEdge π ((pushSquare t).app _
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), endSimplex (op ⦋1⦌) 0)) := by
    rw [pushSquare_zero, SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id, C.map_id]
    exact hco
  obtain ⟨l, hlp, hl₀', hl₀, hl₁, hlv⟩ := exists_pushedFamily hQ₀ hQ₁ hco' v₀ dP (homotopy f)
    hπ (homotopy_ends f).1 (homotopy_ends f).2 hhv
  have hs₁ : ∀ (Δ : SimplexCategoryᵒᵖ),
      π.app Δ ((SSet.yonedaEquiv.symm θ.edge).app Δ (endSimplex Δ 1)) =
        (SSet.const s₁ : (Δ[1] : SSet.{u}) ⟶ S).app Δ (endSimplex Δ 1) := fun Δ => by
    have e : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
        SSet.yonedaEquiv.symm θ.edge ≫ π = (SSet.const s₁ : (Δ[1] : SSet.{u}) ⟶ S) := by
      rw [← Category.assoc, SSet.const_comp, yonedaEquiv_symm_app_one, θ.tgt_eq, SSet.const_comp]
      exact congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 hd)
    exact app_congr e Δ (endSimplex Δ 1)
  have hl₁p : (atTimeMap 1 (P ⊗ Δ[1]) ≫ l) ≫ π = SSet.const s₁ := by
    rw [Category.assoc, hlp]
    ext Δ ⟨z, τ⟩
    exact ((comp_pushSquare_end ht Δ τ).trans (hs₁ Δ)).trans rfl
  have hdP : dP ≫ R ≫ π = SSet.const s₁ := by
    have hh := (homotopy_ends f).2
    ext Δ z
    refine ((congrArg (π.app Δ) (app_congr hh Δ z).symm).trans
      (app_congr hπ Δ ((z, endSimplex Δ 1) : (P ⊗ (Δ[1] : SSet.{u})).obj Δ))).trans ?_
    exact (hs₁ Δ).trans rfl
  let dP₁ : P ⟶ (InfinityCat.fibre (R ≫ π) s₁ : SSet.{u}) :=
    Subcomplex.lift dP (range_le_fibre _ _ _ hdP)
  let H₁ : P ⊗ Δ[1] ⟶ (InfinityCat.fibre π s₁ : SSet.{u}) :=
    Subcomplex.lift (atTimeMap 1 (P ⊗ Δ[1]) ≫ l) (range_le_fibre _ _ _ hl₁p)
  have hηv : ∀ (Δ : SimplexCategoryᵒᵖ) (τ : (Δ[1] : SSet.{u}).obj Δ),
      (pushSquare t).app Δ (endSimplex Δ 1, τ) =
        ((SSet.yonedaEquiv.symm η.edge).app Δ τ).1 := fun Δ τ => by
    rw [pushSquare_end, h₀]
    exact app_congr (SSet.yonedaEquiv_symm_comp η.edge (InfinityCat.fibre π s₁).ι).symm Δ τ
  have hη₀ : ∀ (T : SSet.{u}) (Δ : SimplexCategoryᵒᵖ) (z : T.obj Δ),
      (SSet.yonedaEquiv.symm η.edge).app Δ (endSimplex Δ 0) =
        (SSet.const x₁ : T ⟶ _).app Δ z := fun T Δ z =>
    app_congr (ι₀_snd_edge η T) Δ z
  have hH₁₀ : ι₀ ≫ H₁ = SSet.const x₁ := by
    ext Δ z
    refine Subtype.ext ((hl₀ Δ (endSimplex Δ 1) z).trans ((hηv Δ _).trans ?_))
    exact congrArg Subtype.val (hη₀ P Δ z)
  have hH₁₁ : ι₁ ≫ H₁ = dP₁ ≫ fibreRestriction π R s₁ := by
    ext Δ z
    exact Subtype.ext (hl₁ Δ (endSimplex Δ 1) z)
  have hdv : dP₁.app _ v₀ = ⟨d, hd⟩ := Subtype.ext
    ((congrArg ((base R c).app _) (congrArg Subtype.val hσ)).trans (base_ofEdge θ))
  have hσ₁ : (mk dP₁ H₁ hH₁₀ hH₁₁).app _ v₀ = ofEdge η := by
    refine app_eq_ofEdge η dP₁ H₁ hH₁₀ hH₁₁ v₀ hdv ?_
    ext Δ ⟨y, τ⟩
    exact Subtype.ext ((hlv Δ (endSimplex Δ 1) τ τ).trans (hηv Δ τ))
  obtain ⟨τ₁, hτ₁⟩ := hη n _ hσ₁
  let dΔ : Δ[n + 1] ⟶ D := τ₁ ≫ base _ x₁ ≫ (InfinityCat.fibre (R ≫ π) s₁).ι
  let k : Δ[n + 1] ⊗ Δ[1] ⟶ C := homotopy τ₁ ≫ (InfinityCat.fibre π s₁).ι
  have hdΔ : ∂Δ[n + 1].ι ≫ dΔ = dP := by
    rw [← Category.assoc, hτ₁, ← Category.assoc, mk_base]
    exact Subcomplex.lift_ι _ _
  have hkl : ∂Δ[n + 1].ι ▷ Δ[1] ≫ k = atTimeMap 1 _ ≫ l := by
    rw [← Category.assoc, ← homotopy_comp, hτ₁, homotopy_mk]
    exact Subcomplex.lift_ι _ _
  have hkπ : k ≫ π = SSet.const s₁ := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  have hk₀ : ∀ (Δ : SimplexCategoryᵒᵖ) (z : (Δ[n + 1] : SSet.{u}).obj Δ),
      k.app Δ (z, endSimplex Δ 0) = (pushSquare t).app Δ (endSimplex Δ 1, endSimplex Δ 0) :=
    fun Δ z => by
      rw [hηv]
      have h' := app_congr (homotopy_ends τ₁).1 Δ z
      exact congrArg Subtype.val (h'.trans (hη₀ _ Δ z).symm)
  have hk₁ : ι₁ ≫ k = dΔ ≫ R := by
    rw [← Category.assoc, (homotopy_ends τ₁).2]
    rfl
  obtain ⟨h, hhπ, hh₀, hh₁, hhl⟩ := exists_composedFamily hQ₀ hQ₁ (∂Δ[n + 1]) dΔ k l hlp hl₀
    (fun Δ s x => (hl₁ Δ s x).trans (congrArg (R.app Δ) (app_congr hdΔ Δ x).symm)) hkl
    (fun Δ z τ => (app_congr hkπ Δ ((z, τ) : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).obj Δ)).trans
      ((comp_pushSquare_end ht Δ τ).trans ((hs₁ Δ).trans rfl)).symm)
    (fun Δ τ => comp_pushSquare_end ht Δ τ)
    (fun Δ z => (app_congr (ι₀_snd_edge θ _) Δ z).symm) hk₀ hk₁
  refine ⟨toArrowsOverEdge (mk dΔ h hh₀ hh₁) (by
      rw [homotopy_mk, hhπ, SSet.yonedaEquiv_symm_comp]), (cancel_mono (arrowsOverEdge π θ).ι).1 ?_⟩
  rw [Category.assoc, toArrowsOverEdge_ι]
  refine underObjects.hom_ext ?_ ?_
  · rw [Category.assoc, mk_base, hdΔ]
  · rw [homotopy_comp, homotopy_mk, hhl]
    exact hl₀'

end LanglandsTheory.SquareCompletion

end
