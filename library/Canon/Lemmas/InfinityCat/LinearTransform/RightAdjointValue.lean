import Canon.InfinityCat.IntegralTransform
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.OverSliceRightFibration

/-!
# Values of a right adjoint are unique

Two values at the same object of a right adjoint of a monoidal functor are terminal objects of one
comma category, so an edge between them that is compatible with their counit edges is invertible.

## Main results

* `InfinityCat.isInvertibleEdge_of_isRightAdjointValue`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {W C E : SSet.{u}}

/-- The inclusion of the interval into the cylinders over two points. -/
noncomputable abbrev pointsCylinder : (Δ[1] : SSet.{u}) ⟶ ((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1] :=
  lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _)

/-- The cylinder over two points is the interval. -/
theorem snd_pointsCylinder :
    snd ((Δ[0] : SSet.{u}) ⊗ Δ[0]) Δ[1] ≫ pointsCylinder = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _
    (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (by simp)

/-- The arrow of a vertex of the fat slice over an object starts at its image. -/
theorem lift_ι₀_altSliceOver_vertex {y : W _⦋0⦌}
    (s : (altSliceOver (SSet.const y : Δ[0] ⟶ W)) _⦋0⦌) :
    s.1.2 = lift (𝟙 _) (𝟙 _) ≫ ι₀ ≫ s.1.1 := by
  rw [s.2.1, lift_fst_assoc, Category.id_comp]

/-- A vertex of the fat slice over an object is determined by its arrow. -/
theorem altSliceOver_vertex_ext {y : W _⦋0⦌}
    {s s' : (altSliceOver (SSet.const y : Δ[0] ⟶ W)) _⦋0⦌}
    (h : pointsCylinder ≫ s.1.1 = pointsCylinder ≫ s'.1.1) : s = s' := by
  have h₁ : s.1.1 = s'.1.1 := by
    have := congrArg (snd ((Δ[0] : SSet.{u}) ⊗ Δ[0]) Δ[1] ≫ ·) h
    simpa only [← Category.assoc, snd_pointsCylinder, Category.id_comp] using this
  refine Subtype.ext (Prod.ext h₁ ?_)
  rw [lift_ι₀_altSliceOver_vertex s, lift_ι₀_altSliceOver_vertex s', h₁]

/-- The fat slice over an object lifts homotopies from the end `1`. -/
theorem liftsHomotopiesFromOne_forget_const [Quasicategory W] (y : W _⦋0⦌) :
    LiftsHomotopiesFromOne (altSliceOver.forget (SSet.const y : Δ[0] ⟶ W)) := by
  rw [show (SSet.const y : Δ[0] ⟶ W) = SSet.yonedaEquiv.symm y from
    (SSet.yonedaEquiv_symm_zero y).symm]
  exact LiftsHomotopiesFromOne.altSliceOver_forget y

variable {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {hC : C ⟶ E} {h : hC ≫ qE = qC}

/-- A family of squares with constant side takes the value of that side at its corners. -/
theorem snd_const_one_app {S : Δ[1] ⊗ Δ[1] ⟶ E} {y₀ : E _⦋0⦌}
    (hS₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S = SSet.const y₀) (j : Fin 2) :
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ S).app _
      (stdSimplex.obj₀Equiv.symm 1) = y₀ := by
  have h₃ := congrArg (fun φ : Δ[1] ⟶ E => φ.app _ (stdSimplex.obj₀Equiv.symm j)) hS₁
  simp only [const_app_vertex] at h₃
  exact h₃

/-- The comma category over an object of the underlying infinity-category is a quasicategory. -/
theorem quasicategory_comma [InnerFibration qE] [InnerFibration qC]
    (y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌) :
    Quasicategory (pullback (altSliceOver.forget (SSet.const y : Δ[0] ⟶ _))
      (fibreMap hC h (NDelta.corolla 1)) : SSet.{u}) := by
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  exact ((liftsHomotopiesFromOne_forget_const y).of_isPullback
    (IsPullback.of_hasPullback (altSliceOver.forget (SSet.const y : Δ[0] ⟶ _))
      (fibreMap hC h (NDelta.corolla 1)))).quasicategory

/-- The value at an end of `Δ[1]` of a map with values in a fibre. -/
theorem fibre_lift_app_val {X S : SSet.{u}} {q : X ⟶ S} {s : S _⦋0⦌} {K : SSet.{u}} (F : K ⟶ X)
    (hF : Subcomplex.range F ≤ fibre q s) (k : K _⦋0⦌) :
    ((Subcomplex.lift F hF).app _ k).1 = F.app _ k :=
  rfl

/-- The end of the arrow of a vertex of the fat slice over `y` is `y`. -/
theorem eq_end_of_pointsCylinder {y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌}
    (s : (altSliceOver (SSet.const y : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{u}))) _⦋0⦌)
    {v : Δ[1] ⟶ E} (h : pointsCylinder ≫ s.1.1 ≫ (deltaUnderlying 1 qE).ι = v) :
    y.1 = v.app _ (stdSimplex.obj₀Equiv.symm 1) := by
  subst h
  have hG := congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ _ => φ.app (op ⦋0⦌)
    (show ((Δ[0] : SSet.{u}) ⊗ Δ[0]) _⦋0⦌ from
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))) s.2.2
  refine (congrArg Subtype.val ((const_app_vertex y _).symm.trans hG.symm)).trans ?_
  exact congrArg (fun x => (s.1.1.app _ x).1) (Prod.ext (Prod.ext
    ((stdSimplex.obj₀Equiv (n := 0)).injective (Subsingleton.elim (α := Fin 1) _ _))
    ((stdSimplex.obj₀Equiv (n := 0)).injective (Subsingleton.elim (α := Fin 1) _ _))) rfl)

/-- A square over the underlying infinity-category with constant side is an edge of the comma
category over the constant, from its side at `0` to its side at `1`. -/
theorem exists_commaEdge {y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌}
    (d : Δ[1] ⟶ C) (S : Δ[1] ⊗ Δ[1] ⟶ E)
    (hd : d ≫ qC = SSet.const (NDelta.corolla 1)) (hS : S ≫ qE = SSet.const (NDelta.corolla 1))
    (hS₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S = d ≫ hC)
    (hS₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S = SSet.const y.1) :
    ∃ p : Δ[1] ⟶ pullback (altSliceOver.forget (SSet.const y : Δ[0] ⟶ _))
        (fibreMap hC h (NDelta.corolla 1)),
      p ≫ pullback.snd _ _ ≫ (fibre qC (NDelta.corolla 1)).ι = d ∧
      ∀ j : Fin 2, pointsCylinder ≫ ((pullback.fst (altSliceOver.forget _)
          (fibreMap hC h (NDelta.corolla 1))).app _
            (p.app _ (stdSimplex.obj₀Equiv.symm j))).1.1 ≫ (deltaUnderlying 1 qE).ι =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ S := by
  let d' : Δ[1] ⟶ (fibre qC (NDelta.corolla 1) : SSet.{u}) :=
    Subcomplex.lift d (range_le_fibre _ _ _ hd)
  let S' : Δ[1] ⊗ Δ[1] ⟶ (deltaUnderlying 1 qE : SSet.{u}) :=
    Subcomplex.lift S (range_le_fibre _ _ _ hS)
  let G : ((Δ[1] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1] ⟶ (deltaUnderlying 1 qE : SSet.{u}) :=
    lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ S'
  have hG₀ : ι₀ ≫ G = fst _ _ ≫ d' ≫ fibreMap hC h (NDelta.corolla 1) := by
    rw [← cancel_mono (deltaUnderlying 1 qE).ι]
    change ι₀ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ S = fst _ _ ≫ d ≫ hC
    rw [← hS₀, ← Category.assoc, ← Category.assoc (fst _ _)]
    refine congrArg (· ≫ S) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp
  have hG₁ : ι₁ ≫ G = snd _ _ ≫ SSet.const y := by
    rw [← cancel_mono (deltaUnderlying 1 qE).ι]
    simp only [Category.assoc, const_comp]
    change ι₁ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ S = snd _ _ ≫ SSet.const y.1
    rw [comp_const, ← comp_const (fst (Δ[1] : SSet.{u}) Δ[0]) y.1, ← hS₁, ← Category.assoc,
      ← Category.assoc (fst _ _)]
    refine congrArg (· ≫ S) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp
  refine ⟨pullback.lift (altSliceOver.lift G (d' ≫ fibreMap hC h _) hG₀ hG₁) d'
    (altSliceOver.lift_forget _ _ _ _),
    by rw [pullback.lift_snd_assoc, Subcomplex.lift_ι], fun j => ?_⟩
  rw [← ConcreteCategory.comp_apply, ← comp_app, pullback.lift_fst]
  change pointsCylinder ≫
    ((SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm j) ▷ Δ[0] ▷ Δ[1]) ≫
      lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ S) = _
  simp only [← Category.assoc]
  refine congrArg (· ≫ S) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [SSet.yonedaEquiv_symm_zero]
  · simp

/-- An edge between two values of a right adjoint at one object that is compatible with their
counit edges is invertible. -/
theorem isInvertibleEdge_of_isRightAdjointValue [InnerFibration qE] [InnerFibration qC]
    {c₀ c₁ : C _⦋0⦌} {e₀ e₁ : E _⦋1⦌} (hv₀ : IsRightAdjointValue hC h c₀ e₀)
    (hv₁ : IsRightAdjointValue hC h c₁ e₁) (d : Δ[1] ⟶ C) (S : Δ[1] ⊗ Δ[1] ⟶ E) (y₀ : E _⦋0⦌)
    (hd : d ≫ qC = SSet.const (NDelta.corolla 1)) (hS : S ≫ qE = SSet.const (NDelta.corolla 1))
    (hS₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S = d ≫ hC)
    (hS₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S = SSet.const y₀)
    (hd₀ : d.app _ (stdSimplex.obj₀Equiv.symm 0) = c₀)
    (hd₁ : d.app _ (stdSimplex.obj₀Equiv.symm 1) = c₁)
    (he₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S = SSet.yonedaEquiv.symm e₀)
    (he₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S = SSet.yonedaEquiv.symm e₁) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv d)) := by
  obtain ⟨y, z₀, hz₀, hc₀, hz₀e⟩ := hv₀
  obtain ⟨y', z₁, hz₁, hc₁, hz₁e⟩ := hv₁
  -- both values lie over the same object
  have hy : y.1 = y₀ := (eq_end_of_pointsCylinder _ ((SSet.yonedaEquiv.eq_symm_apply.2 hz₀e).trans
    he₀.symm)).trans (snd_const_one_app hS₁ 0)
  have hy' : y'.1 = y₀ := (eq_end_of_pointsCylinder _ ((SSet.yonedaEquiv.eq_symm_apply.2 hz₁e).trans
    he₁.symm)).trans (snd_const_one_app hS₁ 1)
  obtain rfl : y = y' := Subtype.ext (hy.trans hy'.symm)
  subst hy
  -- the comma category is a quasicategory, so its terminal objects are strongly final
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  have := quasicategory_comma (hC := hC) (h := h) y
  obtain ⟨p, hpd, hpe⟩ := exists_commaEdge (h := h) d S hd hS hS₀ hS₁
  have hend : ∀ (j : Fin 2) (z : (pullback (altSliceOver.forget (SSet.const y : Δ[0] ⟶ _))
        (fibreMap hC h (NDelta.corolla 1)) : SSet.{u}) _⦋0⦌),
      ((pullback.snd (altSliceOver.forget _) (fibreMap hC h (NDelta.corolla 1))).app _ z).1 =
        d.app _ (stdSimplex.obj₀Equiv.symm j) →
      pointsCylinder ≫ ((pullback.fst (altSliceOver.forget _)
          (fibreMap hC h (NDelta.corolla 1))).app _ z).1.1 ≫ (deltaUnderlying 1 qE).ι =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ S →
      p.app _ (stdSimplex.obj₀Equiv.symm j) = z := by
    intro j z hcz hez
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (altSliceOver_vertex_ext ?_)
      (Subtype.ext ?_)
    · rw [← cancel_mono (deltaUnderlying 1 qE).ι, Category.assoc, Category.assoc, hpe, hez]
    · rw [hcz, ← hpd]
      rfl
  have hinv := ((isStronglyFinal_iff_isHomTerminal z₀).2 hz₀).isInvertibleEdge
    ((isStronglyFinal_iff_isHomTerminal z₁).2 hz₁)
    (Edge.mk (SSet.yonedaEquiv p)
      ((δ_one_yonedaEquiv p).trans (hend 0 z₀ (hc₀.trans hd₀.symm)
        ((SSet.yonedaEquiv.eq_symm_apply.2 hz₀e).trans he₀.symm)))
      ((δ_zero_yonedaEquiv p).trans (hend 1 z₁ (hc₁.trans hd₁.symm)
        ((SSet.yonedaEquiv.eq_symm_apply.2 hz₁e).trans he₁.symm))))
  refine isInvertibleEdge_of_edge_eq ?_
    (hinv.map (pullback.snd (altSliceOver.forget _) (fibreMap hC h (NDelta.corolla 1)) ≫
      (fibre qC (NDelta.corolla 1)).ι))
  change (pullback.snd (altSliceOver.forget _) (fibreMap hC h (NDelta.corolla 1)) ≫
    (fibre qC (NDelta.corolla 1)).ι).app _ (SSet.yonedaEquiv p) = SSet.yonedaEquiv d
  rw [← SSet.yonedaEquiv_comp, hpd]

end InfinityCat
