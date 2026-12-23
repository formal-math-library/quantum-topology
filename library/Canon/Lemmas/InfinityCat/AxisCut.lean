/-
The cut functor on one axis.
-/
import Canon.InfinityCat.DeltaRestriction
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.DeltaBaseChange
import Canon.Lemmas.InfinityCat.MeetFamiliesCut

/-!
# The cut functor on one axis

The inclusion of one axis into `Δⁿ` followed by the cut functor cuts `[2]` into two points, as
the cut functor of the simplex category does.  So what is known about a pullback of a symmetric
monoidal infinity-category along a map that cuts `[2]` into two points holds for each tensor
product of the infinity-category with `n` compatible tensor products that comes from it.

## Main results

* `InfinityCat.NDelta.axes_app_corolla_eq`: the inclusion of axes keeps the corolla.
* `InfinityCat.NDelta.exists_cutsTwo_axes_cut`: the composite cuts `[2]` into two points.
* `InfinityCat.exists_isPullback_axes_cut`: the monoidal infinity-category of one axis of a map
  that comes from `q` is a pullback of `q` along the composite.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace DeltaN

variable {a n : ℕ}

/-- In the place of the axis `σ i` the inclusion of the axes has the length of the coordinate
`i`. -/
theorem len_axes_obj_apply (σ : Fin a ↪ Fin n) (X : DeltaN.{u} a) (i : Fin a) :
    (((DeltaN.axes.{u} σ).obj X).shape (σ i)).len = (X.shape i).len := by
  change ((Function.extend σ coord (fun _ => (Functor.const _).obj ⦋1⦌) (σ i)).obj X).len = _
  rw [σ.injective.extend_apply]
  rfl

/-- In a place outside the axes the inclusion of the axes is `[1]`. -/
theorem len_axes_obj_of_forall_ne (σ : Fin a ↪ Fin n) (X : DeltaN.{u} a) {j : Fin n}
    (hj : ∀ i, σ i ≠ j) : (((DeltaN.axes.{u} σ).obj X).shape j).len = 1 := by
  change ((Function.extend σ coord (fun _ => (Functor.const _).obj ⦋1⦌) j).obj X).len = _
  rw [Function.extend_apply' _ _ _ fun h => hj h.choose h.choose_spec]
  rfl

/-- The inclusion of axes sends the corolla to the corolla. -/
theorem axes_obj_corolla_eq (σ : Fin a ↪ Fin n) :
    (DeltaN.axes.{u} σ).obj (corolla a) = corolla n := by
  refine congrArg DeltaN.of (funext fun j => ?_)
  by_cases h : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := h
    exact SimplexCategory.ext (len_axes_obj_apply σ (corolla a) i)
  · exact SimplexCategory.ext (len_axes_obj_of_forall_ne σ (corolla a) fun i hi => h ⟨i, hi⟩)

/-- The values of the image of a morphism in the place of an axis. -/
theorem val_axes_map_apply (σ : Fin a ↪ Fin n) (i : Fin a) {X Y : DeltaN.{u} a} (f : X ⟶ Y)
    (x : Fin ((((DeltaN.axes.{u} σ).obj X).shape (σ i)).len + 1))
    (x' : Fin ((X.shape i).len + 1)) (hx : (x : ℕ) = x') :
    (((DeltaN.axes.{u} σ).map f (σ i)).toOrderHom x : ℕ) = (f i).toOrderHom x' := by
  have key : ∀ (F : DeltaN.{u} a ⥤ SimplexCategory) (_ : F = coord i)
      (x : Fin ((F.obj X).len + 1)), (x : ℕ) = x' →
      ((F.map f).toOrderHom x : ℕ) = (f i).toOrderHom x' := by
    intro F hF x hx
    subst hF
    exact congrArg (fun y => ((f i).toOrderHom y : ℕ)) (Fin.ext hx)
  exact key (Function.extend σ coord (fun _ => (Functor.const _).obj ⦋1⦌) (σ i))
    (σ.injective.extend_apply _ _ i) x hx

/-- The values of the image of a morphism outside the axes. -/
theorem val_axes_map_of_forall_ne (σ : Fin a ↪ Fin n) {j : Fin n} (hj : ∀ i, σ i ≠ j)
    {X Y : DeltaN.{u} a} (f : X ⟶ Y)
    (x : Fin ((((DeltaN.axes.{u} σ).obj X).shape j).len + 1)) :
    (((DeltaN.axes.{u} σ).map f j).toOrderHom x : ℕ) = x := by
  have key : ∀ (F : DeltaN.{u} a ⥤ SimplexCategory)
      (_ : F = (Functor.const (DeltaN.{u} a)).obj ⦋1⦌) (x : Fin ((F.obj X).len + 1)),
      ((F.map f).toOrderHom x : ℕ) = x := by
    intro F hF x
    subst hF
    rfl
  exact key (Function.extend σ coord (fun _ => (Functor.const _).obj ⦋1⦌) j)
    (Function.extend_apply' _ _ _ fun h => hj h.choose h.choose_spec) x

end DeltaN

namespace NDelta

variable {n : ℕ}

/-- The inclusion of axes sends the corolla to the corolla. -/
theorem axes_app_corolla_eq {a : ℕ} (σ : Fin a ↪ Fin n) :
    (NDelta.axes.{u} σ).app _ (NDelta.corolla a) = NDelta.corolla n := by
  unfold NDelta.axes NDelta.corolla
  erw [nerveMap_app_mk₀]
  exact congrArg (fun X => nerveEquiv.symm (op X)) (DeltaN.axes_obj_corolla_eq σ)

/-- The inclusion of one axis followed by the cut functor cuts `[2]` into two points. -/
theorem exists_cutsTwo_axes_cut (σ : Fin 1 ↪ Fin n) :
    ∃ (m : ℕ) (i₀ i₁ : Fin m),
      CutsTwo (NDelta.axes.{u} σ ≫ NDelta.cut n) i₀ i₁ := by
  let X : DeltaN.{u} 1 := DeltaN.of fun _ => ⦋2⦌
  let I := ((DeltaN.axes.{u} σ).obj X).shape
  have hk : (I (σ 0)).len = 2 := DeltaN.len_axes_obj_apply σ X 0
  have hne : ∀ j : Fin n, j ≠ σ 0 → ∀ i, σ i ≠ j := fun j hj i hi =>
    hj (by rw [← hi, Subsingleton.elim i 0])
  have h1 : ∀ j : Fin n, j ≠ σ 0 → (I j).len = 1 := fun j hj =>
    DeltaN.len_axes_obj_of_forall_ne σ X (hne j hj)
  let cell : Fin 2 → DeltaN.Cell I := fun c j =>
    if h : j = σ 0 then ⟨c, by rw [h, hk]; exact c.isLt⟩
    else ⟨0, by rw [h1 j h]; exact Nat.one_pos⟩
  have hpt : (NDelta.axes.{u} σ).app _ (NDelta.pt fun _ : Fin 1 => ⦋2⦌) = NDelta.pt I := by
    unfold NDelta.axes NDelta.pt
    erw [nerveMap_app_mk₀]
    rfl
  have hedge : ∀ c : Fin 2,
      (NDelta.axes.{u} σ).app _ (NDelta.cellEdge (fun _ : Fin 1 => ⦋2⦌) fun _ => c).edge =
        (NDelta.cellEdge I (cell c)).edge := by
    intro c
    refine (nerveMap_app_mk₁ (DeltaN.axes.{u} σ).op
      (DeltaN.cellHom (fun _ : Fin 1 => ⦋2⦌) fun _ => c).op).trans ?_
    refine DeltaN.mk₁_op_eq_of_val (DeltaN.axes_obj_corolla_eq σ)
      ((DeltaN.axes.{u} σ).map (DeltaN.cellHom (fun _ : Fin 1 => ⦋2⦌) fun _ => c))
      (DeltaN.cellHom I (cell c)) fun j x x' hx => ?_
    have hv : ∀ {b : ℕ} (d : Fin b) (y : Fin 2),
        ((SimplexCategory.mkOfSucc d).toOrderHom y : ℕ) = d + y := by
      intro b d y
      fin_cases y <;> rfl
    change _ = ((SimplexCategory.mkOfSucc (cell c j)).toOrderHom x' : ℕ)
    rw [hv (cell c j) x']
    by_cases h : j = σ 0
    · subst h
      refine (DeltaN.val_axes_map_apply σ 0 _ x x' hx).trans ((hv c x').trans ?_)
      simp [cell]
    · rw [DeltaN.val_axes_map_of_forall_ne σ (hne j h) _ x, hx]
      simp [cell, h]
  refine ⟨DeltaN.numCells I, DeltaN.cellEquiv I (cell 0), DeltaN.cellEquiv I (cell 1), ?_⟩
  refine ⟨?_, ?_, fun i => ?_, ?_, ?_, ?_⟩
  · rw [NatTrans.comp_app, ConcreteCategory.comp_apply, axes_app_corolla_eq]
    exact cut_corolla n
  · rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hpt]
    exact cut_pt I
  · obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv I).surjective i
    have hd : (d (σ 0) : ℕ) < 2 := lt_of_lt_of_eq (d (σ 0)).isLt hk
    have hd' : (d (σ 0) : ℕ) = 0 ∨ (d (σ 0) : ℕ) = 1 := by omega
    have key : ∀ c : Fin 2, (d (σ 0) : ℕ) = c → d = cell c := by
      intro c hc
      funext j
      apply Fin.ext
      by_cases h : j = σ 0
      · subst h
        simpa [cell] using hc
      · have := lt_of_lt_of_eq (d j).isLt (h1 j h)
        simp [cell, h]
        omega
    exact hd'.imp (fun h => congrArg _ (key 0 h)) fun h => congrArg _ (key 1 h)
  · rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    erw [hedge 0]
    exact cut_cellEdge_edge I (cell 0)
  · rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    erw [hedge 1]
    exact cut_cellEdge_edge I (cell 1)
  · let f : DeltaN.corolla.{u} 1 ⟶ X := fun _ => SimplexCategory.δ (1 : Fin 3)
    let F := (DeltaN.axes.{u} σ).map f
    have hF : DeltaN.IsActive F := by
      intro j
      by_cases h : j = σ 0
      · subst h
        constructor
        · refine Fin.ext ((DeltaN.val_axes_map_apply σ 0 f 0 0 rfl).trans ?_)
          rfl
        · refine Fin.ext ((DeltaN.val_axes_map_apply σ 0 f (Fin.last _) (Fin.last _)
            (DeltaN.len_axes_obj_apply σ (DeltaN.corolla 1) 0)).trans ?_)
          exact hk.symm
      · constructor
        · refine Fin.ext ((DeltaN.val_axes_map_of_forall_ne σ (hne j h) f 0).trans ?_)
          rfl
        · refine Fin.ext ((DeltaN.val_axes_map_of_forall_ne σ (hne j h) f (Fin.last _)).trans ?_)
          exact (DeltaN.len_axes_obj_of_forall_ne σ (DeltaN.corolla 1) (hne j h)).trans
            (h1 j h).symm
    have key : ∀ (m : ℕ) (_ : m = 1) (g : FinPtd.of.{u} (DeltaN.numCells I) ⟶ FinPtd.of m),
        (∀ i, g i ≠ none) →
          ComposableArrows.mk₁ g =
            ComposableArrows.mk₁ (FinPtd.fold.{u} (DeltaN.numCells I)) := by
      rintro m rfl g hg
      have : g = FinPtd.fold.{u} _ := funext fun i => by
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hg i)
        rw [hj]
        exact congrArg some (Subsingleton.elim _ _)
      rw [this]
    have hn : DeltaN.numCells ((DeltaN.axes.{u} σ).obj (DeltaN.corolla 1)).shape = 1 := by
      rw [DeltaN.axes_obj_corolla_eq]
      exact DeltaN.numCells_corolla n
    change (NDelta.cut.{u} n).app (op ⦋1⦌) ((NDelta.axes.{u} σ).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f.op)) = _
    unfold NDelta.axes
    erw [nerveMap_app_mk₁ (DeltaN.axes.{u} σ).op f.op]
    exact (nerveMap_app_mk₁ (DeltaN.cut.{u} n) F.op).trans
      (key _ hn _ fun i => DeltaN.cut_map_ne_none_of_isActive hF i)

end NDelta

/-- The monoidal infinity-category that keeps the axis `σ` of a map that comes from `q` is a
pullback of `q` along the inclusion of the axis followed by the nerve of the cut functor. -/
theorem exists_isPullback_axes_cut {n : ℕ} {C W V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {p : C ⟶ NDelta.{u} n} (hp : ∃ t : C ⟶ V, IsPullback t p q (NDelta.cut.{u} n))
    {σ : Fin 1 ↪ Fin n} {r : W ⟶ NDelta.{u} 1} (hr : IsDeltaRestriction σ p r) :
    ∃ t : W ⟶ V, IsPullback t r q (NDelta.axes.{u} σ ≫ NDelta.cut n) := by
  obtain ⟨t, sq⟩ := hp
  obtain ⟨s, sq'⟩ := hr
  exact ⟨s ≫ t, sq'.paste_horiz sq⟩

end InfinityCat
