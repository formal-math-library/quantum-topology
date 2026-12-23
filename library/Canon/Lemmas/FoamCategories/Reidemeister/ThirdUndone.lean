/-
The differences of maps of third moves undone as duals.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.RigidCorners
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdFamily

/-!
# Third moves undone

Two maps of a third move, or of one undone, differ by a family of chain maps between the cubes of
the two sides, made of the same pieces whatever lies outside.  The dual family goes the other way,
between the cubes with all crossings switched.  So what is true of the moves is true of the moves
undone.

* `KhovanovStudies.LasagnaBraid.crossMap_switchedDiff_of_isDual`: the dual of a chain map.
* `KhovanovStudies.LasagnaBraid.IsThirdDifference.exists_isDual`: **the dual family**.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FoamCat
open FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the corner spaces are state spaces, whose instances are slow to unify

variable {R : Type} [CommRing R] {S S' S'' : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]
  [∀ x, AddCommGroup (S'' x)] [∀ x, Module R (S'' x)]

/-- A composite of maps given by components, on one corner. -/
theorem crossMap_crossMap_single (e' : ∀ x y, S' x →ₗ[R] S'' y) (e : ∀ x y, S x →ₗ[R] S' y)
    (x : BraidCorner) (p : S x) (y : BraidCorner) :
    crossMap e' (crossMap e (Pi.single x p)) y = (∑ z, e' z y ∘ₗ e x z) p := by
  rw [crossMap_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun z _ => congrArg _ (crossMap_single e x p z)

namespace TwoWayCube

variable (K : TwoWayCube R S)

/-- The differential has the sums of the steps as entries. -/
theorem switchedDiff_eq_crossMap (w : Fin 3 → Bool) :
    K.switchedDiff w = crossMap fun x y => ∑ i, K.edgeEntry i (w i) x y :=
  LinearMap.ext fun v => funext fun y => by
    simp only [switchedDiff, edge, LinearMap.sum_apply, Finset.sum_apply, crossMap_apply]
    exact Finset.sum_comm

/-- A relation between maps there and back that holds for the zero maps, for the steps up and down
and for their negatives holds for the entries of the differential. -/
theorem edgeEntry_rel {r : ∀ {x y}, (S x →ₗ[R] S y) → (S y →ₗ[R] S x) → Prop}
    (h0 : ∀ {x y}, r (x := x) (y := y) 0 0)
    (hneg : ∀ {x y} {φ : S x →ₗ[R] S y} {ψ}, r φ ψ → r (-φ) (-ψ))
    (hup : ∀ {i x y} (h : IsDrop i x y), r (K.up h) (K.down h)) (i : Fin 3) (x y : BraidCorner) :
    r (K.edgeEntry i true x y) (K.edgeEntry i false y x) := by
  by_cases h : IsDrop i y x
  · rw [edgeEntry, edgeEntry, if_pos rfl, dif_pos h, if_neg Bool.false_ne_true, dif_pos h,
      show cornerSign i x = cornerSign i y from
        (show ∀ {i x y}, IsDrop i y x → cornerSign i x = cornerSign i y by decide) h]
    rcases (show ∀ i y, cornerSign i y = 1 ∨ cornerSign i y = -1 by decide) i y with e | e
    · rw [e, one_smul, one_smul]
      exact hup h
    · rw [e, neg_smul, neg_smul, one_smul, one_smul]
      exact hneg (hup h)
  · rw [edgeEntry, edgeEntry, if_pos rfl, dif_neg h, if_neg Bool.false_ne_true, dif_neg h]
    exact h0

end TwoWayCube

/-- The corner spaces as a module: instances for the search to find at once. -/
local instance (priority := 1100) undoneSpaceModule (P : Placed) (N : ℕ) (l : Bool)
    (o : Fin P.m → Fin 2) (x : BraidCorner) : Module (SymPoly N ℤ) (PlacedSpace P N l o x) :=
  inferInstance

/-- All corners together as a module. -/
local instance (priority := 1100) undoneCornersModule (P : Placed) (N : ℕ) (l : Bool)
    (o : Fin P.m → Fin 2) : Module (SymPoly N ℤ) (∀ x, PlacedSpace P N l o x) :=
  inferInstance

variable {P : Placed} {N : ℕ} {o : Fin P.m → Fin 2} {l l' : Bool} {w w' : Fin 3 → Bool}

/-- **Steps down are dual to steps up**, with the same signs. -/
theorem isDual_edgeEntry (i : Fin 3) (b : Bool) (x y : BraidCorner) :
    IsDual ((placedCube P N l o).edgeEntry i b x y)
      ((placedCube P N l o).edgeEntry i (!b) y x) := by
  have k : ∀ x y, IsDual ((placedCube P N l o).edgeEntry i true x y)
      ((placedCube P N l o).edgeEntry i false y x) :=
    (placedCube P N l o).toTwoWayCube.edgeEntry_rel (r := fun φ ψ => IsDual φ ψ) .zero
      (fun h => by simpa using h.smul (-1)) (fun h => by
        rw [placedCube_down, cubeMap_eq_fallMap]
        exact isDual_riseMap _ _) i
  cases b
  exacts [(k y x).symm, k x y]

/-- Finite sums of dual maps are dual. -/
theorem _root_.FoamCat.IsDual.sum {Γ Γ' : PlaneWeb} {ι : Type*} (s : Finset ι)
    {φ : ι → (StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ')}
    {ψ : ι → (StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ)}
    (h : ∀ i ∈ s, IsDual (φ i) (ψ i)) : IsDual (∑ i ∈ s, φ i) (∑ i ∈ s, ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDual.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The dual of a chain map** is one between the cubes with all crossings switched. -/
theorem crossMap_switchedDiff_of_isDual
    {d : ∀ x y, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    {d' : ∀ y x, PlacedSpace P N l' o y →ₗ[SymPoly N ℤ] PlacedSpace P N l o x}
    (hd : ∀ x y, IsDual (d x y) (d' y x))
    (h : ∀ v, crossMap d' ((placedCube P N l' o).switchedDiff w' v) =
      (placedCube P N l o).switchedDiff w (crossMap d' v)) (v : ∀ x, PlacedSpace P N l o x) :
    crossMap d ((placedCube P N l o).switchedDiff (fun i => !w i) v) =
      (placedCube P N l' o).switchedDiff (fun i => !w' i) (crossMap d v) := by
  simp only [TwoWayCube.switchedDiff_eq_crossMap] at h ⊢
  suffices e : ∀ x y, ∑ z, d z y ∘ₗ ∑ i, (placedCube P N l o).edgeEntry i (!w i) x z =
      ∑ z, (∑ i, (placedCube P N l' o).edgeEntry i (!w' i) z y) ∘ₗ d x z by
    have := LinearMap.pi_ext (f := crossMap d ∘ₗ crossMap fun x y =>
        ∑ i, (placedCube P N l o).edgeEntry i (!w i) x y)
      (g := (crossMap fun x y => ∑ i, (placedCube P N l' o).edgeEntry i (!w' i) x y) ∘ₗ crossMap d)
      fun x p => funext fun y => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, crossMap_crossMap_single,
          crossMap_crossMap_single, e]
    exact LinearMap.congr_fun this v
  intro x y
  have e : ∑ z, (∑ i, (placedCube P N l o).edgeEntry i (w i) z x) ∘ₗ d' y z =
      ∑ z, d' z x ∘ₗ ∑ i, (placedCube P N l' o).edgeEntry i (w' i) y z :=
    LinearMap.ext fun p => (crossMap_crossMap_single _ d' y p x).symm.trans
      ((congrFun (h (Pi.single y p)) x).symm.trans (crossMap_crossMap_single d' _ y p x))
  have k₁ : IsDual (∑ z, d z y ∘ₗ ∑ i, (placedCube P N l o).edgeEntry i (!w i) x z)
      (∑ z, (∑ i, (placedCube P N l o).edgeEntry i (w i) z x) ∘ₗ d' y z) :=
    .sum _ fun z _ => (hd z y).comp (.sum _ fun i _ => (isDual_edgeEntry i (w i) z x).symm)
  have k₂ : IsDual (∑ z, (∑ i, (placedCube P N l' o).edgeEntry i (!w' i) z y) ∘ₗ d x z)
      (∑ z, d' z x ∘ₗ ∑ i, (placedCube P N l' o).edgeEntry i (w' i) y z) :=
    .sum _ fun z _ => .comp (.sum _ fun i _ => (isDual_edgeEntry i (w' i) y z).symm) (hd x z)
  rw [e] at k₁
  exact k₁.symm.unique k₂.symm (hasIntegralSplitting_resolution _ _ _)
    (isDualWeb_resolution _ _ _)

/-- With all crossings switched the homological degree changes its sign. -/
theorem switchedHeight_not (w : Fin 3 → Bool) (x : BraidCorner) :
    switchedHeight (fun i => !w i) x = -switchedHeight w x := by
  rw [switchedHeight, switchedHeight, neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases w i <;> simp

/-- A map whose dual is zero is zero. -/
theorem _root_.FoamCat.IsDual.eq_zero {D D' : DrawnDiagram} {r : D.State} {r' : D'.State}
    {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r')} {ψ}
    (h : IsDual φ ψ) (hφ : φ = 0) : ψ = 0 :=
  h.unique (hφ ▸ .zero) (hasIntegralSplitting_resolution _ _ _) (isDualWeb_resolution _ _ _)

/-- **The dual family** of a difference of maps of a move undone is one for the move itself, with
all crossings switched. -/
theorem IsThirdDifference.exists_isDual {i j : Fin 3}
    {d : ∀ (P : Placed) o x y, PlacedSpace P N false o x →ₗ[SymPoly N ℤ] PlacedSpace P N true o y}
    (h : IsThirdDifference false w w' i j d) :
    ∃ d' : ∀ (P : Placed) o x y, PlacedSpace P N true o x →ₗ[SymPoly N ℤ] PlacedSpace P N false o y,
      IsThirdDifference true (fun i => !w' i) (fun i => !w i) j i d' ∧
        ∀ P o x y, IsDual (d P o x y) (d' P o y x) := by
  choose ψ hψ hd using fun x y => (h.terms x y).exists_isDual
  refine ⟨fun P o y x => ψ x y P o, ⟨fun y x => hψ x y, fun P o y x k v hv => ?_, fun P o v => ?_,
    fun P o => ?_, fun P o y x hy hx => ?_, fun P o y x hne => ?_⟩, fun P o x y => hd x y P o⟩
  · have := (hd x y P o).mem_part (isDualWeb_resolution _ _ _) (isDualWeb_resolution _ _ _) (d := 0)
      (fun k v hv => by rw [add_zero]; exact h.mem_part P o x y k v hv) hv
    rwa [add_zero] at this
  · exact crossMap_switchedDiff_of_isDual (fun y x => (hd x y P o).symm) (h.comm P o) v
  · exact (hd _ _ P o).eq_zero (h.none P o)
  · refine (hd _ _ P o).eq_zero (h.filter P o x y ?_ ?_)
    · rw [hx]; cases w i <;> rfl
    · rw [hy]; cases w' j <;> rfl
  · refine (hd _ _ P o).eq_zero (h.height P o x y fun e => hne ?_)
    rw [switchedHeight_not, switchedHeight_not, e]

end KhovanovStudies.LasagnaBraid

end
