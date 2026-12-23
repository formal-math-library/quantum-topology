import Canon.Lemmas.InfinityCat.LeftStraighten.Cube.Box
import Canon.Lemmas.InfinityCat.LeftStraighten.PartialSystem
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting

/-!
# Systems on left families

On a left family over `S × Δ[n + 1]` transports given on the proper chains extend to a system,
since the box is left anodyne in the cube; over `Δ[0]` every family has a system, with its total
object as the only object.  This is the first of the two trivial fibrations of straightening.

## Main results

* `InfinityCat.LeftStraighten.PartialSystem.exists_system`: the extension.
* `InfinityCat.LeftStraighten.System.ofTotalZero`: the case of `Δ[0]`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

namespace InfinityCat.LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

namespace out

/-- The cube without one face, inside the box of chains out of `0`. -/
def ofBoxZero (n : ℕ) :
    (subsetCube.boxZero.{u} n : SSet.{u}) ⟶ (box.{u} n : SSet.{u}) :=
  Subfunctor.lift ((subsetCube.boxZero n).ι ≫ ofCube (n + 1)) fun d => by
    rintro _ ⟨t, rfl⟩
    have h : (ofCube (n + 1) ≫ toCube (n + 1)) = 𝟙 _ := (cubeIso (n + 1)).inv_hom_id
    rw [← toCube_mem_boxZero_iff]
    change (ofCube (n + 1) ≫ toCube (n + 1)).app d t.1 ∈ _
    rw [h]
    exact t.2

@[reassoc]
theorem ofBoxZero_ι (n : ℕ) :
    ofBoxZero.{u} n ≫ (box n).ι = (subsetCube.boxZero n).ι ≫ ofCube (n + 1) :=
  rfl

/-- The box of chains out of `0` is the cube without one face. -/
theorem box_ι_toCube_eq (d : SimplexCategoryᵒᵖ) (I : (box.{u} n : SSet.{u}).obj d) :
    (ofBoxZero n).app d ⟨(toCube (n + 1)).app d I.1, (toCube_mem_boxZero_iff I.1).2 I.2⟩ = I := by
  refine Subtype.ext ?_
  change (toCube (n + 1) ≫ ofCube (n + 1)).app d I.1 = I.1
  rw [show toCube.{u} (n + 1) ≫ ofCube (n + 1) = 𝟙 _ from (cubeIso (n + 1)).hom_inv_id]
  rfl

end out

/-- **Transports on proper chains extend to systems on left families.** -/
theorem PartialSystem.exists_system {e : Family (S ⊗ Δ[n + 1])} {X : Fin (n + 2) → Over S}
    (p : PartialSystem (𝟙 (S ⊗ Δ[n + 1])) e X) (he : e.IsLeft) :
    ∃ σ : System e X, ∀ (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ) (x : (X i).left.obj d)
      (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d),
      (σ.map i).app d (x, I) = p.app i x I hI := by
  let H : (X 0).left ⊗ subsetCube (n + 1) ⟶ S ⊗ Δ[n + 1] :=
    (X 0).hom ⊗ₘ (out.ofCube (n + 1) ≫ out.maxMap 0)
  let v : (X 0).left ⊗ (subsetCube.boxZero n : SSet.{u}) ⟶ e.total :=
    (X 0).left ◁ out.ofBoxZero n ≫ p.boxMap
  let A : (X 0).left.Subcomplex := ⊥
  let u₀ : (A : SSet.{u}) ⊗ subsetCube (n + 1) ⟶ e.total :=
    { app := fun _ => ↾fun z => (z.1.2 : False).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z => (z.1.2 : False).elim }
  obtain ⟨L, hLH, -, hLv⟩ := SSet.leftFibrations.exists_lift_pushoutProduct he A.ι
    (subsetCube.boxZero n).ι
    (leftAnodyne_pushoutObjObjι _ (subsetCube.leftAnodyne_boxZero n)) H u₀ v
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => (z.1.2 : False).elim))
    (by
      simp only [v, H, Category.assoc]
      rw [← Category.comp_id e.proj, p.boxMap_proj]
      rfl)
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => (z.1.2 : False).elim))
  have hproj : ((X 0).left ◁ out.toCube (n + 1) ≫ L) ≫ e.proj = (X 0).hom ⊗ₘ out.maxMap 0 := by
    rw [Category.assoc, hLH]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine Prod.ext rfl ?_
    change (out.maxMap 0).app d ((out.toCube (n + 1) ≫ out.ofCube (n + 1)).app d z.2) = _
    rw [show out.toCube.{u} (n + 1) ≫ out.ofCube (n + 1) = 𝟙 _ from
      (out.cubeIso (n + 1)).hom_inv_id]
    rfl
  have hbox : (X 0).left ◁ (out.box n).ι ≫ (X 0).left ◁ out.toCube (n + 1) ≫ L = p.boxMap := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    have h := congrArg (fun φ : (X 0).left ⊗ (subsetCube.boxZero n : SSet.{u}) ⟶ e.total =>
      φ.app d (z.1, ⟨(out.toCube (n + 1)).app d z.2.1,
        (out.toCube_mem_boxZero_iff z.2.1).2 z.2.2⟩)) hLv
    exact h.trans (congrArg (fun I => p.boxMap.app d (z.1, I)) (out.box_ι_toCube_eq d z.2))
  exact ⟨p.extend _ hproj hbox, fun i _ x I hI => p.extend_map_app _ hproj hbox i x I hI⟩

/-- The only object of the system of a family over `S × Δ[0]`. -/
abbrev System.totalOver (e : Family (S ⊗ Δ[0])) : Fin 1 → Over S :=
  fun _ => Over.mk (e.proj ≫ fst S Δ[0])

/-- Over `Δ[0]` a family has a system whose only object is its total object. -/
def System.ofTotalZero (e : Family (S ⊗ Δ[0])) : System e (System.totalOver e) where
  map _ := fst _ _
  map_proj i := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact Prod.ext rfl (out.stdSimplex_ext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  existsUnique _ _ t _ := ⟨t, rfl, fun _ h => h⟩
  split _ _ _ _ _ _ h := h

/-- Over `Δ[0]` the object of the system of a left family is a left fibration. -/
theorem System.leftFibrations_totalOver {e : Family (S ⊗ Δ[0])} (he : e.IsLeft) (i : Fin 1) :
    SSet.leftFibrations (System.totalOver e i).hom := by
  have : IsIso (fst S (Δ[0] : SSet.{u})) :=
    ⟨lift (𝟙 S) (SSet.stdSimplex.isTerminalObj₀.from S), by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, by simp⟩
  exact (MorphismProperty.cancel_right_of_respectsIso SSet.leftHornInclusions.{u}.rlp _ _).2 he

end InfinityCat.LeftStraighten
