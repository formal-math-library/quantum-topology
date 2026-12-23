import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CellBoundary
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.GlobularYoneda

/-!
# The boundary of the walking cell

The walking `k`-cell is the `k`-cube in which, over an object in one direction, the later
directions are collapsed.  Its boundary is the image of the boundary of the cube.  So the cube is
glued to the walking cell along the two boundaries, and the boundary of the walking `(k + 1)`-cell
consists of two walking `k`-cells with a common boundary: the source and the target.  Homotopy
coherent natural transformations turn both into pullback squares.

## Main definitions and results

* `HigherCat.coherentNat.isPullback_res_of_union`: transformations out of a union.
* `HigherCat.walkingCell N k` and `HigherCat.walkingCellBoundary N k`.
* `HigherCat.isPullback_res_cube`: the cube and the walking cell.
* `HigherCat.isPullback_res_sides`: the source and the target.
-/

open CategoryTheory Simplicial Limits Opposite

universe u

namespace HigherCat

namespace coherentNat

variable {D : Type} [SmallCategory D] {G : D ⥤ SSet.{u}}

/-- Transformations out of a diagram of sets that is the union of two subdiagrams are the pairs of
transformations out of the two that agree on the intersection. -/
theorem isPullback_res_of_union {S A B P : D ⥤ Type u} (a : S ⟶ A) (b : S ⟶ B) (h : A ⟶ P)
    (k : B ⟶ P) (w : a ≫ h = b ≫ k) (hh : ∀ d, Function.Injective (h.app d))
    (hk : ∀ d, Function.Injective (k.app d))
    (hS : ∀ d x y, h.app d x = k.app d y → ∃ s, a.app d s = x ∧ b.app d s = y)
    (hP : ∀ d p, (∃ x, h.app d x = p) ∨ ∃ y, k.app d y = p) :
    IsPullback (res h G) (res k G) (res a G) (res b G) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext φ
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext q ⟨s, r⟩
    exact congrArg (fun p => (φ.1 m σ).app q (p, r)) (congrArg (fun t : S ⟶ P => t.app _ s) w)
  · rintro χ χ' ⟨e, e'⟩
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext q ⟨p, r⟩
    rcases hP _ p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg (fun φ => (φ.1 m σ).app q (x, r)) e
    · exact congrArg (fun φ => (φ.1 m σ).app q (y, r)) e'
  · intro φ ψ e
    have hagree : ∀ m (σ : ComposableArrows D m) q (x : A.obj σ.left) (y : B.obj σ.left) r,
        h.app _ x = k.app _ y → (φ.1 m σ).app q (x, r) = (ψ.1 m σ).app q (y, r) := by
      intro m σ q x y r hxy
      obtain ⟨s, rfl, rfl⟩ := hS _ x y hxy
      exact congrArg (fun f => (f.1 m σ).app q (s, r)) e
    let T : Bool → D ⥤ Type u := fun c => bif c then B else A
    let β : ∀ c, T c ⟶ P := fun c => match c with
      | false => h
      | true => k
    let θ : ∀ c, (coherentNat (T c ⋙ discrete) G).obj Δ := fun c => match c with
      | false => φ
      | true => ψ
    obtain ⟨χ, hχ, -⟩ := existsUnique_of_cover β
      (fun d p => (hP d p).elim (fun ⟨x, hx⟩ => ⟨false, x, hx⟩) fun ⟨y, hy⟩ => ⟨true, y, hy⟩)
      θ (fun i j m σ q x y r hxy => by
        rcases i with _ | _ <;> rcases j with _ | _
        · exact congrArg (fun x => (φ.1 m σ).app q (x, r)) (hh _ hxy)
        · exact hagree m σ q x y r hxy
        · exact (hagree m σ q y x r hxy.symm).symm
        · exact congrArg (fun x => (ψ.1 m σ).app q (x, r)) (hk _ hxy))
    exact ⟨χ, hχ false, hχ true⟩

end coherentNat

/-- Two morphisms of multi-indices with the same class in a walking cell are equal or related. -/
theorem NUpleSimplicialSpace.cellRel_of_eq {n : ℕ} {l k : Fin n → SimplexCategory} {f g : l ⟶ k}
    (h : Quot.mk NUpleSimplicialSpace.CellRel f = Quot.mk NUpleSimplicialSpace.CellRel g) :
    f = g ∨ NUpleSimplicialSpace.CellRel f g := by
  have h' : Quot.mk (GlobularYoneda.Collapse Set.univ) f =
      Quot.mk (GlobularYoneda.Collapse Set.univ) g :=
    congrArg (Quot.map id fun _ _ ⟨i, hi, c, hc⟩ => Or.inr ⟨⟨i, c⟩, trivial, hi, hc⟩) h
  exact (GlobularYoneda.collapse_of_eq h').imp id fun ⟨p, _, hp, hc⟩ => ⟨p.1, hp, p.2, hc⟩

variable (N k : ℕ)

/-- The walking `k`-cell among `N`-uple simplicial sets. -/
abbrev walkingCell : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u :=
  (NUpleSimplicialSpace.cellSet N).obj (cellIndex N k) ⋙ uliftFunctor.{u, 0}

/-- The quotient map from the `k`-cube to the walking `k`-cell. -/
def cubeToCell : representablePresheaf.{u} (cellIndex N k) ⟶ walkingCell.{u} N k where
  app _ := ↾fun f => ULift.up (Quot.mk _ f.down)
  naturality _ _ _ := rfl

/-- The boundary of the walking `k`-cell: the image of the boundary of the `k`-cube. -/
def walkingCellBoundary : Subfunctor (walkingCell.{u} N k) where
  obj m := {p | ∃ f ∈ (representableBoundaryPresheaf.{u} (cellIndex N k)).obj m,
    (cubeToCell N k).app m f = p}
  map u := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨_, (representableBoundaryPresheaf.{u} (cellIndex N k)).map u hf, rfl⟩

/-- The quotient map from the boundary of the `k`-cube to that of the walking `k`-cell. -/
def cubeBoundaryToCell : (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor ⟶
    (walkingCellBoundary.{u} N k).toFunctor where
  app _ := ↾fun f => ⟨ULift.up (Quot.mk _ f.1.down), f.1, f.2, rfl⟩
  naturality _ _ _ := rfl

/-- The boundary of the walking `0`-cell is empty. -/
theorem isEmpty_walkingCellBoundary_zero (d) :
    IsEmpty ((walkingCellBoundary.{u} N 0).toFunctor.obj d) := by
  refine ⟨?_⟩
  rintro ⟨_, f, hf, rfl⟩
  obtain ⟨i, hi, -⟩ := (mem_cubeBoundary_iff f).1 hf
  exact absurd hi (Nat.not_lt_zero _)

variable {N k}

/-- A multi-simplex of the cube that is related to another one lies in the boundary. -/
theorem mem_cubeBoundary_of_cellRel {m : (Fin N → SimplexCategory)ᵒᵖ}
    {f g : m.unop ⟶ cellIndex N k} (h : NUpleSimplicialSpace.CellRel f g) :
    f = g ∨ ULift.up f ∈ (representableBoundaryPresheaf.{u} (cellIndex N k)).obj m ∧
      ULift.up g ∈ (representableBoundaryPresheaf.{u} (cellIndex N k)).obj m := by
  obtain ⟨i, hi, c, hc⟩ := h
  by_cases hik : (i : ℕ) < k
  · have hs : ∀ e : m.unop ⟶ cellIndex N k, e i = (m.unop i).const _ c →
        ULift.up e ∈ (representableBoundaryPresheaf.{u} (cellIndex N k)).obj m := fun e he =>
      (mem_cubeBoundary_iff _).2 ⟨i, hik, CubeBoundary.not_surjective_of_forall_val_eq
        (CubeBoundary.cellIndex_len_of_lt hik) _ c fun t => by
          change (((e i).toOrderHom t : Fin _) : ℕ) = _
          rw [he]
          rfl⟩
    exact Or.inr ⟨hs f hc, hs g ((hi i le_rfl).symm.trans hc)⟩
  · refine Or.inl (funext fun j => ?_)
    by_cases hj : j ≤ i
    · exact hi j hj
    · refine CubeBoundary.hom_ext_of_eq_zero (if_neg fun h => ?_) _ _
      have := not_le.1 hj
      omega

/-- **The cube and the walking cell**: transformations out of the walking `k`-cell are those out
of the `k`-cube whose restriction to the boundary comes from the boundary of the walking cell. -/
theorem isPullback_res_cube (G : (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    IsPullback (coherentNat.res (cubeToCell N k) G)
      (coherentNat.res (walkingCellBoundary N k).ι G)
      (coherentNat.res (representableBoundaryPresheaf.{u} (cellIndex N k)).ι G)
      (coherentNat.res (cubeBoundaryToCell N k) G) := by
  refine coherentNat.isPullback_precomp_of_glued
    (representableBoundaryPresheaf.{u} (cellIndex N k)).ι (cubeBoundaryToCell N k) (cubeToCell N k)
    (walkingCellBoundary N k).ι rfl ?_ ?_ ?_
  · rintro m ⟨⟨f⟩⟩
    exact ⟨ULift.up f, rfl⟩
  · rintro m ⟨_, f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  · rintro m ⟨f⟩ ⟨g⟩ h
    have h' : Quot.mk NUpleSimplicialSpace.CellRel f = Quot.mk NUpleSimplicialSpace.CellRel g :=
      congrArg ULift.down h
    rcases NUpleSimplicialSpace.cellRel_of_eq h' with rfl | hr
    · exact Or.inl rfl
    rcases mem_cubeBoundary_of_cellRel hr with rfl | ⟨hf, hg⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨_, hf⟩, ⟨_, hg⟩, rfl, rfl, Subtype.ext h⟩

/-- The source (`ε = 0`) and the target (`ε = 1`) of the walking `(k + 1)`-cell. -/
def cellSide (k : ℕ) (ε : Fin 2) : walkingCell.{u} N k ⟶ walkingCell.{u} N (k + 1) :=
  Functor.whiskerRight ((NUpleSimplicialSpace.cellSet N).map (CubeBoundary.sideIndex k ε)) _

/-- The source and the target of the walking `(k + 1)`-cell as parts of its boundary. -/
def cellBoundarySide (hk : k < N) (ε : Fin 2) :
    walkingCell.{u} N k ⟶ (walkingCellBoundary.{u} N (k + 1)).toFunctor :=
  Subfunctor.lift (cellSide k ε) (by
    rintro m _ ⟨⟨⟨f⟩⟩, rfl⟩
    exact ⟨ULift.up (f ≫ CubeBoundary.sideIndex k ε), (mem_cubeBoundary_iff _).2
      ⟨⟨k, hk⟩, Nat.lt_succ_self k, CubeBoundary.not_surjective_of_forall_val_eq
        (CubeBoundary.cellIndex_len_of_lt (Nat.lt_succ_self k)) _ ε
          fun t => CubeBoundary.comp_sideIndex_val_self hk ε f t⟩, rfl⟩)

/-- The two sides of the cube agree in the directions other than `k`. -/
theorem comp_sideIndex_eq_of_ne {l : Fin N → SimplexCategory} (f : l ⟶ cellIndex N k) {j : Fin N}
    (hj : (j : ℕ) ≠ k) (ε ε' : Fin 2) :
    (f ≫ CubeBoundary.sideIndex k ε) j = (f ≫ CubeBoundary.sideIndex k ε') j := by
  ext t
  exact (CubeBoundary.comp_sideIndex_val_of_ne ε f j hj t).trans
    (CubeBoundary.comp_sideIndex_val_of_ne ε' f j hj t).symm

/-- Over the boundary the source and the target of the walking cell agree. -/
theorem boundary_comp_cellBoundarySide (hk : k < N) (ε ε' : Fin 2) :
    (walkingCellBoundary.{u} N k).ι ≫ cellBoundarySide hk ε =
      (walkingCellBoundary.{u} N k).ι ≫ cellBoundarySide hk ε' := by
  ext m ⟨_, f, hf, rfl⟩
  obtain ⟨i, hi, hfi⟩ := (mem_cubeBoundary_iff f).1 hf
  refine Subtype.ext (ULift.ext _ _ (Quot.sound ⟨i, fun j hj => ?_, _,
    eq_const_of_not_surjective
      (CubeBoundary.cellIndex_len_of_lt (hi.trans (Nat.lt_succ_self k))) _ ?_⟩))
  · refine comp_sideIndex_eq_of_ne f.down (fun h => ?_) ε ε'
    have : (j : ℕ) ≤ i := hj
    omega
  · refine CubeBoundary.not_surjective_of_forall_val_eq
      (CubeBoundary.cellIndex_len_of_lt (hi.trans (Nat.lt_succ_self k))) _
        ((f.down i).toOrderHom 0) fun t =>
      (CubeBoundary.comp_sideIndex_val_of_ne ε f.down i hi.ne t).trans
        (val_eq_of_not_surjective (CubeBoundary.cellIndex_len_of_lt hi) _ hfi t)

/-- The projection of the walking `(k + 1)`-cell to the walking `k`-cell. -/
def cellProj (k : ℕ) : walkingCell.{u} N (k + 1) ⟶ walkingCell.{u} N k :=
  Functor.whiskerRight ((NUpleSimplicialSpace.cellSet N).map (CubeBoundary.projIndex k)) _

/-- The source and the target project identically. -/
theorem cellSide_comp_cellProj (k : ℕ) (ε : Fin 2) :
    cellSide.{u} (N := N) k ε ≫ cellProj k = 𝟙 _ := by
  rw [cellSide, cellProj, ← Functor.whiskerRight_comp, ← Functor.map_comp,
    CubeBoundary.sideIndex_projIndex, CategoryTheory.Functor.map_id]
  rfl

/-- **Source and target**: transformations out of the boundary of the walking `(k + 1)`-cell are
the pairs of transformations out of the walking `k`-cell that agree on the boundary. -/
theorem isPullback_res_sides (hk : k < N) (G : (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    IsPullback (coherentNat.res (cellBoundarySide hk 0) G)
      (coherentNat.res (cellBoundarySide hk 1) G)
      (coherentNat.res (walkingCellBoundary N k).ι G)
      (coherentNat.res (walkingCellBoundary N k).ι G) := by
  have hproj : ∀ (ε : Fin 2) m (x : (walkingCell.{u} N k).obj m),
      (cellProj k).app m ((cellBoundarySide hk ε).app m x).1 = x := fun ε m x =>
    congrArg (fun t : walkingCell.{u} N k ⟶ _ => t.app m x) (cellSide_comp_cellProj k ε)
  have hinj : ∀ (ε : Fin 2) m, Function.Injective ((cellBoundarySide.{u} hk ε).app m) :=
    fun ε m x y e => (hproj ε m x).symm.trans
      ((congrArg (fun p => (cellProj k).app m p.1) e).trans (hproj ε m y))
  refine coherentNat.isPullback_res_of_union _ _ _ _ (boundary_comp_cellBoundarySide hk 0 1)
    (hinj 0) (hinj 1) ?_ ?_
  · intro m x y e
    have hxy : x = y := (hproj 0 m x).symm.trans
      ((congrArg (fun p => (cellProj k).app m p.1) e).trans (hproj 1 m y))
    subst hxy
    obtain ⟨⟨f⟩⟩ := x
    refine ⟨⟨ULift.up (Quot.mk _ f), ULift.up f, ?_, rfl⟩, rfl, rfl⟩
    have e' : Quot.mk NUpleSimplicialSpace.CellRel (f ≫ CubeBoundary.sideIndex k 0) =
        Quot.mk NUpleSimplicialSpace.CellRel (f ≫ CubeBoundary.sideIndex k 1) :=
      congrArg (fun p => p.1.down) e
    have hne : (f ≫ CubeBoundary.sideIndex k 0) ⟨k, hk⟩ ≠
        (f ≫ CubeBoundary.sideIndex k 1) ⟨k, hk⟩ := fun h => by
      have h₀ := CubeBoundary.comp_sideIndex_val_self hk 0 f 0
      have h₁ := CubeBoundary.comp_sideIndex_val_self hk 1 f 0
      rw [h, h₁] at h₀
      exact absurd h₀ one_ne_zero
    rcases NUpleSimplicialSpace.cellRel_of_eq e' with h | ⟨i, hi, c, hc⟩
    · exact absurd (congrFun h _) hne
    have hik : (i : ℕ) < k := by
      by_contra h
      exact hne (hi ⟨k, hk⟩ (not_lt.1 h))
    refine (mem_cubeBoundary_iff _).2 ⟨i, hik, CubeBoundary.not_surjective_of_forall_val_eq
      (CubeBoundary.cellIndex_len_of_lt hik) _ c fun t => ?_⟩
    refine (CubeBoundary.comp_sideIndex_val_of_ne 0 f i hik.ne t).symm.trans ?_
    rw [hc]
    rfl
  · rintro m ⟨_, f, hf, rfl⟩
    obtain ⟨i, hi, hfi⟩ := (mem_cubeBoundary_iff f).1 hf
    have hval := val_eq_of_not_surjective (CubeBoundary.cellIndex_len_of_lt hi) _ hfi
    let x : (walkingCell.{u} N k).obj m :=
      ULift.up (Quot.mk _ (f.down ≫ CubeBoundary.projIndex k))
    by_cases hik : (i : ℕ) = k
    · obtain rfl : i = ⟨k, hk⟩ := Fin.ext hik
      have hlt : ((f.down ⟨k, hk⟩).toOrderHom 0 : ℕ) < 2 :=
        ((f.down ⟨k, hk⟩).toOrderHom 0).isLt.trans_eq
          (congrArg (· + 1) (CubeBoundary.cellIndex_len_of_lt hi))
      have h := CubeBoundary.comp_projIndex_comp_sideIndex hk ⟨_, hlt⟩ f.down hval
      obtain ⟨ε, hε⟩ : ∃ ε : Fin 2, ε = ⟨_, hlt⟩ := ⟨_, rfl⟩
      rw [← hε] at h
      have hx : (cellBoundarySide hk ε).app m x = ⟨(cubeToCell N (k + 1)).app m f, f, hf, rfl⟩ :=
        Subtype.ext (ULift.ext _ _ (congrArg (Quot.mk _) h))
      fin_cases ε
      · exact Or.inl ⟨x, hx⟩
      · exact Or.inr ⟨x, hx⟩
    · refine Or.inl ⟨x, Subtype.ext (ULift.ext _ _ (Quot.sound ⟨i, fun j hj => ?_, _,
        eq_const_of_not_surjective (CubeBoundary.cellIndex_len_of_lt hi) _ ?_⟩))⟩
      · have hjk : (j : ℕ) ≠ k := by
          have : (j : ℕ) ≤ i := hj
          omega
        ext t
        exact (CubeBoundary.comp_sideIndex_val_of_ne 0 _ j hjk t).trans
          (CubeBoundary.comp_projIndex_val_of_ne f.down j hjk t)
      · exact CubeBoundary.not_surjective_of_forall_val_eq (CubeBoundary.cellIndex_len_of_lt hi) _ _
          fun t => (CubeBoundary.comp_sideIndex_val_of_ne 0 _ i hik t).trans
            ((CubeBoundary.comp_projIndex_val_of_ne f.down i hik t).trans (hval t))

end HigherCat
