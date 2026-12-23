import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianThree
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Homotopy classes of edges over an edge of the base

Let `p : X ⟶ S` be an inner fibration over a quasicategory, `η` an edge of `S` and `e` a
`p`-coCartesian edge over `η`.  Triangles over the degenerate triangle of `η` with first edge `e`
pass homotopies between their last edges in the fibre at the target of `η` to homotopies over `η`
between their long edges, and back.  A homotopy over `η` from the left is also one from the right.
So a coCartesian edge `e : x ⟶ x'` and a Cartesian edge `b : y ⟶ y'` over `η` identify the
morphisms from `x` to `y` in the fibre at the start with those from `x'` to `y'` in the fibre at
the end, Cartesian edges being the edges whose opposites are coCartesian (Lurie, *Higher topos
theory*, Proposition 2.4.4.2).

## Main results

* `InfinityCat.exists_right_homotopy_of_triangles`, `InfinityCat.exists_left_homotopy_of_triangles`:
  homotopic edges of a fibre have homotopic composites.
* `InfinityCat.IsCoCartesianEdge.exists_homotopy_of_triangles`: edges with homotopic composites
  with a coCartesian edge are homotopic.
* `InfinityCat.exists_right_homotopy_of_left`: homotopies from the left are homotopies from the
  right.
* `InfinityCat.exists_equiv_fibre_hom_of_coCartesian_cartesian`: the identification.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S} {η : S _⦋1⦌}

/-- Triangles `(e, r, f)`, `(e, r', f')` over the degenerate triangle of `η` and a homotopy from
`r` to `r'` in the fibre at the end of `η` give a homotopy from `f` to `f'` over `η`. -/
theorem exists_right_homotopy_of_triangles [InnerFibration p] (s s' u : X _⦋2⦌)
    (h : X.δ 2 s' = X.δ 2 s) (hs : p.app _ s = S.σ 1 η) (hs' : p.app _ s' = S.σ 1 η)
    (hu₂ : X.δ 2 u = X.δ 0 s) (hu₁ : X.δ 1 u = X.δ 0 s')
    (hu : p.app _ u = S.σ 1 (S.σ 0 (S.δ 0 η))) :
    ∃ v : X _⦋2⦌, X.δ 2 v = X.δ 1 s ∧ X.δ 1 v = X.δ 1 s' ∧ X.δ 0 v = X.δ 0 u ∧
      p.app _ v = S.σ 1 η := by
  obtain ⟨Z, hZ₀, hZ₂, hZ₃, hZ⟩ := exists_tetrahedron_over₁ p u s' s hu₂ hu₁ h (S.σ 2 (S.σ 1 η))
    ((δ_comp_σ_of_le_apply (i := 0) (j := 1) (Fin.zero_le _) _).trans
      ((congrArg (S.σ 1) (δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) η)).trans
        hu.symm))
    ((δ_comp_σ_self_apply 2 _).trans hs'.symm) ((δ_comp_σ_succ_apply 2 _).trans hs.symm)
  refine ⟨X.δ 1 Z, ?_, ?_, ?_, ?_⟩
  · rw [← hZ₃]
    exact (δ_comp_δ_apply (S := X) (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) Z).symm
  · rw [← hZ₂]
    exact (δ_comp_δ_apply (S := X) (i := (1 : Fin 3)) (j := (1 : Fin 3)) le_rfl Z).symm
  · rw [← hZ₀]
    exact (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl Z)
  · rw [δ_naturality_apply, hZ]
    exact (δ_comp_σ_of_le_apply (i := 1) (j := 1) le_rfl _).trans
      (congrArg (S.σ 1) (δ_comp_σ_self_apply 1 η))

/-- Triangles `(m, b, f)`, `(m', b, f')` over the degenerate triangle of `η` and a homotopy from
`m` to `m'` in the fibre at the start of `η` give a homotopy from `f` to `f'` over `η`. -/
theorem exists_left_homotopy_of_triangles [InnerFibration p] (s s' u : X _⦋2⦌)
    (h : X.δ 0 s' = X.δ 0 s) (hs : p.app _ s = S.σ 0 η) (hs' : p.app _ s' = S.σ 0 η)
    (hu₀ : X.δ 0 u = X.δ 2 s) (hu₁ : X.δ 1 u = X.δ 2 s')
    (hu : p.app _ u = S.σ 0 (S.σ 0 (S.δ 1 η))) :
    ∃ v : X _⦋2⦌, X.δ 0 v = X.δ 1 s ∧ X.δ 1 v = X.δ 1 s' ∧ X.δ 2 v = X.δ 2 u ∧
      p.app _ v = S.σ 0 η := by
  obtain ⟨Z, hZ₀, hZ₁, hZ₃, hZ⟩ := exists_tetrahedron_over₂ p s s' u hu₁.symm hu₀.symm h.symm
    (S.σ 0 (S.σ 0 η))
    ((δ_comp_σ_self_apply 0 _).trans hs.symm) ((δ_comp_σ_succ_apply 0 _).trans hs'.symm)
    (by
      rw [hu, δ_comp_σ_of_gt'_apply (i := (3 : Fin 4)) (j := (0 : Fin 3)) (by decide)]
      exact congrArg (S.σ 0)
        (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) η))
  refine ⟨X.δ 2 Z, ?_, ?_, ?_, ?_⟩
  · rw [← hZ₀]
    exact (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) Z)
  · rw [← hZ₁]
    exact (δ_comp_δ_apply (S := X) (i := (1 : Fin 3)) (j := (1 : Fin 3)) le_rfl Z)
  · rw [← hZ₃]
    exact (δ_comp_δ_apply (S := X) (i := (2 : Fin 3)) (j := (2 : Fin 3)) le_rfl Z).symm
  · rw [δ_naturality_apply, hZ,
      δ_comp_σ_of_gt'_apply (i := (2 : Fin 4)) (j := (0 : Fin 3)) (by decide)]
    exact congrArg (S.σ 0) (δ_comp_σ_succ_apply (0 : Fin 2) η)

/-- Triangles `(e, r, f)`, `(e, r', f')` with `e` coCartesian and a homotopy from `f` to `f'`
over `η` give a homotopy from `r` to `r'` in the fibre at the end of `η`. -/
theorem IsCoCartesianEdge.exists_homotopy_of_triangles (s s' v : X _⦋2⦌)
    (he : IsCoCartesianEdge p (X.δ 2 s)) (h : X.δ 2 s' = X.δ 2 s) (hs : p.app _ s = S.σ 1 η)
    (hs' : p.app _ s' = S.σ 1 η) (hv₂ : X.δ 2 v = X.δ 1 s) (hv₁ : X.δ 1 v = X.δ 1 s')
    (hv : p.app _ v = S.σ 1 η) :
    ∃ u : X _⦋2⦌, X.δ 2 u = X.δ 0 s ∧ X.δ 1 u = X.δ 0 s' ∧ X.δ 0 u = X.δ 0 v ∧
      p.app _ u = S.σ 1 (S.σ 0 (S.δ 0 η)) := by
  obtain ⟨Z, hZ₁, hZ₂, hZ₃, hZ⟩ := he.exists_three_simplex v s' s rfl h hv₂ hv₁
    (S.σ 2 (S.σ 1 η))
    ((δ_comp_σ_of_le_apply (i := 1) (j := 1) le_rfl _).trans
      ((congrArg (S.σ 1) (δ_comp_σ_self_apply 1 η)).trans hv.symm))
    ((δ_comp_σ_self_apply 2 _).trans hs'.symm) ((δ_comp_σ_succ_apply 2 _).trans hs.symm)
  refine ⟨X.δ 0 Z, ?_, ?_, ?_, ?_⟩
  · rw [← hZ₃]
    exact (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide) Z).symm
  · rw [← hZ₂]
    exact (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) Z).symm
  · rw [← hZ₁]
    exact (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl Z).symm
  · rw [δ_naturality_apply, hZ]
    exact (δ_comp_σ_of_le_apply (i := 0) (j := 1) (Fin.zero_le _) _).trans
      (congrArg (S.σ 1) (δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) η))

/-- A homotopy over `η` from the left gives one from the right. -/
theorem exists_right_homotopy_of_left [Quasicategory S] (hp : InnerFibration p) (v : X _⦋2⦌)
    {a : X _⦋0⦌} (hv₂ : X.δ 2 v = X.σ 0 a) (hv : p.app _ v = S.σ 0 η) :
    ∃ w : X _⦋2⦌, X.δ 2 w = X.δ 0 v ∧ X.δ 1 w = X.δ 1 v ∧
      X.δ 0 w = X.σ 0 (X.δ 0 (X.δ 1 v)) ∧ p.app _ w = S.σ 1 η := by
  let f := X.δ 1 v
  have hf : p.app _ f = η := by
    rw [δ_naturality_apply, hv]
    exact δ_comp_σ_succ_apply 0 η
  have ha : X.δ 1 f = a := by
    refine (δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl v).symm.trans ?_
    change X.δ 1 (X.δ 2 v) = a
    rw [hv₂]
    exact δ_comp_σ_succ_apply 0 a
  have he : IsCoCartesianEdge p (X.δ 2 v) := hv₂ ▸ isCoCartesianEdge_σ hp a
  obtain ⟨Z, hZ₁, hZ₂, hZ₃, hZ⟩ := he.exists_three_simplex (X.σ 1 f) (X.σ 0 f) v rfl
    (by
      rw [hv₂, ← ha]
      exact δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) f)
    (δ_comp_σ_succ_apply 1 f) ((δ_comp_σ_self_apply 1 f).trans (δ_comp_σ_succ_apply 0 f).symm)
    (S.σ 0 (S.σ 1 η))
    ((δ_comp_σ_succ_apply 0 _).trans (by rw [σ_naturality_apply, hf]))
    ((δ_comp_σ_of_gt'_apply (i := (2 : Fin 4)) (j := (0 : Fin 3)) (by decide) _).trans
      ((congrArg (S.σ 0) (δ_comp_σ_self_apply 1 η)).trans (by rw [σ_naturality_apply, hf])))
    ((δ_comp_σ_of_gt'_apply (i := (3 : Fin 4)) (j := (0 : Fin 3)) (by decide) _).trans
      ((congrArg (S.σ 0) (δ_comp_σ_succ_apply 1 η)).trans hv.symm))
  refine ⟨X.δ 0 Z, ?_, ?_, ?_, ?_⟩
  · rw [← hZ₃]
    exact (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide) Z).symm
  · refine (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) Z).symm.trans
      ?_
    rw [show X.δ (1 : Fin 3).succ Z = X.σ 0 f from hZ₂]
    exact δ_comp_σ_self_apply 0 f
  · refine (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl Z).symm.trans ?_
    rw [show X.δ (0 : Fin 3).succ Z = X.σ 1 f from hZ₁]
    exact δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) f
  · rw [δ_naturality_apply, hZ]
    exact δ_comp_σ_self_apply 0 _

/-- Triangles `(m, b, f)`, `(m', b, f')` with `b` Cartesian and a homotopy from `f` to `f'`
over `η` give a homotopy from `m` to `m'` in the fibre at the start of `η`. -/
theorem exists_homotopy_of_cartesian_triangles (s s' v : X _⦋2⦌)
    (hb : IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm (X.δ 0 s)))
    (h : X.δ 0 s' = X.δ 0 s) (hs : p.app _ s = S.σ 0 η) (hs' : p.app _ s' = S.σ 0 η)
    (hv₀ : X.δ 0 v = X.δ 1 s) (hv₁ : X.δ 1 v = X.δ 1 s') (hv : p.app _ v = S.σ 0 η) :
    ∃ u : X _⦋2⦌, X.δ 0 u = X.δ 2 s ∧ X.δ 1 u = X.δ 2 s' ∧ X.δ 2 u = X.δ 2 v ∧
      p.app _ u = S.σ 0 (S.σ 0 (S.δ 1 η)) := by
  have hp : ∀ t : X _⦋2⦌, p.app _ t = S.σ 0 η →
      (opFunctor.map p).app _ (opObjEquiv.symm t) = S.op.σ 1 (opObjEquiv.symm η) := fun t ht => by
    rw [op_σ]
    exact congrArg opObjEquiv.symm ht
  obtain ⟨u, h₂, h₁, h₀, hu⟩ := IsCoCartesianEdge.exists_homotopy_of_triangles
    (p := opFunctor.map p) (η := opObjEquiv.symm η)
    (opObjEquiv.symm s) (opObjEquiv.symm s') (opObjEquiv.symm v)
    (by simpa using hb) (by simpa using h) (hp s hs) (hp s' hs')
    (by simpa using hv₀) (by simpa using hv₁) (hp v hv)
  refine ⟨opObjEquiv u, ?_, ?_, ?_, ?_⟩
  · simpa using h₂
  · simpa using h₁
  · simpa using h₀
  · simp only [op_σ, op_δ] at hu
    simpa [opFunctor_map] using hu

/-- A homotopy over `η` from the right gives one from the left. -/
theorem exists_left_homotopy_of_right [Quasicategory S] [InnerFibration p] (v : X _⦋2⦌)
    {c : X _⦋0⦌} (hv₀ : X.δ 0 v = X.σ 0 c) (hv : p.app _ v = S.σ 1 η) :
    ∃ w : X _⦋2⦌, X.δ 0 w = X.δ 2 v ∧ X.δ 1 w = X.δ 1 v ∧
      X.δ 2 w = X.σ 0 (X.δ 1 (X.δ 1 v)) ∧ p.app _ w = S.σ 0 η := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨w, h₂, h₁, h₀, hw⟩ := exists_right_homotopy_of_left (p := opFunctor.map p)
    (η := opObjEquiv.symm η) SSet.JoyalHorn.innerFibration_op (opObjEquiv.symm v)
    (a := opObjEquiv.symm c) (by simpa using hv₀)
    (by rw [op_σ]; exact congrArg opObjEquiv.symm hv)
  refine ⟨opObjEquiv w, ?_, ?_, ?_, ?_⟩
  · simpa using h₂
  · simpa using h₁
  · simpa using h₀
  · simp only [op_σ] at hw
    simpa [opFunctor_map] using hw

/-- An edge of a fibre lies over the degenerate edge at its point of the base. -/
theorem app_edge_of_fibre {t : S _⦋0⦌} (e : (fibre p t : SSet.{u}) _⦋1⦌) :
    p.app _ e.1 = S.σ 0 t := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff t _).1 e.2
  obtain rfl := Subsingleton.elim f (SimplexCategory.σ 0)
  exact hf.symm

/-- An edge over a degenerate edge is an edge of the fibre. -/
theorem exists_fibre_edge_of_app_eq {t : S _⦋0⦌} {x y : (fibre p t : SSet.{u}) _⦋0⦌}
    (r : X _⦋1⦌) (h₁ : X.δ 1 r = x.1) (h₀ : X.δ 0 r = y.1) (hr : p.app _ r = S.σ 0 t) :
    ∃ e : Edge x y, e.edge.1 = r :=
  ⟨Edge.mk ⟨r, (Subcomplex.mem_ofSimplex_obj_iff t _).2 ⟨SimplexCategory.σ 0, hr.symm⟩⟩
    (Subtype.ext h₁) (Subtype.ext h₀), rfl⟩

/-- A simplex of a fibre of dimension two lies over the doubly degenerate simplex. -/
theorem app_two_simplex_of_fibre {t : S _⦋0⦌} (u : (fibre p t : SSet.{u}) _⦋2⦌) :
    p.app _ u.1 = S.σ 1 (S.σ 0 t) ∧ p.app _ u.1 = S.σ 0 (S.σ 0 t) := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff t _).1 u.2
  constructor <;> rw [← hf]
  · exact (congrArg (fun φ : ⦋2⦌ ⟶ ⦋0⦌ => S.map φ.op t) (Subsingleton.elim f
      (SimplexCategory.σ 1 ≫ SimplexCategory.σ 0))).trans (Functor.map_comp_apply S
      (SimplexCategory.σ 0).op (SimplexCategory.σ 1).op t)
  · exact (congrArg (fun φ : ⦋2⦌ ⟶ ⦋0⦌ => S.map φ.op t) (Subsingleton.elim f
      (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0))).trans (Functor.map_comp_apply S
      (SimplexCategory.σ 0).op (SimplexCategory.σ 0).op t)

/-- Two edges of a fibre with one class are joined by homotopies from both sides over the doubly
degenerate simplex. -/
theorem exists_homotopies_of_homMk_eq [InnerFibration p] {t : S _⦋0⦌}
    {x y : (fibre p t : SSet.{u}) _⦋0⦌} {e e' : Edge x y}
    (h : HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated) :
    (∃ u : X _⦋2⦌, X.δ 2 u = e.edge.1 ∧ X.δ 1 u = e'.edge.1 ∧ X.δ 0 u = X.σ 0 y.1 ∧
      p.app _ u = S.σ 1 (S.σ 0 t)) ∧
    ∃ u : X _⦋2⦌, X.δ 0 u = e.edge.1 ∧ X.δ 1 u = e'.edge.1 ∧ X.δ 2 u = X.σ 0 x.1 ∧
      p.app _ u = S.σ 0 (S.σ 0 t) := by
  obtain ⟨R⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id y) e').2 (by
    erw [HomotopyCategory.homMk_id, Category.comp_id]
    exact h)
  obtain ⟨L⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id x) e e').2 (by
    erw [HomotopyCategory.homMk_id, Category.id_comp]
    exact h)
  exact ⟨⟨R.simplex.1, congrArg Subtype.val R.d₂, congrArg Subtype.val R.d₁,
    congrArg Subtype.val R.d₀, (app_two_simplex_of_fibre R.simplex).1⟩,
    ⟨L.simplex.1, congrArg Subtype.val L.d₀, congrArg Subtype.val L.d₁,
    congrArg Subtype.val L.d₂, (app_two_simplex_of_fibre L.simplex).2⟩⟩

/-- A homotopy over the doubly degenerate simplex between edges of a fibre gives one class. -/
theorem homMk_eq_of_homotopy [InnerFibration p] {t : S _⦋0⦌}
    {x y : (fibre p t : SSet.{u}) _⦋0⦌} {e e' : Edge x y} (u : X _⦋2⦌)
    (hu : p.app _ u = S.σ 1 (S.σ 0 t) ∨ p.app _ u = S.σ 0 (S.σ 0 t))
    (h : (X.δ 2 u = e.edge.1 ∧ X.δ 1 u = e'.edge.1 ∧ X.δ 0 u = X.σ 0 y.1) ∨
      (X.δ 0 u = e.edge.1 ∧ X.δ 1 u = e'.edge.1 ∧ X.δ 2 u = X.σ 0 x.1)) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  let v : (fibre p t : SSet.{u}) _⦋2⦌ := ⟨u, (Subcomplex.mem_ofSimplex_obj_iff t _).2
    ⟨SimplexCategory.const ⦋2⦌ ⦋0⦌ 0, by
      rcases hu with hu | hu <;> refine Eq.trans ?_ hu.symm
      · exact (congrArg (fun φ : ⦋2⦌ ⟶ ⦋0⦌ => S.map φ.op t) (Subsingleton.elim _
          (SimplexCategory.σ 1 ≫ SimplexCategory.σ 0))).trans (Functor.map_comp_apply S
          (SimplexCategory.σ 0).op (SimplexCategory.σ 1).op t)
      · exact (congrArg (fun φ : ⦋2⦌ ⟶ ⦋0⦌ => S.map φ.op t) (Subsingleton.elim _
          (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0))).trans (Functor.map_comp_apply S
          (SimplexCategory.σ 0).op (SimplexCategory.σ 0).op t)⟩⟩
  rcases h with ⟨h₂, h₁, h₀⟩ | ⟨h₀, h₁, h₂⟩
  · have c := (TwoCells.nonempty_compStruct_iff e (Edge.id y) e').1
      ⟨Edge.CompStruct.mk v (Subtype.ext h₂) (Subtype.ext h₀) (Subtype.ext h₁)⟩
    erw [HomotopyCategory.homMk_id, Category.comp_id] at c
    exact c
  · have c := (TwoCells.nonempty_compStruct_iff (Edge.id x) e e').1
      ⟨Edge.CompStruct.mk v (Subtype.ext h₂) (Subtype.ext h₀) (Subtype.ext h₁)⟩
    erw [HomotopyCategory.homMk_id, Category.id_comp] at c
    exact c

/-- A morphism of the fibre at the end, composed with an edge over `η`, factors through a
Cartesian edge over `η` by a morphism of the fibre at the start. -/
theorem exists_triangles_of_cartesian [InnerFibration p]
    {s t : S _⦋0⦌} (η : Edge s t) {x y : (fibre p s : SSet.{u}) _⦋0⦌}
    {x' y' : (fibre p t : SSet.{u}) _⦋0⦌} (c : Edge x.1 x'.1) (b : Edge y.1 y'.1)
    (hb : IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm b.edge))
    (hcp : p.app _ c.edge = η.edge) (hbp : p.app _ b.edge = η.edge) (r : Edge x' y') :
    ∃ (m : Edge x y) (v w : X _⦋2⦌), X.δ 2 v = m.edge.1 ∧ X.δ 0 v = b.edge ∧
      p.app _ v = S.σ 0 η.edge ∧ X.δ 2 w = c.edge ∧ X.δ 0 w = r.edge.1 ∧
      p.app _ w = S.σ 1 η.edge ∧ X.δ 1 v = X.δ 1 w := by
  have hs₁ : S.δ 1 η.edge = s := η.src_eq
  have ht₀ : S.δ 0 η.edge = t := η.tgt_eq
  obtain ⟨w, hw₂, hw₀, hw⟩ := exists_triangle_over p c.edge r.edge.1
    (c.tgt_eq.trans (congrArg Subtype.val r.src_eq).symm) (S.σ 1 η.edge)
    ((δ_comp_σ_succ_apply 1 η.edge).trans hcp.symm)
    ((δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) η.edge).trans
      ((congrArg (S.σ 0) ht₀).trans (app_edge_of_fibre r.edge).symm))
  have hn : X.δ 0 (X.δ 1 w) = y'.1 := by
    refine (δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl w).trans ?_
    change X.δ 0 (X.δ 0 w) = y'.1
    rw [hw₀]
    exact congrArg Subtype.val r.tgt_eq
  obtain ⟨v', hv₂, hv₁, hv⟩ := hb.exists_two_simplex (opObjEquiv.symm (X.δ 1 w))
    (by simpa using hn.trans b.tgt_eq.symm) (S.op.σ 1 (opObjEquiv.symm η.edge))
    ((δ_comp_σ_succ_apply 1 _).trans (congrArg opObjEquiv.symm hbp.symm))
    ((δ_comp_σ_self_apply 1 _).trans (congrArg opObjEquiv.symm
      (show η.edge = p.app _ (X.δ 1 w) by
        rw [δ_naturality_apply, hw]
        exact (δ_comp_σ_self_apply 1 η.edge).symm)))
  let v := opObjEquiv v'
  have hv₀ : X.δ 0 v = b.edge := by simpa [v] using hv₂
  have hv₁' : X.δ 1 v = X.δ 1 w := by simpa [v] using hv₁
  have hv' : p.app _ v = S.σ 0 η.edge := by
    simp only [op_σ] at hv
    simpa [v, opFunctor_map] using hv
  obtain ⟨m, hm⟩ := exists_fibre_edge_of_app_eq (x := x) (y := y) (X.δ 2 v)
    ((δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl v).trans
      ((congrArg (X.δ 1) hv₁').trans
        ((δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl w).symm.trans
          ((congrArg (X.δ 1) hw₂).trans c.src_eq))))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) v).trans
      ((congrArg (X.δ 1) hv₀).trans b.src_eq))
    (by
      rw [δ_naturality_apply, hv']
      exact (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide)
        η.edge).trans (congrArg (S.σ 0) hs₁))
  exact ⟨m, v, w, hm.symm, hv₀, hv', hw₂, hw₀, hw, hv₁'⟩

/-- **Morphisms through a coCartesian and a Cartesian edge.**  A coCartesian edge `c` from `x` to
`x'` and a Cartesian edge `b` from `y` to `y'` over one edge of the base identify the morphisms
from `x` to `y` in the fibre at its start with those from `x'` to `y'` in the fibre at its end:
`m` corresponds to `r` when `m` followed by `b` and `c` followed by `r` have a common composite. -/
theorem exists_equiv_fibre_hom_of_coCartesian_cartesian [Quasicategory S] [InnerFibration p]
    {s t : S _⦋0⦌} (η : Edge s t) {x y : (fibre p s : SSet.{u}) _⦋0⦌}
    {x' y' : (fibre p t : SSet.{u}) _⦋0⦌} (c : Edge x.1 x'.1) (b : Edge y.1 y'.1)
    (hc : IsCoCartesianEdge p c.edge)
    (hb : IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm b.edge))
    (hcp : p.app _ c.edge = η.edge) (hbp : p.app _ b.edge = η.edge) :
    ∃ Φ : (HomotopyCategory.mk (V := (truncation 2).obj (fibre p s : SSet.{u})) x ⟶
        HomotopyCategory.mk y) ≃
      (HomotopyCategory.mk (V := (truncation 2).obj (fibre p t : SSet.{u})) x' ⟶
        HomotopyCategory.mk y'),
      ∀ (m : Edge x y) (r : Edge x' y') (n : Edge x.1 y'.1),
        (∃ σ : Edge.CompStruct (m.map (fibre p s).ι) b n, p.app _ σ.simplex = S.σ 0 η.edge) →
        (∃ σ : Edge.CompStruct c (r.map (fibre p t).ι) n, p.app _ σ.simplex = S.σ 1 η.edge) →
        Φ (HomotopyCategory.homMk m.toTruncated) = HomotopyCategory.homMk r.toTruncated := by
  have hs₁ : S.δ 1 η.edge = s := η.src_eq
  have ht₀ : S.δ 0 η.edge = t := η.tgt_eq
  let P : Edge x y → Edge x' y' → Prop := fun m r => ∃ v w : X _⦋2⦌,
    (X.δ 2 v = m.edge.1 ∧ X.δ 0 v = b.edge ∧ p.app _ v = S.σ 0 η.edge) ∧
    (X.δ 2 w = c.edge ∧ X.δ 0 w = r.edge.1 ∧ p.app _ w = S.σ 1 η.edge) ∧ X.δ 1 v = X.δ 1 w
  have hr : ∀ m, ∃ r, P m r := fun m => by
    obtain ⟨v, hv₂, hv₀, hv⟩ := exists_triangle_over p m.edge.1 b.edge
      ((congrArg Subtype.val m.tgt_eq).trans b.src_eq.symm) (S.σ 0 η.edge)
      ((δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) η.edge).trans
        ((congrArg (S.σ 0) hs₁).trans (app_edge_of_fibre m.edge).symm))
      ((δ_comp_σ_self_apply 0 η.edge).trans hbp.symm)
    have hn : X.δ 1 (X.δ 1 v) = x.1 := by
      refine (δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl v).symm.trans ?_
      change X.δ 1 (X.δ 2 v) = x.1
      rw [hv₂]
      exact congrArg Subtype.val m.src_eq
    obtain ⟨w, hw₂, hw₁, hw⟩ := hc.exists_two_simplex (X.δ 1 v) (hn.trans c.src_eq.symm)
      (S.σ 1 η.edge) ((δ_comp_σ_succ_apply 1 η.edge).trans hcp.symm)
      (by
        rw [δ_naturality_apply, hv]
        exact (δ_comp_σ_self_apply 1 η.edge).trans (δ_comp_σ_succ_apply 0 η.edge).symm)
    obtain ⟨r, hr⟩ := exists_fibre_edge_of_app_eq (x := x') (y := y') (X.δ 0 w)
      ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) w).symm.trans
        ((congrArg (X.δ 0) hw₂).trans c.tgt_eq))
      ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl w).symm.trans
        ((congrArg (X.δ 0) hw₁).trans
          ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl v).trans
            ((congrArg (X.δ 0) hv₀).trans b.tgt_eq))))
      (by
        rw [δ_naturality_apply, hw]
        exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) η.edge).trans
          (congrArg (S.σ 0) ht₀))
    exact ⟨r, v, w, ⟨hv₂, hv₀, hv⟩, ⟨hw₂, hr.symm, hw⟩, hw₁.symm⟩
  have hm : ∀ r, ∃ m, P m r := fun r => by
    obtain ⟨m, v, w, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
      exists_triangles_of_cartesian η c b hb hcp hbp r
    exact ⟨m, v, w, ⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩, h₇⟩
  have forward : ∀ m r m' r', P m r → P m' r' →
      HomotopyCategory.homMk m.toTruncated = HomotopyCategory.homMk m'.toTruncated →
      HomotopyCategory.homMk r.toTruncated = HomotopyCategory.homMk r'.toTruncated := by
    rintro m r m' r' ⟨v, w, ⟨hv₂, hv₀, hv⟩, ⟨hw₂, hw₀, hw⟩, hn⟩
      ⟨v', w', ⟨hv₂', hv₀', hv'⟩, ⟨hw₂', hw₀', hw'⟩, hn'⟩ h
    obtain ⟨-, u, hu₀, hu₁, hu₂, hu⟩ := exists_homotopies_of_homMk_eq h
    obtain ⟨L, hL₀, hL₁, hL₂, hL⟩ := exists_left_homotopy_of_triangles v v' u
      (hv₀'.trans hv₀.symm) hv hv' (hu₀.trans hv₂.symm) (hu₁.trans hv₂'.symm) (hs₁.symm ▸ hu)
    obtain ⟨R, hR₂, hR₁, hR₀, hR⟩ := exists_right_homotopy_of_left ‹InnerFibration p› L
      (hL₂.trans hu₂) hL
    obtain ⟨u', hu₂', hu₁', hu₀', hu'⟩ := IsCoCartesianEdge.exists_homotopy_of_triangles w w' R
      (hw₂.symm ▸ hc) (hw₂'.trans hw₂.symm) hw hw' (hR₂.trans (hL₀.trans hn))
      (hR₁.trans (hL₁.trans hn')) hR
    refine homMk_eq_of_homotopy u' (Or.inl (ht₀ ▸ hu'))
      (Or.inl ⟨hu₂'.trans hw₀, hu₁'.trans hw₀', hu₀'.trans (hR₀.trans (congrArg (X.σ 0) ?_))⟩)
    rw [hL₁, hn']
    refine (δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl w').trans ?_
    change X.δ 0 (X.δ 0 w') = y'.1
    rw [hw₀']
    exact congrArg Subtype.val r'.tgt_eq
  have backward : ∀ m r m' r', P m r → P m' r' →
      HomotopyCategory.homMk r.toTruncated = HomotopyCategory.homMk r'.toTruncated →
      HomotopyCategory.homMk m.toTruncated = HomotopyCategory.homMk m'.toTruncated := by
    rintro m r m' r' ⟨v, w, ⟨hv₂, hv₀, hv⟩, ⟨hw₂, hw₀, hw⟩, hn⟩
      ⟨v', w', ⟨hv₂', hv₀', hv'⟩, ⟨hw₂', hw₀', hw'⟩, hn'⟩ h
    obtain ⟨⟨u, hu₂, hu₁, hu₀, hu⟩, -⟩ := exists_homotopies_of_homMk_eq h
    obtain ⟨R, hR₂, hR₁, hR₀, hR⟩ := exists_right_homotopy_of_triangles w w' u
      (hw₂'.trans hw₂.symm) hw hw' (hu₂.trans hw₀.symm) (hu₁.trans hw₀'.symm) (ht₀.symm ▸ hu)
    obtain ⟨L, hL₀, hL₁, hL₂, hL⟩ := exists_left_homotopy_of_right R (hR₀.trans hu₀) hR
    obtain ⟨u', hu₀', hu₁', hu₂', hu'⟩ := exists_homotopy_of_cartesian_triangles v v' L
      (hv₀.symm ▸ hb) (hv₀'.trans hv₀.symm) hv hv' (hL₀.trans (hR₂.trans hn.symm))
      (hL₁.trans (hR₁.trans hn'.symm)) hL
    refine homMk_eq_of_homotopy u' (Or.inr (hs₁ ▸ hu'))
      (Or.inr ⟨hu₀'.trans hv₂, hu₁'.trans hv₂', hu₂'.trans (hL₂.trans (congrArg (X.σ 0) ?_))⟩)
    rw [hR₁, ← hn']
    refine (δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl v').symm.trans ?_
    change X.δ 1 (X.δ 2 v') = x.1
    rw [hv₂']
    exact congrArg Subtype.val m'.src_eq
  choose rOf hrOf using hr
  choose mOf hmOf using hm
  have : Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre p s
  have : Quasicategory (fibre p t : SSet.{u}) := quasicategory_fibre p t
  choose repS hrepS using fun φ : HomotopyCategory.mk (V := (truncation 2).obj
    (fibre p s : SSet.{u})) x ⟶ HomotopyCategory.mk y => TwoCells.exists_homMk_eq φ
  choose repT hrepT using fun φ : HomotopyCategory.mk (V := (truncation 2).obj
    (fibre p t : SSet.{u})) x' ⟶ HomotopyCategory.mk y' => TwoCells.exists_homMk_eq φ
  refine ⟨{ toFun := fun φ => HomotopyCategory.homMk (rOf (repS φ)).toTruncated
            invFun := fun ψ => HomotopyCategory.homMk (mOf (repT ψ)).toTruncated
            left_inv := fun φ =>
              (backward _ _ _ _ (hmOf _) (hrOf _) (hrepT _)).trans (hrepS φ)
            right_inv := fun ψ =>
              (forward _ _ _ _ (hrOf _) (hmOf _) (hrepS _)).trans (hrepT ψ) }, ?_⟩
  rintro m r n ⟨v, hv⟩ ⟨w, hw⟩
  exact forward _ _ m r (hrOf _) ⟨v.simplex, w.simplex, ⟨v.d₂, v.d₀, hv⟩, ⟨w.d₂, w.d₀, hw⟩,
    v.d₁.trans w.d₁.symm⟩ (hrepS _)

end InfinityCat
