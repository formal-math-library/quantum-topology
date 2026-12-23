import Canon.InfinityCat.AltSlice
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory

/-!
# Objects under an object

The fat slice of a simplicial set under one of its vertices `x`, read through the homotopies from
`x`: a map into it is a homotopy that starts constant at `x`, and a vertex is an edge out of `x`.
It contracts onto its vertex at the degenerate edge.

## Main definitions and results

* `InfinityCat.altSliceUnder`, `InfinityCat.altSliceUnder.mk`, `InfinityCat.altSliceUnder.edge`.
* `InfinityCat.altSliceUnder.exists_mk_eq`: every map into it is given by a homotopy.
* `InfinityCat.altSliceUnder.exists_contraction`: the contraction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C Z Z' : SSet.{u}}

/-- The fat slice under an object. -/
noncomputable abbrev altSliceUnder (x : C _⦋0⦌) : SSet.{u} :=
  altSlice (SSet.const x : Δ[0] ⟶ C)

namespace altSliceUnder

variable {x : C _⦋0⦌}

/-- The map given by a homotopy that starts at `x`. -/
noncomputable def mk (G : Z ⊗ Δ[1] ⟶ C) (h : ι₀ ≫ G = SSet.const x) : Z ⟶ altSliceUnder x :=
  altSlice.lift ((snd Δ[0] Z ▷ Δ[1]) ≫ G) (ι₁ ≫ G)
    (by rw [ι₀_comp_assoc, h, comp_const, comp_const]) (by rw [ι₁_comp_assoc])

/-- The objects of the map of a homotopy are its end `1`. -/
theorem mk_forget (G : Z ⊗ Δ[1] ⟶ C) (h : ι₀ ≫ G = SSet.const x) :
    mk G h ≫ altSlice.forget _ = ι₁ ≫ G :=
  altSlice.lift_forget' _ _ _ _

/-- The map of a homotopy restricts to that of the restricted homotopy. -/
theorem comp_mk (i : Z' ⟶ Z) (G : Z ⊗ Δ[1] ⟶ C) (h : ι₀ ≫ G = SSet.const x) :
    i ≫ mk G h = mk (i ▷ Δ[1] ≫ G) (by rw [ι₀_comp_assoc, h, comp_const]) := by
  rw [mk, altSlice.comp_lift, mk]
  congr 1

/-- Every map is given by a homotopy. -/
theorem exists_mk_eq (f : Z ⟶ altSliceUnder x) :
    ∃ (G : Z ⊗ Δ[1] ⟶ C) (h : ι₀ ≫ G = SSet.const x), mk G h = f := by
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq f
  let s : Z ⟶ Δ[0] ⊗ Z := lift (stdSimplex.isTerminalObj₀.from Z) (𝟙 Z)
  have hs : snd Δ[0] Z ≫ s = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
  refine ⟨s ▷ Δ[1] ≫ G, by rw [ι₀_comp_assoc, h₀, comp_const, comp_const], ?_⟩
  have e₁ : (snd Δ[0] Z ▷ Δ[1]) ≫ (s ▷ Δ[1]) ≫ G = G := by
    rw [← comp_whiskerRight_assoc, hs, id_whiskerRight, Category.id_comp]
  have e₂ : ι₁ ≫ s ▷ Δ[1] ≫ G = v := by
    rw [ι₁_comp_assoc, h₁, lift_snd_assoc, Category.id_comp]
  simp only [mk, e₁, e₂]

/-- The edge of a vertex. -/
noncomputable def edge (v : (altSliceUnder x) _⦋0⦌) : Δ[1] ⟶ C :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ v.1.1

/-- The edge of a vertex of the map of a homotopy. -/
theorem edge_mk (G : Z ⊗ Δ[1] ⟶ C) (h : ι₀ ≫ G = SSet.const x) (z : Z _⦋0⦌) :
    edge ((mk G h).app _ z) = lift (SSet.const z) (𝟙 Δ[1]) ≫ G := by
  change lift _ _ ≫ ((Δ[0] : SSet.{u}) ◁ SSet.yonedaEquiv.symm z) ▷ Δ[1] ≫
    (snd Δ[0] Z ▷ Δ[1]) ≫ G = _
  rw [← comp_whiskerRight_assoc, lift_whiskerRight_assoc, whiskerLeft_snd]
  refine congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ Z => lift φ (𝟙 Δ[1]) ≫ G) ?_
  exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Z => _ ≫ snd Δ[0] Δ[0] ≫ φ)
    (yonedaEquiv_symm_zero z)).trans (by simp only [comp_const])

/-- The object of a vertex is the end of its edge. -/
theorem forget_app (v : (altSliceUnder x) _⦋0⦌) :
    (altSlice.forget (SSet.const x : Δ[0] ⟶ C)).app _ v =
      (edge v).app _ (stdSimplex.obj₀Equiv.symm 1) := by
  obtain ⟨G, h, hG⟩ := exists_mk_eq (SSet.yonedaEquiv.symm v)
  let d : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hv : (mk G h).app _ d = v := by
    rw [hG, yonedaEquiv_symm_zero]
    exact const_app_vertex v d
  rw [← hv, edge_mk]
  exact congrArg (fun φ : Δ[0] ⟶ C => φ.app _ d) (mk_forget G h)

/-- The edge of a vertex starts at `x`. -/
theorem edge_app_zero (v : (altSliceUnder x) _⦋0⦌) :
    (edge v).app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
  obtain ⟨G, h, hG⟩ := exists_mk_eq (SSet.yonedaEquiv.symm v)
  let d : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hv : (mk G h).app _ d = v := by
    rw [hG, yonedaEquiv_symm_zero]
    exact const_app_vertex v d
  rw [← hv, edge_mk]
  exact (congrArg (fun φ : Δ[0] ⟶ C => φ.app _ d) h).trans (const_app_vertex x d)

/-- The degenerate edge as a vertex. -/
noncomputable def id (x : C _⦋0⦌) : (altSliceUnder x) _⦋0⦌ :=
  (mk (SSet.const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C) (comp_const _ _)).app _
    (stdSimplex.obj₀Equiv.symm 0)

/-- The edge of the vertex at the degenerate edge. -/
theorem edge_id (x : C _⦋0⦌) : edge (id x) = SSet.const x := by
  rw [id, edge_mk, comp_const]

/-- The minimum of two points of the interval. -/
def intervalMeet : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app _ := ↾fun q => stdSimplex.objMk
    ⟨fun l => min (stdSimplex.asOrderHom q.1 l) (stdSimplex.asOrderHom q.2 l), fun _ _ hab =>
      min_le_min ((stdSimplex.asOrderHom q.1).monotone hab)
        ((stdSimplex.asOrderHom q.2).monotone hab)⟩
  naturality _ _ _ := rfl

/-- The objects under `x` contract from the vertex at the degenerate edge, along their edges. -/
theorem exists_contraction (x : C _⦋0⦌) :
    ∃ φ : altSliceUnder x ⊗ Δ[1] ⟶ altSliceUnder x,
      ι₀ ≫ φ = SSet.const (id x) ∧ ι₁ ≫ φ = 𝟙 _ ∧
      lift (SSet.const (id x)) (𝟙 Δ[1]) ≫ φ = SSet.const (id x) ∧
      ∀ v, lift (SSet.const v) (𝟙 Δ[1]) ≫ φ ≫ altSlice.forget _ = edge v := by
  obtain ⟨G, h, hG⟩ := exists_mk_eq (𝟙 (altSliceUnder x))
  let X := altSliceUnder x
  let ω : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalMeet) ≫ G
  have hω₀ : ι₀ ≫ ω = SSet.const x := by
    have : ι₀ ≫ ω = fst X Δ[1] ≫ ι₀ ≫ G := by
      ext d ⟨v, t⟩
      refine congrArg (fun s => G.app d (v, s)) (stdSimplex.ext _ _ fun l => ?_)
      exact min_eq_right (Fin.zero_le (stdSimplex.asOrderHom t l))
    rw [this, h, comp_const]
  have hedge : ∀ v : X _⦋0⦌, lift (SSet.const v) (𝟙 Δ[1]) ≫ G = edge v := fun v => by
    rw [← edge_mk G h v, hG]
    rfl
  have hid : lift (SSet.const (id x)) (𝟙 Δ[1]) ≫ G = SSet.const x := by
    rw [hedge, edge_id]
  have hconst : ∀ (Y : SSet.{u}) (h' : ι₀ ≫ (SSet.const x : Y ⊗ Δ[1] ⟶ C) = SSet.const x),
      mk (SSet.const x) h' = SSet.const (id x) := fun Y h' => by
    let P : SSet.{u} := Δ[0]
    have hP : mk (SSet.const x : P ⊗ Δ[1] ⟶ C) (comp_const _ _) = SSet.const (id x) :=
      (SSet.yonedaEquiv.symm_apply_apply _).symm.trans ((congrArg SSet.yonedaEquiv.symm
        (congrArg ((mk _ _).app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))).trans (yonedaEquiv_symm_zero _))
    have := congrArg (stdSimplex.isTerminalObj₀.from Y ≫ ·) hP
    simp only [comp_mk, comp_const] at this
    exact this
  refine ⟨mk ω hω₀, ?_, ?_, ?_, fun v => ?_⟩
  · have e : ι₀ ▷ Δ[1] ≫ ω = SSet.const x := by
      have : ι₀ ▷ Δ[1] ≫ ω = fst X Δ[1] ≫ ι₀ ≫ G := by
        ext d ⟨v, t⟩
        refine congrArg (fun s => G.app d (v, s)) (stdSimplex.ext _ _ fun l => ?_)
        exact min_eq_left (Fin.zero_le (stdSimplex.asOrderHom t l))
      rw [this, h, comp_const]
    simp only [comp_mk, e]
    exact hconst _ _
  · have e : ι₁ ▷ Δ[1] ≫ ω = G := by
      ext d ⟨v, t⟩
      refine congrArg (fun s => G.app d (v, s)) (stdSimplex.ext _ _ fun l => ?_)
      exact min_eq_right (Fin.le_last (stdSimplex.asOrderHom t l))
    simp only [comp_mk, e]
    exact hG
  · have e : lift (SSet.const (id x)) (𝟙 Δ[1]) ▷ Δ[1] ≫ ω = SSet.const x := by
      have : lift (SSet.const (id x)) (𝟙 Δ[1]) ▷ Δ[1] ≫ ω =
          intervalMeet ≫ lift (SSet.const (id x)) (𝟙 Δ[1]) ≫ G := rfl
      rw [this, hid, comp_const]
    simp only [comp_mk, e]
    exact hconst _ _
  · rw [mk_forget, ← hedge v]
    ext d t
    refine congrArg (fun s => G.app d (_, s)) (stdSimplex.ext _ _ fun l => ?_)
    exact min_eq_left (Fin.le_last (stdSimplex.asOrderHom t l))

end altSliceUnder

end InfinityCat
