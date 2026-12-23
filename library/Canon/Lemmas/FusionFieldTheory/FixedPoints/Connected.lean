/-
Homotopy fixed points of a connected simplicial group in a space with one obstruction.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Relative
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Translate
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.Lemmas.HigherCat.LoopingReplacement
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Fixed points of a connected group through a null-homotopic orbit map

Let a simplicial group `G`, each vertex of which is joined to the unit by an edge, act on `Y`,
and let `y` be a vertex. If the loops of `G` die in `Y` along the orbit map of `y`, and the
component of `y` fills all boundaries of dimension at least three, then `y` underlies a homotopy
fixed point.

* `FusionFieldTheory.exists_fixedPoint_of_relative`: the general criterion through an auxiliary
  space with an action.
* `FusionFieldTheory.exists_fixedPoint_of_orbit_null`: the criterion for a connected group.
* `FusionFieldTheory.exists_fixedPoint_of_orbit_null_component`: the same, with fillers asked
  only in the component of `y`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace FusionFieldTheory

open homotopyFixedPoints (universalSpace)

variable {G Y : SSet.{u}} [GrpObj G] [ModObj G Y]

/-- A space with an action that fills boundaries below dimension `d`, mapping equivariantly to
`Y` so that its boundaries of dimension `d` die there, gives a homotopy fixed point of `Y` when
`Y` fills the boundaries of larger dimension. -/
theorem exists_fixedPoint_of_relative {Y' : SSet.{u}} [ModObj G Y'] (φ : Y' ⟶ Y) [IsModHom G φ]
    (d : ℕ)
    (hlow : ∀ n, n < d → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y',
      ∃ g : Δ[n] ⟶ Y', ∂Δ[n].ι ≫ g = F)
    (hmid : ∀ F : (∂Δ[d] : SSet.{u}) ⟶ Y', ∃ g : Δ[d] ⟶ Y, ∂Δ[d].ι ≫ g = F ≫ φ)
    (hhigh : ∀ n, d < n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y,
      ∃ g : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ g = F) :
    ∃ h : (homotopyFixedPoints G Y) _⦋0⦌, 0 < d → ∃ y : Y' _⦋0⦌,
      (homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h = φ.app _ y := by
  obtain ⟨a, ha⟩ := exists_equivariantHom_of_relative (P := universalSpace G)
    (fun _ p => smulApp_universalSpace_injective G p) φ d hlow hmid hhigh
  refine ⟨a, fun hd => ?_⟩
  obtain ⟨y, hy⟩ := ha 0 hd fun _ => oneApp G _
  refine ⟨y, (homotopyFixedPoints.forget_app_apply G Y _ a).trans (Eq.trans ?_ hy)⟩
  exact congrArg (fun b => a.1.app (op ⦋0⦌) b fun _ => oneApp G _)
    (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

/-- The orbit map of a vertex. -/
def orbitAt (G : SSet.{u}) {Y : SSet.{u}} [GrpObj G] [ModObj G Y] (y : Y _⦋0⦌) : G ⟶ Y where
  app c := ↾fun g => smulApp G Y g (Y.map (c.unop.const ⦋0⦌ 0).op y)
  naturality c d θ := by
    ext g
    refine Eq.trans ?_ (map_smulApp G Y θ g _).symm
    exact congrArg (smulApp G Y _) (Functor.map_comp_apply Y (c.unop.const ⦋0⦌ 0).op θ y)

/-- The orbit map sends a vertex of the group to the translate of the vertex. -/
theorem orbitAt_app_zero (y : Y _⦋0⦌) (g : G _⦋0⦌) :
    (orbitAt G y).app (op ⦋0⦌) g = smulApp G Y g y := by
  change smulApp G Y g (Y.map _ y) = _
  rw [show ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]

/-- In a simplicial group whose vertices are joined to the unit by edges, any two vertices are
joined by an edge. -/
theorem exists_edge_of_edges_from_one
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g) (a b : G _⦋0⦌) :
    ∃ e : G _⦋1⦌, G.δ 1 e = a ∧ G.δ 0 e = b := by
  obtain ⟨e, h₁, h₀⟩ := hG (mulApp G (invApp G a) b)
  refine ⟨mulApp G (G.σ 0 a) e, ?_, ?_⟩
  · refine (map_mulApp G _ _ _).trans ?_
    change mulApp G (G.δ 1 (G.σ 0 a)) (G.δ 1 e) = a
    rw [h₁, mulApp_oneApp]
    exact SSet.δ_comp_σ_succ_apply 0 a
  · refine (map_mulApp G _ _ _).trans ?_
    change mulApp G (G.δ 0 (G.σ 0 a)) (G.δ 0 e) = b
    rw [h₀, show G.δ 0 (G.σ 0 a) = a from SSet.δ_comp_σ_self_apply 0 a, ← mulApp_assoc,
      mulApp_invApp, oneApp_mulApp]

/-- **Fixed points of a connected group with a null orbit loop**: the vertex `y` underlies a
homotopy fixed point when the loops of the group die along its orbit map and all boundaries of
dimension at least three have fillers. -/
theorem exists_fixedPoint_of_orbit_null (y : Y _⦋0⦌)
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (h₂ : ∀ F : (∂Δ[2] : SSet.{u}) ⟶ G, ∃ s : Δ[2] ⟶ Y, ∂Δ[2].ι ≫ s = F ≫ orbitAt G y)
    (hY : ∀ n, 3 ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y,
      ∃ s : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ s = F) :
    ∃ h : (homotopyFixedPoints G Y) _⦋0⦌,
      (homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h = y := by
  let _ := ModObj.regular G
  have hφ : IsModHom G (orbitAt G y) := (isModHom_iff_smulApp G G Y _).2 fun c g p =>
    mulApp_smulApp G Y g p _
  have hlow : ∀ n, n < 2 → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ G,
      ∃ g : Δ[n] ⟶ G, ∂Δ[n].ι ≫ g = F := by
    intro n hn F
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · refine ⟨SSet.yonedaEquiv.symm (oneApp G _), ?_⟩
      ext
    · obtain ⟨e, h₁, h₀⟩ := exists_edge_of_edges_from_one hG
        (SSet.yonedaEquiv (SSet.boundary.ι 1 ≫ F)) (SSet.yonedaEquiv (SSet.boundary.ι 0 ≫ F))
      refine ⟨SSet.yonedaEquiv.symm e, SSet.boundary.hom_ext fun k => ?_⟩
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · exact h₀
      · exact h₁
  obtain ⟨h, hh⟩ := exists_fixedPoint_of_relative (G := G) (orbitAt G y) 2 hlow h₂ fun n hn => hY n hn
  obtain ⟨a, ha⟩ := hh two_pos
  exact exists_fixedPoint_forget_eq_of_smul a y h (ha.trans (orbitAt_app_zero y a))

/-- A union of components is stable under the action of a group whose vertices are joined to
the unit. -/
theorem smulApp_mem_componentsSubcomplex
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (S : Set (SSet.π₀ Y)) {c : SimplexCategoryᵒᵖ} (g : G.obj c) {s : Y.obj c}
    (hs : s ∈ (componentsSubcomplex Y S).obj c) :
    smulApp G Y g s ∈ (componentsSubcomplex Y S).obj c := by
  have key : ∀ (a : G _⦋0⦌) (v : Y _⦋0⦌), SSet.π₀.mk (smulApp G Y a v) = SSet.π₀.mk v := by
    intro a v
    obtain ⟨e, h₁, h₀⟩ := hG a
    refine (SSet.π₀.sound (SSet.Edge.mk (smulApp G Y e (Y.σ 0 v)) ?_ ?_)).symm
    · refine (map_smulApp G Y _ _ _).trans ?_
      change smulApp G Y (G.δ 1 e) (Y.δ 1 (Y.σ 0 v)) = v
      rw [h₁, oneApp_smulApp]
      exact SSet.δ_comp_σ_succ_apply 0 v
    · refine (map_smulApp G Y _ _ _).trans ?_
      change smulApp G Y (G.δ 0 e) (Y.δ 0 (Y.σ 0 v)) = smulApp G Y a v
      rw [h₀, show Y.δ 0 (Y.σ 0 v) = v from SSet.δ_comp_σ_self_apply 0 v]
  intro i
  have h : vertex (n := c.unop) (smulApp G Y g s) i =
      smulApp G Y (vertex (n := c.unop) g i) (vertex (n := c.unop) s i) :=
    map_smulApp G Y _ g s
  rw [h, key]
  exact hs i

/-- The action of a connected simplicial group on a union of components. -/
@[reducible] def componentsModObj
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (S : Set (SSet.π₀ Y)) : ModObj G (componentsSubcomplex Y S : SSet.{u}) where
  smul :=
    { app := fun c => ↾fun x =>
        ⟨smulApp G Y x.1 x.2.1, smulApp_mem_componentsSubcomplex hG S x.1 x.2.2⟩
      naturality := fun c d θ => by
        ext x
        exact Subtype.ext (map_smulApp G Y θ x.1 x.2.1).symm }
  one_smul := by
    ext c x
    exact Subtype.ext (oneApp_smulApp G Y x.2.1)
  mul_smul := by
    ext c x
    exact Subtype.ext (mulApp_smulApp G Y x.1.1 x.1.2 x.2.1)

/-- The criterion for a connected group with fillers asked only in the component of the
vertex. -/
theorem exists_fixedPoint_of_orbit_null_component (y : Y _⦋0⦌)
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (h₂ : ∀ F : (∂Δ[2] : SSet.{u}) ⟶ G, ∃ s : Δ[2] ⟶ Y, ∂Δ[2].ι ≫ s = F ≫ orbitAt G y)
    (hY : ∀ n, 3 ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y,
      (∀ v : (∂Δ[n] : SSet.{u}) _⦋0⦌, SSet.π₀.mk (F.app _ v) = SSet.π₀.mk y) →
        ∃ s : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ s = F) :
    ∃ h : (homotopyFixedPoints G Y) _⦋0⦌,
      (homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h = y := by
  let C := componentsSubcomplex Y {SSet.π₀.mk y}
  let _ := componentsModObj hG ({SSet.π₀.mk y} : Set (SSet.π₀ Y))
  have hi : IsModHom G C.ι := (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl
  let y' : (C : SSet.{u}) _⦋0⦌ := ⟨y, mem_componentsSubcomplex_zero.2 rfl⟩
  -- a simplex of positive dimension, or a vertex, lies in the component when its first vertex does
  have key : ∀ {n : ℕ} (s : Δ[n] ⟶ Y) (v : (Δ[n] : SSet.{u}) _⦋0⦌),
      s.app _ v ∈ C.obj _ → ∃ t : Δ[n] ⟶ (C : SSet.{u}), t ≫ C.ι = s := by
    intro n s v hv
    have hw : ∀ w : (Δ[n] : SSet.{u}) _⦋0⦌,
        SSet.π₀.mk (s.app _ w) ∈ ({SSet.π₀.mk y} : Set (SSet.π₀ Y)) := fun w => by
      rw [← SSet.mapπ₀_mk, Subsingleton.elim (SSet.π₀.mk w) (SSet.π₀.mk v), SSet.mapπ₀_mk]
      exact mem_componentsSubcomplex_zero.1 hv
    obtain ⟨t, ht⟩ := (isComponentwiseMono_componentsSubcomplex {SSet.π₀.mk y}).exists_lift s
      fun w => ⟨⟨s.app _ w, mem_componentsSubcomplex_zero.2 (hw w)⟩, rfl⟩
    exact ⟨t, ht⟩
  have h₂' : ∀ F : (∂Δ[2] : SSet.{u}) ⟶ G,
      ∃ s : Δ[2] ⟶ (C : SSet.{u}), ∂Δ[2].ι ≫ s = F ≫ orbitAt G y' := by
    intro F
    obtain ⟨s, hs⟩ := h₂ F
    have hv : (∂Δ[2] : SSet.{u}) _⦋0⦌ :=
      (SSet.boundary.ι (0 : Fin 3)).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
    have e : s.app _ hv.1 = ((orbitAt G y').app _ (F.app _ hv)).1 :=
      congrArg (fun ψ => ψ.app _ hv) hs
    obtain ⟨t, ht⟩ := key s hv.1 (e ▸ ((orbitAt G y').app _ (F.app _ hv)).2)
    refine ⟨t, (cancel_mono C.ι).1 ?_⟩
    rw [Category.assoc, ht, hs]
    rfl
  have hY' : ∀ n, 3 ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ (C : SSet.{u}),
      ∃ s : Δ[n] ⟶ (C : SSet.{u}), ∂Δ[n].ι ≫ s = F := by
    intro n hn F
    obtain ⟨s, hs⟩ := hY n hn (F ≫ C.ι) fun v => Set.mem_singleton_iff.1 (mem_componentsSubcomplex_zero.1 (F.app _ v).2)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hv : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
      (SSet.boundary.ι (0 : Fin (n + 2))).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
    have e : s.app _ hv.1 = (F.app _ hv).1 := congrArg (fun ψ => ψ.app _ hv) hs
    obtain ⟨t, ht⟩ := key s hv.1 (e ▸ (F.app _ hv).2)
    refine ⟨t, (cancel_mono C.ι).1 ?_⟩
    rw [Category.assoc, ht, hs]
  obtain ⟨h, hh⟩ := exists_fixedPoint_of_orbit_null y' hG h₂' hY'
  let x : (equivariantHom G (C : SSet.{u}) Y).toSSet _⦋0⦌ :=
    ⟨_, (ofNatTrans_mem_equivariantHom_iff G _ _ C.ι _).2 hi⟩
  refine ⟨(homotopyFixedPoints.map x).app (op ⦋0⦌) h, ?_⟩
  rw [homotopyFixedPoints.forget_map_app, hh]
  rfl

end FusionFieldTheory
