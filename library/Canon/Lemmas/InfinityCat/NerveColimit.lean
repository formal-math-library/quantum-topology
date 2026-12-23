import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration

/-!
# Colimit cocones in the nerve of a category

A colimit cocone in the nerve of a category, in the sense of `InfinityCat.IsColimitCocone`, is
the same as a colimit cocone in the category, in the sense of Mathlib's `Limits.IsColimit`.

* `InfinityCat.prismIso`: the prism map is an isomorphism from `nerve J ⊗ Δ[m]` to
  `nerve (Fin (m + 1) × J)`.
* `InfinityCat.altSlice.exists_eq_simplexMk`: a simplex of the slice of `nerve D` under the
  nerve of a functor `F` is a chain of `D` together with a natural transformation from `F` to
  the chain.
* `InfinityCat.isDiscreteLeftFibration_proj`: the projection from the slice of a nerve under
  the nerve of a functor is a discrete left fibration.
* `InfinityCat.isColimitCocone_nerveCocone_iff`: the nerve of a cocone is a colimit cocone
  exactly when the cocone is a colimit cocone.
* `InfinityCat.hasColimitsOfShape_nerve_nerve_iff`: the nerve of `D` admits colimits indexed by
  the nerve of `J` exactly when `D` admits colimits indexed by `J`.
* `InfinityCat.preservesColimitsOfShape_nerve_nerveMap_iff`: the nerve of a functor preserves
  colimits indexed by the nerve of `J` exactly when the functor preserves colimits indexed by
  `J`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {J D : Type u} [Category.{v} J] [Category.{v} D]

/-- The inverse of the prism map: a chain of pairs in `Fin (m + 1) × J` is sent to the chain
of second components together with the monotone map of first components. -/
def prismInv (J : Type u) [Category.{v} J] (m : ℕ) :
    nerve (Fin (m + 1) × J) ⟶ nerve J ⊗ Δ[m] where
  app n := ↾fun ρ ↦ (ρ ⋙ CategoryTheory.Prod.snd _ _,
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk (ρ ⋙ CategoryTheory.Prod.fst _ _).toOrderHom))
  naturality n k φ := by
    refine ConcreteCategory.hom_ext _ _ fun ρ ↦ ?_
    rfl

/-- The prism map is an isomorphism from `nerve J ⊗ Δ[m]` to the nerve of `Fin (m + 1) × J`. -/
def prismIso (J : Type u) [Category.{v} J] (m : ℕ) :
    nerve J ⊗ Δ[m] ≅ nerve (Fin (m + 1) × J) where
  hom := prismMap J m
  inv := prismInv J m
  hom_inv_id := by
    ext n ⟨σ, t⟩
    · rfl
    · apply stdSimplex.objEquiv.injective
      ext i
      rfl
  inv_hom_id := by
    ext n ρ
    rfl

/-- The prism map followed by the projection to `J` is the projection. -/
theorem prismMap_comp_nerveMap_snd (J : Type u) [Category.{v} J] (m : ℕ) :
    prismMap J m ≫ nerveMap (CategoryTheory.Prod.snd (Fin (m + 1)) J) = fst _ _ := by
  ext n ⟨σ, t⟩
  rfl

/-- The prism map followed by the projection to `Fin (m + 1)` and a chain `τ` of length `m` is
the projection to `Δ[m]` followed by the simplex `τ`. -/
theorem prismMap_comp_nerveMap_fst (J : Type u) [Category.{v} J] {m : ℕ}
    (τ : ComposableArrows D m) :
    prismMap J m ≫ nerveMap (CategoryTheory.Prod.fst (Fin (m + 1)) J ⋙ τ) =
      snd _ _ ≫ SSet.yonedaEquiv.symm τ := by
  ext n ⟨σ, t⟩
  rfl

namespace altSlice

section Leg

variable {K C : SSet.{u}} {p : K ⟶ C}

/-- The leg at a vertex `k` of `K` of a vertex of the slice under `p : K ⟶ C`: the edge of `C`
from `p k` to the apex that the vertex of the slice gives over `k`. -/
noncomputable def legEdge (s : (altSlice p) _⦋0⦌) (k : K _⦋0⦌) : C _⦋1⦌ :=
  s.1.1.app _ (((K ⊗ Δ[0]).σ 0 (k, yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))),
    yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : ((K ⊗ Δ[0]) ⊗ Δ[1]) _⦋1⦌)

/-- In a strict Segal simplicial set, a vertex of the slice under `p` is determined by its
apex and its legs. -/
theorem vertex_ext [C.IsStrictSegal] {s t : (altSlice p) _⦋0⦌}
    (h : (proj p).app _ s = (proj p).app _ t) (hl : ∀ k, legEdge s k = legEdge t k) : s = t := by
  have h' : s.1.2 = t.1.2 := by rw [snd_eq_const s, snd_eq_const t, h]
  refine obj_ext (cylinder_hom_ext ?_ ?_ fun x ↦ ?_) h'
  · rw [s.2.1, t.2.1]
  · rw [s.2.2, t.2.2, h']
  · have hx : x = (x.1, yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) :=
      Prod.ext rfl (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    rw [hx]
    exact hl x.1

end Leg

variable {J D : Type u} [Category.{v} J] [Category.{v} D] {F : J ⥤ D}

/-- The simplex of the slice under the nerve of `F : J ⥤ D` given by a chain `τ` of `D` of
length `n` and a natural transformation from `F`, seen as a functor on `Fin (n + 1) × J`, to
`τ`: a compatible family of `n + 1` cocones under `F` whose points form the chain `τ`. -/
noncomputable def simplexMk {n : ℕ} (τ : ComposableArrows D n)
    (α : CategoryTheory.Prod.snd (Fin (n + 1)) J ⋙ F ⟶
      CategoryTheory.Prod.fst (Fin (n + 1)) J ⋙ τ) :
    (altSlice (nerveMap F)) _⦋n⦌ :=
  ⟨⟨(prismMap J n ▷ Δ[1]) ≫ nerveHomotopy α, SSet.yonedaEquiv.symm τ⟩, by
    constructor
    · rw [ι₀_comp_assoc, ι₀_nerveHomotopy]
      exact congrArg (· ≫ nerveMap F) (prismMap_comp_nerveMap_snd J n)
    · rw [ι₁_comp_assoc, ι₁_nerveHomotopy]
      exact prismMap_comp_nerveMap_fst J τ⟩

/-- Every simplex of the slice under the nerve of a functor is given by a chain and a natural
transformation. -/
theorem exists_eq_simplexMk {n : ℕ} (s : (altSlice (nerveMap F)) _⦋n⦌) :
    ∃ (τ : ComposableArrows D n) (α : CategoryTheory.Prod.snd (Fin (n + 1)) J ⋙ F ⟶
      CategoryTheory.Prod.fst (Fin (n + 1)) J ⋙ τ), s = simplexMk τ α := by
  obtain ⟨⟨G, v⟩, h₀, h₁⟩ := s
  change ι₀ ≫ G = fst _ _ ≫ nerveMap F at h₀
  change ι₁ ≫ G = snd _ _ ≫ v at h₁
  let G' : nerve (Fin (n + 1) × J) ⊗ Δ[1] ⟶ nerve D := ((prismIso J n).inv ▷ Δ[1]) ≫ G
  have h₀' : ι₀ ≫ G' = nerveMap (CategoryTheory.Prod.snd (Fin (n + 1)) J ⋙ F) := by
    change ι₀ ≫ ((prismIso J n).inv ▷ Δ[1]) ≫ G = _
    rw [ι₀_comp_assoc, h₀, ← prismMap_comp_nerveMap_snd J n, Category.assoc]
    exact (prismIso J n).inv_hom_id_assoc _
  have h₁' : ι₁ ≫ G' =
      nerveMap (CategoryTheory.Prod.fst (Fin (n + 1)) J ⋙ SSet.yonedaEquiv v) := by
    change ι₁ ≫ ((prismIso J n).inv ▷ Δ[1]) ≫ G = _
    rw [ι₁_comp_assoc, h₁]
    have hv : v = SSet.yonedaEquiv.symm (SSet.yonedaEquiv v) := (Equiv.symm_apply_apply _ _).symm
    rw [hv, ← prismMap_comp_nerveMap_fst J (SSet.yonedaEquiv v), ← hv]
    exact (prismIso J n).inv_hom_id_assoc _
  refine ⟨SSet.yonedaEquiv v, homotopyTransformation G' h₀' h₁',
    obj_ext ?_ (Equiv.symm_apply_apply _ _).symm⟩
  change G = (prismMap J n ▷ Δ[1]) ≫ nerveHomotopy (homotopyTransformation G' h₀' h₁')
  rw [← eq_nerveHomotopy G' h₀' h₁']
  change G = ((prismIso J n).hom ▷ Δ[1]) ≫ ((prismIso J n).inv ▷ Δ[1]) ≫ G
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- A natural transformation from `F`, seen as a functor on `Fin (n + 1) × J`, to a chain `τ`
is determined by its components over `0`: the component at `(i, j)` is the component at
`(0, j)` followed by the morphism of the chain from `0` to `i`. -/
theorem app_eq_app_zero_comp {n : ℕ} {τ : ComposableArrows D n}
    (α : CategoryTheory.Prod.snd (Fin (n + 1)) J ⋙ F ⟶
      CategoryTheory.Prod.fst (Fin (n + 1)) J ⋙ τ) (i : Fin (n + 1)) (j : J) :
    α.app (i, j) = α.app (0, j) ≫ τ.map (homOfLE (Fin.zero_le i)) := by
  have h := α.naturality (X := ((0 : Fin (n + 1)), j)) (Y := (i, j))
    (homOfLE (Fin.zero_le i), 𝟙 j)
  simpa using h

/-- The first component of the `i`-th vertex of the simplex given by a chain and a natural
transformation `α`: the map of the restriction of `α` to `{i} × J`. -/
theorem map_const_simplexMk_fst {n : ℕ} (τ : ComposableArrows D n)
    (α : CategoryTheory.Prod.snd (Fin (n + 1)) J ⋙ F ⟶
      CategoryTheory.Prod.fst (Fin (n + 1)) J ⋙ τ) (i : Fin (n + 1)) :
    ((altSlice (nerveMap F)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op (simplexMk τ α)).1.1 =
      (prismMap J 0 ▷ Δ[1]) ≫ nerveHomotopy (Functor.whiskerLeft
        ((SimplexCategory.toCat.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).toFunctor.prod (𝟭 J))
        α) := by
  calc ((altSlice (nerveMap F)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op (simplexMk τ α)).1.1
      = ((nerve J ◁ stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ▷ Δ[1]) ≫
          (prismMap J n ▷ Δ[1]) ≫ nerveHomotopy α := rfl
    _ = (((nerve J ◁ stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ prismMap J n) ▷ Δ[1]) ≫
          nerveHomotopy α := (comp_whiskerRight_assoc _ _ _ _).symm
    _ = ((prismMap J 0 ≫ nerveMap ((SimplexCategory.toCat.map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).toFunctor.prod (𝟭 J))) ▷ Δ[1]) ≫ nerveHomotopy α :=
        congrArg (fun g ↦ (g ▷ Δ[1]) ≫ nerveHomotopy α) (whiskerLeft_map_prismMap J _)
    _ = (prismMap J 0 ▷ Δ[1]) ≫ (nerveMap ((SimplexCategory.toCat.map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).toFunctor.prod (𝟭 J)) ▷ Δ[1]) ≫ nerveHomotopy α :=
        comp_whiskerRight_assoc _ _ _ _
    _ = _ := congrArg (_ ≫ ·) (whiskerRight_nerveMap_comp_nerveHomotopy _ α)

/-- A simplex of the slice under the nerve of a functor given by a chain `τ` and a natural
transformation is determined by `τ` and its vertex `0`. -/
theorem simplexMk_injective {n : ℕ} {τ : ComposableArrows D n}
    {α β : CategoryTheory.Prod.snd (Fin (n + 1)) J ⋙ F ⟶
      CategoryTheory.Prod.fst (Fin (n + 1)) J ⋙ τ}
    (h : (altSlice (nerveMap F)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (simplexMk τ α) =
      (altSlice (nerveMap F)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (simplexMk τ β)) :
    α = β := by
  have h₁ := congrArg (fun s ↦ s.1.1) h
  rw [map_const_simplexMk_fst, map_const_simplexMk_fst] at h₁
  have h₂ := congrArg (fun g ↦ ((prismIso J 0).inv ▷ Δ[1]) ≫ g) h₁
  have e : ∀ g : nerve (Fin 1 × J) ⊗ Δ[1] ⟶ nerve D,
      ((prismIso J 0).inv ▷ Δ[1]) ≫ (prismMap J 0 ▷ Δ[1]) ≫ g = g := fun g ↦ by
    change ((prismIso J 0).inv ▷ Δ[1]) ≫ ((prismIso J 0).hom ▷ Δ[1]) ≫ g = g
    rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [e, e] at h₂
  have h₃ := nerveHomotopy_injective h₂
  ext ⟨i, j⟩
  rw [app_eq_app_zero_comp α, app_eq_app_zero_comp β]
  congr 1
  exact NatTrans.congr_app h₃ ((0 : Fin 1), j)

/-- A simplex of the slice under the nerve of a functor is determined by its projection and
its vertex `0`. -/
theorem eq_of_map_const_zero_eq {n : ℕ} {s t : (altSlice (nerveMap F)) _⦋n⦌}
    (hv : s.1.2 = t.1.2)
    (h : (altSlice (nerveMap F)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op s =
      (altSlice (nerveMap F)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op t) : s = t := by
  obtain ⟨τ, α, rfl⟩ := exists_eq_simplexMk s
  obtain ⟨τ', β, rfl⟩ := exists_eq_simplexMk t
  obtain rfl : τ = τ' := SSet.yonedaEquiv.symm.injective hv
  rw [simplexMk_injective h]

/-- The legs of the `i`-th vertex of the simplex given by a chain and a natural transformation
`α` are the components of `α` over `i`. -/
theorem legEdge_map_const_simplexMk {n : ℕ} (τ : ComposableArrows D n)
    (α : CategoryTheory.Prod.snd (Fin (n + 1)) J ⋙ F ⟶
      CategoryTheory.Prod.fst (Fin (n + 1)) J ⋙ τ) (i : Fin (n + 1)) (j : J) :
    legEdge ((altSlice (nerveMap F)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op (simplexMk τ α))
      (nerveEquiv.symm j) = ComposableArrows.mk₁ (α.app (i, j)) := by
  have e : (prismMap J 0 ▷ Δ[1]).app _
      ((((nerve J ⊗ Δ[0]).σ 0 (nerveEquiv.symm j, yonedaEquiv (𝟙 (Δ[0] : SSet.{max u v}))),
        yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) : ((nerve J ⊗ Δ[0]) ⊗ Δ[1]) _⦋1⦌)) =
      ((nerve (Fin 1 × J)).σ 0 (nerveEquiv.symm ((0 : Fin 1), j)),
        yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) := by
    refine Prod.ext ?_ rfl
    refine (σ_naturality_apply (prismMap J 0) (n := 0) 0 _).trans ?_
    congr 1
    exact ComposableArrows.ext₀ rfl
  unfold legEdge
  rw [map_const_simplexMk_fst]
  refine (congrArg ((nerveHomotopy _).app _) e).trans ?_
  exact (component_eq_app_σ (nerveHomotopy _) (nerveEquiv.symm ((0 : Fin 1), j))).symm.trans
    (component_nerveHomotopy _ _)

end altSlice

namespace altSlice

variable {J D : Type u} [Category.{v} J] [Category.{v} D] {F : J ⥤ D}

/-- The natural transformation from `F`, seen as a functor on `Fin (n + 1) × J`, to a chain `τ`
of `D` given by a cocone `c` under `F` and a morphism `u` from the point of `c` to the first
object of `τ`: the family of the cocones obtained from `c` by composition with `u` and the
morphisms of the chain. -/
def coconeChain (c : Cocone F) {n : ℕ} (τ : ComposableArrows D n) (u : c.pt ⟶ τ.obj 0) :
    CategoryTheory.Prod.snd (Fin (n + 1)) J ⋙ F ⟶
      CategoryTheory.Prod.fst (Fin (n + 1)) J ⋙ τ where
  app ij := c.ι.app ij.2 ≫ u ≫ τ.map (homOfLE (Fin.zero_le ij.1))
  naturality := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨a, f⟩
    dsimp
    rw [← Category.assoc (F.map f), c.w f, Category.assoc, Category.assoc, ← τ.map_comp]
    congr 3

/-- The vertex `0` of a vertex of a simplicial set is the vertex itself. -/
theorem map_const_zero_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
  rw [SimplexCategory.const_eq_id]
  exact congrFun (congrArg (fun g : X _⦋0⦌ ⟶ X _⦋0⦌ ↦ (g : X _⦋0⦌ → X _⦋0⦌)) (X.map_id _)) x

/-- Every vertex of the slice under the nerve of `F` is given by a cocone under `F`: its apex is
the point of the cocone and its legs are the legs of the cocone. -/
theorem exists_cocone (x : (altSlice (nerveMap F)) _⦋0⦌) :
    ∃ c : Cocone F, (proj (nerveMap F)).app _ x = nerveEquiv.symm c.pt ∧
      ∀ j, legEdge x (nerveEquiv.symm j) = ComposableArrows.mk₁ (c.ι.app j) := by
  obtain ⟨τ, α, rfl⟩ := exists_eq_simplexMk x
  have e : ∀ {j j' : J} (f : j ⟶ j'), (CategoryTheory.Prod.fst (Fin 1) J ⋙ τ).map
      ((𝟙 0, f) : ((0 : Fin 1), j) ⟶ ((0 : Fin 1), j')) = 𝟙 _ := fun f ↦ τ.map_id _
  refine ⟨{ pt := τ.obj 0
            ι := { app := fun j ↦ α.app (0, j)
                   naturality := fun j j' f ↦ by
                    have h := α.naturality (X := ((0 : Fin 1), j)) (Y := ((0 : Fin 1), j'))
                      (𝟙 0, f)
                    rw [e f] at h
                    simpa using h } }, ?_, fun j ↦ ?_⟩
  · refine (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve D) (n := ⦋0⦌)) τ).trans ?_
    exact ComposableArrows.ext₀ rfl
  · rw [← legEdge_map_const_simplexMk τ α 0 j, map_const_zero_zero]

/-- Every cocone under `F` gives a vertex of the slice under the nerve of `F`. -/
theorem exists_vertex (c : Cocone F) :
    ∃ x : (altSlice (nerveMap F)) _⦋0⦌, (proj (nerveMap F)).app _ x = nerveEquiv.symm c.pt ∧
      ∀ j, legEdge x (nerveEquiv.symm j) = ComposableArrows.mk₁ (c.ι.app j) := by
  refine ⟨simplexMk (ComposableArrows.mk₀ c.pt) (coconeChain c (ComposableArrows.mk₀ c.pt) (𝟙 _)),
    Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve D) (n := ⦋0⦌)) _, fun j ↦ ?_⟩
  rw [← map_const_zero_zero (simplexMk _ _), legEdge_map_const_simplexMk]
  change ComposableArrows.mk₁ (c.ι.app j ≫ 𝟙 _ ≫ 𝟙 _) = _
  rw [Category.comp_id, Category.comp_id]

/-- The projection from the slice under the nerve of a functor to the nerve of the target is a
discrete left fibration: a chain of `D` starting at the apex of a cocone lifts uniquely to a
chain of cocones starting at that cocone. -/
theorem isDiscreteLeftFibration_proj (F : J ⥤ D) :
    IsDiscreteLeftFibration (proj (nerveMap F)) := by
  intro n t x h
  obtain ⟨c, hc, hl⟩ := exists_cocone x
  have hpt : c.pt = t.obj 0 :=
    congrArg (fun s : ComposableArrows D 0 ↦ s.obj 0) (hc.symm.trans h)
  have hv : vertexOf (simplexMk t (coconeChain c t (eqToHom hpt))) 0 = x := by
    refine vertex_ext ?_ fun k ↦ ?_
    · exact ((vertexOf_app (proj (nerveMap F)) _ 0).symm.trans
        (congrArg (fun s ↦ vertexOf s 0)
          (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve D) (n := ⦋n⦌)) t))).trans h.symm
    · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
      rw [hl j]
      refine (legEdge_map_const_simplexMk t _ 0 j).trans ?_
      change ComposableArrows.mk₁
        (c.ι.app j ≫ eqToHom hpt ≫ t.map (homOfLE (Fin.zero_le (0 : Fin (n + 1))))) = _
      rw [show homOfLE (Fin.zero_le (0 : Fin (n + 1))) = 𝟙 _ from Subsingleton.elim _ _,
        t.map_id, Category.comp_id, ComposableArrows.mk₁_comp_eqToHom]
  refine ⟨simplexMk t (coconeChain c t (eqToHom hpt)),
    ⟨Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve D) (n := ⦋n⦌)) t, hv⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  exact eq_of_map_const_zero_eq (SSet.yonedaEquiv.injective (hy.trans
    (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve D) (n := ⦋n⦌)) t).symm))
    (hy0.trans hv.symm)

/-- Let `x` and `t` be the vertices of the slice under the nerve of `F` given by two cocones `c`
and `c'`.  A morphism `f` between the points of the cocones is the projection of an edge from
`x` to `t` exactly when it is a morphism of cocones. -/
theorem exists_edge_iff (c c' : Cocone F) (x t : (altSlice (nerveMap F)) _⦋0⦌)
    (hx : ∀ j, legEdge x (nerveEquiv.symm j) = ComposableArrows.mk₁ (c.ι.app j))
    (hx' : (proj (nerveMap F)).app _ x = nerveEquiv.symm c.pt)
    (ht : ∀ j, legEdge t (nerveEquiv.symm j) = ComposableArrows.mk₁ (c'.ι.app j))
    (ht' : (proj (nerveMap F)).app _ t = nerveEquiv.symm c'.pt) (f : c.pt ⟶ c'.pt) :
    (∃ e : (altSlice (nerveMap F)) _⦋1⦌,
      (proj (nerveMap F)).app _ e = ComposableArrows.mk₁ f ∧
        (altSlice (nerveMap F)).δ 1 e = x ∧ (altSlice (nerveMap F)).δ 0 e = t) ↔
      ∀ j, c.ι.app j ≫ f = c'.ι.app j := by
  constructor
  · rintro ⟨e, he, h1, h0⟩ j
    obtain ⟨τ, α, rfl⟩ := exists_eq_simplexMk e
    obtain rfl : τ = ComposableArrows.mk₁ f :=
      (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve D) (n := ⦋1⦌)) τ).symm.trans he
    have l0 := legEdge_map_const_simplexMk (ComposableArrows.mk₁ f) α 0 j
    have l1 := legEdge_map_const_simplexMk (ComposableArrows.mk₁ f) α 1 j
    have e0 : (altSlice (nerveMap F)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        (simplexMk (ComposableArrows.mk₁ f) α) = x := (vertexOf_zero_one _).trans h1
    have e1 : (altSlice (nerveMap F)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        (simplexMk (ComposableArrows.mk₁ f) α) = t := (vertexOf_last_one _).trans h0
    rw [e0, hx j] at l0
    rw [e1, ht j] at l1
    have a0 : c.ι.app j = α.app (0, j) := mk₁_injective l0
    have a1 : c'.ι.app j = α.app (1, j) := mk₁_injective l1
    rw [a0, a1, app_eq_app_zero_comp α 1 j]
    rfl
  · intro hfac
    have hp : (proj (nerveMap F)).app _
        (simplexMk (ComposableArrows.mk₁ f) (coconeChain c (ComposableArrows.mk₁ f) (𝟙 _))) =
        ComposableArrows.mk₁ f :=
      Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve D) (n := ⦋1⦌)) _
    have hv0 : vertexOf (X := nerve D) (n := op ⦋1⦌) (ComposableArrows.mk₁ f) 0 =
        nerveEquiv.symm c.pt := ComposableArrows.ext₀ rfl
    have hv1 : vertexOf (X := nerve D) (n := op ⦋1⦌) (ComposableArrows.mk₁ f) (Fin.last 1) =
        nerveEquiv.symm c'.pt := ComposableArrows.ext₀ rfl
    refine ⟨_, hp, ?_, ?_⟩
    · rw [← vertexOf_zero_one]
      refine vertex_ext ?_ fun k ↦ ?_
      · rw [← vertexOf_app, hp, hv0, hx']
      · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
        rw [hx j]
        refine (legEdge_map_const_simplexMk _ _ 0 j).trans ?_
        change ComposableArrows.mk₁ (c.ι.app j ≫ 𝟙 _ ≫ 𝟙 _) = _
        rw [Category.comp_id, Category.comp_id]
    · rw [← vertexOf_last_one]
      refine vertex_ext ?_ fun k ↦ ?_
      · rw [← vertexOf_app, hp, hv1, ht']
      · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
        rw [ht j, ← hfac j]
        refine (legEdge_map_const_simplexMk _ _ 1 j).trans ?_
        change ComposableArrows.mk₁ (c.ι.app j ≫ 𝟙 _ ≫ f) = _
        rw [Category.id_comp]

/-- A vertex of the slice under the nerve of `F` whose apex and legs are those of a cocone `c`
under `F` is strongly initial exactly when `c` is a colimit cocone. -/
theorem isStronglyInitial_iff_isColimit (c : Cocone F) (x : (altSlice (nerveMap F)) _⦋0⦌)
    (hx : ∀ j, legEdge x (nerveEquiv.symm j) = ComposableArrows.mk₁ (c.ι.app j))
    (hx' : (proj (nerveMap F)).app _ x = nerveEquiv.symm c.pt) :
    IsStronglyInitial x ↔ Nonempty (IsColimit c) := by
  rw [(isDiscreteLeftFibration_proj F).isStronglyInitial_iff x c.pt hx']
  constructor
  · intro H
    refine ⟨IsColimit.ofExistsUnique fun s ↦ ?_⟩
    obtain ⟨t, ht', ht⟩ := exists_vertex s
    obtain ⟨f, hf, hf'⟩ := H t s.pt ht'
    exact ⟨f, (exists_edge_iff c s x t hx hx' ht ht' f).1 hf,
      fun g hg ↦ hf' g ((exists_edge_iff c s x t hx hx' ht ht' g).2 hg)⟩
  · rintro ⟨hc⟩ t b hb
    obtain ⟨c', ht', ht⟩ := exists_cocone t
    obtain rfl : c'.pt = b :=
      congrArg (fun s : ComposableArrows D 0 ↦ s.obj 0) (ht'.symm.trans hb)
    obtain ⟨f, hf, hf'⟩ := hc.existsUnique c'
    exact ⟨f, (exists_edge_iff c c' x t hx hx' ht ht' f).2 hf,
      fun g hg ↦ hf' g ((exists_edge_iff c c' x t hx hx' ht ht' g).1 hg)⟩

end altSlice

section Cocone

variable {K C : SSet.{u}}

/-- The vertex of the slice under `p` given by a map `h : K ⊗ Δ[1] ⟶ C` that restricts to `p`
over the vertex `0` of `Δ[1]` and is constant at `x` over the vertex `1`. -/
noncomputable def altSlice.coconeVertexOf {p : K ⟶ C} (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hp : ι₀ ≫ h = p) (hx : ι₁ ≫ h = const x) : (altSlice p) _⦋0⦌ :=
  ⟨⟨(fst K Δ[0] ▷ Δ[1]) ≫ h, const x⟩, by
    constructor
    · rw [ι₀_comp_assoc, hp]
    · rw [ι₁_comp_assoc, hx]; rfl⟩

/-- A cocone is a colimit cocone exactly when the vertex it gives in the slice under its
diagram, written in any form, is strongly initial. -/
theorem isColimitCocone_iff_isStronglyInitial_coconeVertexOf {p : K ⟶ C} (h : K ⊗ Δ[1] ⟶ C)
    (x : C _⦋0⦌) (hp : ι₀ ≫ h = p) (hx : ι₁ ≫ h = const x) :
    IsColimitCocone h x ↔ IsStronglyInitial (altSlice.coconeVertexOf h x hp hx) := by
  subst hp
  exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨hx, hs⟩⟩

/-- The legs of the vertex of the slice given by a cocone `h` are the edges of `h`. -/
theorem altSlice.legEdge_coconeVertexOf {p : K ⟶ C} (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hp : ι₀ ≫ h = p) (hx : ι₁ ≫ h = const x) (k : K _⦋0⦌) :
    altSlice.legEdge (altSlice.coconeVertexOf h x hp hx) k =
      h.app _ ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) :=
  rfl

end Cocone

variable {J D : Type u} [Category.{v} J] [Category.{v} D] {F : J ⥤ D}

/-- **Colimits in the nerve of a category.**  For a cocone `c` under a functor `F : J ⥤ D`, the
map `nerve J ⊗ Δ[1] ⟶ nerve D` of `c` is a colimit cocone in the nerve of `D`, with vertex the
point of `c`, exactly when `c` is a colimit cocone of `F` in the sense of category theory. -/
theorem isColimitCocone_nerveCocone_iff (c : Cocone F) :
    IsColimitCocone (nerveCocone c) (nerveEquiv.symm c.pt) ↔ Nonempty (IsColimit c) := by
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf (nerveCocone c) _ (ι₀_nerveCocone c)
    (ι₁_nerveCocone c)]
  refine altSlice.isStronglyInitial_iff_isColimit c _ (fun j ↦ ?_) (yonedaEquiv_const _)
  exact (altSlice.legEdge_coconeVertexOf (nerveCocone c) _ _ _ _).trans
    ((component_eq_app_σ (nerveCocone c) (nerveEquiv.symm j)).symm.trans
      (component_nerveHomotopy c.ι j))

section Functor

variable {J D D' : Type u} [Category.{v} J] [Category.{v} D] [Category.{v} D']

/-- The functor between two categories given by a map between their nerves (Mathlib's
`nerve.functorOfNerveMap` is the same construction for `2`-truncated nerves of small
categories). -/
noncomputable def functorOfNerveMap (φ : nerve J ⟶ nerve D) : J ⥤ D where
  obj j := nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm j))
  map f := nerve.homEquiv ((nerve.edgeMk f).map φ)
  map_id j := by
    have h : (nerve.edgeMk (𝟙 j)).map φ = Edge.id _ :=
      (congrArg (fun E ↦ Edge.map E φ) (nerve.edgeMk_id j)).trans (Edge.map_id _ _)
    exact (congrArg nerve.homEquiv h).trans (nerve.homEquiv_id _)
  map_comp f g := by
    obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (nerve.homEquiv_comp (h.map φ)).symm

/-- Every map between the nerves of two categories is the nerve of a functor. -/
theorem nerveMap_functorOfNerveMap (φ : nerve J ⟶ nerve D) :
    nerveMap (functorOfNerveMap φ) = φ := by
  have k : ∀ (ψ : nerve J ⟶ nerve D) {j j' : J} (f : j ⟶ j'),
      ComposableArrows.mk₁ (nerve.homEquiv ((nerve.edgeMk f).map ψ)) =
        ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ f) := fun ψ _ _ f ↦
    (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
  have key : ∀ {j j' : J} (f : j ⟶ j'),
      (nerveMap (functorOfNerveMap φ)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f) := fun f ↦
    (k _ f).symm.trans ((congrArg ComposableArrows.mk₁
      (nerve.homEquiv_edgeMk_map_nerveMap f (functorOfNerveMap φ))).trans (k φ f))
  refine hom_ext_of_app_one fun e ↦ ?_
  obtain ⟨f, hf⟩ := exists_eq_mk₁ e (Equiv.symm_apply_apply nerveEquiv _).symm
    (Equiv.symm_apply_apply nerveEquiv _).symm
  exact (congrArg _ hf).trans ((key f).trans (congrArg _ hf.symm))

/-- A map `nerve J ⊗ Δ[1] ⟶ nerve D` that is the nerve of `F` over the vertex `0` and constant
over the vertex `1` is the map of a cocone under `F`. -/
theorem exists_nerveCocone_eq {F : J ⥤ D} (h : nerve J ⊗ Δ[1] ⟶ nerve D)
    (x : (nerve D) _⦋0⦌) (h₀ : ι₀ ≫ h = nerveMap F) (h₁ : ι₁ ≫ h = const x) :
    ∃ c : Cocone F, nerveCocone c = h ∧ nerveEquiv.symm c.pt = x := by
  have h₁' : ι₁ ≫ h = nerveMap ((Functor.const J).obj (nerveEquiv x)) :=
    h₁.trans ((congrArg const (Equiv.symm_apply_apply nerveEquiv x).symm).trans
      (nerveMap_const _).symm)
  exact ⟨⟨nerveEquiv x, homotopyTransformation h h₀ h₁'⟩, (eq_nerveHomotopy h h₀ h₁').symm,
    Equiv.symm_apply_apply _ _⟩

/-- The nerve of `D` admits colimits indexed by the nerve of `J` exactly when `D` admits
colimits indexed by `J`. -/
theorem hasColimitsOfShape_nerve_nerve_iff :
    HasColimitsOfShape (nerve J) (nerve D) ↔ Limits.HasColimitsOfShape J D := by
  constructor
  · intro H
    refine ⟨fun F ↦ ?_⟩
    obtain ⟨h, x, h₀, hc⟩ := H (nerveMap F)
    obtain ⟨c, rfl, rfl⟩ := exists_nerveCocone_eq h x h₀ hc.1
    obtain ⟨hc'⟩ := (isColimitCocone_nerveCocone_iff c).1 hc
    exact ⟨⟨c, hc'⟩⟩
  · intro H p
    obtain ⟨F, rfl⟩ : ∃ F : J ⥤ D, nerveMap F = p := ⟨_, nerveMap_functorOfNerveMap p⟩
    exact ⟨nerveCocone (colimit.cocone F), nerveEquiv.symm (colimit.cocone F).pt,
      ι₀_nerveCocone _, (isColimitCocone_nerveCocone_iff _).2 ⟨colimit.isColimit F⟩⟩

/-- The nerve of a functor `G` preserves colimits indexed by the nerve of `J` exactly when `G`
preserves colimits indexed by `J`. -/
theorem preservesColimitsOfShape_nerve_nerveMap_iff (G : D ⥤ D') :
    PreservesColimitsOfShape (nerve J) (nerveMap G) ↔ Limits.PreservesColimitsOfShape J G := by
  have key : ∀ {F : J ⥤ D} (c : Cocone F),
      IsColimitCocone (nerveCocone c ≫ nerveMap G)
        ((nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm c.pt)) ↔
        Nonempty (IsColimit (G.mapCocone c)) := fun c ↦ by
    have hv : (nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm c.pt) =
        nerveEquiv.symm (G.mapCocone c).pt := nerveEquiv.injective rfl
    exact (iff_of_eq (congrArg₂ IsColimitCocone (nerveCocone_comp_nerveMap c G) hv)).trans
      (isColimitCocone_nerveCocone_iff (G.mapCocone c))
  constructor
  · intro H
    refine ⟨fun {F} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    exact (key c).1
      (H (nerveCocone c) (nerveEquiv.symm c.pt) ((isColimitCocone_nerveCocone_iff c).2 ⟨hc⟩))
  · intro H h x hc
    obtain ⟨c, hc₁, hc₂⟩ := exists_nerveCocone_eq (F := functorOfNerveMap (ι₀ ≫ h)) h x
      (nerveMap_functorOfNerveMap _).symm hc.1
    subst hc₂
    have hc' : IsColimitCocone (nerveCocone c) (nerveEquiv.symm c.pt) :=
      (congrArg (fun h' ↦ IsColimitCocone h' (nerveEquiv.symm c.pt)) hc₁).mpr hc
    obtain ⟨hc''⟩ := (isColimitCocone_nerveCocone_iff c).1 hc'
    exact (congrArg (fun h' ↦ IsColimitCocone (h' ≫ nerveMap G)
      ((nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm c.pt))) hc₁).mp
      ((key c).2 ⟨isColimitOfPreserves G hc''⟩)

end Functor

end InfinityCat
