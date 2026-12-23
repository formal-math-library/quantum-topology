import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.InfinityCat.DiscreteRightFibration
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Colimits in the nerve of a category indexed by an arbitrary simplicial set

For a map `p : K ⟶ nerve D` from any simplicial set `K` to the nerve of a category, a vertex of
the slice under `p` is an object `a` of `D` together with a family of morphisms to `a` from the
images of the vertices of `K` that is compatible with the edges of `K`; the projection of the
slice to the nerve of `D` is a discrete left fibration; and a cocone on `p` is a colimit cocone
exactly when its family of morphisms is universal among the compatible families.  So colimits
in a nerve indexed by `K` only depend on the vertices and the edges of `K`, and existence and
preservation of these colimits can be checked on compatible families of morphisms.

## Main definitions and results

* `InfinityCat.altSlice.precompOf`: restriction of the slice along a map of the indexing
  simplicial sets.
* `InfinityCat.altSlice.exists_legs`, `InfinityCat.altSlice.legs_comp`: the apex and the legs
  of a vertex of the slice, and their compatibility with the edges of `K`.
* `InfinityCat.altSlice.overLift`, `InfinityCat.altSlice.exists_simplex_of_legs`: a compatible
  family of morphisms to `a` lifts `p` to the nerve of the category of objects over `a`, and
  gives simplices of the slice over every chain starting at a morphism out of `a`.
* `InfinityCat.altSlice.simplex_ext`, `InfinityCat.altSlice.eq_of_legEdge_vertexOf_zero_eq`: a
  simplex of the slice over a strict Segal simplicial set is determined by its image and the
  legs of its first vertex.
* `InfinityCat.altSlice.isDiscreteLeftFibration_proj_nerve`: the projection of the slice under
  `p` is a discrete left fibration.
* `InfinityCat.altSlice.isStronglyInitial_iff_of_legs`: a vertex of the slice is strongly
  initial exactly when its family of legs is universal.
* `InfinityCat.isColimitCocone_nerve_iff_of_legs`: colimit cocones in terms of families.
* `InfinityCat.hasColimitsOfShape_nerve_of_exists_legs`,
  `InfinityCat.preservesColimitsOfShape_nerveMap_of_legs`: existence and preservation of
  colimits indexed by `K` from universal families.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Nerve

variable {D : Type u} [Category.{v} D]

/-- A `2`-simplex of the nerve whose faces are the edges of three morphisms exhibits the third
as the composite of the first two. -/
lemma comp_eq_of_δ {a b c : D} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (θ : (nerve D) _⦋2⦌)
    (h₂ : (nerve D).δ 2 θ = ComposableArrows.mk₁ f)
    (h₀ : (nerve D).δ 0 θ = ComposableArrows.mk₁ g)
    (h₁ : (nerve D).δ 1 θ = ComposableArrows.mk₁ h) : f ≫ g = h :=
  (nerve.nonempty_compStruct_iff f g h).1 ⟨Edge.CompStruct.mk θ h₂ h₀ h₁⟩

/-- The degenerate edge at the vertex of an object is the edge of its identity. -/
lemma σ_zero_nerveEquiv_symm (a : D) :
    (nerve D).σ 0 (nerveEquiv.symm a) = ComposableArrows.mk₁ (𝟙 a) :=
  (congrArg Edge.edge (nerve.edgeMk_id a)).symm

/-- The image of an edge under a map to a nerve is the edge of the morphism it gives. -/
lemma mk₁_homEquiv_map {X : SSet.{max u v}} (q : X ⟶ nerve D) {x y : X _⦋0⦌} (E : Edge x y) :
    ComposableArrows.mk₁ (nerve.homEquiv (E.map q)) = q.app _ E.edge :=
  (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

end Nerve

namespace altSlice

section Precomp

variable {K K' C : SSet.{w}}

/-- The map between slices induced by a map `f : K' ⟶ K` of the indexing simplicial sets: a
simplex `(G, v)` of the slice under `p` goes to the simplex of the slice under `f ≫ p` obtained
by restricting `G` along `f`. -/
noncomputable def precompOf (f : K' ⟶ K) {p : K ⟶ C} {p' : K' ⟶ C} (hp : f ≫ p = p') :
    altSlice p ⟶ altSlice p' where
  app n := ↾fun s ↦ ⟨⟨((f ▷ stdSimplex.obj n.unop) ▷ Δ[1]) ≫ s.1.1, s.1.2⟩, by
    constructor
    · rw [ι₀_comp_assoc, s.2.1, ← hp]
      rfl
    · rw [ι₁_comp_assoc, s.2.2]
      rfl⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ obj_ext ?_ rfl
    change ((f ▷ stdSimplex.obj m.unop) ▷ Δ[1]) ≫ ((K ◁ stdSimplex.map φ.unop) ▷ Δ[1]) ≫ s.1.1 =
      ((K' ◁ stdSimplex.map φ.unop) ▷ Δ[1]) ≫ ((f ▷ stdSimplex.obj n.unop) ▷ Δ[1]) ≫ s.1.1
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whisker_exchange]

/-- Restriction along a map of the indexing simplicial sets does not change the projection. -/
lemma precompOf_comp_proj (f : K' ⟶ K) {p : K ⟶ C} {p' : K' ⟶ C} (hp : f ≫ p = p') :
    precompOf f hp ≫ proj p' = proj p :=
  rfl

/-- The legs of the restriction of a vertex of the slice along `f : K' ⟶ K` are the legs of
the vertex at the images under `f`. -/
lemma legEdge_precompOf (f : K' ⟶ K) {p : K ⟶ C} {p' : K' ⟶ C} (hp : f ≫ p = p')
    (s : (altSlice p) _⦋0⦌) (k : K' _⦋0⦌) :
    legEdge ((precompOf f hp).app _ s) k = legEdge s (f.app _ k) := by
  have e : ((f ▷ Δ[0]) ▷ Δ[1]).app _
      ((((K' ⊗ Δ[0]).σ 0 (k, yonedaEquiv (𝟙 (Δ[0] : SSet.{w}))),
        yonedaEquiv (𝟙 (Δ[1] : SSet.{w}))) : ((K' ⊗ Δ[0]) ⊗ Δ[1]) _⦋1⦌)) =
      ((K ⊗ Δ[0]).σ 0 (f.app _ k, yonedaEquiv (𝟙 (Δ[0] : SSet.{w}))),
        yonedaEquiv (𝟙 (Δ[1] : SSet.{w}))) :=
    Prod.ext (σ_naturality_apply (f ▷ Δ[0]) (n := 0) 0 _) rfl
  exact congrArg (s.1.1.app _) e

end Precomp

section Legs

variable {K C : SSet.{w}} {p : K ⟶ C}

/-- The leg at `k` of a vertex of the slice under `p` starts at the image of `k`. -/
lemma δ_one_legEdge (s : (altSlice p) _⦋0⦌) (k : K _⦋0⦌) :
    C.δ 1 (legEdge s k) = p.app _ k := by
  exact (homotopyEdge s.1.1 ((k, yonedaEquiv (𝟙 (Δ[0] : SSet.{w}))) :
    (K ⊗ Δ[0]) _⦋0⦌)).src_eq.trans
    (congrFun (congrArg (fun f : K ⊗ Δ[0] ⟶ C ↦ (f.app (op ⦋0⦌) : _ → _)) s.2.1)
      (k, yonedaEquiv (𝟙 (Δ[0] : SSet.{w}))))

/-- The leg at `k` of a vertex of the slice under `p` ends at the apex of the vertex. -/
lemma δ_zero_legEdge (s : (altSlice p) _⦋0⦌) (k : K _⦋0⦌) :
    C.δ 0 (legEdge s k) = (proj p).app _ s := by
  exact (homotopyEdge s.1.1 ((k, yonedaEquiv (𝟙 (Δ[0] : SSet.{w}))) :
    (K ⊗ Δ[0]) _⦋0⦌)).tgt_eq.trans
    (congrFun (congrArg (fun f : K ⊗ Δ[0] ⟶ C ↦ (f.app (op ⦋0⦌) : _ → _)) s.2.2)
      (k, yonedaEquiv (𝟙 (Δ[0] : SSet.{w}))))

end Legs

section Family

variable {D : Type u} [Category.{v} D] {K : SSet.{max u v}} {p : K ⟶ nerve D}

/-- A vertex of the slice under a map `p` to the nerve of a category has an apex `a` and, for
every vertex `k` of the source, a leg from the image of `k` to `a`. -/
theorem exists_legs (s : (altSlice p) _⦋0⦌) :
    ∃ (a : D) (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a),
      (proj p).app _ s = nerveEquiv.symm a ∧
        ∀ k, legEdge s k = ComposableArrows.mk₁ (α k) := by
  have h : ∀ k : K _⦋0⦌, ∃ f : nerveEquiv (p.app _ k) ⟶ nerveEquiv ((proj p).app _ s),
      legEdge s k = ComposableArrows.mk₁ f := fun k ↦
    exists_eq_mk₁ (legEdge s k)
      ((δ_one_legEdge s k).trans (Equiv.symm_apply_apply nerveEquiv _).symm)
      ((δ_zero_legEdge s k).trans (Equiv.symm_apply_apply nerveEquiv _).symm)
  choose α hα using h
  exact ⟨_, α, (Equiv.symm_apply_apply nerveEquiv _).symm, hα⟩

/-- The legs of a vertex of the slice under `p` are compatible with the edges of the source:
the image of an edge followed by the leg at its target is the leg at its source. -/
theorem legs_comp (s : (altSlice p) _⦋0⦌) {a : D}
    {α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a} (hs : (proj p).app _ s = nerveEquiv.symm a)
    (hα : ∀ k, legEdge s k = ComposableArrows.mk₁ (α k)) {k k' : K _⦋0⦌} (e : Edge k k') :
    nerve.homEquiv (e.map p) ≫ α k' = α k := by
  have hpt : ∀ x y : (Δ[0] : SSet.{max u v}) _⦋0⦌, x = y := fun x y ↦
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  let pt : (Δ[0] : SSet.{max u v}) _⦋0⦌ := yonedaEquiv (𝟙 Δ[0])
  let e' : Edge (X := K ⊗ Δ[0]) (k, pt) (k', pt) :=
    Edge.mk ((e.edge, (Δ[0] : SSet.{max u v}).σ 0 pt) : (K ⊗ Δ[0]) _⦋1⦌)
      (Prod.ext e.src_eq (hpt _ _)) (Prod.ext e.tgt_eq (hpt _ _))
  have h₀ : ∀ {m : ℕ} (z : (K ⊗ Δ[0]) _⦋m⦌), (ι₀ ≫ s.1.1).app _ z = p.app _ z.1 := fun z ↦
    congrFun (congrArg (fun f : K ⊗ Δ[0] ⟶ nerve D ↦ (f.app _ : _ → _)) s.2.1) z
  have h₁ : ∀ {m : ℕ} (z : (K ⊗ Δ[0]) _⦋m⦌), (ι₁ ≫ s.1.1).app _ z = s.1.2.app _ z.2 := fun z ↦
    congrFun (congrArg (fun f : K ⊗ Δ[0] ⟶ nerve D ↦ (f.app _ : _ → _)) s.2.2) z
  have hapex : s.1.2.app _ pt = nerveEquiv.symm a := hs
  have up := homotopyUpper s.1.1 e'
  have low := homotopyLower s.1.1 e'
  obtain ⟨d, hd⟩ : ∃ d : nerveEquiv (p.app _ k) ⟶ a,
      (homotopyDiagonal s.1.1 e').edge = ComposableArrows.mk₁ d :=
    exists_eq_mk₁ _
      (((homotopyDiagonal s.1.1 e').src_eq.trans (h₀ (m := 0) (k, pt))).trans
        (Equiv.symm_apply_apply nerveEquiv _).symm)
      (((homotopyDiagonal s.1.1 e').tgt_eq.trans (h₁ (m := 0) (k', pt))).trans hapex)
  have hdeg : (e'.map (ι₁ ≫ s.1.1)).edge = ComposableArrows.mk₁ (𝟙 a) :=
    ((h₁ (m := 1) e'.edge).trans (σ_naturality_apply s.1.2 (n := 0) 0 pt)).trans
      ((congrArg ((nerve D).σ 0) hapex).trans (σ_zero_nerveEquiv_symm a))
  have h1 : α k ≫ 𝟙 a = d :=
    comp_eq_of_δ low.simplex (low.d₂.trans (hα k)) (low.d₀.trans hdeg) (low.d₁.trans hd)
  have h2 : nerve.homEquiv (e.map p) ≫ α k' = d :=
    comp_eq_of_δ up.simplex (up.d₂.trans ((h₀ (m := 1) e'.edge).trans (mk₁_homEquiv_map p e).symm))
      (up.d₀.trans (hα k')) (up.d₁.trans hd)
  rw [h2, ← h1, Category.comp_id]

end Family

section OverLift

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}} (p : K ⟶ nerve D) (a : D)
  (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
  (hα : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k)

/-- The lift of a map `p : K ⟶ nerve D` to the nerve of the category of objects over `a` given
by a family of morphisms to `a` from the images of the vertices of `K` that is compatible with
the edges of `K`. -/
noncomputable def overLift : K ⟶ nerve (Over a) :=
  nerveLift (fun k ↦ Over.mk (α k)) (fun e ↦ Over.homMk (nerve.homEquiv (e.map p)) (hα e))
    (fun k ↦ Over.OverMorphism.ext
      ((congrArg nerve.homEquiv (Edge.map_id k p)).trans (nerve.homEquiv_id _)))
    (fun h ↦ Over.OverMorphism.ext (nerve.homEquiv_comp (h.map p)))

/-- The lift to the category of objects over `a` sends a vertex to its morphism to `a`. -/
lemma overLift_app_zero (k : K _⦋0⦌) :
    (overLift p a α hα).app (op ⦋0⦌) k = nerveEquiv.symm (Over.mk (α k)) := by
  unfold overLift
  apply nerveLift_app_zero
  exact fun h ↦ Over.OverMorphism.ext (nerve.homEquiv_comp (h.map p))

/-- The lift to the category of objects over `a` lies over the given map. -/
lemma overLift_comp_nerveMap_forget : overLift p a α hα ≫ nerveMap (Over.forget a) = p := by
  refine hom_ext_of_app_one fun e ↦ ?_
  have h₁ : (overLift p a α hα).app (op ⦋1⦌) (Edge.mk' e).edge =
      ComposableArrows.mk₁ (Over.homMk (U := Over.mk (α _)) (V := Over.mk (α _))
        (nerve.homEquiv ((Edge.mk' e).map p)) (hα (Edge.mk' e))) := by
    unfold overLift
    apply nerveLift_app_edge
    exact fun h ↦ Over.OverMorphism.ext (nerve.homEquiv_comp (h.map p))
  exact ((congrArg ((nerveMap (Over.forget a)).app (op ⦋1⦌)) h₁).trans
    (nerveMap_app_mk₁ (Over.forget a) _)).trans (mk₁_homEquiv_map p (Edge.mk' e))

end OverLift

section Existence

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}} {p : K ⟶ nerve D}

/-- A family of morphisms to `a` from the images of the vertices of `K` under `p` that is
compatible with the edges of `K`, followed by a morphism `u` from `a` to the first object of a
chain `τ`, gives a simplex of the slice under `p` over `τ` whose vertices have the legs
obtained by composing the family with `u` and the morphisms of the chain. -/
theorem exists_simplex_of_legs (a : D) (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
    (hα : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k)
    {n : ℕ} (τ : ComposableArrows D n) (u : a ⟶ τ.obj 0) :
    ∃ y : (altSlice p) _⦋n⦌, (proj p).app _ y = τ ∧
      ∀ (i : Fin (n + 1)) (k : K _⦋0⦌), legEdge (vertexOf y i) k =
        ComposableArrows.mk₁ (α k ≫ u ≫ τ.map (homOfLE (Fin.zero_le i))) := by
  have hf : overLift p a α hα ≫ nerveMap (Over.forget a) = p :=
    overLift_comp_nerveMap_forget p a α hα
  let y₀ : (altSlice (nerveMap (Over.forget a))) _⦋n⦌ :=
    simplexMk τ (coconeChain (Over.forgetCocone a) τ u)
  refine ⟨(precompOf (overLift p a α hα) hf).app _ y₀,
    Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve D) (n := ⦋n⦌)) τ, fun i k ↦ ?_⟩
  have h1 : vertexOf ((precompOf (overLift p a α hα) hf).app _ y₀) i =
      (precompOf (overLift p a α hα) hf).app _ (vertexOf y₀ i) :=
    vertexOf_app (precompOf (overLift p a α hα) hf) y₀ i
  rw [h1, legEdge_precompOf, overLift_app_zero]
  exact legEdge_map_const_simplexMk τ _ i (Over.mk (α k))

end Existence

section Uniqueness

variable {K C : SSet.{w}} {p : K ⟶ C}

/-- The legs of the vertex `i` of a simplex `(G, v)` of the slice under `p` are the edges of
`G` at the vertices of `K ⊗ Δ[n]` over the vertex `i` of `Δ[n]`. -/
lemma legEdge_vertexOf {n : ℕ} (y : (altSlice p) _⦋n⦌) (i : Fin (n + 1)) (k : K _⦋0⦌) :
    legEdge (vertexOf y i) k =
      y.1.1.app _ ((((K ⊗ Δ[n]).σ 0 (k, stdSimplex.obj₀Equiv.symm i)),
        yonedaEquiv (𝟙 (Δ[1] : SSet.{w}))) : ((K ⊗ Δ[n]) ⊗ Δ[1]) _⦋1⦌) := by
  have e : ((K ◁ stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ▷ Δ[1]).app _
      ((((K ⊗ Δ[0]).σ 0 (k, yonedaEquiv (𝟙 (Δ[0] : SSet.{w}))),
        yonedaEquiv (𝟙 (Δ[1] : SSet.{w}))) : ((K ⊗ Δ[0]) ⊗ Δ[1]) _⦋1⦌)) =
      ((K ⊗ Δ[n]).σ 0 (k, stdSimplex.obj₀Equiv.symm i), yonedaEquiv (𝟙 (Δ[1] : SSet.{w}))) := by
    refine Prod.ext ?_ rfl
    refine (σ_naturality_apply (K ◁ stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
      (n := 0) 0 _).trans ?_
    congr 1
  exact congrArg (y.1.1.app _) e

/-- A `2`-simplex of a strict Segal simplicial set whose face opposite to the vertex `2` is
degenerate has equal faces opposite to the vertices `0` and `1`. -/
lemma δ_zero_eq_δ_one_of_δ_two_eq_σ {Y : SSet.{w}} [Y.IsStrictSegal] {θ : Y _⦋2⦌}
    (h : Y.δ 2 θ = Y.σ 0 (Y.δ 1 (Y.δ 0 θ))) : Y.δ 0 θ = Y.δ 1 θ := by
  have c : ∀ {g g' : Y _⦋1⦌ ⟶ Y _⦋1⦌}, g = g' → ∀ e : Y _⦋1⦌, g e = g' e := fun hg e ↦
    congrFun (congrArg (fun g : Y _⦋1⦌ ⟶ Y _⦋1⦌ ↦ (g : Y _⦋1⦌ → Y _⦋1⦌)) hg) e
  have hθ : θ = Y.σ 0 (Y.δ 0 θ) := by
    apply eq_of_δ_two_of_δ_zero
    · exact h.trans
        (c (SimplicialObject.δ_comp_σ_of_gt Y (i := 1) (j := 0) (by decide)) (Y.δ 0 θ)).symm
    · exact (c (SimplicialObject.δ_comp_σ_self Y (i := 0)) (Y.δ 0 θ)).symm
  exact (c (SimplicialObject.δ_comp_σ_succ Y (i := 0)) (Y.δ 0 θ)).symm.trans
    (congrArg (Y.δ 1) hθ.symm)

variable [C.IsStrictSegal]

/-- A simplex of the slice under a map to a strict Segal simplicial set is determined by its
projection and the legs of its vertices. -/
theorem simplex_ext {n : ℕ} {y y' : (altSlice p) _⦋n⦌} (hv : y.1.2 = y'.1.2)
    (hl : ∀ (i : Fin (n + 1)) (k : K _⦋0⦌),
      legEdge (vertexOf y i) k = legEdge (vertexOf y' i) k) : y = y' := by
  refine obj_ext (cylinder_hom_ext ?_ ?_ fun x ↦ ?_) hv
  · rw [y.2.1, y'.2.1]
  · rw [y.2.2, y'.2.2, hv]
  · have hx : x = (x.1, stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv x.2)) :=
      Prod.ext rfl (Equiv.symm_apply_apply _ _).symm
    rw [hx, ← legEdge_vertexOf, ← legEdge_vertexOf]
    exact hl _ _

/-- The legs of the target of an edge of the slice under a map to a strict Segal simplicial
set are determined by the projection of the edge and the legs of its source. -/
theorem legEdge_vertexOf_one_eq {e e' : (altSlice p) _⦋1⦌} (hv : e.1.2 = e'.1.2)
    (h₀ : ∀ k : K _⦋0⦌, legEdge (vertexOf e 0) k = legEdge (vertexOf e' 0) k) (k : K _⦋0⦌) :
    legEdge (vertexOf e 1) k = legEdge (vertexOf e' 1) k := by
  have c : ∀ {g g' : K _⦋0⦌ ⟶ K _⦋0⦌}, g = g' → ∀ x : K _⦋0⦌, g x = g' x := fun hg x ↦
    congrFun (congrArg (fun g : K _⦋0⦌ ⟶ K _⦋0⦌ ↦ (g : K _⦋0⦌ → K _⦋0⦌)) hg) x
  let E : Edge (X := K ⊗ Δ[1]) (k, stdSimplex.obj₀Equiv.symm 0) (k, stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{w}))) : (K ⊗ Δ[1]) _⦋1⦌)
      (Prod.ext (c (SimplicialObject.δ_comp_σ_succ K (i := 0)) k) stdSimplex_δ_one_id)
      (Prod.ext (c (SimplicialObject.δ_comp_σ_self K (i := 0)) k) stdSimplex_δ_zero_id)
  have h₀' : ∀ (s : (altSlice p) _⦋1⦌) {m : ℕ} (z : (K ⊗ Δ[1]) _⦋m⦌),
      (ι₀ ≫ s.1.1).app _ z = p.app _ z.1 := fun s _ z ↦
    congrFun (congrArg (fun f : K ⊗ Δ[1] ⟶ C ↦ (f.app _ : _ → _)) s.2.1) z
  have h₁' : ∀ (s : (altSlice p) _⦋1⦌) {m : ℕ} (z : (K ⊗ Δ[1]) _⦋m⦌),
      (ι₁ ≫ s.1.1).app _ z = s.1.2.app _ z.2 := fun s _ z ↦
    congrFun (congrArg (fun f : K ⊗ Δ[1] ⟶ C ↦ (f.app _ : _ → _)) s.2.2) z
  have key : ∀ s : (altSlice p) _⦋1⦌,
      legEdge (vertexOf s 1) k = (homotopyDiagonal s.1.1 E).edge := fun s ↦ by
    have up := homotopyUpper s.1.1 E
    have hdeg : C.δ 2 up.simplex = C.σ 0 (C.δ 1 (C.δ 0 up.simplex)) := by
      refine (up.d₂.trans ((h₀' s (m := 1) E.edge).trans
        (σ_naturality_apply p (n := 0) 0 k))).trans (congrArg (C.σ 0) ?_)
      exact ((congrArg (C.δ 1) up.d₀).trans
        ((homotopyEdge s.1.1 _).src_eq.trans (h₀' s (m := 0) _))).symm
    exact (legEdge_vertexOf s 1 k).trans
      (up.d₀.symm.trans ((δ_zero_eq_δ_one_of_δ_two_eq_σ hdeg).trans up.d₁))
  rw [key e, key e']
  have low := homotopyLower e.1.1 E
  have low' := homotopyLower e'.1.1 E
  have hθ : low.simplex = low'.simplex := by
    apply eq_of_δ_two_of_δ_zero
    · exact (low.d₂.trans ((legEdge_vertexOf e 0 k).symm.trans
        ((h₀ k).trans (legEdge_vertexOf e' 0 k)))).trans low'.d₂.symm
    · exact (low.d₀.trans ((h₁' e (m := 1) E.edge).trans
        ((congrArg (fun f : Δ[1] ⟶ C ↦ f.app _ E.edge.2) hv).trans
          (h₁' e' (m := 1) E.edge).symm))).trans low'.d₀.symm
  exact low.d₁.symm.trans ((congrArg (C.δ 1) hθ).trans low'.d₁)

/-- A simplex of the slice under a map to a strict Segal simplicial set is determined by its
projection and the legs of its vertex `0`. -/
theorem eq_of_legEdge_vertexOf_zero_eq {n : ℕ} {y y' : (altSlice p) _⦋n⦌} (hv : y.1.2 = y'.1.2)
    (h₀ : ∀ k : K _⦋0⦌, legEdge (vertexOf y 0) k = legEdge (vertexOf y' 0) k) : y = y' := by
  refine simplex_ext hv fun i k ↦ ?_
  let φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ := SimplexCategory.mkOfLe 0 i (Fin.zero_le i)
  have h0 : ∀ s : (altSlice p) _⦋n⦌, vertexOf ((altSlice p).map φ.op s) 0 = vertexOf s 0 :=
    fun s ↦ vertexOf_map φ.op s 0
  have h1 : ∀ s : (altSlice p) _⦋n⦌, vertexOf ((altSlice p).map φ.op s) 1 = vertexOf s i :=
    fun s ↦ vertexOf_map φ.op s 1
  have h := legEdge_vertexOf_one_eq (e := (altSlice p).map φ.op y)
    (e' := (altSlice p).map φ.op y') (congrArg (stdSimplex.map φ ≫ ·) hv)
    (fun k ↦ by rw [h0, h0]; exact h₀ k) k
  rwa [h1, h1] at h

end Uniqueness

section Fibration

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}} {p : K ⟶ nerve D}

/-- The projection from the slice under any map to the nerve of a category is a discrete left
fibration: a chain starting at the apex of a vertex of the slice lifts uniquely to a simplex
of the slice starting at that vertex. -/
theorem isDiscreteLeftFibration_proj_nerve (p : K ⟶ nerve D) :
    IsDiscreteLeftFibration (proj p) := by
  intro n t x h
  obtain ⟨a, α, ha, hα⟩ := exists_legs x
  have hpt : a = t.obj 0 :=
    congrArg (fun s : ComposableArrows D 0 ↦ s.obj 0) (ha.symm.trans h)
  obtain ⟨y, hy, hl⟩ := exists_simplex_of_legs a α (fun e ↦ legs_comp x ha hα e) t (eqToHom hpt)
  have hv : vertexOf y 0 = x := by
    refine vertex_ext ?_ fun k ↦ ?_
    · exact ((vertexOf_app (proj p) y 0).symm.trans (congrArg (fun s ↦ vertexOf s 0) hy)).trans
        h.symm
    · rw [hl 0 k, hα k, show homOfLE (Fin.zero_le (0 : Fin (n + 1))) = 𝟙 _ from
        Subsingleton.elim _ _, t.map_id, Category.comp_id, ComposableArrows.mk₁_comp_eqToHom]
  refine ⟨y, ⟨hy, hv⟩, ?_⟩
  rintro y' ⟨hy', hv'⟩
  exact eq_of_legEdge_vertexOf_zero_eq (SSet.yonedaEquiv.injective (hy'.trans hy.symm))
    (fun k ↦ by rw [hv', hv])

/-- Let `x` and `t` be vertices of the slice under `p` with apexes `a` and `b` and legs `α` and
`β`.  A morphism `f : a ⟶ b` is the projection of an edge of the slice from `x` to `t` exactly
when it carries the legs of `x` to the legs of `t`. -/
theorem exists_edge_iff_of_legs (x t : (altSlice p) _⦋0⦌) {a b : D}
    {α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a} {β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b}
    (hx : (proj p).app _ x = nerveEquiv.symm a)
    (hα : ∀ k, legEdge x k = ComposableArrows.mk₁ (α k))
    (ht : (proj p).app _ t = nerveEquiv.symm b)
    (hβ : ∀ k, legEdge t k = ComposableArrows.mk₁ (β k)) (f : a ⟶ b) :
    (∃ e : (altSlice p) _⦋1⦌, (proj p).app _ e = ComposableArrows.mk₁ f ∧
      (altSlice p).δ 1 e = x ∧ (altSlice p).δ 0 e = t) ↔ ∀ k, α k ≫ f = β k := by
  obtain ⟨y, hy, hl⟩ := exists_simplex_of_legs a α (fun e ↦ legs_comp x hx hα e)
    (ComposableArrows.mk₁ f) (𝟙 a)
  have hv0 : vertexOf (X := nerve D) (n := op ⦋1⦌) (ComposableArrows.mk₁ f) 0 =
      nerveEquiv.symm a := ComposableArrows.ext₀ rfl
  have hv1 : vertexOf (X := nerve D) (n := op ⦋1⦌) (ComposableArrows.mk₁ f) (Fin.last 1) =
      nerveEquiv.symm b := ComposableArrows.ext₀ rfl
  have hy0 : (altSlice p).δ 1 y = x := by
    rw [← vertexOf_zero_one]
    refine vertex_ext ?_ fun k ↦ ?_
    · rw [← vertexOf_app, hy, hv0, hx]
    · rw [hl 0 k, hα k]
      change ComposableArrows.mk₁ (α k ≫ 𝟙 _ ≫ 𝟙 _) = _
      rw [Category.comp_id, Category.comp_id]
  have hl1 : ∀ k, legEdge ((altSlice p).δ 0 y) k = ComposableArrows.mk₁ (α k ≫ f) := fun k ↦ by
    rw [← vertexOf_last_one]
    refine (hl 1 k).trans ?_
    change ComposableArrows.mk₁ (α k ≫ 𝟙 _ ≫ f) = _
    rw [Category.id_comp]
  constructor
  · rintro ⟨e, he, h1, h0⟩ k
    obtain rfl : e = y := ((isDiscreteLeftFibration_proj_nerve p) 1 (ComposableArrows.mk₁ f) x
      (hx.trans hv0.symm)).unique ⟨he, (vertexOf_zero_one e).trans h1⟩
      ⟨hy, (vertexOf_zero_one y).trans hy0⟩
    have h := hl1 k
    rw [h0, hβ k] at h
    exact (mk₁_injective h).symm
  · intro hfac
    refine ⟨y, hy, hy0, vertex_ext ?_ fun k ↦ ?_⟩
    · rw [← vertexOf_last_one, ← vertexOf_app, hy, hv1, ht]
    · rw [hl1 k, hβ k, hfac k]

/-- A family of morphisms to `b` from the images of the vertices of `K` under `p` that is
compatible with the edges of `K` is the family of legs of a vertex of the slice under `p`
with apex `b`. -/
theorem exists_vertex_of_legs (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b)
    (hβ : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) :
    ∃ t : (altSlice p) _⦋0⦌, (proj p).app _ t = nerveEquiv.symm b ∧
      ∀ k, legEdge t k = ComposableArrows.mk₁ (β k) := by
  obtain ⟨t, ht, hl⟩ := exists_simplex_of_legs b β hβ (ComposableArrows.mk₀ b) (𝟙 b)
  refine ⟨t, ht, fun k ↦ ?_⟩
  have h := hl 0 k
  rw [vertexOf_zero_self] at h
  refine h.trans ?_
  change ComposableArrows.mk₁ (β k ≫ 𝟙 _ ≫ 𝟙 _) = _
  rw [Category.comp_id, Category.comp_id]

/-- A vertex of the slice under a map `p` to the nerve of a category, with apex `a` and legs
`α`, is strongly initial exactly when every family of morphisms to an object `b` from the
images of the vertices of `K` that is compatible with the edges of `K` factors uniquely
through `α`. -/
theorem isStronglyInitial_iff_of_legs (x : (altSlice p) _⦋0⦌) {a : D}
    {α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a} (hx : (proj p).app _ x = nerveEquiv.symm a)
    (hα : ∀ k, legEdge x k = ComposableArrows.mk₁ (α k)) :
    IsStronglyInitial x ↔ ∀ (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
      (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
        ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k := by
  rw [(isDiscreteLeftFibration_proj_nerve p).isStronglyInitial_iff x a hx]
  constructor
  · intro H b β hβ
    obtain ⟨t, ht, hl⟩ := exists_vertex_of_legs b β hβ
    obtain ⟨f, hf, hf'⟩ := H t b ht
    have key := exists_edge_iff_of_legs x t hx hα ht hl
    refine ⟨f, ?_, fun g hg ↦ hf' g ?_⟩
    · exact (key f).1 hf
    · exact (key g).2 hg
  · intro H t b hb
    obtain ⟨b', β, hb', hβ⟩ := exists_legs t
    obtain rfl : b' = b :=
      congrArg (fun s : ComposableArrows D 0 ↦ s.obj 0) (hb'.symm.trans hb)
    obtain ⟨f, hf, hf'⟩ := H b' β (fun e ↦ legs_comp t hb' hβ e)
    have key := exists_edge_iff_of_legs x t hx hα hb' hβ
    refine ⟨f, ?_, fun g hg ↦ hf' g ?_⟩
    · exact (key f).2 hf
    · exact (key g).1 hg

end Fibration

end altSlice

section Cocone

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}} {p : K ⟶ nerve D}

/-- **Colimit cocones in the nerve of a category, for any indexing simplicial set.**  A map
`h : K ⊗ Δ[1] ⟶ nerve D` that restricts to `p` over the vertex `0`, is constant at an object
`a` over the vertex `1` and has the morphisms `α k` as its edges at the vertices of `K` is a
colimit cocone exactly when every family of morphisms to an object `b` from the images of the
vertices of `K` that is compatible with the edges of `K` factors uniquely through `α`. -/
theorem isColimitCocone_nerve_iff_of_legs (h : K ⊗ Δ[1] ⟶ nerve D) (hp : ι₀ ≫ h = p) {a : D}
    (hx : ι₁ ≫ h = const (nerveEquiv.symm a)) {α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a}
    (hα : ∀ k, h.app _ ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
      (K ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (α k)) :
    IsColimitCocone h (nerveEquiv.symm a) ↔
      ∀ (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
        (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
          ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k := by
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf h _ hp hx]
  exact altSlice.isStronglyInitial_iff_of_legs _ (yonedaEquiv_const _)
    (fun k ↦ (altSlice.legEdge_coconeVertexOf h _ hp hx k).trans (hα k))

/-- A map `h : K ⊗ Δ[1] ⟶ nerve D` that restricts to `p` over the vertex `0` and is constant
over the vertex `1` has an apex and a family of legs, compatible with the edges of `K`. -/
theorem exists_legs_of_cocone (h : K ⊗ Δ[1] ⟶ nerve D) (hp : ι₀ ≫ h = p) (x : (nerve D) _⦋0⦌)
    (hx : ι₁ ≫ h = const x) :
    ∃ (a : D) (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a), x = nerveEquiv.symm a ∧
      (∀ k, h.app _ ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
        (K ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (α k)) ∧
      ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k := by
  obtain ⟨a, α, ha, hα⟩ := altSlice.exists_legs (altSlice.coconeVertexOf h x hp hx)
  exact ⟨a, α, (yonedaEquiv_const x).symm.trans ha, hα,
    fun e ↦ altSlice.legs_comp _ ha hα e⟩

/-- A family of morphisms to `a` from the images of the vertices of `K` under `p` that is
compatible with the edges of `K` is the family of edges of a map `K ⊗ Δ[1] ⟶ nerve D` that
restricts to `p` over the vertex `0` and is constant at `a` over the vertex `1`. -/
theorem exists_cocone_of_legs (p : K ⟶ nerve D) (a : D)
    (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
    (hα : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k) :
    ∃ h : K ⊗ Δ[1] ⟶ nerve D, ι₀ ≫ h = p ∧ ι₁ ≫ h = const (nerveEquiv.symm a) ∧
      ∀ k, h.app _ ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
        (K ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (α k) := by
  refine ⟨(altSlice.overLift p a α hα ▷ Δ[1]) ≫ nerveCocone (Over.forgetCocone a), ?_, ?_,
    fun k ↦ ?_⟩
  · rw [ι₀_comp_assoc, ι₀_nerveCocone]
    exact altSlice.overLift_comp_nerveMap_forget p a α hα
  · rw [ι₁_comp_assoc, ι₁_nerveCocone]
    exact comp_const _ _
  · have e : (altSlice.overLift p a α hα ▷ Δ[1]).app _
        ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) : (K ⊗ Δ[1]) _⦋1⦌) =
        ((nerve (Over a)).σ 0 (nerveEquiv.symm (Over.mk (α k))),
          yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :=
      Prod.ext ((σ_naturality_apply (altSlice.overLift p a α hα) (n := 0) 0 k).trans
        (congrArg _ (altSlice.overLift_app_zero p a α hα k))) rfl
    refine (congrArg ((nerveCocone (Over.forgetCocone a)).app _) e).trans ?_
    exact (component_eq_app_σ (nerveCocone (Over.forgetCocone a))
      (nerveEquiv.symm (Over.mk (α k)))).symm.trans
      (component_nerveHomotopy (Over.forgetCocone a).ι (Over.mk (α k)))

end Cocone

section Shape

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D'] {K : SSet.{max u v}}

/-- The morphism given by the image of an edge under a map to a nerve followed by the nerve of
a functor is the image under the functor of the morphism given by the image of the edge. -/
lemma homEquiv_map_comp_nerveMap (p : K ⟶ nerve D) (Γ : D ⥤ D') {k k' : K _⦋0⦌}
    (e : Edge k k') :
    nerve.homEquiv (e.map (p ≫ nerveMap Γ)) = Γ.map (nerve.homEquiv (e.map p)) :=
  mk₁_injective ((mk₁_homEquiv_map (p ≫ nerveMap Γ) e).trans
    ((congrArg ((nerveMap Γ).app _) (mk₁_homEquiv_map p e).symm).trans
      (nerveMap_app_mk₁ Γ _)))

/-- The nerve of `D` admits colimits indexed by a simplicial set `K` as soon as every map
`p : K ⟶ nerve D` has a universal family of morphisms from the images of the vertices of `K`
that is compatible with the edges of `K`. -/
theorem hasColimitsOfShape_nerve_of_exists_legs
    (H : ∀ p : K ⟶ nerve D, ∃ (a : D) (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a),
      (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k) ∧
        ∀ (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
          (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
            ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k) :
    HasColimitsOfShape K (nerve D) := by
  intro p
  obtain ⟨a, α, hα, hu⟩ := H p
  obtain ⟨h, hp, hx, hl⟩ := exists_cocone_of_legs p a α hα
  exact ⟨h, nerveEquiv.symm a, hp, (isColimitCocone_nerve_iff_of_legs h hp hx hl).2 hu⟩

/-- The nerve of a functor `Γ` preserves colimits indexed by a simplicial set `K` as soon as
`Γ` carries universal families of morphisms from the images of the vertices of `K`, compatible
with the edges of `K`, to universal families. -/
theorem preservesColimitsOfShape_nerveMap_of_legs (Γ : D ⥤ D')
    (H : ∀ (p : K ⟶ nerve D) (a : D) (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a),
      (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k) →
      (∀ (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
        (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
          ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k) →
      ∀ (b : D') (β : ∀ k : K _⦋0⦌, Γ.obj (nerveEquiv (p.app _ k)) ⟶ b),
        (∀ {k k' : K _⦋0⦌} (e : Edge k k'),
          Γ.map (nerve.homEquiv (e.map p)) ≫ β k' = β k) →
          ∃! f : Γ.obj a ⟶ b, ∀ k, Γ.map (α k) ≫ f = β k) :
    PreservesColimitsOfShape K (nerveMap Γ) := by
  intro h x hc
  obtain ⟨a, α, rfl, hl, hα⟩ := exists_legs_of_cocone h rfl x hc.1
  have hu := (isColimitCocone_nerve_iff_of_legs h rfl hc.1 hl).1 hc
  have hv : (nerveMap Γ).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (Γ.obj a) :=
    nerveEquiv.injective rfl
  have hx' : ι₁ ≫ h ≫ nerveMap Γ = const (nerveEquiv.symm (Γ.obj a)) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap Γ) hc.1)).trans
      ((const_comp _ _).trans (congrArg const hv))
  rw [hv]
  refine (isColimitCocone_nerve_iff_of_legs (p := (ι₀ ≫ h) ≫ nerveMap Γ) (h ≫ nerveMap Γ)
    (Category.assoc _ _ _).symm hx' (α := fun k ↦ Γ.map (α k))
    (fun k ↦ (congrArg ((nerveMap Γ).app _) (hl k)).trans (nerveMap_app_mk₁ Γ (α k)))).2 ?_
  intro b β hβ
  refine H (ι₀ ≫ h) a α hα hu b β (fun e ↦ ?_)
  rw [← homEquiv_map_comp_nerveMap]
  exact hβ e

end Shape

end InfinityCat
