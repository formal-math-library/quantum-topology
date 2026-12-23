import Canon.InfinityCat.Colimit
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.CofinalAdjoint

/-!
# Maps from a cylinder to a nerve

A map `H : X ⊗ Δ[1] ⟶ nerve D` is a natural transformation in disguise: its edges at the
vertices of `X` are morphisms of `D`, natural along the edges of `X`.

* `InfinityCat.homEquiv_map_comp_componentEdge`: the naturality square of such a map along an
  edge of `X`.
* `InfinityCat.homotopyTransformation`: the natural transformation between functors `J ⥤ D`
  given by a map `nerve J ⊗ Δ[1] ⟶ nerve D` between their nerves.
* `InfinityCat.eq_nerveHomotopy`: every map `nerve J ⊗ Δ[1] ⟶ nerve D` between the nerves of
  two functors is the nerve homotopy of its natural transformation.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Two maps into a strict Segal simplicial set are equal as soon as they agree on edges. -/
theorem hom_ext_of_app_one {X Y : SSet.{u}} [Y.IsStrictSegal] {f g : X ⟶ Y}
    (h : ∀ e : X _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  apply NatTrans.ext
  funext n
  induction n using Opposite.rec with | _ n => ?_
  induction n using SimplexCategory.rec with | _ m => ?_
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  apply (StrictSegal.ofIsStrictSegal Y).spineInjective
  change Y.spine m (f.app _ x) = Y.spine m (g.app _ x)
  rw [← spine_map_app, ← spine_map_app]
  cases m with
  | zero =>
    apply Path.ext₀
    rw [Path.map_vertex, Path.map_vertex]
    have h0 := congrArg (Y.δ 0) (h (X.σ 0 ((X.spine 0 x).vertex 0)))
    rw [← δ_naturality_apply, ← δ_naturality_apply] at h0
    have e : X.δ 0 (X.σ 0 ((X.spine 0 x).vertex 0)) = (X.spine 0 x).vertex 0 :=
      congrFun (congrArg (fun g : X _⦋0⦌ ⟶ X _⦋0⦌ ↦ (g : X _⦋0⦌ → X _⦋0⦌))
            (SimplicialObject.δ_comp_σ_self X (i := 0))) _
    rwa [e] at h0
  | succ m =>
    apply Path.ext'
    intro i
    rw [Path.map_arrow, Path.map_arrow]
    exact h _

/-- A `2`-simplex of a strict Segal simplicial set is determined by its faces opposite to the
vertices `2` and `0`. -/
theorem eq_of_δ_two_of_δ_zero {Y : SSet.{u}} [Y.IsStrictSegal] {θ θ' : Y _⦋2⦌}
    (h₂ : Y.δ 2 θ = Y.δ 2 θ') (h₀ : Y.δ 0 θ = Y.δ 0 θ') : θ = θ' := by
  apply (StrictSegal.ofIsStrictSegal Y).spineInjective
  change Y.spine 2 θ = Y.spine 2 θ'
  apply Path.ext'
  intro i
  rw [spine_arrow, spine_arrow]
  fin_cases i
  · change Y.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op θ =
      Y.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op θ'
    rw [SimplexCategory.mkOfSucc_zero_eq_δ]
    exact h₂
  · change Y.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op θ =
      Y.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op θ'
    rw [SimplexCategory.mkOfSucc_one_eq_δ]
    exact h₀

/-- An edge of a cylinder `X ⊗ Δ[1]` lies over the vertex `0` of `Δ[1]`, over the vertex `1`,
or over the tautological edge. -/
theorem cylinder_edge_cases {X : SSet.{u}} (w : (X ⊗ Δ[1] : SSet.{u}) _⦋1⦌) :
    w = ι₀.app _ w.1 ∨ w = ι₁.app _ w.1 ∨ w = (w.1, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  obtain ⟨e, t⟩ := w
  have h01 : stdSimplex.objEquiv t 0 ≤ stdSimplex.objEquiv t 1 :=
    (stdSimplex.objEquiv t).toOrderHom.monotone (by decide)
  have key : ∀ a b : Fin 2, a ≤ b → (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) := by
    decide
  rcases key _ _ h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine Or.inl (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
  · refine Or.inr (Or.inl (Prod.ext rfl (stdSimplex.objEquiv.injective ?_)))
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
  · refine Or.inr (Or.inr (Prod.ext rfl (stdSimplex.objEquiv.injective ?_)))
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1

/-- The `2`-simplex of the cylinder `X ⊗ Δ[1]` over an edge `e` of `X` that runs along `e`
over the vertex `0` and then up to the vertex `1`. -/
def cylinderUpper {X : SSet.{u}} (e : X _⦋1⦌) : (X ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
  (X.σ 1 e, (Δ[1] : SSet.{u}).σ 0 (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))

/-- The `2`-simplex of the cylinder `X ⊗ Δ[1]` over an edge `e` of `X` that runs up to the
vertex `1` and then along `e` over the vertex `1`. -/
def cylinderLower {X : SSet.{u}} (e : X _⦋1⦌) : (X ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
  (X.σ 0 e, (Δ[1] : SSet.{u}).σ 1 (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))

section Faces

variable {X : SSet.{u}} (e : X _⦋1⦌)

/-- The last face of the upper triangle over `e` is the copy of `e` over the vertex `0`. -/
theorem δ_two_cylinderUpper : (X ⊗ Δ[1]).δ 2 (cylinderUpper e) = ι₀.app _ e := by
  refine Prod.ext ?_ (stdSimplex.objEquiv.injective ?_)
  · exact congrFun (congrArg (fun g : X _⦋1⦌ ⟶ X _⦋1⦌ ↦ (g : X _⦋1⦌ → X _⦋1⦌))
      (SimplicialObject.δ_comp_σ_succ X (i := 1))) e
  · ext i
    fin_cases i <;> rfl

/-- The first face of the upper triangle over `e` is the vertical edge at the target of `e`. -/
theorem δ_zero_cylinderUpper :
    (X ⊗ Δ[1]).δ 0 (cylinderUpper e) = (X.σ 0 (X.δ 0 e), yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  refine Prod.ext ?_ (stdSimplex.objEquiv.injective ?_)
  · exact congrFun (congrArg (fun g : X _⦋1⦌ ⟶ X _⦋1⦌ ↦ (g : X _⦋1⦌ → X _⦋1⦌))
      (SimplicialObject.δ_comp_σ_of_le X (i := 0) (j := 0) (le_refl _))) e
  · ext i
    fin_cases i <;> rfl

/-- The middle face of the upper triangle over `e` is the diagonal edge over `e`. -/
theorem δ_one_cylinderUpper :
    (X ⊗ Δ[1]).δ 1 (cylinderUpper e) = (e, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  refine Prod.ext ?_ (stdSimplex.objEquiv.injective ?_)
  · exact congrFun (congrArg (fun g : X _⦋1⦌ ⟶ X _⦋1⦌ ↦ (g : X _⦋1⦌ → X _⦋1⦌))
      (SimplicialObject.δ_comp_σ_self X (i := 1))) e
  · ext i
    fin_cases i <;> rfl

/-- The last face of the lower triangle over `e` is the vertical edge at the source of `e`. -/
theorem δ_two_cylinderLower :
    (X ⊗ Δ[1]).δ 2 (cylinderLower e) = (X.σ 0 (X.δ 1 e), yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  refine Prod.ext ?_ (stdSimplex.objEquiv.injective ?_)
  · exact congrFun (congrArg (fun g : X _⦋1⦌ ⟶ X _⦋1⦌ ↦ (g : X _⦋1⦌ → X _⦋1⦌))
      (SimplicialObject.δ_comp_σ_of_gt X (i := 1) (j := 0) (by decide))) e
  · ext i
    fin_cases i <;> rfl

/-- The first face of the lower triangle over `e` is the copy of `e` over the vertex `1`. -/
theorem δ_zero_cylinderLower : (X ⊗ Δ[1]).δ 0 (cylinderLower e) = ι₁.app _ e := by
  refine Prod.ext ?_ (stdSimplex.objEquiv.injective ?_)
  · exact congrFun (congrArg (fun g : X _⦋1⦌ ⟶ X _⦋1⦌ ↦ (g : X _⦋1⦌ → X _⦋1⦌))
      (SimplicialObject.δ_comp_σ_self X (i := 0))) e
  · ext i
    fin_cases i <;> rfl

/-- The middle face of the lower triangle over `e` is the diagonal edge over `e`. -/
theorem δ_one_cylinderLower :
    (X ⊗ Δ[1]).δ 1 (cylinderLower e) = (e, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  refine Prod.ext ?_ (stdSimplex.objEquiv.injective ?_)
  · exact congrFun (congrArg (fun g : X _⦋1⦌ ⟶ X _⦋1⦌ ↦ (g : X _⦋1⦌ → X _⦋1⦌))
      (SimplicialObject.δ_comp_σ_succ X (i := 0))) e
  · ext i
    fin_cases i <;> rfl

end Faces

/-- Two maps from a cylinder `X ⊗ Δ[1]` to a strict Segal simplicial set are equal as soon as
they agree over the two vertices of `Δ[1]` and on the edges `{x} × Δ[1]`. -/
theorem cylinder_hom_ext {X Y : SSet.{u}} [Y.IsStrictSegal] {H H' : X ⊗ Δ[1] ⟶ Y}
    (h₀ : ι₀ ≫ H = ι₀ ≫ H') (h₁ : ι₁ ≫ H = ι₁ ≫ H')
    (hc : ∀ x : X _⦋0⦌, H.app _ (X.σ 0 x, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      H'.app _ (X.σ 0 x, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) : H = H' := by
  refine hom_ext_of_app_one fun w ↦ ?_
  rcases cylinder_edge_cases w with hw | hw | hw
  · rw [hw]
    exact congrFun (congrArg (fun f : X ⟶ Y ↦ (f.app (op ⦋1⦌) : _ → _)) h₀) w.1
  · rw [hw]
    exact congrFun (congrArg (fun f : X ⟶ Y ↦ (f.app (op ⦋1⦌) : _ → _)) h₁) w.1
  · rw [hw, ← δ_one_cylinderUpper, δ_naturality_apply, δ_naturality_apply]
    congr 1
    apply eq_of_δ_two_of_δ_zero
    · rw [← δ_naturality_apply, ← δ_naturality_apply, δ_two_cylinderUpper]
      exact congrFun (congrArg (fun f : X ⟶ Y ↦ (f.app (op ⦋1⦌) : _ → _)) h₀) w.1
    · rw [← δ_naturality_apply, ← δ_naturality_apply, δ_zero_cylinderUpper]
      exact hc _

section Naturality

variable {D : Type u} [Category.{v} D] {X : SSet.{max u v}}

/-- The diagonal edge of a map `H : X ⊗ Δ[1] ⟶ Y` over an edge `e` of `X`: the image of the
edge of the cylinder that runs along `e` while going from the vertex `0` to the vertex `1` of
`Δ[1]`. -/
noncomputable def homotopyDiagonal {Y : SSet.{u}} {X : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y)
    {x x' : X _⦋0⦌} (e : Edge x x') : Edge ((ι₀ ≫ H).app _ x) ((ι₁ ≫ H).app _ x') :=
  Edge.mk (H.app _ ((e.edge, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (X ⊗ Δ[1]) _⦋1⦌))
    (by
      have h₁ : (X ⊗ Δ[1]).δ 1
          ((e.edge, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (X ⊗ Δ[1]) _⦋1⦌) = ι₀.app _ x := by
        rw [ι₀_app_zero]
        exact Prod.ext e.src_eq stdSimplex_δ_one_id
      exact (δ_naturality_apply H _ _).symm.trans (congrArg (H.app _) h₁))
    (by
      have h₀ : (X ⊗ Δ[1]).δ 0
          ((e.edge, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (X ⊗ Δ[1]) _⦋1⦌) = ι₁.app _ x' := by
        rw [ι₁_app_zero]
        exact Prod.ext e.tgt_eq stdSimplex_δ_zero_id
      exact (δ_naturality_apply H _ _).symm.trans (congrArg (H.app _) h₀))

/-- For a map `H : X ⊗ Δ[1] ⟶ Y` and an edge `e : x ⟶ x'` of `X`, the diagonal edge over `e`
is a composite of the image of `e` over the vertex `0` and the edge of `H` at `x'`. -/
noncomputable def homotopyUpper {Y : SSet.{u}} {X : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y)
    {x x' : X _⦋0⦌} (e : Edge x x') :
    Edge.CompStruct (e.map (ι₀ ≫ H)) (homotopyEdge H x') (homotopyDiagonal H e) :=
  Edge.CompStruct.mk (H.app _ (cylinderUpper e.edge))
    ((δ_naturality_apply H _ _).symm.trans (congrArg (H.app _) (δ_two_cylinderUpper e.edge)))
    ((δ_naturality_apply H _ _).symm.trans (congrArg (H.app _)
      ((δ_zero_cylinderUpper e.edge).trans (by rw [e.tgt_eq]))))
    ((δ_naturality_apply H _ _).symm.trans (congrArg (H.app _) (δ_one_cylinderUpper e.edge)))

/-- For a map `H : X ⊗ Δ[1] ⟶ Y` and an edge `e : x ⟶ x'` of `X`, the diagonal edge over `e`
is a composite of the edge of `H` at `x` and the image of `e` over the vertex `1`. -/
noncomputable def homotopyLower {Y : SSet.{u}} {X : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y)
    {x x' : X _⦋0⦌} (e : Edge x x') :
    Edge.CompStruct (homotopyEdge H x) (e.map (ι₁ ≫ H)) (homotopyDiagonal H e) :=
  Edge.CompStruct.mk (H.app _ (cylinderLower e.edge))
    ((δ_naturality_apply H _ _).symm.trans (congrArg (H.app _)
      ((δ_two_cylinderLower e.edge).trans (by rw [e.src_eq]))))
    ((δ_naturality_apply H _ _).symm.trans (congrArg (H.app _) (δ_zero_cylinderLower e.edge)))
    ((δ_naturality_apply H _ _).symm.trans (congrArg (H.app _) (δ_one_cylinderLower e.edge)))

/-- A map `H : X ⊗ Δ[1] ⟶ nerve D` is natural along the edges of `X`: the morphisms of `D`
given by its edges at the vertices of `X` commute with the images of an edge of `X` over the
two vertices of `Δ[1]`. -/
theorem homEquiv_map_comp_homotopyEdge (H : X ⊗ Δ[1] ⟶ nerve D) {x x' : X _⦋0⦌}
    (e : Edge x x') :
    nerve.homEquiv (e.map (ι₀ ≫ H)) ≫ nerve.homEquiv (homotopyEdge H x') =
      nerve.homEquiv (homotopyEdge H x) ≫ nerve.homEquiv (e.map (ι₁ ≫ H)) :=
  (nerve.homEquiv_comp (homotopyUpper H e)).trans (nerve.homEquiv_comp (homotopyLower H e)).symm

end Naturality

variable {J D : Type u} [Category.{v} J] [Category.{v} D]

/-- The edge at a vertex `x` of a map `H : X ⊗ Δ[1] ⟶ Y` whose restrictions over the two
vertices of `Δ[1]` are `q₀` and `q₁`: an edge from the image of `x` under `q₀` to its image
under `q₁`. -/
noncomputable def componentEdge {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) {q₀ q₁ : X ⟶ Y}
    (h₀ : ι₀ ≫ H = q₀) (h₁ : ι₁ ≫ H = q₁) (x : X _⦋0⦌) : Edge (q₀.app _ x) (q₁.app _ x) :=
  (homotopyEdge H x).ofEq (by rw [h₀]) (by rw [h₁])

/-- A map `H : X ⊗ Δ[1] ⟶ nerve D` from `q₀` to `q₁` is natural along the edges of `X`: the
morphisms of `D` given by its edges at the vertices of `X` commute with the images of an edge
of `X` under `q₀` and `q₁`. -/
theorem homEquiv_map_comp_componentEdge {X : SSet.{max u v}} (H : X ⊗ Δ[1] ⟶ nerve D)
    {q₀ q₁ : X ⟶ nerve D} (h₀ : ι₀ ≫ H = q₀) (h₁ : ι₁ ≫ H = q₁) {x x' : X _⦋0⦌}
    (e : Edge x x') :
    nerve.homEquiv (e.map q₀) ≫ nerve.homEquiv (componentEdge H h₀ h₁ x') =
      nerve.homEquiv (componentEdge H h₀ h₁ x) ≫ nerve.homEquiv (e.map q₁) := by
  subst h₀ h₁
  exact homEquiv_map_comp_homotopyEdge H e

/-- The natural transformation between functors `F F' : J ⥤ D` given by a map
`H : nerve J ⊗ Δ[1] ⟶ nerve D` that restricts to the nerves of `F` and `F'` over the two
vertices of `Δ[1]`: its component at `j` is the morphism given by the edge of `H` at `j`. -/
noncomputable def homotopyTransformation {F F' : J ⥤ D} (H : nerve J ⊗ Δ[1] ⟶ nerve D)
    (h₀ : ι₀ ≫ H = nerveMap F) (h₁ : ι₁ ≫ H = nerveMap F') : F ⟶ F' where
  app j := nerve.homEquiv (componentEdge H h₀ h₁ (nerveEquiv.symm j))
  naturality j j' f := by
    have key := homEquiv_map_comp_componentEdge H h₀ h₁ (nerve.edgeMk f)
    rw [nerve.homEquiv_edgeMk_map_nerveMap, nerve.homEquiv_edgeMk_map_nerveMap] at key
    exact key

/-- The edge obtained by restricting `h : K ⊗ Δ[1] ⟶ X` to `{k} × Δ[1]` is the image under `h`
of the edge of the cylinder over the degenerate edge at `k`. -/
theorem component_eq_app_σ {K X : SSet.{u}} (h : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) :
    yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h) =
      h.app _ ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) := by
  rw [component_eq]
  congr 1
  refine Prod.ext ?_ rfl
  change K.map _ k = K.map _ k
  have : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ 0 := Subsingleton.elim _ _
  rw [this]

/-- A map `nerve J ⊗ Δ[1] ⟶ nerve D` that restricts to the nerves of two functors over the two
vertices of `Δ[1]` is the map of a natural transformation between them. -/
theorem eq_nerveHomotopy {F F' : J ⥤ D} (H : nerve J ⊗ Δ[1] ⟶ nerve D)
    (h₀ : ι₀ ≫ H = nerveMap F) (h₁ : ι₁ ≫ H = nerveMap F') :
    H = nerveHomotopy (homotopyTransformation H h₀ h₁) := by
  refine cylinder_hom_ext (h₀.trans (ι₀_nerveHomotopy _).symm)
    (h₁.trans (ι₁_nerveHomotopy _).symm) fun x ↦ ?_
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
  have e := component_eq_app_σ (nerveHomotopy (homotopyTransformation H h₀ h₁))
    (nerveEquiv.symm j)
  rw [component_nerveHomotopy] at e
  exact ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).symm.trans e

/-- A natural transformation is determined by its map `nerve J ⊗ Δ[1] ⟶ nerve D`. -/
theorem nerveHomotopy_injective {F F' : J ⥤ D} {α β : F ⟶ F'}
    (h : nerveHomotopy α = nerveHomotopy β) : α = β := by
  ext j
  have hj := component_nerveHomotopy α j
  rw [h, component_nerveHomotopy] at hj
  obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1 hj
  simpa using h'.symm

end InfinityCat
