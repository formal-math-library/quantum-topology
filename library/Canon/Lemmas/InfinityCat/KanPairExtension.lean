import Canon.Lemmas.InfinityCat.KanFibrewise
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Extension of maps along a homotopy equivalence of Kan complexes

Let `φ : A ⟶ B` be a map of Kan complexes with an inverse up to homotopy, and let `S` be a
simplicial subset of `D`.  A map `a : S ⟶ A` and a map `b₀ : D ⟶ B`, with a homotopy on `S`
from `b₀` to `a ≫ φ`, extend to a map `y : D ⟶ A` and a homotopy on `D` from `b₀` to `y ≫ φ`
(`InfinityCat.exists_extension_of_homotopyEquiv`).  This is the relative lifting property, up
to homotopy, of a homotopy equivalence; it is obtained from the lifting lemma for fibrewise
homotopy equivalences, applied to the restriction fibrations between the simplicial sets of
maps out of `D` and out of `S`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory HomotopicalAlgebra
  SSet.modelCategoryQuillen CartesianMonoidalCategory

namespace InfinityCat

/-- The simplex of dimension `k` of the simplicial set of maps from `X` to `W` given by a map
from `X ⊗ Δ[k]` to `W`. -/
noncomputable def mapSimplex {X W : SSet.{u}} {k : ℕ} (m : X ⊗ Δ[k] ⟶ W) :
    ((ihom X).obj W) _⦋k⦌ :=
  yonedaEquiv (MonoidalClosed.curry m)

/-- A map from `X ⊗ Δ[k]` to `W` is determined by its simplex of the simplicial set of maps. -/
theorem mapSimplex_injective {X W : SSet.{u}} {k : ℕ} :
    Function.Injective (mapSimplex (X := X) (W := W) (k := k)) :=
  yonedaEquiv.injective.comp (MonoidalClosed.curry_injective)

/-- Every simplex of dimension `k` of the simplicial set of maps from `X` to `W` is given by a
map from `X ⊗ Δ[k]` to `W`. -/
theorem mapSimplex_surjective {X W : SSet.{u}} {k : ℕ} :
    Function.Surjective (mapSimplex (X := X) (W := W) (k := k)) := by
  intro x
  refine ⟨MonoidalClosed.uncurry (yonedaEquiv.symm x), ?_⟩
  unfold mapSimplex
  rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]

/-- The faces of the simplex of a map from `X ⊗ Δ[k + 1]` are the simplices of its
restrictions to the faces of `Δ[k + 1]`. -/
theorem δ_mapSimplex {X W : SSet.{u}} {k : ℕ} (m : X ⊗ Δ[k + 1] ⟶ W) (j : Fin (k + 2)) :
    ((ihom X).obj W).δ j (mapSimplex m) = mapSimplex (X ◁ stdSimplex.δ j ≫ m) := by
  unfold mapSimplex
  rw [MonoidalClosed.curry_natural_left]
  exact (stdSimplex.yonedaEquiv_δ_comp _ j).symm

/-- Restriction along a map `i` into `X` sends the simplex of a map from `X ⊗ Δ[k]` to the
simplex of its composite with `i`. -/
theorem pre_app_mapSimplex {X X' W : SSet.{u}} {k : ℕ} (i : X' ⟶ X) (m : X ⊗ Δ[k] ⟶ W) :
    ((MonoidalClosed.pre i).app W).app _ (mapSimplex m) = mapSimplex (i ▷ Δ[k] ≫ m) := by
  unfold mapSimplex
  rw [← MonoidalClosed.curry_pre_app]
  rfl

/-- Composition with a map `φ` out of `W` sends the simplex of a map from `X ⊗ Δ[k]` to `W` to
the simplex of its composite with `φ`. -/
theorem ihom_map_app_mapSimplex {X W W' : SSet.{u}} {k : ℕ} (φ : W ⟶ W')
    (m : X ⊗ Δ[k] ⟶ W) :
    ((ihom X).map φ).app _ (mapSimplex m) = mapSimplex (m ≫ φ) := by
  unfold mapSimplex
  rw [MonoidalClosed.curry_natural_right]
  rfl

/-- The projection from `X ⊗ Δ[0]` to `X` is an isomorphism. -/
theorem isIso_fst_stdSimplex_zero (X : SSet.{u}) : IsIso (fst X (Δ[0] : SSet.{u})) := by
  refine ⟨lift (𝟙 X) (stdSimplex.isTerminalObj₀.from _), ?_, lift_fst _ _⟩
  ext : 1
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The vertex of the simplicial set of maps from `X` to `W` given by a map. -/
noncomputable def mapVertex {X W : SSet.{u}} (F : X ⟶ W) : ((ihom X).obj W) _⦋0⦌ :=
  mapSimplex (fst X Δ[0] ≫ F)

/-- The vertices of the simplicial set of maps from `X` to `W` are the maps from `X` to
`W`. -/
theorem mapVertex_bijective {X W : SSet.{u}} :
    Function.Bijective (mapVertex (X := X) (W := W)) := by
  have := isIso_fst_stdSimplex_zero X
  refine ⟨fun F F' h => (cancel_epi (fst X (Δ[0] : SSet.{u}))).1 (mapSimplex_injective h),
    fun v => ?_⟩
  obtain ⟨m, rfl⟩ := mapSimplex_surjective v
  exact ⟨inv (fst X (Δ[0] : SSet.{u})) ≫ m, by unfold mapVertex; rw [IsIso.hom_inv_id_assoc]⟩

/-- The inclusion of the face of `Δ[1]` opposite to the vertex `1`, times `X`, is the inclusion
of `X` at the vertex `0`. -/
theorem whiskerLeft_stdSimplex_δ_one (X : SSet.{u}) :
    X ◁ stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ (ι₀ : X ⟶ X ⊗ Δ[1]) := by
  ext : 1
  · simp
  · simp
    ext d x
    apply stdSimplex.objEquiv.injective
    ext i
    change ((SimplexCategory.δ (1 : Fin 2)) ((stdSimplex.objEquiv x.2) i) : ℕ) = 0
    have h0 : ((stdSimplex.objEquiv x.2) i : Fin 1) = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [h0]
    rfl

/-- The inclusion of the face of `Δ[1]` opposite to the vertex `0`, times `X`, is the inclusion
of `X` at the vertex `1`. -/
theorem whiskerLeft_stdSimplex_δ_zero (X : SSet.{u}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ (ι₁ : X ⟶ X ⊗ Δ[1]) := by
  ext : 1
  · simp
  · simp
    ext d x
    apply stdSimplex.objEquiv.injective
    ext i
    change ((SimplexCategory.δ (0 : Fin 2)) ((stdSimplex.objEquiv x.2) i) : ℕ) = 1
    have h0 : ((stdSimplex.objEquiv x.2) i : Fin 1) = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [h0]
    rfl

/-- The origin of the edge of a homotopy is the vertex of its restriction to the vertex `0`. -/
theorem δ_one_mapSimplex {X W : SSet.{u}} (m : X ⊗ Δ[1] ⟶ W) :
    ((ihom X).obj W).δ 1 (mapSimplex m) = mapVertex (ι₀ ≫ m) := by
  rw [δ_mapSimplex, whiskerLeft_stdSimplex_δ_one]
  rfl

/-- The end of the edge of a homotopy is the vertex of its restriction to the vertex `1`. -/
theorem δ_zero_mapSimplex {X W : SSet.{u}} (m : X ⊗ Δ[1] ⟶ W) :
    ((ihom X).obj W).δ 0 (mapSimplex m) = mapVertex (ι₁ ≫ m) := by
  rw [δ_mapSimplex, whiskerLeft_stdSimplex_δ_zero]
  rfl

/-- Restriction along a map `i` into `X` sends the vertex of a map to the vertex of its
composite with `i`. -/
theorem pre_app_mapVertex {X X' W : SSet.{u}} (i : X' ⟶ X) (F : X ⟶ W) :
    ((MonoidalClosed.pre i).app W).app _ (mapVertex F) = mapVertex (i ≫ F) := by
  unfold mapVertex
  rw [pre_app_mapSimplex]
  rfl

/-- Composition with a map `φ` out of `W` sends the vertex of a map to the vertex of its
composite with `φ`. -/
theorem ihom_map_app_mapVertex {X W W' : SSet.{u}} (φ : W ⟶ W') (F : X ⟶ W) :
    ((ihom X).map φ).app _ (mapVertex F) = mapVertex (F ≫ φ) := by
  unfold mapVertex
  rw [ihom_map_app_mapSimplex, Category.assoc]

/-- The edge of the simplicial set of maps from `X` to `W` that a homotopy `H` of `W` traces
from a vertex: for the vertex of a map `F`, the edge of the homotopy `F ▷ Δ[1] ≫ H`. -/
noncomputable def tracedEdge (X : SSet.{u}) {W : SSet.{u}} (H : W ⊗ Δ[1] ⟶ W)
    (v : ((ihom X).obj W) _⦋0⦌) : ((ihom X).obj W) _⦋1⦌ :=
  mapSimplex ((Equiv.ofBijective _ mapVertex_bijective).symm v ▷ Δ[1] ≫ H)

/-- The edge traced by a homotopy from the vertex of a map `F`. -/
theorem tracedEdge_mapVertex {X W : SSet.{u}} (H : W ⊗ Δ[1] ⟶ W) (F : X ⟶ W) :
    tracedEdge X H (mapVertex F) = mapSimplex (F ▷ Δ[1] ≫ H) := by
  unfold tracedEdge
  rw [show mapVertex F = Equiv.ofBijective _ mapVertex_bijective F from rfl,
    Equiv.symm_apply_apply]

/-- The edge traced by a homotopy that starts at the identity starts at the given vertex. -/
theorem δ_one_tracedEdge {X W : SSet.{u}} (H : W ⊗ Δ[1] ⟶ W) (hH : ι₀ ≫ H = 𝟙 W)
    (v : ((ihom X).obj W) _⦋0⦌) : ((ihom X).obj W).δ 1 (tracedEdge X H v) = v := by
  obtain ⟨F, rfl⟩ := mapVertex_bijective.2 v
  rw [tracedEdge_mapVertex, δ_one_mapSimplex, ι₀_comp_assoc, hH, Category.comp_id]

/-- The edge traced by a homotopy that ends at `θ` ends at the image of the given vertex under
composition with `θ`. -/
theorem δ_zero_tracedEdge {X W : SSet.{u}} (H : W ⊗ Δ[1] ⟶ W) (θ : W ⟶ W)
    (hH : ι₁ ≫ H = θ) (v : ((ihom X).obj W) _⦋0⦌) :
    ((ihom X).obj W).δ 0 (tracedEdge X H v) = ((ihom X).map θ).app _ v := by
  obtain ⟨F, rfl⟩ := mapVertex_bijective.2 v
  rw [tracedEdge_mapVertex, δ_zero_mapSimplex, ι₁_comp_assoc, hH, ihom_map_app_mapVertex]

/-- Restriction along a map into `X` sends the edge traced by a homotopy from a vertex to the
edge traced from the restricted vertex. -/
theorem pre_app_tracedEdge {X X' W : SSet.{u}} (i : X' ⟶ X) (H : W ⊗ Δ[1] ⟶ W)
    (v : ((ihom X).obj W) _⦋0⦌) :
    ((MonoidalClosed.pre i).app W).app _ (tracedEdge X H v) =
      tracedEdge X' H (((MonoidalClosed.pre i).app W).app _ v) := by
  obtain ⟨F, rfl⟩ := mapVertex_bijective.2 v
  rw [tracedEdge_mapVertex, pre_app_mapVertex, tracedEdge_mapVertex, pre_app_mapSimplex,
    ← MonoidalCategory.comp_whiskerRight_assoc]

/-- The square traced by a homotopy `H` of `W` along an edge `h` of the simplicial set of maps
from `X` to `W`, cut into two triangles along its diagonal: its sides are `h`, the edges traced
from the two ends of `h`, and the image of `h` under composition with the end of `H`. -/
theorem exists_triangles_of_homotopy {X W : SSet.{u}} (H : W ⊗ Δ[1] ⟶ W)
    (hH₀ : ι₀ ≫ H = 𝟙 W) (θ : W ⟶ W) (hH₁ : ι₁ ≫ H = θ) (h : ((ihom X).obj W) _⦋1⦌) :
    ∃ T₁ T₂ : ((ihom X).obj W) _⦋2⦌,
      ((ihom X).obj W).δ 2 T₁ = tracedEdge X H (((ihom X).obj W).δ 1 h) ∧
      ((ihom X).obj W).δ 0 T₁ = ((ihom X).map θ).app _ h ∧
      ((ihom X).obj W).δ 1 T₁ = ((ihom X).obj W).δ 1 T₂ ∧
      ((ihom X).obj W).δ 2 T₂ = h ∧
      ((ihom X).obj W).δ 0 T₂ = tracedEdge X H (((ihom X).obj W).δ 0 h) := by
  obtain ⟨m, rfl⟩ := mapSimplex_surjective h
  have e₁₂ : stdSimplex.δ (2 : Fin 3) ≫
      lift (stdSimplex.{u}.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) =
        lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) (𝟙 Δ[1]) := by
    apply yonedaEquiv.injective
    refine Prod.ext ?_ ?_ <;>
    · apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
  have e₁₀ : stdSimplex.δ (0 : Fin 3) ≫
      lift (stdSimplex.{u}.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) =
        lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) := by
    apply yonedaEquiv.injective
    refine Prod.ext ?_ ?_ <;>
    · apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
  have e₁₁ : stdSimplex.δ (1 : Fin 3) ≫
      lift (stdSimplex.{u}.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) =
        stdSimplex.δ (1 : Fin 3) ≫
          lift (stdSimplex.{u}.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) := by
    apply yonedaEquiv.injective
    refine Prod.ext ?_ ?_ <;>
    · apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
  have e₂₂ : stdSimplex.δ (2 : Fin 3) ≫
      lift (stdSimplex.{u}.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) =
        lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) := by
    apply yonedaEquiv.injective
    refine Prod.ext ?_ ?_ <;>
    · apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
  have e₂₀ : stdSimplex.δ (0 : Fin 3) ≫
      lift (stdSimplex.{u}.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) =
        lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) (𝟙 Δ[1]) := by
    apply yonedaEquiv.injective
    refine Prod.ext ?_ ?_ <;>
    · apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
  refine ⟨mapSimplex (X ◁ lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) ≫
      (α_ X Δ[1] Δ[1]).inv ≫ m ▷ Δ[1] ≫ H),
    mapSimplex (X ◁ lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) ≫
      (α_ X Δ[1] Δ[1]).inv ≫ m ▷ Δ[1] ≫ H), ?_, ?_, ?_, ?_, ?_⟩
  · rw [δ_mapSimplex, δ_one_mapSimplex, tracedEdge_mapVertex, ← whiskerLeft_comp_assoc, e₁₂]
    rfl
  · rw [δ_mapSimplex, ihom_map_app_mapSimplex, ← whiskerLeft_comp_assoc, e₁₀, ← hH₁]
    rfl
  · rw [δ_mapSimplex, δ_mapSimplex, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, e₁₁]
  · rw [δ_mapSimplex, ← whiskerLeft_comp_assoc, e₂₂]
    have key : X ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫
        (α_ X Δ[1] Δ[1]).inv ≫ m ▷ Δ[1] ≫ H = m ≫ ι₀ ≫ H := rfl
    rw [key, hH₀, Category.comp_id]
  · rw [δ_mapSimplex, δ_zero_mapSimplex, tracedEdge_mapVertex, ← whiskerLeft_comp_assoc, e₂₀]
    rfl

/-- Let `φ : A ⟶ B` be a map of Kan complexes, `ψ : B ⟶ A` a map in the other direction, `H` a
homotopy from the identity of `A` to `φ ≫ ψ` and `K` a homotopy from the identity of `B` to
`ψ ≫ φ`.  Let `S` be a simplicial subset of `D`, and let `a : S ⟶ A`, `b₀ : D ⟶ B` and a
homotopy `bS` on `S` from the restriction of `b₀` to `a ≫ φ` be given.  Then there are a map
`y : D ⟶ A` that extends `a` and a homotopy `b` on `D` from `b₀` to `y ≫ φ` that extends
`bS`. -/
theorem exists_extension_of_homotopyEquiv {A B : SSet.{u}} [KanComplex A] [KanComplex B]
    (φ : A ⟶ B) (ψ : B ⟶ A) (H : A ⊗ Δ[1] ⟶ A) (hH₀ : ι₀ ≫ H = 𝟙 A) (hH₁ : ι₁ ≫ H = φ ≫ ψ)
    (K : B ⊗ Δ[1] ⟶ B) (hK₀ : ι₀ ≫ K = 𝟙 B) (hK₁ : ι₁ ≫ K = ψ ≫ φ)
    {D : SSet.{u}} (S : D.Subcomplex) (a : (S : SSet.{u}) ⟶ A) (b₀ : D ⟶ B)
    (bS : (S : SSet.{u}) ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ bS = S.ι ≫ b₀) (h₁ : ι₁ ≫ bS = a ≫ φ) :
    ∃ (y : D ⟶ A) (b : D ⊗ Δ[1] ⟶ B), S.ι ≫ y = a ∧ ι₀ ≫ b = b₀ ∧ S.ι ▷ Δ[1] ≫ b = bS ∧
      ι₁ ≫ b = y ≫ φ := by
  have hΦ : (ihom D).map φ ≫ (MonoidalClosed.pre S.ι).app B =
      (MonoidalClosed.pre S.ι).app A ≫ (ihom (S : SSet.{u})).map φ :=
    ((MonoidalClosed.pre S.ι).naturality φ)
  have hΨ : (ihom D).map ψ ≫ (MonoidalClosed.pre S.ι).app A =
      (MonoidalClosed.pre S.ι).app B ≫ (ihom (S : SSet.{u})).map ψ :=
    ((MonoidalClosed.pre S.ι).naturality ψ)
  have hcomp : ∀ (X : SSet.{u}) (v : ((ihom X).obj A) _⦋0⦌),
      ((ihom X).map (φ ≫ ψ)).app _ v = ((ihom X).map ψ).app _ (((ihom X).map φ).app _ v) := by
    intro X v
    rw [Functor.map_comp]
    rfl
  have hcomp' : ∀ (X : SSet.{u}) {k : ℕ} (v : ((ihom X).obj B) _⦋k⦌),
      ((ihom X).map (ψ ≫ φ)).app _ v = ((ihom X).map φ).app _ (((ihom X).map ψ).app _ v) := by
    intro X k v
    rw [Functor.map_comp]
    rfl
  obtain ⟨yv, b, hy, hb1, hb0, hbp⟩ := exists_lift_of_fibrewise_homotopyEquiv
    ((MonoidalClosed.pre S.ι).app A) ((MonoidalClosed.pre S.ι).app B)
    ((ihom D).map φ) ((ihom (S : SSet.{u})).map φ) hΦ
    ((ihom D).map ψ) ((ihom (S : SSet.{u})).map ψ) hΨ
    (tracedEdge (S : SSet.{u}) H) (δ_one_tracedEdge H hH₀)
    (fun v => (δ_zero_tracedEdge H _ hH₁ v).trans (hcomp _ v))
    (tracedEdge D H) (δ_one_tracedEdge H hH₀)
    (fun v => (δ_zero_tracedEdge H _ hH₁ v).trans (hcomp _ v))
    (pre_app_tracedEdge S.ι H)
    (tracedEdge D K) (δ_one_tracedEdge K hK₀)
    (fun v => (δ_zero_tracedEdge K _ hK₁ v).trans (hcomp' _ v))
    (tracedEdge (S : SSet.{u}) K) (pre_app_tracedEdge S.ι K)
    (fun h => by
      obtain ⟨T₁, T₂, t₁, t₂, t₃, t₄, t₅⟩ := exists_triangles_of_homotopy K hK₀ _ hK₁ h
      exact ⟨T₁, T₂, t₁, t₂.trans (hcomp' _ h), t₃, t₄, t₅⟩)
    (mapVertex a) (mapVertex b₀) (mapSimplex bS)
    (by rw [δ_one_mapSimplex, h₀, pre_app_mapVertex])
    (by rw [δ_zero_mapSimplex, h₁, ihom_map_app_mapVertex])
  obtain ⟨y, rfl⟩ := mapVertex_bijective.2 yv
  obtain ⟨b', rfl⟩ := mapSimplex_surjective b
  refine ⟨y, b', ?_, ?_, ?_, ?_⟩
  · apply mapVertex_bijective.1
    rw [← pre_app_mapVertex, hy]
  · apply mapVertex_bijective.1
    rw [← δ_one_mapSimplex, hb1]
  · apply mapSimplex_injective
    rw [← pre_app_mapSimplex, hbp]
  · apply mapVertex_bijective.1
    rw [← δ_zero_mapSimplex, hb0, ihom_map_app_mapVertex]

end InfinityCat
