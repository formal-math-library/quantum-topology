import Canon.HigherCat.ArrowSpace
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.BaseChange
import Canon.Lemmas.HigherCat.DiscreteSegal

/-!
# Levelwise homotopy fibre products of Segal spaces

The levelwise homotopy fibre product of Segal spaces is a Segal space.

The route is the following. For a three by three diagram of simplicial sets, taking homotopy
fibre products first along the rows and then along the columns gives the same simplicial set, up
to isomorphism, as taking them first along the columns and then along the rows: the two differ
by the exchange of the two coordinates of a path of paths. Applied to the levels `m`, `n` and `0`
of three Segal spaces, this identifies the comparison map of the Segal condition of the
levelwise homotopy fibre product with the map of homotopy fibre products induced by the three
comparison maps, which is a weak homotopy equivalence because homotopy fibre products of Kan
complexes are invariant under weak homotopy equivalences.

## Main definitions

* `HigherCat.pathSpace.flip Z`: the exchange of the two path coordinates of `(Z^{Δ[1]})^{Δ[1]}`.
* `HigherCat.hoPullback.toPathSpace f g`: a triple of paths as a path of triples.
* `HigherCat.hoPullback.interchange`: the interchange map of a three by three diagram.

## Main statements

* `HigherCat.hoPullback.interchange_interchange`: the interchange map is an isomorphism, with
  inverse the interchange map of the transposed diagram.
* `HigherCat.hoPullback.lift_interchange`: compatibility with comparison maps of squares.
* `HigherCat.isSegalSpace_hoPullbackFunctor`: levelwise homotopy fibre products of Segal spaces.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace HigherCat

variable {K L Z : SSet.{u}}

/-! ### The exchange of the two coordinates of a path of paths -/

/-- The exchange of the two interval coordinates of the double cylinder `Δ[1] ⊗ (Δ[1] ⊗ K)`. -/
noncomputable def pathSpace.swap (K : SSet.{u}) : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ Δ[1] ⊗ (Δ[1] ⊗ K) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- Exchanging the interval coordinates twice gives the identity. -/
@[reassoc (attr := simp)]
theorem pathSpace.swap_swap (K : SSet.{u}) : pathSpace.swap K ≫ pathSpace.swap K = 𝟙 _ := by
  simp only [pathSpace.swap]
  ext : 1
  · simp
  · ext : 1 <;> simp

/-- The exchange of the interval coordinates is natural in the simplicial set. -/
@[reassoc]
theorem pathSpace.whiskerLeft_swap (k : L ⟶ K) :
    (Δ[1] ◁ (Δ[1] ◁ k)) ≫ pathSpace.swap K = pathSpace.swap L ≫ (Δ[1] ◁ (Δ[1] ◁ k)) := by
  simp only [pathSpace.swap]
  ext : 1
  · simp
  · ext : 1 <;> simp

/-- The exchange of the interval coordinates takes the end `i` of the outer cylinder to the end
`i` of the inner one. -/
@[reassoc]
theorem pathSpace.incl_swap (K : SSet.{u}) (i : Fin 2) :
    pathSpace.incl (Δ[1] ⊗ K) i ≫ pathSpace.swap K = Δ[1] ◁ pathSpace.incl K i := by
  simp only [pathSpace.swap, pathSpace.incl]
  ext : 1
  · simp
  · ext : 1 <;> simp [SSet.comp_const]

/-- The exchange of the interval coordinates takes the end `i` of the inner cylinder to the end
`i` of the outer one. -/
@[reassoc]
theorem pathSpace.whiskerLeft_incl_swap (K : SSet.{u}) (i : Fin 2) :
    (Δ[1] ◁ pathSpace.incl K i) ≫ pathSpace.swap K = pathSpace.incl (Δ[1] ⊗ K) i := by
  rw [← pathSpace.incl_swap, Category.assoc, pathSpace.swap_swap, Category.comp_id]

/-- After the exchange of the interval coordinates, forgetting the inner coordinate forgets the
outer one. -/
@[reassoc]
theorem pathSpace.swap_whiskerLeft_snd (K : SSet.{u}) :
    pathSpace.swap K ≫ (Δ[1] ◁ snd Δ[1] K) = snd Δ[1] (Δ[1] ⊗ K) := by
  simp only [pathSpace.swap]
  ext : 1 <;> simp

/-- The exchange of the two path coordinates of the space `(Z^{Δ[1]})^{Δ[1]}` of paths of paths
in `Z`: a map `Δ[1] ⊗ Δ[1] ⟶ Z` goes to its composite with the exchange of the two factors. -/
noncomputable def pathSpace.flip (Z : SSet.{u}) :
    pathSpace (pathSpace Z) ⟶ pathSpace (pathSpace Z) :=
  MonoidalClosed.curry (MonoidalClosed.curry (pathSpace.swap _ ≫
    MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 (pathSpace (pathSpace Z))))))

/-- The adjoint map `Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ Z` of a family of paths of paths followed by the
exchange of the path coordinates is the adjoint map of the family composed with the exchange of
the interval coordinates. -/
theorem pathSpace.uncurry_uncurry_comp_flip (φ : K ⟶ pathSpace (pathSpace Z)) :
    MonoidalClosed.uncurry (MonoidalClosed.uncurry (φ ≫ pathSpace.flip Z)) =
      pathSpace.swap K ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry φ) := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, pathSpace.flip,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, pathSpace.whiskerLeft_swap_assoc,
    ← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left,
    Category.comp_id]

/-- Exchanging the path coordinates twice gives the identity. -/
@[reassoc (attr := simp)]
theorem pathSpace.flip_flip (Z : SSet.{u}) : pathSpace.flip Z ≫ pathSpace.flip Z = 𝟙 _ := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.uncurry_uncurry_comp_flip, ← Category.id_comp (pathSpace.flip Z),
    pathSpace.uncurry_uncurry_comp_flip, pathSpace.swap_swap_assoc]

/-- After the exchange of the path coordinates, the end point of the outer path is the path of
end points of the inner paths. -/
@[reassoc]
theorem pathSpace.flip_ev (Z : SSet.{u}) (i : Fin 2) :
    pathSpace.flip Z ≫ pathSpace.ev (pathSpace Z) i = (ihom Δ[1]).map (pathSpace.ev Z i) := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.comp_ev, MonoidalClosed.uncurry_natural_left,
    ← Category.id_comp (pathSpace.flip Z), pathSpace.uncurry_uncurry_comp_flip,
    pathSpace.whiskerLeft_incl_swap_assoc, ← pathSpace.comp_ev,
    ← MonoidalClosed.uncurry_natural_right, Category.id_comp]

/-- After the exchange of the path coordinates, the path of end points of the inner paths is the
end point of the outer path. -/
@[reassoc]
theorem pathSpace.flip_map_ev (Z : SSet.{u}) (i : Fin 2) :
    pathSpace.flip Z ≫ (ihom Δ[1]).map (pathSpace.ev Z i) = pathSpace.ev (pathSpace Z) i := by
  rw [← pathSpace.flip_ev, pathSpace.flip_flip_assoc]

/-- The exchange of the path coordinates takes the constant path at a path to the path of
constant paths along it. -/
@[reassoc]
theorem pathSpace.const_flip (Z : SSet.{u}) :
    pathSpace.const (pathSpace Z) ≫ pathSpace.flip Z = (ihom Δ[1]).map (pathSpace.const Z) := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  have h₁ : MonoidalClosed.uncurry (MonoidalClosed.uncurry (pathSpace.const (pathSpace Z))) =
      (Δ[1] ◁ snd Δ[1] (pathSpace Z)) ≫ MonoidalClosed.uncurry (𝟙 (pathSpace Z)) := by
    rw [pathSpace.const, MonoidalClosed.uncurry_curry, ← MonoidalClosed.uncurry_natural_left,
      Category.comp_id]
  have h₂ :
      MonoidalClosed.uncurry (MonoidalClosed.uncurry ((ihom Δ[1]).map (pathSpace.const Z))) =
        snd Δ[1] (Δ[1] ⊗ pathSpace Z) ≫ MonoidalClosed.uncurry (𝟙 (pathSpace Z)) := by
    rw [← Category.id_comp ((ihom Δ[1]).map (pathSpace.const Z)),
      MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
      pathSpace.const, MonoidalClosed.uncurry_curry]
    simp
  rw [pathSpace.uncurry_uncurry_comp_flip, h₁, h₂, pathSpace.swap_whiskerLeft_snd_assoc]

/-! ### The path space of a homotopy fibre product -/

section ToPathSpace

variable {X Y : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- Two maps into the path space of a homotopy fibre product agree when their three components
agree: the paths in `X`, the paths in `Y` and the paths of paths in `Z`. -/
theorem pathSpace.hoPullback_hom_ext {φ ψ : K ⟶ pathSpace (hoPullback f g)}
    (h₁ : φ ≫ (ihom Δ[1]).map (hoPullback.fst f g) = ψ ≫ (ihom Δ[1]).map (hoPullback.fst f g))
    (h₂ : φ ≫ (ihom Δ[1]).map (hoPullback.snd f g) = ψ ≫ (ihom Δ[1]).map (hoPullback.snd f g))
    (h₃ : φ ≫ (ihom Δ[1]).map (hoPullback.path f g) =
      ψ ≫ (ihom Δ[1]).map (hoPullback.path f g)) : φ = ψ := by
  apply MonoidalClosed.uncurry_injective
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [← MonoidalClosed.uncurry_natural_right, h₁, MonoidalClosed.uncurry_natural_right]
  · rw [← MonoidalClosed.uncurry_natural_right, h₂, MonoidalClosed.uncurry_natural_right]
  · rw [← MonoidalClosed.uncurry_natural_right, h₃, MonoidalClosed.uncurry_natural_right]

/-- The map from the homotopy fibre product of the maps of path spaces induced by `f` and `g` to
the path space of the homotopy fibre product of `f` and `g`: a path in `X`, a path in `Y` and a
path of paths in `Z` from the image of the first to the image of the second form a path of
triples, after the exchange of the two path coordinates. -/
noncomputable def hoPullback.toPathSpace :
    hoPullback ((ihom Δ[1]).map f) ((ihom Δ[1]).map g) ⟶ pathSpace (hoPullback f g) :=
  MonoidalClosed.curry (hoPullback.mk
    (MonoidalClosed.uncurry (hoPullback.fst ((ihom Δ[1]).map f) ((ihom Δ[1]).map g)))
    (MonoidalClosed.uncurry (hoPullback.snd ((ihom Δ[1]).map f) ((ihom Δ[1]).map g)))
    (MonoidalClosed.uncurry
      (hoPullback.path ((ihom Δ[1]).map f) ((ihom Δ[1]).map g) ≫ pathSpace.flip Z))
    (by rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right,
      hoPullback.condition₀, Category.assoc, pathSpace.flip_map_ev])
    (by rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right,
      hoPullback.condition₁, Category.assoc, pathSpace.flip_map_ev]))

/-- The `X`-components of the path of triples form the given path in `X`. -/
@[reassoc (attr := simp)]
theorem hoPullback.toPathSpace_map_fst :
    hoPullback.toPathSpace f g ≫ (ihom Δ[1]).map (hoPullback.fst f g) =
      hoPullback.fst ((ihom Δ[1]).map f) ((ihom Δ[1]).map g) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, hoPullback.toPathSpace, MonoidalClosed.uncurry_curry,
    hoPullback.mk_fst]

/-- The `Y`-components of the path of triples form the given path in `Y`. -/
@[reassoc (attr := simp)]
theorem hoPullback.toPathSpace_map_snd :
    hoPullback.toPathSpace f g ≫ (ihom Δ[1]).map (hoPullback.snd f g) =
      hoPullback.snd ((ihom Δ[1]).map f) ((ihom Δ[1]).map g) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, hoPullback.toPathSpace, MonoidalClosed.uncurry_curry,
    hoPullback.mk_snd]

/-- The path components of the path of triples form the given path of paths in `Z`, with its
two path coordinates exchanged. -/
@[reassoc (attr := simp)]
theorem hoPullback.toPathSpace_map_path :
    hoPullback.toPathSpace f g ≫ (ihom Δ[1]).map (hoPullback.path f g) =
      hoPullback.path ((ihom Δ[1]).map f) ((ihom Δ[1]).map g) ≫ pathSpace.flip Z := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, hoPullback.toPathSpace, MonoidalClosed.uncurry_curry,
    hoPullback.mk_path]

/-- The end points of the path of triples are the triples of end points. -/
@[reassoc]
theorem hoPullback.toPathSpace_ev (i : Fin 2) :
    hoPullback.toPathSpace f g ≫ pathSpace.ev (hoPullback f g) i =
      hoPullback.map (pathSpace.ev X i) (pathSpace.ev Y i) (pathSpace.ev Z i)
        (pathSpace.map_ev f i) (pathSpace.map_ev g i) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, ← pathSpace.map_ev, hoPullback.toPathSpace_map_fst_assoc,
      hoPullback.map_fst]
  · rw [Category.assoc, ← pathSpace.map_ev, hoPullback.toPathSpace_map_snd_assoc,
      hoPullback.map_snd]
  · rw [Category.assoc, ← pathSpace.map_ev, hoPullback.toPathSpace_map_path_assoc,
      hoPullback.map_path, pathSpace.flip_ev]

end ToPathSpace

/-! ### Interchange of homotopy fibre products -/

section Interchange

variable {X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : SSet.{u}}
  {f₀ : X₀ ⟶ Z₀} {g₀ : Y₀ ⟶ Z₀} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
  {a₁ : X₁ ⟶ X₀} {b₁ : Y₁ ⟶ Y₀} {c₁ : Z₁ ⟶ Z₀} {a₂ : X₂ ⟶ X₀} {b₂ : Y₂ ⟶ Y₀} {c₂ : Z₂ ⟶ Z₀}
  (hf₁ : f₁ ≫ c₁ = a₁ ≫ f₀) (hg₁ : g₁ ≫ c₁ = b₁ ≫ g₀)
  (hf₂ : f₂ ≫ c₂ = a₂ ≫ f₀) (hg₂ : g₂ ≫ c₂ = b₂ ≫ g₀)
  (hf₁' : a₁ ≫ f₀ = f₁ ≫ c₁) (hf₂' : a₂ ≫ f₀ = f₂ ≫ c₂)
  (hg₁' : b₁ ≫ g₀ = g₁ ≫ c₁) (hg₂' : b₂ ≫ g₀ = g₂ ≫ c₂)

/-- The interchange map of a three by three diagram of simplicial sets, with rows the cospans
`(fᵢ, gᵢ)` for `i = 1, 0, 2` and columns the cospans `(a₁, a₂)`, `(c₁, c₂)`, `(b₁, b₂)`: from the
homotopy fibre product of the homotopy fibre products of the rows to the homotopy fibre product
of the homotopy fibre products of the columns. It regroups the nine components of a point,
exchanging the two path coordinates of the path of paths in the middle. -/
noncomputable def hoPullback.interchange :
    hoPullback (hoPullback.map a₁ b₁ c₁ hf₁ hg₁) (hoPullback.map a₂ b₂ c₂ hf₂ hg₂) ⟶
      hoPullback (hoPullback.map f₁ f₂ f₀ hf₁' hf₂') (hoPullback.map g₁ g₂ g₀ hg₁' hg₂') :=
  hoPullback.mk
    (hoPullback.map (hoPullback.fst f₁ g₁) (hoPullback.fst f₂ g₂) (hoPullback.fst f₀ g₀)
      (by simp) (by simp))
    (hoPullback.map (hoPullback.snd f₁ g₁) (hoPullback.snd f₂ g₂) (hoPullback.snd f₀ g₀)
      (by simp) (by simp))
    (hoPullback.mk (f := (ihom Δ[1]).map c₁) (g := (ihom Δ[1]).map c₂)
        (hoPullback.fst _ _ ≫ hoPullback.path f₁ g₁) (hoPullback.snd _ _ ≫ hoPullback.path f₂ g₂)
        (hoPullback.path _ _ ≫ (ihom Δ[1]).map (hoPullback.path f₀ g₀))
        (by rw [Category.assoc, ← hoPullback.map_path a₁ b₁ c₁ hf₁ hg₁,
          hoPullback.condition₀_assoc, Category.assoc, pathSpace.map_ev])
        (by rw [Category.assoc, ← hoPullback.map_path a₂ b₂ c₂ hf₂ hg₂,
          hoPullback.condition₁_assoc, Category.assoc, pathSpace.map_ev]) ≫
      hoPullback.toPathSpace c₁ c₂)
    (by
      rw [Category.assoc, hoPullback.toPathSpace_ev]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [hoPullback.condition₀]
      · simp [hoPullback.condition₀]
      · simp only [Category.assoc, hoPullback.map_path, hoPullback.map_path_assoc,
          hoPullback.mk_path_assoc, ← Functor.map_comp, hoPullback.condition₀])
    (by
      rw [Category.assoc, hoPullback.toPathSpace_ev]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [hoPullback.condition₁]
      · simp [hoPullback.condition₁]
      · simp only [Category.assoc, hoPullback.map_path, hoPullback.map_path_assoc,
          hoPullback.mk_path_assoc, ← Functor.map_comp, hoPullback.condition₁])

/-- The first component of the interchange map takes the `X`-components. -/
@[reassoc (attr := simp)]
theorem hoPullback.interchange_fst :
    hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁' hf₂' hg₁' hg₂' ≫ hoPullback.fst _ _ =
      hoPullback.map (hoPullback.fst f₁ g₁) (hoPullback.fst f₂ g₂) (hoPullback.fst f₀ g₀)
        (by simp) (by simp) :=
  hoPullback.mk_fst _ _ _ _ _

/-- The second component of the interchange map takes the `Y`-components. -/
@[reassoc (attr := simp)]
theorem hoPullback.interchange_snd :
    hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁' hf₂' hg₁' hg₂' ≫ hoPullback.snd _ _ =
      hoPullback.map (hoPullback.snd f₁ g₁) (hoPullback.snd f₂ g₂) (hoPullback.snd f₀ g₀)
        (by simp) (by simp) :=
  hoPullback.mk_snd _ _ _ _ _

/-- The path of the interchange map has as first components the path of the first component. -/
@[reassoc (attr := simp)]
theorem hoPullback.interchange_path_map_fst :
    hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁' hf₂' hg₁' hg₂' ≫ hoPullback.path _ _ ≫
        (ihom Δ[1]).map (hoPullback.fst c₁ c₂) =
      hoPullback.fst _ _ ≫ hoPullback.path f₁ g₁ := by
  rw [hoPullback.interchange, hoPullback.mk_path_assoc, Category.assoc,
    hoPullback.toPathSpace_map_fst, hoPullback.mk_fst]

/-- The path of the interchange map has as second components the path of the second
component. -/
@[reassoc (attr := simp)]
theorem hoPullback.interchange_path_map_snd :
    hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁' hf₂' hg₁' hg₂' ≫ hoPullback.path _ _ ≫
        (ihom Δ[1]).map (hoPullback.snd c₁ c₂) =
      hoPullback.snd _ _ ≫ hoPullback.path f₂ g₂ := by
  rw [hoPullback.interchange, hoPullback.mk_path_assoc, Category.assoc,
    hoPullback.toPathSpace_map_snd, hoPullback.mk_snd]

/-- The path of the interchange map has as path components the paths of the given path, with
the two path coordinates exchanged. -/
@[reassoc (attr := simp)]
theorem hoPullback.interchange_path_map_path :
    hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁' hf₂' hg₁' hg₂' ≫ hoPullback.path _ _ ≫
        (ihom Δ[1]).map (hoPullback.path c₁ c₂) =
      hoPullback.path _ _ ≫ (ihom Δ[1]).map (hoPullback.path f₀ g₀) ≫ pathSpace.flip Z₀ := by
  rw [hoPullback.interchange, hoPullback.mk_path_assoc, Category.assoc,
    hoPullback.toPathSpace_map_path, hoPullback.mk_path_assoc, Category.assoc]

/-- Two maps into the homotopy fibre product of two maps of homotopy fibre products agree when
their nine components agree. -/
theorem hoPullback.hom_ext_map {φ ψ : K ⟶
      hoPullback (hoPullback.map a₁ b₁ c₁ hf₁ hg₁) (hoPullback.map a₂ b₂ c₂ hf₂ hg₂)}
    (h₁₁ : φ ≫ hoPullback.fst _ _ ≫ hoPullback.fst f₁ g₁ =
      ψ ≫ hoPullback.fst _ _ ≫ hoPullback.fst f₁ g₁)
    (h₁₂ : φ ≫ hoPullback.fst _ _ ≫ hoPullback.snd f₁ g₁ =
      ψ ≫ hoPullback.fst _ _ ≫ hoPullback.snd f₁ g₁)
    (h₁₃ : φ ≫ hoPullback.fst _ _ ≫ hoPullback.path f₁ g₁ =
      ψ ≫ hoPullback.fst _ _ ≫ hoPullback.path f₁ g₁)
    (h₂₁ : φ ≫ hoPullback.snd _ _ ≫ hoPullback.fst f₂ g₂ =
      ψ ≫ hoPullback.snd _ _ ≫ hoPullback.fst f₂ g₂)
    (h₂₂ : φ ≫ hoPullback.snd _ _ ≫ hoPullback.snd f₂ g₂ =
      ψ ≫ hoPullback.snd _ _ ≫ hoPullback.snd f₂ g₂)
    (h₂₃ : φ ≫ hoPullback.snd _ _ ≫ hoPullback.path f₂ g₂ =
      ψ ≫ hoPullback.snd _ _ ≫ hoPullback.path f₂ g₂)
    (h₃₁ : φ ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (hoPullback.fst f₀ g₀) =
      ψ ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (hoPullback.fst f₀ g₀))
    (h₃₂ : φ ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (hoPullback.snd f₀ g₀) =
      ψ ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (hoPullback.snd f₀ g₀))
    (h₃₃ : φ ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (hoPullback.path f₀ g₀) =
      ψ ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (hoPullback.path f₀ g₀)) : φ = ψ := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · exact hoPullback.hom_ext (by simpa using h₁₁) (by simpa using h₁₂) (by simpa using h₁₃)
  · exact hoPullback.hom_ext (by simpa using h₂₁) (by simpa using h₂₂) (by simpa using h₂₃)
  · exact pathSpace.hoPullback_hom_ext _ _ (by simpa using h₃₁) (by simpa using h₃₂)
      (by simpa using h₃₃)

/-- The interchange map followed by the interchange map of the transposed diagram is the
identity. -/
@[reassoc (attr := simp)]
theorem hoPullback.interchange_interchange :
    hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁' hf₂' hg₁' hg₂' ≫
      hoPullback.interchange hf₁' hf₂' hg₁' hg₂' hf₁ hg₁ hf₂ hg₂ = 𝟙 _ := by
  refine hoPullback.hom_ext_map _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- The interchange map is an isomorphism: its inverse is the interchange map of the transposed
diagram. -/
instance hoPullback.isIso_interchange :
    IsIso (hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁' hf₂' hg₁' hg₂') :=
  ⟨hoPullback.interchange hf₁' hf₂' hg₁' hg₂' hf₁ hg₁ hf₂ hg₂,
    hoPullback.interchange_interchange _ _ _ _ _ _ _ _,
    hoPullback.interchange_interchange _ _ _ _ _ _ _ _⟩

variable {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
  {p₁ : X ⟶ X₁} {p₂ : X ⟶ X₂} {q₁ : Y ⟶ Y₁} {q₂ : Y ⟶ Y₂} {r₁ : Z ⟶ Z₁} {r₂ : Z ⟶ Z₂}
  (hp₁ : f ≫ r₁ = p₁ ≫ f₁) (hq₁ : g ≫ r₁ = q₁ ≫ g₁)
  (hp₂ : f ≫ r₂ = p₂ ≫ f₂) (hq₂ : g ≫ r₂ = q₂ ≫ g₂)
  (wX : p₁ ≫ a₁ = p₂ ≫ a₂) (wY : q₁ ≫ b₁ = q₂ ≫ b₂) (wZ : r₁ ≫ c₁ = r₂ ≫ c₂)

/-- Let a cospan `(f, g)` map to the rows `(f₁, g₁)` and `(f₂, g₂)` of a three by three diagram,
compatibly with the maps to the row `(f₀, g₀)`. The comparison map of the resulting square of
homotopy fibre products of rows, followed by the interchange map, is the map of homotopy fibre
products induced by the comparison maps of the three squares of columns. -/
theorem hoPullback.lift_interchange
    (w : hoPullback.map p₁ q₁ r₁ hp₁ hq₁ ≫ hoPullback.map a₁ b₁ c₁ hf₁ hg₁ =
      hoPullback.map p₂ q₂ r₂ hp₂ hq₂ ≫ hoPullback.map a₂ b₂ c₂ hf₂ hg₂)
    (h₁ : f ≫ hoPullback.lift wZ = hoPullback.lift wX ≫ hoPullback.map f₁ f₂ f₀ hf₁' hf₂')
    (h₂ : g ≫ hoPullback.lift wZ = hoPullback.lift wY ≫ hoPullback.map g₁ g₂ g₀ hg₁' hg₂') :
    hoPullback.lift w ≫ hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁' hf₂' hg₁' hg₂' =
      hoPullback.map (hoPullback.lift wX) (hoPullback.lift wY) (hoPullback.lift wZ) h₁ h₂ := by
  refine hoPullback.hom_ext_map _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [pathSpace.const_map]
  · simp
  · simp
  · simp [pathSpace.const_map]
  · simp [← Functor.map_comp]
  · simp [← Functor.map_comp]
  · simp [← Functor.map_comp, pathSpace.const_map_assoc, pathSpace.const_flip]

end Interchange

/-! ### Levelwise homotopy fibre products of Segal spaces -/

/-- The levelwise homotopy fibre product of two maps `f : A ⟶ C` and `g : D ⟶ C` of Segal
spaces is a Segal space. -/
theorem isSegalSpace_hoPullbackFunctor {A C D : SimplicialObject SSet.{u}} (f : A ⟶ C)
    (g : D ⟶ C) (sA : IsSegalSpace A) (sC : IsSegalSpace C) (sD : IsSegalSpace D) :
    IsSegalSpace (hoPullbackFunctor f g) := by
  have hA := sA.1
  have hC := sC.1
  have hD := sD.1
  have hK : ∀ k : ℕ, SSet.KanComplex ((hoPullbackFunctor f g) _⦋k⦌) :=
    fun k => kanComplex_hoPullback (f.app (op ⦋k⦌)) (g.app (op ⦋k⦌))
  refine ⟨hK, fun m n => ?_⟩
  have wW := map_subinterval_comp_map_const (hoPullbackFunctor f g) m n
  have := hK m
  have := hK n
  have := hK 0
  have := hA m
  have := hA n
  have := hA 0
  have := hC m
  have := hC n
  have := hC 0
  have := hD m
  have := hD n
  have := hD 0
  refine .of_isWeakEquivalence_lift wW ?_
  have h₁ : f.app _ ≫ hoPullback.lift (sC.2 m n).w =
      hoPullback.lift (sA.2 m n).w ≫ hoPullback.map (f.app _) (f.app _) (f.app _)
        (f.naturality _) (f.naturality _) := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ (f.naturality _).symm (f.naturality _).symm
  have h₂ : g.app _ ≫ hoPullback.lift (sC.2 m n).w =
      hoPullback.lift (sD.2 m n).w ≫ hoPullback.map (g.app _) (g.app _) (g.app _)
        (g.naturality _) (g.naturality _) := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ (g.naturality _).symm (g.naturality _).symm
  have e := hoPullback.lift_interchange (f.naturality _).symm (g.naturality _).symm
    (f.naturality _).symm (g.naturality _).symm (f.naturality _) (f.naturality _)
    (g.naturality _) (g.naturality _) (f.naturality _).symm (g.naturality _).symm
    (f.naturality _).symm (g.naturality _).symm (sA.2 m n).w (sD.2 m n).w (sC.2 m n).w wW h₁ h₂
  have : SSet.KanComplex (hoPullback
      (A.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback
      (C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback
      (D.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (D.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) := kanComplex_hoPullback _ _
  have hM := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (sA.2 m n).isWeakEquivalence_lift (sD.2 m n).isWeakEquivalence_lift
    (sC.2 m n).isWeakEquivalence_lift h₁ h₂
  rw [← e] at hM
  exact IsWeakEquivalence.of_comp_right
    (@isWeakEquivalence_of_isIso _ _ _ (hoPullback.isIso_interchange _ _ _ _ _ _ _ _)) hM

end HigherCat
