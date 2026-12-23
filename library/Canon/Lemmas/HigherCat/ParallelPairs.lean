import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.HigherCat.PathHom

/-!
# Parallel pairs

For a map `E : C ⟶ B` of simplicial sets, thought of as sending an arrow to its pair of end
points, the simplicial set `parallelPairs E` consists of two points of `C` whose images in
`B` are joined to one and the same point of `B` by paths: a homotopy fibre product of
`E × E` with the diagonal of `B`, so that no composition of paths is needed to form its
points. Two points of one homotopy fibre of `E` give a parallel pair, and so do the values of
a homotopy coherent natural transformation at two vertices with the same faces, the paths
being its edges.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

/-- The simplicial set of parallel pairs for a map `E : C ⟶ B`: its points are two points of
`C`, a point of `B` and a path in `B × B` from the pair of their images to that point taken
twice. It is the homotopy fibre product of `E × E` with the diagonal of `B`. -/
noncomputable def parallelPairs {C B : SSet.{u}} (E : C ⟶ B) : SSet.{u} :=
  hoPullback (E ⊗ₘ E) (lift (𝟙 B) (𝟙 B))

/-- Two points of the homotopy fibre of `E` over one point of `B` form a parallel pair: the
two points of `C`, with their two paths to that point. -/
noncomputable def parallelPairs.ofFibre {C B : SSet.{u}} (E : C ⟶ B) (g : Δ[0] ⟶ B) :
    hoPullback E g ⊗ hoPullback E g ⟶ parallelPairs E :=
  hoPullback.mk
    (lift (fst _ _ ≫ hoPullback.fst E g) (snd _ _ ≫ hoPullback.fst E g))
    (fst _ _ ≫ hoPullback.snd E g ≫ g)
    (pathSpace.pair (fst _ _ ≫ hoPullback.path E g) (snd _ _ ≫ hoPullback.path E g))
    (by
      rw [pathSpace.pair_ev]
      simp only [Category.assoc]
      rw [← hoPullback.condition₀]
      ext : 1 <;> simp)
    (by
      rw [pathSpace.pair_ev]
      simp only [Category.assoc]
      rw [← hoPullback.condition₁]
      have e : snd (hoPullback E g) (hoPullback E g) ≫ hoPullback.snd E g =
          fst (hoPullback E g) (hoPullback E g) ≫ hoPullback.snd E g :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [reassoc_of% e]
      ext : 1 <;> simp)

/-- The two points of the parallel pair of two points of one homotopy fibre are these two
points. -/
theorem parallelPairs.ofFibre_fst {C B : SSet.{u}} (E : C ⟶ B) (g : Δ[0] ⟶ B) :
    parallelPairs.ofFibre E g ≫ hoPullback.fst (E ⊗ₘ E) (lift (𝟙 B) (𝟙 B)) =
      lift (fst _ _ ≫ hoPullback.fst E g) (snd _ _ ≫ hoPullback.fst E g) :=
  hoPullback.mk_fst _ _ _ _ _

/-- On vertices: the two points of the parallel pair of two points `m`, `m₀` of one homotopy
fibre are the points of the total space under `m` and `m₀`. -/
theorem parallelPairs.ofFibre_app_fst {C B : SSet.{u}} (E : C ⟶ B) (g : Δ[0] ⟶ B)
    (m m₀ : (hoPullback E g) _⦋0⦌) :
    (hoPullback.fst (E ⊗ₘ E) (lift (𝟙 B) (𝟙 B))).app (op ⦋0⦌)
        ((parallelPairs.ofFibre E g).app (op ⦋0⦌) (m, m₀)) =
      ((hoPullback.fst E g).app (op ⦋0⦌) m, (hoPullback.fst E g).app (op ⦋0⦌) m₀) :=
  congrArg (fun t : hoPullback E g ⊗ hoPullback E g ⟶ C ⊗ C => t.app (op ⦋0⦌) (m, m₀))
    (parallelPairs.ofFibre_fst E g)

/-- The vertex of a product given by a map from the point is the pair of the vertices of its
two components. -/
theorem yonedaEquiv_lift {A B : SSet.{u}} (a : Δ[0] ⟶ A) (b : Δ[0] ⟶ B) :
    SSet.yonedaEquiv (lift a b) = (SSet.yonedaEquiv a, SSet.yonedaEquiv b) :=
  Prod.ext
    ((SSet.yonedaEquiv_comp (lift a b) (fst A B)).symm.trans
      (congrArg SSet.yonedaEquiv (lift_fst a b)))
    ((SSet.yonedaEquiv_comp (lift a b) (snd A B)).symm.trans
      (congrArg SSet.yonedaEquiv (lift_snd a b)))

variable {D : Type} [SmallCategory D]

/-- The parallel pair of the values of a homotopy coherent natural transformation `φ` from
`F` to `G` at two vertices `x`, `x₀` of `F(d)` with the same images under two arrows
`f₀ f₁ : d ⟶ d'`: the values of `φ` at `x` and `x₀`, the pair of the values of `φ` at the
two images, and the four edges of `φ` for the two arrows and the two vertices. The map `E`
is the map `G(d) ⟶ G(d') × G(d')` of the two arrows. -/
noncomputable def coherentNat.parallelPair {F G : D ⥤ SSet.{u}} (φ : coherentNat F G _⦋0⦌)
    {d d' : D} (f₀ f₁ : d ⟶ d') (E : G.obj d ⟶ G.obj d' ⊗ G.obj d')
    (hE : E = lift (G.map f₀) (G.map f₁)) (x x₀ : F.obj d _⦋0⦌)
    (h₀ : (F.map f₀).app _ x₀ = (F.map f₀).app _ x)
    (h₁ : (F.map f₁).app _ x₀ = (F.map f₁).app _ x) : (parallelPairs E) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk
    (lift (φ.1.evalAt d x) (φ.1.evalAt d x₀))
    (lift (φ.1.evalAt d' ((F.map f₀).app _ x)) (φ.1.evalAt d' ((F.map f₁).app _ x)))
    (pathSpace.pair
      (pathSpace.pair (pathSpace.ofHom (coherentNat.edge φ f₀ x))
        (pathSpace.ofHom (coherentNat.edge φ f₁ x)))
      (pathSpace.pair (pathSpace.ofHom (coherentNat.edge φ f₀ x₀))
        (pathSpace.ofHom (coherentNat.edge φ f₁ x₀))))
    (by
      subst hE
      rw [pathSpace.pair_ev, pathSpace.pair_ev, pathSpace.pair_ev, pathSpace.ofHom_ev,
        pathSpace.ofHom_ev, pathSpace.ofHom_ev, pathSpace.ofHom_ev,
        coherentNat.const_zero_comp_edge, coherentNat.const_zero_comp_edge,
        coherentNat.const_zero_comp_edge, coherentNat.const_zero_comp_edge]
      ext : 1 <;> ext : 1 <;> simp)
    (by
      rw [pathSpace.pair_ev, pathSpace.pair_ev, pathSpace.pair_ev, pathSpace.ofHom_ev,
        pathSpace.ofHom_ev, pathSpace.ofHom_ev, pathSpace.ofHom_ev,
        coherentNat.const_one_comp_edge, coherentNat.const_one_comp_edge,
        coherentNat.const_one_comp_edge, coherentNat.const_one_comp_edge, h₀, h₁]
      ext : 1 <;> simp))

/-- The two points of the parallel pair of the values of `φ` at `x` and `x₀` are the value of
`φ` at `x` and the value of `φ` at `x₀`. -/
theorem coherentNat.parallelPair_fst {F G : D ⥤ SSet.{u}} (φ : coherentNat F G _⦋0⦌)
    {d d' : D} (f₀ f₁ : d ⟶ d') (E : G.obj d ⟶ G.obj d' ⊗ G.obj d')
    (hE : E = lift (G.map f₀) (G.map f₁)) (x x₀ : F.obj d _⦋0⦌)
    (h₀ : (F.map f₀).app _ x₀ = (F.map f₀).app _ x)
    (h₁ : (F.map f₁).app _ x₀ = (F.map f₁).app _ x) :
    (hoPullback.fst (E ⊗ₘ E) (lift (𝟙 _) (𝟙 _))).app (op ⦋0⦌)
        (coherentNat.parallelPair φ f₀ f₁ E hE x x₀ h₀ h₁) =
      ((coherentNat.evalAt d x).app (op ⦋0⦌) φ, (coherentNat.evalAt d x₀).app (op ⦋0⦌) φ) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (yonedaEquiv_lift _ _))

/-- The base point of the parallel pair of the values of `φ` at `x` and `x₀` is the pair of
the values of `φ` at the images of `x` under the two arrows. -/
theorem coherentNat.parallelPair_snd {F G : D ⥤ SSet.{u}} (φ : coherentNat F G _⦋0⦌)
    {d d' : D} (f₀ f₁ : d ⟶ d') (E : G.obj d ⟶ G.obj d' ⊗ G.obj d')
    (hE : E = lift (G.map f₀) (G.map f₁)) (x x₀ : F.obj d _⦋0⦌)
    (h₀ : (F.map f₀).app _ x₀ = (F.map f₀).app _ x)
    (h₁ : (F.map f₁).app _ x₀ = (F.map f₁).app _ x) :
    (hoPullback.snd (E ⊗ₘ E) (lift (𝟙 _) (𝟙 _))).app (op ⦋0⦌)
        (coherentNat.parallelPair φ f₀ f₁ E hE x x₀ h₀ h₁) =
      ((coherentNat.evalAt d' ((F.map f₀).app _ x)).app (op ⦋0⦌) φ,
        (coherentNat.evalAt d' ((F.map f₁).app _ x)).app (op ⦋0⦌) φ) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _)).trans (yonedaEquiv_lift _ _))

end HigherCat
