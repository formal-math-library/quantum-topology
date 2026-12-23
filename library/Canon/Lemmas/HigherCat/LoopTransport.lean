import Canon.HigherCat.DwyerKan
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.FusionFieldTheory.ClosedValue.Homotopy
import Canon.Lemmas.HigherCat.ClosedCellsSource
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.Lemmas.HigherCat.LoopingBaseChange
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.PiComponents

/-!
# Transport of iterated loops along paths of base objects

For a multisimplicial space `X` with Kan levels a path `γ` of objects from `x` to `x'` gives a
correspondence of the path components of the `k`-fold loopings at `x` and at `x'`: the loopings
of the levelwise path space at `γ` map to both by weak equivalences. This file proves that the
correspondence depends only on the homotopy class of `γ` with fixed ends, that it is natural, and
that it is independent of `γ` altogether at the unit of a symmetric monoidal object: there a loop
of base objects acts trivially, as the product of a loop of objects and a loop of cells shows.

## Main definitions and results

* `HigherCat.NUpleSimplicialSpace.IsTransport k ℓ ℓ'`: some path carries `ℓ` to `ℓ'`.
* `HigherCat.NUpleSimplicialSpace.IsSimpleAt k X x`: loops at `x` carry each class to itself.
* `HigherCat.NUpleSimplicialSpace.IsSimpleAt.transport_left_unique`,
  `HigherCat.NUpleSimplicialSpace.IsSimpleAt.transport_right_unique`: at a simple base the
  transport does not depend on the path.
* `HigherCat.IsSymmetricMonoidal.isSimpleAt_gammaBase`: the unit is simple.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

/-! ### Paths with fixed ends -/

/-- The paths in `K` from `a` to `b`, as the homotopy fibre product of the two points. -/
noncomputable def pathsBetween (K : SSet.{u}) (a b : K _⦋0⦌) : SSet.{u} :=
  hoPullback (SSet.const a : Δ[0] ⟶ K) (SSet.const b : Δ[0] ⟶ K)

section Paths

variable {K K' : SSet.{u}}

/-- The path of a vertex of the space of paths from `a` to `b`. -/
noncomputable def pathsBetween.path {a b : K _⦋0⦌} (v : (pathsBetween K a b) _⦋0⦌) :
    (pathSpace K) _⦋0⦌ :=
  (hoPullback.path (SSet.const a : Δ[0] ⟶ K) (SSet.const b : Δ[0] ⟶ K)).app (op ⦋0⦌) v

/-- The path of a vertex starts at `a`. -/
theorem pathsBetween.path_zero {a b : K _⦋0⦌} (v : (pathsBetween K a b) _⦋0⦌) :
    (pathSpace.ev K 0).app (op ⦋0⦌) (pathsBetween.path v) = a :=
  (congrArg (fun t => t.app (op ⦋0⦌) v)
    (hoPullback.condition₀ (SSet.const a : Δ[0] ⟶ K) (SSet.const b))).symm.trans
    (const_app_vertex a _)

/-- The path of a vertex ends at `b`. -/
theorem pathsBetween.path_one {a b : K _⦋0⦌} (v : (pathsBetween K a b) _⦋0⦌) :
    (pathSpace.ev K 1).app (op ⦋0⦌) (pathsBetween.path v) = b :=
  (congrArg (fun t => t.app (op ⦋0⦌) v)
    (hoPullback.condition₁ (SSet.const a : Δ[0] ⟶ K) (SSet.const b))).symm.trans
    (const_app_vertex b _)

/-- A path from `a` to `b`, as a vertex of the space of such paths. -/
noncomputable def pathsBetween.mk {a b : K _⦋0⦌} (γ : (pathSpace K) _⦋0⦌)
    (h₀ : (pathSpace.ev K 0).app (op ⦋0⦌) γ = a) (h₁ : (pathSpace.ev K 1).app (op ⦋0⦌) γ = b) :
    (pathsBetween K a b) _⦋0⦌ :=
  (hoPullback.mk (f := (SSet.const a : Δ[0] ⟶ K)) (g := (SSet.const b : Δ[0] ⟶ K)) (𝟙 Δ[0]) (𝟙 Δ[0])
    (SSet.const γ) (by rw [Category.id_comp, SSet.const_comp, h₀])
    (by rw [Category.id_comp, SSet.const_comp, h₁])).app (op ⦋0⦌) pointVertex

/-- The path of the vertex of `γ` is `γ`. -/
theorem pathsBetween.path_mk {a b : K _⦋0⦌} (γ : (pathSpace K) _⦋0⦌)
    (h₀ : (pathSpace.ev K 0).app (op ⦋0⦌) γ = a) (h₁ : (pathSpace.ev K 1).app (op ⦋0⦌) γ = b) :
    pathsBetween.path (pathsBetween.mk γ h₀ h₁) = γ :=
  (congrArg (fun t => t.app (op ⦋0⦌) pointVertex)
    (hoPullback.mk_path (f := (SSet.const a : Δ[0] ⟶ K)) (g := (SSet.const b : Δ[0] ⟶ K))
      (𝟙 Δ[0]) (𝟙 Δ[0]) (SSet.const γ) _ _)).trans (const_app_vertex γ _)

/-- A vertex of the space of paths from `a` to `b` is determined by its path. -/
theorem pathsBetween.ext {a b : K _⦋0⦌} {v w : (pathsBetween K a b) _⦋0⦌}
    (h : pathsBetween.path v = pathsBetween.path w) : v = w := by
  apply (SSet.yonedaEquiv (X := pathsBetween K a b)).symm.injective
  exact hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((yonedaEquiv_symm_comp v _).trans ((congrArg SSet.yonedaEquiv.symm h).trans
      (yonedaEquiv_symm_comp w _).symm))

/-- The paths from `a` to `b` go to the paths between their images. -/
noncomputable def pathsBetween.map (f : K ⟶ K') {a b : K _⦋0⦌} {a' b' : K' _⦋0⦌}
    (ha : f.app (op ⦋0⦌) a = a') (hb : f.app (op ⦋0⦌) b = b') :
    pathsBetween K a b ⟶ pathsBetween K' a' b' :=
  hoPullback.map (𝟙 Δ[0]) (𝟙 Δ[0]) f
    (by rw [Category.id_comp, SSet.const_comp, ha])
    (by rw [Category.id_comp, SSet.const_comp, hb])

/-- The path of an image is the image of the path. -/
theorem pathsBetween.path_map (f : K ⟶ K') {a b : K _⦋0⦌} {a' b' : K' _⦋0⦌}
    (ha : f.app (op ⦋0⦌) a = a') (hb : f.app (op ⦋0⦌) b = b')
    (v : (pathsBetween K a b) _⦋0⦌) :
    pathsBetween.path ((pathsBetween.map f ha hb).app (op ⦋0⦌) v) =
      ((ihom Δ[1]).map f).app (op ⦋0⦌) (pathsBetween.path v) :=
  congrArg (fun t => t.app (op ⦋0⦌) v)
    (hoPullback.map_path (f := (SSet.const a : Δ[0] ⟶ K)) (g := (SSet.const b : Δ[0] ⟶ K))
      (f' := (SSet.const a' : Δ[0] ⟶ K')) (g' := (SSet.const b' : Δ[0] ⟶ K')) (𝟙 Δ[0]) (𝟙 Δ[0]) f
      _ _)

/-- A weak equivalence of Kan complexes is bijective on homotopy classes of paths between two
points. -/
theorem pathsBetween.bijective_mapπ₀_map [SSet.KanComplex K] [SSet.KanComplex K'] {f : K ⟶ K'}
    (hf : IsWeakEquivalence f) {a b : K _⦋0⦌} {a' b' : K' _⦋0⦌}
    (ha : f.app (op ⦋0⦌) a = a') (hb : f.app (op ⦋0⦌) b = b') :
    Function.Bijective (SSet.mapπ₀ (pathsBetween.map f ha hb)) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hf _ _).bijective_mapπ₀

/-- The path along a constant edge is the constant path. -/
theorem pathSpace.ofHom_const (a : K _⦋0⦌) :
    pathSpace.ofHom (SSet.const a : Δ[1] ⟶ K) = SSet.const a ≫ pathSpace.const K := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.ofHom, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    pathSpace.const, MonoidalClosed.uncurry_curry]
  simp [SSet.comp_const]

/-- Two homotopic paths with fixed ends are two opposite sides of a square whose other sides are
constant. -/
theorem pathsBetween.exists_square [SSet.KanComplex K] {a b : K _⦋0⦌}
    {v v' : (pathsBetween K a b) _⦋0⦌} (h : SSet.π₀.mk v = SSet.π₀.mk v') :
    ∃ S : (pathSpace (pathSpace K)) _⦋0⦌,
      (pathSpace.ev (pathSpace K) 0).app (op ⦋0⦌) S = pathsBetween.path v ∧
      (pathSpace.ev (pathSpace K) 1).app (op ⦋0⦌) S = pathsBetween.path v' ∧
      ((ihom Δ[1]).map (pathSpace.ev K 0)).app (op ⦋0⦌) S =
        (pathSpace.const K).app (op ⦋0⦌) a ∧
      ((ihom Δ[1]).map (pathSpace.ev K 1)).app (op ⦋0⦌) S =
        (pathSpace.const K).app (op ⦋0⦌) b := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (pathsBetween K a b) := kanComplex_hoPullback _ _
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  let φ : Δ[1] ⟶ pathsBetween K a b := SSet.yonedaEquiv.symm e.edge
  let π : pathsBetween K a b ⟶ pathSpace K :=
    hoPullback.path (SSet.const a : Δ[0] ⟶ K) (SSet.const b : Δ[0] ⟶ K)
  have h₁ : SSet.stdSimplex.δ 1 ≫ φ = SSet.const v := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
  have h₀ : SSet.stdSimplex.δ 0 ≫ φ = SSet.const v' := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero]
  refine ⟨(pathSpace.ofHom (φ ≫ π)).app (op ⦋0⦌) pointVertex, ?_, ?_, ?_, ?_⟩
  · have key : pathSpace.ofHom (φ ≫ π) ≫ pathSpace.ev (pathSpace K) 0 = SSet.const v ≫ π := by
      rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_one_eq_const, ← Category.assoc, h₁]
    exact (congrArg (fun t => t.app (op ⦋0⦌) pointVertex) key).trans
      (congrArg (π.app (op ⦋0⦌)) (const_app_vertex v _))
  · have key : pathSpace.ofHom (φ ≫ π) ≫ pathSpace.ev (pathSpace K) 1 = SSet.const v' ≫ π := by
      rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_zero_eq_const, ← Category.assoc, h₀]
    exact (congrArg (fun t => t.app (op ⦋0⦌) pointVertex) key).trans
      (congrArg (π.app (op ⦋0⦌)) (const_app_vertex v' _))
  · have key : pathSpace.ofHom (φ ≫ π) ≫ (ihom Δ[1]).map (pathSpace.ev K 0) =
        SSet.const a ≫ pathSpace.const K := by
      have hc := hoPullback.condition₀ (SSet.const a : Δ[0] ⟶ K) (SSet.const b : Δ[0] ⟶ K)
      rw [pathSpace.ofHom_map, Category.assoc,
        show π ≫ pathSpace.ev K 0 = SSet.const a from hc.symm.trans (SSet.comp_const _ _),
        SSet.comp_const]
      exact pathSpace.ofHom_const a
    exact (congrArg (fun t => t.app (op ⦋0⦌) pointVertex) key).trans
      (congrArg ((pathSpace.const K).app (op ⦋0⦌)) (const_app_vertex a _))
  · have key : pathSpace.ofHom (φ ≫ π) ≫ (ihom Δ[1]).map (pathSpace.ev K 1) =
        SSet.const b ≫ pathSpace.const K := by
      have hc := hoPullback.condition₁ (SSet.const a : Δ[0] ⟶ K) (SSet.const b : Δ[0] ⟶ K)
      rw [pathSpace.ofHom_map, Category.assoc,
        show π ≫ pathSpace.ev K 1 = SSet.const b from hc.symm.trans (SSet.comp_const _ _),
        SSet.comp_const]
      exact pathSpace.ofHom_const b
    exact (congrArg (fun t => t.app (op ⦋0⦌) pointVertex) key).trans
      (congrArg ((pathSpace.const K).app (op ⦋0⦌)) (const_app_vertex b _))

/-- In a Kan complex whose point `a` is a weak equivalence from the point, all loops at `a` are
homotopic with fixed ends. -/
theorem pathsBetween.π₀_mk_eq_of_contractible [SSet.KanComplex K] {a : K _⦋0⦌}
    (ha : IsWeakEquivalence (SSet.const a : Δ[0] ⟶ K))
    (v v' : (pathsBetween K a a) _⦋0⦌) : SSet.π₀.mk v = SSet.π₀.mk v' := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hp : ∀ φ ψ : (Δ[0] : SSet.{u}) ⟶ pathSpace (Δ[0] : SSet.{u}), φ = ψ := fun φ ψ =>
    MonoidalClosed.uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hz : (SSet.const a : Δ[0] ⟶ K).app (op ⦋0⦌) pointVertex = a := const_app_vertex a _
  have hb := pathsBetween.bijective_mapπ₀_map ha hz hz
  obtain ⟨c, hc⟩ := hb.2 (SSet.π₀.mk v)
  obtain ⟨c', hc'⟩ := hb.2 (SSet.π₀.mk v')
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨c', rfl⟩ := SSet.π₀.mk_surjective c'
  have : c = c' := by
    apply (SSet.yonedaEquiv (X := pathsBetween _ _ _)).symm.injective
    exact hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (hp _ _)
  exact hc.symm.trans ((congrArg _ (congrArg SSet.π₀.mk this)).trans hc')

end Paths

namespace NUpleSimplicialSpace

/-- Some path of objects from `x` to `x'` carries the `k`-fold loop `ℓ` at `x` to the loop `ℓ'`
at `x'`: a loop of levelwise paths at that path has ends equivalent to `ℓ` and to `ℓ'`. -/
def IsTransport (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)} {x x' : X.Obj}
    (ℓ : (iteratedLooping k X x).Obj) (ℓ' : (iteratedLooping k X x').Obj) : Prop :=
  ∃ (γ : (pathUple X).Obj) (h₀ : objMap (pathUple.ev X 0) γ = x)
    (h₁ : objMap (pathUple.ev X 1) γ = x') (L : (iteratedLooping k (pathUple X) γ).Obj),
    IsEquivalentObj (iteratedLooping k X x)
        (objMap (iteratedLoopingMap k (pathUple.ev X 0) h₀) L) ℓ ∧
      IsEquivalentObj (iteratedLooping k X x')
        (objMap (iteratedLoopingMap k (pathUple.ev X 1) h₁) L) ℓ'

/-! ### Classes of loops -/

section Classes

variable {k : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (0 + k)}

/-- The path components of the `k`-fold looping. -/
abbrev LoopClass (k : ℕ) (X : NUpleSimplicialSpace.{u} (0 + k)) (x : X.Obj) : Type u :=
  SSet.π₀ ((iteratedLooping k X x).obj (op (zeroIndex 0)))

/-- The map of classes of loops. -/
noncomputable def loopClassMap (f : X ⟶ Y) {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) :
    LoopClass k X x → LoopClass k Y y :=
  SSet.mapπ₀ ((iteratedLoopingMap k f h).app (op (zeroIndex 0)))

/-- The map of classes on a loop. -/
theorem loopClassMap_mk (f : X ⟶ Y) {x : X.Obj} {y : Y.Obj} (h : objMap f x = y)
    (ℓ : (iteratedLooping k X x).Obj) :
    loopClassMap f h (SSet.π₀.mk ℓ) = SSet.π₀.mk (objMap (iteratedLoopingMap k f h) ℓ) :=
  SSet.mapπ₀_mk _ _

/-- The maps of classes compose. -/
theorem loopClassMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) {x : X.Obj} {y : Y.Obj} {z : Z.Obj}
    (hf : objMap f x = y) (hg : objMap g y = z) (hfg : objMap (f ≫ g) x = z)
    (a : LoopClass k X x) :
    loopClassMap (f ≫ g) hfg a = loopClassMap g hg (loopClassMap f hf a) := by
  change SSet.mapπ₀ _ a = SSet.mapπ₀ _ (SSet.mapπ₀ _ a)
  rw [iteratedLoopingMap_comp k f g hf hg hfg, NatTrans.comp_app, SSet.mapπ₀_comp_apply]

/-- The map of classes depends only on the map. -/
theorem loopClassMap_congr {f g : X ⟶ Y} (hfg : f = g) {x : X.Obj} {y : Y.Obj}
    (hf : objMap f x = y) (hg : objMap g x = y) (a : LoopClass k X x) :
    loopClassMap f hf a = loopClassMap g hg a := by
  subst hfg
  rfl

/-- The identity fixes every class. -/
theorem loopClassMap_id {x : X.Obj} (h : objMap (𝟙 X) x = x) (a : LoopClass k X x) :
    loopClassMap (𝟙 X) h a = a := by
  change SSet.mapπ₀ _ a = a
  rw [iteratedLoopingMap_id k X x h, NatTrans.id_app, SSet.mapπ₀_id_apply]

/-- A levelwise weak equivalence is bijective on classes of loops. -/
theorem bijective_loopClassMap {f : X ⟶ Y} (kX : ∀ M, SSet.KanComplex (X.obj M))
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) (hf : ∀ M, IsWeakEquivalence (f.app M)) {x : X.Obj}
    {y : Y.Obj} (h : objMap f x = y) : Function.Bijective (loopClassMap (k := k) f h) :=
  (isWeakEquivalence_iteratedLoopingMap_app k f h kX kY hf (op (zeroIndex 0))).bijective_mapπ₀

/-- The path `γ` from `x` to `x'` carries the class `a` to the class `a'`. -/
def TransportsAlong (γ : (pathUple X).Obj) {x x' : X.Obj}
    (h₀ : objMap (pathUple.ev X 0) γ = x) (h₁ : objMap (pathUple.ev X 1) γ = x')
    (a : LoopClass k X x) (a' : LoopClass k X x') : Prop :=
  ∃ l : LoopClass k (pathUple X) γ,
    loopClassMap (pathUple.ev X 0) h₀ l = a ∧ loopClassMap (pathUple.ev X 1) h₁ l = a'

/-- Transport of loops in terms of classes. -/
theorem isTransport_iff {x x' : X.Obj} (ℓ : (iteratedLooping k X x).Obj)
    (ℓ' : (iteratedLooping k X x').Obj) :
    IsTransport k ℓ ℓ' ↔
      ∃ (γ : (pathUple X).Obj) (h₀ : objMap (pathUple.ev X 0) γ = x)
        (h₁ : objMap (pathUple.ev X 1) γ = x'),
        TransportsAlong γ h₀ h₁ (SSet.π₀.mk ℓ) (SSet.π₀.mk ℓ') := by
  constructor
  · rintro ⟨γ, h₀, h₁, L, e₀, e₁⟩
    exact ⟨γ, h₀, h₁, SSet.π₀.mk L, (loopClassMap_mk _ h₀ L).trans e₀,
      (loopClassMap_mk _ h₁ L).trans e₁⟩
  · rintro ⟨γ, h₀, h₁, l, e₀, e₁⟩
    obtain ⟨L, rfl⟩ := SSet.π₀.mk_surjective l
    exact ⟨γ, h₀, h₁, L, (loopClassMap_mk _ h₀ L).symm.trans e₀,
      (loopClassMap_mk _ h₁ L).symm.trans e₁⟩

variable {x x' : X.Obj} {γ : (pathUple X).Obj} {h₀ : objMap (pathUple.ev X 0) γ = x}
  {h₁ : objMap (pathUple.ev X 1) γ = x'}

/-- The transport depends only on the path. -/
theorem TransportsAlong.congr {γ' : (pathUple X).Obj} (h : γ = γ')
    {h₀' : objMap (pathUple.ev X 0) γ' = x} {h₁' : objMap (pathUple.ev X 1) γ' = x'}
    {a : LoopClass k X x} {a' : LoopClass k X x'} (t : TransportsAlong γ h₀ h₁ a a') :
    TransportsAlong γ' h₀' h₁' a a' := by
  subst h
  exact t

/-- Every class is carried to some class. -/
theorem TransportsAlong.exists_right (kX : ∀ M, SSet.KanComplex (X.obj M))
    (a : LoopClass k X x) : ∃ a', TransportsAlong γ h₀ h₁ a a' := by
  obtain ⟨l, hl⟩ := (bijective_loopClassMap (kanComplex_pathUple kX) kX
    ((fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 0)) h₀).2 a
  exact ⟨_, l, hl, rfl⟩

/-- Every class is the image of some class. -/
theorem TransportsAlong.exists_left (kX : ∀ M, SSet.KanComplex (X.obj M))
    (a' : LoopClass k X x') : ∃ a, TransportsAlong γ h₀ h₁ a a' := by
  obtain ⟨l, hl⟩ := (bijective_loopClassMap (kanComplex_pathUple kX) kX
    ((fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 1)) h₁).2 a'
  exact ⟨_, l, rfl, hl⟩

/-- A path carries a class to one class only. -/
theorem TransportsAlong.right_unique (kX : ∀ M, SSet.KanComplex (X.obj M))
    {a : LoopClass k X x} {a' b' : LoopClass k X x'} (t : TransportsAlong γ h₀ h₁ a a')
    (t' : TransportsAlong γ h₀ h₁ a b') : a' = b' := by
  obtain ⟨l, hl, rfl⟩ := t
  obtain ⟨l', hl', rfl⟩ := t'
  rw [(bijective_loopClassMap (kanComplex_pathUple kX) kX
    ((fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 0)) h₀).1 (hl.trans hl'.symm)]

/-- A path carries one class only to a given class. -/
theorem TransportsAlong.left_unique (kX : ∀ M, SSet.KanComplex (X.obj M))
    {a b : LoopClass k X x} {a' : LoopClass k X x'} (t : TransportsAlong γ h₀ h₁ a a')
    (t' : TransportsAlong γ h₀ h₁ b a') : a = b := by
  obtain ⟨l, rfl, hl⟩ := t
  obtain ⟨l', rfl, hl'⟩ := t'
  rw [(bijective_loopClassMap (kanComplex_pathUple kX) kX
    ((fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 1)) h₁).1 (hl.trans hl'.symm)]

/-- A constant path carries every class to itself. -/
theorem TransportsAlong.of_const (x : X.Obj) (a : LoopClass k X x)
    (h₀ : objMap (pathUple.ev X 0) (objMap (pathUple.const X) x) = x)
    (h₁ : objMap (pathUple.ev X 1) (objMap (pathUple.const X) x) = x) :
    TransportsAlong (objMap (pathUple.const X) x) h₀ h₁ a a := by
  refine ⟨loopClassMap (pathUple.const X) rfl a, ?_, ?_⟩
  · exact (loopClassMap_comp (pathUple.const X) (pathUple.ev X 0) rfl h₀ h₀ a).symm.trans
      ((loopClassMap_congr (pathUple.const_ev X 0) h₀ rfl a).trans (loopClassMap_id rfl a))
  · exact (loopClassMap_comp (pathUple.const X) (pathUple.ev X 1) rfl h₁ h₁ a).symm.trans
      ((loopClassMap_congr (pathUple.const_ev X 1) h₁ rfl a).trans (loopClassMap_id rfl a))

/-- The evaluation of the image of a path is the image of its evaluation. -/
theorem objMap_ev_map (f : X ⟶ Y) (γ : (pathUple X).Obj) (i : Fin 2) {z : X.Obj}
    (h : objMap (pathUple.ev X i) γ = z) :
    objMap (pathUple.ev Y i) (objMap (pathUple.map f) γ) = objMap f z :=
  (congrArg (fun t => objMap t γ) (pathUple.map_ev f i)).trans (congrArg (objMap f) h)

/-- Transport is natural. -/
theorem TransportsAlong.map (f : X ⟶ Y) {y y' : Y.Obj} (hy : objMap f x = y)
    (hy' : objMap f x' = y') {a : LoopClass k X x} {a' : LoopClass k X x'}
    (t : TransportsAlong γ h₀ h₁ a a') :
    TransportsAlong (objMap (pathUple.map f) γ) ((objMap_ev_map f γ 0 h₀).trans hy)
      ((objMap_ev_map f γ 1 h₁).trans hy') (loopClassMap f hy a) (loopClassMap f hy' a') := by
  obtain ⟨l, rfl, rfl⟩ := t
  refine ⟨loopClassMap (pathUple.map f) rfl l, ?_, ?_⟩
  · exact (loopClassMap_comp (pathUple.map f) (pathUple.ev Y 0) rfl _
        ((objMap_ev_map f γ 0 h₀).trans hy) l).symm.trans
      ((loopClassMap_congr (pathUple.map_ev f 0) _
        ((congrArg (objMap f) h₀).trans hy) l).trans
          (loopClassMap_comp (pathUple.ev X 0) f h₀ hy _ l))
  · exact (loopClassMap_comp (pathUple.map f) (pathUple.ev Y 1) rfl _
        ((objMap_ev_map f γ 1 h₁).trans hy') l).symm.trans
      ((loopClassMap_congr (pathUple.map_ev f 1) _
        ((congrArg (objMap f) h₁).trans hy') l).trans
          (loopClassMap_comp (pathUple.ev X 1) f h₁ hy' _ l))

/-- The two ways around a square of objects carry a class to one class. -/
theorem TransportsAlong.exists_of_square (kX : ∀ M, SSet.KanComplex (X.obj M))
    (S : (pathUple (pathUple X)).Obj) {γ₀ γ₁ β₀ β₁ : (pathUple X).Obj}
    (e₀ : objMap (pathUple.ev (pathUple X) 0) S = γ₀)
    (e₁ : objMap (pathUple.ev (pathUple X) 1) S = γ₁)
    (f₀ : objMap (pathUple.map (pathUple.ev X 0)) S = β₀)
    (f₁ : objMap (pathUple.map (pathUple.ev X 1)) S = β₁) {p q r s : X.Obj}
    (hp : objMap (pathUple.ev X 0) γ₀ = p) (hq : objMap (pathUple.ev X 1) γ₀ = q)
    (hr : objMap (pathUple.ev X 0) γ₁ = r) (hs : objMap (pathUple.ev X 1) γ₁ = s)
    (hp' : objMap (pathUple.ev X 0) β₀ = p) (hr' : objMap (pathUple.ev X 1) β₀ = r)
    (hq' : objMap (pathUple.ev X 0) β₁ = q) (hs' : objMap (pathUple.ev X 1) β₁ = s)
    {a : LoopClass k X p} {c : LoopClass k X q} (t : TransportsAlong γ₀ hp hq a c) :
    ∃ b d, TransportsAlong β₀ hp' hr' a b ∧ TransportsAlong γ₁ hr hs b d ∧
      TransportsAlong β₁ hq' hs' c d := by
  obtain ⟨l, rfl, rfl⟩ := t
  obtain ⟨l', hl'⟩ := TransportsAlong.exists_right (h₀ := e₀) (h₁ := e₁)
    (kanComplex_pathUple kX) l
  exact ⟨_, _, (hl'.map (pathUple.ev X 0) hp hr).congr f₀, ⟨l', rfl, rfl⟩,
    (hl'.map (pathUple.ev X 1) hq hs).congr f₁⟩

/-- Homotopic paths with fixed ends carry classes in the same way. -/
theorem TransportsAlong.of_homotopic (kX : ∀ M, SSet.KanComplex (X.obj M))
    {γ' : (pathUple X).Obj} {h₀' : objMap (pathUple.ev X 0) γ' = x}
    {h₁' : objMap (pathUple.ev X 1) γ' = x'}
    (h : SSet.π₀.mk (pathsBetween.mk γ h₀ h₁) = SSet.π₀.mk (pathsBetween.mk γ' h₀' h₁'))
    {a : LoopClass k X x} {a' : LoopClass k X x'} (t : TransportsAlong γ h₀ h₁ a a') :
    TransportsAlong γ' h₀' h₁' a a' := by
  have := kX (op (zeroIndex (0 + k)))
  obtain ⟨S, e₀, e₁, f₀, f₁⟩ := pathsBetween.exists_square h
  have c₀ : ∀ i, objMap (pathUple.ev X i) (objMap (pathUple.const X) x) = x := fun i =>
    congrArg (fun t => objMap t x) (pathUple.const_ev X i)
  have c₁ : ∀ i, objMap (pathUple.ev X i) (objMap (pathUple.const X) x') = x' := fun i =>
    congrArg (fun t => objMap t x') (pathUple.const_ev X i)
  obtain ⟨b, d, tb, td, tc⟩ := TransportsAlong.exists_of_square kX S (γ₀ := γ) (γ₁ := γ')
    (β₀ := objMap (pathUple.const X) x) (β₁ := objMap (pathUple.const X) x')
    (e₀.trans (pathsBetween.path_mk γ h₀ h₁)) (e₁.trans (pathsBetween.path_mk γ' h₀' h₁'))
    f₀ f₁ h₀ h₁ h₀' h₁' (c₀ 0) (c₀ 1) (c₁ 0) (c₁ 1) t
  obtain rfl := tb.right_unique kX (TransportsAlong.of_const x a (c₀ 0) (c₀ 1))
  obtain rfl := tc.right_unique kX (TransportsAlong.of_const x' a' (c₁ 0) (c₁ 1))
  exact td

/-- A loop of objects that is homotopic to the constant loop with fixed ends fixes all classes. -/
theorem TransportsAlong.eq_of_homotopic_const (kX : ∀ M, SSet.KanComplex (X.obj M)) {x : X.Obj}
    {γ : (pathUple X).Obj} {h₀ : objMap (pathUple.ev X 0) γ = x}
    {h₁ : objMap (pathUple.ev X 1) γ = x}
    (c₀ : objMap (pathUple.ev X 0) (objMap (pathUple.const X) x) = x)
    (c₁ : objMap (pathUple.ev X 1) (objMap (pathUple.const X) x) = x)
    (h : SSet.π₀.mk (pathsBetween.mk γ h₀ h₁) =
      SSet.π₀.mk (pathsBetween.mk (objMap (pathUple.const X) x) c₀ c₁))
    {a a' : LoopClass k X x} (t : TransportsAlong γ h₀ h₁ a a') : a = a' :=
  (TransportsAlong.of_const x a c₀ c₁).right_unique kX (t.of_homotopic kX h)

end Classes

/-! ### Simple base objects -/

section Simple

variable {k : ℕ} {X Y : NUpleSimplicialSpace.{u} (0 + k)}

/-- Every loop of objects at `x` carries every class of `k`-fold loops at `x` to itself. -/
def IsSimpleAt (k : ℕ) (X : NUpleSimplicialSpace.{u} (0 + k)) (x : X.Obj) : Prop :=
  ∀ (γ : (pathUple X).Obj) (h₀ : objMap (pathUple.ev X 0) γ = x)
    (h₁ : objMap (pathUple.ev X 1) γ = x) (a a' : LoopClass k X x),
    TransportsAlong γ h₀ h₁ a a' → a = a'

/-- Simplicity pulls back along maps that are injective on classes. -/
theorem IsSimpleAt.of_map {f : X ⟶ Y} {x : X.Obj} {y : Y.Obj} (h : objMap f x = y)
    (hf : Function.Injective (loopClassMap (k := k) f h)) (hy : IsSimpleAt k Y y) :
    IsSimpleAt k X x :=
  fun _ _ _ _ _ t => hf (hy _ _ _ _ _ (t.map f h h))

/-- Simplicity is carried forward by levelwise weak equivalences. -/
theorem IsSimpleAt.map {f : X ⟶ Y} (kX : ∀ M, SSet.KanComplex (X.obj M))
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) (hf : ∀ M, IsWeakEquivalence (f.app M)) {x : X.Obj}
    {y : Y.Obj} (h : objMap f x = y) (hx : IsSimpleAt k X x) : IsSimpleAt k Y y := by
  intro γ h₀ h₁ a a' t
  have := kX (op (zeroIndex (0 + k)))
  have := kY (op (zeroIndex (0 + k)))
  obtain ⟨v, hv⟩ := (pathsBetween.bijective_mapπ₀_map (hf (op (zeroIndex (0 + k)))) h h).2
    (SSet.π₀.mk (pathsBetween.mk γ h₀ h₁))
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
  rw [SSet.mapπ₀_mk] at hv
  obtain ⟨a₀, rfl⟩ := (bijective_loopClassMap kX kY hf h).2 a
  obtain ⟨a₁, t₁⟩ := TransportsAlong.exists_right (γ := pathsBetween.path v)
    (h₀ := pathsBetween.path_zero v) (h₁ := pathsBetween.path_one v) kX a₀
  obtain rfl := hx _ _ _ _ _ t₁
  let μ : (pathUple Y).Obj := objMap (pathUple.map f) (pathsBetween.path v)
  have hμ₀ : objMap (pathUple.ev Y 0) μ = y :=
    (objMap_ev_map f _ 0 (pathsBetween.path_zero v)).trans h
  have hμ₁ : objMap (pathUple.ev Y 1) μ = y :=
    (objMap_ev_map f _ 1 (pathsBetween.path_one v)).trans h
  have hvμ : (pathsBetween.map (f.app (op (zeroIndex (0 + k)))) h h).app (op ⦋0⦌) v =
      pathsBetween.mk μ hμ₀ hμ₁ := by
    apply pathsBetween.ext
    exact (pathsBetween.path_map _ h h v).trans (pathsBetween.path_mk μ hμ₀ hμ₁).symm
  have t₂ : TransportsAlong μ hμ₀ hμ₁ (loopClassMap f h a₀) (loopClassMap f h a₀) :=
    t₁.map f h h
  exact (t₂.of_homotopic kY ((congrArg SSet.π₀.mk hvμ).symm.trans hv)).right_unique kY t

/-- Classes carried to one class are carried to each other. -/
theorem TransportsAlong.exists_of_right (kX : ∀ M, SSet.KanComplex (X.obj M)) {p r q : X.Obj}
    {γ γ' : (pathUple X).Obj}
    {h₀ : objMap (pathUple.ev X 0) γ = p} {h₁ : objMap (pathUple.ev X 1) γ = q}
    {h₀' : objMap (pathUple.ev X 0) γ' = r} {h₁' : objMap (pathUple.ev X 1) γ' = q}
    {a : LoopClass k X p} {a' : LoopClass k X r} {c : LoopClass k X q}
    (t : TransportsAlong γ h₀ h₁ a c) (t' : TransportsAlong γ' h₀' h₁' a' c) :
    ∃ (β : (pathUple X).Obj) (g₀ : objMap (pathUple.ev X 0) β = p)
      (g₁ : objMap (pathUple.ev X 1) β = r), TransportsAlong β g₀ g₁ a a' := by
  have := kX (op (zeroIndex (0 + k)))
  have := kanComplex_pathUple kX (op (zeroIndex (0 + k)))
  have c₁ : ∀ i, objMap (pathUple.ev X i) (objMap (pathUple.const X) q) = q := fun i =>
    congrArg (fun t => objMap t q) (pathUple.const_ev X i)
  obtain ⟨v, hv⟩ := (pathsBetween.bijective_mapπ₀_map
    ((fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 1) (op (zeroIndex (0 + k)))) h₁ h₁').2
    (SSet.π₀.mk (pathsBetween.mk (objMap (pathUple.const X) q) (c₁ 0) (c₁ 1)))
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
  rw [SSet.mapπ₀_mk] at hv
  let S : (pathUple (pathUple X)).Obj := pathsBetween.path v
  let β₀ := objMap (pathUple.map (pathUple.ev X 0)) S
  let β₁ := objMap (pathUple.map (pathUple.ev X 1)) S
  have hβ₁0 : objMap (pathUple.ev X 0) β₁ = q :=
    (objMap_ev_map (pathUple.ev X 1) S 0 (pathsBetween.path_zero v)).trans h₁
  have hβ₁1 : objMap (pathUple.ev X 1) β₁ = q :=
    (objMap_ev_map (pathUple.ev X 1) S 1 (pathsBetween.path_one v)).trans h₁'
  have hvβ : (pathsBetween.map ((pathUple.ev X 1).app (op (zeroIndex (0 + k)))) h₁ h₁').app
      (op ⦋0⦌) v = pathsBetween.mk β₁ hβ₁0 hβ₁1 := by
    apply pathsBetween.ext
    exact (pathsBetween.path_map _ h₁ h₁' v).trans (pathsBetween.path_mk β₁ hβ₁0 hβ₁1).symm
  obtain ⟨b, d, tb, td, tc⟩ := TransportsAlong.exists_of_square kX S
    (pathsBetween.path_zero v) (pathsBetween.path_one v) (β₀ := β₀) (β₁ := β₁) rfl rfl
    h₀ h₁ h₀' h₁'
    ((objMap_ev_map (pathUple.ev X 0) S 0 (pathsBetween.path_zero v)).trans h₀)
    ((objMap_ev_map (pathUple.ev X 0) S 1 (pathsBetween.path_one v)).trans h₀')
    hβ₁0 hβ₁1 t
  obtain rfl := tc.eq_of_homotopic_const kX (c₁ 0) (c₁ 1)
    ((congrArg SSet.π₀.mk hvβ).symm.trans hv)
  obtain rfl := td.left_unique kX t'
  exact ⟨_, _, _, tb⟩


/-- From a simple base all paths to an object carry classes in the same way. -/
theorem IsSimpleAt.transport_left_unique (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj}
    (hx : IsSimpleAt k X x) {γ γ' : (pathUple X).Obj}
    {h₀ : objMap (pathUple.ev X 0) γ = x} {h₁ : objMap (pathUple.ev X 1) γ = x'}
    {h₀' : objMap (pathUple.ev X 0) γ' = x} {h₁' : objMap (pathUple.ev X 1) γ' = x'}
    {a a' : LoopClass k X x} {c : LoopClass k X x'} (t : TransportsAlong γ h₀ h₁ a c)
    (t' : TransportsAlong γ' h₀' h₁' a' c) : a = a' := by
  obtain ⟨β, g₀, g₁, t''⟩ := t.exists_of_right kX t'
  exact hx β g₀ g₁ _ _ t''

/-- From a simple base every path to an object carries a class to the same class. -/
theorem IsSimpleAt.transport_right_unique (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj}
    (hx : IsSimpleAt k X x) {γ γ' : (pathUple X).Obj}
    {h₀ : objMap (pathUple.ev X 0) γ = x} {h₁ : objMap (pathUple.ev X 1) γ = x'}
    {h₀' : objMap (pathUple.ev X 0) γ' = x} {h₁' : objMap (pathUple.ev X 1) γ' = x'}
    {a : LoopClass k X x} {c c' : LoopClass k X x'} (t : TransportsAlong γ h₀ h₁ a c)
    (t' : TransportsAlong γ' h₀' h₁' a c') : c = c' := by
  obtain ⟨a'', t''⟩ := TransportsAlong.exists_left (γ := γ') (h₀ := h₀') (h₁ := h₁') kX c
  obtain rfl := hx.transport_left_unique kX t t''
  exact t''.right_unique kX t'

/-- The transport relation from a simple base is that of any one path. -/
theorem IsSimpleAt.isTransport_left_unique (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj}
    (hx : IsSimpleAt k X x) {ℓ ℓ' : (iteratedLooping k X x).Obj}
    {c c' : (iteratedLooping k X x').Obj} (t : IsTransport k ℓ c) (t' : IsTransport k ℓ' c')
    (h : SSet.π₀.mk c = SSet.π₀.mk c') : SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' := by
  obtain ⟨γ, h₀, h₁, t⟩ := (isTransport_iff ℓ c).1 t
  obtain ⟨γ', h₀', h₁', t'⟩ := (isTransport_iff ℓ' c').1 t'
  rw [← h] at t'
  exact hx.transport_left_unique kX t t'

/-- From a simple base a loop is carried to one class at each object. -/
theorem IsSimpleAt.isTransport_right_unique (kX : ∀ M, SSet.KanComplex (X.obj M))
    {x x' : X.Obj} (hx : IsSimpleAt k X x) {ℓ ℓ' : (iteratedLooping k X x).Obj}
    {c c' : (iteratedLooping k X x').Obj} (t : IsTransport k ℓ c) (t' : IsTransport k ℓ' c')
    (h : SSet.π₀.mk ℓ = SSet.π₀.mk ℓ') : SSet.π₀.mk c = SSet.π₀.mk c' := by
  obtain ⟨γ, h₀, h₁, t⟩ := (isTransport_iff ℓ c).1 t
  obtain ⟨γ', h₀', h₁', t'⟩ := (isTransport_iff ℓ' c').1 t'
  rw [← h] at t'
  exact hx.transport_right_unique kX t t'

/-- Two objects in one path component are joined by a path. -/
theorem exists_pathUple_of_π₀_mk_eq {N : ℕ} {X : NUpleSimplicialSpace.{u} N}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    ∃ γ : (pathUple X).Obj,
      objMap (pathUple.ev X 0) γ = x ∧ objMap (pathUple.ev X 1) γ = x' := by
  have := kX (op (zeroIndex N))
  obtain ⟨c, e₀, e₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge x x').2 (nonempty_edge_of_π₀_mk_eq _ h)
  exact ⟨c.app (op ⦋0⦌) pointVertex,
    (congrArg (fun φ : Δ[0] ⟶ X.obj (op (zeroIndex N)) => φ.app (op ⦋0⦌) pointVertex)
      e₀).trans (const_app_vertex x _),
    (congrArg (fun φ : Δ[0] ⟶ X.obj (op (zeroIndex N)) => φ.app (op ⦋0⦌) pointVertex)
      e₁).trans (const_app_vertex x' _)⟩

/-- Between two objects in one path component every loop is carried to some loop. -/
theorem exists_isTransport_left (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') (ℓ' : (iteratedLooping k X x').Obj) :
    ∃ ℓ : (iteratedLooping k X x).Obj, IsTransport k ℓ ℓ' := by
  obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_of_π₀_mk_eq kX h
  obtain ⟨a, t⟩ := TransportsAlong.exists_left (h₀ := h₀) (h₁ := h₁) kX (SSet.π₀.mk ℓ')
  obtain ⟨ℓ, rfl⟩ := SSet.π₀.mk_surjective a
  exact ⟨ℓ, (isTransport_iff ℓ ℓ').2 ⟨γ, h₀, h₁, t⟩⟩

/-- A loop is carried to itself. -/
theorem isTransport_refl {x : X.Obj} (ℓ : (iteratedLooping k X x).Obj) : IsTransport k ℓ ℓ :=
  (isTransport_iff ℓ ℓ).2 ⟨objMap (pathUple.const X) x,
    congrArg (fun t => objMap t x) (pathUple.const_ev X 0),
    congrArg (fun t => objMap t x) (pathUple.const_ev X 1), TransportsAlong.of_const x _ _ _⟩

/-- Equal loops at equal objects are carried to each other. -/
theorem isTransport_of_heq {x x' : X.Obj} (hx : x = x') {ℓ : (iteratedLooping k X x).Obj}
    {ℓ' : (iteratedLooping k X x').Obj} (h : HEq ℓ ℓ') : IsTransport k ℓ ℓ' := by
  subst hx
  obtain rfl := eq_of_heq h
  exact isTransport_refl ℓ

/-- Two loops carried to loops of one class are carried to each other. -/
theorem IsTransport.of_right (kX : ∀ M, SSet.KanComplex (X.obj M)) {p r q : X.Obj}
    {ℓ : (iteratedLooping k X p).Obj} {ℓ' : (iteratedLooping k X r).Obj}
    {c : (iteratedLooping k X q).Obj} (t : IsTransport k ℓ c) (t' : IsTransport k ℓ' c) :
    IsTransport k ℓ ℓ' := by
  obtain ⟨γ, h₀, h₁, t⟩ := (isTransport_iff ℓ c).1 t
  obtain ⟨γ', h₀', h₁', t'⟩ := (isTransport_iff ℓ' c).1 t'
  exact (isTransport_iff ℓ ℓ').2 (t.exists_of_right kX t')

/-- Transport is symmetric. -/
theorem IsTransport.symm (kX : ∀ M, SSet.KanComplex (X.obj M)) {p q : X.Obj}
    {ℓ : (iteratedLooping k X p).Obj} {c : (iteratedLooping k X q).Obj} (t : IsTransport k ℓ c) :
    IsTransport k c ℓ :=
  (isTransport_refl c).of_right kX t

/-- Transport is transitive. -/
theorem IsTransport.trans (kX : ∀ M, SSet.KanComplex (X.obj M)) {p q r : X.Obj}
    {ℓ : (iteratedLooping k X p).Obj} {c : (iteratedLooping k X q).Obj}
    {d : (iteratedLooping k X r).Obj} (t : IsTransport k ℓ c) (t' : IsTransport k c d) :
    IsTransport k ℓ d :=
  t.of_right kX (t'.symm kX)

/-- Between two objects in one path component every loop is carried to some loop at the other. -/
theorem exists_isTransport_right (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') (ℓ : (iteratedLooping k X x).Obj) :
    ∃ ℓ' : (iteratedLooping k X x').Obj, IsTransport k ℓ ℓ' := by
  obtain ⟨ℓ', t⟩ := exists_isTransport_left kX h.symm ℓ
  exact ⟨ℓ', t.symm kX⟩

/-- Transport to an object does not depend on the representative of the class there. -/
theorem IsTransport.congr_right {x x' : X.Obj} {ℓ : (iteratedLooping k X x).Obj}
    {c c' : (iteratedLooping k X x').Obj} (t : IsTransport k ℓ c)
    (h : SSet.π₀.mk c = SSet.π₀.mk c') : IsTransport k ℓ c' := by
  obtain ⟨γ, h₀, h₁, t⟩ := (isTransport_iff ℓ c).1 t
  exact (isTransport_iff ℓ c').2 ⟨γ, h₀, h₁, h ▸ t⟩

/-- Transport from an object does not depend on the representative of the class there. -/
theorem IsTransport.congr_left {x x' : X.Obj} {ℓ ℓ₁ : (iteratedLooping k X x).Obj}
    {c : (iteratedLooping k X x').Obj} (t : IsTransport k ℓ c)
    (h : SSet.π₀.mk ℓ = SSet.π₀.mk ℓ₁) : IsTransport k ℓ₁ c := by
  obtain ⟨γ, h₀, h₁, t⟩ := (isTransport_iff ℓ c).1 t
  exact (isTransport_iff ℓ₁ c).2 ⟨γ, h₀, h₁, h ▸ t⟩

/-- The iterated identities of two objects in one path component are carried to each other. -/
theorem isTransport_base (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    IsTransport k (iteratedLooping.base k X x) (iteratedLooping.base k X x') := by
  obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_of_π₀_mk_eq kX h
  exact ⟨γ, h₀, h₁, iteratedLooping.base k (pathUple X) γ,
    congrArg SSet.π₀.mk (objMap_iteratedLoopingMap_base k _ h₀),
    congrArg SSet.π₀.mk (objMap_iteratedLoopingMap_base k _ h₁)⟩

end Simple

/-- Simplicity moves along zigzags of levelwise weak equivalences. -/
theorem IsSimpleAt.zigzag {k : ℕ} {W Y Z : NUpleSimplicialSpace.{u} (0 + k)} {f : W ⟶ Y}
    {g : W ⟶ Z} (kW : ∀ M, SSet.KanComplex (W.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (kZ : ∀ M, SSet.KanComplex (Z.obj M)) (hf : ∀ M, IsWeakEquivalence (f.app M))
    (hg : ∀ M, IsWeakEquivalence (g.app M)) {w : W.Obj} {y : Y.Obj} {z : Z.Obj}
    (hy : objMap f w = y) (hz : objMap g w = z) (h : IsSimpleAt k Y y) : IsSimpleAt k Z z :=
  (h.of_map hy (bijective_loopClassMap kW kY hf hy).1).map kW kZ hg hz

/-- If the identity of `x` is simple in the space of arrows from `x` to itself and a path leads
from `x` to `x'`, the identity of `x'` is simple. -/
theorem IsSimpleAt.idHom_of_path {k : ℕ} {X : NUpleSimplicialSpace.{u} (0 + k + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj} {γ : (pathUple X).Obj}
    (h₀ : objMap (pathUple.ev X 0) γ = x) (h₁ : objMap (pathUple.ev X 1) γ = x')
    (hx : IsSimpleAt k (X.homSpace x x) (X.idHom x)) :
    IsSimpleAt k (X.homSpace x' x') (X.idHom x') :=
  hx.zigzag (fun M => kanComplex_homSpace_obj (kanComplex_pathUple kX) γ γ M)
    (fun M => kanComplex_homSpace_obj kX x x M) (fun M => kanComplex_homSpace_obj kX x' x' M)
    (fun M => isWeakEquivalence_homSpaceMapOfEq_app (pathUple.ev X 0) h₀ h₀
      (kanComplex_pathUple kX) kX (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 0) M)
    (fun M => isWeakEquivalence_homSpaceMapOfEq_app (pathUple.ev X 1) h₁ h₁
      (kanComplex_pathUple kX) kX (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 1) M)
    (objMap_homSpaceMapOfEq_idHom (pathUple.ev X 0) h₀)
    (objMap_homSpaceMapOfEq_idHom (pathUple.ev X 1) h₁)

/-- If the second identity of `x` is simple in the space of arrows from the identity of `x` to
itself and a path leads from `x` to `x'`, the second identity of `x'` is simple. -/
theorem IsSimpleAt.idHom_idHom_of_path {k : ℕ} {X : NUpleSimplicialSpace.{u} (0 + k + 1 + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj} {γ : (pathUple X).Obj}
    (h₀ : objMap (pathUple.ev X 0) γ = x) (h₁ : objMap (pathUple.ev X 1) γ = x')
    (hx : IsSimpleAt k ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x))
      ((X.homSpace x x).idHom (X.idHom x))) :
    IsSimpleAt k ((X.homSpace x' x').homSpace (X.idHom x') (X.idHom x'))
      ((X.homSpace x' x').idHom (X.idHom x')) := by
  have kW := fun M => kanComplex_homSpace_obj (kanComplex_pathUple kX) γ γ M
  have hev : ∀ (i : Fin 2) {y : X.Obj} (h : objMap (pathUple.ev X i) γ = y) (M),
      IsWeakEquivalence ((homSpaceMapOfEq (pathUple.ev X i) h h).app M) := fun i _ h M =>
    isWeakEquivalence_homSpaceMapOfEq_app (pathUple.ev X i) h h (kanComplex_pathUple kX) kX
      (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) i) M
  have kY := fun (y : X.Obj) M => kanComplex_homSpace_obj kX y y M
  exact hx.zigzag (fun M => kanComplex_homSpace_obj kW _ _ M)
    (fun M => kanComplex_homSpace_obj (kY x) _ _ M)
    (fun M => kanComplex_homSpace_obj (kY x') _ _ M)
    (fun M => isWeakEquivalence_homSpaceMapOfEq_app _
      (objMap_homSpaceMapOfEq_idHom (pathUple.ev X 0) h₀)
      (objMap_homSpaceMapOfEq_idHom (pathUple.ev X 0) h₀) kW (kY x) (hev 0 h₀) M)
    (fun M => isWeakEquivalence_homSpaceMapOfEq_app _
      (objMap_homSpaceMapOfEq_idHom (pathUple.ev X 1) h₁)
      (objMap_homSpaceMapOfEq_idHom (pathUple.ev X 1) h₁) kW (kY x') (hev 1 h₁) M)
    (objMap_homSpaceMapOfEq_idHom _ _) (objMap_homSpaceMapOfEq_idHom _ _)

/-- Simplicity of the identity moves within a path component of objects. -/
theorem IsSimpleAt.idHom_of_π₀_mk_eq {k : ℕ} {X : NUpleSimplicialSpace.{u} (0 + k + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk x')
    (hx : IsSimpleAt k (iteratedLooping 1 X x) (iteratedLooping.base 1 X x)) :
    IsSimpleAt k (X.homSpace x' x') (X.idHom x') := by
  obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_of_π₀_mk_eq kX h
  exact IsSimpleAt.idHom_of_path kX h₀ h₁ hx

/-- Simplicity of the second identity moves within a path component of objects. -/
theorem IsSimpleAt.idHom_idHom_of_π₀_mk_eq {k : ℕ}
    {X : NUpleSimplicialSpace.{u} (0 + k + 2)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk x')
    (hx : IsSimpleAt k (iteratedLooping 2 X x) (iteratedLooping.base 2 X x)) :
    IsSimpleAt k ((X.homSpace x' x').homSpace (X.idHom x') (X.idHom x'))
      ((X.homSpace x' x').idHom (X.idHom x')) := by
  obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_of_π₀_mk_eq kX h
  exact IsSimpleAt.idHom_idHom_of_path kX h₀ h₁ hx

end NUpleSimplicialSpace

/-! ### The unit of a symmetric monoidal object -/

open NUpleSimplicialSpace

variable {k : ℕ}

/-- The space of objects of the unit part of a symmetric monoidal object is contractible onto
each of its points. -/
theorem IsSymmetricMonoidal.isWeakEquivalence_const_obj_zero {N : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} N} (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) :
    IsWeakEquivalence (SSet.const e : Δ[0] ⟶ (A.obj (0 : ℕ)).obj (op (zeroIndex N))) := by
  have h := hA.2 0 (op (zeroIndex N))
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from
      (∏ᶜ fun _ : Fin 0 => (A.obj (1 : ℕ)).obj (op (zeroIndex N)))) :=
    ⟨Limits.Pi.lift fun i => i.elim0, Limits.Pi.hom_ext _ _ fun i => i.elim0,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine IsWeakEquivalence.of_comp_right
    (h.comp (isWeakEquivalence_of_isIso (SSet.stdSimplex.isTerminalObj₀.from _))) ?_
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.const e ≫ _) (𝟙 Δ[0])]
  exact isWeakEquivalence_id _

/-- At the image of any object of the unit part of a symmetric monoidal object, loops of objects
act trivially on the classes of iterated loops. -/
theorem IsSymmetricMonoidal.isSimpleAt_gammaBase
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)} (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (e : (A.obj (0 : ℕ)).Obj)
    {b : (A.obj (1 : ℕ)).Obj} (hb : gammaBase A e (1 : ℕ) = b) :
    IsSimpleAt k (A.obj (1 : ℕ)) b := by
  subst hb
  intro γ h₀ h₁ a a' t
  have := kA (0 : ℕ) (op (zeroIndex (0 + k)))
  let z : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) :=
    InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }
  let i₁ : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
    InducedCategory.homMk
      { toFun := fun j : Fin 2 => if j = 0 then (0 : Fin 3) else 1, map_point := rfl }
  let i₂ : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
    InducedCategory.homMk
      { toFun := fun j : Fin 2 => if j = 0 then (0 : Fin 3) else 2, map_point := rfl }
  let m : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
    InducedCategory.homMk
      { toFun := fun j : Fin 3 => if j = 0 then (0 : Fin 2) else 1, map_point := rfl }
  let p : Fin 2 → @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
    fun β => SegalGamma.segalMorphism 2 β
  let u : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) := SegalGamma.unitHom (1 : ℕ)
  have ext2 : ∀ (q : SegalGamma) (f g : @Quiver.Hom SegalGamma _ (1 : ℕ) q),
      f.hom.toFun (1 : Fin 2) = g.hom.toFun (1 : Fin 2) → f = g := fun q f g h => by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    change Fin 2 at j
    fin_cases j
    · exact f.hom.map_point.trans g.hom.map_point.symm
    · exact h
  have e₁₁ : i₁ ≫ p 0 = 𝟙 _ := ext2 _ _ _ rfl
  have e₁₂ : i₁ ≫ p 1 = z ≫ u := ext2 _ _ _ rfl
  have e₂₁ : i₂ ≫ p 0 = z ≫ u := ext2 _ _ _ rfl
  have e₂₂ : i₂ ≫ p 1 = 𝟙 _ := ext2 _ _ _ rfl
  have em₁ : i₁ ≫ m = 𝟙 _ := ext2 _ _ _ rfl
  have em₂ : i₂ ≫ m = 𝟙 _ := ext2 _ _ _ rfl
  let q := gammaBase A e
  have hq : ∀ {l l' : SegalGamma} (f : l ⟶ l'), objMap (A.map f) (q l) = q l' := fun f =>
    objMap_map_gammaBase A e f
  -- composing the maps of classes
  have mapc : ∀ {l l' l'' : SegalGamma} (f : l ⟶ l') (g : l' ⟶ l'') (h : l ⟶ l''),
      f ≫ g = h → ∀ c : LoopClass k (A.obj l) (q l),
        loopClassMap (A.map g) (hq g) (loopClassMap (A.map f) (hq f) c) =
          loopClassMap (A.map h) (hq h) c := by
    intro l l' l'' f g h hfg c
    subst hfg
    have h' : objMap (A.map f ≫ A.map g) (q l) = q l'' := by rw [← A.map_comp]; exact hq _
    exact (loopClassMap_comp (A.map f) (A.map g) (hq f) (hq g) h' c).symm.trans
      (loopClassMap_congr (A.map_comp f g).symm _ _ c)
  have mapid : ∀ (l : SegalGamma) (c : LoopClass k (A.obj l) (q l)),
      loopClassMap (A.map (𝟙 l)) (hq (𝟙 l)) c = c := fun l c =>
    (loopClassMap_congr (A.map_id l) _ rfl c).trans (loopClassMap_id rfl c)
  have pathc : ∀ {l l' l'' : SegalGamma} (f : l ⟶ l') (g : l' ⟶ l'') (h : l ⟶ l''),
      f ≫ g = h → ∀ δ : (pathUple (A.obj l)).Obj,
        objMap (pathUple.map (A.map g)) (objMap (pathUple.map (A.map f)) δ) =
          objMap (pathUple.map (A.map h)) δ := by
    intro l l' l'' f g h hfg δ
    subst hfg
    rw [A.map_comp]
    exact (congrArg (fun φ => objMap φ δ) (Functor.whiskerRight_comp (A.map f) (A.map g) _)).symm
  have pathid : ∀ (l : SegalGamma) (δ : (pathUple (A.obj l)).Obj),
      objMap (pathUple.map (A.map (𝟙 l))) δ = δ := fun l δ => by
    rw [A.map_id]
    exact congrArg (fun φ => objMap φ δ) (Functor.whiskerRight_id (ihom Δ[1]))
  -- the unit part has one class of loops
  have hsub : ∀ c c' : LoopClass k (A.obj (0 : ℕ)) (q (0 : ℕ)), c = c' := by
    intro c c'
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨c', rfl⟩ := SSet.π₀.mk_surjective c'
    apply (isWeakEquivalence_pi_lift_iteratedLoopingMap_app k
      (fun β : Fin 0 => A.map (SegalGamma.segalMorphism 0 β)) (fun β => hq _) (kA _)
      (fun _ => kA _) (hA.2 0) (op (zeroIndex 0))).bijective_mapπ₀.1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact π₀_mk_eq_of_forall_pi_π fun β => β.elim0
  -- the image of the loop of objects in the unit part is homotopic to the constant one
  obtain ⟨a₂, t₂⟩ := TransportsAlong.exists_right (γ := objMap (pathUple.map (A.map i₂)) γ)
    (h₀ := (objMap_ev_map (A.map i₂) γ 0 h₀).trans (hq i₂))
    (h₁ := (objMap_ev_map (A.map i₂) γ 1 h₁).trans (hq i₂)) (kA _)
    (loopClassMap (A.map i₁) (hq i₁) a)
  have k₁ : loopClassMap (A.map (p 0)) (hq (p 0)) a₂ = a := by
    have t₃ := t₂.map (A.map (p 0)) (hq (p 0)) (hq (p 0))
    rw [(mapc i₁ (p 0) _ e₁₁ a).trans (mapid _ a)] at t₃
    have hz₀ := (objMap_ev_map (A.map z) γ 0 h₀).trans (hq z)
    have hz₁ := (objMap_ev_map (A.map z) γ 1 h₁).trans (hq z)
    have c₀ : ∀ i, objMap (pathUple.ev (A.obj (0 : ℕ)) i)
        (objMap (pathUple.const (A.obj (0 : ℕ))) (q (0 : ℕ))) = q (0 : ℕ) := fun i =>
      congrArg (fun φ => objMap φ (q (0 : ℕ))) (pathUple.const_ev _ i)
    have hnull := congrArg (SSet.mapπ₀ (pathsBetween.map ((A.map u).app (op (zeroIndex (0 + k))))
        (hq u) (hq u)))
      (pathsBetween.π₀_mk_eq_of_contractible (hA.isWeakEquivalence_const_obj_zero _)
        (pathsBetween.mk _ hz₀ hz₁) (pathsBetween.mk _ (c₀ 0) (c₀ 1)))
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hnull
    refine (TransportsAlong.eq_of_homotopic_const (kA _) ?_ ?_ ?_ t₃).symm
    · exact congrArg (fun φ => objMap φ (q (1 : ℕ))) (pathUple.const_ev _ 0)
    · exact congrArg (fun φ => objMap φ (q (1 : ℕ))) (pathUple.const_ev _ 1)
    · refine (congrArg SSet.π₀.mk (pathsBetween.ext ?_)).trans
        (hnull.trans (congrArg SSet.π₀.mk (pathsBetween.ext ?_)))
      · refine ((pathsBetween.path_mk _ _ _).trans ?_).trans ((pathsBetween.path_map _ _ _ _).trans
          (congrArg _ (pathsBetween.path_mk _ _ _))).symm
        exact (pathc i₂ (p 0) _ e₂₁ γ).trans (pathc z u _ rfl γ).symm
      · refine ((pathsBetween.path_map _ _ _ _).trans
          (congrArg _ (pathsBetween.path_mk _ _ _))).trans (Eq.trans ?_
            (pathsBetween.path_mk _ _ _).symm)
        exact ((congrArg (fun φ => φ.app (op ⦋0⦌) (q (0 : ℕ)))
          (pathSpace.const_map ((A.map u).app (op (zeroIndex (0 + k)))))).trans
          (congrArg ((pathSpace.const _).app (op ⦋0⦌)) (hq u)))
  let base : LoopClass k (A.obj (1 : ℕ)) (q (1 : ℕ)) :=
    SSet.π₀.mk (iteratedLooping.base k (A.obj (1 : ℕ)) (q (1 : ℕ)))
  have hbase : loopClassMap (A.map (z ≫ u)) (hq (z ≫ u)) a = base := by
    rw [← mapc z u _ rfl a,
      hsub (loopClassMap (A.map z) (hq z) a) (SSet.π₀.mk (iteratedLooping.base k _ _))]
    exact (loopClassMap_mk _ _ _).trans
      (congrArg SSet.π₀.mk (objMap_iteratedLoopingMap_base k (A.map u) (hq u)))
  have k₂ : loopClassMap (A.map (p 1)) (hq (p 1)) a₂ = base := by
    have t₃ := t₂.map (A.map (p 1)) (hq (p 1)) (hq (p 1))
    rw [mapc i₁ (p 1) _ e₁₂ a, hbase] at t₃
    have t₄ : TransportsAlong γ h₀ h₁ base base :=
      ⟨SSet.π₀.mk (iteratedLooping.base k (pathUple (A.obj (1 : ℕ))) γ),
        (loopClassMap_mk _ _ _).trans
          (congrArg SSet.π₀.mk (objMap_iteratedLoopingMap_base k _ h₀)),
        (loopClassMap_mk _ _ _).trans
          (congrArg SSet.π₀.mk (objMap_iteratedLoopingMap_base k _ h₁))⟩
    exact ((t₃.congr ((pathc i₂ (p 1) _ e₂₂ γ).trans (pathid _ γ))).right_unique (kA _) t₄)
  have key : a₂ = loopClassMap (A.map i₁) (hq i₁) a := by
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective a₂
    obtain ⟨c', hc'⟩ := SSet.π₀.mk_surjective (loopClassMap (A.map i₁) (hq i₁) a)
    rw [← hc']
    apply (isWeakEquivalence_pi_lift_iteratedLoopingMap_app k
      (fun β : Fin 2 => A.map (p β)) (fun β => hq _) (kA _)
      (fun _ => kA _) (hA.2 2) (op (zeroIndex 0))).bijective_mapπ₀.1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine π₀_mk_eq_of_forall_pi_π fun β => ?_
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk,
      ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, Pi.lift_π, hc']
    change loopClassMap (A.map (p β)) (hq (p β)) _ = loopClassMap (A.map (p β)) (hq (p β)) _
    fin_cases β
    · exact k₁.trans ((mapc i₁ (p 0) _ e₁₁ a).trans (mapid _ a)).symm
    · exact k₂.trans ((mapc i₁ (p 1) _ e₁₂ a).trans hbase).symm
  subst key
  have t₅ := t₂.map (A.map m) (hq m) (hq m)
  rw [(mapc i₁ m _ em₁ a).trans (mapid _ a)] at t₅
  exact (t₅.congr ((pathc i₂ m _ em₂ γ).trans (pathid _ γ))).right_unique (kA _) t

/-- The iterated identity of the unit is simple in each iterated looping at the unit. -/
theorem IsSymmetricMonoidal.isSimpleAt_base (j : ℕ)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k + j)} (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (e : (A.obj (0 : ℕ)).Obj) :
    IsSimpleAt k (iteratedLooping j (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
      (iteratedLooping.base j (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) :=
  (IsSymmetricMonoidal.loopGamma (k := j) hA e).isSimpleAt_gammaBase
    (fun m M => kanComplex_iteratedLooping_obj j (kA m) (gammaBase A e m) M)
    (iteratedLooping.base j (A.obj (0 : ℕ)) (gammaBase A e (0 : ℕ)))
    (objMap_iteratedLoopingMap_base j _ (objMap_map_gammaBase A e _))

/-- At an object in the component of the unit of a symmetric monoidal object, the identity is
simple in the space of arrows from the object to itself. -/
theorem IsSymmetricMonoidal.isSimpleAt_idHom
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k + 1)} (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (e : (A.obj (0 : ℕ)).Obj)
    {x : (A.obj (1 : ℕ)).Obj} (hx : SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk x) :
    IsSimpleAt k ((A.obj (1 : ℕ)).homSpace x x) ((A.obj (1 : ℕ)).idHom x) :=
  have h := hA.isSimpleAt_base 1 kA e
  IsSimpleAt.idHom_of_π₀_mk_eq (X := A.obj (1 : ℕ)) (kA (1 : ℕ)) hx h

/-- At an object in the component of the unit of a symmetric monoidal object, the second
identity is simple. -/
theorem IsSymmetricMonoidal.isSimpleAt_idHom_idHom
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k + 2)} (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (e : (A.obj (0 : ℕ)).Obj)
    {x : (A.obj (1 : ℕ)).Obj} (hx : SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk x) :
    IsSimpleAt k
      (((A.obj (1 : ℕ)).homSpace x x).homSpace ((A.obj (1 : ℕ)).idHom x)
        ((A.obj (1 : ℕ)).idHom x))
      (((A.obj (1 : ℕ)).homSpace x x).idHom ((A.obj (1 : ℕ)).idHom x)) :=
  have h := hA.isSimpleAt_base 2 kA e
  IsSimpleAt.idHom_idHom_of_π₀_mk_eq (X := A.obj (1 : ℕ)) (kA (1 : ℕ)) hx h

/-! ### Closed cells of transported loops -/

/-- Loops at two points of the unit part of a symmetric monoidal object that are carried to each
other have closed cells in one path component. -/
theorem closedCells.π₀_mk_ofLoop_eq_of_isTransport
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)} (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) {e e' : (A.obj (0 : ℕ)).Obj}
    {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {ℓ' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e' (1 : ℕ))).Obj}
    (t : IsTransport k ℓ ℓ') :
    SSet.π₀.mk (objMap (closedCells.ofLoop k A e) ℓ) =
      SSet.π₀.mk (objMap (closedCells.ofLoop k A e') ℓ') := by
  have := kA (0 : ℕ) (op (zeroIndex (0 + k)))
  have he := hA.π₀_mk_obj_zero_eq e e'
  obtain ⟨c, c₀, c₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge e e').2 (nonempty_edge_of_π₀_mk_eq _ he)
  let δ : ((pathGamma A).obj (0 : ℕ)).Obj := c.app (op ⦋0⦌) pointVertex
  have hδ₀ : objMap ((pathGamma.ev A 0).app (0 : ℕ)) δ = e :=
    (congrArg (fun φ : Δ[0] ⟶ _ => φ.app (op ⦋0⦌) pointVertex) c₀).trans (const_app_vertex e _)
  have hδ₁ : objMap ((pathGamma.ev A 1).app (0 : ℕ)) δ = e' :=
    (congrArg (fun φ : Δ[0] ⟶ _ => φ.app (op ⦋0⦌) pointVertex) c₁).trans (const_app_vertex e' _)
  have g₀ := objMap_app_gammaBase_of_eq (pathGamma.ev A 0) hδ₀ (1 : ℕ)
  have g₁ := objMap_app_gammaBase_of_eq (pathGamma.ev A 1) hδ₁ (1 : ℕ)
  obtain ⟨γ, h₀, h₁, t⟩ := (isTransport_iff ℓ ℓ').1 t
  obtain ⟨a, l, hl₀, rfl⟩ := TransportsAlong.exists_right
    (γ := gammaBase (pathGamma A) δ (1 : ℕ)) (h₀ := g₀) (h₁ := g₁) (kA _) (SSet.π₀.mk ℓ)
  have hl₁ := (hA.isSimpleAt_gammaBase kA e rfl).transport_right_unique (kA _)
    (⟨l, hl₀, rfl⟩ : TransportsAlong (gammaBase (pathGamma A) δ (1 : ℕ)) g₀ g₁ _ _) t
  have key : ∀ (i : Fin 2) {e₁ : (A.obj (0 : ℕ)).Obj}
      (hi : objMap ((pathGamma.ev A i).app (0 : ℕ)) δ = e₁),
      SSet.mapπ₀ ((closedCells.ofLoop k A e₁).app (op (zeroIndex 0)))
          (loopClassMap (pathUple.ev (A.obj (1 : ℕ)) i)
            (objMap_app_gammaBase_of_eq (pathGamma.ev A i) hi (1 : ℕ)) l) =
        SSet.mapπ₀ ((closedCellsMap k (pathGamma.ev A i)).app (op (zeroIndex 0)))
          (SSet.mapπ₀ ((closedCells.ofLoop k (pathGamma A) δ).app (op (zeroIndex 0))) l) := by
    intro i e₁ hi
    refine ((SSet.mapπ₀_comp_apply _ _ l).symm.trans ?_).trans (SSet.mapπ₀_comp_apply _ _ l)
    exact congrArg (fun φ => SSet.mapπ₀ (φ.app (op (zeroIndex 0))) l)
      (closedCells.ofLoop_comp_closedCellsMap k (pathGamma.ev A i) hi).symm
  have hk := ((key 0 hδ₀).trans (congrFun (FusionFieldTheory.mapπ₀_closedCellsMap_pathGamma_ev_eq A kA (op (zeroIndex 0))) _)).trans (key 1 hδ₁).symm
  rw [hl₀, hl₁, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hk
  exact hk

end HigherCat
