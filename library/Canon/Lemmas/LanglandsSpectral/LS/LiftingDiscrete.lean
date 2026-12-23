import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.InfinityCat.NerveLiftComponents
import Canon.Lemmas.LanglandsSpectral.LS.LiftingFibreProduct

/-!
# Lifting deformations, tested on ordinary algebras

Being onto on the components of relative fibres over every point at the end of an edge of a
quasicategory depends on the class of the edge alone, up to isomorphisms of its ends.  So a map of
left fibrations over animated algebras lifts deformations over `T ⊕ N` as soon as it is onto on
the components of the relative fibres over the projection of the ordinary algebra `T ⊕ N`.

## Main definitions

* `LanglandsSpectral.SurjectiveOnRelFibres f hv`: onto on components of the relative fibres over
  every point at the vertex.

## Main results

* `LanglandsSpectral.surjectiveOnRelFibres_of_classSquare`: invariance under isomorphisms.
* `LanglandsSpectral.surjective_relFibre_map_iff_of_edge`: invariance along edges of the fibre.
* `LanglandsSpectral.surjectiveOnRelFibres_split_iff`: the split extension of degree zero.
* `LanglandsSpectral.liftsDeformations_zero_of_discrete`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat HomotopicalAlgebra
open SSet.modelCategoryQuillen MonoidalCategory
open SSet (leftFibrations overFibreMap hoObj edgeClass)

namespace LanglandsSpectral

/-- Being onto on components passes along squares whose sides are bijective on components. -/
theorem surjective_mapπ₀_iff_of_square {A A' B B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    {a : A ⟶ A'} {b : B ⟶ B'} (ha : Function.Bijective (SSet.mapπ₀ a))
    (hb : Function.Bijective (SSet.mapπ₀ b)) (w : f ≫ b = a ≫ g) :
    Function.Surjective (SSet.mapπ₀ f) ↔ Function.Surjective (SSet.mapπ₀ g) := by
  have e : SSet.mapπ₀ b ∘ SSet.mapπ₀ f = SSet.mapπ₀ g ∘ SSet.mapπ₀ a := funext fun s => by
    rw [Function.comp_apply, Function.comp_apply, ← SSet.mapπ₀_comp_apply,
      ← SSet.mapπ₀_comp_apply, w]
  refine ⟨fun h => (Function.Surjective.of_comp_iff _ ha.2).1 (e ▸ hb.2.comp h), fun h => ?_⟩
  exact (Function.Surjective.of_comp_iff' hb _).1 (e.symm ▸ h.comp ha.2)

section Transfer

variable {B : SSet.{u}} {X V : Over B} (f : X ⟶ V)

/-- The map is onto on the components of the relative fibres over every point at the vertex. -/
def SurjectiveOnRelFibres {K : SSet.{u}} {p : K ⟶ B} {v : K _⦋0⦌} {b : B _⦋0⦌}
    (hv : p.app _ v = b) : Prop :=
  ∀ x : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b),
    Function.Surjective (SSet.mapπ₀ (relFibre.map hv x f))

variable (hX : leftFibrations X.hom) (hV : leftFibrations V.hom) {K L : SSet.{u}} {p : K ⟶ B}

include hX hV

/-- Restriction that is a weak equivalence on all maps transfers surjectivity. -/
theorem surjectiveOnRelFibres_iff_of_restrict {p' : L ⟶ B} {v : K _⦋0⦌} {v' : L _⦋0⦌}
    {b : B _⦋0⦌} (g : L ⟶ K) (hg : g ≫ p = p') (hgv : g.app _ v' = v) (hv : p.app _ v = b)
    (hv' : p'.app _ v' = b)
    (h : ∀ {W : Over B}, leftFibrations W.hom →
      HigherCat.IsWeakEquivalence (mapOver.precomp g hg W.hom)) :
    SurjectiveOnRelFibres f hv ↔ SurjectiveOnRelFibres f hv' :=
  forall_congr' fun x => surjective_mapπ₀_iff_of_square
    (relFibre.isWeakEquivalence_restrict hv x hX g hg hgv hv' (h hX)).bijective_mapπ₀
    (relFibre.isWeakEquivalence_restrict hv _ hV g hg hgv hv' (h hV)).bijective_mapπ₀
    (relFibre.map_restrict hv x f g hg hgv hv')

variable {l : L ⟶ K} [Mono l] {q : L ⟶ B} (hl : l ≫ p = q)

omit hX hV in
/-- The fibre over a map on a part, sent to the fibre over its value at a vertex. -/
theorem exists_partFibreMap {W : Over B} (hW : leftFibrations W.hom) {w : L _⦋0⦌} {b : B _⦋0⦌}
    (hw : q.app _ w = b) (hwe : HigherCat.IsWeakEquivalence (mapOver.evalTo W.hom hw))
    (hv : p.app _ (l.app _ w) = b) (y : Δ[0] ⟶ mapOver q W.hom)
    (x : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) b))
    (hx : y ≫ mapOver.evalTo W.hom hw = x) :
    ∃ φ : pullback (mapOver.precomp l hl W.hom) y ⟶ relFibre hv W x,
      φ ≫ pullback.fst _ _ = pullback.fst _ _ ∧ Function.Bijective (SSet.mapπ₀ φ) := by
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := hW.kanComplex_mapOver p
  have := hW.kanComplex_mapOver q
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  have := hW.fibration_precomp l hl
  have := mapOver.fibration_evalTo hW hv
  refine ⟨pullback.map _ _ _ _ (𝟙 _) (𝟙 _) (mapOver.evalTo W.hom hw)
    ((mapOver.precomp_evalTo W.hom l hl rfl hv hw).trans (Category.id_comp _).symm)
    (hx.trans (Category.id_comp _).symm), (pullback.lift_fst _ _ _).trans (Category.comp_id _),
    ?_⟩
  exact (HigherCat.IsWeakEquivalence.bijective_mapπ₀
    (Export.isWeakEquivalence_pullback_map (HigherCat.isWeakEquivalence_id _)
      (HigherCat.isWeakEquivalence_id _) hwe
      ((mapOver.precomp_evalTo W.hom l hl rfl hv hw).trans (Category.id_comp _).symm)
      (hx.trans (Category.id_comp _).symm)))

/-- Over a map on a part, surjectivity is that over its value at a vertex. -/
theorem surjective_relFibre_map_iff_part {w : L _⦋0⦌} {b : B _⦋0⦌} (hw : q.app _ w = b)
    (hwe : ∀ {W : Over B}, leftFibrations W.hom →
      HigherCat.IsWeakEquivalence (mapOver.evalTo W.hom hw))
    (hv : p.app _ (l.app _ w) = b) (y : Δ[0] ⟶ mapOver q X.hom)
    (x : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b))
    (hx : y ≫ mapOver.evalTo X.hom hw = x) :
    Function.Surjective (SSet.mapπ₀
        (pullback.map (mapOver.precomp l hl X.hom) y (mapOver.precomp l hl V.hom)
          (y ≫ mapOver.postcomp q f.left (Over.w f)) (mapOver.postcomp p f.left (Over.w f)) (𝟙 _)
          (mapOver.postcomp q f.left (Over.w f)) (mapOver.postcomp_precomp _ _ _ _).symm
          (Category.id_comp _).symm)) ↔
      Function.Surjective (SSet.mapπ₀ (relFibre.map hv x f)) := by
  obtain ⟨φ, hφ, hφb⟩ := exists_partFibreMap hl hX hw (hwe hX) hv y x hx
  obtain ⟨ψ, hψ, hψb⟩ := exists_partFibreMap hl hV hw (hwe hV) hv
    (y ≫ mapOver.postcomp q f.left (Over.w f)) (x ≫ overFibreMap f b)
    ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·)
      (mapOver.postcomp_evalTo X.hom f.left (Over.w f) hw)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ overFibreMap f b) hx))))
  refine surjective_mapπ₀_iff_of_square hφb hψb
    (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [Category.assoc, Category.assoc, hψ, pullback.lift_fst, relFibre.map_fst,
    ← Category.assoc φ, hφ]

/-- Surjectivity at a vertex of a part is surjectivity over the maps on the part. -/
theorem surjectiveOnRelFibres_iff_part {w : L _⦋0⦌} {b : B _⦋0⦌} (hw : q.app _ w = b)
    (hwe : ∀ {W : Over B}, leftFibrations W.hom →
      HigherCat.IsWeakEquivalence (mapOver.evalTo W.hom hw))
    (hv : p.app _ (l.app _ w) = b) :
    SurjectiveOnRelFibres f hv ↔ ∀ y : Δ[0] ⟶ mapOver q X.hom, Function.Surjective (SSet.mapπ₀
      (pullback.map (mapOver.precomp l hl X.hom) y (mapOver.precomp l hl V.hom)
        (y ≫ mapOver.postcomp q f.left (Over.w f)) (mapOver.postcomp p f.left (Over.w f)) (𝟙 _)
        (mapOver.postcomp q f.left (Over.w f)) (mapOver.postcomp_precomp _ _ _ _).symm
        (Category.id_comp _).symm)) := by
  refine ⟨fun h y => (surjective_relFibre_map_iff_part f hX hV hl hw hwe hv y _ rfl).2 (h _),
    fun h x => ?_⟩
  have := hX.kanComplex_mapOver q
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := mapOver.fibration_evalTo hX hw
  obtain ⟨z⟩ := nonempty_fibre_of_surjective (mapOver.evalTo X.hom hw) x
    (hwe hX).bijective_mapπ₀.2
  refine (surjective_relFibre_map_iff_part f hX hV hl hw hwe hv
    (SSet.yonedaEquiv.symm z ≫ pullback.fst _ _) x ?_).1 (h _)
  rw [Category.assoc, pullback.condition, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm z ≫ pullback.snd _ _) (𝟙 _),
    Category.id_comp]

omit hl in
/-- **Surjectivity on relative fibres is invariant along the edges of the fibre.** -/
theorem surjective_relFibre_map_iff_of_edge [SSet.Quasicategory B] {v : K _⦋0⦌} {b : B _⦋0⦌}
    (hv : p.app _ v = b) (d : (Δ[1] : SSet.{u}) ⟶ pullback X.hom (SSet.const (X := Δ[0]) b))
    {x x' : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b)}
    (h₀ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ d = x)
    (h₁ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ d = x') :
    Function.Surjective (SSet.mapπ₀ (relFibre.map hv x f)) ↔
      Function.Surjective (SSet.mapπ₀ (relFibre.map hv x' f)) := by
  let P : K ⊗ Δ[1] ⟶ B := CartesianMonoidalCategory.fst _ _ ≫ p
  let l : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] := CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _)
  have : Mono l := mono_of_mono_fac (show l ≫ CartesianMonoidalCategory.snd _ _ = 𝟙 _ by simp [l])
  let c : (Δ[1] : SSet.{u}) ⟶ B := SSet.const b
  have hl : l ≫ P = c := by
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp, hv]
  let I : SSet.Edge (X := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0)
      (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
      (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
      (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
  have hc : ∀ i : Fin 2, c.app _ (SSet.stdSimplex.obj₀Equiv.symm i) = b := fun i =>
    SSet.const_app_vertex _ _
  have hw : ∀ (i : Fin 2) {W : Over B}, leftFibrations W.hom →
      HigherCat.IsWeakEquivalence (mapOver.evalTo W.hom (hc i)) := by
    intro i W hW
    fin_cases i
    · exact mapOver.isWeakEquivalence_evalTo hW _ (leftAnodyne_vertexZero 1)
    · exact mapOver.isWeakEquivalence_evalTo_of_isInvertibleEdge hW _ I (leftAnodyne_vertexZero 1)
        (InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.id b)
          ((SSet.Edge.id_edge b).trans (InfinityCat.const_app_edge b I.edge).symm)
          (InfinityCat.isInvertibleEdge_id b))
  let y : Δ[0] ⟶ mapOver c X.hom :=
    mapOver.curry c X.hom (CartesianMonoidalCategory.fst _ _ ≫ d ≫ pullback.fst _ _) (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc d,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (d ≫ pullback.snd _ _)
          (SSet.stdSimplex.isTerminalObj₀.from _), SSet.comp_const])
  have hy : ∀ i : Fin 2, y ≫ mapOver.evalTo X.hom (hc i) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ d := by
    intro i
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, mapOver.evalTo_fst, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      SSet.comp_const, Category.comp_id]
    have e : CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) y =
        CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
          ((Δ[1] : SSet.{u}) ◁ y) := by simp
    rw [e, Category.assoc, mapOver.whiskerLeft_curry_ev, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.assoc]
  have key : ∀ (i : Fin 2) (ι : K ⟶ K ⊗ Δ[1]) (hι : ι ≫ P = p)
      (_ : ι.app _ v = l.app _ (SSet.stdSimplex.obj₀Equiv.symm i))
      (_ : ∀ {W : Over B}, leftFibrations W.hom →
        HigherCat.IsWeakEquivalence (mapOver.precomp ι hι W.hom))
      (z : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b))
      (_ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ d = z),
      (Function.Surjective (SSet.mapπ₀ (pullback.map (mapOver.precomp l hl X.hom) y
          (mapOver.precomp l hl V.hom) (y ≫ mapOver.postcomp c f.left (Over.w f))
          (mapOver.postcomp P f.left (Over.w f)) (𝟙 _) (mapOver.postcomp c f.left (Over.w f))
          (mapOver.postcomp_precomp _ _ _ _).symm (Category.id_comp _).symm)) ↔
        Function.Surjective (SSet.mapπ₀ (relFibre.map hv z f))) := by
    intro i ι hι hιv hwe z hz
    have hv' : P.app _ (l.app _ (SSet.stdSimplex.obj₀Equiv.symm i)) = b :=
      (congrArg (fun m => m.app _ (SSet.stdSimplex.obj₀Equiv.symm i)) hl).trans (hc i)
    refine (surjective_relFibre_map_iff_part f hX hV hl (hc i) (hw i) hv' y z
      ((hy i).trans hz)).trans ?_
    exact surjective_mapπ₀_iff_of_square
      (relFibre.isWeakEquivalence_restrict hv' z hX ι hι hιv hv (hwe hX)).bijective_mapπ₀
      (relFibre.isWeakEquivalence_restrict hv' _ hV ι hι hιv hv (hwe hV)).bijective_mapπ₀
      (relFibre.map_restrict hv' z f ι hι hιv hv)
  have hι₀ : SSet.ι₀ ≫ P = p := by
    rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]
  have hι₁ : SSet.ι₁ ≫ P = p := by
    rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp]
  have hP : IsInvertibleTransformation P := fun z =>
    InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.id (p.app _ z))
      ((SSet.Edge.id_edge _).trans ((InfinityCat.const_app_edge (p.app _ z)
        (SSet.yonedaEquiv (𝟙 Δ[1]))).symm.trans ((SSet.yonedaEquiv_comp _ _).symm.trans
          (congrArg SSet.yonedaEquiv (by rw [Category.id_comp, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst, SSet.const_comp])))))
      (InfinityCat.isInvertibleEdge_id _)
  have w₀ : ∀ {W : Over B}, leftFibrations W.hom →
      HigherCat.IsWeakEquivalence (mapOver.precomp SSet.ι₀ hι₀ W.hom) := fun {W} hW => by
    have := hW.kanComplex_mapOver P
    have := hW.kanComplex_mapOver p
    exact (SSet.isEquivalence_iff_isWeakEquivalence _).1
      (isEquivalence_precomp_cylinder_zero hW P hι₀)
  have w₁ : ∀ {W : Over B}, leftFibrations W.hom →
      HigherCat.IsWeakEquivalence (mapOver.precomp SSet.ι₁ hι₁ W.hom) := fun {W} hW => by
    have := hW.kanComplex_mapOver P
    have := hW.kanComplex_mapOver p
    exact (SSet.isEquivalence_iff_isWeakEquivalence _).1
      (isEquivalence_precomp_cylinder_one hW P hP hι₁)
  have hfst : ∀ i : Fin 2, v = (SSet.const (X := (Δ[1] : SSet.{u})) v).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm i) := fun i => (SSet.const_app_vertex v _).symm
  exact (key 0 SSet.ι₀ hι₀ (Prod.ext (hfst 0) (SSet.stdSimplex.ext _ _ fun _ => rfl))
    w₀ x h₀).symm.trans
      (key 1 SSet.ι₁ hι₁ (Prod.ext (hfst 1) (SSet.stdSimplex.ext _ _ fun _ => rfl)) w₁ x' h₁)

end Transfer

section Triangle

variable {B : SSet.{u}} [SSet.Quasicategory B] {X V : Over B} (f : X ⟶ V)
  (hX : leftFibrations X.hom) (hV : leftFibrations V.hom)

omit [SSet.Quasicategory B] in
/-- A side of a triangle. -/
theorem δ_comp_triangle {u v w : B _⦋0⦌} {e : SSet.Edge u v} {e' : SSet.Edge v w}
    {e'' : SSet.Edge u w} (σ : SSet.Edge.CompStruct e e' e'') :
    SSet.stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm σ.simplex = SSet.yonedaEquiv.symm e.edge ∧
      SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm σ.simplex = SSet.yonedaEquiv.symm e'.edge ∧
      SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm σ.simplex = SSet.yonedaEquiv.symm e''.edge :=
  ⟨(SSet.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm σ.d₂),
    (SSet.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm σ.d₀),
    (SSet.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm σ.d₁)⟩

omit [SSet.Quasicategory B] in
/-- The vertices of a side of the triangle. -/
theorem δ_app_vertex (i : Fin 3) (j : Fin 2) :
    (SSet.stdSimplex.δ i : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm j) = SSet.stdSimplex.obj₀Equiv.symm (i.succAbove j) :=
  SSet.stdSimplex.ext _ _ fun _ => rfl

/-- The end of an invertible edge computes the maps over it. -/
theorem isWeakEquivalence_evalTo_edge_one {W : Over B} (hW : leftFibrations W.hom) {u v : B _⦋0⦌}
    (e : SSet.Edge u v) (he : IsIso (edgeClass e)) :
    HigherCat.IsWeakEquivalence (mapOver.evalTo W.hom (edge_app_one e)) := by
  let I : SSet.Edge (X := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0)
      (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
      (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
      (SSet.stdSimplex.ext _ _ fun c ↦ by fin_cases c; rfl)
  refine mapOver.isWeakEquivalence_evalTo_of_isInvertibleEdge hW _ I (leftAnodyne_vertexZero 1)
    (InfinityCat.isInvertibleEdge_of_edge_eq (f := e) ?_
      ((isInvertibleEdge_iff_isIso_class e).2 he))
  exact (SSet.yonedaEquiv_comp (𝟙 Δ[1]) (SSet.yonedaEquiv.symm e.edge)).symm.trans
    (by rw [Category.id_comp, Equiv.apply_symm_apply]) |>.symm

include hX hV

/-- **Surjectivity on relative fibres is invariant under isomorphisms of edges.** -/
theorem surjectiveOnRelFibres_of_classSquare {u v u' v' : B _⦋0⦌} (a : SSet.Edge u v)
    (b : SSet.Edge u' v') {i : hoObj u' ⟶ hoObj u} {j : hoObj v' ⟶ hoObj v}
    [hiI : IsIso i] [hjI : IsIso j]
    (h : i ≫ edgeClass a = edgeClass b ≫ j) (hb : SurjectiveOnRelFibres f (edge_app_one b)) :
    SurjectiveOnRelFibres f (edge_app_one a) := by
  obtain ⟨ei, hi⟩ := TwoCells.exists_homMk_eq i
  obtain ⟨ej, hj⟩ := TwoCells.exists_homMk_eq j
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (i ≫ edgeClass a)
  have h₁ : edgeClass ei ≫ edgeClass a = edgeClass c := (congrArg (· ≫ _) hi).trans hc.symm
  have h₂ : edgeClass b ≫ edgeClass ej = edgeClass c :=
    ((congrArg (edgeClass b ≫ ·) hj).trans h.symm).trans hc.symm
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff ei a c).2 h₁
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff b ej c).2 h₂
  obtain ⟨hσ₂, hσ₀, hσ₁⟩ := δ_comp_triangle σ
  obtain ⟨hτ₂, hτ₀, hτ₁⟩ := δ_comp_triangle τ
  let x : Fin 3 → (Δ[2] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm
  have vert : ∀ {q : (Δ[2] : SSet.{u}) ⟶ B} {s t : B _⦋0⦌} {e : SSet.Edge s t} {i : Fin 3},
      SSet.stdSimplex.δ i ≫ q = SSet.yonedaEquiv.symm e.edge →
        q.app _ (x (i.succAbove 0)) = s ∧ q.app _ (x (i.succAbove 1)) = t := by
    intro q s t e i hq
    refine ⟨?_, ?_⟩
    · rw [← edge_app_zero e, ← hq]
      exact congrArg (q.app _) (δ_app_vertex i 0).symm
    · rw [← edge_app_one e, ← hq]
      exact congrArg (q.app _) (δ_app_vertex i 1).symm
  have low : ∀ {W : Over B}, leftFibrations W.hom → ∀ {q : (Δ[2] : SSet.{u}) ⟶ B}
      {q' : (Δ[1] : SSet.{u}) ⟶ B} (i : Fin 3) (hq : SSet.stdSimplex.δ i ≫ q = q'),
      i.succAbove 0 = 0 →
        HigherCat.IsWeakEquivalence (mapOver.precomp (SSet.stdSimplex.δ i) hq W.hom) :=
    fun {W} hW {q q'} i hq hi => mapOver.isWeakEquivalence_precomp_of_vertex hW _ hq
      ((δ_app_vertex i 0).trans (congrArg x hi)) (leftAnodyne_vertexZero 2)
      (leftAnodyne_vertexZero 1)
  -- change the end along `j`
  have t₁ : SurjectiveOnRelFibres f (vert hτ₂).2 :=
    (surjectiveOnRelFibres_iff_of_restrict f hX hV _ hτ₂ (δ_app_vertex 2 1) (vert hτ₂).2
      (edge_app_one b) fun hW => low hW 2 hτ₂ rfl).2 hb
  have t₂ : SurjectiveOnRelFibres f (vert hτ₁).2 := by
    have key : ∀ (w : Fin 2) {s : B _⦋0⦌} (hw : (SSet.yonedaEquiv.symm ej.edge).app _
        (SSet.stdSimplex.obj₀Equiv.symm w) = s)
        (hw' : (SSet.yonedaEquiv.symm τ.simplex).app _
          ((SSet.stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _
            (SSet.stdSimplex.obj₀Equiv.symm w)) = s),
        (∀ {W : Over B}, leftFibrations W.hom →
          HigherCat.IsWeakEquivalence (mapOver.evalTo W.hom hw)) → _ :=
      fun w {s} hw hw' hwe => surjectiveOnRelFibres_iff_part f hX hV hτ₀ hw hwe hw'
    have k₀ := key 0 (edge_app_zero ej) ((congrArg _ (δ_app_vertex 0 0)).trans (vert hτ₂).2)
      fun hW => mapOver.isWeakEquivalence_evalTo hW _ (leftAnodyne_vertexZero 1)
    have k₁ := key 1 (edge_app_one ej) ((congrArg _ (δ_app_vertex 0 1)).trans (vert hτ₁).2)
      fun hW => isWeakEquivalence_evalTo_edge_one hW ej
        ((congrArg (fun m => IsIso m) (show edgeClass ej = j from hj)).mpr hjI)
    have move : ∀ {v₁ v₂ : (Δ[2] : SSet.{u}) _⦋0⦌} {s : B _⦋0⦌} (_ : v₁ = v₂)
        (h₁ : (SSet.yonedaEquiv.symm τ.simplex).app _ v₁ = s)
        (h₂ : (SSet.yonedaEquiv.symm τ.simplex).app _ v₂ = s),
        SurjectiveOnRelFibres f h₁ ↔ SurjectiveOnRelFibres f h₂ := by
      rintro _ _ _ rfl _ _
      rfl
    exact (move (δ_app_vertex 0 1) _ _).1 (k₁.2 (k₀.1 ((move (δ_app_vertex 0 0) _ _).2 t₁)))
  have t₃ : SurjectiveOnRelFibres f (edge_app_one c) :=
    (surjectiveOnRelFibres_iff_of_restrict f hX hV _ hτ₁ (δ_app_vertex 1 1) (vert hτ₁).2
      (edge_app_one c) fun hW => low hW 1 hτ₁ rfl).1 t₂
  -- change the start along `i`
  have t₄ : SurjectiveOnRelFibres f (vert hσ₁).2 :=
    (surjectiveOnRelFibres_iff_of_restrict f hX hV _ hσ₁ (δ_app_vertex 1 1) (vert hσ₁).2
      (edge_app_one c) fun hW => low hW 1 hσ₁ rfl).2 t₃
  refine (surjectiveOnRelFibres_iff_of_restrict f hX hV _ hσ₀ (δ_app_vertex 0 1) (vert hσ₁).2
    (edge_app_one a) fun {W} hW => ?_).1 t₄
  have e₁ : HigherCat.IsWeakEquivalence (mapOver.evalTo W.hom (vert hσ₂).2) := by
    rw [← mapOver.precomp_evalTo W.hom (SSet.stdSimplex.δ 2) hσ₂ (δ_app_vertex 2 1) _
      (edge_app_one ei)]
    exact (low hW 2 hσ₂ rfl).comp (isWeakEquivalence_evalTo_edge_one hW ei
      ((congrArg (fun m => IsIso m) (show edgeClass ei = i from hi)).mpr hiI))
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (mapOver.isWeakEquivalence_evalTo hW (edge_app_zero a) (leftAnodyne_vertexZero 1)) ?_
  rw [mapOver.precomp_evalTo W.hom (SSet.stdSimplex.δ 0) hσ₀ (δ_app_vertex 0 0) (vert hσ₂).2]
  exact e₁

/-- Surjectivity on relative fibres depends on the class of the edge up to isomorphism. -/
theorem surjectiveOnRelFibres_iff_of_classSquare {u v u' v' : B _⦋0⦌} (a : SSet.Edge u v)
    (b : SSet.Edge u' v') {i : hoObj u' ⟶ hoObj u} {j : hoObj v' ⟶ hoObj v}
    [IsIso i] [IsIso j] (h : i ≫ edgeClass a = edgeClass b ≫ j) :
    SurjectiveOnRelFibres f (edge_app_one a) ↔ SurjectiveOnRelFibres f (edge_app_one b) := by
  refine ⟨fun ha ↦ surjectiveOnRelFibres_of_classSquare f hX hV b a (i := CategoryTheory.inv i)
    (j := CategoryTheory.inv j) ?_ ha, surjectiveOnRelFibres_of_classSquare f hX hV a b h⟩
  exact (IsIso.inv_comp_eq i).2
    (((IsIso.eq_comp_inv j).2 h.symm).trans (Category.assoc _ _ _))

end Triangle

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The end of the edge of an arrow of ordinary algebras. -/
theorem discreteEdge_app_one {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') :
    (arrowMap φ ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 1) = discretePoint R' :=
  congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (arrowMap_app_one φ)

/-- **The split square zero extension of degree zero is the ordinary one**: surjectivity on
relative fibres over the apex of the split square of `T` and `N` is that over the projection
`T ⊕ N ⟶ T` of ordinary algebras. -/
theorem surjectiveOnRelFibres_split_iff {P Q : Over (animatedAlgebras k : SSet.{u + 1})}
    (hP : leftFibrations P.hom) (hQ : leftFibrations Q.hom) (f : P ⟶ Q) (T : Type u) [CommRing T]
    [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N]
    [IsCentralScalar T N] [IsScalarTower k T N] :
    SurjectiveOnRelFibres f
        (p := (objectSubcomplex.{u + 1} splitShape.A).ι ≫
          resolvedDiagram (splitSquareOver k T N 0))
        (v := objectVertex splitShape.star_mem_A) (resolvedDiagram_splitSquareOver_star T N 0) ↔
      SurjectiveOnRelFibres f
        (discreteEdge_app_one (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k T N))) := by
  have := animatedAlgebras.quasicategory k
  have := isThin_squareOverShape
  obtain ⟨ψ, hψ, hψ'⟩ := exists_discreteModels k
  let R : CommAlgCat.{u} k := CommAlgCat.of k (TrivSqZeroExt T N)
  let R₀ : CommAlgCat.{u} k := CommAlgCat.of k T
  let φ : R ⟶ R₀ := CommAlgCat.ofHom (TrivSqZeroExt.fstHom k T N)
  let g : (degreeZeroAlgebras k).obj R ⟶ squareZeroShift k T N 0 :=
    ObjectProperty.homMk
      { toAlgHom := AlgHom.id k (TrivSqZeroExt T N)
        map_mem := fun {n} {x} hx => by
          by_cases hn : n = 0
          · exact ⟨fun e => absurd hn e, fun e => absurd hn e⟩
          · obtain rfl : x = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn hx
            exact zero_mem _
        map_d := fun _ => rfl }
  let g' : (degreeZeroAlgebras k).obj R₀ ⟶ CommDGAlgCat.ofAlgebra k T := 𝟙 _
  obtain ⟨ei, hei, hei'⟩ :=
    hψ' R g (squareZeroShift_connective k T N le_rfl) Function.bijective_id
  obtain ⟨ej, hej, hej'⟩ := hψ' R₀ g' (ofAlgebra_connective T) Function.bijective_id
  have hiI : IsIso (ψ R g) :=
    (congrArg (fun m => IsIso m) hei').mp ((isInvertibleEdge_iff_isIso_class ei).1 hei)
  have hjI : IsIso (ψ R₀ g') :=
    (congrArg (fun m => IsIso m) hej').mp ((isInvertibleEdge_iff_isIso_class ej).1 hej)
  have hsq : ψ R g ≫ splitClass T N 0 = discreteClass φ ≫ ψ R₀ g' :=
    hψ φ g g' _ (DerivedGeometry.hom_ext_apply fun _ => rfl)
  let p := (objectSubcomplex.{u + 1} splitShape.A).ι ≫ resolvedDiagram (splitSquareOver k T N 0)
  let e := objectEdge (WithTerminal.starTerminal.from (WithTerminal.of WithInitial.star))
    splitShape.apex_mem_A splitShape.star_mem_A
  let a := diagramEdge p e (resolvedDiagram_app _ _) (resolvedDiagram_splitSquareOver_star T N 0)
  have ha : edgeClass a = splitClass T N 0 :=
    (edgeClass_pieceEdge T N 0 _ _ _ _ rfl).trans (Category.id_comp _)
  let c := (nerve.edgeMk φ).map (animatedAlgebras.ofAlgebraFunctor k)
  have hc : SurjectiveOnRelFibres f (edge_app_one a) ↔
      SurjectiveOnRelFibres f (edge_app_one c) :=
    @surjectiveOnRelFibres_iff_of_classSquare _ _ _ _ f hP hQ _ _ _ _ a c (ψ R g) (ψ R₀ g')
      hiI hjI (by rw [ha]; exact hsq)
  have hg : SSet.yonedaEquiv.symm e.edge ≫ p = SSet.yonedaEquiv.symm a.edge :=
    SSet.yonedaEquiv_symm_comp _ _
  refine ((surjectiveOnRelFibres_iff_of_restrict f hP hQ _ hg (edge_app_one e)
      (resolvedDiagram_splitSquareOver_star T N 0) (edge_app_one a) fun hW =>
        mapOver.isWeakEquivalence_precomp_of_vertex hW _ hg (edge_app_zero e)
          (leftAnodyne_const_objectVertex _ fun i _ => splitShape.apex_le i)
          (leftAnodyne_vertexZero 1))).trans (hc.trans ?_)
  have key : ∀ {d d' : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k} {v : _} (_ : d = d')
      (h₁ : d.app _ v = discretePoint R₀) (h₂ : d'.app _ v = discretePoint R₀),
      SurjectiveOnRelFibres f h₁ ↔ SurjectiveOnRelFibres f h₂ := by
    rintro _ _ _ rfl _ _
    rfl
  have hw : arrowMap φ ≫ animatedAlgebras.ofAlgebraFunctor k =
      SSet.yonedaEquiv.symm c.edge :=
    SSet.yonedaEquiv_symm_comp _ _
  exact (key hw (discreteEdge_app_one φ) (edge_app_one c)).symm

/-- **Lifting deformations is tested on ordinary algebras**: a map lifts deformations over
`T ⊕ N` when it is onto on components of relative fibres over the projection `T ⊕ N ⟶ T` of
ordinary algebras. -/
theorem liftsDeformations_zero_of_discrete {P Q : Over (animatedAlgebras k : SSet.{u + 1})}
    (hP : leftFibrations P.hom) (hQ : leftFibrations Q.hom) (f : P ⟶ Q)
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N],
      SurjectiveOnRelFibres f (discreteEdge_app_one
        (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k T N)))) :
    LiftsDeformations f 0 := by
  intro T _ _ N _ _ _ _ _ _
  exact (surjectiveOnRelFibres_split_iff hP hQ f T N).2 (h T N)

end LanglandsSpectral

end
