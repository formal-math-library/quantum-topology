import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.HigherCat.ConnectedFibreLoops
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback

/-!
# Connected loops of rigidified fibres

Let `e : X → W` be a Kan fibration on the fibres over a vertex and let `T → W` have a contractible
fibre there.  A point of `X` and one of `T` with the same image give, with the constant path, a
point of the fibre product by paths, whose loops are connected when the loops of `W` have
connected loops and the loops of `X` whose images are null-homotopic are null-homotopic.

## Main results

* `InfinityCat.pathFibreProduct.subsingleton_π₀_loops_of_point`
* `InfinityCat.pathFibreProduct.not_subsingleton_π₀_loops_of_point`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open SSet hiding IsWeakEquivalence
open HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}}

/-- The strict fibre over the value of a point of a contractible fibre maps to the fibre product by
paths by a weak equivalence, the point with the constant path to the given one. -/
theorem exists_fromStrictFibre {X W T : Over B} (hX : leftFibrations X.hom)
    (hW : leftFibrations W.hom) (hT : leftFibrations T.hom) (e : X ⟶ W) (π : T ⟶ W) (s : B _⦋0⦌)
    [Fibration (pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) s))]
    (hT₀ : HigherCat.IsWeakEquivalence (toUnit (pullback T.hom (SSet.const (X := Δ[0]) s))))
    (x : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) s))
    (τ : Δ[0] ⟶ pullback T.hom (SSet.const (X := Δ[0]) s))
    {c : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) s)}
    (hx : x ≫ pullbackFibreMap e.left (Over.w e) _ = c)
    (hτ : τ ≫ pullbackFibreMap π.left (Over.w π) _ = c)
    (w : Δ[0] ⟶ pullback (pathFibreProduct e π).hom (SSet.const (X := Δ[0]) s))
    (hfst : w ≫ pullbackFibreMap (fst e π).left (Over.w _) _ = x)
    (hsnd : w ≫ pullbackFibreMap (snd e π).left (Over.w _) _ = τ)
    (hpath : w ≫ toFibreHoPullback e π s ≫ hoPullback.path _ _ = c ≫ pathSpace.const _) :
    ∃ φ : pullback (pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) s)) c ⟶
        pullback (pathFibreProduct e π).hom (SSet.const (X := Δ[0]) s),
      IsWeakEquivalence φ ∧
        pullback.lift x (𝟙 _) (hx.trans (Category.id_comp c).symm) ≫ φ = w := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hT s
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (pathFibreProduct.leftFibrations_hom e π hX hT hW) s
  have := kanComplex_stdSimplex_zero.{u}
  let e' := pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) s)
  let π' := pullbackFibreMap π.left (Over.w π) (SSet.const (X := Δ[0]) s)
  have : Fibration (pullback.snd e' c) := fibration_of_isPullback (IsPullback.of_hasPullback e' c)
  have : SSet.KanComplex (pullback e' c) :=
    CobordismProgram.kanComplex_of_fibration (pullback.snd e' c)
  let z : Δ[0] ⟶ pullback e' c := pullback.lift x (𝟙 _) (hx.trans (Category.id_comp c).symm)
  -- the strict fibre maps to the fibre product by paths by a weak equivalence
  have := kanComplex_hoPullback e' c
  have := kanComplex_hoPullback e' π'
  have hτw : IsWeakEquivalence τ :=
    IsWeakEquivalence.of_comp_right hT₀ (by
      rw [toUnit_unique (τ ≫ toUnit _) (toUnit _)]
      exact isWeakEquivalence_toUnit_stdSimplex_zero)
  let ψ : pullback e' c ⟶ hoPullback e' π' :=
    hoPullback.lift (IsPullback.of_hasPullback e' c).w ≫
      hoPullback.map (𝟙 _) τ (𝟙 _) (by simp [e']) ((Category.comp_id c).trans hτ.symm)
  have hψ : IsWeakEquivalence ψ :=
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback e' c)).comp
      (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) hτw
        (isWeakEquivalence_id _) _ _)
  let φ := ψ ≫ inv (toFibreHoPullback e π s)
  have hφ : IsWeakEquivalence φ := hψ.comp (HigherCat.isWeakEquivalence_of_isIso _)
  refine ⟨φ, hφ, Eq.symm (?_ : w = z ≫ φ)⟩
  rw [← cancel_mono (toFibreHoPullback e π s)]
  have hz₁ : z ≫ pullback.fst e' c = x := pullback.lift_fst _ _ _
  have hz₂ : z ≫ pullback.snd e' c = 𝟙 _ := pullback.lift_snd _ _ _
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [φ, ψ, toFibreHoPullback, hfst, hz₁, e', π']
  · simp [φ, ψ, toFibreHoPullback, hsnd, reassoc_of% hz₂, e', π']
  · simp [φ, ψ, hpath, reassoc_of% hz₁, ← hx, e', π']

/-- **Connected loops of rigidified fibres.** -/
theorem subsingleton_π₀_loops_of_point {X W T : Over B} (hX : leftFibrations X.hom)
    (hW : leftFibrations W.hom) (hT : leftFibrations T.hom) (e : X ⟶ W) (π : T ⟶ W) (s : B _⦋0⦌)
    [Fibration (pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) s))]
    (hT₀ : HigherCat.IsWeakEquivalence (toUnit (pullback T.hom (SSet.const (X := Δ[0]) s))))
    (x : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) s))
    (τ : Δ[0] ⟶ pullback T.hom (SSet.const (X := Δ[0]) s))
    {c : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) s)}
    (hx : x ≫ pullbackFibreMap e.left (Over.w e) _ = c)
    (hτ : τ ≫ pullbackFibreMap π.left (Over.w π) _ = c)
    (ℓ : Δ[0] ⟶ hoPullback c c) (hℓ : ℓ ≫ hoPullback.path c c = c ≫ pathSpace.const _)
    (hC : Subsingleton (π₀ (hoPullback ℓ ℓ)))
    (hker : ∀ v v' : (hoPullback x x) _⦋0⦌,
      SSet.mapπ₀ (hoPullback.map (f := x) (g := x) (f' := c) (g' := c) (𝟙 _) (𝟙 _)
        (pullbackFibreMap e.left (Over.w e) _)
        (hx.trans (Category.id_comp c).symm) (hx.trans (Category.id_comp c).symm))
          (π₀.mk v) = π₀.mk (SSet.yonedaEquiv ℓ) →
      SSet.mapπ₀ (hoPullback.map (f := x) (g := x) (f' := c) (g' := c) (𝟙 _) (𝟙 _)
        (pullbackFibreMap e.left (Over.w e) _)
        (hx.trans (Category.id_comp c).symm) (hx.trans (Category.id_comp c).symm))
          (π₀.mk v') = π₀.mk (SSet.yonedaEquiv ℓ) →
      π₀.mk v = π₀.mk v')
    (w : Δ[0] ⟶ pullback (pathFibreProduct e π).hom (SSet.const (X := Δ[0]) s))
    (hfst : w ≫ pullbackFibreMap (fst e π).left (Over.w _) _ = x)
    (hsnd : w ≫ pullbackFibreMap (snd e π).left (Over.w _) _ = τ)
    (hpath : w ≫ toFibreHoPullback e π s ≫ hoPullback.path _ _ = c ≫ pathSpace.const _) :
    Subsingleton (π₀ (hoPullback w w)) := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW s
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (pathFibreProduct.leftFibrations_hom e π hX hT hW) s
  have := kanComplex_stdSimplex_zero.{u}
  let e' := pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) s)
  have : Fibration (pullback.snd e' c) := fibration_of_isPullback (IsPullback.of_hasPullback e' c)
  have : SSet.KanComplex (pullback e' c) :=
    CobordismProgram.kanComplex_of_fibration (pullback.snd e' c)
  let z : Δ[0] ⟶ pullback e' c := pullback.lift x (𝟙 _) (hx.trans (Category.id_comp c).symm)
  have hz : Subsingleton (π₀ (hoPullback z z)) := subsingleton_π₀_loops_fibre
    (IsPullback.of_hasPullback e' c) (pullback.lift_fst _ _ _) hx ℓ hℓ hC hker
  obtain ⟨φ, hφ, hzw⟩ := exists_fromStrictFibre hX hW hT e π s hT₀ x τ hx hτ w hfst hsnd hpath
  rw [← hzw]
  exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := z) (g := z)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) hφ
    (Category.id_comp _).symm (Category.id_comp _).symm).bijective_mapπ₀.2.subsingleton

/-- **Two loops of rigidified fibres**: two loops of `X` with null-homotopic images that are not
homotopic give two loops at the rigidified point. -/
theorem not_subsingleton_π₀_loops_of_point {X W T : Over B} (hX : leftFibrations X.hom)
    (hW : leftFibrations W.hom) (hT : leftFibrations T.hom) (e : X ⟶ W) (π : T ⟶ W) (s : B _⦋0⦌)
    [Fibration (pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) s))]
    (hT₀ : HigherCat.IsWeakEquivalence (toUnit (pullback T.hom (SSet.const (X := Δ[0]) s))))
    (x : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) s))
    (τ : Δ[0] ⟶ pullback T.hom (SSet.const (X := Δ[0]) s))
    {c : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) s)}
    (hx : x ≫ pullbackFibreMap e.left (Over.w e) _ = c)
    (hτ : τ ≫ pullbackFibreMap π.left (Over.w π) _ = c)
    (ℓ : Δ[0] ⟶ hoPullback c c) (hℓ : ℓ ≫ hoPullback.path c c = c ≫ pathSpace.const _)
    {v v' : (hoPullback x x) _⦋0⦌}
    (hv : SSet.mapπ₀ (hoPullback.map (f := x) (g := x) (f' := c) (g' := c) (𝟙 _) (𝟙 _)
        (pullbackFibreMap e.left (Over.w e) _)
        (hx.trans (Category.id_comp c).symm) (hx.trans (Category.id_comp c).symm))
          (π₀.mk v) = π₀.mk (SSet.yonedaEquiv ℓ))
    (hv' : SSet.mapπ₀ (hoPullback.map (f := x) (g := x) (f' := c) (g' := c) (𝟙 _) (𝟙 _)
        (pullbackFibreMap e.left (Over.w e) _)
        (hx.trans (Category.id_comp c).symm) (hx.trans (Category.id_comp c).symm))
          (π₀.mk v') = π₀.mk (SSet.yonedaEquiv ℓ))
    (hne : π₀.mk v ≠ π₀.mk v')
    (w : Δ[0] ⟶ pullback (pathFibreProduct e π).hom (SSet.const (X := Δ[0]) s))
    (hfst : w ≫ pullbackFibreMap (fst e π).left (Over.w _) _ = x)
    (hsnd : w ≫ pullbackFibreMap (snd e π).left (Over.w _) _ = τ)
    (hpath : w ≫ toFibreHoPullback e π s ≫ hoPullback.path _ _ = c ≫ pathSpace.const _) :
    ¬Subsingleton (π₀ (hoPullback w w)) := by
  intro hsub
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW s
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (pathFibreProduct.leftFibrations_hom e π hX hT hW) s
  have := kanComplex_stdSimplex_zero.{u}
  let e' := pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) s)
  have : Fibration (pullback.snd e' c) := fibration_of_isPullback (IsPullback.of_hasPullback e' c)
  have : SSet.KanComplex (pullback e' c) :=
    CobordismProgram.kanComplex_of_fibration (pullback.snd e' c)
  let z : Δ[0] ⟶ pullback e' c := pullback.lift x (𝟙 _) (hx.trans (Category.id_comp c).symm)
  obtain ⟨φ, hφ, hzw⟩ := exists_fromStrictFibre hX hW hT e π s hT₀ x τ hx hτ w hfst hsnd hpath
  subst hzw
  have hz : Subsingleton (π₀ (hoPullback z z)) :=
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := z) (g := z)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) hφ
      (Category.id_comp _).symm (Category.id_comp _).symm).bijective_mapπ₀.1.subsingleton
  have := kanComplex_hoPullback x x
  have := kanComplex_hoPullback c c
  have := FusionFieldTheory.fibration_hoPullback_map (f := x) (g := x) (f' := c) (g' := c)
    (𝟙 Δ[0]) (𝟙 Δ[0]) e'
    (hx.trans (Category.id_comp c).symm) (hx.trans (Category.id_comp c).symm)
  obtain rfl : ℓ = hoPullback.mk (𝟙 _) (𝟙 _) (c ≫ pathSpace.const _)
      (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp]) :=
    hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (hℓ.trans (hoPullback.mk_path _ _ _ _ _).symm)
  have sq := isPullback_pathsMap (IsPullback.of_hasPullback e' c) (z := z) (z' := z)
    (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _) hx hx
  have lift : ∀ v : (hoPullback x x) _⦋0⦌,
      SSet.mapπ₀ (hoPullback.map (f := x) (g := x) (f' := c) (g' := c) (𝟙 _) (𝟙 _) e'
        (hx.trans (Category.id_comp c).symm) (hx.trans (Category.id_comp c).symm)) (π₀.mk v) =
        π₀.mk (SSet.yonedaEquiv (hoPullback.mk (𝟙 _) (𝟙 _) (c ≫ pathSpace.const _)
          (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp])
          (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp]))) →
      ∃ a, SSet.mapπ₀ (hoPullback.map (f := z) (g := z) (f' := x) (g' := x) (𝟙 _) (𝟙 _)
          (pullback.fst e' c) ((pullback.lift_fst _ _ _).trans (Category.id_comp x).symm)
          ((pullback.lift_fst _ _ _).trans (Category.id_comp x).symm)) a = π₀.mk v := by
    intro v hv
    rw [SSet.mapπ₀_mk] at hv
    obtain ⟨d⟩ := nonempty_edge_of_π₀_mk_eq _ hv
    obtain ⟨y, hy, ⟨d'⟩⟩ := SSet.exists_edge_over_of_fibration _ v d
    refine ⟨π₀.mk (SSet.yonedaEquiv (sq.lift (SSet.const y) (𝟙 _) ?_)), ?_⟩
    · refine Eq.trans ?_ (Category.id_comp _).symm
      rw [SSet.const_comp, hy, ← SSet.yonedaEquiv.apply_eq_iff_eq, SSet.yonedaEquiv_const]
    · rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, sq.lift_fst, SSet.yonedaEquiv_const]
      exact (π₀.sound d').symm
  obtain ⟨a, ha⟩ := lift v hv
  obtain ⟨a', ha'⟩ := lift v' hv'
  exact hne (ha.symm.trans ((congrArg _ (Subsingleton.elim a a')).trans ha'))

end InfinityCat.pathFibreProduct

end
