import Canon.Lemmas.FurtherNotions.ReflectionComparison
import Canon.Lemmas.FurtherNotions.TheorySpaces.EquivariantClasses
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpanTheories

/-!
# Reflection positive theories by classes of equivariant maps

The homotopy pullback (8.9) of Freed–Hopkins for any span, by the maps to `A^γ` themselves: smashing
with `S^{σ-1}` changes neither the classes of equivariant maps nor their restrictions.

## Main results

* `FurtherNotions.TheorySpaces.exists_equiv_spanTheories`: which classes of maps to `A^γ` and of
  positive theories come from the pullback.
-/

open CategoryTheory CartesianMonoidalCategory Opposite GSpectrum Supplements

noncomputable section

namespace FurtherNotions.TheorySpaces

/-- **The right square of (8.9), by classes of equivariant maps to `A^γ`.**  The classes of
equivariant maps to `A^γ` are those of the maps smashed with `S^{σ-1}`, naturally in the source. So
read, a class `u` of maps `B → A^γ` and a class `p` of positive theories come from one component of
the homotopy pullback exactly when the restriction of `u` along `C → B` has the Hermitian theory of
`p`. -/
theorem exists_equiv_spanTheories (A : SequentialSpectrum.{0}) :
    ∃ e : ∀ X : GSpectrum.{0} ℤˣ, BorelHomotopyClasses X (gammaTwist ((trivial ℤˣ).obj A)) ≃
        SSet.π₀ (equivariantMaps (deltaTwistFunctor.obj X) (barStarTwist A)),
      (∀ {X X' : GSpectrum.{0} ℤˣ} (f : X' ⟶ X)
          (u : BorelHomotopyClasses X (gammaTwist ((trivial ℤˣ).obj A))),
        e X' ((toBorelHomotopyCategory ℤˣ).map f ≫ u) =
          SSet.mapπ₀ (equivariantMaps.map (deltaTwistFunctor.map f) (𝟙 _)) (e X u)) ∧
      ∀ (D : PositivitySpan signLoopFunctor)
        (u : BorelHomotopyClasses D.bulk (gammaTwist ((trivial ℤˣ).obj A)))
        (p : SSet.π₀ (positiveTheories D.positive.loop A)),
        (∃ x : SSet.π₀ ((spanTheories A).obj (op D)).left,
          SSet.mapπ₀ (((spanTheories A).obj (op D)).hom ≫ fst _ _) x = e D.bulk u ∧
            SSet.mapπ₀ (((spanTheories A).obj (op D)).hom ≫ snd _ _) x = p) ↔
          SSet.mapπ₀ (equivariantMaps.map (𝟙 _) (familyEval A))
              (e D.boundary ((toBorelHomotopyCategory ℤˣ).map D.incl ≫ u)) =
            SSet.mapπ₀ (positiveMaps.toFamily D.positive.loop A ≫ equivariantMaps.map
              (deltaTwistFunctor.map D.proj ≫ deltaEval D.positive) (𝟙 _)) p := by
  let F := ReflectionComparison.hoDelta
  let Q := toBorelHomotopyCategory ℤˣ
  let Y := gammaTwist ((trivial ℤˣ).obj A)
  have hF : F.FullyFaithful := .ofFullyFaithful _
  let e (X : GSpectrum.{0} ℤˣ) : BorelHomotopyClasses X Y ≃
      SSet.π₀ (equivariantMaps (deltaTwistFunctor.obj X) (barStarTwist A)) :=
    (hF.homEquiv (X := Q.obj X) (Y := Q.obj Y)).trans (equivariantClassesEquiv _ _)
  have he : ∀ {X X' : GSpectrum.{0} ℤˣ} (f : X' ⟶ X) (u : BorelHomotopyClasses X Y),
      e X' (Q.map f ≫ u) =
        SSet.mapπ₀ (equivariantMaps.map (deltaTwistFunctor.map f) (𝟙 _)) (e X u) := by
    refine fun {X X'} f u => (congrArg (equivariantClassesEquiv _ _) ?_).trans
      (equivariantClassesEquiv_map (deltaTwistFunctor.map f) (𝟙 (barStarTwist A)) (F.map u))
    have h : F.map (Q.map f) = Q.map (deltaTwistFunctor.map f) := (Category.id_comp _).trans rfl
    refine (F.map_comp _ _).trans ((congrArg (· ≫ F.map u) h).trans (congrArg (Q.map _ ≫ ·) ?_))
    exact (Category.comp_id _).symm.trans (congrArg (F.map u ≫ ·) (Q.map_id _).symm)
  refine ⟨e, he, fun D u p => ?_⟩
  have hu : SSet.mapπ₀ (equivariantMaps.map (𝟙 _) (familyEval A))
      (e D.boundary (Q.map D.incl ≫ u)) = SSet.mapπ₀
        (equivariantMaps.map (deltaTwistFunctor.map D.incl) (familyEval A)) (e D.bulk u) := by
    rw [he, ← SSet.mapπ₀_comp_apply, ← equivariantMaps.map_comp, Category.id_comp, Category.id_comp]
  refine Iff.trans ⟨?_, fun h => ?_⟩ (Eq.congr_left hu).symm
  · rintro ⟨x, h₁, h₂⟩
    rw [← h₁, ← h₂]
    obtain ⟨x, rfl⟩ := x.mk_surjective
    exact (exists_spanTheories_vertex_iff A D _ _).1 ⟨x, rfl⟩
  · generalize e D.bulk u = r at h
    obtain ⟨r, rfl⟩ := r.mk_surjective
    obtain ⟨p, rfl⟩ := p.mk_surjective
    obtain ⟨x, hx⟩ := (exists_spanTheories_vertex_iff A D r p).2 h
    refine ⟨SSet.π₀.mk x, ?_, ?_⟩ <;>
      exact (SSet.mapπ₀_comp_apply _ _ _).trans (congrArg (SSet.mapπ₀ _ ∘ SSet.π₀.mk) hx)

end FurtherNotions.TheorySpaces
