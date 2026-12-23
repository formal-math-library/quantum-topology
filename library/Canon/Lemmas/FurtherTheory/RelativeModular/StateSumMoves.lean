/-
The state sum of modified 6j-symbols under coboundaries and under one move.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Independence
import Canon.Lemmas.SpineCalculus.ColouringClass

/-!
# The state sum under coboundaries and under one move

Two admissible colourings that represent one class, or differ by the coboundary of a function on
the vertices, have the same state sum of modified 6j-symbols, and so have admissible colourings of
one class on two H-triangulations that differ by one isotopy, 2–3 move, lune move or bubble move.

## Main results

* `FurtherTheory.stateSum_eq_of_move`: one isotopy or move.
* `FurtherTheory.stateSum_eq_of_represents`: two colourings of one class.
* `FurtherTheory.stateSum_eq_of_coboundary`: the change of a colouring by a coboundary.
-/

open CategoryTheory MonoidalCategory TuraevViro SpineCalculus RelativeModular
open QuantumHyperbolic (corner)
open scoped Manifold

universe w₁ w v u

namespace FurtherTheory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d b : C → k}
  (hC : IsAmbidextrousSpherical k 𝒞 X d) (hb : IsStateSumWeight k 𝒞 X b)
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}

include hC hb

/-- One isotopy, 2–3 move, lune move or bubble move keeps the state sum of a class. -/
theorem stateSum_eq_of_move {L₁ L₂ : Set M} {H₁ : HTriangulation M L₁} {H₂ : HTriangulation M L₂}
    (h : IsIsotopic H₁ H₂ ∨ Nonempty (TwoThreeHMove H₁ H₂) ∨ Nonempty (LuneHMove H₁ H₂) ∨
      Nonempty (BubbleHMove H₁ H₂)) {φ : FirstCohomologyClass M G}
    {Φ₁ : H₁.Colouring G} {Φ₂ : H₂.Colouring G} (r₁ : Φ₁.Represents φ) (r₂ : Φ₂.Represents φ)
    (hΦ₁ : Φ₁.IsAdmissible X) (hΦ₂ : Φ₂.IsAdmissible X) {ε₁ : H₁.EdgeDirection}
    {ε₂ : H₂.EdgeDirection} {π₁ : H₁.tri.Tet → Equiv.Perm (Fin 4)}
    {π₂ : H₂.tri.Tet → Equiv.Perm (Fin 4)} (hπ₁ : H₁.tri.IsPositiveNumbering o π₁)
    (hπ₂ : H₂.tri.IsPositiveNumbering o π₂) {A₁ A₂ : RepresentativeSystem k 𝒞 X}
    (B₁ : ∀ c ∈ H₁.states Φ₁ ε₁ A₁, H₁.FaceBases k 𝒞 X d c ε₁ π₁)
    (B₂ : ∀ c ∈ H₂.states Φ₂ ε₂ A₂, H₂.FaceBases k 𝒞 X d c ε₂ π₂) :
    H₁.stateSum o d b Φ₁ hΦ₁ ε₁ π₁ hπ₁ A₁ B₁ hC.1 hb =
      H₂.stateSum o d b Φ₂ hΦ₂ ε₂ π₂ hπ₂ A₂ B₂ hC.1 hb := by
  classical
  have hfree := isRankFree_symbolSystem hC hb A₁
  obtain ⟨Ψ₁, Ψ₂, rk₁, rk₂, ha₁, ha₂, hr₁, hr₂, heq⟩ : ∃ (Ψ₁ : H₁.Colouring G)
      (Ψ₂ : H₂.Colouring G) (rk₁ : (toTetComplex H₁ hπ₁).Vertex ↪ ℕ)
      (rk₂ : (toTetComplex H₂ hπ₂).Vertex ↪ ℕ), Ψ₁.IsAdmissible X ∧ Ψ₂.IsAdmissible X ∧
      Ψ₁.Represents φ ∧ Ψ₂.Represents φ ∧
      (toTetComplex H₁ hπ₁).rankedSum rk₁ (symbolSystem hC hb A₁) (toColouring H₁ Ψ₁ hπ₁) =
        (toTetComplex H₂ hπ₂).rankedSum rk₂ (symbolSystem hC hb A₁) (toColouring H₂ Ψ₂ hπ₂) := by
    rcases h with h | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩
    · exact exists_rankedSum_eq_of_isIsotopic _ hC.small φ h hπ₁ hπ₂
    · exact exists_rankedSum_eq_of_twoThreeHMove _ hfree hC.small φ m hπ₁ hπ₂
    · exact exists_rankedSum_eq_of_luneHMove _ hfree hC.small φ m hπ₁ hπ₂
    · exact exists_rankedSum_eq_of_bubbleHMove _ hfree hC.small φ m hπ₁ hπ₂
  rw [stateSum_eq_rankedSum hC hb H₁ Φ₁ hΦ₁ ε₁ hπ₁ A₁ A₁ B₁ rk₁,
    stateSum_eq_rankedSum hC hb H₂ Φ₂ hΦ₂ ε₂ hπ₂ A₂ A₁ B₂ rk₂,
    rankedSum_eq_of_represents _ hC.small hfree φ H₁ π₁ hπ₁ rk₁ Φ₁ Ψ₁ hΦ₁ ha₁ r₁ hr₁, heq,
    rankedSum_eq_of_represents _ hC.small hfree φ H₂ π₂ hπ₂ rk₂ Ψ₂ Φ₂ ha₂ hΦ₂ hr₂ r₂]

variable {L : Set M} {H : HTriangulation M L} {Φ Φ' : H.Colouring G}

/-- Two admissible colourings of one class have the same state sum. -/
theorem stateSum_eq_of_represents {φ : FirstCohomologyClass M G} (hr : Φ.Represents φ)
    (hr' : Φ'.Represents φ) (hΦ : Φ.IsAdmissible X) (hΦ' : Φ'.IsAdmissible X)
    {ε ε' : H.EdgeDirection} {π π' : H.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H.tri.IsPositiveNumbering o π')
    {A A' : RepresentativeSystem k 𝒞 X} (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π)
    (B' : ∀ c ∈ H.states Φ' ε' A', H.FaceBases k 𝒞 X d c ε' π') :
    H.stateSum o d b Φ hΦ ε π hπ A B hC.1 hb = H.stateSum o d b Φ' hΦ' ε' π' hπ' A' B' hC.1 hb :=
  stateSum_eq_of_move hC hb (Or.inl ⟨fun _ => Homeomorph.refl M, Equiv.refl _, 1, continuous_snd,
    rfl, fun t p p' hp => congrArg (H.tri.tetrahedronMap t) (Subtype.ext (funext hp).symm),
    fun t s s' hs => by rw [show s' = s from Subtype.ext (hs.trans Finset.image_id)]; rfl⟩)
    hr hr' hΦ hΦ' hπ hπ' B B'

/-- Two admissible colourings that differ by the coboundary of a function of the points have the
same state sum. -/
theorem stateSum_eq_of_coboundary (c : M → G)
    (h : ∀ t x y, Φ'.value t x y = Φ.value t x y +
      (c (corner H.tri H.quasiRegular.1 t y) - c (corner H.tri H.quasiRegular.1 t x)))
    (hΦ : Φ.IsAdmissible X) (hΦ' : Φ'.IsAdmissible X) {ε ε' : H.EdgeDirection}
    {π π' : H.tri.Tet → Equiv.Perm (Fin 4)} (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H.tri.IsPositiveNumbering o π') {A A' : RepresentativeSystem k 𝒞 X}
    (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π)
    (B' : ∀ c ∈ H.states Φ' ε' A', H.FaceBases k 𝒞 X d c ε' π') :
    H.stateSum o d b Φ hΦ ε π hπ A B hC.1 hb =
      H.stateSum o d b Φ' hΦ' ε' π' hπ' A' B' hC.1 hb := by
  obtain ⟨φ, hφ⟩ := exists_represents Φ
  refine stateSum_eq_of_represents hC hb hφ ?_ hΦ hΦ' hπ hπ' B B'
  obtain ⟨ψ, rfl, rfl⟩ := exists_cocycleColouring_eq hφ
  rw [show Φ' = cocycleColouring H (ψ.gauge c) from colouring_ext h]
  exact cocycleColouring_represents H (ψ.toClass_gauge c)

end FurtherTheory
