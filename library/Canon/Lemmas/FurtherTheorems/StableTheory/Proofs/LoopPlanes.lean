/-
Chains of surgeries on circles over a space in which the four-manifold keeps its closed curves.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.Invariants
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.BoundingTurn
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.LoopSteps

/-!
# Surgeries on circles as sums with planes

If a closed curve of a connected four-manifold is contractible as soon as it is so in `K`, every
surgery on a circle over `K` is a sum with `S² × S²` or with two projective planes, and the new
manifold has the same property.  Where turns bound, two such manifolds which have common surgeries
and one Euler characteristic are stably diffeomorphic.

## Main results

* `FurtherTheorems.StableTheory.IsLoopStep.isPlanesSum`: one surgery.
* `FurtherTheorems.StableTheory.isStablyDiffeomorphic_of_join`: the stable diffeomorphism.
-/

open Set Function Topology Metric
open HandleCalculus.Wall AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

variable {K : Type*} [TopologicalSpace K] {A B C : FourOver K}

/-- Closed curves which are null in `K` are contractible. -/
def InjectiveOnLoops {X : Type*} [TopologicalSpace X] (f : C(X, K)) : Prop :=
  ∀ γ : C(Circle, X), (f.comp γ).Nullhomotopic → γ.Nullhomotopic

/-- The core of a circle tube is the circle of its parametrisation. -/
theorem range_coreMap {Z : ClosedFour} (T : CircleModel → Z.carrier) :
    (range fun θ => T (0, θ)) = circleCore T := by
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨(0, θ), rfl, rfl⟩
  · rintro ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
    exact ⟨θ, rfl⟩

/-- A surgery on a circle over `K` keeps the property that closed curves null in `K` are
contractible. -/
theorem IsLoopStep.injectiveOnLoops [ConnectedSpace A.space.carrier] (h : IsLoopStep A B)
    (hA : InjectiveOnLoops A.map) : InjectiveOnLoops B.map := by
  obtain ⟨T, F, h, e, hs⟩ := h
  intro γ hγ
  obtain ⟨γ₀, H, -, hH0, hH1⟩ := exists_homotopy_apply e isClosed_empty (fun _ => notMem_empty _)
    (δ := γ) fun _ => notMem_empty _
  let γ₁ : C(Circle, B.space.carrier) := ⟨fun θ => H (1, θ), by fun_prop⟩
  have h01 : γ.Homotopic γ₁ := ⟨⟨H, hH0, fun _ => rfl⟩⟩
  obtain ⟨y, hy⟩ := hγ
  have hn := hA γ₀ ⟨y, ((hs γ₀ γ₁ (fun θ => (hH1 θ).1) fun θ => (hH1 θ).2).trans
    ((ContinuousMap.Homotopic.refl B.map).comp h01.symm)).trans hy⟩
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) A.space.carrier
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hoff := nullhomotopic_off_core (by simp) e.circleTube.isOpenEmbedding
    (γ := ⟨fun θ => ⟨γ₀ θ, by rw [range_coreMap]; exact (hH1 θ).1⟩, by fun_prop⟩) hn
  obtain ⟨w, hw⟩ := hoff.comp_right (⟨fun z => h z, (continuousOn_exchange e).comp_continuous
    continuous_subtype_val fun z => by rw [← range_coreMap]; exact z.2⟩ :
      C(↥(range fun θ => T (0, θ))ᶜ, B.space.carrier))
  exact ⟨w, h01.trans (by convert hw using 1; exact ContinuousMap.ext fun θ => (hH1 θ).2)⟩

/-- **A surgery on a circle over `K`** is a sum with `S² × S²` or with two projective planes if
closed curves null in `K` are contractible. -/
theorem IsLoopStep.isPlanesSum [ConnectedSpace A.space.carrier] (h : IsLoopStep A B)
    (hA : InjectiveOnLoops A.map) :
    BordismB.IsSphereProductSum A.space B.space ∨ IsPlanesSum 1 1 A.space B.space := by
  obtain ⟨T, F, h, e, hs⟩ := h
  obtain ⟨S, Q, Q₂, hQ, hS⟩ := exists_planesPairModel
  obtain ⟨r, M, G, k, hr, hM, e'⟩ :=
    e.circleTube.exists_exchange_of_nullhomotopic (hA _ (nullhomotopic_core e hs)) hQ
  have hMB := e'.equiv_target (e.thin hr)
  exact hM.imp (fun h => h.of_equiv_right hMB) fun h => (hS h).congr (BordismB.Equiv.refl _) hMB

/-- A positive diffeomorphism over `K`, as far as closed curves see it. -/
def IsLoopEquiv (A B : FourOver K) : Prop :=
  ∃ φ : A.space.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B.space.carrier,
    A.space.orientation.Preserves B.space.orientation φ ∧ SameOnLoops A.map B.map φ ∅

/-- The inverse of a diffeomorphism over `K`. -/
theorem IsLoopEquiv.symm (h : IsLoopEquiv A B) : IsLoopEquiv B A := by
  obtain ⟨φ, hφ, hs⟩ := h
  exact ⟨φ.symm, hφ.diffeomorph_symm, fun γ δ _ hδ => (hs δ γ (fun _ => notMem_empty _) fun θ => by
    rw [hδ, φ.apply_symm_apply]).symm⟩

/-- A surgery may start from any equivalent four-manifold. -/
theorem IsLoopStep.of_equiv (h : IsLoopStep A B) (hC : IsLoopEquiv A C) : IsLoopStep C B := by
  obtain ⟨φ, hφ, hs⟩ := hC
  obtain ⟨T, F, h, e, hs'⟩ := h
  refine ⟨_, _, _, e.map φ hφ (Diffeomorph.refl (𝓡∂ 4) B.space.carrier ∞)
    fun y => B.space.orientation.preservesAt_id y, fun γ δ hγ hδ => ?_⟩
  let γ' : C(Circle, A.space.carrier) := ⟨fun θ => φ.symm (γ θ), by fun_prop⟩
  exact (hs γ' γ (fun _ => notMem_empty _) fun θ => (φ.apply_symm_apply (γ θ)).symm).symm.trans
    (hs' γ' δ (fun θ ⟨p, hp, hpe⟩ => hγ θ ⟨p, hp, by
      show φ (T p) = γ θ
      rw [hpe]
      exact φ.apply_symm_apply _⟩) hδ)

/-- A surgery on a circle or a diffeomorphism over `K`. -/
def IsLoopMove (A B : FourOver K) : Prop :=
  IsLoopStep A B ∨ IsLoopEquiv A B

/-- **Surgeries on circles are confluent**: four-manifolds with a common origin have common
further surgeries. -/
theorem join_of_reflTransGen (hB : Relation.ReflTransGen IsLoopMove A B)
    (hC : Relation.ReflTransGen IsLoopMove A C) :
    Relation.Join (Relation.ReflTransGen IsLoopMove) B C := by
  refine Relation.church_rosser (fun A B C hB hC => ?_) hB hC
  rcases hB with hB | hB <;> rcases hC with hC | hC
  · obtain ⟨D, hBD, hCD⟩ := hB.exists_diamond hC
    exact ⟨D, .single (.inl hBD), .single (.inl hCD)⟩
  · exact ⟨B, .refl, .single (.inl (hB.of_equiv hC))⟩
  · exact ⟨C, .single (.inl (hC.of_equiv hB)), .refl⟩
  · exact ⟨A, .single (.inr hB.symm), .single (.inr hC.symm)⟩

/-- Where turns bound, a chain of surgeries on circles which are null in `K` adds as many planes
as opposite ones. -/
theorem exists_isPlanesSum_of_reflTransGen [ConnectedSpace A.space.carrier] {x : A.space.carrier}
    (hx : TurnBounds univ x) (hA : InjectiveOnLoops A.map)
    (h : Relation.ReflTransGen IsLoopMove A B) :
    InjectiveOnLoops B.map ∧ ∃ n, IsPlanesSum n n A.space B.space := by
  induction h with
  | refl => exact ⟨hA, 0, _, BordismB.Equiv.refl _, BordismB.Equiv.refl _⟩
  | @tail B C _ hBC ih =>
    obtain ⟨hB, n, hn⟩ := ih
    have := hn.connectedSpace
    rcases hBC with hBC | ⟨φ, hφ, hs⟩
    · refine ⟨hBC.injectiveOnLoops hB, ?_⟩
      rcases hBC.isPlanesSum hB with h | h
      · obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum A.space (isInteriorPoint x)
        exact ⟨1 + n, (planesSum_of_turnBounds hx hW).add (hn.sphereProductSum hW h)⟩
      · exact ⟨n + 1, hn.add h⟩
    · refine ⟨fun γ hγ => ?_, n, hn.congr (BordismB.Equiv.refl _) (equiv_of_diffeomorph φ hφ)⟩
      let γ' : C(Circle, B.space.carrier) := ⟨fun θ => φ.symm (γ θ), by fun_prop⟩
      have hγ' : ∀ θ, γ θ = φ (γ' θ) := fun θ => (φ.apply_symm_apply _).symm
      obtain ⟨y, hy⟩ := hγ
      have h := (hB γ' ⟨y, (hs γ' γ (fun _ => notMem_empty _) hγ').trans hy⟩).comp_right
        (⟨φ, φ.continuous⟩ : C(B.space.carrier, C.space.carrier))
      convert h using 1
      exact ContinuousMap.ext hγ'

/-- **Stable diffeomorphisms from common surgeries**: two connected four-manifolds over `K` in which
turns bound and closed curves null in `K` are contractible, with equal Euler characteristics, are
stably diffeomorphic if they have common further surgeries on circles. -/
theorem isStablyDiffeomorphic_of_join [ConnectedSpace A.space.carrier]
    [ConnectedSpace B.space.carrier] {x : A.space.carrier} {y : B.space.carrier}
    (hx : TurnBounds univ x) (hy : TurnBounds univ y) (hA : InjectiveOnLoops A.map)
    (hB : InjectiveOnLoops B.map)
    (hχ : eulerCharacteristic A.space.carrier = eulerCharacteristic B.space.carrier)
    (h : Relation.Join (Relation.ReflTransGen IsLoopMove) A B) :
    A.space.IsStablyDiffeomorphic B.space := by
  obtain ⟨C, hAC, hBC⟩ := h
  obtain ⟨-, m, hm⟩ := exists_isPlanesSum_of_reflTransGen hx hA hAC
  obtain ⟨-, n, hn⟩ := exists_isPlanesSum_of_reflTransGen hy hB hBC
  obtain rfl : m = n := by
    have := hm.eulerChar_eq.symm.trans hn.eulerChar_eq
    omega
  exact isStablyDiffeomorphic_of_turnBounds hx hy hm hn

end FurtherTheorems.StableTheory

end
