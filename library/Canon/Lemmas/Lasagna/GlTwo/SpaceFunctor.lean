/-
The values of isotopies in a link homology of space.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SphereInvariant
import Canon.Lemmas.Lasagna.DiffeoIsotopy.TurnLoops
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.TrackFacts

/-!
# A link homology in space as a functor on isotopies

A link homology in space sends an isotopy to the map of its track, which keeps both degrees.
These values do not see the point at infinity and forget full turns.

## Main definitions and results

* `Lasagna.GlTwo.QuantumSpace`: homology with its quantum decomposition, and maps keeping it;
* `Lasagna.GlTwo.spaceFunctor`, `Lasagna.GlTwo.spaceFunctor_map_eq`;
* `Lasagna.GlTwo.sphereBlind_spaceFunctor`, `Lasagna.GlTwo.forgetsTurns_spaceFunctor`.
-/

open scoped Manifold ContDiff Real
open Knot CategoryTheory

noncomputable section

namespace Lasagna.GlTwo

variable {k : Type} [Field k]

/-- Homology in every homological degree with its quantum parts. -/
structure QuantumSpace (k : Type) [Field k] where
  /-- The homology in a homological degree. -/
  space : ℤ → ModuleCat.{0} k
  /-- The part of a quantum degree. -/
  part : ∀ h, ℤ → Submodule k (space h)

instance : Category (QuantumSpace k) where
  Hom X Y := {f : ∀ h, X.space h →ₗ[k] Y.space h // ∀ h j, (X.part h j).map (f h) ≤ Y.part h j}
  id X := ⟨fun _ => LinearMap.id, fun h j => (Submodule.map_id _).le⟩
  comp f g := ⟨fun h => g.1 h ∘ₗ f.1 h, fun h j =>
    (Submodule.map_comp _ _ _).le.trans ((Submodule.map_mono (f.2 h j)).trans (g.2 h j))⟩

theorem QuantumSpace.hom_ext {X Y : QuantumSpace k} {f g : X ⟶ Y} (e : ∀ h, f.1 h = g.1 h) :
    f = g :=
  Subtype.ext (funext e)

variable (A : SpaceTheory k) {n : ℕ}

/-- The chosen track of an isotopy. -/
def isotopyTrack {M M' : Link (𝓡 3) R3 n} (f : M.Isotopy M') :
    LinkCobordism (⟨n, M⟩ : SpaceLink).2 (⟨n, M'⟩ : SpaceLink).2 :=
  f.track (Equiv.refl _) fun _ _ => rfl

theorem isTrackOf_isotopyTrack {M M' : Link (𝓡 3) R3 n} (f : M.Isotopy M') :
    (isotopyTrack f).IsTrackOf f :=
  f.isTrackOf_track _ _

/-- Isotopies that are isotopic in the sphere have tracks with one map. -/
theorem map_track_eq {M M' : Link (𝓡 3) R3 n} {f g : M.Isotopy M'}
    (hfg : f.toSphere.IsIsotopic g.toSphere)
    {S T : LinkCobordism (⟨n, M⟩ : SpaceLink).2 (⟨n, M'⟩ : SpaceLink).2} (hS : S.IsTrackOf f)
    (hT : T.IsTrackOf g) : A.map S = A.map T :=
  A.map_toSphere' f g S T hS hT hfg

/-- The functor on isotopies of the link homology. -/
def spaceFunctor : Link.IsotopyFunctor (𝓡 3) R3 n (QuantumSpace k) where
  obj M := ⟨A.space ⟨n, M⟩, A.part ⟨n, M⟩⟩
  map f := ⟨A.map (isotopyTrack f), fun h j => by
    simpa [eulerCharacteristic_track (isTrackOf_isotopyTrack f)]
      using A.map_part' (isotopyTrack f) h j⟩
  map_eq h := QuantumSpace.hom_ext fun i => congrFun
    (map_track_eq A (isIsotopic_toSphere h) (isTrackOf_isotopyTrack _)
      (isTrackOf_isotopyTrack _)) i
  map_refl M := QuantumSpace.hom_ext fun i =>
    (congrFun (map_track_eq A (isIsotopic_self _) (isTrackOf_isotopyTrack _)
      (isTrackOf_cylinder M)) i).trans (A.map_cylinder' ⟨n, M⟩ i)
  map_trans f g := QuantumSpace.hom_ext fun i =>
    (congrFun (map_track_eq A (isIsotopic_self _) (isTrackOf_isotopyTrack _)
      (isTrackOf_stack (isTrackOf_isotopyTrack f)
        (isTrackOf_isotopyTrack g))) i).trans (A.map_stack' _ _ i)

/-- The value of an isotopy is the map of each of its tracks. -/
theorem spaceFunctor_map_eq {M M' : Link (𝓡 3) R3 n} (f : M.Isotopy M')
    {S : LinkCobordism (⟨n, M⟩ : SpaceLink).2 (⟨n, M'⟩ : SpaceLink).2} (hS : S.IsTrackOf f)
    (h : ℤ) : ((spaceFunctor A).map f).1 h = A.map S h :=
  congrFun (map_track_eq A (isIsotopic_self _) (isTrackOf_isotopyTrack f) hS) h

theorem sphereBlind_spaceFunctor : SphereBlind (spaceFunctor A (n := n)) := fun _ _ hfg =>
  QuantumSpace.hom_ext fun i => congrFun
    (map_track_eq A hfg (isTrackOf_isotopyTrack _) (isTrackOf_isotopyTrack _)) i

theorem turn_eq_axisTurn (θ : ℝ) (x : R3) : turn θ x = axisTurn θ x := by
  ext i
  fin_cases i <;> simp [turn, axisTurn, blockMap_apply, turnColumn, turnColumn', axisVec] <;> ring

/-- One full turn from any multiple of a full turn has the identity as value. -/
theorem segTo_full_turn (M : Link (𝓡 3) R3 n) (m : ℤ) :
    (spaceFunctor A).segTo (turnMotion.isLinkFamily_move M) (2 * π * m) (2 * π * (m + 1 : ℤ))
      (turnMotion_move_int M m) (turnMotion_move_int M (m + 1)) = 𝟙 _ := by
  rw [Link.IsotopyFunctor.segTo_eq_map]
  set f := Link.Isotopy.alongTo (turnMotion.isLinkFamily_move M) (turnMotion_move_int M m)
    (turnMotion_move_int M (m + 1)) with hf
  let θ : ℝ → ℝ := fun t => Link.Isotopy.profile t * (2 * π)
  have hθ : ∀ t y, axisTurn (2 * π * m + Link.Isotopy.profile t •
      (2 * π * (m + 1 : ℤ) - 2 * π * m)) y = turn (θ t) y := fun t y => by
    rw [← turn_eq_axisTurn]
    have e : (2 * π * m + Link.Isotopy.profile t • (2 * π * (m + 1 : ℤ) - 2 * π * m)) =
        θ t + m * (2 * π) := by
      simp only [θ, smul_eq_mul]
      push_cast
      ring
    rw [e, turn, turn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  refine QuantumSpace.hom_ext fun i => ?_
  refine A.map_turn' (L := ⟨n, M⟩) θ (isotopyTrack f)
    ⟨Link.Isotopy.contDiff_profile.mul contDiff_const, ⟨1 / 6, by norm_num,
      fun t ht => by simp [θ, Link.Isotopy.profile_of_le (by linarith : t ≤ 1 / 3)],
      fun t ht => by simp [θ, Link.Isotopy.profile_of_ge (by linarith : 2 / 3 ≤ t)]⟩,
      fun t x => ?_⟩ i
  rw [(isTrackOf_isotopyTrack f).2 t x]
  simp only [Link.mem_carrier, Set.mem_image, hf, Link.Isotopy.alongTo_apply,
    SpaceMotion.move_apply]
  constructor
  · rintro ⟨j, s, rfl⟩
    exact ⟨M j s, ⟨j, s, rfl⟩, (hθ t _).symm⟩
  · rintro ⟨_, ⟨j, s, rfl⟩, rfl⟩
    exact ⟨j, s, hθ t _⟩

theorem forgetsTurns_spaceFunctor : ForgetsTurns (spaceFunctor A (n := n)) := by
  have key : ∀ (M : Link (𝓡 3) R3 n) (m : ℤ) (h₀ : turnMotion.move M (2 * π * (0 : ℤ)) = M),
      (spaceFunctor A).segTo (turnMotion.isLinkFamily_move M) (2 * π * (0 : ℤ)) (2 * π * m) h₀
        (turnMotion_move_int M m) = 𝟙 _ := by
    intro M m h₀
    induction m using Int.induction_on with
    | zero => exact Link.IsotopyFunctor.segTo_self _ _ h₀
    | succ p ih =>
      rw [← (spaceFunctor A).segTo_comp _ h₀ (turnMotion_move_int M p)
        (turnMotion_move_int M (p + 1)), ih, Category.id_comp]
      exact segTo_full_turn A M p
    | pred p ih =>
      have e : -(p : ℤ) - 1 + 1 = -p := by ring
      have h1 := segTo_full_turn A M (-(p : ℤ) - 1)
      simp only [e] at h1
      have h2 := (spaceFunctor A).segTo_comp (turnMotion.isLinkFamily_move M) h₀
        (turnMotion_move_int M (-(p : ℤ) - 1)) (turnMotion_move_int M (-p))
      rw [h1, Category.comp_id, ih] at h2
      exact h2
  intro M m h₀ h₁
  simpa using key M m (by simpa using h₀)

end Lasagna.GlTwo

end
