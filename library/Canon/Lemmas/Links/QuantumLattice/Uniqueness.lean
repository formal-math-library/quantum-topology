/-
The universal property of the quasi-local algebra.
-/
import Canon.Lemmas.Quantum.Lattice.OnSiteAction

/-!
# The universal property of the quasi-local algebra

Star homomorphisms of the algebras of all finite volumes that are compatible with the inclusions of
volumes extend to exactly one star homomorphism of the quasi-local algebra. So a lattice system has
only one quasi-local algebra, up to a unique isomorphism.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.existsUnique_starAlgHom`: the extension.
* `Quantum.Lattice.IsQuasiLocalAlgebra.existsUnique_starAlgEquiv`: the isomorphism.
-/

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {κ : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] B}

/-- **Compatible star homomorphisms of the finite volumes extend to the quasi-local algebra.** -/
theorem existsUnique_starAlgHom (hι : IsQuasiLocalAlgebra d ι)
    (hκ : ∀ {X Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X), κ Λ (includeOp h a) = κ X a) :
    ∃! f : A →⋆ₐ[ℂ] B, ∀ X a, f (ι X a) = κ X a := by
  -- the graph is the closure of the union of the graphs over the finite volumes
  set S : Finset V → StarSubalgebra ℂ (A × B) := fun X => ((ι X).prod (κ X)).range
  have hS : Directed (· ≤ ·) S := Monotone.directed_le fun X Λ h => by
    rintro _ ⟨a, rfl⟩
    exact ⟨includeOp h a, Prod.ext (hι.apply_includeOp h a) (hκ h a)⟩
  set C := (⨆ X, S X).topologicalClosure
  have hmem : ∀ X a, (ι X a, κ X a) ∈ C := fun X a =>
    StarSubalgebra.le_topologicalClosure _ (le_iSup S X ⟨a, rfl⟩)
  have hC : IsClosed (C : Set (A × B)) := StarSubalgebra.isClosed_topologicalClosure _
  have := hC.completeSpace_coe
  let p : C →⋆ₐ[ℂ] A := (StarAlgHom.fst ℂ A B).comp C.subtype
  have hp : ∀ z, ‖p z‖ = ‖z‖ := fun ⟨z, hz⟩ => by
    refine closure_minimal (t := {z : A × B | ‖z.1‖ = ‖z‖}) ?_ (isClosed_eq (by fun_prop)
      (by fun_prop)) hz
    rw [StarSubalgebra.coe_iSup_of_directed hS]
    rintro _ ⟨_, ⟨X, rfl⟩, a, rfl⟩
    refine (max_eq_left ?_).symm
    show ‖κ X a‖ ≤ ‖ι X a‖
    rw [NonUnitalStarAlgHom.norm_map (ι X) (hι.injective X)]
    exact NonUnitalStarAlgHom.norm_apply_le (κ X) a
  have hpi : Isometry p := AddMonoidHomClass.isometry_of_norm p hp
  have hps : Function.Surjective p := Set.range_eq_univ.1 <| hpi.isClosedEmbedding.isClosed_range
    |>.closure_eq.symm.trans (hι.dense.mono fun x hx => by
      obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨⟨_, hmem X a⟩, rfl⟩).closure_eq
  let e := StarAlgEquiv.ofBijective p ⟨hpi.injective, hps⟩
  have he : ∀ X a, ((StarAlgHom.snd ℂ A B).comp C.subtype).comp (e.symm : A →⋆ₐ[ℂ] C) (ι X a) =
      κ X a := fun X a => by
    show (e.symm (e ⟨_, hmem X a⟩) : A × B).2 = κ X a
    rw [StarAlgEquiv.symm_apply_apply]
  exact ⟨_, he, fun g hg => hι.hom_ext fun X a => (hg X a).trans (he X a).symm⟩

/-- **A lattice system has only one quasi-local algebra.** -/
theorem existsUnique_starAlgEquiv (hι : IsQuasiLocalAlgebra d ι) (hκ : IsQuasiLocalAlgebra d κ) :
    ∃! e : A ≃⋆ₐ[ℂ] B, ∀ X a, e (ι X a) = κ X a := by
  obtain ⟨f, hf, -⟩ := hι.existsUnique_starAlgHom hκ.apply_includeOp
  obtain ⟨g, hg, -⟩ := hκ.existsUnique_starAlgHom hι.apply_includeOp
  refine ⟨StarAlgEquiv.ofStarAlgHom f g (hι.hom_ext fun X a => ?_) (hκ.hom_ext fun X a => ?_), hf,
    fun e he => StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.hom_ext
      (f := (e : A →⋆ₐ[ℂ] B)) (g := f) fun X a => (he X a).trans (hf X a).symm) a⟩
  · simp [hf, hg]
  · simp [hf, hg]

end Quantum.Lattice.IsQuasiLocalAlgebra
