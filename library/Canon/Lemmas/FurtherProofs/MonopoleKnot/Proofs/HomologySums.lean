import Canon.Lemmas.MonopoleFloer.HomologySum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.ChernValueExists
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Sums of homology groups without the summands that vanish

* `FurtherProofs.MonopoleKnot.hasChernValue_of_sameClassOn`: the value depends only on the class
  of the surface.
* `FurtherProofs.MonopoleKnot.nonempty_directSum_equiv`: summands that are zero may be left out.
* `FurtherProofs.MonopoleKnot.isHomologySum_of_subset`: structures whose groups vanish may be
  left out of the sum.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open Set Topology Function MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (SameClassOn)
open PropertyP (IsCircleMap)

section Values

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y} {θ η : Y → ℂ} {a : ℤ}

/-- The value depends only on the class of the surface. -/
theorem hasChernValue_of_sameClassOn (h : HasChernValue o s θ a) (hη : IsCircleMap η)
    (hs : SameClassOn univ θ η) : HasChernValue o s η a := by
  obtain ⟨f, hf, he⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, hθ, hθ1, -⟩ := id h
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => (2 * Real.pi)⁻¹ * f y := by
    refine Manifold.contMDiff_of_contMDiff_exp (𝓡 3)
      (continuous_const.mul (continuousOn_univ.1 hf))
      ((hη.mul (IsCircleMap.star ⟨hθ, hθ1⟩)).contMDiff.congr fun y => ?_)
    have h2 : θ y * (starRingEnd ℂ) (θ y) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ1, one_pow, Complex.ofReal_one]
    rw [he y (mem_univ y), mul_right_comm (θ y), h2, one_mul]
    congr 1
    push_cast
    field_simp
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f := ((contMDiff_const (c := 2 * Real.pi)).mul h1).congr
    fun y => (mul_inv_cancel_left₀ (by positivity) (f y)).symm
  have h3 := hasChernValue_mul h (hasChernValue_exp o s h2)
  rwa [add_zero, show (fun y => θ y * Complex.exp (f y * .I)) = η from
    funext fun y => (he y (mem_univ y)).symm] at h3

end Values

/-- Summands that are zero may be left out. -/
theorem nonempty_directSum_equiv {ι κ : Type*} {β : ι → Type*} [∀ i, AddCommGroup (β i)] {e : κ → ι}
    (he : Injective e) (h : ∀ i ∉ range e, Subsingleton (β i)) :
    Nonempty ((⨁ k, β (e k)) ≃+ ⨁ i, β i) := by
  classical
  let f : (⨁ k, β (e k)) →+ ⨁ i, β i := DirectSum.toAddMonoid fun k => DirectSum.of β (e k)
  have hf : ∀ x k, f x (e k) = x k := fun x k => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of l x =>
      rw [DirectSum.toAddMonoid_of]
      by_cases hlk : l = k
      · subst hlk
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ fun h => hlk (he h).symm,
          DirectSum.of_eq_of_ne _ _ _ fun h => hlk h.symm]
    | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply]
  refine ⟨.ofBijective f ⟨fun x y hxy => DFinsupp.ext fun k => ?_, fun y => ?_⟩⟩
  · rw [← hf x k, hxy, hf y k]
  · induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero f⟩
    | of i y =>
      by_cases hi : i ∈ range e
      · obtain ⟨k, rfl⟩ := hi
        exact ⟨DirectSum.of _ k y, DirectSum.toAddMonoid_of _ _ _⟩
      · have := h i hi
        exact ⟨0, by rw [map_zero, Subsingleton.elim y 0, map_zero]⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add f a b⟩

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- Structures whose groups vanish may be left out of the sum. -/
theorem isHomologySum_of_subset {A B : Set (Manifold.VectorFieldClass (𝓡 3) Y)} (hBA : B ⊆ A)
    {V : ModuleCat.{0} ℤ} (hV : IsHomologySum oY A V) (h : ∀ s ∈ A, s ∉ B →
      ∀ {X : ModuleCat.{0} ℤ[X]}, IsCheckHomology oY s X → Subsingleton X) :
    IsHomologySum oY B V := by
  obtain ⟨X, hX, ⟨e⟩⟩ := hV
  obtain ⟨f⟩ := nonempty_directSum_equiv (β := fun s : A => X s) (inclusion_injective hBA)
    fun s hs => h s s.2 (fun hsB => hs ⟨⟨s, hsB⟩, rfl⟩) (hX s)
  exact ⟨fun s => X (inclusion hBA s), fun s => hX (inclusion hBA s),
    ⟨(f.trans e.toAddEquiv).toIntLinearEquiv⟩⟩

end FurtherProofs.MonopoleKnot
