/-
An anticommuting cube whose edge maps are signed Khovanov edge maps has Khovanov homology.
-/
import Canon.Lemmas.FoamCategories.Sl2.CubeSigns

/-!
# Signed cubes over the integers

Let `D` be a diagram and `M` an integral matrix on its enhanced states which squares to zero and
which is, edge by edge, a sign times the Khovanov edge map, after changing the signs of some basis
vectors.  By `FoamCat.Sl2.sign_antisymm_of_sq_eq_zero` the edge signs anticommute, so they are gauge
equivalent to the standard ones and `M` is conjugate to the Khovanov differential by a diagonal
matrix of signs.

This is how the complex of a diagram in a foam category, whose edge maps are only known up to
sign, is compared with Khovanov's complex.

## Main results

* `FoamCat.CubeComparison.exists_signs_incidence`: `M` is conjugate to the Khovanov differential.
* `FoamCat.CubeComparison.nonempty_linearEquiv_bracketHomology`: a complex with such a matrix has
  the homology of the Khovanov bracket.
-/

namespace FoamCat

namespace CubeComparison

open KhovanovB KhovanovB.CubeCommutes Function

variable (D : Diagram.PD)

/-- An integral matrix on enhanced states that squares to zero and is a signed sum of the unsigned
Khovanov edge maps, with the signs of the basis vectors changed by `θ`, is conjugate to the
Khovanov incidence matrix by signs. -/
theorem exists_signs_incidence (M : EnhancedState D → EnhancedState D → ℤ)
    (a : D.State → D.Crossing → ℤ) (θ : EnhancedState D → ℤ)
    (ha : ∀ s c, s c = false → a s c * a s c = 1) (hθ : ∀ x, θ x * θ x = 1)
    (hM : ∀ x y, M x y = θ x * θ y * ∑ c, a x.state c *
      edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c x y)
    (hsq : ∀ x z, ∑ y, M x y * M y z = 0) :
    ∃ ζ : EnhancedState D → ℤ, (∀ x, ζ x * ζ x = 1) ∧
      ∀ x y, M x y * ζ y = ζ x * incidence D x y := by
  classical
  have hθ0 : ∀ x, θ x ≠ 0 := fun x h => by simpa [h] using hθ x
  have hsq' : ∀ x z, ∑ y, Sl2.signedCube D a x y * Sl2.signedCube D a y z = 0 := by
    intro x z
    have h1 : θ x * θ z * ∑ y, Sl2.signedCube D a x y * Sl2.signedCube D a y z = 0 := by
      rw [← hsq x z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hM, Sl2.signedCube]
      linear_combination -(θ x * θ z * (∑ k, a x.state k *
        edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D k x y) * (∑ k, a y.state k *
          edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D k y z)) * hθ y
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (hθ0 x) (hθ0 z))
  have hanti := fun (s : D.State) (c c' : D.Crossing) (hne : c ≠ c') (hc : s c = false)
      (hc' : s c' = false) => Sl2.sign_antisymm_of_sq_eq_zero D.isPlanar a hsq' s hne hc hc'
  obtain ⟨η, hη, hg⟩ := CubeGauge.exists_gauge (fun s c => if s c = false then a s c else 1)
    (fun s c => by by_cases h : s c = false <;> simp [h, ha s c]) fun s c c' hne hc hc' => by
      simp only [hc, hc', update_of_ne hne, update_of_ne (Ne.symm hne), if_true]
      exact hanti s c c' hne hc hc'
  refine ⟨fun x => θ x * η x.state, fun x => ?_, fun x y => ?_⟩
  · linear_combination (η x.state * η x.state) * hθ x + hη x.state
  · rw [hM, incidence, KhovanovB.cubeIncidence, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h0 : edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c x y = 0
    · simp [h0]
    · obtain ⟨hc, hy, -⟩ : x.state c = false ∧ y.state = update x.state c true ∧ True := by
        by_contra hcon
        exact h0 (if_neg fun h => hcon ⟨h.1, h.2.1, trivial⟩)
      have h1 := hg x.state c hc
      rw [if_pos hc, show CubeCommutes.edgeSign x.state c = KhovanovB.edgeSign x.state c from rfl,
        ← hy] at h1
      linear_combination
        (θ x * θ y * θ y * η y.state * edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c x y)
            * h1 +
          (θ x * η x.state * KhovanovB.edgeSign x.state c * η y.state * η y.state *
            edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c x y) * hθ y +
          (θ x * η x.state * KhovanovB.edgeSign x.state c *
            edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c x y) * hη y.state

/-- A complex which a linear injection carries to the enhanced states of `D`, so that its
differential becomes a matrix `M` as in `exists_signs_incidence` and its terms in the two relevant
bidegrees become the pieces of the bracket, has the homology of the Khovanov bracket. -/
theorem nonempty_linearEquiv_bracketHomology {C : Type*} [AddCommGroup C] [Module ℤ C]
    (d : C →ₗ[ℤ] C) (Φ : C →ₗ[ℤ] (EnhancedState D → ℤ)) (hΦ : Injective Φ)
    (M : EnhancedState D → EnhancedState D → ℤ)
    (a : D.State → D.Crossing → ℤ) (θ : EnhancedState D → ℤ)
    (ha : ∀ s c, s c = false → a s c * a s c = 1) (hθ : ∀ x, θ x * θ x = 1)
    (hM : ∀ x y, M x y = θ x * θ y * ∑ c, a x.state c *
      edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c x y)
    (hsq : ∀ x z, ∑ y, M x y * M y z = 0)
    (hd : ∀ v y, Φ (d v) y = ∑ x, Φ v x * M x y)
    (i j : ℤ) (A B : Submodule ℤ C) (hA : A.map Φ = bracketPiece ℤ D i j)
    (hB : B.map Φ = bracketPiece ℤ D (i - 1) j) :
    Nonempty (Submodule.subquotient (LinearMap.ker d ⊓ A) (B.map d) ≃+
      bracketHomology ℤ D i j) := by
  obtain ⟨ζ, hζ, hc⟩ := exists_signs_incidence D M a θ ha hθ hM hsq
  obtain ⟨J, hJ⟩ : ∃ J : C →ₗ[ℤ] (EnhancedState D → ℤ), ∀ v x, J v x = ζ x * Φ v x :=
    ⟨{ toFun := fun v x => ζ x * Φ v x
       map_add' := fun v w => by funext x; simp [mul_add]
       map_smul' := fun r v => by
        funext x
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }, fun _ _ => rfl⟩
  have hJinj : Injective J := fun v w h => hΦ <| funext fun x => by
    have h1 := congrFun h x
    rw [hJ, hJ] at h1
    linear_combination ζ x * h1 - (Φ v x - Φ w x) * hζ x
  have hJd : ∀ v, differential ℤ D (J v) = J (d v) := by
    intro v
    funext y
    rw [differential_apply, hJ, hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hJ, Int.cast_id]
    linear_combination -(Φ v x) * hc x y
  have hpiece : ∀ (P : Submodule ℤ C) (k : ℤ), P.map Φ = bracketPiece ℤ D k j →
      P.map J = bracketPiece ℤ D k j := by
    intro P k hP
    ext f
    constructor
    · rintro ⟨v, hv, rfl⟩ x hx
      rw [hJ] at hx
      exact (hP ▸ Submodule.mem_map_of_mem hv : Φ v ∈ bracketPiece ℤ D k j) x
        (right_ne_zero_of_mul hx)
    · intro hf
      have h1 : (fun x => ζ x * f x) ∈ bracketPiece ℤ D k j :=
        fun x hx => hf x (right_ne_zero_of_mul hx)
      rw [← hP] at h1
      obtain ⟨v, hv, hvf⟩ := h1
      refine ⟨v, hv, funext fun x => ?_⟩
      rw [hJ, hvf]
      linear_combination f x * hζ x
  have key := Submodule.nonempty_subquotient_linearEquiv_of_injective (differential ℤ D) d J
    hJinj hJd A B
  rw [hpiece A i hA, hpiece B (i - 1) hB] at key
  obtain ⟨e⟩ := key
  exact ⟨⟨e.toEquiv, e.map_add'⟩⟩

end CubeComparison

end FoamCat
