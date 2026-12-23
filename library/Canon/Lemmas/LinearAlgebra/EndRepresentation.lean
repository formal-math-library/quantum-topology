/-
Representations of an endomorphism algebra whose commutant is diagonal.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Representations of an endomorphism algebra

A representation of the algebra of all endomorphisms of a vector space is a sum of copies of that
space.  If the operators that commute with it are diagonal in one basis, there is one copy only.

## Main results

* `Module.End.finiteDimensional_of_algHom`: a space with a representation of finite dimension has
  finite dimension.
* `Module.End.exists_equiv_conj_eq`: the representation is the conjugation by an isomorphism.
-/

/-- An algebra homomorphism that vanishes on the kernel of a surjective one factors through it. -/
theorem AlgHom.exists_apply_eq_of_surjective {R A B C : Type*} [CommRing R] [Ring A] [Ring B]
    [Ring C] [Algebra R A] [Algebra R B] [Algebra R C] {f : A →ₐ[R] B}
    (hf : Function.Surjective f) {g : A →ₐ[R] C} (h : ∀ x, f x = 0 → g x = 0) :
    ∃ l : B →ₐ[R] C, ∀ x, l (f x) = g x := by
  let l : B →+* C := f.toRingHom.liftOfSurjective hf ⟨g.toRingHom, h⟩
  have hl : ∀ x, l (f x) = g x := RingHom.liftOfSurjective_comp_apply _ hf _
  exact ⟨{ toRingHom := l, commutes' := fun c => by simpa using hl (algebraMap R A c) }, hl⟩

namespace Module.End

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (f : Module.End k V →ₐ[k] Module.End k W)

include f in
/-- A vector space whose endomorphisms act on a non-zero space of finite dimension has finite
dimension. -/
theorem finiteDimensional_of_algHom [Nontrivial W] [FiniteDimensional k W] :
    FiniteDimensional k V := by
  by_contra h
  have hV : Cardinal.aleph0 ≤ Module.rank k V := not_lt.1 fun h' => h (rank_lt_aleph0_iff.1 h')
  let e : V ≃ₗ[k] V × V := LinearEquiv.ofRankEq _ _ (by rw [rank_prod', Cardinal.add_eq_self hV])
  let u : Module.End k V := e.symm.toLinearMap ∘ₗ LinearMap.inl k V V
  let v : Module.End k V := LinearMap.fst k V V ∘ₗ e.toLinearMap
  let w : Module.End k V := LinearMap.snd k V V ∘ₗ e.toLinearMap
  have h1 : f u * f v = 1 := mul_eq_one_comm.1 (by
    rw [← map_mul, show v * u = 1 from LinearMap.ext fun x => by simp [u, v], map_one])
  have h2 : f w = 0 := by
    rw [← mul_one (f w), ← h1, ← mul_assoc, ← map_mul,
      show w * u = 0 from LinearMap.ext fun x => by simp [u, w], map_zero, zero_mul]
  refine one_ne_zero (α := Module.End k W) ?_
  rw [← map_one f, show (1 : Module.End k V) = w * (e.symm.toLinearMap ∘ₗ LinearMap.inr k V V) from
    LinearMap.ext fun x => by simp [w], map_mul, h2, zero_mul]

/-- The operators of rank one move every vector of a representation. -/
theorem exists_apply_smulRight_ne_zero [FiniteDimensional k V] {v : V} (hv : v ≠ 0) {w : W}
    (hw : w ≠ 0) : ∃ ζ : Dual k V, f (ζ.smulRight v) w ≠ 0 := by
  by_contra! h
  obtain ⟨ξ, hξ⟩ := Projective.exists_dual_ne_zero k hv
  refine hw ?_
  have h1 : ∑ i, ((finBasis k V).coord i).smulRight (finBasis k V i) = (1 : Module.End k V) :=
    LinearMap.ext fun x => by simp [LinearMap.sum_apply, (finBasis k V).sum_repr]
  rw [← Module.End.one_apply (R := k) w, ← map_one f, ← h1, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : ((finBasis k V).coord i).smulRight (finBasis k V i) =
      ((ξ v)⁻¹ • ξ.smulRight (finBasis k V i)) * ((finBasis k V).coord i).smulRight v :=
    LinearMap.ext fun x => by simp [smul_smul, mul_comm, hξ]
  rw [h2, map_mul, Module.End.mul_apply, h, map_zero]

/-- **Representations with a diagonal commutant.**  Let all endomorphisms of `V` act on a space
`W ≠ 0` of finite dimension, and let the operators of `W` that commute with this action be diagonal
in one basis.  Then `W` is isomorphic to `V`, and the action is the natural one. -/
theorem exists_equiv_conj_eq [Nontrivial W] [FiniteDimensional k W] {ι : Type*} (b : Basis ι k W)
    (hb : ∀ Z : Module.End k W, (∀ T, Commute Z (f T)) → ∀ i, ∃ z : k, Z (b i) = z • b i) :
    ∃ Θ : V ≃ₗ[k] W, ∀ T, f T = Θ.conj T := by
  have := finiteDimensional_of_algHom f
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    refine hw ?_
    rw [← Module.End.one_apply (R := k) w, ← map_one f, Subsingleton.elim (1 : Module.End k V) 0,
      map_zero, LinearMap.zero_apply]
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨ζ, hζ⟩ := exists_apply_smulRight_ne_zero f hv₀ hw
  let Θ : V →ₗ[k] W := (LinearMap.applyₗ w).comp (f.toLinearMap.comp (LinearMap.smulRightₗ ζ))
  have hΘ : ∀ T v, f T (Θ v) = Θ (T v) := fun T v => by
    change f T (f (ζ.smulRight v) w) = f (ζ.smulRight (T v)) w
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    exact LinearMap.ext fun x => by simp
  have hinj : Function.Injective Θ := (injective_iff_map_eq_zero Θ).2 fun v hv => by
    by_contra h0
    obtain ⟨ξ, hξ⟩ := Projective.exists_dual_ne_zero k h0
    have h := hΘ (ξ.smulRight v₀) v
    rw [hv, map_zero, LinearMap.smulRight_apply, map_smul, eq_comm, smul_eq_zero] at h
    exact h.elim hξ hζ
  have hsurj : Function.Surjective Θ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨ζ', hζ'⟩ := exists_apply_smulRight_ne_zero f hv₀ (b.ne_zero i)
    obtain ⟨η, hη⟩ := Projective.exists_dual_ne_zero k hζ'
    -- the maps to `V` that follow the action
    let s : W →ₗ[k] V := (evalEquiv k V).symm.toLinearMap.comp
      ((f.toLinearMap.comp (LinearMap.smulRightₗ.flip v₀)).compr₂ η).flip
    have hs : ∀ (ξ : Dual k V) x, ξ (s x) = η (f (ξ.smulRight v₀) x) := fun ξ x =>
      apply_evalEquiv_symm_apply k V ξ _
    have hsT : ∀ T x, s (f T x) = T (s x) := fun T x => by
      refine (Module.forall_dual_apply_eq_zero_iff k _).1 ?_ |> sub_eq_zero.1
      intro ξ
      rw [map_sub, hs, ← Module.End.mul_apply, ← map_mul, sub_eq_zero]
      exact (hs (ξ.comp T) x).symm
    obtain ⟨z, hz⟩ := hb (Θ.comp s) (fun T => LinearMap.ext fun x => by
      change Θ (s (f T x)) = f T (Θ (s x))
      rw [hsT, hΘ]) i
    have hz0 : z ≠ 0 := fun h0 => hη (by
      rw [← hs, hinj ((hz.trans (by rw [h0, zero_smul])).trans (map_zero Θ).symm), map_zero])
    exact ⟨z⁻¹ • s (b i), by rw [map_smul, show Θ (s (b i)) = z • b i from hz, inv_smul_smul₀ hz0]⟩
  refine ⟨LinearEquiv.ofBijective Θ ⟨hinj, hsurj⟩, fun T => LinearMap.ext fun x => ?_⟩
  obtain ⟨v, rfl⟩ := hsurj x
  rw [hΘ, LinearEquiv.conj_apply_apply]
  exact congrArg (Θ ∘ T) ((LinearEquiv.ofBijective Θ ⟨hinj, hsurj⟩).symm_apply_apply v).symm

/-- Let an algebra map onto all endomorphisms of `V` and onto an algebra that acts on a space
`W ≠ 0` of finite dimension, where the operators that commute with it are diagonal in one basis.  If
the second map vanishes on the kernel of the first, then `W` is isomorphic to `V`, compatibly with
the two actions. -/
theorem exists_equiv_conj_eq_of_surjective [Nontrivial W] [FiniteDimensional k W] {A B : Type*}
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] {m : A →ₐ[k] Module.End k V}
    (hm : Function.Surjective m) {π : A →ₐ[k] B} (hπ : Function.Surjective π)
    (h : ∀ x, m x = 0 → π x = 0) (α : B →ₐ[k] Module.End k W) {ι : Type*} (b : Basis ι k W)
    (hb : ∀ Z : Module.End k W, (∀ x, Commute Z (α x)) → ∀ i, ∃ z : k, Z (b i) = z • b i) :
    ∃ Θ : V ≃ₗ[k] W, ∀ x, α (π x) = Θ.conj (m x) := by
  obtain ⟨f, hf⟩ := AlgHom.exists_apply_eq_of_surjective hm (g := α.comp π) fun x hx =>
    (congrArg α (h x hx)).trans (map_zero α)
  obtain ⟨Θ, hΘ⟩ := exists_equiv_conj_eq f b fun Z hZ => hb Z fun y => by
    obtain ⟨x, rfl⟩ := hπ y
    exact hf x ▸ hZ (m x)
  exact ⟨Θ, fun x => (hf x).symm.trans (hΘ (m x))⟩

/-- An operator with an invertible determinant is carried along an isomorphism to an automorphism
with the same determinant and trace, which conjugates as the operator does. -/
theorem exists_linearEquiv_of_isUnit_det [FiniteDimensional k W] (Θ : V ≃ₗ[k] W)
    {T : Module.End k W} (hT : IsUnit (LinearMap.det T)) :
    ∃ U : V ≃ₗ[k] V, LinearMap.det (U : Module.End k V) = LinearMap.det T ∧
      LinearMap.trace k V U = LinearMap.trace k W T ∧
      ∀ X Y : Module.End k V, Θ.conj Y * T = T * Θ.conj X → Y = U.conj X := by
  obtain ⟨u, rfl⟩ := (LinearMap.isUnit_iff_isUnit_det T).2 hT
  let E : W ≃ₗ[k] W := LinearMap.GeneralLinearGroup.toLinearEquiv u
  refine ⟨Θ.trans (E.trans Θ.symm), LinearMap.det_conj _ Θ.symm, LinearMap.trace_conj' _ Θ.symm,
    fun X Y h => LinearMap.ext fun v => ?_⟩
  obtain ⟨v, rfl⟩ := (Θ.trans (E.trans Θ.symm)).surjective v
  have h' := congrArg Θ.symm (LinearMap.congr_fun h (Θ v))
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  simpa [E] using h'

end Module.End
