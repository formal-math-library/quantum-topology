import Canon.Lemmas.LanglandsStatement.RankedDeterminant

/-!
# Elements of the relative determinant pushed along identities

An element of the relative determinant of two lattices that another is pushed to along the
identities is that element: at a stage of the first the receiving stage has the same images.

## Main results

* `LanglandsTheory.eq_of_isPushedBy_id`: pushing along identities is equality.
-/

noncomputable section

universe u

namespace LanglandsTheory

open LanglandsStatement LanglandsStatement.RankedDet

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]

/-- Of two nested submodules whose quotients are finite projective of one rank, the smaller is the
larger. -/
theorem eq_of_le_of_rankAtStalk_eq {N : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {S T : Submodule A N} (hle : S ≤ T) {n : ℕ}
    [Module.Finite R (N ⧸ S)] [Module.Projective R (N ⧸ S)] [Module.Finite R (N ⧸ T)]
    [Module.Projective R (N ⧸ T)] (hS : ∀ p, Module.rankAtStalk (R := R) (N ⧸ S) p = n)
    (hT : ∀ p, Module.rankAtStalk (R := R) (N ⧸ T) p = n) : S = T := by
  let q : (N ⧸ S) →ₗ[R] N ⧸ T := (Submodule.factor hle).restrictScalars R
  have hq : Function.Surjective q := Submodule.factor_surjective hle
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  let e : (N ⧸ S) ≃ₗ[R] LinearMap.ker q × (N ⧸ T) :=
    LinearEquiv.ofBijective
      ((LinearMap.codRestrict (LinearMap.ker q) (LinearMap.id - s.comp q) fun x => by
        have := LinearMap.congr_fun hs (q x)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        simp [LinearMap.mem_ker, map_sub, this]).prod q)
      ⟨fun x y h => by
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
        have h₁' : x - s (q x) = y - s (q y) := congrArg Subtype.val h₁
        rw [show q x = q y from h₂] at h₁'
        exact sub_left_injective h₁', fun ⟨⟨a, ha⟩, b⟩ => ⟨a + s b, by
        have hb : q (s b) = b := LinearMap.congr_fun hs b
        rw [LinearMap.mem_ker] at ha
        ext <;> simp [map_add, ha, hb]⟩⟩
  have : Module.Finite R (LinearMap.ker q) :=
    Module.Finite.of_surjective ((LinearMap.fst R _ (N ⧸ T)).comp e.toLinearMap)
      (Prod.fst_surjective.comp e.surjective)
  have : Module.Projective R (LinearMap.ker q) :=
    Module.Projective.of_split (e.symm.toLinearMap.comp (LinearMap.inl R _ (N ⧸ T)))
      ((LinearMap.fst R _ (N ⧸ T)).comp e.toLinearMap) (LinearMap.ext fun x => by simp)
  have hker : Subsingleton (LinearMap.ker q) :=
    (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R)).1 (funext fun p => by
      have h := congrFun (Module.rankAtStalk_eq_of_equiv e) p
      rw [Module.rankAtStalk_prod, Pi.add_apply, hS, hT] at h
      simpa using h.symm)
  refine le_antisymm hle fun x hx => (Submodule.Quotient.mk_eq_zero S).1 ?_
  have : (⟨Submodule.Quotient.mk x, (Submodule.Quotient.mk_eq_zero T).2 hx⟩ :
      LinearMap.ker q) = 0 := Subsingleton.elim _ _
  exact congrArg Subtype.val this

/-- Classes equal in the exterior power of a quotient are equal in that of an equal quotient. -/
theorem map_mkQ_eq_of_eq {N : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {S T : Submodule A N} (e : S = T) {n : ℕ} {y y' : ⋀[R]^n N}
    (h : exteriorPower.map n (T.mkQ.restrictScalars R) y =
      exteriorPower.map n (T.mkQ.restrictScalars R) y') :
    exteriorPower.map n (S.mkQ.restrictScalars R) y =
      exteriorPower.map n (S.mkQ.restrictScalars R) y' := by
  subst e
  exact h

variable {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A}
  {Γ : Submodule A (N₀ × N₁)}

/-- Wedging with no vectors changes nothing. -/
theorem wedgeRight_no_vectors {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ} (w : Fin 0 → M)
    (x : ⋀[R]^n M) : ((wedgeRight n w x : ⋀[R]^(n + 0) M) : ExteriorAlgebra R M) = x := by
  simp [wedgeRight, ExteriorAlgebra.ιMulti_apply]

/-- A compatible element that another is pushed to along maps that change nothing is equal to it. -/
theorem eq_of_isPushedBy_id {σ : R →+* R} (hσ : ∀ r, σ r = r) {f₀ : N₀ →ₛₗ[σ] N₀}
    {f₁ : N₁ →ₛₗ[σ] N₁} (h₀ : ∀ v, f₀ v = v) (h₁ : ∀ v, f₁ v = v) {ω ω' : Family R J Γ}
    (hω' : ω' ∈ rankedDetLine R J Γ) (h : IsPushedBy f₀ f₁ ω ω') : ω = ω' := by
  funext s
  obtain ⟨⟨K, n⟩, hs⟩ := s
  obtain ⟨K', hK', hmaps, hrel⟩ := h ⟨(K, n), hs⟩
  have hle : K ≤ K' := fun p hp => by simpa [h₀, h₁] using hmaps p hp
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective
    (f := (K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.mkQ_surjective (K.map (LinearMap.fst A N₀ N₁))) a
  obtain ⟨y, hy⟩ := exteriorPower.map_surjective
    (f := (K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.mkQ_surjective (K.map (LinearMap.snd A N₀ N₁)))
    (ω ⟨(K, n), hs⟩ (exteriorPower.map n
      ((K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x))
  have hxy : Relates ω' ⟨(K', n), hK'⟩ x y := by
    have := hrel x y hy.symm
    rwa [semilinearMap_of_id hσ h₀, semilinearMap_of_id hσ h₁] at this
  obtain ⟨z, hz, hz'⟩ := hω' ⟨(K', n), hK'⟩ 0 K hs hle Fin.elim0 (fun i => i.elim0) x
  rw [show wedgeRight n (fun i => (Fin.elim0 i : N₀ × N₁).1) x = x from
      Subtype.ext (wedgeRight_no_vectors _ x),
    show wedgeRight n (fun i => (Fin.elim0 i : N₀ × N₁).2) z = z from
      Subtype.ext (wedgeRight_no_vectors _ z)] at hz'
  have := hs.2.2.1.1
  have := hs.2.2.1.2.1
  have := hK'.2.2.1.1
  have := hK'.2.2.1.2.1
  have e := map_mkQ_eq_of_eq
    (eq_of_le_of_rankAtStalk_eq (Submodule.map_mono hle) hs.2.2.1.2.2 hK'.2.2.1.2.2)
    (hxy.symm.trans hz)
  exact (hy.symm.trans e).trans hz'.symm

end LanglandsTheory
