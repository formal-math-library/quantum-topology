/-
The sign involution of the skein module of a knot complement.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Manifold3.SurgerySplitHomology
import Canon.Lemmas.Skein.CollarSlopeCore
import Canon.Lemmas.Skein.CollarUnionHom
import Canon.Lemmas.Skein.LinkingSign.Class
import Canon.Skein.PeripheralAction

/-!
# The sign involution of a knot complement

A character of the fundamental group with values in `{1, -1}` has a value on every framed link,
and multiplying each link by its value is an involution of the skein module. For the
character of a knot group that is `-1` on the meridian and `1` on the longitude, the involution
commutes with the threaded curve `(a, b)_T` of the boundary torus up to the sign `(-1) ^ a`.

## Main results

* `Skein.SkeinModule.exists_characterTwist`: the involution of a character.
* `Skein.IsCollarOfEnd.characterTwist_collarAction`: it commutes with the curves of a boundary
  torus up to the value of the character.
* `Skein.exists_signInvolution`: the involution of a knot complement.
-/

open scoped Manifold ContDiff
open Metric Polynomial Set

noncomputable section

namespace Skein

section Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M] {o : Manifold.Orientation I M}

/-- Multiplying each framed link by its value under a character modulo 2 defines a linear
endomorphism of the skein module. -/
theorem SkeinModule.exists_characterTwist (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (A : Rˣ) (x : M) (α : FundamentalGroup M x →* ℤˣ) :
    ∃ σ : SkeinModule o R A →ₗ[R] SkeinModule o R A, ∀ L : FramedLink I M,
      σ (mk o R A L) = L.characterValue x α • mk o R A L := by
  refine ⟨lift o R A (fun L => L.characterValue x α • mk o R A L) (fun L L' h => ?_)
    (fun Lp L0 Li h => ?_) (fun L L' h => ?_), fun L => lift_mk ..⟩
  · rw [FramedLink.characterValue_eq_of_isotopic h x, mk_eq_of_isotopic o R A h]
  · obtain ⟨h0, hi⟩ := FramedLink.characterValue_skeinTriple h x α
    rw [h0, hi, mk_skeinTriple o R A h, smul_add, smul_comm, smul_comm (_ : ℤˣ)]
  · rw [FramedLink.characterValue_trivialUnion h x, mk_trivialUnion o R A h, smul_neg, smul_comm]

/-- Adding a curve of coprime slope in the collar of a boundary torus to a framed link multiplies
the value of a character modulo 2 by its value on the slope. -/
theorem IsCollarOfEnd.characterValue_eq {e : (Circle × Circle) × ℝ → M}
    (h : IsCollarOfEnd Surface.torusOrientation o e) {p q : ℤ} (hpq : IsCoprime p q) {x : M}
    {γ : FundamentalGroup M x} (hγ : ∀ c : C(Circle, M),
      (∀ z : Circle, c z = e ((z ^ p, z ^ q), 0)) → FundamentalGroup.RepresentsLoop γ c)
    (α : FundamentalGroup M x →* ℤˣ) {L L' : FramedLink I M}
    (hL : (L' : Set M) = Collar.outer e ''
      (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc (-1 : ℝ) 1) :
        Set ((Circle × Circle) × ℝ)) ∪ Collar.shrink e '' (L : Set M)) :
    L'.characterValue x α = α γ * L.characterValue x α := by
  obtain ⟨T, hT⟩ := FramedLink.exists_linearMap_characterValue o x α
  have hun : SkeinModule.IsUnionHom T := by
    refine ⟨?_, fun L₁ L₂ L₃ hd hu => ?_⟩
    · rw [hT, FramedLink.characterValue_empty]
      rfl
    · rw [hT, hT, hT, FramedLink.characterValue_union hd hu]
      push_cast
      rfl
  obtain ⟨L₀, c, hL₀, hc, hcz⟩ := h.exists_hasCores_map_torusThreaded (ZMod 3) (-1) hpq
  have key := hun.map_collarAction h (torusThreaded (ZMod 3) (-1) (p, q))
    (SkeinModule.mk o (ZMod 3) (-1) L)
  rw [hL₀, ← mk_ofSet_torusCurve_prod_Icc _ _ hpq (show (-1 : ℝ) < 1 by norm_num),
    h.collarAction_mk_mk _ _ hL, hT, hT, hT,
    hc.characterValue_eq (γ := fun _ => γ) (fun _ => hγ c hcz)] at key
  refine FramedLink.units_eq_of_cast_zmod_three_eq ?_
  rw [key]
  simp

/-- The involution of a character modulo 2 commutes with the action of a curve of coprime slope of
a boundary torus, up to the value of the character on the slope. -/
theorem IsCollarOfEnd.characterTwist_collarAction {e : (Circle × Circle) × ℝ → M}
    (h : IsCollarOfEnd Surface.torusOrientation o e) {p q : ℤ} (hpq : IsCoprime p q) {x : M}
    {γ : FundamentalGroup M x} (hγ : ∀ c : C(Circle, M),
      (∀ z : Circle, c z = e ((z ^ p, z ^ q), 0)) → FundamentalGroup.RepresentsLoop γ c)
    {α : FundamentalGroup M x →* ℤˣ} {R : Type*} [CommRing R] {A : Rˣ}
    {σ : SkeinModule o R A →ₗ[R] SkeinModule o R A}
    (hσ : ∀ L : FramedLink I M,
      σ (SkeinModule.mk o R A L) = L.characterValue x α • SkeinModule.mk o R A L)
    (v : SkeinModule o R A) :
    σ (collarAction h R A (torusThreaded R A (p, q)) v) =
      α γ • collarAction h R A (torusThreaded R A (p, q)) (σ v) := by
  suffices hs : σ ∘ₗ collarAction h R A (torusThreaded R A (p, q)) =
      α γ • (collarAction h R A (torusThreaded R A (p, q)) ∘ₗ σ) from LinearMap.congr_fun hs v
  refine SkeinModule.hom_ext o R A fun L => ?_
  obtain ⟨L', hL'⟩ := FramedLink.exists_coe_eq_image_union_image
    (Collar.contMDiff_level h.1.contMDiff Collar.contDiff_lift)
    (Collar.injective_level h.2.1 Collar.deriv_lift_pos)
    (Collar.preserves_level h.1.contMDiff h.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
    (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2) (Collar.injective_shrink h.2.1)
    (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
    (Collar.disjoint_range_outer_shrink h.2.1)
    (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc (-1) 1)) L
  have hact := h.collarAction_mk_mk R A hL'
  rw [mk_ofSet_torusCurve_prod_Icc _ _ hpq (by norm_num)] at hact
  show σ (collarAction h R A (torusThreaded R A (p, q)) (SkeinModule.mk o R A L)) =
    α γ • collarAction h R A (torusThreaded R A (p, q)) (σ (SkeinModule.mk o R A L))
  rw [hσ, hact, hσ, h.characterValue_eq hpq hγ α hL', mul_smul, ← hact]
  congr 1
  rw [Units.smul_def, Units.smul_def, map_zsmul]

end Twist

/-- If `σ` commutes with `X` up to a sign `s`, then it commutes with the Chebyshev polynomial
`T_n` of `X` up to the sign `s ^ n`. -/
theorem apply_aeval_chebyshev {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {σ X : Module.End R V} {s : ℤˣ} (h : ∀ v, σ (X v) = s • X (σ v)) (n : ℕ) (v : V) :
    σ (aeval X (Chebyshev.C R n) v) = s ^ n • aeval X (Chebyshev.C R n) (σ v) := by
  induction n using Nat.twoStepInduction generalizing v with
  | zero =>
    rw [Nat.cast_zero, Chebyshev.C_zero, map_ofNat, pow_zero, one_smul]
    exact map_nsmul σ 2 v
  | one => simpa using h v
  | more n h0 h1 =>
    have hs : s ^ (n + 2) = s ^ n := by
      rw [pow_add, sq, Int.units_mul_self, mul_one]
    have hC : Chebyshev.C R ((n + 2 : ℕ) : ℤ) =
        Polynomial.X * Chebyshev.C R ((n + 1 : ℕ) : ℤ) - Chebyshev.C R (n : ℤ) := by
      push_cast
      exact Chebyshev.C_add_two R n
    rw [hC, map_sub, map_mul, aeval_X, LinearMap.sub_apply, Module.End.mul_apply, map_sub, h, h1,
      h0, LinearMap.sub_apply, Module.End.mul_apply, smul_sub, hs]
    congr 1
    rw [Units.smul_def (s ^ (n + 1)), map_zsmul, ← Units.smul_def, smul_smul, ← pow_succ', hs]

/-- **The sign involution of a knot complement.** The skein module of the complement of a knot has
an involution that commutes with the threaded curve `(a, b)_T` of the boundary torus up to the
sign `(-1) ^ a`. The proof takes the one that multiplies a framed link by `-1` to the power of its
linking number with the knot. -/
theorem exists_signInvolution {R : Type*} [CommRing R] {A : Rˣ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R (KnotSkeinModule K R A)}
    (hρ : IsKnotPeripheralAction K A ρ) :
    ∃ σ : KnotSkeinModule K R A →ₗ[R] KnotSkeinModule K R A, (∀ v, σ (σ v) = v) ∧
      ∀ (a b : ℤ) (v : KnotSkeinModule K R A),
        σ (ρ (QuantumTorus.threaded A detForm (a, b)) v) =
          ((-1 : ℤˣ) ^ a : ℤˣ) • ρ (QuantumTorus.threaded A detForm (a, b)) (σ v) := by
  obtain ⟨T, hT, h, rfl⟩ := hρ
  have hpc := K.pathConnectedSpace_complement_sphere
  -- the character that counts meridians modulo 2
  obtain ⟨χ, hm, -, hframing, -⟩ := T.exists_monoidHom_torusLoop_sphere (y₀ := T.basePoint 0)
    (fun _ => PathConnectedSpace.somePath _ _) 0
  have hl := hframing 0 ((hT 0).trans (zpow_zero _).symm)
  let α : FundamentalGroup K.complement (T.basePoint 0) →* ℤˣ := (zpowersHom ℤˣ (-1)).comp
    (χ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath _ _)).toMonoidHom)
  have hα : ∀ p q : ℤ, α (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q))) = (-1) ^ p := by
    intro p q
    have h1 : α (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (T.torusLoop 0 1 0))) = -1 := by
      refine (congrArg (zpowersHom ℤˣ (-1)) hm).trans ?_
      rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
    have h2 : α (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (T.torusLoop 0 0 1))) = 1 := by
      refine (congrArg (zpowersHom ℤˣ (-1)) hl).trans ?_
      rw [zpowersHom_apply, toAdd_ofAdd, zpow_zero]
    rw [T.fromPath_torusLoop, map_mul, map_zpow, map_zpow, h1, h2, one_zpow, mul_one]
  obtain ⟨σ, hσ⟩ := SkeinModule.exists_characterTwist
    ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A (T.basePoint 0) α
  refine ⟨σ, fun v => ?_, fun a b v => ?_⟩
  · refine LinearMap.congr_fun (?_ : σ ∘ₗ σ = LinearMap.id) v
    refine SkeinModule.hom_ext _ R A fun L => ?_
    show σ (σ _) = _
    rw [hσ, Units.smul_def, map_zsmul, hσ, ← Units.smul_def, smul_smul, Int.units_mul_self,
      one_smul]
    rfl
  -- the curves of coprime slope
  have hcop : ∀ {p q : ℤ}, IsCoprime p q → ∀ v,
      σ (collarAction h R A (torusThreaded R A (p, q)) v) =
        ((-1 : ℤˣ) ^ p : ℤˣ) • collarAction h R A (torusThreaded R A (p, q)) (σ v) := by
    intro p q hpq v
    rw [← hα p q]
    refine h.characterTwist_collarAction hpq (fun c hc => ?_) hσ v
    refine FundamentalGroup.representsLoop_fromPath _ c fun t => Subtype.ext ?_
    rw [hc, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, coe_tubeCollar_exp,
      T.coe_torusLoop]
    simp
  have e : peripheralAction h R A (QuantumTorus.threaded A detForm (a, b)) =
      collarAction h R A (torusThreaded R A (a, b)) := by
    show collarAction h R A ((torusIdentification R A).symm _) = _
    rw [← torusIdentification_torusThreaded, AlgEquiv.symm_apply_apply]
  obtain ⟨n, p, q, hpq, rfl, rfl⟩ :
      ∃ (n : ℕ) (p q : ℤ), IsCoprime p q ∧ a = n * p ∧ b = n * q := by
    rcases Nat.eq_zero_or_pos (Int.gcd a b) with hab | hab
    · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 hab
      exact ⟨0, 1, 0, isCoprime_one_left, by simp, by simp⟩
    · obtain ⟨p, q, hpq, ha, hb⟩ := Int.exists_gcd_one hab
      exact ⟨_, p, q, Int.isCoprime_iff_gcd_eq_one.2 hpq, by rwa [mul_comm], by rwa [mul_comm]⟩
  have ht : torusThreaded R A (n * p, n * q) =
      aeval (torusThreaded R A (p, q)) (Chebyshev.C R n) := by
    rw [torusThreaded_of_isCoprime R A hpq]
    exact torusThreaded_zsmul R A (u := (p, q)) hpq n
  rw [e, ht, ← aeval_algHom_apply, apply_aeval_chebyshev (hcop hpq), ← zpow_natCast, ← zpow_mul,
    mul_comm]

end Skein

end
