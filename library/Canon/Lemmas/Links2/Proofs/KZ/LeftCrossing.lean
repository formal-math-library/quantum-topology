import Canon.Lemmas.Links2.Proofs.KZ.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.LeftCrossing
import Canon.StrandChord.KohnoDrinfeld

/-!
# Crossings of left-bracketed words and the Kohno–Drinfeld representation

The proofs on the monodromy of the KZ equations work in a Banach algebra.  They take elements
`T a b` of a nilpotent space, one for each pair of strands, and an element `e` that exchanges two
neighbours; `Canon.NilpotentODE.leftCrossing T e i` is then the value of a crossing.  The official
representation `StrandChord.kohnoDrinfeldRep` has its values in the crossed product of the completed
algebra of horizontal chord diagrams with the permutations of the strands.  Every representation of
this crossed product for which only finitely many terms of a series count carries the official value
to the one of the proofs.

## Main result

* `Published2.Links.KZ.liftNCRingHom_kohnoDrinfeldRep`: the value at a generator of the braid group.
-/

open Canon.NilpotentODE StrandChord GradedCompletion Finset
open Complex (I)

noncomputable section

namespace Published2.Links.KZ

section Values

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {N : ℕ} {F : GradedCompletion 𝒜 →ₐ[ℂ] 𝔸}

/-- The powers of a homogeneous element of degree one. -/
private theorem ofHomogeneous_pow (a : 𝒜 1) (d : ℕ) (h : (a : A) ^ d ∈ 𝒜 d) :
    ofHomogeneous 𝒜 d ⟨(a : A) ^ d, h⟩ = ofHomogeneous 𝒜 1 a ^ d :=
  Subtype.ext <| (monomial_one_pow (a : A) d).symm.trans
    (SubmonoidClass.coe_pow (ofHomogeneous 𝒜 1 a) d).symm

variable (hF : ∀ x ∈ degreeGE 𝒜 N, F x = 0)

include hF

/-- A value that depends on finitely many terms is the sum of the values of these terms. -/
private theorem eq_sum (x : GradedCompletion 𝒜) :
    F x = ∑ d ∈ range N, F (ofHomogeneous 𝒜 d ⟨component 𝒜 d x, component_mem d x⟩) := by
  rw [← map_sum, ← sub_eq_zero, ← map_sub]
  refine hF _ (mem_degreeGE.2 fun d hd => ?_)
  rw [map_sub, map_sum, sub_eq_zero, sum_eq_single d]
  · rw [component_ofHomogeneous_self]
  · exact fun e _ he => by rw [component_ofHomogeneous, if_neg he.symm]
  · exact fun h => absurd (mem_range.2 hd) h

/-- The values of the series without constant term form a nilpotent space. -/
private theorem isNilpotentSpace : IsNilpotentSpace ((degreeGE 𝒜 1).map F.toLinearMap) N where
  mul_le := Submodule.mul_le.2 (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, degreeGE_antitone 𝒜 (by omega) (mul_mem_degreeGE hx hy), map_mul F x y⟩)
  pow_eq_bot := by
    have h (k : ℕ) : (degreeGE 𝒜 1).map F.toLinearMap ^ k ≤ (degreeGE 𝒜 k).map F.toLinearMap := by
      induction k with
      | zero =>
        rw [pow_zero, Submodule.one_le]
        exact ⟨1, by simp, map_one F⟩
      | succ k ih =>
        rw [pow_succ]
        refine (mul_le_mul_left ih _).trans (Submodule.mul_le.2 ?_)
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact ⟨x * y, mul_mem_degreeGE hx hy, map_mul F x y⟩
    refine eq_bot_iff.2 ((h N).trans ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hF x hx

/-- The value of an exponential is the exponential of the value. -/
private theorem map_exp [CompleteSpace 𝔸] (a : 𝒜 1) :
    F (exp (ofHomogeneous 𝒜 1 a)) = NormedSpace.exp (F (ofHomogeneous 𝒜 1 a)) := by
  have hN := isNilpotentSpace hF
  have ha : F (ofHomogeneous 𝒜 1 a) ∈ (degreeGE 𝒜 1).map F.toLinearMap :=
    ⟨_, ofHomogeneous_mem_degreeGE 1 a, rfl⟩
  have h := hN.exp_smul_eq_sum ha 1
  rw [one_smul, sum_range_succ, hN.pow_eq_zero ha le_rfl, smul_zero, add_zero] at h
  rw [h, eq_sum hF]
  refine sum_congr rfl fun d _ => ?_
  have hd : (a : A) ^ d ∈ 𝒜 d := by simpa using SetLike.pow_mem_graded d a.2
  rw [← map_pow, ← map_smul, ← ofHomogeneous_pow a d hd, ← map_smul]
  congr 2
  refine Subtype.ext ((component_exp_ofHomogeneous_one a d).trans ?_)
  simp

end Values

section Associator

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {N : ℕ}
  {G : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)) →ₐ[ℂ] 𝔸}

/-- The value of a combination of the variables is found by substitution. -/
private theorem map_ofHomogeneous_one {p : FreeAlgebra ℂ (Fin 2)}
    (hp : p ∈ FreeAlgebra.gradedPart ℂ (Fin 2) 1) :
    G (ofHomogeneous _ 1 ⟨p, hp⟩) =
      FreeAlgebra.lift ℂ ![G (_root_.KZ.gen 0), G (_root_.KZ.gen 1)] p := by
  have e : FreeAlgebra.gradedPart ℂ (Fin 2) 1 =
      Submodule.span ℂ (Set.range (FreeAlgebra.ι ℂ)) := pow_one _
  induction e ▸ hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [FreeAlgebra.lift_ι_apply]
    fin_cases k <;> rfl
  | zero => rw [map_zero, ← map_zero G, ← map_zero (ofHomogeneous _ 1)]; rfl
  | add x y hx hy h h' =>
    rw [map_add, ← h (e ▸ hx), ← h' (e ▸ hy), ← map_add, ← map_add]
    rfl
  | smul c x hx h =>
    rw [map_smul, ← h (e ▸ hx), ← map_smul, ← map_smul]
    rfl

/-- The value of a homogeneous series in two variables is found by substitution. -/
private theorem map_ofHomogeneous {d : ℕ} {p : FreeAlgebra ℂ (Fin 2)}
    (hp : p ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d) :
    G (ofHomogeneous _ d ⟨p, hp⟩) =
      FreeAlgebra.lift ℂ ![G (_root_.KZ.gen 0), G (_root_.KZ.gen 1)] p := by
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, ← AlgHom.commutes G]
    refine congrArg G (GradedCompletion.ext fun e => ?_)
    rw [component_ofHomogeneous, component_algebraMap]
  | add x y i hx hy h h' =>
    rw [map_add, ← h, ← h', ← map_add, ← map_add]
    rfl
  | mem_mul m hm i x hx h =>
    have hm' : m ∈ FreeAlgebra.gradedPart ℂ (Fin 2) 1 := by rwa [FreeAlgebra.gradedPart, pow_one]
    rw [map_mul, ← h, ← map_ofHomogeneous_one hm', ← map_mul]
    refine congrArg G (Subtype.ext ?_)
    refine Eq.symm ((PowerSeries.monomial_mul_monomial 1 i m x).trans ?_)
    rw [add_comm]
    rfl

/-- **The value of the associator** is the associator of the values of the variables. -/
private theorem map_phi [CompleteSpace 𝔸]
    (hG : ∀ x ∈ degreeGE (FreeAlgebra.gradedPart ℂ (Fin 2)) N, G x = 0) :
    G _root_.KZ.phi = phi (G (_root_.KZ.gen 0)) (G (_root_.KZ.gen 1)) := by
  have h (k : Fin 2) : G (_root_.KZ.gen k) ∈ (degreeGE _ 1).map G.toLinearMap :=
    ⟨_, ofHomogeneous_mem_degreeGE 1 _, rfl⟩
  rw [phi_eq_sum_coeff_eval (isNilpotentSpace hG) (h 0) (h 1), eq_sum hG]
  refine sum_congr rfl fun d _ => (map_ofHomogeneous _).trans ?_
  rw [Associator.eval, PowerSeries.coeff_map]
  rfl

end Associator

section Crossing

variable {n N : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {F : CompletedHorizontalAlgebra ℂ (Fin (n + 1)) →ₐ[ℂ] 𝔸} {T : Fin (n + 1) → Fin (n + 1) → 𝔸}

/-- The value of the associator at two combinations of chords. -/
private theorem map_kohnoDrinfeldPhi
    (hF : ∀ x ∈ degreeGE (ChordAlgebra.horizontalPart ℂ (Fin (n + 1))) N, F x = 0)
    (a b : ChordAlgebra.horizontalPart ℂ (Fin (n + 1)) 1) :
    F (KohnoDrinfeld.phi a b) = phi ((2 * Real.pi * I : ℂ)⁻¹ • F (ofHomogeneous _ 1 a))
      ((2 * Real.pi * I : ℂ)⁻¹ • F (ofHomogeneous _ 1 b)) := by
  set g := FreeAlgebra.lift ℂ ![(2 * Real.pi * I : ℂ)⁻¹ • (a : ChordAlgebra ℂ (Fin (n + 1))),
    (2 * Real.pi * I : ℂ)⁻¹ • (b : ChordAlgebra ℂ (Fin (n + 1)))] with hg'
  have hg : ∀ d, ∀ p ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d,
      g p ∈ ChordAlgebra.horizontalPart ℂ (Fin (n + 1)) d :=
    FreeAlgebra.lift_mem_of_mem_gradedPart fun x => by
      fin_cases x
      · exact Submodule.smul_mem _ _ a.2
      · exact Submodule.smul_mem _ _ b.2
  refine (map_phi (N := N) (G := F.comp (GradedCompletion.map g hg)) fun x hx => hF _ ?_).trans ?_
  · rw [mem_degreeGE] at hx ⊢
    exact fun d hd => (component_map g hg d x).trans (by rw [hx d hd, map_zero])
  have h (k : Fin 2) : GradedCompletion.map g hg (_root_.KZ.gen k) =
      ofHomogeneous _ 1 ((2 * Real.pi * I : ℂ)⁻¹ • ![a, b] k) := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_map, _root_.KZ.gen, component_ofHomogeneous, component_ofHomogeneous]
    split_ifs
    · rw [hg', FreeAlgebra.lift_ι_apply]
      fin_cases k <;> rfl
    · exact map_zero g
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h, h, map_smul, map_smul, map_smul, map_smul]
  rfl

omit [CompleteSpace 𝔸] in
/-- The value of the chords from the strands before a strand. -/
private theorem map_fan
    (hT : ∀ a b, (h : a ≠ b) →
      F (ofHomogeneous _ 1 ⟨_, ChordAlgebra.of_chord_mem_horizontalPart ℂ h⟩) =
        (2 * Real.pi * I : ℂ) • T a b) (i : Fin n) :
    F (ofHomogeneous _ 1 (KohnoDrinfeld.fan (n + 1) i)) =
      (2 * Real.pi * I : ℂ) • leftBlock T i := by
  have hs (a : Fin (n + 1)) : a ∈ univ.filter (· < i.castSucc) ↔ a < i.castSucc := by simp
  have e : KohnoDrinfeld.fan (n + 1) i = ∑ a : {a : Fin (n + 1) // a < i.castSucc},
      ⟨_, ChordAlgebra.of_chord_mem_horizontalPart ℂ a.2.ne⟩ := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact sum_subtype _ hs _
  rw [e, map_sum, map_sum, leftBlock, smul_sum, sum_subtype _ hs]
  exact sum_congr rfl fun a _ => hT _ _ a.2.ne

/-- **The value of a crossing.**  Let `F` and `ρ` together be a representation, in a Banach algebra,
of the crossed product of the completed algebra of horizontal chord diagrams with the permutations
of the strands, where `F` vanishes on the series that begin in some degree `N`.  Let `2πi (T a b)`
be the value of the chord between the strands `a` and `b`.  Then the official value at the generator
`σ i` of the braid group goes to the crossing of the family `T` with the exchange of the strands `i`
and `i + 1`. -/
theorem liftNCRingHom_kohnoDrinfeldRep {ρ : Equiv.Perm (Fin (n + 1)) →* 𝔸}
    (hρ : ∀ {x s}, F (s • x) * ρ s = ρ s * F x)
    (hF : ∀ x ∈ degreeGE (ChordAlgebra.horizontalPart ℂ (Fin (n + 1))) N, F x = 0)
    (hT : ∀ a b, (h : a ≠ b) →
      F (ofHomogeneous _ 1 ⟨_, ChordAlgebra.of_chord_mem_horizontalPart ℂ h⟩) =
        (2 * Real.pi * I : ℂ) • T a b) (i : Fin n) :
    SkewMonoidAlgebra.liftNCRingHom F.toRingHom ρ hρ
        (kohnoDrinfeldRep (n + 1) (Braid.BraidGroup.σ i)) =
      leftCrossing T (ρ (Braid.BraidGroup.adjSwap (n + 1) i)) i := by
  have hc : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hN := isNilpotentSpace hF
  set s := Braid.BraidGroup.adjSwap (n + 1) i
  set Φ := KohnoDrinfeld.phiAt (n + 1) i
  set Ω := ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin (n + 1))) 1
    (KohnoDrinfeld.chord (n + 1) i)
  have hΩ : F Ω = (2 * Real.pi * I : ℂ) • pairChord i T := hT _ _ Fin.castSucc_lt_succ.ne
  have hp : pairChord i T ∈ (degreeGE _ 1).map F.toLinearMap :=
    ⟨(2 * Real.pi * I : ℂ)⁻¹ • Ω, Submodule.smul_mem _ _ (ofHomogeneous_mem_degreeGE 1 _), by
      rw [AlgHom.toLinearMap_apply, map_smul, hΩ, inv_smul_smul₀ hc]⟩
  have hb : leftBlock T i ∈ (degreeGE _ 1).map F.toLinearMap :=
    ⟨(2 * Real.pi * I : ℂ)⁻¹ • ofHomogeneous _ 1 (KohnoDrinfeld.fan (n + 1) i),
      Submodule.smul_mem _ _ (ofHomogeneous_mem_degreeGE 1 _), by
      rw [AlgHom.toLinearMap_apply, map_smul, map_fan hT, inv_smul_smul₀ hc]⟩
  have hΦ : F Φ = phi (leftBlock T i) (pairChord i T) := by
    refine (map_kohnoDrinfeldPhi hF _ _).trans ?_
    rw [map_fan hT, show F (ofHomogeneous _ 1 (KohnoDrinfeld.chord (n + 1) i)) = _ from hΩ,
      inv_smul_smul₀ hc, inv_smul_smul₀ hc]
  have hu : IsUnit Φ := isUnit_of_component_zero_eq_one _ (KohnoDrinfeld.component_zero_phi _ _)
  have hi : F (Ring.inverse Φ) = phi (pairChord i T) (leftBlock T i) := by
    refine left_inv_eq_right_inv (a := F Φ) ?_ ?_
    · rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
    · rw [hΦ, phi_swap_mul_phi hN hp hb]
  have he : F (exp ((2 : ℂ)⁻¹ • Ω)) = NormedSpace.exp ((Real.pi * I : ℂ) • pairChord i T) := by
    rw [← map_smul, map_exp hF, map_smul, map_smul, hΩ, smul_smul]
    congr 2
    ring
  have hs : s • Ω = Ω := by
    refine GradedCompletion.ext fun d => ?_
    rw [CompletedHorizontalAlgebra.component_smul, component_ofHomogeneous]
    split_ifs
    · refine (ChordAlgebra.pull_symm_of_chord ℂ s (KohnoDrinfeld.left_ne_right (n + 1) i)).trans ?_
      rw [show s = _ from KohnoDrinfeld.adjSwap_eq (n + 1) i, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Diagram.chord_comm (KohnoDrinfeld.left_ne_right (n + 1) i).symm]
      rfl
    · exact map_zero _
  have hcomm : Commute (ρ s) (NormedSpace.exp ((Real.pi * I : ℂ) • pairChord i T)) := by
    refine Commute.exp_right (Commute.smul_right ?_ _)
    have h := hρ (x := Ω) (s := s)
    rw [hs, hΩ, smul_mul_assoc, mul_smul_comm] at h
    exact (smul_right_injective 𝔸 hc h).symm
  rw [kohnoDrinfeldRep, Braid.BraidGroup.liftMonoid_σ]
  refine (SkewMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
  change F (Ring.inverse Φ * exp ((2 : ℂ)⁻¹ • Ω) * s • Φ) * ρ s = _
  rw [map_mul, mul_assoc, hρ, map_mul, hi, he, hΦ, leftCrossing, hcomm.eq]
  simp only [mul_assoc]

end Crossing

end Published2.Links.KZ
