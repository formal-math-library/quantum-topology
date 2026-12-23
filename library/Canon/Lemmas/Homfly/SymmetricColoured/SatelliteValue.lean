/-
Satellite values of knots of framing zero and the quantum invariants of type A.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.CableTrace
import Canon.Lemmas.Homfly.SymmetricColoured.WritheScaling
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists
import Canon.Lemmas.Knot.BlackboardRepresentative
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Homfly.SymmetricColoured.KnotValue

/-!
# Satellite values and quantum invariants of type A

Every knot carries a framing of self-linking number zero and has a satellite value there for
every diagram.  For a diagram with at most `n + 1` rows this value is, at `a = u ^ (n + 1)` and
`q = u` with `u = t ^ (n + 1)`, the invariant of `sl_(n + 1)`; by interpolation it is unique.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.exists_isSatelliteValue`: existence;
* `Homfly.SymColour.specialises_linkValue`, `Homfly.SymColour.specialises_cableValue`: the
  specialisation;
* `Homfly.SymColour.isSatelliteValue_unique`: uniqueness.
-/

noncomputable section

open Set MvPolynomial Braid QuantumGroup
open QuantumInvariant (hX hV hS)
open scoped Manifold

namespace Homfly.SymColour

/-- A knot carries a framing of self-linking number zero. -/
theorem exists_framing_selfLinking_zero (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, L'.toLink = K ∧
      L'.IsSelfLinkingNumber 0 := by
  obtain ⟨L₁, h01, hbr⟩ := K.exists_isotopic_braided
  obtain ⟨G, hG, -⟩ := (upright L₁ hbr).exists_isotopic_of_link_isotopic (L' := K) h01.symm
  obtain ⟨k, ε₀, hε₀, h⟩ := G.exists_int_forall_linkingIntegral_pushoff
  obtain ⟨ε₁, hε₁, h'⟩ := G.exists_pos_forall_linkingIntegral_pushoff_twist fun i => -k i
  obtain ⟨ε₂, hε₂, h''⟩ := (G.twist fun i => -k i).exists_pos_forall_link_pushoff 0 (z := 0)
    (lt_min hε₀ hε₁) fun ε hε hle => by
      show Knot.linkingIntegral (G.toFun 0) _ = _
      rw [h' ε hε (hle.trans (min_le_right _ _)) 0, (h ε hε (hle.trans (min_le_left _ _)) 0).1]
      push_cast
      ring
  exact ⟨G.twist fun i => -k i, hG, ε₂, hε₂, fun ε hε hle => h'' ε hε hle⟩

/-- A transcendental unit differs from its inverse. -/
theorem sub_inv_ne_zero_of_transcendental {F : Type*} [Field F] {s : Fˣ}
    (hs : Transcendental ℤ (s : F)) : (s : F) - ((s⁻¹ : Fˣ) : F) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  refine hs ⟨Polynomial.X ^ 2 - 1, Polynomial.X_pow_sub_C_ne_zero two_pos 1, ?_⟩
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero, sq]
  nth_rw 1 [h]
  exact Units.inv_mul _

/-- The variable `q` is transcendental over the integers. -/
theorem transcendental_q :
    @Transcendental ℤ AQField _ _ (Ring.toIntAlgebra _) (AQField.q : AQField) := by
  have h := transcendental_int_map_X
    (f := (Polynomial.aeval (AQField.q : AQField) : Polynomial ℚ →ₐ[ℚ] AQField).toRingHom)
    AQField.aeval_q_injective
  simpa using h

/-- The variable `t` is transcendental over the integers and the rationals. -/
theorem transcendental_t :
    @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (RatFunc.X : RatFunc ℚ) ∧
      Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
  constructor
  · rw [← RatFunc.algebraMap_X]
    exact transcendental_int_map_X (RatFunc.algebraMap_injective ℚ)
  · convert RatFunc.transcendental_X (K := ℚ) using 2
    exact Subsingleton.elim _ _

/-- **Satellite values exist.** -/
theorem exists_isSatelliteValue (L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (μ : YoungDiagram) :
    ∃ y, IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' μ y := by
  obtain ⟨E, hE⟩ := exists_isTubularFamily L'
  obtain ⟨hq, -⟩ := admissible_and_injective_eval₂ transcendental_q
  obtain ⟨Q, hQ⟩ := Annulus.exists_isIdempotentClosure 1 AQField.a⁻¹ AQField.q hq μ
  have hz : IsUnit ((AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField)) := by
    rw [isUnit_iff_ne_zero]
    exact sub_inv_ne_zero_of_transcendental transcendental_q
  exact ⟨_, E, hE, Q, planeValue 1 AQField.a⁻¹ hz, hQ, planeValue_empty _ _ hz, rfl⟩

/-- The scalar of the quasi-idempotent does not depend on the parameter of the curl. -/
theorem mul_self_of_mul_self_one {F : Type*} [Field F] [CharZero F] (x s : Fˣ)
    (hs : @Transcendental ℤ F _ _ (Ring.toIntAlgebra _) (s : F)) (μ : YoungDiagram) {α : F}
    (h : braidSkeinClass ((1 : Fˣ) : F)⁻¹ ((s : F) - (s : F)⁻¹) _ (aistonMortonSum 1 s μ) *
        braidSkeinClass ((1 : Fˣ) : F)⁻¹ ((s : F) - (s : F)⁻¹) _ (aistonMortonSum 1 s μ) =
      α • braidSkeinClass ((1 : Fˣ) : F)⁻¹ ((s : F) - (s : F)⁻¹) _ (aistonMortonSum 1 s μ)) :
    braidSkeinClass (x : F)⁻¹ ((s : F) - (s : F)⁻¹) _ (aistonMortonSum x s μ) *
        braidSkeinClass (x : F)⁻¹ ((s : F) - (s : F)⁻¹) _ (aistonMortonSum x s μ) =
      α • braidSkeinClass (x : F)⁻¹ ((s : F) - (s : F)⁻¹) _ (aistonMortonSum x s μ) := by
  obtain ⟨had, -⟩ := admissible_and_injective_eval₂ hs
  obtain ⟨a, -, -, e1, ex⟩ := exists_mul_self_eq_lift (1 : Fˣ) s x s
    (z := (s : F) - ((s⁻¹ : Fˣ) : F)) (w := (s : F) - ((s⁻¹ : Fˣ) : F)) rfl rfl hs hs had had μ
    (rfl : μ.cells.card = μ.cells.card)
  rw [aistonMortonAt_self] at e1 ex
  have hne := (exists_smul_mul_self (1 : Fˣ) s (z := (s : F) - ((s⁻¹ : Fˣ) : F)) rfl hs μ).1
  have hαa := smul_left_injective F hne ((braidSkeinClass_mul_self_of_eq _
    (Units.val_inv_eq_inv_val _) (by rw [Units.val_inv_eq_inv_val]) h).symm.trans e1)
  rw [hαa]
  exact braidSkeinClass_mul_self_of_eq _ (Units.val_inv_eq_inv_val _).symm
    (by rw [Units.val_inv_eq_inv_val]) ex

/-- The value of a quasi-idempotent in the cable of a word of writhe zero at `a = q ^ N` is the
invariant of `sl_N`. -/
theorem specialises_cableValue {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {k : ℕ}
    {w : List (Fin (k - 1) × Bool)} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hfc : IsFramedClosure w ⟨K.toSphere, fun _ => 0⟩ e)
    (hcyc : ∀ i j : Fin k, (strandPerm w).SameCycle i j) (hwr : QuantumInvariant.wordWrithe w = 0)
    {μ : YoungDiagram} (j : Fin k) {α : AQField}
    (hα : braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) _ (aistonMortonSum 1 AQField.q μ) *
        braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) _ (aistonMortonSum 1 AQField.q μ) =
      α • braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
          ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) _ (aistonMortonSum 1 AQField.q μ))
    {n : ℕ} (hμ : μ.colLen 0 ≤ n + 1)
    {u : (RatFunc ℚ)ˣ} (hu : u = Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (n + 1)) {y₀ : RatFunc ℚ}
    (hy₀ : QuantumInvariant.IsLinkValue (CartanDatum.typeA n)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ⟨K.toSphere, fun _ => 0⟩
      (fun _ i => (μ.rowLen i : ℤ) - μ.rowLen ((i : ℕ) + 1)) y₀) :
    Specialises (powHom u ((n + 1 : ℕ) : ℤ))
      (α⁻¹ * cableTrace 1 AQField.a⁻¹ AQField.q w j (aistonMortonSum 1 AQField.q μ)) y₀ := by
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with ht'
  subst hu
  have ht : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (t : RatFunc ℚ) :=
    transcendental_t.1
  obtain ⟨hpow, hne⟩ := transcendental_int_unit_pow ht
  have hs' : Specialises (powHom (t ^ (n + 1)) ((n + 1 : ℕ) : ℤ)) (AQField.q : AQField)
      ((hS t n : (RatFunc ℚ)ˣ) : RatFunc ℚ) := specialises_q _ _
  have hv' : Specialises (powHom (t ^ (n + 1)) ((n + 1 : ℕ) : ℤ))
      ((AQField.a⁻¹ : AQFieldˣ) : AQField) ((hV t n : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    have h := specialises_zpow_mul (t ^ (n + 1)) ((n + 1 : ℕ) : ℤ) (-1) 0
    have e1 : AQField.a ^ (-1 : ℤ) * AQField.q ^ (0 : ℤ) = (AQField.a⁻¹ : AQFieldˣ) := by simp
    have e2 : (t ^ (n + 1)) ^ (((n + 1 : ℕ) : ℤ) * -1 + 0) = hV t n := by
      rw [add_zero, mul_neg, mul_one, zpow_neg, zpow_natCast, ← pow_mul]
      simp [hV, sq]
    rwa [e1, e2] at h
  have hvK : ((hV t n : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ 1 := by
    intro h
    refine hne ((n + 1) * (n + 1) * 2) (by positivity) (inv_eq_one.1 ?_)
    rw [← h, pow_mul, hV, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
    ring
  have hr : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _)
      ((hS t n : (RatFunc ℚ)ˣ) : RatFunc ℚ) := hpow (n + 1) n.succ_pos
  have hx1 : Specialises (powHom (t ^ (n + 1)) ((n + 1 : ℕ) : ℤ)) ((1 : AQFieldˣ) : AQField)
      ((1 : (RatFunc ℚ)ˣ) : RatFunc ℚ) := Specialises.one
  obtain ⟨β, hβ, hαβ, hββ⟩ := specialises_scalar (x' := 1) hs' transcendental_q hr μ hα
  have hzK : ((hS t n : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((hS t n)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := by
    exact sub_inv_ne_zero_of_transcendental hr
  have hspec := (hαβ.inv hβ).mul (specialises_cableTrace hx1 hv' hs' hzK hvK μ w j)
  convert hspec using 1
  -- the state sum is the cable trace at `x = t⁻¹`
  obtain ⟨ht0, -, -, -, -, N, ρ, col, hρ, hcol, w₀, hw₀, -⟩ := id hy₀
  have hf : ∀ a, ∃! c : Fin 1, (strandPerm w).SameCycle j a := fun a =>
    ⟨0, hcyc j a, fun c _ => Subsingleton.elim c 0⟩
  have hbv := QuantumInvariant.braidValue_eq_skeinTrace_aistonMorton t ht hρ hw₀ w
    (fun _ : Fin 1 => μ) (fun _ => hμ) (fun _ => hcol 0) (fun _ => j) hf
    (fun _ => μ.cells.card) (fun _ _ _ => rfl) (M := ∑ _i : Fin k, μ.cells.card) rfl (fun _ => β)
    fun _ => mul_self_of_mul_self_one (hX t) (hS t n) hr μ hββ
  have hy₁ : QuantumInvariant.IsLinkValue (CartanDatum.typeA n) t ⟨K.toSphere, fun _ => 0⟩
      (fun _ i => (μ.rowLen i : ℤ) - μ.rowLen ((i : ℕ) + 1))
      (QuantumInvariant.IsLinkValue.braidValue (CartanDatum.typeA n) t ρ col
        (braiding (CartanDatum.typeA n) t ρ ρ w₀) w fun c ν =>
        if ∃ c', e c' = c ∧ (fun i : Fin n => (μ.rowLen i : ℤ) - μ.rowLen ((i : ℕ) + 1)) = ν
        then 1 else 0) := ⟨ht0, k, w, e, hfc, N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩
  rw [hy₀.unique hy₁]
  have hcomp : ∀ c, e 0 = c := fun c => by
    induction c using Quotient.inductionOn with
    | _ a =>
      obtain ⟨f, -, -, -, he, -⟩ := id hfc
      rw [he 0]
      exact Quotient.sound (hcyc (f 0) a)
  refine Eq.trans (Eq.trans (congrArg _ (funext fun c => funext fun ν => if_congr ?_ rfl rfl)) hbv)
    ?_
  · constructor
    · rintro ⟨_, -, h⟩
      exact ⟨0, (hcomp _).symm.trans (hcomp c), h⟩
    · rintro ⟨_, -, h⟩
      exact ⟨0, hcomp c, h⟩
  · rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      skeinTrace_cable_eq_one (hX t) (hV t n) (hS t n) μ _ _ rfl w (Equiv.refl _) hwr β⁻¹,
      cableTrace_eq, map_smul, smul_mul_assoc, map_smul, smul_eq_mul]

/-- The square of `a` is not one. -/
theorem inv_a_sq_ne_one : ((AQField.a⁻¹ : AQFieldˣ) : AQField) ^ 2 ≠ 1 := fun h => by
  have h1 := ((specialises_zpow_mul (L := RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) 1
    (-2) 0).unique (y' := 1) (by
      rw [show AQField.a ^ (-2 : ℤ) * AQField.q ^ (0 : ℤ) = (AQField.a⁻¹) ^ 2 by
        rw [zpow_zero, mul_one, zpow_neg, inv_pow]; rfl, Units.val_pow_eq_pow_val, h]
      exact Specialises.one))
  exact (transcendental_int_unit_pow (u := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
    transcendental_t.1).2 2 two_ne_zero (inv_eq_one.1 (by rw [← h1]; simp))

/-- The satellite value of a knot of framing zero as a cable trace, for every word. -/
theorem exists_eq_cableValue {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : L'.toLink = K)
    (hsl : L'.IsSelfLinkingNumber 0) {k : ℕ} {w : List (Fin (k - 1) × Bool)}
    {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hfc : IsFramedClosure w ⟨K.toSphere, fun _ => 0⟩ e) {μ : YoungDiagram} {y : AQField}
    (hy : IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' μ y) :
    ∃ (j : Fin k) (α : AQField), α ≠ 0 ∧
      braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
            ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) _ (aistonMortonSum 1 AQField.q μ) *
          braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
            ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) _ (aistonMortonSum 1 AQField.q μ) =
        α • braidSkeinClass ((1 : AQFieldˣ) : AQField)⁻¹
            ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) _ (aistonMortonSum 1 AQField.q μ) ∧
      y = α⁻¹ * cableTrace 1 AQField.a⁻¹ AQField.q w j (aistonMortonSum 1 AQField.q μ) :=
  exists_eq_cableTrace 1 AQField.a⁻¹ AQField.q inv_a_sq_ne_one
    (isUnit_iff_ne_zero.2 (sub_inv_ne_zero_of_transcendental transcendental_q)) hfc hL hsl hy

/-- **The satellite value at `a = q ^ N` is the invariant of `sl_N`.** -/
theorem specialises_linkValue {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : L'.toLink = K)
    (hsl : L'.IsSelfLinkingNumber 0) {μ : YoungDiagram} {y : AQField}
    (hy : IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' μ y) {n : ℕ} (hμ : μ.colLen 0 ≤ n + 1)
    {u : (RatFunc ℚ)ˣ} (hu : u = Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (n + 1)) {y₀ : RatFunc ℚ}
    (hy₀ : QuantumInvariant.IsLinkValue (CartanDatum.typeA n)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ⟨K.toSphere, fun _ => 0⟩
      (fun _ i => (μ.rowLen i : ℤ) - μ.rowLen ((i : ℕ) + 1)) y₀) :
    Specialises (powHom u ((n + 1 : ℕ) : ℤ)) y y₀ := by
  obtain ⟨k, w, e, -, hfc, hcyc, hwr⟩ :=
    exists_word_of_framing_eq_zero ⟨K.toSphere, fun _ => 0⟩ rfl
  obtain ⟨j, α, -, hα, rfl⟩ := exists_eq_cableValue hL hsl hfc hy
  exact specialises_cableValue hfc hcyc hwr j hα hμ hu hy₀

/-- Dominance of the differences of the rows. -/
theorem isDominant_rows (μ : YoungDiagram) (n : ℕ) :
    (CartanDatum.typeA n).IsDominant
      fun i : Fin n => (μ.rowLen i : ℤ) - μ.rowLen ((i : ℕ) + 1) := fun i => by
  have := μ.rowLen_anti i ((i : ℕ) + 1) (Nat.le_succ _)
  simp only
  omega

/-- **Satellite values are unique.** -/
theorem isSatelliteValue_unique {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {L₁ L₂ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h₁ : L₁.toLink = K)
    (h₂ : L₂.toLink = K) (hs₁ : L₁.IsSelfLinkingNumber 0) (hs₂ : L₂.IsSelfLinkingNumber 0)
    {μ : YoungDiagram} {y₁ y₂ : AQField}
    (hy₁ : IsSatelliteValue 1 AQField.a⁻¹ AQField.q L₁ μ y₁)
    (hy₂ : IsSatelliteValue 1 AQField.a⁻¹ AQField.q L₂ μ y₂) : y₁ = y₂ := by
  refine eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  set n := B + μ.colLen 0
  have ht0 := QuantumInvariant.not_isOfFinOrder_of_transcendental
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) transcendental_t.1
  obtain ⟨y₀, hy₀⟩ := QuantumInvariant.exists_isLinkValue (CartanDatum.typeA n)
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (CartanDatum.isFiniteType_typeA n) ht0
    ⟨K.toSphere, fun _ => 0⟩ _ (fun _ => isDominant_rows μ n)
  refine ⟨_, _, y₀, ?_, ?_, specialises_linkValue h₁ hs₁ hy₁ (by omega) rfl hy₀,
    specialises_linkValue h₂ hs₂ hy₂ (by omega) rfl hy₀⟩
  · rw [Units.val_pow_eq_pow_val]
    exact transcendental_t.2.pow n.succ_pos
  · simp only [Int.natAbs_natCast]
    omega

end Homfly.SymColour
