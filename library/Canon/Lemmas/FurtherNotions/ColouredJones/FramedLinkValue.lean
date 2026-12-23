/-
The coloured Jones polynomial of a framed link with one colour is the quantum `sl₂` invariant.
-/
import Canon.Lemmas.Braid.ClosureSelfLinking
import Canon.Lemmas.CGP.ZeroFramedClosure
import Canon.Lemmas.FurtherNotions.ColouredJones.LinkValue

/-!
# The quantum `sl₂` invariant of a framed link with one colour

The coloured Jones polynomial `ColoredJones.framed` of a braid word is the invariant of Reshetikhin
and Turaev for quantum `sl₂` of the closed braid with its blackboard framing, all components
carrying the same irreducible module.  For knots with framing zero this is
`FurtherNotions.ColouredJones.isLinkValue_iff_eq_eval₂`; here the link has any number of components.

## Main results

* `FurtherNotions.ColouredJones.isLinkValue_iff_eq_framed`: the closure of a word.
* `FurtherNotions.ColouredJones.isLinkValue_iff_eq_invert_framed`: a framed link in `ℝ³`.
-/

open Metric LaurentPolynomial QuantumGroup QuantumInvariant IsLinkValue CartanDatum ColoredJones
open scoped Manifold

noncomputable section

namespace FurtherNotions.ColouredJones

section OneColour

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {m k : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {u : List (Fin (k - 1) × Bool)} {e : Fin (m + 1) → ReshetikhinTuraev.Component u}

/-- A value of a framed link all of whose components have one colour is the state sum of a word
whose closure is the link, on every irreducible module of the colour. -/
theorem isLinkValue_const_eq_wordTrace (hfc : Braid.IsFramedClosure u L e) {wt : I → ℤ} {x : K}
    (hx : IsLinkValue C s L (fun _ => wt) x) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (hρ : IsHighestWeightSum C s ρ (fun _ => wt)) {w₀ : List I} (hw₀ : C.IsLongestWord w₀) :
    x = wordTrace C s ρ w₀ u := by
  classical
  obtain ⟨hs, -, -, -, -, N, ρ₁, col, hρ₁, hcol, w₁, hw₁, -⟩ := id hx
  have hq := pow_index_pow_ne_one C s hw₀.isFiniteType hs
  have hy : IsLinkValue C s L (fun _ => wt)
      (braidValue C s ρ₁ col (braiding C s ρ₁ ρ₁ w₁) u fun j μ =>
        if ∃ c : Fin (m + 1), e c = j ∧ wt = μ then 1 else 0) :=
    ⟨hs, k, u, e, hfc, N, ρ₁, col, hρ₁, hcol, w₁, hw₁, rfl⟩
  rw [IsLinkValue.unique hx hy]
  obtain ⟨ρ', -, hρ', hval⟩ := exists_blockRep C s ρ₁ hq col hρ₁ wt
  have : Nonempty {a : Fin N // col a = wt} := by
    obtain ⟨a, ha⟩ := hcol 0
    exact ⟨⟨a, ha⟩⟩
  rw [hval w₁ hw₁ k u _ (fun j μ => by
      obtain ⟨c, hc⟩ := hfc.bijective.2 j
      by_cases hμ : μ = wt
      · rw [if_pos hμ, if_pos ⟨c, hc, hμ.symm⟩]
      · rw [if_neg hμ, if_neg]
        rintro ⟨c, -, h⟩
        exact hμ h.symm)]
  exact wordTrace_eq_of_isHighestWeightSum C s ρ' hq wt ρ hρ' hρ w₁ w₀ hw₁ hw₀ u

end OneColour

variable {F : Type*} [Field F] {s : Fˣ}

/-- **The coloured Jones polynomial of a braid word is the quantum `sl₂` invariant of its
closure**, a framed link, all components coloured by the irreducible module of dimension
`n + 1`. -/
theorem isLinkValue_iff_eq_framed {m k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    {u : List (Fin (k - 1) × Bool)} {e : Fin (m + 1) → ReshetikhinTuraev.Component u}
    (hfc : Braid.IsFramedClosure u L e) (hs : ¬ IsOfFinOrder s) (n : ℕ) (x : F) :
    IsLinkValue (typeA 1) s L (fun _ _ => (n : ℤ)) x ↔
      x = eval₂ (Int.castRingHom F) s⁻¹ (framed (n + 1) k u) := by
  have hk : k ≠ 0 := by
    obtain ⟨f, -⟩ := id hfc
    exact (f 0).pos.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hs4 : (s : F) ^ 4 ≠ 1 := fun h => hs (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num,
    Units.ext (by rwa [Units.val_pow_eq_pow_val, Units.val_one])⟩)
  have key : ∀ y, IsLinkValue (typeA 1) s L (fun _ _ => (n : ℤ)) y →
      y = eval₂ (Int.castRingHom F) s⁻¹ (framed (n + 1) (k + 1) u) := fun y hy => by
    rw [isLinkValue_const_eq_wordTrace hfc hy (weylRep s n hs4)
        (isHighestWeightSum_weylRep s hs4 hs n) isLongestWord_typeA_one,
      wordTrace_weylRep s n hs4 (pow_index_pow_ne_one _ s (isFiniteType_typeA 1) hs)]
  refine ⟨key x, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := exists_isLinkValue (typeA 1) s (isFiniteType_typeA 1) hs L (fun _ _ => (n : ℤ))
    fun _ _ => Int.natCast_nonneg n
  exact key y hy ▸ hy

/-- A framed link in `ℝ³` that is the closure of a braid word with the blackboard framing is, with
the self-linking numbers of its components, the framed closure of a word of the same braid. -/
theorem exists_isFramedClosure_of_isBlackboardClosure {n p : ℕ} {w : List (Fin (n - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    (h : Braid.IsBlackboardClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) {f : Fin p → ℤ}
    (hK : ∀ i, (K.component i).IsSelfLinkingNumber (f i)) :
    ∃ (u : List (Fin (n - 1) × Bool)) (e : Fin p → ReshetikhinTuraev.Component u),
      Braid.BraidGroup.mk n (FreeGroup.mk u) = Braid.BraidGroup.mk n (FreeGroup.mk w) ∧
        Braid.IsFramedClosure u ⟨K.toLink.toSphere, f⟩ e := by
  obtain ⟨u, K', hu, ⟨g, hg⟩, hb, hiso⟩ := h
  refine ⟨u, fun c => .mk u (g c), hu, g, K'.toLink, hg, hiso.toLink.symm.toSphere, fun _ => rfl,
    fun c => ?_⟩
  obtain ⟨ε₁, hε₁, h1⟩ := hg.exists_pos_linkingIntegral_pushoff_eq hb c
  obtain ⟨ε₂, hε₂, h2⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₃, hε₃, h3⟩ := (hK c).exists_linkingIntegral_pushoff_eq
  have h0 : 0 < min ε₁ (min ε₂ ε₃) := lt_min hε₁ (lt_min hε₂ hε₃)
  have e1 := h1 _ h0 (min_le_left _ _)
  have e2 := h2 _ h0 ((min_le_right _ _).trans (min_le_left _ _)) c
  have e3 := h3 _ h0 ((min_le_right _ _).trans (min_le_right _ _))
  rw [e2] at e1
  exact_mod_cast mul_left_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0) (e3.symm.trans e1)

/-- **The coloured Jones invariant of a framed link is its quantum `sl₂` invariant.**  Let `K` be a
framed link in `ℝ³` whose components have the self-linking numbers `f`, and let it be the closure,
with the blackboard framing, of the braid of a word `w`.  For a parameter `s = q ^ (1 / 2)` that is
not a root of unity the invariant of Reshetikhin and Turaev of `K`, all components coloured by the
irreducible module of dimension `r`, is the value of `ColoredJones.framed r` of the word at
`T = s⁻¹`. -/
theorem isLinkValue_iff_eq_invert_framed {m n r : ℕ} (hr : 1 ≤ r) {w : List (Fin (n - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) (m + 1)}
    (h : Braid.IsBlackboardClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    {f : Fin (m + 1) → ℤ} (hK : ∀ i, (K.component i).IsSelfLinkingNumber (f i))
    (hs : ¬ IsOfFinOrder s) (x : F) :
    IsLinkValue (typeA 1) s
        (⟨K.toLink.toSphere, f⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
        (fun _ _ => (r : ℤ) - 1) x ↔
      x = eval₂ (Int.castRingHom F) s (invert (framed r n w)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hr)
  obtain ⟨u, e, hu, hfc⟩ := exists_isFramedClosure_of_isBlackboardClosure h hK
  have h1 : framed (r + 1) n w = framed (r + 1) n u := by
    unfold framed
    rw [braidMatrix_congr _ n hu.symm]
  rw [eval₂_invert, Nat.succ_eq_add_one, h1, ← isLinkValue_iff_eq_framed hfc hs r x]
  simp

end FurtherNotions.ColouredJones
