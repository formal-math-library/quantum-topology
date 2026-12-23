/-
Lescop's sum of a knot with a chain of meridians.
-/
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Lescop.BlowDownInertia
import Canon.Lemmas.Lescop.UnitStep
import Canon.Lemmas.LinearAlgebra.ChainSnoc
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.FurtherProofs.IntegralGamma.ChainFraction
import Canon.Lemmas.FurtherProofs.IntegralGamma.Meridian
import Canon.Lemmas.FurtherProofs.IntegralGamma.Proofs.SurgeryValue

/-!
# A knot with a chain of meridians

Lescop's sum of a chain is a quadratic function of its last framing.  At framing one the last
meridian may be blown down, so the sum is known there from the shorter chain, and with the
determinants it is known everywhere.  By induction it is `ζ Q - (P Σ + R) / 24`, where `ζ` belongs
to the knot, `P / Q` is the continued fraction, `Σ` the sum of the framings and `R` the determinant
of the chain without its last component.

## Main definitions and results

* `FurtherProofs.IntegralGamma.linkSum`: Lescop's sum, read in space.
* `FurtherProofs.IntegralGamma.exists_chainLink`
-/

noncomputable section

open Finset Function Lescop Matrix
open scoped Manifold ContDiff
open Metric (sphere)

namespace FurtherProofs.IntegralGamma

/-- Lescop's sum of a link with framing matrix `E`. -/
def linkSum {n : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (E : Matrix (Fin n) (Fin n) ℤ) : ℚ :=
  formulaSum E fun J => sphereZeta (L.sublink (J.orderEmbOfFin rfl).toEmbedding)

/-- Lescop's sum of a framed knot. -/
theorem linkSum_knot (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (E : Matrix (Fin 1) (Fin 1) ℤ) :
    linkSum K E = sphereZeta K - ((E 0 0 : ℚ) ^ 2 + 1) / 24 := by
  have : IsEmpty {i : Fin 1 // i ∉ (Finset.univ : Finset (Fin 1))} :=
    ⟨fun i => i.2 (Finset.mem_univ _)⟩
  have hK : sphereZeta (K.sublink ((Finset.univ : Finset (Fin 1)).orderEmbOfFin rfl).toEmbedding) =
      sphereZeta K :=
    sphereZeta_sublink_of_range (L := K) (f := .refl _) one_pos (by
      rw [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin, Finset.coe_univ]
      exact Set.range_id.symm)
  rw [linkSum, formulaSum, show ((Finset.univ : Finset (Finset (Fin 1))).filter (·.Nonempty)) =
    {Finset.univ} by decide, Finset.sum_singleton, Matrix.det_isEmpty, hK,
    figureEightOn_eq_figureEightLinking E Finset.univ (Equiv.subtypeUnivEquiv Finset.mem_univ).symm]
  simp [figureEightLinking, cycleWeight, sq]
  ring

/-- **Blowing down the last meridian.**  If surgery on a chain whose last component has framing one
gives the same manifold as surgery on the shorter chain with its last framing lowered by one, then
the sums differ by an eighth of the determinant. -/
theorem linkSum_chain_one {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 2)}
    (hL : ∀ a, L.linkingMatrix a = chain a) (hL' : ∀ a, L'.linkingMatrix a = chain a)
    (b : Fin l → ℤ) (e : ℤ) {M : BordismB.ClosedOrientedManifold 3}
    (hM : Kirby.IsSurgery ⟨L, Fin.snoc b (e - 1)⟩ M.carrier M.orientation)
    (hM' : Kirby.IsSurgery ⟨L', Fin.snoc (Fin.snoc b e) 1⟩ M.carrier M.orientation) :
    linkSum L' (chain (Fin.snoc (Fin.snoc b e) 1)) =
      linkSum L (chain (Fin.snoc b (e - 1))) - ((chain (Fin.snoc b (e - 1))).det : ℚ) / 8 := by
  have h := surgeryValue_eq_of_diffeomorphic hM hM'
    ⟨_, Manifold.Orientation.preserves_diffeomorph_refl _⟩
  set E := chain (Fin.snoc (Fin.snoc b e) 1 : Fin (l + 2) → ℤ) with hE
  set E' := chain (Fin.snoc b (e - 1) : Fin (l + 1) → ℤ) with hE'
  have hf : Set.range (Fin.castSuccEmb : Fin (l + 1) ↪ Fin (l + 2)) = {Fin.last (l + 1)}ᶜ :=
    Set.ext fun i => ⟨fun ⟨j, hj⟩ => hj ▸ Fin.castSucc_ne_last j,
      fun h => ⟨i.castPred h, Fin.castSucc_castPred i h⟩⟩
  have hk : E (Fin.last (l + 1)) (Fin.last (l + 1)) = 1 := by
    rw [hE, chain, of_apply, if_pos rfl, Fin.snoc_last]
  have hentry : ∀ i j, E' i j = E (Fin.castSuccEmb i) (Fin.castSuccEmb j) -
      1 * E (Fin.castSuccEmb i) (Fin.last (l + 1)) *
        E (Fin.last (l + 1)) (Fin.castSuccEmb j) := fun i j => by
    have h1 : E (Fin.last (l + 1)) j.castSucc = if j = Fin.last l then 1 else 0 := by
      rw [hE, (chain_isSymm _).apply j.castSucc, chain_castSucc_last]
    rw [Fin.coe_castSuccEmb, h1, hE, chain_castSucc_last, chain_castSucc_castSucc, Fin.init_snoc,
      hE', chain, chain, of_apply, of_apply]
    by_cases hij : i = j
    · subst hij
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp [(Fin.castSucc_lt_last i).ne]
    · have h2 : ¬(i = Fin.last l ∧ j = Fin.last l) := fun h => hij (h.1.trans h.2.symm)
      rw [if_neg hij, if_neg hij]
      by_cases h3 : i = Fin.last l <;> simp_all
  have hsE : E.IsSymm := chain_isSymm _
  have hsE' : E'.IsSymm := chain_isSymm _
  rw [surgeryValue, surgeryValue, IsLescopInvariant.ofFormulaValue,
    IsLescopInvariant.ofFormulaValue, hL, hL', ← hE, ← hE',
    neg_one_pow_negInertia_of_blowDown hsE hsE' hf (Or.inl rfl) hk hentry,
    signature_of_blowDown hsE hsE' hf (Or.inl rfl) hk hentry,
    det_of_blowDown hsE hf (Or.inl rfl) hk hentry] at h
  simp only [Int.cast_one, one_mul, Int.cast_add, mul_eq_mul_left_iff] at h
  have h' := h.resolve_right (pow_ne_zero _ (by norm_num))
  rw [linkSum, linkSum]
  linear_combination h'

/-- **The sum of a chain as a function of its last framing.** -/
theorem linkSum_chain_snoc {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 2)}
    (hL : L'.sublink Fin.castSuccEmb = L) (a : Fin (l + 1) → ℤ)
    (ha : chainState a 0 0 ≠ 0) (g : ℤ) :
    linkSum L' (chain (Fin.snoc a g)) = linkSum L' (chain (Fin.snoc a 1)) +
      ((g : ℚ) - 1) * linkSum L (chain a) -
        ((g : ℚ) - 1) * (((g : ℚ) + 1) * chainState a 0 0 - 2 * chainState a 0 1) / 24 := by
  let σ : Option (Fin (l + 1)) ≃ Fin (l + 2) := finSuccEquivLast.symm
  have hσ0 : σ none = Fin.last (l + 1) := finSuccEquivLast_symm_none
  have hσ : ∀ i, σ (some i) = i.castSucc := finSuccEquivLast_symm_some
  set v : Fin (l + 1) → ℤ := Pi.single (Fin.last l) 1
  have hcons : ∀ (g : ℤ) x y, consMatrix (chain a) v g x y = chain (Fin.snoc a g) (σ x) (σ y) := by
    intro g x y
    rcases x with _ | x <;> rcases y with _ | y <;>
      simp only [hσ0, hσ, consMatrix]
    · simp [chain]
    · rw [(chain_isSymm _).apply, chain_castSucc_last]
      simp [v, Pi.single_apply]
    · rw [chain_castSucc_last]
      simp [v, Pi.single_apply]
    · rw [chain_castSucc_castSucc, Fin.init_snoc]
  set ζ : Finset (Option (Fin (l + 1))) → ℚ := fun J =>
    sphereZeta (L'.sublink ((J.map σ.toEmbedding).orderEmbOfFin rfl).toEmbedding)
  have hsum : ∀ g : ℤ,
      linkSum L' (chain (Fin.snoc a g)) = formulaSum (consMatrix (chain a) v g) ζ :=
    fun g => (formulaSum_conj σ (fun _ => 1) (fun _ => one_mul 1)
      (fun x y => by rw [one_mul, mul_one, hcons]) fun J _ => rfl).symm
  have hdet : ∀ g : ℤ, (consMatrix (chain a) v g).det = chainState (Fin.snoc a g) 0 0 := fun g => by
    rw [← det_chain_eq_chainState, ← det_submatrix_equiv_self σ]
    exact congrArg Matrix.det (Matrix.ext fun x y => hcons g x y)
  have hbelow : formulaSum (chain a) (fun J => ζ (J.map Embedding.some)) = linkSum L (chain a) :=
    formulaSum_congr _ fun J hJ => by
      have e : L.sublink (J.orderEmbOfFin rfl).toEmbedding =
          L'.sublink ((J.orderEmbOfFin rfl).toEmbedding.trans Fin.castSuccEmb) := by
        rw [← hL]
        exact Knot.Link.ext fun _ _ => rfl
      rw [e]
      refine sphereZeta_sublink_of_range (card_pos.2 hJ) ?_
      simp only [Embedding.coe_trans, Set.range_comp, RelEmbedding.coe_toEmbedding,
        range_orderEmbOfFin, coe_map]
      rw [← Set.image_comp]
      exact Set.image_congr fun i _ => hσ i
  have hu : IsUnit ((chain a).map (Int.cast : ℤ → ℚ)).det := by
    rw [← Int.cast_det, det_chain_eq_chainState]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 ha)
  have hw : (chain a).map (Int.cast : ℤ → ℚ) *ᵥ
      (((chain a).map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (v i : ℚ)) = fun i => (v i : ℚ) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hq := det_consMatrix_eq_mul hw 0
  have h0 : chainState (Fin.snoc a 0 : Fin (l + 2) → ℤ) 0 0 = -chainState a 0 1 := by
    rw [chainState_snoc]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hdet, det_chain_eq_chainState, h0] at hq
  rw [hsum, hsum, formulaSum_consMatrix_sub hw (chain_isSymm a) g 1 ζ, hbelow,
    det_chain_eq_chainState]
  push_cast at hq ⊢
  linear_combination ((g : ℚ) - 1) / 12 * hq

/-- The linking matrix of a chain with one more meridian. -/
theorem linkingMatrix_eq_chain {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 2)}
    (hsub : L'.sublink Fin.castSuccEmb = L)
    (hlk : ∀ i, L'.sphereLinkingNumber i.castSucc (Fin.last (l + 1)) =
      if i = Fin.last l then 1 else 0)
    (hL : ∀ a, L.linkingMatrix a = chain a) (a : Fin (l + 2) → ℤ) :
    L'.linkingMatrix a = chain a := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Knot.Link.linkingMatrix_apply_self]
    simp [chain]
  rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast j =>
      rw [Knot.Link.sphereLinkingNumber_symm, hlk, (chain_isSymm a).apply j.castSucc,
        chain_castSucc_last]
  | cast i =>
    induction j using Fin.lastCases with
    | last => rw [hlk, chain_castSucc_last]
    | cast j =>
      have hne : i ≠ j := fun h => hij (congrArg Fin.castSucc h)
      rw [chain_castSucc_castSucc, ← hL, Knot.Link.linkingMatrix_apply_of_ne _ _ hne, ← hsub,
        Knot.Link.sphereLinkingNumber_sublink]
      rfl

/-- **A knot with a chain of meridians.**  Its linking matrices are those of chains, every rational
surgery on the knot may be done on it, and Lescop's sum is a function of `ζ` of the knot and of the
continued fraction. -/
theorem exists_chainLink (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (l : ℕ) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1),
      (∀ a, L.linkingMatrix a = chain a) ∧
      (∀ (M : BordismB.ClosedOrientedManifold 3) (T : Knot.Tube K) (b : Fin l → ℤ) (c d : ℤ),
        T.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
          (fun _ => chainState b 0 0 * c - chainState b 0 1 * d)
          (fun _ => chainState b 1 0 * c - chainState b 1 1 * d) M.orientation →
        ∃ U : Knot.Tube L, U.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (Fin.snoc b c)
            (Fin.snoc (fun _ => 1) d) M.orientation) ∧
      ∀ b : Fin l → ℤ, IsHeadRegular b → ∀ g : ℤ, linkSum L (chain (Fin.snoc b g)) =
        sphereZeta K * chainState (Fin.snoc b g) 1 0 -
          (chainState (Fin.snoc b g) 0 0 * ((∑ i, (b i : ℚ)) + g) +
            chainState (Fin.snoc b g) 0 1) / 24 := by
  induction l with
  | zero =>
    refine ⟨K, fun a => ?_, fun M T b c d hT h => ⟨T, hT, ?_⟩, fun b _ g => ?_⟩
    · ext i j
      obtain rfl : j = i := Subsingleton.elim (α := Fin 1) j i
      rw [Knot.Link.linkingMatrix_apply_self]
      simp [chain]
    · convert h using 1 <;> ext i <;> fin_cases i <;> simp [Fin.snoc, chainState]
    · rw [linkSum_knot]
      simp [chainState, chain, Matrix.mul_apply, Fin.sum_univ_two, Fin.snoc]
      ring
  | succ l ih =>
    obtain ⟨L, hL, hLM, hLF⟩ := ih
    obtain ⟨L', hsub, hlk, hstep⟩ := L.exists_meridian (Fin.last l)
    have hL' := linkingMatrix_eq_chain hsub hlk hL
    have hone : ∀ c d : ℤ, (Fin.snoc (Function.update (Fin.snoc (fun _ => 1) c) (Fin.last l) 1) d :
        Fin (l + 2) → ℤ) = Fin.snoc (fun _ => 1) d := fun c d => by
      rw [Fin.update_snoc_last]
      congr 1
      exact funext fun i => Fin.lastCases (by simp) (fun i => by simp) i
    refine ⟨L', hL', fun M T b c d hT h => ?_, fun b hb g => ?_⟩
    · obtain ⟨b, e, rfl⟩ : ∃ b' e, b = Fin.snoc b' e :=
        ⟨Fin.init b, b (Fin.last l), (Fin.snoc_init_self b).symm⟩
      obtain ⟨U, hU, hUM⟩ := hLM M T b (e * c - d) c hT (by
        convert h using 1 <;> ext <;> rw [chainState_snoc] <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
      obtain ⟨U', hU', hUM'⟩ := hstep M U _ _ e c d hU (Fin.snoc_last _ _) (Fin.snoc_last _ _) hUM
      rw [hone, Fin.update_snoc_last] at hUM'
      exact ⟨U', hU', hUM'⟩
    · obtain ⟨b, e, rfl⟩ : ∃ b' e, b = Fin.snoc b' e :=
        ⟨Fin.init b, b (Fin.last l), (Fin.snoc_init_self b).symm⟩
      obtain ⟨U, hU, hUo, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L
        isOpen_univ (Set.subset_univ _)
      obtain ⟨M, hM⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
        { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
          orientation := Manifold.sphereOrientation 3 } U hUo
        (p := Fin.snoc b (e - 1)) (q := fun _ => 1) fun _ => isCoprime_one_right
      obtain ⟨U', hU', hM'⟩ := hstep M U _ _ e 1 1 hU (by simp) rfl hM
      have hq : (Fin.snoc (Function.update (fun _ => 1) (Fin.last l) 1) 1 : Fin (l + 2) → ℤ) =
          fun _ => 1 := by
        rw [Function.update_eq_self]
        exact funext fun i => Fin.lastCases (by simp) (fun i => by simp) i
      rw [Fin.update_snoc_last, hq] at hM'
      have hb' : IsHeadRegular b := by simpa only [Fin.init_snoc] using hb.2
      have e1 := linkSum_chain_snoc hsub (Fin.snoc b e) hb.1 g
      rw [linkSum_chain_one hL hL' b e (hM.isSurgery_sphere hU) (hM'.isSurgery_sphere hU'),
        hLF b hb' e, hLF b hb' (e - 1), det_chain_eq_chainState] at e1
      rw [e1, Fin.sum_univ_castSucc]
      simp only [chainState_snoc, Matrix.mul_apply, Fin.sum_univ_two, Fin.snoc_castSucc,
        Fin.snoc_last]
      simp
      ring

end FurtherProofs.IntegralGamma

end
