/-
The values of the SO(3) invariant at p = 3 and the root exp (-π i / 3).
-/
import Canon.Lemmas.FurtherTheorems.IntegralForm.GluedPairing
import Canon.Lemmas.FurtherTheorems.IntegralForm.SignatureParity
import Canon.Lemmas.WRT.LevelThreeSurgeryValue

/-!
# The invariant `θ_p` at `p = 3` and `A = exp (-π i / 3)`

Here `η = κ = -1`, unknots have the value `1`, and a 3-manifold given by surgery on a framed link of
`k` components and signature `σ` has the value `(-1) ^ (1 + k - σ)`.  The number `k - σ` has the
parity of the first Betti number, so `θ_p` is an invariant: on a connected 3-manifold `M` with a
link it is `(-1) ^ (1 + b₁ M)`.

## Main results

* `FurtherTheorems.IntegralForm.eq_of_isPairValue_signRoot`: the value of a connected 3-manifold.
* `FurtherTheorems.IntegralForm.hasUniqueValues_signRoot`: every closed 3-manifold has one value.
-/

open scoped Manifold ContDiff
open BordismB Metric AlgebraicTopology WRT

noncomputable section

namespace FurtherTheorems.IntegralForm

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- The root `exp (-π i / 3)` satisfies `A³ = -1`. -/
theorem signRoot_pow_three : (signRoot : ℂ) ^ 3 = -1 := by
  rw [signRoot, Units.val_mk0, ← Complex.exp_nat_mul,
    show ((3 : ℕ) : ℂ) * -(Real.pi * Complex.I / 3) = -(Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- The root `exp (-π i / 3)` satisfies `A + A⁻¹ = 1`. -/
theorem signRoot_add_inv : (signRoot : ℂ) + ((signRoot⁻¹ : ℂˣ) : ℂ) = 1 := by
  have h0 : (signRoot : ℂ) + 1 ≠ 0 := fun h => by
    have h1 : (signRoot : ℂ) = -1 := eq_neg_of_add_eq_zero_left h
    have h2 := isPrimitiveRoot_signRoot.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num)
    rw [h1] at h2
    norm_num at h2
  have h : ((signRoot : ℂ) + 1) * ((signRoot : ℂ) ^ 2 - signRoot + 1) = 0 := by
    linear_combination signRoot_pow_three
  have h2 := (mul_eq_zero.1 h).resolve_left h0
  rw [Units.val_inv_eq_inv_val]
  field_simp
  linear_combination h2

/-- **The values of pairs** at `p = 3` and `A = exp (-π i / 3)`: a connected 3-manifold with a link
has minus one to its first Betti number and one. -/
theorem eq_of_isPairValue_signRoot [IsManifold I ∞ M] {Λ : Skein.FramedLink I M} {z : ℂ}
    (h : IsPairValue 3 signRoot M o Λ z) (x : M) :
    z = (-1) ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)) := by
  classical
  obtain ⟨D, oD, f, c, hD, rfl⟩ := h
  obtain ⟨k, L, ε, hL, hmat⟩ := exists_isSurgery_of_isPairDiagram hD
  have hpar := even_signature_add_of_isSurgery hL x
  have htw : twistFactor signRoot 1 = 1 := Units.ext (by simp [twistFactor, signRoot_pow_three])
  have hbr : LinkPoly.multiBracketAt signRoot D (fun a =>
      if c a = true then twistedColor signRoot (levelColours 3) (f a - D.linking oD a a)
      else Polynomial.C (((twistFactor signRoot 1 ^ (f a - D.linking oD a a) : ℂˣ) : ℂ)) *
        Polynomial.X) = 1 := by
    rw [LinkPoly.multiBracketAt_eq_prod_eval_one signRoot signRoot_add_inv]
    refine Finset.prod_eq_one fun a _ => ?_
    split <;> simp [twistedColor_levelColours_three, htw]
  have hsig : (((framedLinkingMatrix D oD f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature =
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature := by
    simp only [Matrix.signature]
    rw [Matrix.posInertia_map_intCast_eq_of_equiv ε ((framedLinkingMatrix D oD f).submatrix
        Subtype.val Subtype.val) _ hmat, Matrix.negInertia_map_intCast_eq_of_equiv ε
        ((framedLinkingMatrix D oD f).submatrix Subtype.val Subtype.val) _ hmat]
  rw [pairDiagramValue, hbr, mul_one, eta_three, kappa_three, hsig, Fintype.card_congr ε,
    Fintype.card_fin, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  set σ := ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature
  set b := Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)
  rw [show ((1 + k : ℕ) : ℤ) + -σ = ((1 + b : ℕ) : ℤ) + (σ + k + b) - 2 * (σ + b) by
    push_cast; ring, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), hpar.neg_one_zpow,
    (even_two_mul _).neg_one_zpow, mul_one, div_one]

/-- A product over the components of a space does not depend on how they are listed. -/
theorem prod_components {X R : Type*} [TopologicalSpace X] [CommMonoid R] {n n' : ℕ}
    {U : Fin n → Set X} {U' : Fin n' → Set X} (ho : ∀ i, IsOpen (U i)) (ho' : ∀ i, IsOpen (U' i))
    (hc : ∀ i, IsConnected (U i)) (hc' : ∀ i, IsConnected (U' i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hd' : ∀ i j, i ≠ j → Disjoint (U' i) (U' j))
    (hu : ⋃ i, U i = Set.univ) (hu' : ⋃ i, U' i = Set.univ) (g : Set X → R) :
    ∏ i, g (U i) = ∏ i, g (U' i) := by
  have key {m : ℕ} {V : Fin m → Set X} (ho : ∀ i, IsOpen (V i)) (hc : ∀ i, IsConnected (V i))
      (hd : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (hu : ⋃ i, V i = Set.univ) {i : Fin m} {x : X}
      (hx : x ∈ V i) : V i = connectedComponent x := by
    refine ((hc i).isPreconnected.subset_connectedComponent hx).antisymm
      (IsClopen.connectedComponent_subset ⟨?_, ho i⟩ hx)
    have : V i = (⋃ j ∈ {j | j ≠ i}, V j)ᶜ := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      refine ⟨fun hy j hj hy' => Set.disjoint_left.1 (hd j i hj) hy' hy, fun h => ?_⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hu ▸ Set.mem_univ y)
      by_contra hy
      exact h j (fun hji => hy (hji ▸ hj)) hj
    rw [this]
    exact (isOpen_biUnion fun j _ => ho j).isClosed_compl
  have hσ (i : Fin n) : ∃ j, U' j = U i := by
    obtain ⟨x, hx⟩ := (hc i).nonempty
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hu' ▸ Set.mem_univ x)
    exact ⟨j, (key ho' hc' hd' hu' hj).trans (key ho hc hd hu hx).symm⟩
  choose σ hσ using hσ
  refine Fintype.prod_bijective σ ⟨fun i i' h => ?_, fun j => ?_⟩ _ _ fun i => by rw [hσ]
  · by_contra hne
    obtain ⟨x, hx⟩ := (hc i).nonempty
    exact Set.disjoint_left.1 (hd i i' hne) hx (hσ i' ▸ h ▸ (hσ i).symm ▸ hx)
  · obtain ⟨x, hx⟩ := (hc' j).nonempty
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hu ▸ Set.mem_univ x)
    refine ⟨i, by_contra fun hne => Set.disjoint_left.1 (hd' _ j hne) ?_ hx⟩
    rwa [hσ]

open Classical in
/-- **The values at the second root.** At `p = 3` and `A = exp (-π i / 3)` the invariant `θ_p` has
at most one value. -/
theorem hasUniqueValues_signRoot : HasUniqueValues 3 signRoot := by
  intro E E' X L z z' h h'
  obtain ⟨-, -, n, U, v, hc, hd, hu, hv, rfl⟩ := h
  obtain ⟨-, -, n', U', v', hc', hd', hu', hv', rfl⟩ := h'
  let g : Set X.toBordismB.carrier → ℂ := fun s =>
    if h : s.Nonempty then
      (-1) ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup s ⟨h.some, h.some_mem⟩) →+ ℝ))
    else 1
  have key {m : ℕ} {V : Fin m → TopologicalSpace.Opens X.toBordismB.carrier} {w : Fin m → ℂ}
      (hc : ∀ i, IsConnected (V i : Set X.toBordismB.carrier))
      (hw : ∀ i, ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (V i))
        (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (V i)),
        oU.Preserves X.toBordismB.orientation Subtype.val ∧
        (Λ : Set (V i)) = Subtype.val ⁻¹' (L : Set X.toBordismB.carrier) ∧
        IsPairValue 3 signRoot (V i) oU Λ (w i)) (i : Fin m) : w i = g (V i) := by
    obtain ⟨oU, Λ, -, -, hp⟩ := hw i
    rw [show g (V i) = _ from dif_pos (hc i).nonempty]
    exact eq_of_isPairValue_signRoot hp _
  rw [Fintype.prod_congr _ _ (key hc hv), Fintype.prod_congr _ _ (key hc' hv')]
  exact congrArg _ (prod_components (U := fun i => (U i : Set X.toBordismB.carrier))
    (U' := fun i => (U' i : Set X.toBordismB.carrier)) (fun i => (U i).isOpen)
    (fun i => (U' i).isOpen) hc hc'
    (fun i j hij => TopologicalSpace.Opens.coe_disjoint.2 (hd i j hij))
    (fun i j hij => TopologicalSpace.Opens.coe_disjoint.2 (hd' i j hij)) hu hu' g)

end FurtherTheorems.IntegralForm
