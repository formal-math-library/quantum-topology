/-
The rates of insertions of the map of the first hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LastPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Spectrum
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Stacks

/-!
# The map of the first hole

The insertions of the map of the first hole can be moved into the neck around this hole.  So the law
for necks bounds their rates, whatever the other insertions are.

## Main results

* `FurtherProofs.PropertyP.IsSpectrum.insertionForm_eq_zero`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S] {a b E : N → ℂ} {c : ℝ} {L : List (ℝ × (N → ℂ))}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {J : S × ℝ → N} {ρ : ℝ} {v : N → ℍ[ℝ]}
  (H : IsStack a b ((c, E) :: L)) (hc : 0 < c) (hL : ∀ h ∈ L, c < h.1)
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
  (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
  (hb : ∃ (o : Manifold.Orientation (𝓡 2) S) (u : S → ℂ) (m : ℤ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧
    (∀ s, ‖u s‖ = 1) ∧ Odd m ∧ circlePairing o u (fun s => b (J (s, 0))) = m)

include hc hL hJ hρ hb in
/-- **Rates of the insertions of the map of the first hole.** -/
theorem IsSpectrum.insertionForm_eq_zero {n : Counting} {α : ℝ} {σ : ℤ → Finset ℂ}
    (hσ : IsSpectrum n α σ) (hn : IsInvariant n)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1) {X : TwistedSpace}
    (hX : X.IsConnected) {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    {κ : Type*} (w : κ → {E : N → ℂ // IsCircleMap E}) {i : κ}
    (hi : w i = ⟨E, (H.hole _ List.mem_cons_self).2⟩) (p : MvPolynomial κ ℂ) :
    insertionForm n ((H.slab hf).map hj.isPart) l (fun k => H.angle hf hj (w k))
      ((∏ r ∈ σ (complexity E), (MvPolynomial.X i - MvPolynomial.C r)) * p) = 0 := by
  classical
  set K := hJ.neck hf H.left H.right hb
  obtain ⟨k, ε, hε, hερ, hk, hkv, hkb⟩ := H.exists_neckMap hc hL hf hJ hρ hb hv hv1
  set S' := (H.slab hf).map hj.isPart
  have hfree : S'.IsFree l (slotTime 0) 1 := fun p hp x hx hxS =>
    (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
  have hcE : K.complexity = complexity E := hJ.complexity_eq.symm
  -- words which end with copies of the map
  have h1 : ∀ (u : List κ) (q : Polynomial ℂ),
      insertionForm n S' l (fun k => H.angle hf hj (w k))
        (Polynomial.aeval (MvPolynomial.X i) q * (u.map MvPolynomial.X).prod) =
      sequenceForm (fun m => n X (K.places (hj.isPart.comp hk) m ++
        (S'.places 0 ((u.map w).map (H.angle hf hj)) ++ l))) q := by
    intro u q
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => rw [map_add, add_mul, map_add, hq, hq', map_add]
    | monomial m z =>
      rw [Polynomial.aeval_monomial, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
        sequenceForm_X_pow]
      congr 1
      have h2 : (MvPolynomial.X i ^ m * (u.map MvPolynomial.X).prod : MvPolynomial κ ℂ) =
          ((u ++ List.replicate m i).map MvPolynomial.X).prod := by
        rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, mul_comm]
      rw [h2, insertionForm_prod hn hX hl hfree,
        ← H.number_neck hL hf hJ hb hn hX hj hl hlj hε hερ hk hkb (u.map w) m, IsStack.number]
      simp [S', hi, List.map_map, Function.comp_def]
  -- the places before the holes do not meet the neck
  have h2 : ∀ u : List κ, IsSeparated (S'.places 0 ((u.map w).map (H.angle hf hj)) ++ l) := fun u =>
    Slab.isSeparated_places hl hfree
  have h3 : ∀ x, 0 ≤ ((H.cylinder hf).base (k x)).1 := fun x => by
    have h4 := (abs_lt.1 ((Complex.abs_re_le_norm (K.plane x)).trans_lt
      (SurfaceNeck.base_mem x).2)).1
    have h5 := hερ.trans_le (min_le_left _ _)
    rw [hkb]
    simp only
    nlinarith
  have h4 : ∀ u : List κ, insertionForm n S' l (fun k => H.angle hf hj (w k))
      ((∏ r ∈ σ (complexity E), (MvPolynomial.X i - MvPolynomial.C r)) *
        (p * (u.map MvPolynomial.X).prod)) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C z =>
      intro u
      have h5 := hσ.bound (hj.isPart.comp hk) (hv.comp (hJ.contMDiff.comp
        (contMDiff_id.prodMk contMDiff_const))) (fun s => hv1 _)
        (hj.carriesField.comp hkv hj.isPart hk) hX (h2 u) (H.disjoint_zeros hf hj hlj h3) 1
      rw [← h1, hcE, mul_one, map_prod] at h5
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h5
      rw [mul_left_comm, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul]
      exact (congrArg (z • ·) h5).trans (smul_zero z)
    | add p q hp hq => intro u; rw [add_mul, mul_add, map_add, hp, hq, add_zero]
    | mul_X p k hp =>
      intro u
      have := hp (k :: u)
      rwa [List.map_cons, List.prod_cons, ← mul_assoc p] at this
  simpa using h4 []

end FurtherProofs.PropertyP
