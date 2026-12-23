/-
Redshirts of a glued manifold and residual fields orthogonal to them.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.ClassCoordinates
import Canon.Lemmas.FurtherNotions.BVBFV.CompatibleIff
import Canon.FurtherTheorems.BVBFVGluing

/-!
# Redshirts

The integral over the seam of residual fields of the two pieces of a glued manifold has dual bases,
up to the fields on which it vanishes: the redshirts.  The residual fields of the glued manifold can
be embedded in those of the pieces orthogonally to them.  To this end a compatible identification is
changed by images of redshirts across the seam, which pair to zero with all that extends over the
seam.

## Main results

* `FurtherTheorems.BVBFVGluing.exists_dual_families`: dual families of a bilinear map.
* `FurtherTheorems.BVBFVGluing.exists_redshirts`: the redshirts.
* `FurtherTheorems.BVBFVGluing.exists_orthogonal_identification`: the embedding.
-/

open scoped Manifold ContDiff Classical
open Manifold Module BVBFV FurtherNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

/-- **A bilinear map has dual families** through which it factors. -/
theorem exists_dual_families {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] (s : V →ₗ[K] W →ₗ[K] K) :
    ∃ (r : ℕ) (v : Fin r → V) (w : Fin r → W),
      (∀ i j, s (v i) (w j) = if i = j then 1 else 0) ∧
        ∀ x y, s x y = ∑ j, s x (w j) * s (v j) y := by
  let b := finBasis K (LinearMap.range s)
  choose v hv using fun i => (b i).2
  have hsurj : Function.Surjective (LinearMap.range s).subtype.flip :=
    LinearMap.flip_surjective_iff₁.2 Subtype.val_injective
  choose w hw using fun j => hsurj (b.coord j)
  have hw' : ∀ x j, s x (w j) = b.repr ⟨s x, x, rfl⟩ j := fun x j =>
    LinearMap.congr_fun (hw j) ⟨s x, x, rfl⟩
  refine ⟨_, v, w, fun i j => ?_, fun x y => ?_⟩
  · rw [hw', show (⟨s (v i), v i, rfl⟩ : LinearMap.range s) = b i from Subtype.ext (hv i),
      b.repr_self, Finsupp.single_apply]
  · have h := congrArg (fun φ : LinearMap.range s => φ.1 y) (b.sum_repr ⟨s x, x, rfl⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by rw [hw', ← hv]

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

section Redshirts

variable (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂)

/-- The integral over the seam of two representatives pairs their classes. -/
theorem seamProduct_eq {p q : ℕ} (b : P₂.cohomologyB q) (a : P₁.cohomologyA p) :
    seamProduct G g₁ g₂ b a = G.classSeamPairing p q b a := by
  conv_rhs => rw [← g₂.classB_repB q b, ← g₁.classA_repA p a, G.classSeamPairing_apply]
  rfl

/-- **Redshirts exist.** -/
theorem exists_redshirts :
    ∃ (J : Type) (_ : Fintype J) (deg : J → ℕ) (e : ∀ j, P₁.cohomologyA (deg j))
      (f : ∀ j, P₂.cohomologyB (n - deg j)),
      (∀ i j, (i = j → seamProduct G g₁ g₂ (f i) (e j) = 1) ∧
        (i ≠ j → seamProduct G g₁ g₂ (f i) (e j) = 0)) ∧
      ∀ {p q : ℕ} (a : P₁.cohomologyA p) (b : P₂.cohomologyB q), seamProduct G g₁ g₂ b a =
        ∑ j, seamProduct G g₁ g₂ b (e j) * seamProduct G g₁ g₂ (f j) a := by
  have hfin := P₂.finiteDimensional_cohomologyB
  choose r f e hef hs using fun p => exists_dual_families (G.classSeamPairing p (n - p))
  simp only [seamProduct_eq]
  have h0 : ∀ {p q : ℕ} (a : P₁.cohomologyA p) (b : P₂.cohomologyB q), q + p ≠ n →
      G.classSeamPairing p q b a = 0 := fun a b h => by rw [G.classSeamPairing_eq_zero h]; rfl
  refine ⟨(p : Fin (n + 1)) × Fin (r p), inferInstance, fun j => j.1, fun j => e j.1 j.2,
    fun j => f j.1 j.2, fun i j => ⟨?_, fun hij => ?_⟩, fun {p q} a b => ?_⟩
  · rintro rfl
    exact (hef _ _ _).trans (if_pos rfl)
  · obtain ⟨p, i⟩ := i
    obtain ⟨p', j⟩ := j
    by_cases hp : p = p'
    · subst hp
      exact (hef _ _ _).trans (if_neg fun h => hij (congrArg (Sigma.mk p) h))
    · refine h0 _ _ fun h => hp (Fin.ext ?_)
      have := p.2
      dsimp only at h
      omega
  · by_cases hpq : q + p = n
    · obtain rfl : q = n - p := by omega
      rw [hs, Fintype.sum_sigma]
      symm
      refine Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1)) (fun p' _ hp' => ?_)
        fun h => absurd (Finset.mem_univ _) h
      refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (h0 _ _ fun h => hp' ?_) _
      exact Fin.ext (show (p' : ℕ) = p by dsimp only at h; omega)
    · rw [h0 _ _ hpq]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      by_cases h : q + j.1 = n
      · refine mul_eq_zero_of_right _ (h0 _ _ fun h' => hpq ?_)
        have := j.1.2
        dsimp only at h'
        omega
      · exact mul_eq_zero_of_left (h0 _ _ h) _

end Redshirts

section Orthogonal

variable {J : Type} [Fintype J] {deg : J → ℕ} (e : ∀ j, P₁.cohomologyA (deg j))
  (f : ∀ j, P₂.cohomologyB (n - deg j))

/-- Maps of `A`-fields to the second piece can be changed by images across the seam. -/
theorem exists_correctionA (hdeg : ∀ j, deg j ≤ n)
    (τ₀ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p) :
    ∃ τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p, ∀ p q b x,
      classPairing P₂ p q b (τ p x) = classPairing P₂ p q b (τ₀ p x) -
        ∑ j, classPairing P₂ p (n - deg j) (f j) (τ₀ p x) *
          G.classSeamPairing (deg j) q b (e j) := by
  have hD : ∀ p j, ∃ D : P₂.cohomologyA p, p = deg j + 1 → ∀ q b,
      classPairing P₂ p q b D = G.classSeamPairing (deg j) q b (e j) := fun p j => by
    by_cases h : p = deg j + 1
    · have hj := hdeg j
      obtain ⟨D, hD⟩ := surjective_classPairing_flip P₂ (show n - deg j + p = n + 1 by omega)
        ((G.classSeamPairing (deg j) (n - deg j)).flip (e j))
      refine ⟨D, fun _ q b => ?_⟩
      by_cases hq : q = n - deg j
      · subst hq
        exact LinearMap.congr_fun hD b
      · rw [classPairing_eq_zero P₂ (by omega), G.classSeamPairing_eq_zero (by omega)]
        rfl
    · exact ⟨0, fun h' => absurd h' h⟩
  choose D hD using hD
  refine ⟨fun p => τ₀ p -
    ∑ j, ((classPairing P₂ p (n - deg j) (f j)).comp (τ₀ p)).smulRight (D p j),
    fun p q b x => ?_⟩
  simp only [LinearMap.sub_apply, map_sub, LinearMap.sum_apply, map_sum,
    LinearMap.smulRight_apply, map_smul, smul_eq_mul, LinearMap.comp_apply]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
  by_cases h : p = deg j + 1
  · rw [hD p j h]
  · have hj := hdeg j
    rw [classPairing_eq_zero P₂ (q := n - deg j) (by omega), LinearMap.zero_apply,
      LinearMap.zero_apply, zero_mul, zero_mul]

/-- Maps of `B`-fields to the first piece can be changed by images across the seam. -/
theorem exists_correctionB (hdeg : ∀ j, deg j ≤ n)
    (σ₀ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q) :
    ∃ σ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q, ∀ p q a y,
      classPairing P₁ p q (σ q y) a = classPairing P₁ p q (σ₀ q y) a -
        ∑ j, classPairing P₁ (deg j) q (σ₀ q y) (e j) *
          G.classSeamPairing p (n - deg j) (f j) a := by
  have hD : ∀ q j, ∃ D : P₁.cohomologyB q, q = n - deg j + 1 → ∀ p a,
      classPairing P₁ p q D a = G.classSeamPairing p (n - deg j) (f j) a := fun q j => by
    by_cases h : q = n - deg j + 1
    · have hj := hdeg j
      obtain ⟨D, hD⟩ := surjective_classPairing P₁ (show q + deg j = n + 1 by omega)
        (G.classSeamPairing (deg j) (n - deg j) (f j))
      refine ⟨D, fun _ p a => ?_⟩
      by_cases hp : p = deg j
      · subst hp
        exact LinearMap.congr_fun hD a
      · rw [classPairing_eq_zero P₁ (by omega), G.classSeamPairing_eq_zero (by omega)]
        rfl
    · exact ⟨0, fun h' => absurd h' h⟩
  choose D hD using hD
  refine ⟨fun q => σ₀ q -
    ∑ j, (((classPairing P₁ (deg j) q).flip (e j)).comp (σ₀ q)).smulRight (D q j),
    fun p q a y => ?_⟩
  simp only [LinearMap.sub_apply, map_sub, LinearMap.sum_apply, map_sum,
    LinearMap.smulRight_apply, map_smul, smul_eq_mul, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearMap.smul_apply]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
  by_cases h : q = n - deg j + 1
  · rw [hD q j h]
  · have hj := hdeg j
    rw [classPairing_eq_zero P₁ (p := deg j) (by omega), LinearMap.zero_apply,
      LinearMap.zero_apply, zero_mul, zero_mul]

/-- What extends over the seam is not paired there with a field of the second piece. -/
theorem classSeamPairing_restrictionA {p q : ℕ} {res : P.closedA p → P₁.closedA p}
    {r : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
    (hres : ∀ α, (res α).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (hr : ∀ α, r (P.classA p α) = P₁.classA p (res α)) (x : P.cohomologyA p)
    (b : P₂.cohomologyB q) : G.classSeamPairing p q b (r x) = 0 := by
  by_cases hpq : q + p = n
  · obtain ⟨α, rfl⟩ := classA_surjective P p x
    obtain ⟨β, rfl⟩ := classB_surjective P₂ q b
    rw [hr, G.classSeamPairing_apply, hres, G.pullback_seam₁]
    exact G.seam_eq_zero_of_restriction₁ hpq β α
  · rw [G.classSeamPairing_eq_zero hpq]
    rfl

/-- What extends over the seam is not paired there with a field of the first piece. -/
theorem classSeamPairing_restrictionB {p q : ℕ} {res : P.closedB q → P₂.closedB q}
    {r : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
    (hres : ∀ β, (res β).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    (hr : ∀ β, r (P.classB q β) = P₂.classB q (res β)) (a : P₁.cohomologyA p)
    (y : P.cohomologyB q) : G.classSeamPairing p q (r y) a = 0 := by
  by_cases hpq : q + p = n
  · obtain ⟨α, rfl⟩ := classA_surjective P₁ p a
    obtain ⟨β, rfl⟩ := classB_surjective P q y
    rw [hr, G.classSeamPairing_apply, hres, G.pullback_seam₂]
    exact G.seam_eq_zero_of_restriction₂ hpq β α
  · rw [G.classSeamPairing_eq_zero hpq]
    rfl

variable {e f} (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂)

/-- **The residual fields of a glued manifold can be embedded orthogonally to redshirts.** -/
theorem exists_orthogonal_identification
    (hef : ∀ i j, (i = j → seamProduct G g₁ g₂ (f i) (e j) = 1) ∧
      (i ≠ j → seamProduct G g₁ g₂ (f i) (e j) = 0)) :
    ∃ Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g,
      (∃ b₁ b₂ b, IsResidualPairing P₁ b₁ ∧ IsResidualPairing P₂ b₂ ∧
        IsResidualPairing P b ∧ IsCompatibleIdentification G b₁ b₂ b Φ) ∧
      (∀ j p (x : P.cohomologyA p), P₂.wedgeIntegral (g₂.repB _ (f j)).1.1
        (g₂.repA p (componentA P₂ p (Φ _ (residualA P p x)).2)).1.1 = 0) ∧
      ∀ j q (y : P.cohomologyB q), P₁.wedgeIntegral
        (g₁.repB q (componentB P₁ q (Φ _ (residualB P q y)).1)).1.1 (g₁.repA _ (e j)).1.1 = 0 := by
  have hb₁ := isResidualPairing_residualPairing P₁
  have hb₂ := isResidualPairing_residualPairing P₂
  have hb := isResidualPairing_residualPairing P
  have hdeg : ∀ j, deg j ≤ n := fun j => by
    by_contra h
    have h1 := (hef j j).1 rfl
    rw [seamProduct_eq, G.classSeamPairing_eq_zero (by omega)] at h1
    exact zero_ne_one h1
  have hδ : ∀ i j, G.classSeamPairing (deg j) (n - deg i) (f i) (e j) = if i = j then 1 else 0 :=
    fun i j => by
      rw [← seamProduct_eq G g₁ g₂]
      split_ifs with h
      exacts [(hef i j).1 h, (hef i j).2 h]
  obtain ⟨Φ₀, hΦ₀⟩ := G.exists_compatibleIdentification hb₁ hb₂ hb
  choose resA rA hresA hA using G.exists_restrictionA
  choose resB rB hresB hB using G.exists_restrictionB
  have hrA : ∀ p α α₁, α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
      rA p (P.classA p α) = P₁.classA p α₁ := fun p α α₁ h =>
    (hA p α).trans (congrArg _ (Subtype.ext (Subtype.ext ((hresA p α).trans h.symm))))
  have hrB : ∀ q β β₂, β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
      rB q (P.classB q β) = P₂.classB q β₂ := fun q β β₂ h =>
    (hB q β).trans (congrArg _ (Subtype.ext (Subtype.ext ((hresB q β).trans h.symm))))
  obtain ⟨τ₀, σ₀, h₀, -, -⟩ := exists_maps_of_compatible G hrA hrB hb₁ hb₂ hb hΦ₀
  obtain ⟨τ, hτ⟩ := exists_correctionA G e f hdeg τ₀
  obtain ⟨σ, hσ⟩ := exists_correctionB G e f hdeg σ₀
  have hτσ : ∀ p q x y, classPairing P₁ p q (σ q y) (rA p x) + classPairing P₂ p q (rB q y) (τ p x)
      = classPairing P p q y x := fun p q x y => by
    simp only [hτ, hσ, classSeamPairing_restrictionA G (hresA p) (hA p),
      classSeamPairing_restrictionB G (hresB q) (hB q), mul_zero, Finset.sum_const_zero, sub_zero,
      h₀]
  let Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g := fun g =>
    (residualMap rA σ g).prod (residualMap τ rB g)
  obtain ⟨-, -, -, hΦA, hΦB⟩ := BoundaryGluing.residualMap_spec hb₁ hb₂ hb rA rB τ σ
    fun q p y x => hτσ p q x y
  have hΦ := isCompatibleIdentification_of_maps (Φ := Φ) G hrA hrB hτσ hb₁ hb₂ hb hΦA hΦB
  refine ⟨Φ, ⟨residualPairing P₁, residualPairing P₂, residualPairing P, hb₁, hb₂, hb, hΦ⟩,
    fun j p x => ?_, fun j q y => ?_⟩
  · have h : componentA P₂ p (Φ _ (residualA P p x)).2 = τ p x :=
      (congrArg (fun z => componentA P₂ p z.2) (hΦA p x)).trans (componentA_residualA P₂ p _)
    rw [wedgeIntegral_rep, h, hτ]
    simp [hδ]
  · have h : componentB P₁ q (Φ _ (residualB P q y)).1 = σ q y :=
      (congrArg (fun z => componentB P₁ q z.1) (hΦB q y)).trans (componentB_residualB P₁ q _)
    rw [wedgeIntegral_rep, h, hσ]
    simp [hδ]

end Orthogonal

end FurtherTheorems.BVBFVGluing
