/-
Lemmas only: the levels of a signed knot complex have no torsion if its hooks have rank one.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerApplications.LensSpace.Integral.FieldRank
import Canon.Lemmas.FloerApplications.LensSpace.Integral.LevelTorsion
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SignedKnotHooks
import Canon.Lemmas.FloerApplications.LensSpace.Integral.SignedHookGlue
import Canon.Lemmas.FloerApplications.LensSpace.Integral.StaircaseClasses

/-!
# Hooks of rank one and torsion

An isomorphism of a class of a signed hat complex with a hook of the signed knot complex gives the
hook one dimension of homology modulo a prime if the class has it.  If at a path the two axes and
the hooks of the levels strictly between the ends have one dimension modulo every prime, then no
level has torsion (Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*, proof of
Theorem 1.2).

## Main results

* `FurtherProofs.LensSpaceIntegral.regionDim_hook_eq_one_of_equiv`: a hook of rank one;
* `FurtherProofs.LensSpaceIntegral.isAddTorsionFree_lineGroup_of_hooks`: no torsion.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis KnotFloer
open FarFloer FarFloer.Signs FarFloer.LensSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

/-- **A class of one-dimensional homology gives its hook one.**  An isomorphism of the class over
the integers with the map of a hook passes to the hook the dimension of the class modulo a
prime. -/
theorem regionDim_hook_eq_one_of_equiv {G X : Type*} [Finite G] [Finite X] {A : G → ℤ} {t : ℤ}
    {l : ℕ} [Fact l.Prime] {D : (G × ℤ →₀ ZMod l) →ₗ[ZMod l] (G × ℤ →₀ ZMod l)}
    {d : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)} {P : Set X} (δ : (P →₀ ℤ) →ₗ[ℤ] (P →₀ ℤ))
    (hδ : ∀ x y, δ (single x 1) y = d (single (x : X) 1) y)
    (H : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ))
    (hH : ∀ v w,
      D (single (v, min 0 (t - A v)) 1) (w, min 0 (t - A w)) = (H (single v 1) w : ZMod l))
    (E : (P →₀ ℤ) ≃ₗ[ℤ] (G →₀ ℤ)) (hE : ∀ u, E (δ u) = H (E u))
    (hP : Nat.card P = 2 * blockRank (reduceMod d l) P + 1) :
    regionDim D A {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} = 1 := by
  classical
  obtain ⟨E₁, hE₁⟩ := exists_equiv_cast (R := ZMod l) E hE (reduceMod δ l) (reduceMod H l)
    (fun x y => by simp [reduceMod]) (fun v w => by simp [reduceMod])
  obtain ⟨Ψ, hsurj, hinj, hchain⟩ := exists_intertwine_hook (D := D) (A := A) (s := t)
    (d := reduceMod d l) (reduceMod δ l) (fun x y => by simp [reduceMod, hδ]) (reduceMod H l)
    (fun v w => by simp [reduceMod, hH]) E₁ hE₁
  have hf : Injective fun x : G => (x, min 0 (t - A x)) := fun x y h => congrArg Prod.fst h
  have hS : regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} =
      range fun x : G => (x, min 0 (t - A x)) := by
    ext ⟨x, a⟩
    show max a (a + A x - t) = 0 ↔ ∃ y, (y, min 0 (t - A y)) = (x, a)
    refine ⟨fun h => ⟨x, Prod.ext rfl (by simp only; omega)⟩, ?_⟩
    rintro ⟨y, hy⟩
    cases hy
    omega
  have hc : Nat.card P = Nat.card G := Nat.card_congr
    ((Finsupp.basisSingleOne.map E).indexEquiv Finsupp.basisSingleOne)
  have hg : Nat.card (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} : Set (G × ℤ)) =
      Nat.card G := by
    rw [hS]
    exact Nat.card_range_of_injective hf
  rw [regionDim, hg, blockRank_eq_of_intertwine Ψ hsurj hinj hchain, ← hc, hP]
  omega

/-- The hook of moved levels is the hook moved. -/
theorem regionDim_hook_sub_const {G : Type*} {k : Type*} [Field k]
    (E : (G × ℤ →₀ k) →ₗ[k] (G × ℤ →₀ k)) (A : G → ℤ) (c s : ℤ) :
    regionDim E (fun x => A x - c) {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
      regionDim E A {p : ℤ × ℤ | max p.1 (p.2 - (s + c)) = 0} := by
  unfold regionDim
  rw [show KnotFloer.regionBasis (fun x => A x - c) {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
      KnotFloer.regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - (s + c)) = 0} from
    Set.ext fun q => by
      show max q.2 (q.2 + (A q.1 - c) - s) = 0 ↔ max q.2 (q.2 + A q.1 - (s + c)) = 0
      omega]

/-- The value of a map of free modules at a point. -/
private theorem apply_eq_sum_support {P Q k : Type*} [CommRing k] (φ : (P →₀ k) →ₗ[k] (Q →₀ k))
    (w : P →₀ k) (z : Q) : φ w z = ∑ q ∈ w.support, w q * φ (single q 1) z := by
  conv_lhs => rw [← Finsupp.sum_single w, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- A block of a differential that no composite leaves and re-enters squares to zero. -/
private theorem block_sq_eq_zero {ι P k : Type*} [CommRing k]
    {E : (P →₀ k) →ₗ[k] (P →₀ k)} (hE : E ∘ₗ E = 0) {f : ι → P} (hf : Injective f)
    {d : (ι →₀ k) →ₗ[k] (ι →₀ k)} (hd : ∀ x y, E (single (f x) 1) (f y) = d (single x 1) y)
    (hout : ∀ x z q, q ∉ range f → E (single (f x) 1) q = 0 ∨ E (single q 1) (f z) = 0)
    (v : ι →₀ k) : d (d v) = 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single x a =>
    rw [← smul_single_one, map_smul, map_smul]
    suffices d (d (single x 1)) = 0 by rw [this, smul_zero]
    ext z
    have h0 : E (E (single (f x) 1)) (f z) = 0 :=
      congrArg (· (f z)) (LinearMap.congr_fun hE (single (f x) 1))
    rw [apply_eq_sum_support] at h0
    rw [apply_eq_sum_support, Finsupp.coe_zero, Pi.zero_apply, ← h0]
    refine Finset.sum_bij_ne_zero (fun y _ _ => f y) (fun y hy _ => ?_)
      (fun y _ _ y' _ _ h => hf h) (fun q hq hne => ?_) fun y _ _ => by rw [hd, hd]
    · rw [mem_support_iff] at hy ⊢
      rwa [hd]
    · obtain ⟨y, rfl⟩ : q ∈ range f := by
        by_contra hq'
        rcases hout x z q hq' with h | h <;> simp [h] at hne
      rw [hd, hd] at hne
      exact ⟨y, mem_support_iff.2 (left_ne_zero_of_mul hne), hne, rfl⟩

section Diagram

variable {D : PointedDiagram}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
  [Subsingleton (Fin D.k)] (i₀ : Fin D.k) {M : D.Generator → ℤ}
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (μ n : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
        μ - 2 * n = M x - M y)
  (A : AnalyticData D)
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {zp : D.Surface} (hzp : zp ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k))
  {L : D.Generator → ℤ} (hL : D.IsLevel {zp} L)

include hM hzp hL in
/-- **No torsion in the levels at one path**, from a square zero complex whose axes and hooks
strictly between `c - g` and `c + g` have one dimension of homology modulo every prime. -/
theorem isAddTorsionFree_lineGroup_of_hooks (hJ : A.IsPath J) {c g : ℤ}
    (hrange : ∀ x, |L x - c| ≤ g)
    (hsquare : ∀ (R : Type) [CommRing R],
      signedKnotDifferential o J R ∘ₗ signedKnotDifferential o J R = 0)
    (haxes : ∀ (l : ℕ) [Fact l.Prime],
      regionDim (signedKnotDifferential o J (ZMod l)) (fun x => L x - c)
          {p : ℤ × ℤ | p.1 = 0} = 1 ∧
        regionDim (signedKnotDifferential o J (ZMod l)) (fun x => L x - c)
          {p : ℤ × ℤ | p.2 = 0} = 1)
    (hhook : ∀ (l : ℕ) [Fact l.Prime] (s : ℤ), |s| < g →
      regionDim (signedKnotDifferential o J (ZMod l)) (fun x => L x - c)
        {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)
    (m : ℤ) : IsAddTorsionFree (lineGroup D {zp} o J L m) := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite ↥{x : D.Generator | L x = m}
  set δ := o.signedDifferential J (IsBlockedClass D {zp}) {x | L x = m}
  have hent : ∀ (R : Type) [CommRing R] (x y : ↥{x : D.Generator | L x = m}),
      signedKnotDifferential o J R (single (x.1, 0) 1) (y.1, 0) = ((δ (single x 1) y : ℤ) : R) :=
    fun R _ x y => by
      rw [signedKnotDifferential_single_apply o J i₀ hM,
        signedKnotEntry_point o J hzp i₀ hL (x.2.trans y.2.symm), blockedDifferential_single_apply]
      simp [δ, CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
        Finsupp.finsetSum_apply, single_apply]
  have hfil : ∀ (R : Type) [CommRing R] (p q : D.Generator × ℤ),
      signedKnotDifferential o J R (single p 1) q ≠ 0 →
        q.2 ≤ p.2 ∧ q.2 + L q.1 ≤ p.2 + L p.1 := fun R _ p q h =>
    filtered_of_signedKnotDifferential_ne_zero o i₀ hM R A hJ hzp hL h
  have hsq : ∀ v, δ (δ v) = 0 := by
    refine block_sq_eq_zero (f := fun x : ↥{x : D.Generator | L x = m} => (x.1, (0 : ℤ)))
      (hsquare ℤ) (fun x y h => Subtype.ext (congrArg Prod.fst h))
      (fun x y => by simpa using hent ℤ x y) fun x z q hq => ?_
    by_contra! h
    have h₁ := hfil ℤ _ _ h.1
    have h₂ := hfil ℤ _ _ h.2
    have hxm : L x.1 = m := x.2
    have hzm : L z.1 = m := z.2
    obtain ⟨y, a⟩ := q
    simp only at h₁ h₂
    exact hq ⟨⟨y, show L y = m by omega⟩, Prod.ext rfl (show (0 : ℤ) = a by omega)⟩
  exact isAddTorsionFree_level_of_hooks (D := fun l => signedKnotDifferential o J (ZMod l))
    (A := L) hrange (fun l _ => hsquare (ZMod l)) (fun l => hfil (ZMod l))
    (fun l x y a b => signedKnotDifferential_translate o J i₀ hM (ZMod l) x y a b) haxes hhook
    (d := δ) hsq fun l x y => hent (ZMod l) x y

end Diagram

end FurtherProofs.LensSpaceIntegral
