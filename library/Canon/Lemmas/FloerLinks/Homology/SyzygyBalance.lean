import Canon.Lemmas.FloerLinks.Homology.ResolutionBalance
import Canon.Lemmas.FloerLinks.Homology.InduceQuotient

/-!
# A resolution over a ring read over a quotient

Let `φ : T → A` be a surjection of graded rings, `I` its kernel, and let idempotents `e z`,
`z = zz j`, that sum to one in `A` have resolutions of `e z I` whose middle idempotents lie in
`I` and whose last shifts, at the place `L`, are at least `s`.  Then a projective resolution `P`
of an `A`-module that vanishes up to `m` stays exact on `P / I P` except at the place `L`, and
there too in the degrees up to `m + s`.

## Main results

* `FloerLinks.mem_ker_smul_top_of_syzygy`
* `FloerLinks.exists_induceMk_boundary`
-/

noncomputable section

universe u v w w'

open CategoryTheory

namespace FloerLinks

variable {k : Type w'} [CommRing k] {T A : Type u} [Ring T] [Ring A] [Algebra k T]
  {deg : ℤ → Submodule k T} [GradedRing deg] (φ : T →+* A)
  {σ : Type w} {e : σ → T} {J : Type v} [Fintype J] {zz : J → σ} {K : J → Set T}

variable (R : ∀ j, IdemResolution e deg (zz j) (K j)) (he : ∀ s, e s * e s = e s)
  (he0 : ∀ s, e s ∈ deg 0) (hKI : ∀ j, ∀ r ∈ K j, φ r = 0)
  (hIK : ∀ j r, φ r = 0 → e (zz j) * r ∈ K j) (hone : φ (∑ j, e (zz j)) = 1) {L : ℕ} {s : ℤ}
  (hmid : ∀ j n a, n + 1 ≠ L → φ (e ((R j).seq (n + 1) a)) = 0)
  (hlast : ∀ j n a, n + 1 = L → s ≤ (R j).shift (n + 1) a)
  {M P : ℕ → GradedModuleCatB deg} (ι : ∀ p, M (p + 1) ⟶ P p) (π : ∀ p, P p ⟶ M p)
  (hinj : ∀ p, Function.Injective (ι p).1) (hsurj : ∀ p, Function.Surjective (π p).1)
  (hzero : ∀ p y, (π p).1 ((ι p).1 y) = 0)
  (hex : ∀ p x, (π p).1 x = 0 → ∃ y, (ι p).1 y = x) (hproj : ∀ p, Module.Projective T (P p))
  {m : ℤ} (hM : ∀ a, φ a = 0 → ∀ x : M 0, a • x = 0) (hlow : ∀ j ≤ m, (M 0).deg j = ⊥)

include R he he0 hKI hIK hone hmid hlast hinj hsurj hzero hex hproj hM hlow in
/-- An element of a syzygy in `I P` lies in `I` times the syzygy, off the place `L` or in low
degrees. -/
theorem mem_ker_smul_top_of_syzygy {p : ℕ} {δ : ℤ} (h : p + 1 ≠ L ∨ δ ≤ m + s) {x : M (p + 1)}
    (hdeg : x ∈ (M (p + 1)).deg δ)
    (hx : (ι p).1 x ∈ RingHom.ker φ • (⊤ : Submodule T (P p))) :
    x ∈ RingHom.ker φ • (⊤ : Submodule T (M (p + 1))) := by
  have h0 : ∀ j, (R j).IsExactAt p δ (M 0) := fun j f hid hdeg hcycle => by
    refine ⟨0, fun a => ?_⟩
    simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero]
    by_cases hp : p + 1 = L
    · have hδ := h.resolve_left fun h => h hp
      have hs := hlast j p a hp
      have h' := hlow (δ - (R j).shift (p + 1) a) (by omega)
      exact ((AddSubgroup.mem_bot).1 (h' ▸ hdeg a)).symm
    · rw [← hid a, hM _ (hmid j p a hp) (f a)]
  have hchain : ∀ j i n, n + i = p → (R j).IsExactAt n δ (M i) := fun j i => by
    induction i with
    | zero => intro n hn; rw [show n = p by omega]; exact h0 j
    | succ i ih =>
      intro n hn
      exact (R j).isExactAt_of_shortExact he he0 (hinj i) (hex i) (hzero i) (hsurj i)
        (@IdemResolution.isExactAt_of_projective _ _ _ _ _ _ _ _ _ _ _ (R j) (P i) (hproj i) n δ)
        (ih (n + 1) (by omega))
  have hsub : (1 - ∑ j, e (zz j)) • x ∈ RingHom.ker φ • (⊤ : Submodule T (M (p + 1))) :=
    Submodule.smul_mem_smul (RingHom.mem_ker.2 (by rw [map_sub, map_one, hone, sub_self]))
      Submodule.mem_top
  have hsum : ∀ j, e (zz j) • x ∈ RingHom.ker φ • (⊤ : Submodule T (M (p + 1))) := fun j => by
    refine (R j).mem_smul_top_of_shortExact he he0 (fun r hr => RingHom.mem_ker.2 (hKI j r hr))
      (fun r hr => hIK j r (RingHom.mem_ker.1 hr)) (hinj p) (hex p) (hzero p) (hsurj p)
      (hchain j p 0 (zero_add p)) (by rw [← mul_smul, he]) ?_
      (by rw [map_smul]; exact Submodule.smul_mem _ _ hx)
    have := (M (p + 1)).smul_mem (he0 (zz j)) hdeg
    rwa [zero_add] at this
  have := add_mem hsub (sum_mem (fun j (_ : j ∈ Finset.univ) => hsum j))
  rwa [← Finset.sum_smul, ← add_smul, sub_add_cancel, one_smul] at this

include R he he0 hKI hIK hone hmid hlast hinj hsurj hzero hex hproj hM hlow in
/-- On `P / I P` a homogeneous cycle is a boundary, off the place `L` or in low degrees. -/
theorem exists_induceMk_boundary {p : ℕ} {δ : ℤ} (h : p + 1 ≠ L ∨ δ ≤ m + s) {v : P (p + 1)}
    (hdeg : v ∈ (P (p + 1)).deg δ)
    (hv : GradedModuleCatB.induceMk φ.toNonUnitalRingHom (P p) 1
      ((ι p).1 ((π (p + 1)).1 v)) = 0) :
    ∃ w, GradedModuleCatB.induceMk φ.toNonUnitalRingHom (P (p + 1)) 1
        ((ι (p + 1)).1 ((π (p + 1 + 1)).1 w)) =
      GradedModuleCatB.induceMk φ.toNonUnitalRingHom (P (p + 1)) 1 v := by
  have := hproj p
  have hmem := mem_ker_smul_top_of_syzygy φ R he he0 hKI hIK hone hmid hlast ι π hinj hsurj hzero
    hex hproj hM hlow h ((π (p + 1)).2 _ _ hdeg)
    (GradedModuleCatB.mem_ker_smul_top_of_induceMk_eq_zero φ (P p) hv)
  have htop : ((RingHom.ker φ • (⊤ : Submodule T (P (p + 1)))).map (π (p + 1)).1) =
      RingHom.ker φ • (⊤ : Submodule T (M (p + 1))) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 (hsurj (p + 1))]
  obtain ⟨u, hu, huv⟩ := htop.ge hmem
  obtain ⟨y, hy⟩ := hex (p + 1) (v - u) (by rw [map_sub, huv, sub_self])
  obtain ⟨w, rfl⟩ := hsurj (p + 1 + 1) y
  refine ⟨w, ?_⟩
  rw [hy]
  conv_rhs => rw [← sub_add_cancel v u, GradedModuleCatB.induceMk_add_right,
    GradedModuleCatB.induceMk_one_eq_zero_of_mem φ (P (p + 1)) hu, add_zero]

end FloerLinks
