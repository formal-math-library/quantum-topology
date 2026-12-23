/-
Additive classes on the Deligne–Mumford spaces are multiples of Mumford's classes.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.HodgeTheory
import Canon.Lemmas.GromovWitten.Mumford.Additive
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaFacts
import Canon.Lemmas.StableMappingClass.Recon.Detection.NodeEuler
import Canon.Lemmas.StableMappingClass.Recon.Detection.Semisimple
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarClass
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.StableVariations

/-!
# The classification of additive classes

An additive class is a tangent vector at the trivial field theory on a line, so it is determined
by its restriction to the smooth curves of large genus, where it is a multiple of `κ_k - ∑ ψ_i^k`
with `k` odd.  Hence it is a multiple of Mumford's class.  What is used is that the classes `κ` and
`ψ` generate the cohomology of the smooth curves of large genus freely.

## Main results

* `GromovWitten.IsAdditiveFamily.exists_eq_smul_mumfordClass`: degree `2k`, `k` odd.
* `GromovWitten.IsAdditiveFamily.eq_zero_of_even`: degree `2k`, `k` even.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open FurtherTheory

noncomputable section

namespace GromovWitten

variable {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford) {k q : ℕ}
  {x : ∀ g n, ComplexCohomology (M.space g n)}

/-- The trivial field theory on the line: its classes are the products of the entries. -/
def trivialTheory : UnitalCohFT M ℂ := hodgeTheory hM 0

/-- The classes of the trivial theory. -/
theorem omega_trivialTheory {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → ℂ) :
    (trivialTheory hM).omega g n v = (∏ i, v i) • 1 := by
  simp [trivialTheory, hodgeTheory, h]

/-- The coordinate of the trivial theory. -/
def trivialFrame : Frame (trivialTheory hM) where
  rank := 1
  coord := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  theta _ := 1
  theta_ne_zero _ := one_ne_zero
  pairing_eq u w := by
    simp [trivialTheory, hodgeTheory]
  threePoint_eq u w x := by
    have hp : PathConnectedSpace (M.space 0 3) :=
      (intersectionFacts_of_isDeligneMumford hM).pathConnectedSpace_zero_three
    rw [UnitalCohFT.threePoint, dif_pos hp]
    show ComplexCohomology.valueAt _ ((trivialTheory hM).omega 0 3 ![u, w, x]) = _
    rw [omega_trivialTheory hM (by norm_num), map_smul, valueAt_unit]
    simp [Fin.prod_univ_three]
  coord_unit a := by
    simp [trivialTheory, hodgeTheory]

/-- The numbers of the trivial theory are the products of the entries. -/
theorem tqftValue_trivialFrame (g : ℕ) {n : ℕ} (v : Fin n → ℂ) :
    (trivialFrame hM).tqftValue g v = ∏ i, v i := by
  show ∑ _ : Fin 1, (1 : ℂ) ^ (1 - (g : ℤ)) * ∏ i, v i = _
  rw [Fin.sum_univ_one, one_zpow, one_mul]

/-- A basis of the line contracted with its dual basis. -/
theorem sum_mul_dualBasis_trivialTheory {r : ℕ} (b : Module.Basis (Fin r) ℂ ℂ) :
    ∑ i, b i * (trivialTheory hM).pairing.dualBasis
      (trivialTheory hM).pairing_nondegenerate b i = 1 :=
  sum_mul_dualBasis b

/-- The multilinear classes `(∏ v_i) x`. -/
def productClasses (x : ∀ g n, ComplexCohomology (M.space g n)) : MultilinearClasses M ℂ :=
  fun g n => (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).smulRight (x g n)

@[simp]
theorem productClasses_apply (x : ∀ g n, ComplexCohomology (M.space g n)) (g n : ℕ)
    (v : Fin n → ℂ) : productClasses x g n v = (∏ i, v i) • x g n := by
  simp [productClasses]

/-- **Additive classes are tangent to the trivial theory.** -/
theorem IsAdditiveFamily.isTangentFamily (hx : IsAdditiveFamily M q x) :
    IsTangentFamily (trivialTheory hM).pairing (trivialTheory hM).pairing_nondegenerate
      (fun g _ => (trivialFrame hM).tqftValue g) q (productClasses x) where
  isPureDegree g n h v := by
    rw [productClasses_apply]
    exact (hx.isPureDegree g n h).smul _
  relabel g n h σ v := by
    simp only [productClasses_apply, map_smul, hx.relabel g n h σ, Function.comp_apply,
      Equiv.prod_comp σ v]
  glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ r b v := by
    subst h'
    simp only [productClasses_apply, tqftValue_trivialFrame, map_smul,
      hx.glueSep g _ g₁ n₁ g₂ n₂ h rfl h₁ h₂, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Fin.cast_eq_self, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
    have e : ∏ i, v i = ∑ i, (∏ a, v (Fin.natAdd n₁ a)) * (trivialTheory hM).pairing.dualBasis
        (trivialTheory hM).pairing_nondegenerate b i * ((∏ a, v (Fin.castAdd n₂ a)) * b i) := by
      rw [Fin.prod_univ_add, ← mul_one (_ * _), ← sum_mul_dualBasis_trivialTheory hM b,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [smul_add, e]
    refine congrArg₂ (· + ·) rfl (congrArg (· • _) (Finset.sum_congr rfl fun i _ => by ring))
  glueNonsep g g' n h hn h₁ r b v := by
    simp only [productClasses_apply, map_smul, hx.glueNonsep g g' n h hn, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, ← Finset.sum_smul, mul_assoc, ← Finset.mul_sum,
      sum_mul_dualBasis_trivialTheory, mul_one]

variable (hfree : HasFreeClasses M)
include hM hfree

/-- **Detection**: an additive class which vanishes on the smooth curves of large genus vanishes
wherever there is a marked point. -/
theorem IsAdditiveFamily.eq_zero (hx : IsAdditiveFamily M q x)
    (h0 : ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m →
      ComplexCohomology.pullback (smoothInclusion M G m) (x G m) = 0)
    {g n : ℕ} (hn : 1 ≤ n) (h : 2 < 2 * g + n) : x g n = 0 := by
  have C := gluingCalculus_of_isDeligneMumford hM
  obtain ⟨G₀, hG₀⟩ := h0
  have := detectsTangentFamilies_of_hasStarEulerClasses (trivialFrame hM) hM
    (hasStarEulerClasses_of_gluingCalculus hM C hfree) q _ (hx.isTangentFamily hM)
    ⟨G₀, fun G hG m hm v => by rw [productClasses_apply, map_smul, hG₀ G hG m hm, smul_zero]⟩
    g n hn h fun _ => 1
  simpa using this

omit hfree in
/-- On the smooth curves only the classes `κ` and `ψ` are left of Mumford's class. -/
theorem pullback_smoothInclusion_mumfordClass {g n : ℕ} (h : 2 < 2 * g + n) :
    ComplexCohomology.pullback (smoothInclusion M g n) (mumfordClass M k g n) =
      ComplexCohomology.pullback (smoothInclusion M g n)
        (kappaClass M k g n - ∑ i, M.psiClass i ^ k) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  rw [mumfordClass, map_add, add_eq_left, mumfordNode, boundaryPush, map_smul, map_add, map_sum,
    map_sum, Finset.sum_eq_zero fun s _ => ?_, Finset.sum_eq_zero fun z _ => ?_, add_zero,
    smul_zero]
  · have := z.2
    have := compactSpace_space hM z.1 (n + 2)
    refine pullback_smoothInclusion_eq_zero_of_mem_boundary hM h (by omega) (fun x => Or.inr ?_)
      (C.isPushforward_loopPush z.2 (by omega) _)
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨(z.1 : ℕ), z.2, 1, x, by rw [M.relabel_one]; rfl⟩
  · rw [splitPush_eq_labelPush]
    exact pullback_smoothInclusion_labelPush hM C s.genus_eq _ s.stable_fst s.stable_snd _

/-- An additive class of even degree on the smooth curves of large genus. -/
theorem IsAdditiveFamily.exists_eq_smul (hx : IsAdditiveFamily M (2 * (k + 1)) x)
    (hf : ∀ g (h : 2 < 2 * g + 1), ComplexCohomology.pullback (M.forget h) (x g 1) = x g 2) :
    ∃ a : ℂ, (Odd k → a = 0) ∧ ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m →
      ComplexCohomology.pullback (smoothInclusion M G m) (x G m) =
        a • ComplexCohomology.pullback (smoothInclusion M G m)
          (kappaClass M (k + 1) G m - ∑ i, M.psiClass i ^ (k + 1)) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have hF := C.toPsiGluingFacts
  have hG := forgetFacts_of_isDeligneMumford hM
  have hB := gluingBaseChange_of_isDeligneMumford hM
  obtain ⟨δ, hδ, G₀, hG₀⟩ := (hasStableVariations_of_facts hM
    (intersectionFacts_of_isDeligneMumford hM) hF hG (kappaFacts_of_isDeligneMumford hM hF hG hB)
    hfree (isNodeDivisible_of_gluingCalculus hM C)
    (trivialFrame hM)).even k _ (hx.isTangentFamily hM) ⟨2, fun G hG h v => by
      simp only [productClasses_apply, map_smul, hf G h, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      rw [show (trivialTheory hM).unit = 1 from rfl, mul_one]⟩
  refine ⟨-δ 1, fun hk => ?_, G₀, fun G hG m hm => ?_⟩
  · have := hδ 1 1
    rw [hk.neg_one_pow] at this
    have e : ∀ a b, (trivialTheory hM).pairing a b = a * b := fun _ _ => rfl
    rw [e, e] at this
    linear_combination (-1 / 2 : ℂ) * this
  · have := hG₀ G hG m hm fun _ => 1
    rw [productClasses_apply, Finset.prod_const_one, one_smul] at this
    have hu : ∀ a : Fin m, ∏ i, Function.update (fun _ => (1 : ℂ)) a (δ 1) i = δ 1 := fun a => by
      simp [Finset.prod_update_of_mem]
    have hs : ∏ i : Fin (m + 1), (Fin.snoc (fun _ => 1) (δ (trivialTheory hM).unit) :
        Fin (m + 1) → ℂ) i = δ 1 := by
      rw [Fin.prod_univ_castSucc, show (trivialTheory hM).unit = 1 from rfl]
      simp
    rw [this, ← map_smul, firstVariation]
    simp only [tqftValue_trivialFrame, hu, hs, ← Finset.smul_sum]
    congr 1
    module

/-- **Additive classes of degree `4l` vanish** where there is a marked point. -/
theorem IsAdditiveFamily.eq_zero_of_even (hx : IsAdditiveFamily M (2 * k) x) (hk : Even k)
    (hk0 : k ≠ 0) (hf : ∀ g (h : 2 < 2 * g + 1), ComplexCohomology.pullback (M.forget h) (x g 1) =
      x g 2) {g n : ℕ} (hn : 1 ≤ n) (h : 2 < 2 * g + n) : x g n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  obtain ⟨a, ha, G₀, hG₀⟩ := hx.exists_eq_smul hM hfree hf
  refine hx.eq_zero hM hfree ⟨G₀, fun G hG m hm => ?_⟩ hn h
  rw [hG₀ G hG m hm, ha (by simpa [Nat.even_add_one] using hk), zero_smul]

/-- **Additive classes of degree `2k` are multiples of Mumford's class**, for odd `k`, where there
is a marked point. -/
theorem IsAdditiveFamily.exists_eq_smul_mumfordClass (hx : IsAdditiveFamily M (2 * k) x)
    (hk : Odd k) (hf : ∀ g (h : 2 < 2 * g + 1), ComplexCohomology.pullback (M.forget h) (x g 1) =
      x g 2) : ∃ a : ℂ, ∀ g n, 1 ≤ n → 2 < 2 * g + n → x g n = a • mumfordClass M k g n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.pos.ne'
  obtain ⟨a, -, G₀, hG₀⟩ := hx.exists_eq_smul hM hfree hf
  refine ⟨a, fun g n hn h => sub_eq_zero.1 ?_⟩
  refine (hx.sub ((isAdditiveFamily_mumfordClass hM hk).smul a)).eq_zero hM hfree
    ⟨G₀ + 2, fun G hG m hm => ?_⟩ hn h
  show ComplexCohomology.pullback _ (x G m - a • mumfordClass M (k + 1) G m) = 0
  rw [map_sub, hG₀ G (by omega) m hm, map_smul,
    pullback_smoothInclusion_mumfordClass hM (by omega), sub_self]

end GromovWitten
