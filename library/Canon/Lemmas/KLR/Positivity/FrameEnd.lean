/-
Endomorphisms of graded projective modules of any rank over an algebra with a positive frame.
-/
import Canon.Lemmas.KLR.Positivity.FrameModules
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Positivity of endomorphisms of graded projective modules of any rank

Let a graded algebra have a positive frame and let a module have a homogeneous dual basis,
indexed by any type. A primitive idempotent endomorphism of degree zero then factors through a
member of the frame with a shift: a fixed vector of the module cannot be reached by entries of
positive shifted degree alone. So the endomorphisms are positive up to shifts.

* `Submodule.HasPositiveFrame.exists_frame_factor`: the factorisation.
* `Submodule.HasPositiveFrame.isPositiveUpToShift_homogeneousEnd_of_dualBasis`: positivity.
-/

universe u v w z

namespace Submodule.HasPositiveFrame

open GradedPieces

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] {M : Type w} [AddCommGroup M] [Module A M] [Module k M]
  [IsScalarTower k A M] [SMulCommClass A k M] {ℳ : ℤ → Submodule k M}
  {r : ℕ} {e : Fin r → A} {t : Fin r → ℤ} {ι : Type z} {g : ι → M} {φ : M →ₗ[A] ι →₀ A}
  {d : ι → ℤ}

/-- A primitive idempotent endomorphism of degree zero factors through a member of a positive
frame with a shift: there are a vector and a functional that split it. -/
theorem exists_frame_factor (he : CompleteOrthogonalIdempotents e) (he0 : ∀ i, e i ∈ 𝒜 0)
    (hp : ∀ i j n, ∀ a ∈ 𝒜 n, e i * a * e j ≠ 0 → 0 ≤ n + t j - t i ∧
      (n + t j - t i = 0 → ∃ b ∈ 𝒜 (-n),
        e i * a * e j * (e j * b * e i) = e i ∧ e j * b * e i * (e i * a * e j) = e j))
    (hsmul : ∀ i p a m, a ∈ 𝒜 i → m ∈ ℳ p → a • m ∈ ℳ (i + p))
    (hg : ∀ x, Finsupp.linearCombination A g (φ x) = x) (hd : ∀ i, g i ∈ ℳ (d i))
    (hφ : ∀ i p, ∀ x ∈ ℳ p, φ x i ∈ 𝒜 (p - d i)) {x : (Module.End A M)ᵐᵒᵖ}
    (hx : IsPrimitiveIn (homogeneousEnd (A := A) ℳ 0) x) :
    ∃ (l : Fin r) (u : ℤ) (v : M) (ψ : M →ₗ[A] A), v ∈ ℳ u ∧
      (∀ p, ∀ m ∈ ℳ p, ψ m ∈ 𝒜 (p - u)) ∧ e l • v = v ∧ ψ v = e l ∧
      (∀ m, ψ (x.unop m) = ψ m) ∧ ∀ m, x.unop m = ψ m • v := by
  classical
  obtain ⟨hx0, hxi, hxne, hxmin⟩ := hx
  have hxx : ∀ m, x.unop (x.unop m) = x.unop m := fun m => by
    conv_rhs => rw [← hxi.eq]
    rfl
  have hdeg : ∀ p, ∀ m ∈ ℳ p, x.unop m ∈ ℳ p := fun p m hm => by simpa using hx0 p m hm
  have hent : ∀ i j, φ (x.unop (g i)) j ∈ 𝒜 (d i - d j) := fun i j => hφ j _ _ (hdeg _ _ (hd i))
  obtain ⟨i, l, j, l', ha, ha0⟩ : ∃ i l j l', e l * φ (x.unop (g i)) j * e l' ≠ 0 ∧
      d i - d j + t l' - t l = 0 := by
    by_contra! hcon
    obtain ⟨i₀, hi₀⟩ : ∃ i, x.unop (g i) ≠ 0 := by
      by_contra! h0
      refine hxne (MulOpposite.unop_injective (LinearMap.ext fun m => ?_))
      rw [← hg m, Finsupp.linearCombination_apply, map_finsuppSum]
      simp [h0]
    set c := φ (x.unop (g i₀)) with hc
    have hfix : ∀ j l', c j * e l' =
        ∑ i ∈ c.support, ∑ l, c i * e l * (e l * φ (x.unop (g i)) j * e l') := fun j l' => by
      have h1 : φ (x.unop (g i₀)) = φ (x.unop (Finsupp.linearCombination A g c)) := by
        rw [hc, hg, hxx]
      rw [← hc] at h1
      conv_lhs => rw [h1]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← mul_one (c i), ← he.complete, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [← mul_assoc]
      rw [mul_assoc (c i) (e l) (e l), (he.idem l).eq]
    have hne : ((c.support ×ˢ Finset.univ).filter fun p => c p.1 * e p.2 ≠ 0).Nonempty := by
      by_contra h0
      refine hi₀ ?_
      have hc0 : c = 0 := Finsupp.ext fun i => by
        by_contra hci
        refine hci ?_
        rw [← mul_one (c i), ← he.complete, Finset.mul_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_contra hl
        exact h0 ⟨(i, l), Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 hci, Finset.mem_univ l⟩, hl⟩⟩
      rw [← hg (x.unop (g i₀)), ← hc, hc0, map_zero]
    obtain ⟨⟨j, l'⟩, hjl, hmax⟩ := Finset.exists_max_image _ (fun p => d p.1 - t p.2) hne
    refine (Finset.mem_filter.1 hjl).2 ?_
    rw [hfix]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun l _ => ?_
    by_contra hterm
    have hcl : c i * e l ≠ 0 := fun h => hterm (by rw [h, zero_mul])
    have ha : e l * φ (x.unop (g i)) j * e l' ≠ 0 := fun h => hterm (by rw [h, mul_zero])
    have h1 := (hp l l' _ _ (hent i j) ha).1
    have h2 := hcon i l j l' ha
    have h3 := hmax (i, l) (Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨hi, Finset.mem_univ l⟩, hcl⟩)
    simp only at h3
    omega
  obtain ⟨b, hb, hab, -⟩ := (hp l l' _ _ (hent i j) ha).2 ha0
  have hb' : e l' * b * e l ∈ 𝒜 (d j - d i) := by
    have hm : e l' * b * e l ∈ 𝒜 (0 + -(d i - d j) + 0) :=
      SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (he0 l') hb) (he0 l)
    rwa [show 0 + -(d i - d j) + 0 = d j - d i by ring] at hm
  let v : M := e l • x.unop (g i)
  let ψ : M →ₗ[A] A := ((LinearMap.toSpanSingleton A A (e l' * b * e l)).comp
    ((Finsupp.lapply j).comp φ)).comp x.unop
  have hψ : ∀ m, ψ m = φ (x.unop m) j * (e l' * b * e l) := fun _ => rfl
  have hv : v ∈ ℳ (d i) := by
    have hm := hsmul _ _ _ _ (he0 l) (hdeg _ _ (hd i))
    rwa [zero_add] at hm
  have hψdeg : ∀ p, ∀ m ∈ ℳ p, ψ m ∈ 𝒜 (p - d i) := fun p m hm => by
    rw [hψ, show p - d i = p - d j + (d j - d i) by ring]
    exact SetLike.GradedMul.mul_mem (hφ j _ _ (hdeg p m hm)) hb'
  have hψe : ∀ m, ψ m * e l = ψ m := fun m => by
    rw [hψ, mul_assoc, mul_assoc (e l' * b), (he.idem l).eq]
  have hev : e l • v = v := by
    show e l • e l • x.unop (g i) = e l • x.unop (g i)
    rw [smul_smul, (he.idem l).eq]
  have hxv : x.unop v = v := by
    show x.unop (e l • x.unop (g i)) = e l • x.unop (g i)
    rw [map_smul, hxx]
  have hψv : ψ v = e l := by
    rw [hψ, hxv]
    show φ (e l • x.unop (g i)) j * _ = _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine Eq.trans ?_ hab
    simp only [mul_assoc]
    rw [← mul_assoc (e l') (e l'), (he.idem l').eq]
  have hψx : ∀ m, ψ (x.unop m) = ψ m := fun m => by rw [hψ, hψ, hxx]
  refine ⟨l, d i, v, ψ, hv, hψdeg, hev, hψv, hψx, fun m => ?_⟩
  let q : (Module.End A M)ᵐᵒᵖ := MulOpposite.op (ψ.smulRight v)
  have hq : q ∈ homogeneousEnd (A := A) ℳ 0 := fun p m hm => by
    show ψ m • v ∈ ℳ (p + 0)
    rw [show p + 0 = p - d i + d i by ring]
    exact hsmul _ _ _ _ (hψdeg p m hm) hv
  have hqq : q * q = q := MulOpposite.unop_injective (LinearMap.ext fun m => by
    show ψ (ψ m • v) • v = ψ m • v
    rw [map_smul, hψv, smul_eq_mul, hψe])
  have hxq : x * q * x = q := MulOpposite.unop_injective (LinearMap.ext fun m => by
    show x.unop (ψ (x.unop m) • v) = ψ m • v
    rw [hψx, map_smul, hxv])
  rcases hxmin q hq hqq hxq with h | h
  · exfalso
    have h1 : ψ v • v = 0 := LinearMap.congr_fun (congrArg MulOpposite.unop h) v
    rw [hψv, hev] at h1
    refine ha ?_
    have h2 : e l * φ (x.unop (g i)) j = 0 := by
      have h3 := congrArg (fun m => φ m j) h1
      simpa [v, map_smul] using h3
    rw [h2, zero_mul]
  · exact (LinearMap.congr_fun (congrArg MulOpposite.unop h) m).symm

/-- Over a positive frame the endomorphisms of a module with a homogeneous dual basis, indexed by
any type, are positive up to shifts. -/
theorem isPositiveUpToShift_homogeneousEnd_of_dualBasis (h : HasPositiveFrame 𝒜)
    (hsmul : ∀ i p a m, a ∈ 𝒜 i → m ∈ ℳ p → a • m ∈ ℳ (i + p))
    (hg : ∀ x, Finsupp.linearCombination A g (φ x) = x) (hd : ∀ i, g i ∈ ℳ (d i))
    (hφ : ∀ i p, ∀ x ∈ ℳ p, φ x i ∈ 𝒜 (p - d i)) :
    IsPositiveUpToShift (homogeneousEnd (A := A) ℳ) := by
  classical
  obtain ⟨r, e, t, he, he0, hes, hp⟩ := h
  choose l u v ψ hv hψ hev hψv hψx hx using fun x
    (hx : IsPrimitiveIn (homogeneousEnd (A := A) ℳ 0) x) =>
      exists_frame_factor he he0 hp hsmul hg hd hφ hx
  have hent : ∀ {x x' : (Module.End A M)ᵐᵒᵖ} (hpx : IsPrimitiveIn (homogeneousEnd (A := A) ℳ 0) x)
      (hpx' : IsPrimitiveIn (homogeneousEnd (A := A) ℳ 0) x') {n f},
      f ∈ homogeneousEnd (A := A) ℳ n → x * f * x' = f →
      ψ x' hpx' (f.unop (v x hpx)) ∈ 𝒜 (n + u x hpx - u x' hpx') ∧
        e (l x hpx) * ψ x' hpx' (f.unop (v x hpx)) * e (l x' hpx') = ψ x' hpx' (f.unop (v x hpx)) ∧
        ∀ m, f.unop m = ψ x hpx m • ψ x' hpx' (f.unop (v x hpx)) • v x' hpx' := by
    intro x x' hpx hpx' n f hf hcut
    refine ⟨?_, ?_, fun m => ?_⟩
    · rw [show n + u x hpx - u x' hpx' = u x hpx + n - u x' hpx' by ring]
      exact hψ x' hpx' _ _ (hf _ _ (hv x hpx))
    · rw [← smul_eq_mul (e (l x hpx)), ← map_smul, ← map_smul, hev x hpx, ← smul_eq_mul,
        ← hψv x' hpx', ← map_smul, ← hx x' hpx', hψx x' hpx']
    · conv_lhs => rw [← hcut]
      show x'.unop (f.unop (x.unop m)) = _
      rw [hx x hpx, map_smul, map_smul, hx x' hpx']
  refine ⟨fun x hpx f hf hcut => ?_,
    fun x => if hpx : IsPrimitiveIn (homogeneousEnd (A := A) ℳ 0) x then
      t (l x hpx) - u x hpx else 0,
    fun x x' hpx hpx' n f hf hcut hf0 => ?_⟩
  · obtain ⟨ha, hae, hfa⟩ := hent hpx hpx hf hcut
    obtain ⟨z, hz⟩ := hes (l x hpx) _ (by simpa using ha)
    rw [hae] at hz
    refine ⟨z, MulOpposite.unop_injective (LinearMap.ext fun m => ?_)⟩
    show f.unop m = z • x.unop m
    rw [hfa, hz, smul_assoc, hev x hpx, smul_comm, ← hx x hpx]
  · obtain ⟨ha, hae, hfa⟩ := hent hpx hpx' hf hcut
    set a := ψ x' hpx' (f.unop (v x hpx)) with ha_def
    have hne : e (l x hpx) * a * e (l x' hpx') ≠ 0 := fun h0 => hf0
      (MulOpposite.unop_injective (LinearMap.ext fun m => by
        rw [hfa, ← hae, h0, zero_smul, smul_zero]
        rfl))
    simp only [dif_pos hpx, dif_pos hpx']
    obtain ⟨h1, h2⟩ := hp _ _ _ a ha hne
    refine ⟨by linarith, fun hn => ?_⟩
    obtain ⟨b, hb, hab, hba⟩ := h2 (by linarith)
    rw [hae] at hab hba
    have haer : a * e (l x' hpx') = a := by
      conv_lhs => rw [← hae, mul_assoc, (he.idem _).eq]
      exact hae
    have hael : e (l x hpx) * a = a := by
      conv_lhs => rw [← hae, ← mul_assoc, ← mul_assoc, (he.idem _).eq]
      exact hae
    set b' := e (l x' hpx') * b * e (l x hpx) with hb'
    have hb'd : b' ∈ 𝒜 (-(n + u x hpx - u x' hpx')) := by
      have hm : b' ∈ 𝒜 (0 + -(n + u x hpx - u x' hpx') + 0) :=
        SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (he0 _) hb) (he0 _)
      rwa [zero_add, add_zero] at hm
    refine ⟨MulOpposite.op ((ψ x' hpx').smulRight (b' • v x hpx)), fun p m hm => ?_,
      MulOpposite.unop_injective (LinearMap.ext fun m => ?_),
      MulOpposite.unop_injective (LinearMap.ext fun m => ?_),
      MulOpposite.unop_injective (LinearMap.ext fun m => ?_)⟩
    · show ψ x' hpx' m • b' • v x hpx ∈ ℳ (p + -n)
      rw [show p + -n = p - u x' hpx' + (-(n + u x hpx - u x' hpx') + u x hpx) by ring]
      exact hsmul _ _ _ _ (hψ x' hpx' p m hm) (hsmul _ _ _ _ hb'd (hv x hpx))
    · show x.unop (ψ x' hpx' (x'.unop m) • b' • v x hpx) = ψ x' hpx' m • b' • v x hpx
      rw [hψx x' hpx', map_smul, map_smul, hx x hpx, hψv x hpx, hev x hpx]
    · show ψ x' hpx' (f.unop m) • b' • v x hpx = x.unop m
      rw [hfa, map_smul, map_smul, hψv x' hpx', hx x hpx, smul_eq_mul, smul_eq_mul, haer,
        mul_smul, ← mul_smul a b', hab, hev x hpx]
    · show f.unop (ψ x' hpx' m • b' • v x hpx) = x'.unop m
      rw [map_smul, map_smul, hx x' hpx', hfa, hψv x hpx, ← mul_smul (e (l x hpx)) a, hael,
        ← mul_smul b' a, hba, hev x' hpx']

end Submodule.HasPositiveFrame
