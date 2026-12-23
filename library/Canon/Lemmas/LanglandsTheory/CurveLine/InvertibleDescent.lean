import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.LocalGenerators
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange

/-!
# Invertibility along base changes of modules

A base change of an invertible module is invertible, and a module whose base changes to
localisations at elements outside each prime are invertible is invertible.

## Main results

* `LinearMap.IsSemilinearBaseChange.invertible`.
* `LinearMap.IsSemilinearBaseChange.exists_generator`.
* `Module.Invertible.of_forall_exists_generator`.
-/

open TensorProduct

namespace LinearMap.IsSemilinearBaseChange

variable {A B M N : Type*} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module B N] {φ : A →+* B} {f : M →ₛₗ[φ] N}

/-- A base change of an invertible module is invertible. -/
theorem invertible (hf : f.IsSemilinearBaseChange) [Module.Invertible A M] :
    Module.Invertible B N := by
  let := φ.toAlgebra
  have hb := (isSemilinearBaseChange_iff f).1 hf
  let e := AddEquiv.ofBijective f.tensorLift hb
  exact .congr (e.toLinearEquiv fun b x => by
    change f.tensorLift (b • x) = b • f.tensorLift x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c m =>
      rw [TensorProduct.smul_tmul', tensorLift_tmul, tensorLift_tmul, smul_eq_mul, mul_smul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy])

/-- Where a localisation away from an element outside a prime gives an invertible module, some
element of the module generates freely after inverting an element outside the prime. -/
theorem exists_generator (hf : f.IsSemilinearBaseChange) (g : A) (p : Ideal A) [p.IsPrime]
    (hg : g ∉ p) (hloc : letI := φ.toAlgebra; IsLocalization.Away g B) [Module.Invertible B N] :
    ∃ (h : A) (t : M), h ∉ p ∧ (∀ x : M, ∃ (n : ℕ) (a : A), h ^ n • x = a • t) ∧
      ∀ a : A, a • t = 0 → ∃ n : ℕ, h ^ n * a = 0 := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f₀ : M →ₗ[A] N := { f.toAddMonoidHom with map_smul' := fun a m => f.map_smulₛₗ a m }
  have : IsLocalizedModule.Away g f₀ := by
    refine (isLocalizedModule_iff_isBaseChange (Submonoid.powers g) B f₀).2 ?_
    exact hf
  have hq : (p.map φ).IsPrime ∧ ∀ a, φ a ∈ p.map φ → a ∈ p := by
    have hd : Disjoint (Submonoid.powers g : Set A) p := Set.disjoint_left.2 fun a ha ha' => by
      obtain ⟨n, rfl⟩ := ha
      exact hg (‹p.IsPrime›.mem_of_pow_mem n ha')
    exact ⟨IsLocalization.isPrime_of_isPrime_disjoint _ B p ‹_› hd, fun a ha =>
      (IsLocalization.under_map_of_isPrime_disjoint _ B ‹p.IsPrime› hd).le ha⟩
  obtain ⟨ψ, t, ht⟩ : ∃ (ψ : Module.Dual B N) (t : M), ψ (f t) ∉ p.map φ := by
    by_contra! hne
    obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := B) (M := N)).2 1
    refine hq.1.one_notMem (hz ▸ ?_)
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul ψ y =>
      rw [contractLeft_apply]
      obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers g) f₀ y
      have h := hne ψ m
      rw [show f m = φ s.1 • y from hs.symm, map_smul, smul_eq_mul] at h
      exact (hq.1.mem_or_mem h).resolve_left fun hs' => by
        obtain ⟨n, hn⟩ := s.2
        exact hg (‹p.IsPrime›.mem_of_pow_mem n ((show g ^ n = s.1 from hn) ▸ hq.2 _ hs'))
  obtain ⟨l, c, hc⟩ := IsLocalization.Away.surj g (ψ (f t))
  have hu : IsUnit (φ g) := IsLocalization.Away.algebraMap_isUnit g
  replace hc : ψ (f t) * φ g ^ l = φ c := hc
  have hcp : c ∉ p := fun h =>
    ht (((hq.1.mem_or_mem (hc ▸ Ideal.mem_map_of_mem φ h)).resolve_right
      fun h' => hg (hq.2 g (hq.1.mem_of_pow_mem l h'))))
  refine ⟨g * c, t, fun h => (‹p.IsPrime›.mem_or_mem h).elim hg hcp, fun x => ?_,
    fun a ha => ?_⟩
  · obtain ⟨j, b, hb⟩ := IsLocalization.Away.surj g (ψ (f x))
    replace hb : ψ (f x) * φ g ^ j = φ b := hb
    have he : f₀ ((c * g ^ j) • x) = f₀ ((b * g ^ l) • t) := by
      change f ((c * g ^ j) • x) = f ((b * g ^ l) • t)
      rw [f.map_smulₛₗ, f.map_smulₛₗ, map_mul, map_mul, map_pow, map_pow, ← hc, ← hb,
        show ψ (f t) * φ g ^ l * φ g ^ j = φ g ^ j * φ g ^ l * ψ (f t) by ring,
        show ψ (f x) * φ g ^ j * φ g ^ l = φ g ^ j * φ g ^ l * ψ (f x) by ring,
        mul_smul _ (ψ (f t)), mul_smul _ (ψ (f x)),
        Module.Invertible.apply_smul_comm ψ (f t) (f x)]
    obtain ⟨⟨_, K, rfl⟩, hK⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers g) he
    refine ⟨K + j + 1, c ^ (K + j) * g * g ^ K * (b * g ^ l), ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, smul_smul, smul_smul] at hK
    calc (g * c) ^ (K + j + 1) • x = (c ^ (K + j) * g) • ((g ^ K * (c * g ^ j)) • x) := by
          rw [smul_smul]; congr 1; ring
      _ = (c ^ (K + j) * g * g ^ K * (b * g ^ l)) • t := by
          rw [hK, smul_smul]; congr 1; ring
  · have h₀ : φ (a * c) = 0 := by
      rw [map_mul, ← hc, ← mul_assoc, ← smul_eq_mul (φ a), ← map_smul, ← f.map_smulₛₗ,
        ha, map_zero, map_zero, zero_mul]
    obtain ⟨⟨_, K, rfl⟩, hK⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers g) B _).1 h₀
    refine ⟨K + 1, ?_⟩
    calc (g * c) ^ (K + 1) * a = g * c ^ K * (g ^ K * (a * c)) := by ring
      _ = 0 := by rw [show g ^ K * (a * c) = 0 from hK, mul_zero]

end LinearMap.IsSemilinearBaseChange

namespace Module.Invertible

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- A module with a generator near each prime is invertible. -/
theorem of_forall_exists_generator
    (h : ∀ p : PrimeSpectrum A, ∃ (g : A) (t : M), g ∉ p.asIdeal ∧
      (∀ x : M, ∃ (n : ℕ) (a : A), g ^ n • x = a • t) ∧
      ∀ a : A, a • t = 0 → ∃ n : ℕ, g ^ n * a = 0) :
    Module.Invertible A M := by
  choose g t hg hsurj hinj using h
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hg ⟨P, hP.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨s, hs, hs'⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  choose i hi using fun r : s => hs r.2
  refine of_localGenerators (fun r : s => t (i r)) (g := fun r : s => g (i r)) ?_
    (fun r => hsurj (i r)) fun r => hinj (i r)
  rw [← hs']
  congr 1
  ext r
  exact ⟨fun ⟨r', hr⟩ => hr ▸ (show g (i r') ∈ (s : Set A) by rw [hi]; exact r'.2),
    fun hr => ⟨⟨r, hr⟩, hi ⟨r, hr⟩⟩⟩

end Module.Invertible
