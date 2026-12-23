/-
One step down a standard stratification in the proof that modules are resolvable.
-/
import Canon.Lemmas.FloerLinks.Webster.StandardRecollement
import Canon.Lemmas.FloerLinks.Webster.StandardResolvable

/-!
# From the higher strata to one more

Let the stratum `q` of a standardly stratified graded algebra be spanned by orthogonal graded
maps of tensor products of algebras, the second ones split, with right splittings in the quotient
by the lower strata. If the modules of these algebras have resolutions with bounds of slope `D`,
and so have the modules of the strata after `q`, then so have those of the strata from `q` on.

## Main results

* `FloerLinks.Webster.exists_bound_of_stratum`
-/

universe u v

open CategoryTheory Limits GradedModuleCatB

open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (S : StandardStratification A) (q : Fin S.length)
  [GradedAlgebra (quotientGrading 𝒜 (S.ideal q))] {ι : Type*} [Fintype ι]
  {A₁ A₂ : ι → Type u} [∀ x, Ring (A₁ x)] [∀ x, Ring (A₂ x)] [∀ x, Algebra k (A₁ x)]
  [∀ x, Algebra k (A₂ x)] {𝒜₁ : ∀ x, ℤ → Submodule k (A₁ x)}
  {𝒜₂ : ∀ x, ℤ → Submodule k (A₂ x)} [∀ x, GradedAlgebra (𝒜₁ x)] [∀ x, GradedAlgebra (𝒜₂ x)]
  {f : ∀ x, A₁ x ⊗[k] A₂ x →ₙₐ[k] A ⧸ S.ideal q}

/-- **One stratum further.** The bound of the modules killed by the ideal of a stratum comes from
that of the next one and those of the algebras that span the stratum. -/
theorem exists_bound_of_stratum
    (hφ : ∀ x n, ∀ a ∈ Submodule.tensorGrading (𝒜₁ x) (𝒜₂ x) n,
      f x a ∈ quotientGrading 𝒜 (S.ideal q) n)
    (horth : ∀ x y, x ≠ y → ∀ a b, f x a * f y b = 0)
    (hone : ∑ x, f x 1 = S.stratumIdem q)
    (hspan : ∀ z, S.stratumIdem q * z * S.stratumIdem q ∈
      ⨆ x, LinearMap.range (f x : A₁ x ⊗[k] A₂ x →ₗ[k] A ⧸ S.ideal q))
    (hsplit : ∀ x, ∃ (κ : Type u) (w : κ → A ⧸ S.ideal q)
      (c : A ⧸ S.ideal q →+ κ →₀ A₁ x ⊗[k] A₂ x),
        IsRightSplit (f x : A₁ x ⊗[k] A₂ x →ₙ+* A ⧸ S.ideal q) w c)
    (hsplit₂ : ∀ x, GradedModuleCatB.IsSplit k (𝒜₂ x))
    (hb₂ : ∀ x, ∃ b₂ : ℕ, ∀ i, i < -(b₂ : ℤ) → 𝒜₂ x i = ⊥)
    {b c₀ D : ℕ} (hb : ∀ i, i < -(b : ℤ) → 𝒜 i = ⊥)
    (hres : ∀ m (M : (isFiniteDimensional k 𝒜).FullSubcategory), VanishesUpTo 𝒜 m M →
      HasProjectiveDimensionLT (ModuleCat.of A M.obj) (q + 1) →
        FloerLinks.IsResolvable (VanishesUpTo 𝒜) D (m - c₀) M)
    (hproj₁ : ∀ x (P : (isFiniteDimensional k (𝒜₁ x)).FullSubcategory), Projective P →
      isFGProjective (𝒜₁ x) P.obj)
    (hproj₂ : ∀ x (P : (isFiniteDimensional k (𝒜₂ x)).FullSubcategory), Projective P →
      isFGProjective (𝒜₂ x) P.obj)
    (hsum : ∀ n (X Y : (isFiniteDimensional k 𝒜).FullSubcategory), VanishesUpTo 𝒜 n X →
      VanishesUpTo 𝒜 n Y → VanishesUpTo 𝒜 n (X ⊞ Y))
    (hzero : ∀ n (X : (isFiniteDimensional k 𝒜).FullSubcategory), IsZero X → VanishesUpTo 𝒜 n X)
    (hX : ∀ x, ∃ c : ℤ, ∀ m (M : (isFiniteDimensional k (𝒜₁ x)).FullSubcategory),
      VanishesUpTo (𝒜₁ x) m M → FloerLinks.IsResolvable (VanishesUpTo (𝒜₁ x)) D (m - c) M)
    (hY : ∀ x, ∃ c : ℤ, ∀ m (M : (isFiniteDimensional k (𝒜₂ x)).FullSubcategory),
      VanishesUpTo (𝒜₂ x) m M → FloerLinks.IsResolvable (VanishesUpTo (𝒜₂ x)) D (m - c) M)
    {cK : ℕ} (hcK : ∀ m (M : (isFiniteDimensional k 𝒜).FullSubcategory), VanishesUpTo 𝒜 m M →
      (∀ a ∈ S.ideal (q + 1), ∀ v : M.obj, a • v = 0) →
        FloerLinks.IsResolvable (VanishesUpTo 𝒜) D (m - cK) M) :
    ∃ c : ℕ, ∀ m (M : (isFiniteDimensional k 𝒜).FullSubcategory), VanishesUpTo 𝒜 m M →
      (∀ a ∈ S.ideal q, ∀ v : M.obj, a • v = 0) →
        FloerLinks.IsResolvable (VanishesUpTo 𝒜) D (m - c) M := by
  choose cX hcX using hX
  choose cY hcY using hY
  choose b₂ hb₂ using hb₂
  choose κ w co hsplit using hsplit
  choose lift hlift using fun x => Ideal.Quotient.mk_surjective (I := S.ideal q) (f x 1)
  have hanti : ∀ n n' (Z : (isFiniteDimensional k 𝒜).FullSubcategory), n' ≤ n →
      VanishesUpTo 𝒜 n Z → VanishesUpTo 𝒜 n' Z := fun _ _ _ hn h j hj => h j (hj.trans hn)
  -- the ideal of the next stratum kills what its idempotent kills too
  have hnext : ∀ (V : Type u) [AddCommGroup V] [Module A V] (K : Submodule A V),
      (∀ a ∈ S.ideal q, ∀ v ∈ K, a • v = 0) → (∀ v ∈ K, S.idem q • v = 0) →
        ∀ a ∈ S.ideal (q + 1), ∀ v ∈ K, a • v = 0 := fun V _ _ K h₁ h₂ a ha v hv => by
    refine smul_eq_zero_of_mem_ideal_succ S q K (fun i hi w hw => ?_) ha hv
    rcases Nat.lt_or_eq_of_le hi with hlt | heq
    · exact h₁ _ (idem_mem_ideal_of_lt S q hlt) w hw
    · rw [Fin.ext heq]
      exact h₂ w hw
  refine ⟨max cK (Finset.univ.sup fun x => b₂ x + 1 + b + c₀ + cK + D +
    (cX x).toNat + (cY x).toNat), fun m M hM hJ => ?_⟩
  refine isResolvable_of_simples hsum hzero (S.ideal q : Set A) m _
    (fun L hL hlow hJL => ?_) M hM hJ
  by_cases hex : ∃ x, ∃ v : L.obj, lift x • v ≠ 0
  swap
  · -- the module lives on the higher strata
    push Not at hex
    refine (hcK m L hlow fun a ha v => hnext L.obj ⊤ (fun a ha v _ => hJL a ha v)
      (fun v _ => ?_) a ha v trivial).anti hanti (by omega)
    have h0 : S.idem q - ∑ x, lift x ∈ S.ideal q := by
      refine Ideal.Quotient.eq.1 ?_
      rw [map_sum, Finset.sum_congr rfl fun x _ => hlift x, hone]
      rfl
    have h1 := hJL _ h0 v
    rwa [sub_smul, Finset.sum_smul, Finset.sum_eq_zero fun x _ => hex x v, sub_zero] at h1
  obtain ⟨x, v, hv⟩ := hex
  have hl : S.stratumIdem q * f x 1 = f x 1 := by
    rw [← hone, Finset.sum_mul, Finset.sum_eq_single x (fun y _ hy => horth y x hy _ _)
      (fun h => absurd (Finset.mem_univ x) h), ← map_mul, one_mul]
  have hcorner : ∀ y, ∃ a, Ideal.Quotient.mk (S.ideal q) (S.idem q) * y * f x 1 = f x a := by
    intro y
    rw [show Ideal.Quotient.mk (S.ideal q) (S.idem q) * y * f x 1 =
      S.stratumIdem q * y * S.stratumIdem q * f x 1 from by
        rw [mul_assoc _ (S.stratumIdem q), hl]
        rfl]
    refine Submodule.iSup_induction _ (motive := fun w => ∃ a, w * f x 1 = f x a) (hspan y)
      ?_ ⟨0, by rw [map_zero, zero_mul]⟩ ?_
    · rintro z _ ⟨a, rfl⟩
      rcases eq_or_ne z x with rfl | hz
      · exact ⟨a, by show f z a * f z 1 = f z a; rw [← map_mul, mul_one]⟩
      · exact ⟨0, by show f z a * f x 1 = f x 0; rw [map_zero, horth z x hz]⟩
    · rintro w w' ⟨a, ha⟩ ⟨a', ha'⟩
      exact ⟨a + a', by rw [map_add, add_mul, ha, ha']⟩
  obtain ⟨X, Y, d, hXlow, hYlow, g, hg, hker⟩ :=
    exists_standardized_cover (hφ x) (hsplit₂ x) (hb₂ x) hcorner L hL hlow hJL
      ⟨lift x, hlift x, v, hv⟩
  have hΔ := isResolvable_standardized (hφ x) (hsplit x) (D := (D : ℤ)) hb
    (hasProjectiveDimensionLT_quotient_ideal S q q.2.le) hres (hproj₁ x) (hproj₂ x) hsum hzero
    (hcX x (m - d) X hXlow) (hcY x (d - b₂ x - 1) Y hYlow)
  have : Epi g := GradedModuleCatB.epi_of_surjective g hg
  have hkill : ∀ a ∈ S.ideal q, ∀ z : (standardizedMod (hφ x) X Y).obj, a • z = 0 :=
    fun a ha z => Subtype.ext (by
      show Ideal.Quotient.mk (S.ideal q) a • z.1 = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_smul])
  obtain ⟨hexact, hinj⟩ := exact_kernel_ι g
  -- the kernel lives on the higher strata and vanishes as low as the standardized module
  have hK := hcK (m - b₂ x - 1 - b) (kernel g)
    (fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun z hz => hinj (by
      have h := (kernel.ι g).hom.2 j z hz
      rw [deg_standardized_eq_bot _ (hφ x) quotientProjection
        (fun _ _ ha => mk_mem_quotientGrading 𝒜 (S.ideal q) ha) (b := (b : ℤ))
        (fun i hi => (congrArg (Submodule.map _) (hb i hi)).trans (Submodule.map_bot _))
        hXlow hYlow (by omega)] at h
      exact (AddSubgroup.mem_bot.1 h).trans (map_zero _).symm))
    fun a ha z => hinj (by
      rw [map_smul, map_zero]
      exact hnext _ (LinearMap.ker g.hom.1) (fun a ha z _ => hkill a ha z)
        (fun z hz => hker z (LinearMap.mem_ker.1 hz)) a ha _
        (LinearMap.mem_ker.2 ((hexact _).2 ⟨z, rfl⟩)))
  have hle := Finset.le_sup (f := fun x => b₂ x + 1 + b + c₀ + cK + D +
    (cX x).toNat + (cY x).toNat) (Finset.mem_univ x)
  have := Int.self_le_toNat (cX x)
  have := Int.self_le_toNat (cY x)
  exact isResolvable_of_epi hsum hzero g (hΔ.anti hanti (by omega)) (hK.anti hanti (by omega))

end FloerLinks.Webster

end
