/-
The homology of the rank two complex along an isomorphism of graded rings.
-/
import Canon.Khovanov.RankTwoComplex
import Canon.Khovanov.RankTwoGrading
import Canon.Lemmas.Khovanov.RankTwoComplexBaseChange

/-!
# The rank two homology along isomorphisms of graded rings

An isomorphism `θ` of rings that carries the parameters `h`, `t` and the gradings to each other
gives a semilinear bijection of the homology of the two rank two complexes of a diagram, which
carries the parts of each quantum degree onto each other.  For a graded isomorphism of `ℤ[h, t]`
with a ring whose elements are sums of homogeneous ones of nonnegative degree, read through a
second ring isomorphism, the integer gradings correspond.

## Main results

* `CochainComplex.exists_homologyMap_of_semilinear`: semilinear maps in homology.
* `KhovanovB.RankTwo.exists_homologyAddEquiv_of_ringEquiv`: the rank two homology.
* `KhovanovB.RankTwo.mem_universalGrading_iff_of_ringEquiv`: correspondence of the gradings.
-/

open CategoryTheory

universe u v w

namespace CochainComplex

variable {R : Type u} [Ring R] {S : Type v} [Ring S]
  {K : CochainComplex (ModuleCat.{u} R) ℤ} {K' : CochainComplex (ModuleCat.{v} S) ℤ}

/-- Semilinear maps of the chains that commute with the differentials give a semilinear map of
homology, sending the class of a cycle to the class of its image. -/
theorem exists_homologyMap_of_semilinear (φ : R →+* S) (f : ∀ n, K.X n →+ K'.X n)
    (hf : ∀ n r x, f n (r • x) = φ r • f n x)
    (hd : ∀ n x, f (n + 1) ((K.d n (n + 1)).hom x) = (K'.d n (n + 1)).hom (f n x)) (i : ℤ) :
    ∃ F : K.homology i →+ K'.homology i, (∀ r x, F (r • x) = φ r • F x) ∧
      ∀ c c', f i ((K.iCycles i).hom c) = (K'.iCycles i).hom c' →
        F ((K.homologyπ i).hom c) = (K'.homologyπ i).hom c' := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have hinj : Function.Injective (K'.iCycles (p + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hinj₀ : Function.Injective (K.iCycles (p + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hsurj : Function.Surjective (K.homologyπ (p + 1)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hcyc : ∀ c : K.cycles (p + 1),
      ∃ c' : K'.cycles (p + 1), (K'.iCycles (p + 1)).hom c' =
        f (p + 1) ((K.iCycles (p + 1)).hom c) := fun c =>
    (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (K'.iCycles (p + 1)) (K'.d (p + 1) (p + 1 + 1)) (K'.iCycles_d _ _))
      (K'.cyclesIsKernel (p + 1) (p + 1 + 1) (by simp))) _ (by
        show (K'.d (p + 1) (p + 1 + 1)).hom (f (p + 1) ((K.iCycles (p + 1)).hom c)) = 0
        rw [← hd, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.iCycles_d]
        exact map_zero (f (p + 1 + 1)))
  choose g hg using hcyc
  have hgadd : ∀ a b, g (a + b) = g a + g b := fun a b => hinj (by simp [hg])
  have hgsmul : ∀ (r : R) a, g (r • a) = φ r • g a := fun r a => hinj (by simp [hg, hf])
  have hker : ∀ a b, (K.homologyπ (p + 1)).hom a = (K.homologyπ (p + 1)).hom b →
      (K'.homologyπ (p + 1)).hom (g a) = (K'.homologyπ (p + 1)).hom (g b) := by
    intro a b hab
    have hex := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk (K.toCycles p (p + 1))
      (K.homologyπ (p + 1)) (K.toCycles_comp_homologyπ p (p + 1)))
      (K.homologyIsCokernel p (p + 1) (by simp))
    obtain ⟨y, hy : (K.toCycles p (p + 1)).hom y = a - b⟩ :=
      (ShortComplex.moduleCat_exact_iff _).1 hex (a - b) (by
        show (K.homologyπ (p + 1)).hom (a - b) = 0
        rw [map_sub, hab, sub_self])
    have ha : a = (K.toCycles p (p + 1)).hom y + b := by rw [hy, sub_add_cancel]
    have hyg : g ((K.toCycles p (p + 1)).hom y) = (K'.toCycles p (p + 1)).hom (f p y) := hinj (by
      rw [hg, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.toCycles_i, hd,
        ← LinearMap.comp_apply (K'.iCycles (p + 1)).hom, ← ModuleCat.hom_comp, K'.toCycles_i])
    rw [ha, hgadd, map_add, hyg, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      K'.toCycles_comp_homologyπ]
    simp
  refine ⟨{ toFun := fun x => (K'.homologyπ (p + 1)).hom (g (Function.surjInv hsurj x))
            map_zero' := ?_
            map_add' := fun x y => ?_ }, fun r x => ?_, fun c c' hc => ?_⟩
  · rw [hker (Function.surjInv hsurj 0) 0 (by rw [Function.surjInv_eq hsurj, map_zero])]
    rw [show g 0 = 0 from hinj (by simp [hg]), map_zero]
  · rw [← map_add, ← hgadd]
    exact hker _ _ (by simp [Function.surjInv_eq hsurj])
  · show (K'.homologyπ (p + 1)).hom (g (Function.surjInv hsurj (r • x))) =
      φ r • (K'.homologyπ (p + 1)).hom (g (Function.surjInv hsurj x))
    rw [← map_smul, ← hgsmul]
    exact hker _ _ (by simp [Function.surjInv_eq hsurj])
  · show (K'.homologyπ (p + 1)).hom (g (Function.surjInv hsurj _)) = _
    rw [hker _ c (Function.surjInv_eq hsurj _)]
    exact congrArg _ (hinj (by rw [hg, hc]))

end CochainComplex

namespace KhovanovB

open Diagram

namespace RankTwo

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] {τ : Type w} [SetLike τ R]
  [AddSubgroupClass τ R] {τ' : Type v} [SetLike τ' S] [AddSubgroupClass τ' S]

/-- **The rank two homology along an isomorphism of graded rings.** -/
theorem exists_homologyAddEquiv_of_ringEquiv (θ : R ≃+* S) (𝒜 : ℤ → τ) [GradedRing 𝒜]
    (ℬ : ℤ → τ') [GradedRing ℬ] (hθ : ∀ n r, r ∈ 𝒜 n ↔ θ r ∈ ℬ n) {h t : R} {h' t' : S}
    (eh : θ h = h') (et : θ t = t') (D : PD) (o : D.Orientation)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (i : ℤ) :
    ∃ η : (rankTwoComplex h t D o σ hσ).homology i ≃+ (rankTwoComplex h' t' D o σ hσ).homology i,
      (∀ r x, η (r • x) = θ r • η x) ∧
        ∀ (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (hh' : h' ∈ ℬ 2) (ht' : t' ∈ ℬ 4) (j : ℤ) x,
          x ∈ rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ i j ↔
            η x ∈ rankTwoHomologyPart h' t' ℬ hh' ht' D o σ hσ i j := by
  subst eh et
  let I : ℤ → Type := fun n => {x : EnhancedState D // x.height =
    n + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}
  let f : ∀ n, (rankTwoComplex h t D o σ hσ).X n →+ (rankTwoComplex (θ h) (θ t) D o σ hσ).X n :=
    fun n => AddMonoidHom.compLeft θ.toAddEquiv.toAddMonoidHom (I n)
  let g : ∀ n, (rankTwoComplex (θ h) (θ t) D o σ hσ).X n →+ (rankTwoComplex h t D o σ hσ).X n :=
    fun n => AddMonoidHom.compLeft θ.symm.toAddEquiv.toAddMonoidHom (I n)
  have hgf : ∀ n v, g n (f n v) = v := fun n v => funext fun x => θ.symm_apply_apply (v x)
  have hfg : ∀ n v, f n (g n v) = v := fun n v => funext fun x => θ.apply_symm_apply (v x)
  have hfd : ∀ n x, f (n + 1) (((rankTwoComplex h t D o σ hσ).d n (n + 1)).hom x) =
      ((rankTwoComplex (θ h) (θ t) D o σ hσ).d n (n + 1)).hom (f n x) := by
    intro n v
    simp only [rankTwoComplex, CochainComplex.of_d]
    funext y
    show θ (∑ x, v x * rankTwoIncidence h t D σ hσ x.1 y.1) =
      ∑ x, θ (v x) * rankTwoIncidence (θ h) (θ t) D σ hσ x.1 y.1
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul]
    exact congrArg _ (map_rankTwoIncidence θ.toRingHom h t σ hσ x.1 y.1)
  have hgd : ∀ n x, g (n + 1) (((rankTwoComplex (θ h) (θ t) D o σ hσ).d n (n + 1)).hom x) =
      ((rankTwoComplex h t D o σ hσ).d n (n + 1)).hom (g n x) := fun n x => by
    rw [← hgf (n + 1) (((rankTwoComplex h t D o σ hσ).d n (n + 1)).hom (g n x)), hfd, hfg]
  obtain ⟨F, hF, hFπ⟩ := CochainComplex.exists_homologyMap_of_semilinear θ.toRingHom f
    (fun n r x => funext fun y => map_mul θ r (x y)) hfd i
  obtain ⟨G, -, hGπ⟩ := CochainComplex.exists_homologyMap_of_semilinear θ.symm.toRingHom g
    (fun n r x => funext fun y => map_mul θ.symm r (x y)) hgd i
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have hcyc : ∀ {h₀ t₀ : R} {h₁ t₁ : S}
      (k : ∀ n, (rankTwoComplex h₀ t₀ D o σ hσ).X n →+ (rankTwoComplex h₁ t₁ D o σ hσ).X n),
      (∀ n x, k (n + 1) (((rankTwoComplex h₀ t₀ D o σ hσ).d n (n + 1)).hom x) =
        ((rankTwoComplex h₁ t₁ D o σ hσ).d n (n + 1)).hom (k n x)) →
      ∀ c, ∃ c', k (p + 1) (((rankTwoComplex h₀ t₀ D o σ hσ).iCycles (p + 1)).hom c) =
        ((rankTwoComplex h₁ t₁ D o σ hσ).iCycles (p + 1)).hom c' := fun k hk c => by
    obtain ⟨c', hc'⟩ := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk ((rankTwoComplex _ _ D o σ hσ).iCycles (p + 1))
        ((rankTwoComplex _ _ D o σ hσ).d (p + 1) (p + 1 + 1)) (HomologicalComplex.iCycles_d _ _ _))
      ((rankTwoComplex _ _ D o σ hσ).cyclesIsKernel (p + 1) (p + 1 + 1) (by simp)))
      (k (p + 1) (((rankTwoComplex _ _ D o σ hσ).iCycles (p + 1)).hom c)) (by
        rw [← hk, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
        exact map_zero (k (p + 1 + 1)))
    exact ⟨c', hc'.symm⟩
  have hsurj : Function.Surjective ((rankTwoComplex h t D o σ hσ).homologyπ (p + 1)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hsurj' : Function.Surjective
      ((rankTwoComplex (θ h) (θ t) D o σ hσ).homologyπ (p + 1)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hGF : ∀ x, G (F x) = x := fun x => by
    obtain ⟨c, rfl⟩ := hsurj x
    obtain ⟨c', hc'⟩ := hcyc f hfd c
    rw [hFπ c c' hc', hGπ c' c (by rw [← hc', hgf])]
  have hcycg : ∀ c', ∃ c, g (p + 1) (((rankTwoComplex (θ h) (θ t) D o σ hσ).iCycles (p + 1)).hom c')
      = ((rankTwoComplex h t D o σ hσ).iCycles (p + 1)).hom c := fun c' => by
    obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk ((rankTwoComplex h t D o σ hσ).iCycles (p + 1))
        ((rankTwoComplex h t D o σ hσ).d (p + 1) (p + 1 + 1))
        (HomologicalComplex.iCycles_d _ _ _))
      ((rankTwoComplex h t D o σ hσ).cyclesIsKernel (p + 1) (p + 1 + 1) (by simp)))
      (g (p + 1) (((rankTwoComplex _ _ D o σ hσ).iCycles (p + 1)).hom c')) (by
        rw [← hgd, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
        exact map_zero (g (p + 1 + 1)))
    exact ⟨c, hc.symm⟩
  have hFG : ∀ x, F (G x) = x := fun x => by
    obtain ⟨c', rfl⟩ := hsurj' x
    obtain ⟨c, hc⟩ := hcycg c'
    rw [hGπ c' c hc, hFπ c c' (by rw [← hc, hfg])]
  refine ⟨{ toFun := F, invFun := G, left_inv := hGF, right_inv := hFG, map_add' := map_add F },
    hF, fun hh ht hh' ht' j x => ?_⟩
  show x ∈ _ ↔ F x ∈ _
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨c', hc'⟩ := hcyc f hfd c
    refine ⟨c', ?_, (hFπ c c' hc').symm⟩
    show ∀ y, ((rankTwoComplex (θ h) (θ t) D o σ hσ).iCycles (p + 1)).hom c' y ∈ ℬ _
    rw [← hc']
    exact fun y => (hθ _ _).1 (hc y)
  · rintro ⟨c', hc', hx⟩
    obtain ⟨c, hc⟩ := hcycg c'
    refine ⟨c, fun y => ?_, ?_⟩
    · show ((rankTwoComplex h t D o σ hσ).iCycles (p + 1)).hom c y ∈ 𝒜 _
      rw [← hc, hθ]
      exact (θ.apply_symm_apply _).symm ▸ hc' y
    · show ((rankTwoComplex h t D o σ hσ).homologyπ (p + 1)).hom c = x
      rw [← hGπ c' c hc, ← hGF x]
      exact congrArg G hx

/-- There are no nonzero elements of negative degree in `ℤ[h, t]`. -/
theorem eq_zero_of_mem_universalGrading {n : ℤ} (hn : n < 0) {r : MvPolynomial (Fin 2) ℤ}
    (hr : r ∈ universalGrading n) : r = 0 := by
  by_contra hne
  obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero hne
  have h1 := hr hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
    Fin.sum_univ_two] at h1
  simp at h1
  omega

variable {A : Type*} [Ring A] {M : ℕ → Type*} [∀ n, AddCommMonoid (M n)] (ι : ∀ n, M n →+ A)

/-- A grading of `S` by the integers that agrees in nonnegative degrees with the homogeneous
elements of a ring generated by them corresponds to the grading of `ℤ[h, t]`. -/
theorem mem_universalGrading_iff_of_ringEquiv (hι : ∀ a, a ∈ ⨆ n, AddMonoidHom.mrange (ι n))
    (φ : MvPolynomial (Fin 2) ℤ ≃+* A) (hφ : ∀ (n : ℕ) r, r ∈ universalGrading n ↔
      ∃ y, φ r = ι n y) (e : S ≃+* A) (𝒜 : ℤ → τ') [GradedRing 𝒜]
    (he : ∀ (n : ℕ) s, s ∈ 𝒜 n ↔ ∃ y, e s = ι n y) (n : ℤ) (r : MvPolynomial (Fin 2) ℤ) :
    r ∈ universalGrading n ↔ e.symm (φ r) ∈ 𝒜 n := by
  obtain ⟨k, rfl⟩ | ⟨k, hk⟩ : (∃ k : ℕ, n = k) ∨ ∃ k : ℕ, n = -(k + 1 : ℤ) := by
    rcases Int.lt_or_le n 0 with h0 | h0
    · exact Or.inr ⟨(-n - 1).toNat, by omega⟩
    · exact Or.inl ⟨n.toNat, by omega⟩
  · rw [hφ, he, e.apply_symm_apply]
  have hn : n < 0 := by omega
  refine ⟨fun hr => ?_, fun hs => ?_⟩
  · obtain rfl := eq_zero_of_mem_universalGrading hn hr
    simp only [map_zero, zero_mem]
  classical
  have hzero : ∀ a, (DirectSum.decompose 𝒜 (e.symm a) n : S) = 0 := fun a =>
    AddSubmonoid.iSup_induction (motive := fun a => (DirectSum.decompose 𝒜 (e.symm a) n : S) = 0)
      _ (hι a)
      (fun m _ ⟨y, hy⟩ => by
        have hm : e.symm (ι m y) ∈ 𝒜 m := (he m _).2 ⟨y, e.apply_symm_apply _⟩
        rw [← hy, DirectSum.decompose_of_mem_ne 𝒜 hm (by omega)])
      (by simp) (fun a b ha hb => by
        simp [ha, hb])
  have h2 := hzero (φ r)
  rw [DirectSum.decompose_of_mem_same 𝒜 hs] at h2
  have : r = 0 := φ.injective (by simpa using congrArg e h2)
  rw [this]
  exact zero_mem _

end RankTwo

end KhovanovB
