import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.Braid.ArtinReverse
import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.Braid.ClosedBraidParallel
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.StrandReverse
import Canon.Lemmas.KnotContact.RankOne

/-!
# Augmentations from representations of the group of a closed braid knot

Let `ρ` be a representation in `SL₂` of the group of a knot that closes the word `w`, with a common
eigenvector of the meridian and the longitude for the eigenvalues `m`, `l`, and `m² ≠ 1`. In the
presentation by the Artin relators of the reversed word the generators go to conjugates of the
meridian, so `m ρ(x) - 1` has rank one and gives rank-one data, moved by the word to rescaled
data; along the one cycle of strands the scalars multiply to `l` times `m²` to the exponent sum.
Hence `(λ, μ) = (l, m²)` is an augmentable point at `U = V = 1`.
-/

noncomputable section

open scoped Manifold MatrixGroups
open Matrix (SpecialLinearGroup)

namespace Braid

variable {n : ℕ}

/-- The exponents of the conjugators along all strands add up to the exponent sum of the word. -/
theorem sum_lift_one_strandConjugator (v : List (Fin (n - 1) × Bool)) :
    ∑ k, (FreeGroup.lift (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ))
        (strandConjugator v k)).toAdd =
      (v.countP fun x => x.2 = true : ℤ) - (v.countP fun x => x.2 = false) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    obtain ⟨i, b⟩ := a
    have hi := i.isLt
    simp only [strandConjugator_cons, map_mul, lift_const_artinWordEquiv, toAdd_mul,
      Finset.sum_add_distrib]
    rw [Equiv.sum_comp (BraidGroup.adjSwap n i) fun k =>
      (FreeGroup.lift (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ))
        (strandConjugator v k)).toAdd, ih]
    cases b
    · rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin n)]
      · simp [letterConjugator]
        ring
      · intro k _ hk
        have : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
        simp [letterConjugator, this]
      · simp
    · rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin n)]
      · simp [letterConjugator]
        ring
      · intro k _ hk
        have : k.val ≠ i.val := fun h => hk (Fin.ext h)
        simp [letterConjugator, this]
      · simp

/-- The iterates of the automorphism of the reversed word are those of the inverse of the
automorphism of the word, read through `prefixFlip`. -/
theorem prefixFlip_iterate_artinWordEquiv_reverse (w : List (Fin (n - 1) × Bool)) (N : ℕ)
    (g : FreeGroup (Fin n)) :
    prefixFlip n ((artinWordEquiv w.reverse)^[N] g) =
      (⇑(artinWordEquiv w).symm)^[N] (prefixFlip n g) := by
  induction N generalizing g with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply, ih, prefixFlip_artinWordEquiv_reverse,
      Function.iterate_succ_apply]

/-- A conjugator under a power of the automorphism of a word, read through `prefixFlip`, gives
one for the reversed word. -/
theorem exists_iterate_reverse_of_eq (w : List (Fin (n - 1) × Bool)) {k : Fin n} (hk : k.val = 0)
    {N : ℕ} {b : FreeGroup (Fin n)}
    (hb : (artinWordEquiv w)^[N] (FreeGroup.of k) = b * FreeGroup.of k * b⁻¹) :
    ∃ B : FreeGroup (Fin n),
      (artinWordEquiv w.reverse)^[N] (FreeGroup.of k) = B * FreeGroup.of k * B⁻¹ ∧
      PresentedGroup.mk (Set.range (artinRelator w)) (prefixFlip n B) =
        (PresentedGroup.mk (Set.range (artinRelator w)) b)⁻¹ := by
  set S := (⇑(artinWordEquiv w).symm)^[N] with hS
  have hinv : ∀ g, S ((artinWordEquiv w)^[N] g) = g := fun g =>
    Function.LeftInverse.iterate (artinWordEquiv w).symm_apply_apply N g
  have hmk : ∀ g, PresentedGroup.mk (Set.range (artinRelator w)) (S g) =
      PresentedGroup.mk (Set.range (artinRelator w)) g := fun g => by
    rw [← mk_iterate_artinWordEquiv w N (S g)]
    exact congrArg _ (Function.LeftInverse.iterate (artinWordEquiv w).apply_symm_apply N g)
  have hxk : prefixFlip n (FreeGroup.of k) = (FreeGroup.of k)⁻¹ := by
    rw [prefixFlip_of, hk, initialProd_zero, one_mul, inv_one, mul_one]
  have h1 : S (FreeGroup.of k) = (S b)⁻¹ * FreeGroup.of k * S b := by
    have h := congrArg S hb
    rw [hinv, hS, iterate_map_mul, iterate_map_mul, iterate_map_inv, ← hS] at h
    have h2 : S (FreeGroup.of k) =
        (S b)⁻¹ * (S b * S (FreeGroup.of k) * (S b)⁻¹) * S b := by group
    rw [h2, ← h]
  refine ⟨(prefixFlip n (S b))⁻¹, ?_, ?_⟩
  · rw [← prefixFlip_prefixFlip ((artinWordEquiv w.reverse)^[N] (FreeGroup.of k)),
      prefixFlip_iterate_artinWordEquiv_reverse, hxk, iterate_map_inv, ← hS, h1, map_inv, map_mul,
      map_mul, map_inv, hxk]
    group
  · rw [map_inv, prefixFlip_prefixFlip, map_inv, hmk]

end Braid

namespace KnotContact

open NgDGA Braid

/-- An eigenvector of an invertible map is an eigenvector of its powers. -/
theorem zpow_apply_eq_of_apply_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V ≃ₗ[ℂ] V)
    {a : ℂ} (ha : a ≠ 0) {x : V} (h : f x = a • x) (j : ℤ) : (f ^ j) x = a ^ j • x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [_root_.zpow_add_one, LinearEquiv.mul_apply, h, map_smul, ih, smul_smul, zpow_add_one₀ ha,
      mul_comm]
  | pred j ih =>
    have h' : f⁻¹ x = a⁻¹ • x := by
      apply f.injective
      rw [map_smul, h, smul_smul, inv_mul_cancel₀ ha, one_smul, ← LinearEquiv.mul_apply,
        mul_inv_cancel]
      rfl
    rw [_root_.zpow_sub_one, LinearEquiv.mul_apply, h', map_smul, ih, smul_smul, zpow_sub_one₀ ha,
      mul_comm]

/-- Multiples of the images of a representation by powers of a scalar, as a homomorphism. -/
def scaledRep {G : Type*} [Group G] (m : ℂˣ) (χ : G →* Multiplicative ℤ)
    (r : G →* SL(2, ℂ)) : G →* ((Fin 2 → ℂ) ≃ₗ[ℂ] Fin 2 → ℂ) where
  toFun g := LinearEquiv.smulOfUnit (m ^ (χ g).toAdd) * SpecialLinearGroup.toLin' (r g)
  map_one' := by
    ext x : 1
    simp [LinearEquiv.smulOfUnit]
  map_mul' g h := by
    ext x : 1
    simp [LinearEquiv.smulOfUnit, Units.smul_def, smul_smul, zpow_add₀, mul_comm]

/-- A value of a scaled representation at a vector. -/
@[simp]
theorem scaledRep_apply {G : Type*} [Group G] (m : ℂˣ) (χ : G →* Multiplicative ℤ)
    (r : G →* SL(2, ℂ)) (g : G) (x : Fin 2 → ℂ) :
    scaledRep m χ r g x = (m : ℂ) ^ (χ g).toAdd • SpecialLinearGroup.toLin' (r g) x := by
  simp [scaledRep, LinearEquiv.smulOfUnit, Units.smul_def]

/-- Data that move to rescaled data: along `N` steps of the strands the conjugators multiply a
vector by the product of the scalars. -/
theorem apply_prod_strandConjugator {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : FreeGroup (Fin n) →* (V ≃ₗ[ℂ] V)) (v : List (Fin (n - 1) × Bool)) {u : Fin n → V}
    {c : Fin n → ℂ} (hc : ∀ i, movedVec T v u i = c i • u i) (N : ℕ) (k : Fin n) :
    T ((List.range N).map fun j => strandConjugator v ((strandPerm v)^[j] k)).prod
        (u ((strandPerm v)^[N] k)) =
      (∏ j ∈ Finset.range N, c ((strandPerm v)^[j] k)) • u k := by
  induction N generalizing k with
  | zero => simp
  | succ N ih =>
    rw [List.prod_map_iterate_succ, map_mul, LinearEquiv.mul_apply, Function.iterate_succ_apply,
      ih, map_smul, Finset.prod_range_succ']
    show _ • movedVec T v u k = _
    rw [hc, smul_smul]
    simp

/-- **Rank-one data from an eigenvector.** Let `τ` be unchanged by the automorphism of a word whose
strands form one cycle, send the generator of the slot `k₀` to `1 + f₀ • u₀` with
`f₀ u₀ = q - 1 ≠ 0`, and send the product of the conjugators along the cycle to a map with the
eigenvalue `a` at `u₀`. Then the twist of the reversed word is augmentable with scalings of
product `a`. -/
theorem exists_augmentable_of_eigenvector {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v : List (Fin (n - 1) × Bool)} (hcyc : ∀ i j, (strandPerm v).SameCycle i j)
    (τ : FreeGroup (Fin n) →* (V ≃ₗ[ℂ] V)) (hinv : ∀ g, τ (artinWordEquiv v g) = τ g)
    (k₀ : Fin n) {q : ℂˣ} {u₀ : V} {f₀ : Module.Dual ℂ V} (hf₀ : f₀ u₀ = (q : ℂ) - 1)
    (hq : (q : ℂ) ≠ 1) (hτ0 : τ (FreeGroup.of k₀) = rankOneEquiv q u₀ f₀ hf₀) {a : ℂ}
    (ha : τ ((List.range n).map fun k => strandConjugator v ((strandPerm v)^[k] k₀)).prod u₀ =
      a • u₀) :
    ∃ c : Fin n → ℂˣ, ((∏ i, c i : ℂˣ) : ℂ) = a ∧ Augmentable (augWeight (q : ℂ) 1 1 n)
      ((braidTwist ℂ n (BraidGroup.mk n (FreeGroup.mk v.reverse)) : Twist ℂ (Fin n)) *
        scaleTwist c) := by
  classical
  have hδ : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hq
  have hu₀ : u₀ ≠ 0 := fun h => hδ (by rw [← hf₀, h, map_zero])
  choose j hj using fun i => (hcyc k₀ i).exists_nat_pow_eq
  let C : Fin n → (V ≃ₗ[ℂ] V) := fun i =>
    (τ (((List.range (j i)).map fun k => strandConjugator v ((strandPerm v)^[k] k₀)).prod))⁻¹
  let u : Fin n → V := fun i => C i u₀
  let φ : Fin n → Module.Dual ℂ V := fun i => f₀ ∘ₗ ((C i).symm : V →ₗ[ℂ] V)
  have hφu : ∀ i, φ i (u i) = (q : ℂ) - 1 := fun i => by simp [φ, u, hf₀]
  have hτ : ∀ i, τ (FreeGroup.of i) = rankOneEquiv q (u i) (φ i) (hφu i) := fun i => by
    have hsc := SemiconjBy.list_prod_map_iterate (g := fun k => τ (FreeGroup.of k))
      (u := fun k => τ (strandConjugator v k)) (σ := strandPerm v) (fun k => by
        have h := hinv (FreeGroup.of k)
        rw [artinWordEquiv_of_eq_strandConjugator, map_mul, map_mul, map_inv] at h
        change _ * _ = _ * _
        rw [← h, inv_mul_cancel_right]) k₀ (j i)
    rw [Equiv.Perm.iterate_eq_pow, hj i] at hsc
    have e : ((List.range (j i)).map fun k => τ (strandConjugator v ((strandPerm v)^[k] k₀))).prod =
        (C i)⁻¹ := by
      simp only [C, map_list_prod, List.map_map, inv_inv]
      rfl
    rw [e] at hsc
    have e2 : τ (FreeGroup.of i) = C i * τ (FreeGroup.of k₀) * (C i)⁻¹ := by
      rw [mul_assoc, ← hsc.eq, mul_inv_cancel_left]
    refine LinearEquiv.ext fun y => ?_
    rw [e2, hτ0]
    show C i (rankOneEquiv q u₀ f₀ hf₀ ((C i).symm y)) = _
    simp [u, φ]
  have hune : ∀ i, u i ≠ 0 := fun i => by simpa [u] using hu₀
  set u' := movedVec τ v u
  set φ' := movedForm τ v φ
  have hmov : ∀ i y, φ' i y • u' i = φ i y • u i := fun i y => by
    have h := apply_artinWordEquiv_of q τ u φ hφu hτ v i
    rw [hinv, hτ] at h
    simpa using (LinearEquiv.congr_fun h y).symm
  have hu'δ : ∀ i, φ' i (u' i) = (q : ℂ) - 1 := fun i => movedForm_movedVec q τ u φ hφu v i
  have hu' : ∀ i, u' i = (φ i (u' i) / ((q : ℂ) - 1)) • u i := fun i => by
    have h := hmov i (u' i)
    rw [hu'δ] at h
    rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ hδ]
  have hc0 : ∀ i, φ i (u' i) / ((q : ℂ) - 1) ≠ 0 := fun i h => by
    have h' := hu' i
    rw [h, zero_smul] at h'
    simp [u', movedVec, hune] at h'
  let c : Fin n → ℂˣ := fun i => Units.mk0 _ (hc0 i)
  have hcu : ∀ i, u' i = (c i : ℂ) • u i := hu'
  have hcφ : ∀ i, φ' i = ((c i)⁻¹ : ℂˣ).val • φ i := fun i => by
    refine LinearMap.ext fun y => ?_
    have h := hmov i y
    rw [hcu, smul_smul] at h
    rw [LinearMap.smul_apply, smul_eq_mul, ← smul_left_injective ℂ (hune i) h, mul_comm,
      mul_assoc, Units.mul_inv, mul_one]
  refine ⟨c, ?_, augmentable_of_moved q τ u φ hφu hτ v c hcu hcφ⟩
  -- along the cycle, at a multiple of `u₀`
  have hp := minimalPeriod_eq_of_forall_sameCycle hcyc k₀
  have hret : (strandPerm v)^[n] k₀ = k₀ :=
    (congrArg (fun N => (strandPerm v)^[N] k₀) hp.symm).trans Function.iterate_minimalPeriod
  have horbit : Function.Bijective fun k : Fin n => (strandPerm v)^[k.val] k₀ :=
    Finite.injective_iff_bijective.1 fun a a' h => Fin.ext
      (Function.iterate_injOn_Iio_minimalPeriod (by rw [Set.mem_Iio, hp]; exact a.isLt)
        (by rw [Set.mem_Iio, hp]; exact a'.isLt) h)
  have hprod : ∏ k ∈ Finset.range n, (c ((strandPerm v)^[k] k₀) : ℂ) = ((∏ i, c i : ℂˣ) : ℂ) := by
    rw [Finset.prod_range, Units.coe_prod]
    exact horbit.prod_comp fun i => (c i : ℂ)
  have hP := apply_prod_strandConjugator τ v hcu n k₀
  rw [hret, hprod] at hP
  obtain ⟨b, hb, hbu⟩ : ∃ b : ℂ, b ≠ 0 ∧ u k₀ = b • u₀ := by
    have h := LinearEquiv.congr_fun ((hτ k₀).symm.trans hτ0) (u k₀)
    simp only [rankOneEquiv_apply, add_right_inj, hφu] at h
    refine ⟨f₀ (u k₀) / ((q : ℂ) - 1), fun h0 => ?_,
      by rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ hδ]⟩
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · rw [h1, zero_smul, smul_eq_zero] at h
      exact h.elim hδ (hune k₀)
    · exact hδ h1
  rw [hbu, map_smul, ha, smul_comm _ b, smul_right_inj hb] at hP
  exact (smul_left_injective ℂ hu₀ hP).symm

open Knot in
/-- **The longitude in the presentation of the reversed word.** For a knot that is the closed braid
of a non-empty word there are a peripheral pair and a homomorphism from the group of the reversed
word that sends the generator of the first slot to the meridian and the product of the conjugators
along the strands to the longitude between powers of the meridian that add up to the exponent
sum. -/
theorem exists_peripheral_reverse {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hL : IsClosedBraid w L) :
    ∃ (k₀ : Fin n) (x : L.toSphere.complement)
      (μ ℓ : FundamentalGroup L.toSphere.complement x)
      (Θ : PresentedGroup (Set.range (artinRelator w.reverse)) →*
        FundamentalGroup L.toSphere.complement x) (i i' : ℤ),
      k₀.val = 0 ∧ (∀ a b, (strandPerm w).SameCycle a b) ∧ IsPeripheralPair L.toSphere μ ℓ ∧
      Θ (PresentedGroup.of k₀) = μ ∧
      Θ (PresentedGroup.mk _ ((List.range n).map fun k =>
        strandConjugator w.reverse ((strandPerm w.reverse)^[k] k₀)).prod) =
          μ ^ i * (ℓ * μ ^ i') ∧
      (FreeGroup.lift (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ))
        ((List.range n).map fun k =>
          strandConjugator w.reverse ((strandPerm w.reverse)^[k] k₀)).prod).toAdd = i + i' := by
  classical
  obtain ⟨f, hf⟩ := hL
  have hcyc : ∀ i j, (strandPerm w).SameCycle i j := fun i j => by
    obtain ⟨c, hc, -⟩ := hf.1 i
    obtain ⟨c', hc', -⟩ := hf.1 j
    rw [Subsingleton.elim c' c] at hc'
    exact hc.symm.trans hc'
  have hn : 0 < n := (f 0).pos
  set k₀ : Fin n := ⟨0, hn⟩
  have hcyc' : ∀ i j, (strandPerm w.reverse).SameCycle i j := fun i j => by
    rw [strandPerm_reverse, Equiv.Perm.sameCycle_inv]
    exact hcyc i j
  obtain ⟨T₀, hz, ho, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L.toSphere
    isOpen_univ (Set.subset_univ _)
  obtain ⟨E, hmer, hpush⟩ := hf.exists_mulEquiv_tube_zpow hw (T₀.basePoint 0)
  obtain ⟨q, b, e', e₁, hb, hμE, hPE⟩ := hpush T₀ 0 k₀ (hcyc _ _)
  rw [minimalPeriod_eq_of_forall_sameCycle hcyc] at hb
  let μ := FundamentalGroup.fundamentalGroupMulEquivOfPath q (T₀.meridianClass 0)
  let ℓ := FundamentalGroup.fundamentalGroupMulEquivOfPath q (T₀.parallelClass 0)
  have hpp : IsPeripheralPair L.toSphere μ ℓ := ⟨T₀, hz, ho, q, rfl, rfl⟩
  -- the exponent along the meridians
  obtain ⟨ψ, -, hker, hψ⟩ := L.toSphere.exists_monoidHom_meridian (T₀.basePoint 0)
  let χ : FundamentalGroup L.toSphere.complement (T₀.basePoint 0) →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0)).comp ψ
  have hχm : ∀ g, L.toSphere.IsMeridian 0 g → χ g = Multiplicative.ofAdd 1 := fun g hg => by
    simp [χ, hψ 0 g hg]
  have hχμ : χ μ = Multiplicative.ofAdd 1 := hχm _ ⟨T₀, ho, q, rfl⟩
  have hχℓ : χ ℓ = 1 := by
    have h1 : ℓ ∈ commutator _ := (QuotientGroup.eq_one_iff ℓ).1 hpp.abelianization_of_eq_one
    rw [← hker, MonoidHom.mem_ker] at h1
    simp [χ, h1]
  have hχE : ∀ k, χ (E (PresentedGroup.of k)) = (Multiplicative.ofAdd 1)⁻¹ := fun k => by
    rw [eq_inv_iff_mul_eq_one, ← hχm _ (hmer 0 k (hcyc _ _)), map_inv, mul_inv_cancel]
  have he' : e' = -1 := by
    have h := hχE k₀
    rw [← hμE, map_zpow, hχμ, ← ofAdd_zsmul, ← ofAdd_neg] at h
    simpa using Multiplicative.ofAdd.injective h
  let Θ : PresentedGroup (Set.range (artinRelator w.reverse)) →*
      FundamentalGroup L.toSphere.complement (T₀.basePoint 0) :=
    E.toMonoidHom.comp (prefixFlipHom w w.reverse (prefixFlip_artinWordEquiv_reverse w))
  have hΘmk : ∀ g, Θ (PresentedGroup.mk _ g) = E (PresentedGroup.mk _ (prefixFlip n g)) :=
    fun g => congrArg E (prefixFlipHom_mk _ _ _ g)
  have hΘ0 : Θ (PresentedGroup.of k₀) = μ := by
    show Θ (PresentedGroup.mk _ (FreeGroup.of k₀)) = μ
    rw [hΘmk, prefixFlip_of, initialProd_zero, one_mul, inv_one, mul_one, map_inv, map_inv]
    show (E (PresentedGroup.of k₀))⁻¹ = μ
    rw [← hμE, he', zpow_neg_one, inv_inv]
  have hχΘ : ∀ g, χ (Θ (PresentedGroup.mk _ g)) =
      FreeGroup.lift (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ)) g := fun g => by
    refine DFunLike.congr_fun (f := (χ.comp Θ).comp (PresentedGroup.mk _))
      (g := FreeGroup.lift fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ))
      (FreeGroup.ext_hom _ _ fun k => ?_) g
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of, hΘmk, prefixFlip_of]
    simp only [map_mul, map_inv]
    rw [mul_inv_cancel_comm]
    show (χ (E (PresentedGroup.of k)))⁻¹ = _
    rw [hχE, inv_inv]
  have hret : (strandPerm w.reverse)^[n] k₀ = k₀ :=
    (congrArg (fun N => (strandPerm w.reverse)^[N] k₀)
      (minimalPeriod_eq_of_forall_sameCycle hcyc' k₀).symm).trans Function.iterate_minimalPeriod
  obtain ⟨B, hB, hBb⟩ := exists_iterate_reverse_of_eq w (k := k₀) rfl hb
  obtain ⟨i, hi⟩ := exists_zpow_mul_mk_prod_eq_of_iterate w.reverse
    (artinWordEquiv_of_eq_strandConjugator w.reverse) hret hB
  set P := ((List.range n).map fun k =>
    strandConjugator w.reverse ((strandPerm w.reverse)^[k] k₀)).prod
  change _ = PresentedGroup.of k₀ ^ i * PresentedGroup.mk _ P at hi
  have hΘP : Θ (PresentedGroup.mk _ P) = μ ^ (-i) * (ℓ * μ ^ e₁) := by
    rw [← inv_mul_eq_of_eq_mul hi, map_mul, map_inv, map_zpow, hΘ0, hΘmk, hBb, map_inv, ← hPE,
      zpow_neg]
  refine ⟨k₀, _, μ, ℓ, Θ, -i, e₁, rfl, hcyc, hpp, hΘ0, hΘP, ?_⟩
  have h := congrArg (fun g => (χ g).toAdd) hΘP
  simpa only [hχΘ, map_mul, map_zpow, hχμ, hχℓ, toAdd_mul, toAdd_zpow, toAdd_one,
    toAdd_ofAdd, smul_eq_mul, mul_one, zero_add] using h

/-- Along a cycle through all strands the conjugators have the exponent sum of the word. -/
theorem toAdd_lift_prod_strandConjugator {n : ℕ} {v : List (Fin (n - 1) × Bool)}
    (hcyc : ∀ i j, (strandPerm v).SameCycle i j) (k₀ : Fin n) :
    (FreeGroup.lift (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ))
      ((List.range n).map fun k => strandConjugator v ((strandPerm v)^[k] k₀)).prod).toAdd =
      (v.countP fun x => x.2 = true : ℤ) - (v.countP fun x => x.2 = false) := by
  have hp := minimalPeriod_eq_of_forall_sameCycle hcyc k₀
  have horbit : Function.Bijective fun k : Fin n => (strandPerm v)^[k.val] k₀ :=
    Finite.injective_iff_bijective.1 fun a a' h => Fin.ext
      (Function.iterate_injOn_Iio_minimalPeriod (by rw [Set.mem_Iio, hp]; exact a.isLt)
        (by rw [Set.mem_Iio, hp]; exact a'.isLt) h)
  rw [← sum_lift_one_strandConjugator, ← horbit.sum_comp fun k =>
    (FreeGroup.lift (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ)) (strandConjugator v k)).toAdd,
    map_list_prod, List.map_map, ← toAdd_prod, ← Fin.prod_ofFn, List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

open Knot in
/-- **Representations give augmentations.** For a knot that is the closed braid of a non-empty word
`w`, a pair `(l, m)` of its deformation variety with `m² ≠ 1` gives the augmentable point
`(λ, μ) = (l, m²)` at `U = V = 1`. -/
theorem isAugmentablePoint_of_mem_deformationVariety {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : w ≠ []) {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hL : IsClosedBraid w L)
    {l m : ℂˣ} (hlm : ![(l : ℂ), m] ∈ Knot.deformationVariety L.toSphere)
    (hm : (m : ℂ) ^ 2 ≠ 1) :
    IsAugmentablePoint l (m ^ 2) 1 1 (BraidGroup.mk n (FreeGroup.mk w)) := by
  obtain ⟨k₀, x, μ, ℓ, Θ, i, i', hk₀, hcyc, hpp, hΘ0, hΘP, hexp⟩ :=
    exists_peripheral_reverse hw hL
  have hcyc' : ∀ a b, (strandPerm w.reverse).SameCycle a b := fun a b => by
    rw [strandPerm_reverse, Equiv.Perm.sameCycle_inv]
    exact hcyc a b
  rw [Knot.deformationVariety_eq hpp] at hlm
  obtain ⟨ρ, hl10, hm10, hl00, hm00⟩ := hlm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hl00 hm00
  set χ := FreeGroup.lift (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ))
  let r : FreeGroup (Fin n) →* SL(2, ℂ) := (ρ.comp Θ).comp (PresentedGroup.mk _)
  let τ := scaledRep m χ r
  have hinv : ∀ g, τ (artinWordEquiv w.reverse g) = τ g := fun g => by
    ext y : 1
    simp only [τ, r, scaledRep_apply, χ, lift_const_artinWordEquiv, MonoidHom.comp_apply,
      mk_artinWordEquiv]
  let u₀ : Fin 2 → ℂ := ![1, 0]
  let f₀ : Module.Dual ℂ (Fin 2 → ℂ) :=
    ((m : ℂ) ^ 2 - 1) • LinearMap.proj 0 + ((m : ℂ) * ρ μ 0 1) • LinearMap.proj 1
  have hdet : (m : ℂ) * ρ μ 1 1 = 1 := by
    have h := (ρ μ).2
    rw [Matrix.det_fin_two, hm10, mul_zero, sub_zero, hm00] at h
    exact h
  have hf₀ : f₀ u₀ = ((m ^ 2 : ℂˣ) : ℂ) - 1 := by simp [f₀, u₀]
  have hμu : SpecialLinearGroup.toLin' (ρ μ) u₀ = (m : ℂ) • u₀ := by
    rw [SpecialLinearGroup.toLin'_apply]
    ext a
    fin_cases a <;> simp [u₀, hm10, hm00]
  have hℓu : SpecialLinearGroup.toLin' (ρ ℓ) u₀ = (l : ℂ) • u₀ := by
    rw [SpecialLinearGroup.toLin'_apply]
    ext a
    fin_cases a <;> simp [u₀, hl10, hl00]
  have hr0 : r (FreeGroup.of k₀) = ρ μ := congrArg ρ hΘ0
  have hτ0 : τ (FreeGroup.of k₀) = rankOneEquiv (m ^ 2) u₀ f₀ hf₀ := by
    ext y a
    simp only [τ, scaledRep_apply, χ, FreeGroup.lift_apply_of, toAdd_ofAdd, zpow_one, hr0,
      SpecialLinearGroup.toLin'_apply, rankOneEquiv_apply]
    fin_cases a
    · simp [f₀, u₀, hm00]
      ring
    · simp [u₀, hm10]
      linear_combination (y 1) * hdet
  set P := ((List.range n).map fun k =>
    strandConjugator w.reverse ((strandPerm w.reverse)^[k] k₀)).prod
  set e := Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))
  have he : e = i + i' := by
    rw [← hexp, toAdd_lift_prod_strandConjugator hcyc', List.countP_reverse, List.countP_reverse]
    exact BraidGroup.toAdd_exponentSum_mk w
  have hτP : τ P u₀ = ((l : ℂ) * ((m : ℂ) ^ 2) ^ e) • u₀ := by
    simp only [τ, scaledRep_apply, hexp]
    show (m : ℂ) ^ (i + i') • SpecialLinearGroup.toLin' (ρ (Θ (PresentedGroup.mk _ P))) u₀ = _
    simp only [hΘP, map_mul, map_zpow, LinearEquiv.mul_apply,
      zpow_apply_eq_of_apply_eq _ m.ne_zero hμu, map_smul, hℓu, smul_smul]
    congr 1
    rw [he, ← zpow_natCast (m : ℂ) 2, ← zpow_mul, show ((2 : ℕ) : ℤ) * (i + i') =
      (i + i') + (i' + i) by push_cast; ring, zpow_add₀ m.ne_zero (i + i'),
      zpow_add₀ m.ne_zero i']
    ring
  obtain ⟨c, hc, haug⟩ := exists_augmentable_of_eigenvector hcyc' τ hinv k₀ hf₀
    (by rwa [Units.val_pow_eq_pow_val]) hτ0 hτP
  rw [List.reverse_reverse] at haug
  refine haug.of_prod_eq (fun a b => ?_) ?_
  · have h := hcyc a b
    rwa [strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv] at h
  · ext
    rw [hc, Fintype.prod_eq_single k₀ fun a ha => by
      simp [longitudeScale, show (a : ℕ) ≠ 0 from fun h => ha (Fin.ext (h.trans hk₀.symm))]]
    simp [longitudeScale, hk₀, e]

end KnotContact
