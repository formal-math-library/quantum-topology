/-
The weight system of the dominant weights of a coset of the root lattice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.Denominator
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.WeightSystem
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Weights.Order

/-!
# The weight system of a coset

The Weyl group of a root datum acts on a vector space `Q`, on its polynomial algebra `H` and on the
derivations of `H`.  Characters of an algebra `O` with values in `H` that take the derivatives of
the invariants along the weights form a weight system; the denominator of a dominant weight is the
product of the positive roots, each to the value of the weight on the coroot.

## Main definitions

* `IsWeightRealisation`: the weights as vectors and as derivations.
* `IsWeightRealisation.weightSystem`: the weight system.
-/

noncomputable section

open Module

namespace FurtherTheory.GinzburgKazhdan

variable {ι X Y K Q W : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  [Field K] [CharZero K] [AddCommGroup Q] [Module K Q] [Group W]

/-- The weights of a root datum as vectors `d x` of a representation of a finite group whose
reflections are those in the roots, and as linear forms `wt x` on it, compatibly with the Weyl
group. -/
structure IsWeightRealisation (b : P.Base) (ρ : Representation K W Q) (s : ι → W)
    (root : ι → Dual K Q) (d : X →+ Q) (wt : X →+ Dual K Q) : Prop where
  /-- The reflections of the group are those in the roots. -/
  isReflectionFamily : IsReflectionFamily ρ s root fun a ↦ d (P.root a)
  /-- The linear forms of the reflections are the coroots. -/
  root_apply a x : root a (d x) = P.coroot' a x
  /-- Different weights give different vectors. -/
  injective_vector : Function.Injective d
  /-- Different weights give different linear forms. -/
  injective_form : Function.Injective wt
  /-- The group acts on the weights through the Weyl group. -/
  exists_weyl w : ∃ v ∈ b.flip.coweightWeyl, ∀ x, ρ w (d x) = d (v x) ∧ wt (v x) ∘ₗ ρ w = wt x

namespace IsWeightRealisation

variable {b : P.Base} {ρ : Representation K W Q} {s : ι → W} {root : ι → Dual K Q} {d : X →+ Q}
  {wt : X →+ Dual K Q} (D : IsWeightRealisation b ρ s root d wt)

include D

omit [CharZero K] in
/-- The reflection in a root on the linear forms of the weights. -/
theorem form_reflection (a : ι) (x : X) : wt (P.reflection a x) ∘ₗ ρ (s a) = wt x := by
  obtain ⟨v, -, hv⟩ := D.exists_weyl (s a)
  have h : P.reflection a x = v x := D.injective_vector (by
    rw [← (hv x).1, D.isReflectionFamily.apply_eq, D.root_apply, P.reflection_apply, map_sub,
      map_zsmul, Int.cast_smul_eq_zsmul])
  rw [h, (hv x).2]

omit [CharZero K] in
/-- The values of a weight on a root and on its coroot. -/
theorem form_apply_smul (a : ι) (x : X) :
    wt x (d (P.root a)) • root a = (P.coroot' a x : K) • wt (P.root a) := by
  have h := D.form_reflection a (P.reflection a x)
  rw [P.reflection_same, P.reflection_apply, map_sub, map_zsmul] at h
  refine LinearMap.ext fun q ↦ ?_
  have := LinearMap.congr_fun h q
  simp only [LinearMap.comp_apply, D.isReflectionFamily.apply_eq, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, zsmul_eq_mul] at this ⊢
  rw [sub_right_inj, mul_comm] at this
  exact this

/-- The linear form of a root is a multiple of the coroot. -/
theorem exists_form_root (a : ι) : ∃ t : K, t ≠ 0 ∧ wt (P.root a) = t • root a := by
  have h := D.form_apply_smul a (P.root a)
  rw [P.root_coroot'_eq_pairing, P.pairing_same] at h
  have h2 : wt (P.root a) = (wt (P.root a) (d (P.root a)) / 2) • root a := by
    rw [div_eq_inv_mul, mul_smul, h, smul_smul]
    norm_num
  refine ⟨_, fun h0 ↦ ?_, h2⟩
  rw [h0, zero_smul] at h2
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  exact P.ne_zero a (D.injective_form (h2.trans (map_zero wt).symm))

/-- The value of a weight on a root is a multiple of its value on the coroot. -/
theorem exists_form_apply (a : ι) :
    ∃ t : K, t ≠ 0 ∧ ∀ x, wt x (d (P.root a)) = t * P.coroot' a x := by
  obtain ⟨t, ht, h⟩ := D.exists_form_root a
  refine ⟨t, ht, fun x ↦ ?_⟩
  have h1 := LinearMap.congr_fun (D.form_apply_smul a x) (d (P.root a))
  simp only [h, LinearMap.smul_apply, D.isReflectionFamily.root_apply, smul_eq_mul] at h1
  exact mul_right_cancel₀ two_ne_zero (h1.trans (by ring))

variable [Finite ι] [P.IsReduced]

/-- A sum of roots whose linear form is proportional to a coroot is a multiple of the root. -/
theorem exists_eq_zsmul (a : ι) {x : X} (hx : x ∈ P.rootSpan ℤ) (h : wt x ∈ K ∙ root a) :
    ∃ n : ℤ, x = n • P.root a := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
  have h2 (k : ι) : 2 * P.coroot' k x = P.coroot' a x * P.coroot' k (P.root a) := by
    obtain ⟨t, ht, hk⟩ := D.exists_form_apply k
    obtain ⟨u, hu, ha⟩ := D.exists_form_root a
    have h1 (k : ι) : u * wt x (d (P.root k)) = r * wt (P.root a) (d (P.root k)) := by
      rw [ha, ← hr]
      simp only [LinearMap.smul_apply, smul_eq_mul]
      ring
    have h3 : u * P.coroot' a x = r * 2 := by
      obtain ⟨t', ht', ha'⟩ := D.exists_form_apply a
      have := h1 a
      rw [ha', ha', P.root_coroot'_eq_pairing, P.pairing_same] at this
      exact mul_left_cancel₀ ht' (by push_cast at this; linear_combination this)
    have h4 := h1 k
    rw [hk, hk] at h4
    have h5 : u * (2 * P.coroot' k x) = u * (P.coroot' a x * P.coroot' k (P.root a)) :=
      mul_left_cancel₀ ht (by linear_combination 2 * h4 - t * P.coroot' k (P.root a) * h3)
    exact_mod_cast mul_left_cancel₀ hu h5
  refine exists_eq_zsmul_root b a hx (m := 2) two_ne_zero (n := P.coroot' a x) ?_
  refine sub_eq_zero.1 (eq_zero_of_mem_rootSpan b ?_ fun k _ ↦ ?_)
  · exact sub_mem (Submodule.smul_mem _ _ hx)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h2, sub_self]

/-- Different positive roots have coroots that are not proportional. -/
theorem eq_of_root_mem_span {a a' : ι} (ha : b.IsPos a) (ha' : b.IsPos a')
    (h : root a' ∈ K ∙ root a) : a = a' := by
  have key {a a' : ι} (h : root a' ∈ K ∙ root a) : ∃ n : ℤ, P.root a' = n • P.root a :=
    D.exists_eq_zsmul a (Submodule.subset_span ⟨a', rfl⟩) (by
      obtain ⟨t, -, ht⟩ := D.exists_form_root a'
      exact ht ▸ Submodule.smul_mem _ t h)
  obtain ⟨n, hn⟩ := key h
  have h' : root a ∈ K ∙ root a' := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
    refine Submodule.mem_span_singleton.2 ⟨r⁻¹, ?_⟩
    rw [← hr, inv_smul_smul₀]
    rintro rfl
    have := D.isReflectionFamily.root_apply a'
    rw [← hr, zero_smul, LinearMap.zero_apply] at this
    exact two_ne_zero this.symm
  obtain ⟨m, hm⟩ := key h'
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have hmn : m * n = 1 := by
    have h1 : (m * n - 1) • P.root a = 0 := by
      rw [sub_smul, mul_smul, ← hn, ← hm, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right (P.ne_zero a))
  have hn0 : 0 < n := by
    have h1 := b.height_add_zsmul (i := a) (j := a) (k := a') (z := n - 1) (by rw [hn]; module)
    rw [RootPairing.Base.isPos_iff] at ha ha'
    rw [h1, smul_eq_mul, show b.height a + (n - 1) * b.height a = n * b.height a by ring] at ha'
    exact (mul_pos_iff_of_pos_right ha).1 ha'
  obtain rfl : n = 1 := Int.eq_one_of_mul_eq_one_left hn0.le hmn
  exact P.root.injective (by rw [hn, one_smul])

omit [Finite ι] [P.IsReduced] in
/-- Every coroot is proportional to a positive one. -/
theorem exists_isPos (a : ι) : ∃ a', b.IsPos a' ∧ root a ∈ K ∙ root a' := by
  obtain ha | ha := RootPairing.Base.IsPos.or_neg b a
  · exact ⟨a, ha, Submodule.mem_span_singleton_self _⟩
  · refine ⟨P.reflectionPerm a a, ha, ?_⟩
    obtain ⟨t, ht, h⟩ := D.exists_form_root a
    obtain ⟨t', -, h'⟩ := D.exists_form_root (P.reflectionPerm a a)
    rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, h] at h'
    refine Submodule.mem_span_singleton.2 ⟨-(t⁻¹ * t'), ?_⟩
    rw [neg_smul, mul_smul, ← h', smul_neg, neg_neg, inv_smul_smul₀ ht]

omit [CharZero K] [Finite ι] [P.IsReduced] in
/-- Every element of the Weyl group comes from the group. -/
theorem exists_group {v : X ≃ₗ[ℤ] X} (hv : v ∈ b.flip.coweightWeyl) :
    ∃ w, ∀ x, wt (v x) ∘ₗ ρ w = wt x := by
  induction hv using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨a, -, rfl⟩ := hv
    exact ⟨s a, D.form_reflection a⟩
  | one => exact ⟨1, fun x ↦ by rw [map_one]; rfl⟩
  | mul v v' _ _ h h' =>
    obtain ⟨w, hw⟩ := h
    obtain ⟨w', hw'⟩ := h'
    refine ⟨w * w', fun x ↦ ?_⟩
    rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, LinearEquiv.mul_apply, hw, hw']
  | inv v _ h =>
    obtain ⟨w, hw⟩ := h
    refine ⟨w⁻¹, fun x ↦ ?_⟩
    have h := hw (v⁻¹ x)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id] at h
    rw [← h]
    exact LinearMap.ext fun q ↦ by simp

variable {c : X}

omit [CharZero K] in
/-- The translates of the forms of the dominant weights up to `i` are the forms of the weights in
their orbits. -/
theorem mem_orbitForms_iff [Fintype W] {i : DominantCoset b c} {μ : Dual K Q} :
    μ ∈ orbitForms ρ (fun i : DominantCoset b c ↦ wt i.1) (Finset.Iic i) ↔
      ∃ x ∈ lowerWeights i, wt x = μ := by
  rw [mem_orbitForms]
  constructor
  · rintro ⟨j, hj, w, rfl⟩
    obtain ⟨v, hv, h⟩ := D.exists_weyl w
    refine ⟨v⁻¹ j.1, ⟨j, Finset.mem_Iic.1 hj, v⁻¹, inv_mem hv, rfl⟩, ?_⟩
    rw [← (h _).2, ← LinearEquiv.mul_apply, mul_inv_cancel]
    rfl
  · rintro ⟨_, ⟨j, hj, v, hv, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := D.exists_group hv
    refine ⟨j, Finset.mem_Iic.2 hj, w⁻¹, ?_⟩
    rw [← hw j.1]
    exact LinearMap.ext fun q ↦ by simp

open scoped Classical in
/-- The number of the weights in the orbits up to `i` on the line through `i` in the direction of a
positive root. -/
theorem card_filter_orbitForms [Fintype W] (i : DominantCoset b c) {a : ι} (ha : b.IsPos a) :
    (((orbitForms ρ (fun i : DominantCoset b c ↦ wt i.1) (Finset.Iic i)).erase
      (wt i.1)).filter fun μ ↦ wt i.1 - μ ∈ K ∙ root a).card = (P.coroot' a i.1).toNat := by
  have := isReduced_flip (P := P)
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have hset : ((orbitForms ρ (fun i : DominantCoset b c ↦ wt i.1) (Finset.Iic i)).erase
      (wt i.1)).filter (fun μ ↦ wt i.1 - μ ∈ K ∙ root a) =
        (Finset.Icc 1 (P.coroot' a i.1)).image fun n ↦ wt (i.1 - n • P.root a) := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_erase, D.mem_orbitForms_iff, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hne, x, hx, rfl⟩, hμ⟩
      obtain ⟨n, hn⟩ := D.exists_eq_zsmul a (x := i.1 - x) (by
        obtain ⟨j, -, w, hw, rfl⟩ := hx
        have h1 := mem_rootSpan_of_mem_corootCone (b.flip.sub_apply_mem_corootCone j.2.1 hw)
        have h2 := add_mem (sub_mem i.2.2 j.2.2) h1
        rwa [sub_sub_sub_cancel_right, sub_add_sub_cancel] at h2) (by rwa [map_sub])
      obtain rfl : x = i.1 - n • P.root a := by rw [← hn, sub_sub_cancel]
      obtain ⟨h0, h1⟩ := (sub_zsmul_root_mem_lowerWeights_iff ha).1 hx
      refine ⟨n, ⟨Int.lt_iff_add_one_le.1 (lt_of_le_of_ne h0 ?_), h1⟩, rfl⟩
      rintro rfl
      exact hne (by rw [zero_smul, sub_zero])
    · rintro ⟨n, ⟨h0, h1⟩, rfl⟩
      refine ⟨⟨fun h ↦ ?_, _, (sub_zsmul_root_mem_lowerWeights_iff ha).2 ⟨by omega, h1⟩, rfl⟩, ?_⟩
      · have := D.injective_form h
        rw [sub_eq_self] at this
        exact P.ne_zero a ((smul_eq_zero.1 this).resolve_left (by omega))
      · obtain ⟨t, -, ht⟩ := D.exists_form_root a
        rw [← map_sub, sub_sub_cancel, map_zsmul, ht]
        exact zsmul_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) n
  rw [hset, Finset.card_image_of_injective _ fun n m hnm ↦ ?_, Int.card_Icc, add_sub_cancel_right]
  have h := D.injective_form hnm
  rw [sub_right_inj, ← sub_eq_zero, ← sub_smul] at h
  exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right (P.ne_zero a))

omit [CharZero K] in
/-- Dominant weights with conjugate forms are equal. -/
theorem eq_of_form_comp_eq {i j : DominantCoset b c} {w : W} (h : wt i.1 ∘ₗ ρ w = wt j.1) :
    i = j := by
  have := isReduced_flip (P := P)
  obtain ⟨v, hv, hw⟩ := D.exists_weyl w
  refine Subtype.ext (b.flip.eq_of_apply_eq i.2.1 j.2.1 (inv_mem hv) (D.injective_form ?_))
  rw [← h, ← (hw _).2, ← LinearEquiv.mul_apply, mul_inv_cancel]
  rfl

variable {H : Type*} [CommRing H] [Algebra K H] [MulSemiringAction W H] {j : Q →ₗ[K] H}
  {δ : Dual K Q →ₗ[K] Derivation K H H}

omit D [CharZero K] in
/-- The value of a dominant weight on a coroot is positive only for positive roots. -/
theorem finprod_eq_prod_isPos {M : Type*} [CommMonoid M] [Fintype ι] [DecidablePred b.IsPos]
    (i : DominantCoset b c) (f : ι → M) :
    ∏ᶠ a, f a ^ (P.coroot' a i.1).toNat =
      ∏ a with b.IsPos a, f a ^ (P.coroot' a i.1).toNat := by
  rw [finprod_eq_prod_of_fintype]
  refine (Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
  have h := b.flip.root'_nonneg_of_isPos i.2.1 (b.flip_isPos
    ((RootPairing.Base.IsPos.neg_iff_not b a).2 fun h ↦ ha (by simpa using h)))
  have h1 : P.flip.root' (P.reflectionPerm a a) i.1 = -P.coroot' a i.1 := by
    simp [RootPairing.root', RootPairing.coroot']
  have h2 : 0 ≤ -P.coroot' a i.1 := h1 ▸ h
  rw [Int.toNat_of_nonpos (neg_nonneg.1 h2), pow_zero]

omit [CharZero K] [P.IsReduced] in
/-- The product of the roots, each to the value of a weight on the coroot if this is positive, is
fixed by the stabiliser of the weight. -/
theorem smul_finprod (h : IsPolynomialModel ρ j δ) {x : X} {w : W} (hw : wt x ∘ₗ ρ w = wt x) :
    w • ∏ᶠ a, j (d (P.root a)) ^ (P.coroot' a x).toNat =
      ∏ᶠ a, j (d (P.root a)) ^ (P.coroot' a x).toNat := by
  have := Fintype.ofFinite ι
  obtain ⟨v, hv, hvw⟩ := D.exists_weyl w
  obtain ⟨σ, hσ⟩ := b.flip.exists_perm_of_mem_coweightWeyl hv
  have hvx : v x = x := D.injective_form (LinearMap.ext fun q ↦ by
    have := LinearMap.congr_fun ((hvw x).2.trans hw.symm) (ρ w⁻¹ q)
    simpa using this)
  rw [finprod_eq_prod_of_fintype, ← MulSemiringAction.toRingHom_apply, map_prod]
  refine Fintype.prod_equiv σ _ _ fun a ↦ ?_
  have h1 : P.root (σ a) = v (P.root a) := (hσ a).1
  have h2 : P.coroot' (σ a) x = P.coroot' a x := by
    have := (hσ a).2 x
    rwa [hvx] at this
  rw [map_pow, MulSemiringAction.toRingHom_apply, h.smul_apply, (hvw _).1, h1, h2]

variable [Fintype W] {R O : Type*} [CommRing R] [Algebra R H] [CommRing O] [Algebra R O]
  [SMulCommClass W R H] [SMulCommClass W K H] [Algebra.IsInvariant R H W] [IsDomain H]
  [UniqueFactorizationMonoid H]

open scoped Classical in
/-- **The weight system of a coset.**  Characters for all weights are given that are conjugate like
the weights and take the derivatives of the invariants. -/
def weightSystem (c : X) (h : IsPolynomialModel ρ j δ) (char : X → O →ₐ[R] H)
    (hchar : ∀ w x x', wt x' ∘ₗ ρ w = wt x → conjChar w (char x) = char x')
    (hgrad : ∀ f : H, (∀ w : W, w • f = f) → ∃ ξ : O, ∀ x, char x ξ = δ (wt x) f) :
    WeightSystem R H O W (DominantCoset b c) :=
  have hwt {w : W} {x x' : X} (hw : conjChar w (char x) = char x') : wt x' ∘ₗ ρ w = wt x := by
    have h1 : wt x' = wt x ∘ₗ ρ w⁻¹ := by
      refine eq_of_forall_derivation_eq h D.isReflectionFamily fun f hf ↦ ?_
      obtain ⟨ξ, hξ⟩ := hgrad f hf
      rw [← hξ, ← hw, conjChar_apply, hξ, h.smul_derivation, hf]
    rw [h1]
    exact LinearMap.ext fun q ↦ by simp
  { char := fun i ↦ char i.1
    eq_of_conjChar_eq := fun i i' w hw ↦ (D.eq_of_form_comp_eq (hwt hw)).symm
    denom := fun i ↦ ∏ᶠ a, j (d (P.root a)) ^ (P.coroot' a i.1).toNat
    denom_ne_zero := fun i ↦ by
      have := Fintype.ofFinite ι
      rw [finprod_eq_prod_of_fintype, Finset.prod_ne_zero_iff]
      exact fun a _ ↦ pow_ne_zero _ (h.prime (D.isReflectionFamily.ne_zero a)).ne_zero
    smul_denom := fun i w hw ↦ D.smul_finprod h (hwt hw)
    exists_wall := fun i ↦ by
      have := Fintype.ofFinite ι
      refine exists_wall_of_gradients h D.isReflectionFamily
        (wt := fun i : DominantCoset b c ↦ wt i.1) (fun i i' w ↦ D.eq_of_form_comp_eq)
        (fun i w hw ↦ hchar _ _ _ hw) (fun f hf ↦ (hgrad f hf).imp fun ξ hξ i ↦ hξ i.1) i ?_
        fun w hw ↦ D.smul_finprod h hw
      have h1 := associated_prod_wallFactor (pos := {a | b.IsPos a}) D.isReflectionFamily j
        (fun a ha a' ha' ↦ D.eq_of_root_mem_span (Finset.mem_filter.1 ha).2
          (Finset.mem_filter.1 ha').2) (fun a ↦ by simpa using D.exists_isPos a)
        (F := (orbitForms ρ (fun i : DominantCoset b c ↦ wt i.1) (Finset.Iic i)).erase (wt i.1))
        (δ := fun μ ↦ wt i.1 - μ) fun μ hμ ↦ sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
      rw [Finset.prod_congr rfl fun a ha ↦ by
        rw [D.card_filter_orbitForms i (Finset.mem_filter.1 ha).2]] at h1
      exact (finprod_eq_prod_isPos i fun a ↦ j (d (P.root a))).symm ▸ h1 }

end IsWeightRealisation

end FurtherTheory.GinzburgKazhdan
