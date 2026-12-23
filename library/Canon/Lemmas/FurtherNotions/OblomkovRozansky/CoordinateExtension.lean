import Canon.Lemmas.FurtherTheory.OblomkovRozansky.LeadingEquivalence
import Canon.Lemmas.OblomkovRozansky.CoordinateSection

/-!
# Contractions away from the zeros of a coordinate

Suppose that the potential grows, along translations of a point, by multiples of a coordinate.  Then
a contraction of the differential of a factorization at the zeros of this coordinate extends to all
points.

## Main definitions

* `FurtherNotions.OblomkovRozansky.IsWeightedTranslation`: a coordinate with its translations.
* `FurtherNotions.OblomkovRozansky.dropPoint`: the point where given coordinates are put to zero.

## Main results

* `FurtherNotions.OblomkovRozansky.IsWeightedTranslation.exists_extension`: the extension.
* `FurtherNotions.OblomkovRozansky.exists_contraction_of_dropPoint`: the same for several coordinates.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace FurtherTheory

namespace FurtherNotions.OblomkovRozansky

section Division

variable {Z V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {R : Subalgebra ℂ (Z → ℂ)} {c : Z → ℂ} {k : Z → ℂ → Z}

/-- Operators that vanish on the zeros of a coordinate are divisible by it. -/
theorem exists_operator_eq_smul (h : IsTranslation R c k) {N : Z → V →ₗ[ℂ] V'}
    (hN : ∀ v, (fun z => N z v) ∈ regularMaps R V') (h0 : ∀ z, c z = 0 → N z = 0) :
    ∃ P : Z → V →ₗ[ℂ] V', (∀ v, (fun z => P z v) ∈ regularMaps R V') ∧
      ∀ z v, N z v = c z • P z v := by
  choose p hp e using fun v => h.exists_eq_smul (hN v) fun z hz => by
    rw [h0 z hz, LinearMap.zero_apply]
  have hu : ∀ {f g : Z → V'}, f ∈ regularMaps R V' → g ∈ regularMaps R V' →
      (∀ z, c z • f z = c z • g z) → f = g := fun hf hg h' => sub_eq_zero.1
    (h.eq_zero_of_smul_eq_zero (sub_mem hf hg) fun z => (smul_sub _ _ _).trans
      (sub_eq_zero.2 (h' z)))
  have h₁ : ∀ v w, p (v + w) = p v + p w := fun v w =>
    hu (hp _) (add_mem (hp v) (hp w)) fun z => by
      rw [← e, map_add, e, e, Pi.add_apply, smul_add]
  have h₂ : ∀ (a : ℂ) v, p (a • v) = a • p v := fun a v =>
    hu (hp _) (Submodule.smul_mem _ a (hp v)) fun z => by
      rw [← e, map_smul, e, Pi.smul_apply, smul_comm]
  exact ⟨fun z =>
    { toFun := fun v => p v z
      map_add' := fun v w => congrFun (h₁ v w) z
      map_smul' := fun a v => congrFun (h₂ a v) z }, hp, fun z v => e v z⟩

/-- Regular operators, applied to regular maps. -/
theorem operator_mem_regularMaps {L : Z → V →ₗ[ℂ] V'}
    (hL : ∀ v, (fun z => L z v) ∈ regularMaps R V') {f : Z → V} (hf : f ∈ regularMaps R V) :
    (fun z => L z (f z)) ∈ regularMaps R V' := by
  refine regularMaps_induction (P := fun f => (fun z => L z (f z)) ∈ regularMaps R V') hf
    (fun a ha v => ?_) fun f g hf hg => by simpa [Pi.add_def] using add_mem hf hg
  simpa using smul_mem_regularMaps ha (hL v)

/-- The last variable is a coordinate. -/
theorem isTranslation_snd (R : Subalgebra ℂ (Z → ℂ)) :
    IsTranslation (prodRing R polyRing) Prod.snd fun p t => (p.1, p.2 + t) where
  mem := snd_mem_prodRing id_mem_polyRing
  zero p := Prod.ext rfl (add_zero p.2)
  add _ _ := rfl
  affine := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin ⟨fst_mem_prodRing hb, 0, fun p t => by simp⟩
    · induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        obtain rfl := hx
        exact Algebra.subset_adjoin ⟨snd_mem_prodRing id_mem_polyRing, 1, fun p t => by simp⟩
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy

/-- A regular curve that the parameter kills starts at zero. -/
theorem eq_zero_of_smul_eq_zero {f : ℂ → V} (hf : f ∈ regularMaps polyRing V)
    (h : ∀ t, t • f t = 0) : f 0 = 0 :=
  congrFun ((isTranslation_snd (⊤ : Subalgebra ℂ (Unit → ℂ))).eq_zero_of_smul_eq_zero
    (f := fun p => f p.2) (comp_mem_regularMaps Prod.snd (fun _ => snd_mem_prodRing) hf)
      fun p => h p.2) ((), 0)

/-- Regular functions of translated points. -/
theorem IsTranslation.comp_mem {Y : Type*} {T : Subalgebra ℂ (Y → ℂ)} (h : IsTranslation R c k)
    {f : Y → Z} (hf : ∀ a ∈ R, (fun y => a (f y)) ∈ T) {x : Y → ℂ} (hx : x ∈ T) {b : Z → ℂ}
    (hb : b ∈ R) : (fun y => b (k (f y) (x y))) ∈ T := by
  replace hb := h.affine hb
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨hb, a, ha⟩ := hb
    simp only [ha]
    exact add_mem (hf b hb) (mul_mem hx (Subalgebra.algebraMap_mem _ a))
  | algebraMap a => exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end Division

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- A coordinate and its translations, which the torus multiplies by a weight. -/
structure IsWeightedTranslation (S : BorelSpace G R₀ n ℓ) (c : S.Point → ℂ)
    (k : S.Point → ℂ → S.Point) (χ : StrongGroup G n ℓ → ℂˣ) : Prop where
  isTranslation : IsTranslation S.ring c k
  coordinate_smul : ∀ s z, c (strongIncl G n ℓ s • z) = χ s * c z
  translate_smul : ∀ s z t, k (strongIncl G n ℓ s • z) (χ s * t) = strongIncl G n ℓ s • k z t

/-- If the potential grows along the translations by multiples of a function, then operators
contract the differential to this function. -/
theorem IsWeightedTranslation.exists_homotopy {c : S.Point → ℂ} {k : S.Point → ℂ → S.Point}
    {χ : StrongGroup G n ℓ → ℂˣ} (h : IsWeightedTranslation S c k χ) {e : S.Point → ℂ}
    (hF : ∀ z t, F (k z t) = F z + t * e z) (P : MixedFactorization S F) :
    ∃ L : S.Point → Module.End ℂ P.carrier,
      (∀ v, (fun z => L z v) ∈ regularMaps S.ring P.carrier) ∧
      (∀ z v, P.sign (L z v) = -L z (P.sign v)) ∧
      (∀ s z v, L (strongIncl G n ℓ s • z) (P.rep (strongIncl G n ℓ s) v) =
        ((s.2.2.2 * (χ s)⁻¹ : ℂˣ) : ℂ) • P.rep (strongIncl G n ℓ s) (L z v)) ∧
      ∀ z v, P.diff ∅ z (L z v) + L z (P.diff ∅ z v) = e z • v := by
  have hk := h.isTranslation
  have hD : ∀ v, (fun p : S.Point × ℂ => P.diff ∅ (k p.1 p.2) v) ∈
      regularMaps (prodRing S.ring polyRing) P.carrier := fun v =>
    comp_mem_regularMaps (fun p : S.Point × ℂ => k p.1 p.2) (fun _ => IsTranslation.comp_mem hk
      (fun _ => fst_mem_prodRing) (snd_mem_prodRing id_mem_polyRing))
      (P.homogeneous.regular ∅ v)
  obtain ⟨Q, hQ, e₀⟩ := exists_operator_eq_smul (isTranslation_snd S.ring)
    (N := fun p => P.diff ∅ (k p.1 p.2) - P.diff ∅ p.1) (fun v => sub_mem (hD v)
      (comp_mem_regularMaps Prod.fst (fun _ => fst_mem_prodRing) (P.homogeneous.regular ∅ v)))
    fun p hp => by rw [hp, hk.zero, sub_self]
  have hQ' : ∀ z v, (fun t => Q (z, t) v) ∈ regularMaps polyRing P.carrier := fun z v =>
    section_vec_mem_regularMaps (hQ v) z
  have hD' : ∀ z v, (fun t => P.diff ∅ (k z t) v) ∈ regularMaps polyRing P.carrier := fun z v =>
    section_vec_mem_regularMaps (hD v) z
  have e₁ : ∀ z t v, t • Q (z, t) v = P.diff ∅ (k z t) v - P.diff ∅ z v := fun z t v =>
    (e₀ (z, t) v).symm
  refine ⟨fun z => Q (z, 0), fun v => linearMap_comp_mem_regularMaps (LinearMap.proj (0 : ℂ) :
    (ℂ → P.carrier) →ₗ[ℂ] P.carrier) (curry_vec_mem_regularMaps (hQ v)), fun z v => ?_,
    fun s z v => ?_, fun z v => ?_⟩
  · refine eq_neg_of_add_eq_zero_left (eq_zero_of_smul_eq_zero
      (f := fun t => P.sign (Q (z, t) v) + Q (z, t) (P.sign v))
      (add_mem (linearMap_comp_mem_regularMaps _ (hQ' z v)) (hQ' z _)) fun t => ?_)
    rw [smul_add, ← map_smul, e₁, e₁, map_sub, sign_diff_empty, sign_diff_empty]
    abel
  · let g := strongIncl G n ℓ s
    have hP : ∀ z v, P.diff ∅ (g • z) (P.rep g v) = (s.2.2.2 : ℂ) • P.rep g (P.diff ∅ z v) :=
      fun z v => by simpa using P.homogeneous.equivariant s ∅ z v
    have hr : ∀ a ∈ polyRing, (fun t => a (χ s * t)) ∈ polyRing := fun a ha => by
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain rfl := hx
        exact polyRing.smul_mem id_mem_polyRing (χ s : ℂ)
      | algebraMap c => exact polyRing.algebraMap_mem c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have e₂ : (χ s : ℂ) • Q (g • z, χ s * 0) (P.rep g v) -
        (s.2.2.2 : ℂ) • P.rep g (Q (z, 0) v) = 0 := eq_zero_of_smul_eq_zero
      (f := fun t => (χ s : ℂ) • Q (g • z, χ s * t) (P.rep g v) -
        (s.2.2.2 : ℂ) • P.rep g (Q (z, t) v)) (sub_mem (Submodule.smul_mem _ _
          (comp_mem_regularMaps _ hr (hQ' (g • z) (P.rep g v)))) (Submodule.smul_mem _ _
            (linearMap_comp_mem_regularMaps _ (hQ' z v)))) fun t => by
      rw [smul_sub, smul_smul, mul_comm t, e₁, h.translate_smul, hP, hP, smul_comm t,
        ← map_smul _ t, e₁, map_sub, smul_sub, sub_self]
    rw [mul_zero, sub_eq_zero] at e₂
    refine smul_right_injective _ (Units.ne_zero (χ s)) (e₂.trans ?_)
    show _ = (χ s : ℂ) • ((s.2.2.2 * (χ s)⁻¹ : ℂˣ) : ℂ) • P.rep g (Q (z, 0) v)
    rw [Units.val_mul, smul_smul, mul_left_comm, Units.mul_inv, mul_one]
  · refine sub_eq_zero.1 (Eq.trans ?_ (eq_zero_of_smul_eq_zero
      (f := fun t => P.diff ∅ (k z t) (Q (z, t) v) + Q (z, t) (P.diff ∅ z v) - e z • v)
      (sub_mem (add_mem (operator_mem_regularMaps (hD' z) (hQ' z v)) (hQ' z _))
        (const_mem_regularMaps _)) fun t => ?_))
    · rw [hk.zero]
    · have h₁ : P.diff ∅ (k z t) (P.diff ∅ (k z t) v) = F (k z t) • v :=
        diff_diff_empty P (const_mem_regularMaps v) _
      have h₂ : P.diff ∅ z (P.diff ∅ z v) = F z • v := diff_diff_empty P (const_mem_regularMaps v) z
      rw [smul_sub, smul_add, ← map_smul, e₁, e₁, map_sub, h₁, h₂, hF]
      module

/-- A contraction of the differential on the zeros of a coordinate extends, if the potential grows
by multiples of this coordinate along the translations of another one. -/
theorem IsWeightedTranslation.exists_extension {c c' : S.Point → ℂ} {k k' : S.Point → ℂ → S.Point}
    {χ χ' : StrongGroup G n ℓ → ℂˣ} (h : IsWeightedTranslation S c k χ)
    (h' : IsWeightedTranslation S c' k' χ') (hF : ∀ z t, F (k' z t) = F z + t * c z)
    (hχ : ∀ s, χ s * χ' s = s.2.2.2 ^ 2) {P : MixedFactorization S F}
    {τ : S.Point → S.Point} (hτ : ∀ a ∈ S.ring, (fun z => a (τ z)) ∈ S.ring)
    (hτs : ∀ s z, τ (strongIncl G n ℓ s • z) = strongIncl G n ℓ s • τ z) (hτc : ∀ z, c (τ z) = c z)
    {K : S.Point → Module.End ℂ P.carrier} (hK : IsPointwise P (-1) K)
    (hc : ∀ z, c z = 0 → P.diff ∅ (τ z) * K z + K z * P.diff ∅ (τ z) = 1) :
    ∃ K', IsPointwise P (-1) K' ∧ ∀ z, P.diff ∅ (τ z) * K' z + K' z * P.diff ∅ (τ z) = 1 := by
  have hD : IsPointwise P 1 fun z => P.diff ∅ (τ z) :=
    ⟨fun v => comp_mem_regularMaps τ hτ (P.homogeneous.regular ∅ v),
      fun z => IsPointwise.diff.parity (τ z), fun s z v => by
        rw [hτs]
        exact IsPointwise.diff.equivariant s (τ z) v⟩
  have hN := IsPointwise.one.sub ((hD.mul hK).add (hK.mul hD))
  obtain ⟨M, hM, e⟩ := exists_operator_eq_smul h.isTranslation hN.regular fun z hz =>
    sub_eq_zero.2 (hc z hz).symm
  obtain ⟨L, hL, hLσ, hLs, eL⟩ := h'.exists_homotopy hF P
  have hu : ∀ {f g : S.Point → P.carrier}, f ∈ regularMaps S.ring P.carrier →
      g ∈ regularMaps S.ring P.carrier → (∀ z, c z • f z = c z • g z) → ∀ z, f z = g z :=
    fun hf hg h' => congrFun (sub_eq_zero.1 (h.isTranslation.eq_zero_of_smul_eq_zero
      (sub_mem hf hg) fun z => (smul_sub _ _ _).trans (sub_eq_zero.2 (h' z))))
  have hMσ : ∀ v z, P.sign (M z v) = M z (P.sign v) := fun v =>
    hu (linearMap_comp_mem_regularMaps P.sign (hM v)) (hM _) fun z => by
      have h := hN.parity z v
      rwa [zpow_zero, one_smul, e, e, map_smul] at h
  have hMs : ∀ s v z, (χ s : ℂ) • M (strongIncl G n ℓ s • z) (P.rep (strongIncl G n ℓ s) v) =
      P.rep (strongIncl G n ℓ s) (M z v) := fun s v =>
    hu (Submodule.smul_mem _ _ (comp_mem_regularMaps _ (fun a ha =>
      section_mem_of_mem_prodRing (S.regular_smul a ha) _) (hM _)))
        (linearMap_comp_mem_regularMaps _ (hM v)) fun z => by
      have h' := hN.equivariant s z v
      rwa [zpow_zero, one_smul, e, e, h.coordinate_smul, mul_comm, mul_smul, map_smul] at h'
  have hMD : ∀ v z, P.diff ∅ (τ z) (M z v) = M z (P.diff ∅ (τ z) v) := fun v =>
    hu (operator_mem_regularMaps hD.regular (hM v)) (operator_mem_regularMaps hM (hD.regular v))
      fun z => by
      have hF : ∀ w, P.diff ∅ (τ z) (P.diff ∅ (τ z) w) = F (τ z) • w := fun w =>
        diff_diff_empty P (const_mem_regularMaps w) _
      rw [← map_smul, ← e, ← e]
      simp [hF]
      abel
  refine ⟨fun z => K z + L (τ z) * M z, ⟨fun v => add_mem (hK.regular v)
    (operator_mem_regularMaps (fun v => comp_mem_regularMaps τ hτ (hL v)) (hM v)), fun z v => ?_,
      fun s z v => ?_⟩, fun z => LinearMap.ext fun v => ?_⟩
  · have h := hK.parity z v
    rw [zpow_neg_one, inv_neg_one, neg_one_smul] at h ⊢
    simp [h, hLσ, hMσ, add_comm]
  · have hw : (χ s)⁻¹ * (s.2.2.2 * (χ' s)⁻¹) = s.2.2.2⁻¹ := by
      rw [mul_left_comm, ← _root_.mul_inv, hχ, pow_two, _root_.mul_inv, mul_inv_cancel_left]
    have hm : M (strongIncl G n ℓ s • z) (P.rep (strongIncl G n ℓ s) v) =
        (((χ s)⁻¹ : ℂˣ) : ℂ) • P.rep (strongIncl G n ℓ s) (M z v) := by
      rw [← hMs, smul_smul, Units.inv_mul, one_smul]
    rw [LinearMap.add_apply, Module.End.mul_apply, hK.equivariant, hm, map_smul, hτs, hLs,
      smul_smul, ← Units.val_mul, hw, LinearMap.add_apply, map_add, smul_add, zpow_neg_one,
      Units.val_inv_eq_inv_val, Module.End.mul_apply]
  · have h₁ := e z v
    have h₂ := eL (τ z) (M z v)
    rw [hτc, ← h₁, hMD] at h₂
    have h₃ : v - (P.diff ∅ (τ z) (K z v) + K z (P.diff ∅ (τ z) v)) =
      P.diff ∅ (τ z) (L (τ z) (M z v)) + L (τ z) (M z (P.diff ∅ (τ z) v)) := h₂.symm
    show P.diff ∅ (τ z) (K z v + L (τ z) (M z v)) +
      (K z (P.diff ∅ (τ z) v) + L (τ z) (M z (P.diff ∅ (τ z) v))) = v
    rw [map_add, add_add_add_comm, ← h₃, add_sub_cancel]

/-! ### Families of coordinates -/

section Family

variable {ι : Type*} {c : ι → S.Point → ℂ} {k : ι → S.Point → ℂ → S.Point}
  {χ : ι → StrongGroup G n ℓ → ℂˣ}

/-- The point where given coordinates are put to zero, one after the other. -/
def dropPoint (c : ι → S.Point → ℂ) (k : ι → S.Point → ℂ → S.Point) (l : List ι) (z : S.Point) :
    S.Point :=
  l.foldr (fun i z => k i z (-c i z)) z

/-- A function that keeps its value when any one of the given coordinates is put to zero keeps it
when all of them are. -/
theorem apply_dropPoint {α : Type*} {φ : S.Point → α} {l : List ι}
    (h : ∀ i ∈ l, ∀ z, φ (k i z (-c i z)) = φ z) (z : S.Point) : φ (dropPoint c k l z) = φ z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (h i List.mem_cons_self _).trans (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- After the given coordinates are put to zero, each of them vanishes, if the translations of one
leave the others alone. -/
theorem coordinate_dropPoint (h : ∀ i, IsWeightedTranslation S (c i) (k i) (χ i))
    (hc : ∀ i j, i ≠ j → ∀ z t, c i (k j z t) = c i z) {l : List ι} {i : ι} (hi : i ∈ l)
    (z : S.Point) : c i (dropPoint c k l z) = 0 := by
  classical
  induction l with
  | nil => exact absurd hi List.not_mem_nil
  | cons j l ih =>
    by_cases hij : i = j
    · subst hij
      exact ((h i).isTranslation.add _ _).trans (add_neg_cancel _)
    · exact (hc i j hij _ _).trans (ih ((List.mem_cons.1 hi).resolve_left hij))

/-- A regular function is still regular after the given coordinates are put to zero. -/
theorem comp_dropPoint_mem (h : ∀ i, IsWeightedTranslation S (c i) (k i) (χ i)) (l : List ι)
    {a : S.Point → ℂ} (ha : a ∈ S.ring) : (fun z => a (dropPoint c k l z)) ∈ S.ring := by
  induction l generalizing a with
  | nil => exact ha
  | cons i l ih =>
    exact ih (IsTranslation.comp_mem (h i).isTranslation (fun _ ha => ha)
      (neg_mem (h i).isTranslation.mem) ha)

/-- Putting the given coordinates to zero commutes with the action of `G × T^ℓ × T_sc`. -/
theorem dropPoint_smul (h : ∀ i, IsWeightedTranslation S (c i) (k i) (χ i)) (l : List ι)
    (s : StrongGroup G n ℓ) (z : S.Point) :
    dropPoint c k l (strongIncl G n ℓ s • z) = strongIncl G n ℓ s • dropPoint c k l z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    show k i (dropPoint c k l _) (-c i (dropPoint c k l _)) = _
    rw [ih, (h i).coordinate_smul, ← mul_neg, (h i).translate_smul]
    rfl

/-- A contraction of the differential at the points where given coordinates vanish extends. -/
theorem exists_contraction_of_dropPoint (h : ∀ i, IsWeightedTranslation S (c i) (k i) (χ i))
    {conj : ι → ι} (hF : ∀ i z t, F (k (conj i) z t) = F z + t * c i z)
    (hχ : ∀ i s, χ i s * χ (conj i) s = s.2.2.2 ^ 2)
    (hc : ∀ i j, i ≠ j → ∀ z t, c i (k j z t) = c i z) {P : MixedFactorization S F}
    {l : List ι} (hl : l.Nodup) {K : S.Point → Module.End ℂ P.carrier} (hK : IsPointwise P (-1) K)
    (e : ∀ z, P.diff ∅ (dropPoint c k l z) * K z + K z * P.diff ∅ (dropPoint c k l z) = 1) :
    ∃ K', IsPointwise P (-1) K' ∧ ∀ z, contracted P K' z = 0 := by
  induction l generalizing K with
  | nil => exact ⟨K, hK, fun z => sub_eq_zero.2 (e z).symm⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    have hd : ∀ z, c i (dropPoint c k l z) = c i z :=
      apply_dropPoint fun j hj z => hc i j (fun e => hi (e ▸ hj)) z _
    obtain ⟨K', hK', e'⟩ := (h i).exists_extension (h (conj i)) (hF i) (hχ i)
      (τ := dropPoint c k l) (fun _ => comp_dropPoint_mem h l) (dropPoint_smul h l) hd hK
      fun z hz => by
        have e₀ : dropPoint c k (i :: l) z = dropPoint c k l z := by
          show k i (dropPoint c k l z) (-c i (dropPoint c k l z)) = _
          rw [hd, hz, neg_zero, (h i).isTranslation.zero]
        rw [← e₀]
        exact e z
    exact ih hl hK' e'

end Family

end FurtherNotions.OblomkovRozansky

end
