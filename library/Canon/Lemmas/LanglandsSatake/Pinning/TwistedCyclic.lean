import Canon.Lemmas.LanglandsStatement.Semipurity.CyclicExt

/-!
# The cyclic presentation of a logarithmic extension

Over a ring `D` with a differential frame let `E` be an extension of the trivial connection by
itself in which a lift `e` of the generator is killed by the lifts `∂ₗ`, `l ≠ i`, while
`∂ᵢ e` is the generator of the subobject times `s / u`, for a unit `u` killed by the `∂ₗ`, `l ≠ i`,
and a unit `s` killed by all. Then `1 ↦ e` presents `E` by the regular family consisting of the
`∂ₗ`, `l ≠ i`, and `∂ᵢ u ∂ᵢ`. So if the first `c` of the lifts act regularly on `L` with
quotient `K`, the extensions of `E` by `L` in degree `c` are solutions in `K` of
`∂ₗ z = 0`, `∂ᵢ (u ∂ᵢ z) = 0`; when these form a line, composition with the class of the extension
is injective in degree `c`.

## Main results

* `LanglandsSatake.isRegularFamily_twisted`: the regular presentation.
* `LanglandsSatake.exists_injective_ext_twisted`: the extensions in degree `c`.
* `LanglandsSatake.extClass_comp_injective_of_line`: the consequence for the class of an extension.
-/

universe w t v u

open CategoryTheory Limits Abelian CochainComplex Semipurity

open scoped ModuleCat

noncomputable section

namespace LanglandsSatake

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- The lifts of a frame with the one in the `i`th direction replaced by `∂ᵢ u ∂ᵢ`. -/
def twistedOp (i : Fin n) (u : R) (l : Fin n) : D :=
  if l = i then Φ.op i * Φ.coeff u * Φ.op i else Φ.op l

theorem twistedOp_self (i : Fin n) (u : R) :
    twistedOp Φ i u i = Φ.op i * Φ.coeff u * Φ.op i :=
  if_pos rfl

theorem twistedOp_of_ne {i l : Fin n} (u : R) (h : l ≠ i) : twistedOp Φ i u l = Φ.op l :=
  if_neg h

/-- A lift commutes with the functions it kills. -/
theorem commute_op_coeff {l : Fin n} {r : R} (h : Φ.der l r = 0) :
    Commute (Φ.op l) (Φ.coeff r) := by
  rw [Commute, SemiconjBy, Φ.op_coeff, h, map_zero, add_zero]

variable {i : Fin n} {u : R}

theorem commute_op_coeff_inv {l : Fin n} {r : Rˣ} (h : Φ.der l (r : R) = 0) :
    Commute (Φ.op l) (Φ.coeff ↑r⁻¹) :=
  (show Commute (Φ.op l) ↑(Units.map (Φ.coeff : R →* D) r) from
    commute_op_coeff Φ h).units_inv_right

theorem commute_op_twisted (hu : ∀ l, l ≠ i → Φ.der l u = 0) {l : Fin n} (hl : l ≠ i) :
    Commute (Φ.op l) (twistedOp Φ i u i) := by
  rw [twistedOp_self]
  exact ((Φ.op_commute l i).mul_right (commute_op_coeff Φ (hu l hl))).mul_right (Φ.op_commute l i)

theorem twistedOp_commute (hu : ∀ l, l ≠ i → Φ.der l u = 0) (a b : Fin n) :
    Commute (twistedOp Φ i u a) (twistedOp Φ i u b) := by
  by_cases ha : a = i <;> by_cases hb : b = i
  · subst ha hb
    exact Commute.refl _
  · subst ha
    rw [twistedOp_of_ne Φ u hb]
    exact (commute_op_twisted Φ hu hb).symm
  · subst hb
    rw [twistedOp_of_ne Φ u ha]
    exact commute_op_twisted Φ hu ha
  · rw [twistedOp_of_ne Φ u ha, twistedOp_of_ne Φ u hb]
    exact Φ.op_commute a b

/-- Right multiplication by an element commuting with generators preserves a left ideal. -/
theorem mul_mem_span_of_commute {G : Set D} {q x : D} (hq : ∀ a ∈ G, Commute a q)
    (hx : x ∈ Submodule.span D G) : x * q ∈ Submodule.span D G := by
  induction hx using Submodule.span_induction with
  | mem a ha => rw [(hq a ha).eq]; exact Submodule.smul_mem _ q (Submodule.subset_span ha)
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ r ha

theorem span_op_image (T : Set (Fin n)) :
    Submodule.span D (Φ.op '' T) = ⨆ j : T, LinearMap.range (rightMul Φ j.1).hom := by
  rw [Set.image_eq_range, Submodule.span_range_eq_iSup]
  exact iSup_congr fun j => (LinearMap.range_toSpanSingleton _).symm

/-- A lift is regular modulo the others. -/
theorem mem_span_of_mul_op_mem {T : Set (Fin n)} {l : Fin n} (hl : l ∉ T) {x : D}
    (h : x * Φ.op l ∈ Submodule.span D (Φ.op '' T)) : x ∈ Submodule.span D (Φ.op '' T) := by
  obtain ⟨p, rfl⟩ := Φ.nf.surjective x
  rw [span_op_image] at h ⊢
  rw [← Φ.nf_mul_X, mem_iSup_range_rightMul Φ (Subtype.val : T → Fin n),
    MvPolynomial.mem_ideal_span_X_image] at h
  rw [mem_iSup_range_rightMul Φ (Subtype.val : T → Fin n), MvPolynomial.mem_ideal_span_X_image]
  intro α hα
  obtain ⟨j, hj, hij⟩ := h (α + Finsupp.single l 1) (by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X]
    exact MvPolynomial.mem_support_iff.1 hα)
  refine ⟨j, hj, ?_⟩
  obtain ⟨j, rfl⟩ := hj
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (by rintro h; exact hl (h ▸ j.2)),
    add_zero] at hij

theorem span_twistedOp_image_of_notMem {S : Set (Fin n)} (hS : i ∉ S) :
    Submodule.span D (twistedOp Φ i u '' S) = Submodule.span D (Φ.op '' S) :=
  congrArg _ (Set.image_congr fun _ hl => twistedOp_of_ne Φ u fun h => hS (h ▸ hl))

theorem span_twistedOp_image_insert {S : Set (Fin n)} (hS : i ∉ S) :
    Submodule.span D (twistedOp Φ i u '' insert i S) =
      Submodule.span D (insert (twistedOp Φ i u i) (Φ.op '' S)) := by
  rw [Set.image_insert_eq, Submodule.span_insert, Submodule.span_insert,
    span_twistedOp_image_of_notMem Φ hS]

variable (v : Rˣ) (hv : ∀ l, l ≠ i → Φ.der l (v : R) = 0)

include hv in
theorem commute_op_coeff_unit {l : Fin n} (hl : l ≠ i) :
    Commute (Φ.op l) (Φ.coeff v) ∧ Commute (Φ.op l) (Φ.coeff ↑v⁻¹) :=
  ⟨commute_op_coeff Φ (hv l hl), commute_op_coeff_inv Φ (hv l hl)⟩

include hv in
/-- Each member of the twisted family is regular modulo any others. -/
theorem mem_span_of_mul_twistedOp_mem {T : Set (Fin n)} {l : Fin n} (hl : l ∉ T) {x : D}
    (h : x * twistedOp Φ i v l ∈ Submodule.span D (twistedOp Φ i v '' T)) :
    x ∈ Submodule.span D (twistedOp Φ i v '' T) := by
  have hcomm : ∀ {S : Set (Fin n)}, i ∉ S →
      ∀ a ∈ Φ.op '' S, Commute a (Φ.coeff v) ∧ Commute a (Φ.coeff ↑v⁻¹) := by
    rintro S hS _ ⟨j, hj, rfl⟩
    exact commute_op_coeff_unit Φ v hv fun h => hS (h ▸ hj)
  by_cases hi : i ∈ T
  · have hli : l ≠ i := fun h => hl (h ▸ hi)
    obtain ⟨S, hiS, rfl⟩ : ∃ S : Set (Fin n), i ∉ S ∧ insert i S = T :=
      ⟨T \ {i}, by simp, by simp [hi]⟩
    have hlS : l ∉ S := fun h => hl (Or.inr h)
    rw [twistedOp_of_ne Φ _ hli, span_twistedOp_image_insert Φ hiS, Submodule.mem_span_insert]
      at h
    rw [span_twistedOp_image_insert Φ hiS, Submodule.mem_span_insert]
    obtain ⟨c, z, hz, hxz⟩ := h
    rw [twistedOp_self, smul_eq_mul] at hxz
    have hx : x ∈ Submodule.span D (Φ.op '' insert i S) := by
      refine mem_span_of_mul_op_mem Φ hl ?_
      rw [Set.image_insert_eq, Submodule.mem_span_insert]
      exact ⟨c * (Φ.op i * Φ.coeff v), z, hz, hxz.trans (by rw [smul_eq_mul]; noncomm_ring)⟩
    rw [Set.image_insert_eq, Submodule.mem_span_insert] at hx
    obtain ⟨y, z', hz', rfl⟩ := hx
    rw [smul_eq_mul] at hxz ⊢
    have hy : y * Φ.op l - c * (Φ.op i * Φ.coeff v) ∈ Submodule.span D (Φ.op '' S) := by
      refine mem_span_of_mul_op_mem Φ hiS ?_
      have : (y * Φ.op l - c * (Φ.op i * Φ.coeff v)) * Φ.op i = z - z' * Φ.op l := by
        calc _ = y * (Φ.op l * Φ.op i) - c * (Φ.op i * Φ.coeff v * Φ.op i) := by noncomm_ring
          _ = y * (Φ.op i * Φ.op l) - c * (Φ.op i * Φ.coeff v * Φ.op i) := by
            rw [(Φ.op_commute l i).eq]
          _ = (y * Φ.op i + z') * Φ.op l - c * (Φ.op i * Φ.coeff v * Φ.op i) - z' * Φ.op l := by
            noncomm_ring
          _ = z - z' * Φ.op l := by rw [hxz]; noncomm_ring
      rw [this]
      exact sub_mem hz (mul_mem_span_of_commute (by
        rintro _ ⟨j, -, rfl⟩; exact Φ.op_commute j l) hz')
    have hy' : y * Φ.coeff ↑v⁻¹ ∈ Submodule.span D (Φ.op '' insert i S) := by
      refine mem_span_of_mul_op_mem Φ hl ?_
      rw [Set.image_insert_eq, Submodule.mem_span_insert]
      refine ⟨c, (y * Φ.op l - c * (Φ.op i * Φ.coeff v)) * Φ.coeff ↑v⁻¹,
        mul_mem_span_of_commute (fun a ha => (hcomm hiS a ha).2) hy, ?_⟩
      rw [sub_mul, mul_assoc y (Φ.op l), (commute_op_coeff_unit Φ v hv hli).2.eq, smul_eq_mul,
        mul_assoc c, mul_assoc (Φ.op i) (Φ.coeff v), ← map_mul, Units.mul_inv, map_one, mul_one,
        mul_assoc]
      abel
    rw [Set.image_insert_eq, Submodule.mem_span_insert] at hy'
    obtain ⟨c', z'', hz'', hyz⟩ := hy'
    refine ⟨c', z'' * (Φ.coeff v * Φ.op i) + z',
      add_mem (mul_mem_span_of_commute (fun a ha => (hcomm hiS a ha).1.mul_right ?_) hz'') hz',
      ?_⟩
    · obtain ⟨j, -, rfl⟩ := ha
      exact Φ.op_commute j i
    rw [smul_eq_mul] at hyz
    have hy'' : y = (c' * Φ.op i + z'') * Φ.coeff v := by
      rw [← hyz, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
    rw [twistedOp_self, hy'', smul_eq_mul]
    noncomm_ring
  · rw [span_twistedOp_image_of_notMem Φ hi] at h ⊢
    by_cases hli : l = i
    · subst hli
      rw [twistedOp_self, ← mul_assoc] at h
      have h' := mul_mem_span_of_commute (fun a ha => (hcomm hi a ha).2)
        (mem_span_of_mul_op_mem Φ hl h)
      rw [← mul_assoc, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] at h'
      exact mem_span_of_mul_op_mem Φ hl h'
    · rw [twistedOp_of_ne Φ _ hli] at h
      exact mem_span_of_mul_op_mem Φ hl h

variable {S : ShortComplex (ModuleCat.{u} D)} (hS : S.ShortExact) {ν₁ : S.X₁} {ν₃ : S.X₃}
  (hgen₁ : Function.Bijective fun r : R => Φ.coeff r • ν₁) (hop₁ : ∀ l, Φ.op l • ν₁ = 0)
  (hgen₃ : Function.Bijective fun r : R => Φ.coeff r • ν₃) (hop₃ : ∀ l, Φ.op l • ν₃ = 0)
  (s : Rˣ) (hs : ∀ l, Φ.der l (s : R) = 0) {e : S.X₂} (he : S.g e = ν₃)
  (he0 : ∀ l, l ≠ i → Φ.op l • e = 0)
  (hei : Φ.op i • e = Φ.coeff (s * ↑v⁻¹) • S.f ν₁)

include hv hS hgen₁ hop₁ hgen₃ hop₃ hs he he0 hei in
/-- The twisted lifts, in any order, present the extension by `1 ↦ e` and form a regular
family. -/
theorem isRegularFamily_twisted (σ : Equiv.Perm (Fin n)) :
    IsRegularFamily (fun l => LinearMap.toSpanSingleton D D (twistedOp Φ i v (σ l)))
      (toTrivial e).hom := by
  have hf : Function.Injective S.f := hS.moduleCat_injective_f
  have hexact : ∀ m, S.g m = 0 → ∃ a, S.f a = m := fun m hm =>
    (ShortComplex.moduleCat_exact_iff _).1 hS.exact m hm
  have hall : ∀ {N : ModuleCat.{u} D} {ν : N},
      Function.Bijective (fun r : R => Φ.coeff r • ν) → (∀ l, Φ.op l • ν = 0) →
      ∀ x : D, x • ν = 0 → ∃ c z, z ∈ Submodule.span D (Φ.op '' {i}ᶜ) ∧
        x = c * Φ.op i + z := fun {N ν} hg ho x hx => by
    have hx' : x ∈ Submodule.span D (Φ.op '' insert i {i}ᶜ) := by
      have := (isRegularFamily_rightMul Φ hg ho (Equiv.refl _)).2.1
      rw [show insert i ({i}ᶜ : Set (Fin n)) = Set.univ by ext j; simp [em],
        Set.image_univ, Submodule.span_range_eq_iSup]
      have h0 : x ∈ LinearMap.ker (toTrivial ν).hom := hx
      rw [this] at h0
      simp only [← LinearMap.range_toSpanSingleton]
      exact h0
    rw [Set.image_insert_eq, Submodule.mem_span_insert] at hx'
    exact hx'
  have hker0 : ∀ z ∈ Submodule.span D (Φ.op '' {i}ᶜ), z • e = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem a ha => obtain ⟨j, hj, rfl⟩ := ha; exact he0 j hj
    | zero => exact zero_smul _ _
    | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_eq_mul, mul_smul, ha, smul_zero]
  have hPi : twistedOp Φ i v i • e = 0 := by
    rw [twistedOp_self, mul_smul, mul_smul, hei, ← mul_smul (Φ.coeff v), ← map_mul,
      show (v : R) * (s * ↑v⁻¹) = s by rw [mul_left_comm, Units.mul_inv, mul_one],
      ← mul_smul, (commute_op_coeff Φ (hs i)).eq, mul_smul, ← map_smul, hop₁, map_zero,
      smul_zero]
  refine ⟨fun m => ?_, ?_, fun j x hx => ?_⟩
  · obtain ⟨r, hr⟩ := hgen₃.2 (S.g m)
    obtain ⟨a, ha⟩ := hexact (m - Φ.coeff r • e) (by
      rw [map_sub, map_smul, he, sub_eq_zero]
      exact hr.symm)
    obtain ⟨r', rfl⟩ := hgen₁.2 a
    refine ⟨Φ.coeff r + Φ.coeff (r' * ↑(s⁻¹ * v)) * Φ.op i, ?_⟩
    change (Φ.coeff r + Φ.coeff (r' * ↑(s⁻¹ * v)) * Φ.op i) • e = m
    rw [add_smul, mul_smul, hei, ← mul_smul, ← map_mul,
      show r' * ↑(s⁻¹ * v) * (s * ↑v⁻¹) = r' by
        rw [mul_assoc, ← Units.val_mul, ← Units.val_mul]; simp [mul_assoc, mul_comm, mul_left_comm],
      ← map_smul, ha, add_sub_cancel]
  · rw [show (⨆ l, LinearMap.range (LinearMap.toSpanSingleton D D (twistedOp Φ i v (σ l)))) =
        Submodule.span D (twistedOp Φ i v '' insert i {i}ᶜ) by
      rw [show insert i ({i}ᶜ : Set (Fin n)) = Set.univ by ext j; simp [em], Set.image_univ,
        Submodule.span_range_eq_iSup]
      simp only [LinearMap.range_toSpanSingleton]
      exact σ.iSup_comp (g := fun l => D ∙ twistedOp Φ i (v : R) l),
      span_twistedOp_image_insert Φ (by simp)]
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_insert]
    change x • e = 0 ↔ _
    constructor
    · intro hx
      obtain ⟨y, z, hz, rfl⟩ := hall hgen₃ hop₃ x (by rw [← he, ← map_smul, hx, map_zero])
      rw [add_smul, hker0 z hz, add_zero, mul_smul, hei, ← mul_smul, ← map_smul,
        ← map_zero S.f.hom] at hx
      obtain ⟨c, z', hz', hy⟩ := hall hgen₁ hop₁ _ (hf hx)
      refine ⟨c * Φ.coeff ↑s⁻¹, z' * Φ.coeff (v * ↑s⁻¹) * Φ.op i + z, add_mem
        (mul_mem_span_of_commute ?_ (mul_mem_span_of_commute ?_ hz')) hz, ?_⟩
      · rintro _ ⟨j, -, rfl⟩
        exact Φ.op_commute j i
      · rintro _ ⟨j, hj, rfl⟩
        rw [map_mul]
        exact (commute_op_coeff_unit Φ v hv hj).1.mul_right (commute_op_coeff_inv Φ (hs j))
      have hy' : y = (c * Φ.op i + z') * Φ.coeff (v * ↑s⁻¹) := by
        rw [← hy, mul_assoc, ← map_mul, show (s : R) * ↑v⁻¹ * (v * ↑s⁻¹) = 1 by
          rw [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv], map_one, mul_one]
      have hcs : Φ.op i * Φ.coeff (v * ↑s⁻¹) = Φ.coeff ↑s⁻¹ * (Φ.op i * Φ.coeff v) := by
        rw [mul_comm (v : R), map_mul, ← mul_assoc, ← mul_assoc,
          (commute_op_coeff_inv Φ (hs i)).eq]
      rw [twistedOp_self, smul_eq_mul, hy', add_mul, add_mul, mul_assoc c (Φ.op i), hcs]
      noncomm_ring
    · rintro ⟨c, z, hz, rfl⟩
      rw [add_smul, hker0 z hz, smul_eq_mul, mul_smul, hPi, smul_zero, add_zero]
  · have hP : (⨆ l : {l // l < j},
        LinearMap.range (LinearMap.toSpanSingleton D D (twistedOp Φ i v (σ l.1)))) =
        Submodule.span D (twistedOp Φ i v '' (σ '' Set.Iio j)) := by
      rw [Set.image_image, Set.image_eq_range, Submodule.span_range_eq_iSup]
      simp only [LinearMap.range_toSpanSingleton]
      rfl
    rw [hP] at hx ⊢
    refine mem_span_of_mul_twistedOp_mem Φ v hv ?_ hx
    rintro ⟨l, hl, h⟩
    exact (σ.injective h ▸ hl : j < j).false

variable {k : Type t} [Field k] [Algebra k D] [HasExt.{w} (ModuleCat.{u} D)]

include hv hS hgen₁ hop₁ hgen₃ hop₃ hs he he0 hei in
/-- If the first `c` lifts act regularly on `L` with quotient `K`, the others acting on `K` as
`δ` and multiplication by the unit as `μ`, the extensions of the twisted connection by `L` in
degree `c` embed into the solutions of `δₗ z = 0`, `δᵢ μ δᵢ z = 0`. -/
theorem exists_injective_ext_twisted (σ : Equiv.Perm (Fin n)) {c : ℕ} (hc : c ≤ n)
    (hi : c ≤ σ.symm i) (L : ModuleCat.{u} D) {K : Type w} [AddCommGroup K] [Module k K]
    (b : L →ₗ[k] K) (d : Fin c → Module.End k L)
    (hd : ∀ p (ℓ : L), d p ℓ = Φ.op (σ (Fin.castLE hc p)) • ℓ) (hsurj : Function.Surjective b)
    (hker : LinearMap.ker b = ⨆ p, LinearMap.range (d p))
    (hreg : ∀ (j : Fin c) ℓ, d j ℓ ∈ (⨆ p : {p // p < j}, LinearMap.range (d p.1)) →
      ℓ ∈ ⨆ p : {p // p < j}, LinearMap.range (d p.1))
    (δ : Fin n → Module.End k K) (μ : Module.End k K)
    (hδ : ∀ l, c ≤ σ.symm l → ∀ ℓ : L, b (Φ.op l • ℓ) = δ l (b ℓ))
    (hμ : ∀ ℓ : L, b (Φ.coeff v • ℓ) = μ (b ℓ)) :
    ∃ τ : Ext.{w} S.X₂ L c →ₗ[k] K, Function.Injective τ ∧
      ∀ γ, (∀ l, l ≠ i → c ≤ σ.symm l → δ l (τ γ) = 0) ∧ δ i (μ (δ i (τ γ))) = 0 := by
  obtain ⟨-, τ, hτ, hτr⟩ := ext_cyclicQuotient (k := k) (fun l => twistedOp Φ i v (σ l))
    (fun a a' => twistedOp_commute Φ hv _ _) (toTrivial e)
    (isRegularFamily_twisted Φ v hv hS hgen₁ hop₁ hgen₃ hop₃ s hs he he0 hei σ) hc L b d
    (fun p ℓ => by
      rw [hd, twistedOp_of_ne]
      rintro rfl
      simp at hi
      omega)
    hsurj hker hreg
  refine ⟨τ, hτ, fun γ => ?_⟩
  obtain ⟨ℓ, hℓ, h⟩ := (hτr _).1 ⟨γ, rfl⟩
  rw [← hℓ]
  constructor
  · intro l hl hcl
    simpa [twistedOp_of_ne Φ _ hl, hδ l hcl] using h (σ.symm l) hcl
  · have := h (σ.symm i) hi
    simp only [Equiv.apply_symm_apply, twistedOp_self, mul_smul] at this
    rwa [hδ i hi, hμ, hδ i hi] at this

omit [Algebra k D] in
/-- If the extensions of the middle term in degree `c` embed into a line, those of the first
vanish in degree `c - 1` and the last has a nonzero one in degree `c`, then composition with the
class of the extension is injective on the extensions of the first in degree `c`. -/
theorem extClass_comp_injective_of_line {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
    [HasExt.{w} C] {S : ShortComplex C} (hS : S.ShortExact) {L : C} {c : ℕ}
    (hvan : ∀ p, p + 1 = c → Subsingleton (Ext.{w} S.X₁ L p)) {K : Type*} [AddCommGroup K]
    [Module k K] (τ : Ext.{w} S.X₂ L c →ₗ[k] K) (hτ : Function.Injective τ) {z : K}
    (hline : ∀ γ, τ γ ∈ k ∙ z) {β : Ext.{w} S.X₃ L c} (hβ : β ≠ 0) :
    Function.Injective fun α : Ext.{w} S.X₁ L c => hS.extClass.comp α (add_comm 1 c) := by
  have hg : (Ext.mk₀ S.g).comp β (zero_add c) ≠ 0 := fun h => hβ <| by
    cases c with
    | zero =>
      have := hS.epi_g
      exact Ext.precomp_mk₀_injective_of_epi L S.g (by simpa using h)
    | succ c =>
      obtain ⟨α, rfl⟩ := Ext.contravariant_sequence_exact₃ hS L β h (add_comm 1 c)
      have := hvan c rfl
      rw [Subsingleton.elim α 0, Ext.comp_zero]
  refine fun α α' h => sub_eq_zero.1 ?_
  have h' : hS.extClass.comp (α - α') (add_comm 1 c) = 0 := by
    refine (add_eq_right (b := hS.extClass.comp α' (add_comm 1 c))).1 ?_
    rw [← Ext.comp_add, sub_add_cancel]
    exact h
  obtain ⟨γ, hγ⟩ := Ext.contravariant_sequence_exact₁ hS L _ (add_comm 1 c) h'
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hline γ)
  obtain ⟨a₀, ha₀⟩ := Submodule.mem_span_singleton.1
    (hline ((Ext.mk₀ S.g).comp β (zero_add c)))
  have h0 : a₀ ≠ 0 := by
    rintro rfl
    exact hg (hτ (by rw [← ha₀, zero_smul, map_zero]))
  have hγ' : γ = (a / a₀) • (Ext.mk₀ S.g).comp β (zero_add c) :=
    hτ (by rw [map_smul, ← ha, ← ha₀, smul_smul, div_mul_cancel₀ _ h0])
  rw [← hγ, hγ', Ext.comp_smul, Ext.mk₀_comp_mk₀_assoc, S.zero, Ext.mk₀_zero, Ext.zero_comp,
    smul_zero]

end LanglandsSatake
