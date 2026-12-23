/-
The Casimir element on a highest weight vector.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.DualBasis
import Canon.Lemmas.FurtherProofs.AffineModules.Triangular

/-!
# The Casimir element on a highest weight vector

The Casimir element of a nondegenerate invariant form multiplies a vector of highest weight `λ` by
`(λ, λ + 2ρ)`, where `2ρ` is the sum of the positive roots.

## Main results

* `LieAlgebra.Basis.trace_upperPart`: the positive roots add up to `2` at each simple coroot.
* `LieAlgebra.Basis.exists_form_eq`: weights are pairings with elements of the Cartan subalgebra.
* `LieAlgebra.Basis.sum_apply_eq`: the Casimir element on a highest weight vector.
-/

noncomputable section

open Set LieSubalgebra LinearMap.BilinForm

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An operator on one side of the canonical element is its adjoint on the other side. -/
theorem LinearMap.BilinForm.sum_apply_dualBasis_of_adjoint {k V W κ : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Fintype κ] [DecidableEq κ]
    {Φ : LinearMap.BilinForm k V} (hn : Φ.Nondegenerate) (hs : Φ.IsSymm) (b : Module.Basis κ k V)
    {P Q : V →ₗ[k] V} (h : ∀ x y, Φ (P x) y = Φ x (Q y)) (B : V →ₗ[k] V →ₗ[k] W) :
    ∑ a, B (P (b a)) (Φ.dualBasis hn b a) = ∑ a, B (b a) (Q (Φ.dualBasis hn b a)) := by
  set b' := Φ.dualBasis hn b
  have h1 (a : κ) : B (P (b a)) (b' a) = ∑ c, Φ (b' c) (P (b a)) • B (b c) (b' a) := by
    conv_lhs => rw [← sum_dualBasis_apply_smul hn b (P (b a)), map_sum, LinearMap.sum_apply]
    simp [b']
  have h2 (c : κ) : B (b c) (Q (b' c)) = ∑ a, Φ (b' c) (P (b a)) • B (b c) (b' a) := by
    conv_lhs => rw [← sum_apply_smul_dualBasis hn b (Q (b' c)), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, ← hs.eq, ← h, hs.eq]
  simp only [h1, h2]
  exact Finset.sum_comm

namespace LieAlgebra.Basis

variable {ι k g : Type*} [Fintype ι] [Field k] [CharZero k] [LieRing g] [LieAlgebra k g]
  {H : LieSubalgebra k g} (c : Basis ι H)

omit [CharZero k] in
/-- The bracket of a lowering generator with the raising part. -/
theorem f_lie_mem (i : ι) {x : g} (hx : x ∈ c.upper) : ⁅c.f i, x⁆ ∈ H.toSubmodule ⊔ c.upper := by
  have lie {h x : g} (hh : h ∈ H.toSubmodule ⊔ c.upper) (hx : x ∈ c.upper) : ⁅h, x⁆ ∈ c.upper := by
    obtain ⟨h, hh', y, hy, rfl⟩ := Submodule.mem_sup.1 hh
    rw [add_lie]
    exact add_mem (c.borelUpper.lie_mem (x := ⟨h, hh'⟩) hx) (LieSubalgebra.lie_mem _ hy hx)
  induction hx using lieSpan_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine Submodule.mem_sup_left ?_
    rw [← lie_skew]
    refine neg_mem ?_
    by_cases hij : j = i
    · rw [hij, (c.sl2 i).lie_e_f]
      exact (c.h' i).2
    · rw [c.lie_e_f_ne j i hij]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
  | smul a x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ _ hx
  | lie x y hx' hy' hx hy =>
    rw [leibniz_lie, ← lie_skew x, ← sub_eq_add_neg]
    exact Submodule.mem_sup_right (sub_mem (lie hx hy') (lie hy hx'))

variable {Φ : LinearMap.BilinForm k g} (hΦ : Φ.lieInvariant g) (hs : Φ.IsSymm)
  (hn : Φ.Nondegenerate)

/-- The projection on the raising part commutes with the Cartan subalgebra. -/
theorem upperPart_lie {h : g} (hh : h ∈ H) (x : g) :
    c.upperPart hΦ hs hn ⁅h, x⁆ = ⁅h, c.upperPart hΦ hs hn x⁆ := by
  have hp : c.upperPart hΦ hs hn x ∈ c.upper := Submodule.projection_apply_mem _ _
  have hx : x - c.upperPart hΦ hs hn x ∈ H.toSubmodule ⊔ c.lower :=
    Submodule.sub_projection_mem _ _
  obtain ⟨h', hh', y, hy, e⟩ := Submodule.mem_sup.1 hx
  have h1 : ⁅h, c.upperPart hΦ hs hn x⁆ ∈ c.upper := c.borelUpper.lie_mem (x := ⟨h, hh⟩) hp
  have h2 : ⁅h, h' + y⁆ ∈ H.toSubmodule ⊔ c.lower := by
    rw [lie_add]
    exact Submodule.add_mem_sup (H.lie_mem hh hh') (c.borelLower.lie_mem (x := ⟨h, hh⟩) hy)
  nth_rw 1 [← sub_add_cancel x (c.upperPart hΦ hs hn x), ← e, lie_add, map_add, upperPart,
    Submodule.projection_apply_of_mem_right _ h2, zero_add]
  exact Submodule.projection_apply_of_mem_left _ h1

variable [FiniteDimensional k g]

/-- The positive roots add up to `2` at the simple coroots. -/
theorem trace_upperPart (i : ι) :
    LinearMap.trace k g (LieAlgebra.ad k g (c.h i) ∘ₗ c.upperPart hΦ hs hn) = 2 := by
  set p := c.upperPart hΦ hs hn
  have hp (x : g) : p x ∈ c.upper := Submodule.projection_apply_mem _ _
  have hx (x : g) : x - p x ∈ H.toSubmodule ⊔ c.lower := Submodule.sub_projection_mem _ _
  have hF (x : g) : (LieAlgebra.ad k g (c.f i) * p - p * LieAlgebra.ad k g (c.f i)) x ∈
      H.toSubmodule := by
    obtain ⟨h, hh, y, hy, e⟩ := Submodule.mem_sup.1 (c.f_lie_mem i (hp x))
    obtain ⟨h', hh', z, hz, e'⟩ := Submodule.mem_sup.1 (hx x)
    have hf : c.f i ∈ lieSpan k g (range c.f) := subset_lieSpan (mem_range_self i)
    have hz' : ⁅c.f i, x - p x⁆ ∈ c.lower := by
      rw [← e', lie_add, ← lie_skew]
      exact add_mem (neg_mem (c.borelLower.lie_mem (x := ⟨h', hh'⟩) hf))
        (LieSubalgebra.lie_mem _ hf hz)
    have hy' : p ⁅c.f i, x⁆ = y := by
      have h0 : ⁅c.f i, x⁆ = y + (h + ⁅c.f i, x - p x⁆) := by
        rw [lie_sub, ← e]
        abel
      rw [h0, map_add]
      exact (congrArg₂ _ (Submodule.projection_apply_of_mem_left _ hy)
        (Submodule.projection_apply_of_mem_right _ (Submodule.add_mem_sup hh hz'))).trans
        (add_zero y)
    have h1 : (LieAlgebra.ad k g (c.f i) * p - p * LieAlgebra.ad k g (c.f i)) x = h := by
      change ⁅c.f i, p x⁆ - p ⁅c.f i, x⁆ = h
      rw [hy', ← e, add_sub_cancel_right]
    rwa [h1]
  have h1 : LieAlgebra.ad k g (c.e i) *
      (LieAlgebra.ad k g (c.f i) * p - p * LieAlgebra.ad k g (c.f i)) =
      (-(c.baseSupp i ∘ₗ LinearMap.codRestrict H.toSubmodule _ hF)).smulRight (c.e i) := by
    ext x
    change ⁅c.e i, _⁆ = -(c.baseSupp i ⟨_, hF x⟩) • c.e i
    rw [neg_smul, c.baseSupp_apply_smul_e, ← lie_skew]
    rfl
  have h2 : LieAlgebra.ad k g (c.h i) = LieAlgebra.ad k g (c.e i) * LieAlgebra.ad k g (c.f i) -
      LieAlgebra.ad k g (c.f i) * LieAlgebra.ad k g (c.e i) := by
    rw [← (c.sl2 i).lie_e_f, LieHom.map_lie, Ring.lie_def]
  change LinearMap.trace k g (LieAlgebra.ad k g (c.h i) * p) = 2
  rw [h2, sub_mul, map_sub, mul_assoc, mul_assoc,
    LinearMap.trace_mul_comm k (LieAlgebra.ad k g (c.f i)), mul_assoc, ← map_sub, ← mul_sub, h1,
    LinearMap.trace_smulRight]
  have h3 : (LieAlgebra.ad k g (c.f i) * p - p * LieAlgebra.ad k g (c.f i)) (c.e i) = -c.h i := by
    have he : p (c.e i) = c.e i :=
      Submodule.projection_apply_of_mem_left _ (subset_lieSpan (mem_range_self i))
    have hh : p (c.h i) = 0 := Submodule.projection_apply_of_mem_right _
      (Submodule.mem_sup_left (c.h' i).2)
    change ⁅c.f i, p (c.e i)⁆ - p ⁅c.f i, c.e i⁆ = -c.h i
    rw [he, ← lie_skew, (c.sl2 i).lie_e_f, map_neg, hh, neg_zero, sub_zero]
  have h4 : (LinearMap.codRestrict H.toSubmodule _ hF) (c.e i) = -c.h' i := Subtype.ext h3
  rw [LinearMap.neg_apply, LinearMap.comp_apply, h4, map_neg, neg_neg, c.baseSupp_apply_h']
  have := IsAddTorsionFree.of_isTorsionFree k g
  rw [c.A_diag_eq_two, Int.cast_ofNat]

include hΦ hs hn in
/-- Every weight is the pairing with an element of the Cartan subalgebra. -/
theorem exists_form_eq (w : ι → k) : ∃ ω ∈ H, ∀ i, Φ ω (c.h i) = w i := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend ((Module.Basis.span c.linInd).constr k w)
  obtain ⟨h, hh, y, hy, z, hz, e⟩ := c.exists_add_add ((Φ.toDual hn).symm l)
  refine ⟨h, hh, fun i => ?_⟩
  have hi : c.h i ∈ H.toSubmodule := (c.h' i).2
  have h1 : Φ ((Φ.toDual hn).symm l) (c.h i) = w i := by
    rw [apply_toDual_symm_apply]
    refine (LinearMap.congr_fun hl ⟨c.h i, Submodule.subset_span (mem_range_self i)⟩).trans ?_
    rw [← (Module.Basis.span c.linInd).constr_basis k w i]
    exact congrArg _ (Module.Basis.span_apply c.linInd i).symm
  rw [← h1, ← e, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    c.form_eq_zero hΦ hz (Submodule.mem_sup_left hi), ← hs.eq _ y,
    c.form_eq_zero' hΦ hs (Submodule.mem_sup_left hi) hy, add_zero, add_zero]

include c in
/-- An element that commutes with the Cartan subalgebra lies in it. -/
theorem mem_cartan {t : g} (ht : ∀ h ∈ H, ⁅h, t⁆ = 0) : t ∈ H := by
  have := c.isCartanSubalgebra
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
    LieSubalgebra.mem_normalizer_iff]
  intro h hh
  rw [← lie_skew, ht h hh, neg_zero]
  exact H.zero_mem

omit [CharZero k] [FiniteDimensional k g] in
/-- The raising part kills a vector that the raising generators kill. -/
theorem apply_upper {V : Type*} [AddCommGroup V] [Module k V] (R : g →ₗ⁅k⁆ Module.End k V) {v : V}
    (he : ∀ i, R (c.e i) v = 0) {x : g} (hx : x ∈ c.upper) : R x v = 0 := by
  induction hx using lieSpan_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact he i
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul a y _ hy => simp [hy]
  | lie y z _ _ hy hz => simp [Ring.lie_def, hy, hz]

omit [CharZero k] [FiniteDimensional k g] in
/-- Linear maps that agree at the simple coroots agree on the Cartan subalgebra. -/
theorem eq_of_mem_cartan {W : Type*} [AddCommGroup W] [Module k W] {F G : g →ₗ[k] W}
    (h : ∀ i, F (c.h i) = G (c.h i)) {x : g} (hx : x ∈ H) : F x = G x := by
  replace hx : x ∈ H.toSubmodule := hx
  rw [c.coe_cartan_eq_span] at hx
  exact LinearMap.eqOn_span (by rintro _ ⟨i, rfl⟩; exact h i) hx

/-- **The Casimir element on a highest weight vector.**  If the weight is the pairing with `ω`, the
Casimir element acts by `(ω, ω + t)`, where `t` pairs to `2` with the simple coroots. -/
theorem sum_apply_eq (hΦ : Φ.lieInvariant g) (hs : Φ.IsSymm) (hn : Φ.Nondegenerate) {κ : Type*}
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ k g) {V : Type*} [AddCommGroup V] [Module k V]
    (R : g →ₗ⁅k⁆ Module.End k V) {v : V} {t ω : g} (hω : ω ∈ H) (ht : ∀ i, Φ t (c.h i) = 2)
    (he : ∀ i, R (c.e i) v = 0) (hw : ∀ i, R (c.h i) v = Φ ω (c.h i) • v) :
    ∑ a, R (b a) (R (Φ.dualBasis hn b a) v) = Φ ω (ω + t) • v := by
  set b' := Φ.dualBasis hn b
  set p := c.upperPart hΦ hs hn with hp
  set q := c.symm.upperPart hΦ hs hn
  set s := ∑ a, ⁅p (b a), b' a⁆ with hs'
  have hsH : s ∈ H := c.mem_cartan fun h hh => by
    have h0 := sum_lie_apply_dualBasis hn hΦ b
      ((LieAlgebra.ad k g : g →ₗ[k] Module.End k g) ∘ₗ p : g →ₗ[k] g →ₗ[k] g) h
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib] at h0
    rw [hs', lie_sum, ← h0]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [leibniz_lie, ← c.upperPart_lie hΦ hs hn hh]
    rfl
  have hsh (i : ι) : Φ s (c.h i) = 2 := by
    rw [← c.trace_upperPart hΦ hs hn i, LinearMap.trace_eq_matrix_trace k b, Matrix.trace, hs',
      map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, repr_eq_dualBasis_apply hn, hΦ, ← lie_skew,
      map_neg, neg_neg]
    rfl
  let F : g →ₗ[k] V := LinearMap.applyₗ v ∘ₗ (R : g →ₗ[k] Module.End k V)
  have hR {x : g} (hx : x ∈ H) : R x v = Φ ω x • v :=
    c.eq_of_mem_cartan (F := F) (G := (Φ ω).smulRight v) hw hx
  have h1 (a : κ) : R (b a) (R (b' a) v) =
      R ⁅p (b a), b' a⁆ v + R (b a - p (b a)) (R (b' a) v) := by
    have h0 : R (p (b a)) v = 0 := c.apply_upper R he (Submodule.projection_apply_mem _ _)
    simp [Ring.lie_def, h0]
  have h2 := sum_apply_dualBasis_of_adjoint hn hs b (P := LinearMap.id - p) (Q := LinearMap.id - q)
    (fun x y => by
      rw [LinearMap.sub_apply, map_sub, LinearMap.sub_apply, hp, c.form_upperPart hΦ hs hn]
      exact (map_sub (Φ x) y _).symm)
    ((R : g →ₗ[k] V →ₗ[k] V).compl₂ F)
  have h3 (x : g) : R (x - q x) v = Φ x ω • v := by
    have hx : x - q x ∈ H.toSubmodule ⊔ c.upper := Submodule.sub_projection_mem _ _
    obtain ⟨h, hh, y, hy, e⟩ := Submodule.mem_sup.1 hx
    have hq' : q x ∈ c.lower := Submodule.projection_apply_mem _ _
    have hy' : Φ ω y = 0 := (hs.eq ω y).trans (c.form_eq_zero hΦ hy (Submodule.mem_sup_left hω))
    have hx' : Φ x ω = Φ ω h :=
      calc Φ x ω = Φ ω (x - q x) + Φ ω (q x) := by rw [← map_add, sub_add_cancel, hs.eq]
        _ = Φ ω h := by
          rw [← e, map_add, hy', add_zero, c.form_eq_zero' hΦ hs (Submodule.mem_sup_left hω) hq',
            add_zero]
    rw [← e, map_add, LinearMap.add_apply, c.apply_upper R he hy, add_zero, hR hh, hx']
  have h4 : ∑ a, R (b a - p (b a)) (R (b' a) v) = R ω v := by
    refine h2.trans ?_
    rw [← sum_dualBasis_apply_smul hn b ω, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (congrArg (R (b a)) (h3 (b' a))).trans ?_
    rw [map_smul, map_smul, LinearMap.smul_apply]
  have h5 : Φ ω s = Φ ω t := by
    rw [← hs.eq s, ← hs.eq t]
    exact c.eq_of_mem_cartan (F := Φ s) (G := Φ t) (fun i => (hsh i).trans (ht i).symm) hω
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, h4, hR hω, map_add, add_smul,
    add_comm, ← h5, ← hR hsH, hs', map_sum, LinearMap.sum_apply]

end LieAlgebra.Basis
