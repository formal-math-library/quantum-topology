/-
Weights of objects of a module category with an action of a finite group.
-/
import Canon.Lemmas.FurtherProofs.StrongFrobenius.ProjectiveDegree
import Canon.Lemmas.FurtherProofs.StrongFrobenius.WeightRules
import Canon.Lemmas.Semisimple.TraceTrick
import Canon.Lemmas.TensorCat.FusionMultiplicity

/-!
# Weights of objects of a module category with an action of a finite group

Let `m` be an object of a semisimple module category over a fusion category `C`, and let a finite
group `H` act on `m` through objects `X h` of `C`, by isomorphisms `X h ⊙ m ≅ m` that are compatible
with products `X g ⊗ X h ⟶ X (g * h)`.  The group acts on the endomorphisms of `m` (`conj`), and we
assume that it fixes only the multiples of the identity.

Let `P` be a simple constituent of `m`.  The stabiliser of `P` acts projectively on the morphisms
from `P` to `m` (`lift`), and by Schur's relations for this representation the weights `w` of `m`
and `P` satisfy `t² * w(m) = |H|² * w(P)` for an algebraic integer `t`
(`exists_isIntegral_sq_mul_moduleWeight`).
-/

namespace FurtherProofs.StrongFrobenius

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Module TensorCat
  CategoryTheory.Semisimple

universe w v₁ u₁ v₂ u₂ x

section Conj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {H : Type x} {X : H → C} {m : M} (a : ∀ h, X h ⊙ₗ m ≅ m)

/-- An endomorphism `s` of `m`, carried along the isomorphism `X h ⊙ m ≅ m`. -/
def conj (h : H) (s : m ⟶ m) : m ⟶ m :=
  (a h).inv ≫ X h ⊴ₗ s ≫ (a h).hom

/-- The rule `conj g (conj h s) = conj (g * h) s`, for isomorphisms `X h ⊙ m ≅ m` that are
compatible with products `X g ⊗ X h ⟶ X (g * h)`. -/
theorem conj_conj [Mul H] {μ : ∀ g h, X g ⊗ X h ⟶ X (g * h)}
    (ha : ∀ g h, (αₗ (X g) (X h) m).inv ≫ μ g h ⊵ₗ m ≫ (a (g * h)).hom =
      X g ⊴ₗ (a h).hom ≫ (a g).hom) (g h : H) (s : m ⟶ m) :
    conj a g (conj a h s) = conj a (g * h) s := by
  have h1 : X g ⊴ₗ X h ⊴ₗ s ≫ X g ⊴ₗ (a h).hom ≫ (a g).hom =
      (X g ⊴ₗ (a h).hom ≫ (a g).hom) ≫ conj a (g * h) s := by
    rw [← ha, conj]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← action_exchange_assoc, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc]
  rw [← cancel_epi (X g ⊴ₗ (a h).hom ≫ (a g).hom), ← h1]
  simp only [conj, Category.assoc, Iso.hom_inv_id_assoc, actionHomRight_comp,
    actionHomRight_hom_inv_assoc]

/-- A morphism `v : P ⟶ m`, carried along a morphism `θ : P ⟶ X h ⊙ P` and the isomorphism
`X h ⊙ m ≅ m`. -/
def lift {P : M} {h : H} (θ : P ⟶ X h ⊙ₗ P) (v : P ⟶ m) : P ⟶ m :=
  θ ≫ X h ⊴ₗ v ≫ (a h).hom

/-- Carrying a morphism along `θ'` and then along `θ` is carrying it along the product of `θ`
and `θ'`. -/
theorem lift_lift [Mul H] {μ : ∀ g h, X g ⊗ X h ⟶ X (g * h)}
    (ha : ∀ g h, (αₗ (X g) (X h) m).inv ≫ μ g h ⊵ₗ m ≫ (a (g * h)).hom =
      X g ⊴ₗ (a h).hom ≫ (a g).hom) {P : M} {g h : H} (θ : P ⟶ X g ⊙ₗ P) (θ' : P ⟶ X h ⊙ₗ P)
    (v : P ⟶ m) : lift a θ (lift a θ' v) =
      lift a (θ ≫ X g ⊴ₗ θ' ≫ (αₗ (X g) (X h) P).inv ≫ μ g h ⊵ₗ P) v := by
  simp only [lift, actionHomRight_comp, Category.assoc]
  rw [← ha, ← action_exchange_assoc, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc]

end Conj

section Linear

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] {H : Type x} {X : H → C} {m : M}
  (a : ∀ h, X h ⊙ₗ m ≅ m)

/-- The trace of `v ↦ v ≫ conj h (f ≫ w)` on the morphisms from `Q` to `m`, for morphisms
`f : m ⟶ P` and `w : P ⟶ m` with `w ≫ f = c • 𝟙`: it is `c * dim Hom(Q, X h ⊙ P)`. -/
theorem trace_conj_comp (Q : M) {P : M} (h : H) (f : m ⟶ P) (w : P ⟶ m) {c : k}
    (hc : w ≫ f = c • 𝟙 P) [FiniteDimensional k (Q ⟶ m)] [FiniteDimensional k (Q ⟶ X h ⊙ₗ P)] :
    LinearMap.trace k (Q ⟶ m) (Linear.rightComp k Q (conj a h (f ≫ w))) =
      c * (finrank k (Q ⟶ X h ⊙ₗ P) : k) := by
  have h1 : Linear.rightComp k Q (conj a h (f ≫ w)) =
      Linear.rightComp k Q (X h ⊴ₗ w ≫ (a h).hom) ∘ₗ
        Linear.rightComp k Q ((a h).inv ≫ X h ⊴ₗ f) := by
    ext v
    simp [conj]
  have h2 : Linear.rightComp k Q ((a h).inv ≫ X h ⊴ₗ f) ∘ₗ
      Linear.rightComp k Q (X h ⊴ₗ w ≫ (a h).hom) = c • LinearMap.id := by
    ext v
    have h3 : X h ⊴ₗ w ≫ X h ⊴ₗ f = c • 𝟙 (X h ⊙ₗ P) := by
      rw [← actionHomRight_comp, hc, ActionLinear.actionHomRight_smul, actionHomRight_id]
    simp [h3]
  rw [h1, LinearMap.trace_comp_comm', h2, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- If only multiples of the identity of `m` are fixed by all `conj h`, the sum of the `conj h s`
over the group is a multiple of the identity. -/
theorem exists_sum_conj_eq_smul [Group H] [Fintype H] {μ : ∀ g h, X g ⊗ X h ⟶ X (g * h)}
    (ha : ∀ g h, (αₗ (X g) (X h) m).inv ≫ μ g h ⊵ₗ m ≫ (a (g * h)).hom =
      X g ⊴ₗ (a h).hom ≫ (a g).hom)
    (hm : ∀ s : m ⟶ m, (∀ h, conj a h s = s) → ∃ c : k, s = c • 𝟙 m) (s : m ⟶ m) :
    ∃ c : k, ∑ h, conj a h s = c • 𝟙 m := by
  refine hm _ fun g => ?_
  let F : (m ⟶ m) →+ (m ⟶ m) := AddMonoidHom.mk' (conj a g) fun s t => by
    rw [conj, ActionLinear.actionHomRight_add (k := k), Preadditive.add_comp, Preadditive.comp_add]
    rfl
  refine (map_sum F _ Finset.univ).trans ?_
  change ∑ h, conj a g (conj a h s) = _
  simp_rw [conj_conj a ha]
  exact Equiv.sum_comp (Equiv.mulLeft g) fun h => conj a h s

end Linear

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsLocallyFinite k M]
  [IsSemisimple M]

include k in
omit [IsFusion k C] in
/-- An invertible object takes simple objects of a semisimple module category to simple objects. -/
theorem simple_action_of_isInvertible {Y : C} (hY : IsInvertible Y) (P : M) [Simple P] :
    Simple (Y ⊙ₗ P) := by
  obtain ⟨Y', p, hε, -⟩ := hY
  have := fun X Y : M => IsLocallyFinite.finite_hom (k := k) X Y
  let _ := IsLocallyFinite.toAbelian k M
  refine simple_of_finrank_end_eq_one k _ ?_
  rw [finrank_hom_action_right k Y Y' (Y ⊙ₗ P) P]
  let e : Y' ⊙ₗ Y ⊙ₗ P ≅ P :=
    (αₗ Y' Y P).symm ≪≫ (actionRight C P).mapIso (asIso (ε_ Y Y')) ≪≫ λₗ P
  rw [(Linear.homCongr k e (Iso.refl P)).finrank_eq, finrank_endomorphism_simple_eq_one k P]

variable [CharZero k] {H : Type x} [Group H] [Fintype H] {X : H → C}
  {μ : ∀ g h, X g ⊗ X h ⟶ X (g * h)} {m : M} {a : ∀ h, X h ⊙ₗ m ≅ m}

include μ in
omit [IsFusion k C] in
/-- Let a finite group `H` act on an object `m` through invertible objects `X h`, such that only the
multiples of the identity of `m` are fixed by `H`, and let `P` be a simple constituent of `m`.  Then
`∑ h, dim Hom(Q, X h ⊙ P) = τ * dim Hom(Q, m)` for all `Q`, for some algebraic integer `τ`. -/
theorem exists_isIntegral_finrank_mul (ha : ∀ g h, (αₗ (X g) (X h) m).inv ≫ μ g h ⊵ₗ m ≫
      (a (g * h)).hom = X g ⊴ₗ (a h).hom ≫ (a g).hom)
    (hm : ∀ s : m ⟶ m, (∀ h, conj a h s = s) → ∃ c : k, s = c • 𝟙 m)
    (hX : ∀ h, IsInvertible (X h)) {i : SimpleClass M} (hi : finrank k (i.out ⟶ m) ≠ 0) :
    ∃ τ : k, _root_.IsIntegral ℤ τ ∧ ∀ Q : M,
      ((∑ h, finrank k (Q ⟶ X h ⊙ₗ i.out) : ℕ) : k) = τ * finrank k (Q ⟶ m) := by
  classical
  have := fun X Y : M => IsLocallyFinite.finite_hom (k := k) X Y
  let _ := IsLocallyFinite.toAbelian k M
  have hs : ∀ (j : SimpleClass M) (f : j.out ⟶ j.out), ∃ c : k, f = c • 𝟙 j.out := fun j =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k j.out inferInstance
  obtain ⟨D⟩ := nonempty_decomposition_out k m
  let b : Basis {j : Fin D.n // D.idx j = i} k (i.out ⟶ m) := Basis.ofEquivFun
    (D.inclEquiv SimpleClass.homOrthogonal_out hs SimpleClass.id_out_ne_zero i).symm
  have hb : ∀ t (w : i.out ⟶ m), w ≫ D.proj i t = b.coord t w • 𝟙 i.out := fun t w =>
    D.comp_proj_eq_smul SimpleClass.homOrthogonal_out hs SimpleClass.id_out_ne_zero i t w
  choose c hc using fun t (w : i.out ⟶ m) =>
    exists_sum_conj_eq_smul k a ha hm (D.proj i t ≫ w)
  have hN : ∀ (Q : M) t w, b.coord t w * ((∑ h, finrank k (Q ⟶ X h ⊙ₗ i.out) : ℕ) : k) =
      c t w * finrank k (Q ⟶ m) := fun Q t w => by
    have h1 : Linear.rightComp k Q (∑ h, conj a h (D.proj i t ≫ w)) =
        ∑ h, Linear.rightComp k Q (conj a h (D.proj i t ≫ w)) := by
      ext v
      simp [Preadditive.comp_sum, LinearMap.sum_apply]
    have h2 : Linear.rightComp k Q (c t w • 𝟙 m) = c t w • LinearMap.id := by
      ext v
      simp
    rw [hc, h2] at h1
    have h3 := congrArg (LinearMap.trace k (Q ⟶ m)) h1
    rw [map_smul, LinearMap.trace_id, map_sum, Finset.sum_congr rfl fun h _ =>
      trace_conj_comp k a Q h (D.proj i t) w (hb t w), ← Finset.mul_sum] at h3
    push_cast
    exact h3.symm
  -- the factor `τ`
  have he : (finrank k (i.out ⟶ m) : k) ≠ 0 := Nat.cast_ne_zero.2 hi
  let τ : k := ((∑ h, finrank k (i.out ⟶ X h ⊙ₗ i.out) : ℕ) : k) / finrank k (i.out ⟶ m)
  have hτ : ∀ t w, c t w = τ * b.coord t w := fun t w => by
    rw [div_mul_eq_mul_div, mul_comm, hN, mul_div_assoc, div_self he, mul_one]
  have : Nonempty {j : Fin D.n // D.idx j = i} := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    exact hi (by rw [finrank_eq_card_basis b, Fintype.card_eq_zero])
  obtain ⟨t₀⟩ := this
  have hQ : ∀ Q : M, ((∑ h, finrank k (Q ⟶ X h ⊙ₗ i.out) : ℕ) : k) = τ * finrank k (Q ⟶ m) :=
    fun Q => by
    have h := hN Q t₀ (b t₀)
    rwa [hτ, b.coord_apply, b.repr_self, Finsupp.single_eq_same, one_mul, mul_one] at h
  refine ⟨τ, ?_, hQ⟩
  -- the stabiliser of the simple object
  have hsimple : ∀ h, Simple (X h ⊙ₗ i.out) := fun h => simple_action_of_isInvertible k (hX h) _
  have hiso : ∀ {h} {f : i.out ⟶ X h ⊙ₗ i.out}, f ≠ 0 → IsIso f := fun {h} {f} hf => by
    have := hsimple h
    exact isIso_of_hom_simple hf
  have hinj : ∀ {h} {f : i.out ⟶ X h ⊙ₗ i.out}, f ≠ 0 → ∀ {v : i.out ⟶ m}, v ≠ 0 →
      lift a f v ≠ 0 := fun {h} {f} hf {v} hv h0 => by
    have := hiso hf
    obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_retraction (exists_bicone_simple k m) hv
    have h1 : X h ⊴ₗ v = 0 := by
      rw [← cancel_mono (a h).hom, ← cancel_epi f, zero_comp, comp_zero]
      exact h0
    have := hsimple h
    refine id_nonzero (X h ⊙ₗ i.out) ?_
    rw [← actionHomRight_id, ← hr, actionHomRight_comp, h1, zero_comp]
  -- the stabiliser of the simple object is a subgroup
  obtain ⟨v₀, hv₀⟩ : ∃ v : i.out ⟶ m, v ≠ 0 := ⟨b t₀, b.ne_zero t₀⟩
  let S : Set H := {h | ∃ f : i.out ⟶ X h ⊙ₗ i.out, f ≠ 0}
  have hmul : ∀ {g h}, g ∈ S → h ∈ S → g * h ∈ S := by
    rintro g h ⟨f, hf⟩ ⟨f', hf'⟩
    refine ⟨f ≫ X g ⊴ₗ f' ≫ (αₗ (X g) (X h) i.out).inv ≫ μ g h ⊵ₗ i.out, fun h0 => ?_⟩
    refine hinj hf (hinj hf' hv₀) ?_
    rw [lift_lift a ha, h0, lift, zero_comp]
  have hpow : ∀ {g}, g ∈ S → ∀ n : ℕ, g ^ (n + 1) ∈ S := fun {g} hg n => by
    induction n with
    | zero => rwa [zero_add, pow_one]
    | succ n ih => rw [pow_succ]; exact hmul ih hg
  have hne : ∃ g, g ∈ S := by
    by_contra hcon
    have h0 : ∀ h, finrank k (i.out ⟶ X h ⊙ₗ i.out) = 0 := fun h => by
      have : Subsingleton (i.out ⟶ X h ⊙ₗ i.out) :=
        subsingleton_of_forall_eq 0 fun f => not_not.1 fun hf => hcon ⟨h, f, hf⟩
      exact finrank_zero_of_subsingleton
    have hτ0 : τ = 0 := by
      simp only [τ, h0, Finset.sum_const_zero, Nat.cast_zero, zero_div]
    have h1 := hQ (X 1 ⊙ₗ i.out)
    rw [hτ0, zero_mul, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at h1
    have := hsimple 1
    have h2 := h1 1 (Finset.mem_univ _)
    rw [finrank_endomorphism_simple_eq_one k (X 1 ⊙ₗ i.out)] at h2
    exact one_ne_zero h2
  let L : Subgroup H :=
    { carrier := S
      mul_mem' := hmul
      one_mem' := by
        obtain ⟨g, hg⟩ := hne
        have h := hpow hg (orderOf g - 1)
        rwa [Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one] at h
      inv_mem' := fun {g} hg => by
        have h := hpow hg (orderOf g - 1 + (orderOf g - 1))
        have h1 : g ^ (orderOf g - 1 + (orderOf g - 1) + 1) = g⁻¹ := by
          have h2 : orderOf g - 1 + (orderOf g - 1) + 1 + 1 = orderOf g * 2 := by
            have := orderOf_pos g
            omega
          rw [eq_inv_iff_mul_eq_one, ← pow_succ, h2, pow_mul, pow_orderOf_eq_one, one_pow]
        rwa [h1] at h }
  choose θ hθ using fun l : L => l.2
  have hθ' : ∀ l, IsIso (θ l) := fun l => hiso (hθ l)
  have hfac : ∀ (l : L) (f : i.out ⟶ X l ⊙ₗ i.out), ∃ c : k, f = c • θ l := fun l f => by
    obtain ⟨c, hc⟩ := hs i (f ≫ inv (θ l))
    exact ⟨c, by rw [← Category.id_comp (θ l), ← Linear.smul_comp, ← hc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]⟩
  -- the projective representation of the stabiliser on the morphisms to `m`
  let u : L → End k (i.out ⟶ m) := fun l =>
    { toFun := lift a (θ l)
      map_add' := fun v w => by
        rw [lift, ActionLinear.actionHomRight_add (k := k), Preadditive.add_comp,
          Preadditive.comp_add]
        rfl
      map_smul' := fun c v => by
        rw [lift, ActionLinear.actionHomRight_smul (k := k), Linear.smul_comp, Linear.comp_smul]
        rfl }
  have hu : ∀ l, Function.Injective (u l) := fun l =>
    (injective_iff_map_eq_zero _).2 fun v hv => not_not.1 fun hv0 => hinj (hθ l) hv0 hv
  let e : L → (i.out ⟶ m) ≃ₗ[k] (i.out ⟶ m) := fun l => LinearEquiv.ofInjectiveEndo (u l) (hu l)
  choose d hd using fun l l' : L =>
    hfac (l * l') (θ l ≫ X l ⊴ₗ θ l' ≫ (αₗ (X l) (X l') i.out).inv ≫ μ l l' ⊵ₗ i.out)
  have : Nontrivial (i.out ⟶ m) := ⟨v₀, 0, hv₀⟩
  refine isIntegral_of_schur (L := L) (u := u) (u' := fun l => (e l).symm) (c := d) (b := b)
    (fun l => ?_) (fun l l' => ?_) fun t v w => ?_
  · exact LinearMap.ext fun v => (e l).apply_symm_apply v
  · refine LinearMap.ext fun v => (lift_lift a ha (θ l) (θ l') v).trans ?_
    rw [hd, lift, Linear.smul_comp]
    rfl
  · rw [← hτ, ← Category.comp_id v, ← Linear.comp_smul, ← hc, Preadditive.comp_sum]
    refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun h hh => ?_) fun l => ?_
    · have h1 : v ≫ (a h).inv ≫ X h ⊴ₗ D.proj i t = 0 := not_not.1 fun hf =>
        hh ⟨⟨h, _, hf⟩, rfl⟩
      rw [conj, actionHomRight_comp, Category.assoc, ← Category.assoc (a h).inv,
        ← Category.assoc v, h1, zero_comp]
    · obtain ⟨v', rfl⟩ : ∃ v', e l v' = v := (e l).surjective v
      rw [Category.comp_id, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      change _ = (θ l ≫ X l ⊴ₗ v' ≫ (a l).hom) ≫ conj a l (D.proj i t ≫ w)
      have h1 : X l ⊴ₗ v' ≫ X l ⊴ₗ D.proj i t = b.coord t v' • 𝟙 (X l ⊙ₗ i.out) := by
        rw [← actionHomRight_comp, hb, ActionLinear.actionHomRight_smul, actionHomRight_id]
      rw [conj, actionHomRight_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (X l ⊴ₗ v'), h1, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
      rfl

include k in
omit [Group H] [Fintype H] [CharZero k] [IsSemisimple M] in
/-- An object `Y` with `Y ⊙ m ≅ m` for a non-zero object `m` of a module category is invertible. -/
theorem isInvertible_of_action_iso {Y : C} (hm0 : ¬ IsZero m) (e : Y ⊙ₗ m ≅ m) :
    IsInvertible Y := by
  refine (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k Y).2 ?_
  have h := moduleWeight_action k Y m m
  rw [moduleWeight_eq_of_iso k C e (Iso.refl m)] at h
  exact (mul_eq_right₀ (moduleWeight_self_pos k hm0).ne').1 h.symm

include μ in
/-- Let a finite group `H` act on a non-zero object `m` of a semisimple module category through
objects `X h` of the fusion category, such that only the multiples of the identity of `m` are fixed
by `H`.  Then the weights of `m` and of a simple constituent `P` satisfy
`t² * w(m) = |H|² * w(P)` for some algebraic integer `t`. -/
theorem exists_isIntegral_sq_mul_moduleWeight [Finite (SimpleClass M)] (hm0 : ¬ IsZero m)
    (ha : ∀ g h, (αₗ (X g) (X h) m).inv ≫ μ g h ⊵ₗ m ≫ (a (g * h)).hom =
      X g ⊴ₗ (a h).hom ≫ (a g).hom)
    (hm : ∀ s : m ⟶ m, (∀ h, conj a h s = s) → ∃ c : k, s = c • 𝟙 m) :
    ∃ (P : M) (t : ℝ), Simple P ∧ _root_.IsIntegral ℤ t ∧
      t ^ 2 * moduleWeight k C m m = (Nat.card H : ℝ) ^ 2 * moduleWeight k C P P := by
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  have hsM := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := M)
  have hX : ∀ h, IsInvertible (X h) := fun h => isInvertible_of_action_iso k hm0 (a h)
  obtain ⟨i, hi⟩ := exists_finrank_out_ne_zero k hm0
  obtain ⟨τ, hτ, hN⟩ := exists_isIntegral_finrank_mul k ha hm hX hi
  -- the factor is a rational number
  let N : M → ℕ := fun Q => ∑ h, finrank k (Q ⟶ X h ⊙ₗ i.out)
  let q : ℚ := N i.out / finrank k (i.out ⟶ m)
  have he : (finrank k (i.out ⟶ m) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hi
  have hq : ((q : ℚ) : k) = τ := by
    have he' : (finrank k (i.out ⟶ m) : k) ≠ 0 := Nat.cast_ne_zero.2 hi
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hN, mul_div_cancel_right₀ _ he']
  have hqN : ∀ Q : M, (N Q : ℝ) = (q : ℝ) * finrank k (Q ⟶ m) := fun Q => by
    have h : (N Q : ℚ) = q * finrank k (Q ⟶ m) := by
      have h1 := hN Q
      rw [← hq] at h1
      exact_mod_cast h1
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) h
  have hq1 : _root_.IsIntegral ℤ q := by
    rw [← hq] at hτ
    exact (isIntegral_algebraMap_iff (algebraMap ℚ k).injective).1 hτ
  -- the weights
  have hw : ∀ n : M, (Nat.card H : ℝ) * moduleWeight k C i.out n = q * moduleWeight k C m n :=
    fun n => by
    have h1 : ∀ h, moduleWeight k C (X h ⊙ₗ i.out) n = moduleWeight k C i.out n := fun h => by
      rw [moduleWeight_action, (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).1 (hX h),
        one_mul]
    calc (Nat.card H : ℝ) * moduleWeight k C i.out n
        = ∑ h, moduleWeight k C (X h ⊙ₗ i.out) n := by
          rw [Finset.sum_congr rfl fun h _ => h1 h, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ = ∑ j : SimpleClass M, (N j.out : ℝ) * moduleWeight k C j.out n := by
          rw [Finset.sum_congr rfl fun h _ => moduleWeight_eq_sum k (X h ⊙ₗ i.out) n,
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun h _ => by rw [finrank_hom_symm_of_split k hsM]
      _ = q * moduleWeight k C m n := by
          rw [moduleWeight_eq_sum k m n, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [hqN, finrank_hom_symm_of_split k hsM j.out m, mul_assoc]
  refine ⟨i.out, q, inferInstance, ?_, ?_⟩
  · exact hq1.algebraMap
  · rw [sq, mul_assoc, ← hw m, moduleWeight_comm k i.out m, mul_left_comm, ← hw i.out, sq,
      mul_assoc]

end Fusion

end FurtherProofs.StrongFrobenius
