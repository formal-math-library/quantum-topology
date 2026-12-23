/-
Deformation retracts of modules with a differential.
-/
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis

/-!
# Deformation retracts of modules with a differential

Two modules with a differential that have a common deformation retract have the same homology.  This
file records what that says about the pairs of cycles that correspond, for the two modules and for
their duals.

## Main results

* `Published3.Khovanov.exists_homotopy`: a map from a finite graded free module to an acyclic one is
  homotopic to zero.
* `Published3.Khovanov.IsRetract.of_range`, `Published3.Khovanov.IsRetract.of_isCompl`: criteria for
  deformation retracts.
* `Published3.Khovanov.IsRetract.relatesHomology`,
  `Published3.Khovanov.IsRetract.relatesHomology_dual`: the cycles of two modules with a common
  deformation retract, and those of their duals.
* `Published3.Khovanov.RelatesHomology.bijective`: a map that sends each cycle to a corresponding
  one, up to boundaries, is bijective in homology.
-/

namespace Published3.Khovanov

variable {R A C C' M M' : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup C]
  [Module R C] [AddCommGroup C'] [Module R C'] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

section Homotopy

/-- Two linear maps agree on a vector if they agree on the basis vectors that it involves. -/
theorem apply_eq_of_forall_single {G : Type*} [Fintype G] [DecidableEq G]
    {f g : (G → R) →ₗ[R] M} {z : G → R}
    (h : ∀ x, z x ≠ 0 → f (Pi.single x 1) = g (Pi.single x 1)) : f z = g z := by
  have key : ∀ x, f (Pi.single x (z x)) = g (Pi.single x (z x)) := fun x => by
    by_cases hx : z x = 0
    · rw [hx, Pi.single_zero, map_zero, map_zero]
    · rw [← mul_one (z x), ← smul_eq_mul, Pi.single_smul, map_smul, map_smul, h x hx]
  rw [← Finset.univ_sum_single z, map_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => key x

/-- Let `d` be a differential on a free module with a finite basis that raises a grading of the
basis.  Then every map of complexes to an acyclic module is homotopic to zero. -/
theorem exists_homotopy {G : Type*} [Finite G] (deg : G → ℤ) {d : Module.End R (G → R)}
    (hd : ∀ z, d (d z) = 0)
    (hdeg : ∀ (n : ℤ) (z : G → R), (∀ x, z x ≠ 0 → n ≤ deg x) → ∀ x, d z x ≠ 0 → n + 1 ≤ deg x)
    {dM : Module.End R M} {B : Submodule R M} (hB : ∀ v ∈ B, dM v = 0 → ∃ w ∈ B, dM w = v)
    (q : (G → R) →ₗ[R] M) (hq : ∀ z, q (d z) = dM (q z)) (hqB : ∀ z, q z ∈ B) :
    ∃ h : (G → R) →ₗ[R] M, ∀ z, dM (h z) + h (d z) = q z := by
  classical
  cases nonempty_fintype G
  have key : ∀ (k : ℕ) (n : ℤ), (∀ x, deg x < n + k) → ∃ h : (G → R) →ₗ[R] M, (∀ z, h z ∈ B) ∧
      ∀ z, (∀ x, z x ≠ 0 → n ≤ deg x) → dM (h z) + h (d z) = q z := by
    intro k
    induction k with
    | zero =>
      intro n hn
      refine ⟨0, fun _ => B.zero_mem, fun z hz => ?_⟩
      obtain rfl : z = 0 := funext fun x => by
        by_contra hx
        exact absurd (hz x hx) (not_le.2 (by simpa using hn x))
      simp
    | succ k ih =>
      intro n hn
      obtain ⟨h, hh, hrel⟩ := ih (n + 1) fun x => by
        have := hn x
        omega
      have hw : ∀ x, ∃ w ∈ B, deg x = n →
          dM w = q (Pi.single x 1) - h (d (Pi.single x 1)) := by
        intro x
        by_cases hx : deg x = n
        · have hs : ∀ y, d (Pi.single x 1 : G → R) y ≠ 0 → n + 1 ≤ deg y :=
            hdeg n _ fun y hy => by
              by_cases hxy : y = x
              · rw [hxy, hx]
              · exact absurd (Pi.single_eq_of_ne hxy _) hy
          obtain ⟨w, hw, e⟩ := hB (q (Pi.single x 1) - h (d (Pi.single x 1)))
            (B.sub_mem (hqB _) (hh _)) (by
              have := hrel _ hs
              rw [hd, map_zero, add_zero] at this
              rw [map_sub, ← hq, this, sub_self])
          exact ⟨w, hw, fun _ => e⟩
        · exact ⟨0, B.zero_mem, fun h' => absurd h' hx⟩
      choose w hwB hw using hw
      let h' : (G → R) →ₗ[R] M :=
        (Pi.basisFun R G).constr R fun x => if deg x = n then w x else h (Pi.single x 1)
      have hs : ∀ x, h' (Pi.single x 1) = if deg x = n then w x else h (Pi.single x 1) :=
        fun x => by
          rw [← Pi.basisFun_apply]
          exact Module.Basis.constr_basis _ _ _ _
      have he : ∀ z, (∀ x, z x ≠ 0 → n + 1 ≤ deg x) → h' z = h z := fun z hz =>
        apply_eq_of_forall_single fun x hx => by
          rw [hs, if_neg]
          have := hz x hx
          omega
      refine ⟨h', fun z => ?_, fun z hz => ?_⟩
      · rw [← Finset.univ_sum_single z, map_sum]
        refine B.sum_mem fun x _ => ?_
        rw [← mul_one (z x), ← smul_eq_mul, Pi.single_smul, map_smul, hs]
        refine B.smul_mem _ ?_
        split_ifs
        · exact hwB x
        · exact hh _
      · refine apply_eq_of_forall_single (f := dM ∘ₗ h' + h' ∘ₗ d) fun x hx => ?_
        have hsx : ∀ y, (Pi.single x 1 : G → R) y ≠ 0 → deg x ≤ deg y := fun y hy => by
          by_cases hxy : y = x
          · rw [hxy]
          · exact absurd (Pi.single_eq_of_ne hxy _) hy
        have hdx := hdeg _ _ hsx
        have hx' := hz x hx
        show dM (h' (Pi.single x 1)) + h' (d (Pi.single x 1)) = q (Pi.single x 1)
        rw [he (d (Pi.single x 1)) fun y hy => by have := hdx y hy; omega, hs]
        split_ifs with hn
        · rw [hw x hn, sub_add_cancel]
        · exact hrel _ fun y hy => by have := hsx y hy; omega
  obtain ⟨n, hn⟩ := (Set.finite_range deg).bddBelow
  obtain ⟨m, hm⟩ := (Set.finite_range deg).bddAbove
  obtain ⟨h, -, hrel⟩ := key (m - n + 1).toNat n fun x => by
    have h1 := hm ⟨x, rfl⟩
    have h2 := hn ⟨x, rfl⟩
    omega
  exact ⟨h, fun z => hrel z fun x _ => hn ⟨x, rfl⟩⟩

end Homotopy

section Relation

variable {d : Module.End R C} {d' : Module.End R C'} {ρ : C → C' → Prop}

/-- The relation `ρ` between the elements of two modules with the differentials `d` and `d'`
**relates their homology**: every cycle of the one is, up to a boundary, related to a cycle of the
other, and of two related cycles both or none are boundaries. -/
structure RelatesHomology (d : Module.End R C) (d' : Module.End R C') (ρ : C → C' → Prop) :
    Prop where
  /-- Every class of the first module contains a cycle that is related to a cycle. -/
  left : ∀ z, d z = 0 → ∃ x w, ρ (z + d x) w ∧ d' w = 0
  /-- Every class of the second module contains a cycle to which a cycle is related. -/
  right : ∀ w, d' w = 0 → ∃ y z, ρ z (w + d' y) ∧ d z = 0
  /-- Of two related cycles both or none are boundaries. -/
  iff : ∀ z w, ρ z w → d z = 0 → d' w = 0 → ((∃ x, z = d x) ↔ ∃ y, w = d' y)

/-- The inverse relation. -/
theorem RelatesHomology.symm (h : RelatesHomology d d' ρ) :
    RelatesHomology d' d fun w z => ρ z w :=
  ⟨h.right, h.left, fun w z hρ hw hz => (h.iff z w hρ hz hw).symm⟩

/-- Relations that hold for the same elements relate the same classes. -/
theorem RelatesHomology.congr {ρ' : C → C' → Prop} (h : RelatesHomology d d' ρ)
    (hρ : ∀ z w, ρ' z w ↔ ρ z w) : RelatesHomology d d' ρ' := by
  rwa [show ρ' = ρ from funext₂ fun z w => propext (hρ z w)]

/-- A map of complexes that sends a cycle to the cycles related to it, up to boundaries, is
bijective in homology. -/
theorem RelatesHomology.bijective (h : RelatesHomology d d' ρ) (hd : ∀ z, d (d z) = 0)
    (hd' : ∀ w, d' (d' w) = 0) {f : C →ₗ[R] C'} (hf : ∀ z, d' (f z) = f (d z))
    (hρ : ∀ z w, ρ z w → d z = 0 → d' w = 0 → ∃ y, f z = w + d' y) :
    (∀ z, d z = 0 → (∃ y, f z = d' y) → ∃ x, z = d x) ∧
      ∀ w, d' w = 0 → ∃ z y, d z = 0 ∧ w = f z + d' y := by
  refine ⟨fun z hz ⟨y, hy⟩ => ?_, fun w hw => ?_⟩
  · obtain ⟨x, w, hzw, hw⟩ := h.left z hz
    have hzx : d (z + d x) = 0 := by rw [map_add, hz, hd, add_zero]
    obtain ⟨y', hy'⟩ := hρ _ _ hzw hzx hw
    obtain ⟨x', hx'⟩ := (h.iff _ _ hzw hzx hw).2 ⟨y + f x - y', by
      rw [map_sub, map_add, ← hy, hf, ← map_add, hy', add_sub_cancel_right]⟩
    exact ⟨x' - x, by rw [map_sub, ← hx', add_sub_cancel_right]⟩
  · obtain ⟨y, z, hzw, hz⟩ := h.right w hw
    obtain ⟨y', hy'⟩ := hρ _ _ hzw hz (by rw [map_add, hw, hd', add_zero])
    refine ⟨z, -(y + y'), hz, ?_⟩
    rw [hy', map_neg, map_add]
    abel

/-- Isomorphisms of complexes carry a relation of homology along. -/
theorem RelatesHomology.map (h : RelatesHomology d d' ρ) {dM : Module.End R M}
    {dM' : Module.End R M'} {e : C →ₗ[R] M} {e' : C' →ₗ[R] M'} (he : Function.Bijective e)
    (he' : Function.Bijective e') (hed : ∀ z, dM (e z) = e (d z))
    (hed' : ∀ w, dM' (e' w) = e' (d' w)) : RelatesHomology dM dM' (Relation.Map ρ e e') := by
  have h0 : ∀ z, dM (e z) = 0 → d z = 0 := fun z hz =>
    he.1 (by rw [← hed, hz, map_zero])
  have h0' : ∀ w, dM' (e' w) = 0 → d' w = 0 := fun w hw =>
    he'.1 (by rw [← hed', hw, map_zero])
  refine ⟨fun m hm => ?_, fun m hm => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := he.2 m
    obtain ⟨x, w, hzw, hw⟩ := h.left z (h0 z hm)
    exact ⟨e x, e' w, ⟨_, _, hzw, by rw [map_add, hed], rfl⟩, by rw [hed', hw, map_zero]⟩
  · obtain ⟨w, rfl⟩ := he'.2 m
    obtain ⟨y, z, hzw, hz⟩ := h.right w (h0' w hm)
    exact ⟨e' y, e z, ⟨_, _, hzw, rfl, by rw [map_add, hed']⟩, by rw [hed, hz, map_zero]⟩
  · rintro _ _ ⟨z, w, hzw, rfl, rfl⟩ hz hw
    have key := h.iff z w hzw (h0 z hz) (h0' w hw)
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨x, rfl⟩ := he.2 m
      obtain ⟨y, rfl⟩ := key.1 ⟨x, he.1 (by rw [hm, hed])⟩
      exact ⟨e' y, (hed' y).symm⟩
    · rintro ⟨m, hm⟩
      obtain ⟨y, rfl⟩ := he'.2 m
      obtain ⟨x, rfl⟩ := key.2 ⟨y, he'.1 (by rw [hm, hed'])⟩
      exact ⟨e x, (hed x).symm⟩

end Relation

section Retract

/-- The linear map `ι` from the module `A` with the differential `δ` to the module `C` with the
differential `d` is the inclusion of a **deformation retract**: it commutes with the differentials,
it has a left inverse that commutes with them, and the composite in the other order is homotopic to
the identity. -/
structure IsRetract (δ : Module.End R A) (d : Module.End R C) (ι : A →ₗ[R] C) : Prop where
  /-- The inclusion commutes with the differentials. -/
  comm : ∀ a, d (ι a) = ι (δ a)
  /-- There are a retraction and a homotopy. -/
  exists_retraction : ∃ (p : C →ₗ[R] A) (h : Module.End R C), (∀ a, p (ι a) = a) ∧
    (∀ z, p (d z) = δ (p z)) ∧ ∀ z, ι (p z) + (d (h z) + h (d z)) = z

variable {δ : Module.End R A} {d : Module.End R C} {d' : Module.End R C'} {ι : A →ₗ[R] C}
  {ι' : A →ₗ[R] C'}

/-- A module is a deformation retract of itself. -/
theorem IsRetract.id (d : Module.End R C) : IsRetract d d LinearMap.id :=
  ⟨fun _ => rfl, LinearMap.id, 0, fun _ => rfl, fun _ => rfl, fun z => by simp⟩

/-- An injective map of complexes is the inclusion of a deformation retract if some homotopy moves
every element into its range and does not move the elements of the range. -/
theorem IsRetract.of_range (hd : ∀ z, d (d z) = 0) (hι : Function.Injective ι)
    (comm : ∀ a, d (ι a) = ι (δ a)) (h : Module.End R C)
    (h₁ : ∀ z, z - (d (h z) + h (d z)) ∈ LinearMap.range ι)
    (h₂ : ∀ a, d (h (ι a)) + h (d (ι a)) = 0) : IsRetract δ d ι := by
  let e : C →ₗ[R] C := LinearMap.id - (d ∘ₗ h + h ∘ₗ d)
  let p : C →ₗ[R] A := (LinearEquiv.ofInjective ι hι).symm.toLinearMap ∘ₗ e.codRestrict _ h₁
  have hp : ∀ z, ι (p z) = z - (d (h z) + h (d z)) := fun z =>
    congrArg Subtype.val ((LinearEquiv.ofInjective ι hι).apply_symm_apply (e.codRestrict _ h₁ z))
  refine ⟨comm, p, h, fun a => hι ?_, fun z => hι ?_, fun z => ?_⟩
  · rw [hp, h₂, sub_zero]
  · rw [hp, ← comm, hp, map_sub, map_add, hd, hd, map_zero, add_zero, zero_add]
  · rw [hp, sub_add_cancel]

/-- A subcomplex of a free module with a finite graded basis is a deformation retract if it has an
acyclic complement. -/
theorem IsRetract.of_isCompl {G : Type*} [Finite G] (deg : G → ℤ) {d : Module.End R (G → R)}
    {ι : A →ₗ[R] G → R} (hd : ∀ z, d (d z) = 0)
    (hdeg : ∀ (n : ℤ) (z : G → R), (∀ x, z x ≠ 0 → n ≤ deg x) → ∀ x, d z x ≠ 0 → n + 1 ≤ deg x)
    (hι : Function.Injective ι) (comm : ∀ a, d (ι a) = ι (δ a)) {B : Submodule R (G → R)}
    (hc : IsCompl B (LinearMap.range ι)) (hdB : ∀ z ∈ B, d z ∈ B)
    (hB : ∀ v ∈ B, d v = 0 → ∃ w ∈ B, d w = v) : IsRetract δ d ι := by
  have hr : ∀ z, z - B.projection _ hc z ∈ LinearMap.range ι := B.sub_projection_mem hc
  obtain ⟨h, hh⟩ := exists_homotopy deg hd hdeg hB (B.projection _ hc) (fun z => by
    obtain ⟨a, ha⟩ := hr z
    have h1 : B.projection _ hc (d (z - B.projection _ hc z)) = 0 := by
      rw [← ha, comm]
      exact (B.projection_apply_eq_zero_iff hc).2 ⟨_, rfl⟩
    rw [map_sub, map_sub, sub_eq_zero] at h1
    rw [h1]
    exact B.projection_apply_of_mem_left hc (hdB _ (B.projection_apply_mem hc z)))
    (B.projection_apply_mem hc)
  exact .of_range hd hι comm h (fun z => by rw [hh]; exact hr z) fun a => by
    rw [hh]
    exact (B.projection_apply_eq_zero_iff hc).2 ⟨a, rfl⟩

/-- A cycle of one of two modules with a common deformation retract is homologous to a cycle of the
retract, and so related to one of the other module; boundaries are related to boundaries only. -/
theorem IsRetract.exists_related (h : IsRetract δ d ι) (h' : IsRetract δ d' ι') :
    (∀ z, d z = 0 → ∃ x a, z + d x = ι a ∧ d' (ι' a) = 0) ∧
      ∀ a, (∃ x, ι a = d x) → ∃ y, ι' a = d' y := by
  obtain ⟨p, k, hp, hpd, hk⟩ := h.exists_retraction
  refine ⟨fun z hz => ⟨-k z, p z, ?_, ?_⟩, fun a ⟨x, hx⟩ => ⟨ι' (p x), ?_⟩⟩
  · have := hk z
    rw [hz, map_zero, add_zero] at this
    rw [map_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add, this]
  · rw [h'.comm, ← hpd, hz, map_zero, map_zero]
  · rw [h'.comm, ← hpd, ← hx, hp]

/-- Two modules with a common deformation retract have the same homology: two elements are related
if they come from one element of the retract. -/
theorem IsRetract.relatesHomology (h : IsRetract δ d ι) (h' : IsRetract δ d' ι') :
    RelatesHomology d d' fun z w => ∃ a, z = ι a ∧ w = ι' a := by
  refine ⟨fun z hz => ?_, fun w hw => ?_, ?_⟩
  · obtain ⟨x, a, ha, ha'⟩ := (h.exists_related h').1 z hz
    exact ⟨x, _, ⟨a, ha, rfl⟩, ha'⟩
  · obtain ⟨y, a, ha, ha'⟩ := (h'.exists_related h).1 w hw
    exact ⟨y, _, ⟨a, rfl, ha⟩, ha'⟩
  · rintro _ _ ⟨a, rfl, rfl⟩ - -
    exact ⟨(h.exists_related h').2 a, (h'.exists_related h).2 a⟩

/-- The dual statement for one of the two modules. -/
theorem IsRetract.exists_related_dual (h : IsRetract δ d ι) (h' : IsRetract δ d' ι') :
    (∀ u, d.dualMap u = 0 → ∃ v, (∀ a, u (ι a) = v (ι' a)) ∧ d'.dualMap v = 0) ∧
      ∀ u v, (∀ a, u (ι a) = v (ι' a)) → d'.dualMap v = 0 → (∃ x, u = d.dualMap x) →
        ∃ y, v = d'.dualMap y := by
  obtain ⟨p, k, hp, hpd, hk⟩ := h'.exists_retraction
  refine ⟨fun u hu => ⟨u ∘ₗ ι ∘ₗ p, fun a => ?_, LinearMap.ext fun w => ?_⟩, ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hp]
  · show u (ι (p (d' w))) = 0
    rw [hpd, ← h.comm]
    exact LinearMap.congr_fun hu _
  · rintro _ v huv hv ⟨x, rfl⟩
    refine ⟨x ∘ₗ ι ∘ₗ p + v ∘ₗ k, LinearMap.ext fun w => ?_⟩
    have h0 : v (d' (k w)) = 0 := LinearMap.congr_fun hv _
    have h1 : v (ι' (p w)) = x (ι (p (d' w))) := by
      rw [← huv, hpd, ← h.comm]
      rfl
    show v w = x (ι (p (d' w))) + v (k (d' w))
    rw [← h1, ← hk w, map_add, map_add, h0, zero_add, hk]

/-- The duals of two modules with a common deformation retract have the same homology: two
functionals are related if they agree on the retract. -/
theorem IsRetract.relatesHomology_dual (h : IsRetract δ d ι) (h' : IsRetract δ d' ι') :
    RelatesHomology d.dualMap d'.dualMap fun u v => ∀ a, u (ι a) = v (ι' a) := by
  refine ⟨fun u hu => ?_, fun v hv => ?_, fun u v huv hu hv =>
    ⟨(h.exists_related_dual h').2 u v huv hv,
      (h'.exists_related_dual h).2 v u (fun a => (huv a).symm) hu⟩⟩
  · obtain ⟨v, huv, hv⟩ := (h.exists_related_dual h').1 u hu
    exact ⟨0, v, by rwa [map_zero, add_zero], hv⟩
  · obtain ⟨u, huv, hu⟩ := (h'.exists_related_dual h).1 v hv
    exact ⟨0, u, by simpa only [map_zero, add_zero] using fun a => (huv a).symm, hu⟩

end Retract

end Published3.Khovanov
