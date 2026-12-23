/-
Winding numbers: the fundamental group of a quotient of the real line by a group of
translations.
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Convex.Contractible

/-!
# Winding numbers for quotients of the real line

Let `f : ℝ → X` be a quotient covering map for the action of the group `ℤ p` of multiples of a
real number `p ≠ 0` by translations (for instance `ℝ → AddCircle p`, or `Circle.exp` with
`p = 2π`).  Since the real line is simply connected, the fundamental group of `X` at any base
point is infinite cyclic.  We fix the isomorphism with `Multiplicative ℤ` as follows: a loop
`γ` whose lift `Γ` to the real line satisfies `Γ 1 = Γ 0 + k * p` is sent to `k`.  In particular
the loop `t ↦ f (a + t * p)` is sent to `1`.

## Main definitions and results

* `IsAddQuotientCoveringMap.windingEquiv`: the isomorphism
  `FundamentalGroup X x ≃* Multiplicative ℤ`.
* `IsAddQuotientCoveringMap.windingEquiv_apply_eq_iff`: its value on the class of a loop, read
  off from any lift of the loop.
* `IsAddQuotientCoveringMap.exists_lift`, `IsAddQuotientCoveringMap.exists_lift_from`: every
  path lifts to the real line.
* `IsAddQuotientCoveringMap.windingEquiv_mulEquivOfPath`: the winding number does not depend on
  the base point.
* `IsAddQuotientCoveringMap.windingEquiv_map`: a map between two such quotients that lifts to a
  map `Φ` of the real line with `Φ (t + p) = Φ t + d * p'` acts on fundamental groups as the
  `d`-th power.
-/

open Topology unitInterval

namespace IsAddQuotientCoveringMap

variable {X : Type*} [TopologicalSpace X] {f : ℝ → X} {p : ℝ}

/-- The homomorphism `k ↦ k • p` from the integers onto the multiples of `p`. -/
def zmultiplesIntHom (p : ℝ) : ℤ →+ AddSubgroup.zmultiples p where
  toFun k := ⟨k • p, AddSubgroup.zsmul_mem_zmultiples p k⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_smul]

/-- For `p ≠ 0`, the homomorphism `k ↦ k • p` is a bijection from the integers onto the
multiples of `p`. -/
theorem zmultiplesIntHom_bijective (hp : p ≠ 0) : Function.Bijective (zmultiplesIntHom p) := by
  constructor
  · intro a b hab
    have h : a • p = b • p := congrArg Subtype.val hab
    simpa [hp] using h
  · rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    exact ⟨k, rfl⟩

/-- For `p ≠ 0` the integers are isomorphic to the group of multiples of `p`, by
`k ↦ k • p`. -/
noncomputable def intEquivZMultiples (hp : p ≠ 0) : ℤ ≃+ AddSubgroup.zmultiples p :=
  AddEquiv.ofBijective (zmultiplesIntHom p) (zmultiplesIntHom_bijective hp)

/-- A chosen point of the fibre over `x`. -/
noncomputable def somePreimage (hf : IsAddQuotientCoveringMap f (AddSubgroup.zmultiples p))
    (x : X) : f ⁻¹' {x} :=
  ⟨(hf.surjective x).choose,
    Set.mem_preimage.2 (Set.mem_singleton_iff.2 (hf.surjective x).choose_spec)⟩

/-- The winding-number isomorphism: for a quotient covering map `f : ℝ → X` by the translations
by multiples of `p ≠ 0`, the fundamental group of `X` at `x` is identified with
`Multiplicative ℤ`; the class of a loop whose lift `Γ` satisfies `Γ 1 = Γ 0 + k * p` goes to
`k` (see `windingEquiv_apply_eq_iff`). -/
noncomputable def windingEquiv (hf : IsAddQuotientCoveringMap f (AddSubgroup.zmultiples p))
    (hp : p ≠ 0) (x : X) : FundamentalGroup X x ≃* Multiplicative ℤ :=
  (hf.fundamentalGroupEquiv (hf.somePreimage x)).trans
    (MulOpposite.opMulEquiv.symm.trans (AddEquiv.toMultiplicative (intEquivZMultiples hp).symm))

/-- The value of the winding-number isomorphism on the class of a loop `γ`, in terms of an
arbitrary lift `Γ` of `γ` to the real line: it is `k` exactly when `Γ 1 = Γ 0 + k * p`. -/
theorem windingEquiv_apply_eq_iff (hf : IsAddQuotientCoveringMap f (AddSubgroup.zmultiples p))
    (hp : p ≠ 0) {x : X} (γ : Path x x) (Γ : C(I, ℝ)) (hΓ : ∀ t, f (Γ t) = γ t) (k : ℤ) :
    hf.windingEquiv hp x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k ↔ Γ 1 = Γ 0 + k * p := by
  set e : f ⁻¹' {x} := hf.somePreimage x with he
  have hfe : f e.1 = f (Γ 0) := by
    rw [hΓ 0, γ.source]; exact e.2
  obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.1 hfe
  have hg' : (g : ℝ) + Γ 0 = e.1 := hg
  -- the translated lift starting at `e`
  let Γ' : Path (e : ℝ) (Γ 1 + g) :=
    { toFun := fun t => Γ t + g
      continuous_toFun := by fun_prop
      source' := by rw [← hg', add_comm]
      target' := rfl }
  have hfib : Γ 1 + g ∈ f ⁻¹' {x} := by
    have : f (g +ᵥ Γ 1) = f (Γ 1) := hf.map_vadd g
    rw [Set.mem_preimage, Set.mem_singleton_iff, add_comm]
    exact this.trans ((hΓ 1).trans γ.target)
  have hmono : hf.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) e =
      ⟨Γ 1 + g, hfib⟩ := by
    refine hf.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ') ?_
    rw [← Path.Homotopic.Quotient.mk_map]
    refine Eq.trans ?_ (Path.Homotopic.Quotient.mk_cast γ _ _)
    congr 1
    ext t
    have : f (g +ᵥ Γ t) = f (Γ t) := hf.map_vadd g
    simp only [Path.map_coe, Function.comp_apply]
    show f (Γ t + g) = γ t
    rw [add_comm]
    exact this.trans (hΓ t)
  have key : hf.windingEquiv hp x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k ↔
      hf.fundamentalGroupToMulOpposite e
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        MulOpposite.op (Multiplicative.ofAdd (intEquivZMultiples hp k)) := by
    have h1 : hf.windingEquiv hp x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        (MulOpposite.opMulEquiv.symm.trans
            (AddEquiv.toMultiplicative (intEquivZMultiples hp).symm))
          (hf.fundamentalGroupToMulOpposite e
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := rfl
    have h2 : Multiplicative.ofAdd k =
        (MulOpposite.opMulEquiv.symm.trans
            (AddEquiv.toMultiplicative (intEquivZMultiples hp).symm))
          (MulOpposite.op (Multiplicative.ofAdd (intEquivZMultiples hp k))) := by
      show Multiplicative.ofAdd k = Multiplicative.ofAdd
        ((intEquivZMultiples hp).symm (intEquivZMultiples hp k))
      rw [AddEquiv.symm_apply_apply]
    rw [h1, h2]
    exact (EquivLike.injective _).eq_iff
  rw [key, hf.fundamentalGroupToMulOpposite_apply_eq_Iff]
  have hm : (hf.isCoveringMap.monodromy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) e : ℝ) = Γ 1 + g :=
    congrArg Subtype.val hmono
  rw [hm]
  have hsmul : MulOpposite.unop
      (MulOpposite.op (Multiplicative.ofAdd ((intEquivZMultiples hp) k))) • (e : ℝ) =
      k * p + e := by
    show ((intEquivZMultiples hp k : AddSubgroup.zmultiples p) : ℝ) + e = _
    simp [intEquivZMultiples, zmultiplesIntHom]
  rw [hsmul, ← hg']
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Every path in the quotient lifts to a continuous path in the real line. -/
theorem exists_lift (hf : IsAddQuotientCoveringMap f (AddSubgroup.zmultiples p))
    {x y : X} (γ : Path x y) : ∃ Γ : C(I, ℝ), ∀ t, f (Γ t) = γ t := by
  obtain ⟨e, he⟩ := hf.surjective (γ 0)
  obtain ⟨Γ, hΓ, -⟩ := hf.isCoveringMap.exists_path_lifts (γ : C(I, X)) e he.symm
  exact ⟨Γ, fun t => congrFun hΓ t⟩

/-- Every path in the quotient lifts to a continuous path in the real line starting at a
prescribed point of the fibre. -/
theorem exists_lift_from (hf : IsAddQuotientCoveringMap f (AddSubgroup.zmultiples p))
    {x y : X} (γ : Path x y) (e : ℝ) (he : f e = x) :
    ∃ Γ : C(I, ℝ), Γ 0 = e ∧ ∀ t, f (Γ t) = γ t := by
  obtain ⟨Γ, hΓ, h0⟩ := hf.isCoveringMap.exists_path_lifts (γ : C(I, X)) e
    (γ.source.trans he.symm)
  exact ⟨Γ, h0, fun t => congrFun hΓ t⟩

/-- Translating by a multiple of `p` does not change the image in the quotient. -/
theorem apply_add_int_mul_period (hf : IsAddQuotientCoveringMap f (AddSubgroup.zmultiples p))
    (e : ℝ) (k : ℤ) : f (e + k * p) = f e := by
  have h := hf.map_vadd (zmultiplesIntHom p k) (e := e)
  have h' : (zmultiplesIntHom p k : AddSubgroup.zmultiples p) +ᵥ e = e + k * p := by
    show ((zmultiplesIntHom p k : AddSubgroup.zmultiples p) : ℝ) + e = e + k * p
    simp [zmultiplesIntHom, add_comm]
  rw [← h', h]

/-- The winding number of a loop `γ`, in terms of an arbitrary lift `Γ`: the integer `k` with
`Γ 1 = Γ 0 + k * p`. -/
theorem toAdd_windingEquiv_mul (hf : IsAddQuotientCoveringMap f (AddSubgroup.zmultiples p))
    (hp : p ≠ 0) {x : X} (γ : Path x x) (Γ : C(I, ℝ)) (hΓ : ∀ t, f (Γ t) = γ t) :
    ((Multiplicative.toAdd (hf.windingEquiv hp x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) : ℤ) : ℝ) * p = Γ 1 - Γ 0 := by
  have h := (hf.windingEquiv_apply_eq_iff hp γ Γ hΓ
    (Multiplicative.toAdd (hf.windingEquiv hp x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))).1 rfl
  linarith

/-- A map `Φ` of the real line with `Φ (t + p) = Φ t + d * p'` satisfies
`Φ (t + k * p) = Φ t + k * d * p'` for every integer `k`. -/
theorem apply_add_int_mul {Φ : ℝ → ℝ} {p p' : ℝ} {d : ℤ}
    (hΦ : ∀ t, Φ (t + p) = Φ t + d * p') (t : ℝ) (k : ℤ) :
    Φ (t + k * p) = Φ t + k * d * p' := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    have ih' := ih t
    have h := hΦ (t + n * p)
    push_cast at ih' ⊢
    rw [ih'] at h
    rw [show t + ((n : ℝ) + 1) * p = t + n * p + p by ring, h]
    ring
  | pred n ih =>
    have ih' := ih t
    have h := hΦ (t + (-(n : ℝ) - 1) * p)
    rw [show t + (-(n : ℝ) - 1) * p + p = t + (-(n : ℝ)) * p by ring] at h
    push_cast at ih' ⊢
    rw [ih'] at h
    linarith

/-- Functoriality of winding numbers.  Let `f : ℝ → X` and `f' : ℝ → Y` be quotient covering
maps for the translations by multiples of `p` and `p'`, and let `φ : X → Y` be covered by a
continuous map `Φ` of the real line with `Φ (t + p) = Φ t + d * p'`.  Then `φ` acts on
fundamental groups as the `d`-th power map. -/
theorem windingEquiv_map {Y : Type*} [TopologicalSpace Y] {f' : ℝ → Y} {p' : ℝ}
    (hf : IsAddQuotientCoveringMap f (AddSubgroup.zmultiples p)) (hp : p ≠ 0)
    (hf' : IsAddQuotientCoveringMap f' (AddSubgroup.zmultiples p')) (hp' : p' ≠ 0)
    (φ : C(X, Y)) (Φ : C(ℝ, ℝ)) (hφ : ∀ t, f' (Φ t) = φ (f t)) (d : ℤ)
    (hΦ : ∀ t, Φ (t + p) = Φ t + d * p') (x : X) (α : FundamentalGroup X x) :
    hf'.windingEquiv hp' (φ x) (FundamentalGroup.map φ x α) = (hf.windingEquiv hp x α) ^ d := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath α)
  obtain ⟨Γ, hΓ⟩ := hf.exists_lift γ
  set k : ℤ := Multiplicative.toAdd (hf.windingEquiv hp x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) with hk
  have h1 : Γ 1 = Γ 0 + k * p := (hf.windingEquiv_apply_eq_iff hp γ Γ hΓ k).1 rfl
  have h2 : hf'.windingEquiv hp' (φ x)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map φ.continuous))) =
      Multiplicative.ofAdd (k * d) := by
    rw [hf'.windingEquiv_apply_eq_iff hp' (γ.map φ.continuous) (Φ.comp Γ)
      (fun t => by simp [hφ, hΓ]) (k * d)]
    simp only [ContinuousMap.comp_apply]
    rw [h1, apply_add_int_mul hΦ]
    push_cast
    ring
  have h3 : FundamentalGroup.map φ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map φ.continuous)) := rfl
  have h4 : hf.windingEquiv hp x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k := rfl
  show hf'.windingEquiv hp' (φ x)
      (FundamentalGroup.map φ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
    (hf.windingEquiv hp x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ^ d
  rw [h3, h2, h4, ← ofAdd_zsmul, smul_eq_mul, mul_comm]

/-- Independence of the base point: transporting a loop class along a path does not change
its winding number. -/
theorem windingEquiv_mulEquivOfPath (hf : IsAddQuotientCoveringMap f (AddSubgroup.zmultiples p))
    (hp : p ≠ 0) {x y : X} (q : Path x y) (α : FundamentalGroup X x) :
    hf.windingEquiv hp y (FundamentalGroup.fundamentalGroupMulEquivOfPath q α) =
      hf.windingEquiv hp x α := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath α)
  obtain ⟨e, he⟩ := hf.surjective x
  obtain ⟨Γ, hΓ0, hΓ⟩ := hf.exists_lift_from γ e he
  obtain ⟨Q, hQ0, hQ⟩ := hf.exists_lift_from q e he
  set k : ℤ := Multiplicative.toAdd (hf.windingEquiv hp x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) with hk
  have h1 : Γ 1 = Γ 0 + k * p := (hf.windingEquiv_apply_eq_iff hp γ Γ hΓ k).1 rfl
  -- the three pieces of the lift of the transported loop
  let Qp : Path e (Q 1) := ⟨Q, hQ0, rfl⟩
  let Γp : Path e (e + k * p) := ⟨Γ, hΓ0, by have h := h1; rw [hΓ0] at h; exact h⟩
  let Q'p : Path (e + k * p) (Q 1 + k * p) :=
    { toFun := fun t => Q t + k * p
      continuous_toFun := by fun_prop
      source' := by rw [hQ0]
      target' := rfl }
  let Λ : Path (Q 1) (Q 1 + k * p) := Qp.symm.trans (Γp.trans Q'p)
  have hΛ : ∀ t, f (Λ t) = (q.symm.trans (γ.trans q)) t := by
    intro t
    simp only [Λ, Path.trans_apply]
    split_ifs
    · exact hQ _
    · exact hΓ _
    · exact (hf.apply_add_int_mul_period _ k).trans (hQ _)
  have h2 : hf.windingEquiv hp y (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (q.symm.trans (γ.trans q)))) = Multiplicative.ofAdd k := by
    rw [hf.windingEquiv_apply_eq_iff hp _ (Λ : C(I, ℝ)) hΛ k]
    show Λ 1 = Λ 0 + k * p
    rw [Λ.target, Λ.source]
  exact h2

end IsAddQuotientCoveringMap
