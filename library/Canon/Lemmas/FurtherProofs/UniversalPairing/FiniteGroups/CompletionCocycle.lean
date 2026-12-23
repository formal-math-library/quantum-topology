/-
A common completion of two groups knows which cocycles of common subgroups extend to them.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.IntegralSystem
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Extension of cocycles to groups with a common completion

Let `f : Y → Q` be a homomorphism to a finite group.  Functions on `Q` form a module over `Y` by
right translations, and a family of functions on groups `L i` over `Y` with values in it may be the
family of restrictions of a cocycle of `Y`, up to coboundaries.  When `Y` and `Z` have a common
completion over the groups `L i`, the same families are restrictions of cocycles of `Y` and of
cocycles of `Z`, with values in functions with real values too.

## Main definitions

* `UniversalPairing.IsRestriction`: a family is the restriction of a cocycle, up to coboundaries.

## Main results

* `UniversalPairing.IsCompletionMap.exists_cocycle`: cocycles with finite values extend to the
  completion.
* `UniversalPairing.isRestriction_iff`: the same real cocycles extend.
-/

open Function Multiplicative

namespace UniversalPairing

section Finite

variable {X Y : Type*} [Group X] [Group Y] {e : Y →* permLimit X}

/-- The right translations of the functions on a group. -/
def translationHom (Q M : Type*) [Group Q] [AddCommGroup M] :
    Q →* MulAut (Multiplicative (Q → M)) where
  toFun g :=
    { toFun n := ofAdd fun x => n.toAdd (x * g)
      invFun n := ofAdd fun x => n.toAdd (x * g⁻¹)
      left_inv n := by simp
      right_inv n := by simp
      map_mul' _ _ := rfl }
  map_one' := MulEquiv.ext fun n => congrArg ofAdd (funext fun x => by simp)
  map_mul' g h := MulEquiv.ext fun n => congrArg ofAdd (funext fun x => by simp [mul_assoc])

/-- **Cocycles with finite values extend to the completion.** -/
theorem IsCompletionMap.exists_cocycle (he : IsCompletionMap e) {M : Type*} [AddCommGroup M]
    [Finite M] (k : ℕ) [Finite (X ⧸ permKernel X k)] {w : Y → X ⧸ permKernel X k → M}
    (hw : ∀ g h x, w (g * h) x = w g x + w h (x * permProj X k (e g))) :
    ∃ v : permLimit X → X ⧸ permKernel X k → M,
      (∀ p q x, v (p * q) x = v p x + v q (x * permProj X k p)) ∧ ∀ y, v (e y) = w y := by
  let φ := translationHom (X ⧸ permKernel X k) M
  let ρ : Y →* Multiplicative (X ⧸ permKernel X k → M) ⋊[φ] (X ⧸ permKernel X k) :=
    MonoidHom.mk' (fun y => ⟨ofAdd (w y), permProj X k (e y)⟩) fun g h =>
      SemidirectProduct.ext (congrArg ofAdd (funext fun x => hw g h x)) (by simp)
  have : Finite (Multiplicative (X ⧸ permKernel X k → M) ⋊[φ] (X ⧸ permKernel X k)) :=
    .of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨σ, hσ, hp⟩ := he.exists_extension ρ
  have hright : ∀ p, (σ p).right = permProj X k p :=
    DFunLike.congr_fun (hp k SemidirectProduct.rightHom rfl)
  refine ⟨fun p => (σ p).left.toAdd, fun p q x => ?_, fun y => ?_⟩
  · beta_reduce
    rw [map_mul, SemidirectProduct.mul_left, hright]
    rfl
  · exact congrArg (fun u => u.left.toAdd) (DFunLike.congr_fun hσ y)

end Finite

section Restriction

variable {ι : Type*} {L : ι → Type*} [∀ i, Group (L i)] {X Y Z Q M : Type*} [Group X] [Group Y]
  [Group Z] [Group Q] [AddCommGroup M]

/-- The functions on groups `L i` with values in the functions on `Q` are restrictions of a cocycle
of a group `Y` over `Q`, up to coboundaries. -/
def IsRestriction (f : Y →* Q) (b : ∀ i, L i →* Y) (z : ∀ i, L i → Q → M) : Prop :=
  ∃ (w : Y → Q → M) (t : ι → Q → M), (∀ g h x, w (g * h) x = w g x + w h (x * f g)) ∧
    ∀ i c x, z i c x = w (b i c) x + t i (x * f (b i c)) - t i x

variable {e : Y →* permLimit X} {e' : Z →* permLimit X} {a : ∀ i, L i →* Y} {b : ∀ i, L i →* Z}
  {q : ι → permLimit X}

theorem IsRestriction.of_finite [Finite M] (he : IsCompletionMap e)
    (hq : ∀ i c, e' (b i c) = q i * e (a i c) * (q i)⁻¹) {k : ℕ} [Finite (X ⧸ permKernel X k)]
    {z : ∀ i, L i → X ⧸ permKernel X k → M} (h : IsRestriction ((permProj X k).comp e) a z) :
    IsRestriction ((permProj X k).comp e') b fun i c x => z i c (x * permProj X k (q i)) := by
  obtain ⟨w, t, hw, ht⟩ := h
  obtain ⟨v, hv, hvw⟩ := he.exists_cocycle k hw
  refine ⟨fun y => v (e' y), fun i x => v (q i) x + t i (x * permProj X k (q i)),
    fun g h x => (congrFun (congrArg v (map_mul e' g h)) x).trans (hv _ _ _), fun i c x => ?_⟩
  have h1 : e' (b i c) * q i = q i * e (a i c) := by rw [hq, inv_mul_cancel_right]
  have h2 := congrFun (congrArg v h1) x
  rw [hv, hv, hvw, ← sub_eq_iff_eq_add'] at h2
  have h3 : permProj X k (e' (b i c)) * permProj X k (q i) =
      permProj X k (q i) * permProj X k (e (a i c)) := by rw [← map_mul, h1, map_mul]
  simp only [ht, MonoidHom.comp_apply]
  rw [mul_assoc, mul_assoc, h3, ← h2]
  abel

/-- A homomorphism of coefficients carries restrictions of cocycles to restrictions of cocycles. -/
theorem IsRestriction.map {N : Type*} [AddCommGroup N] {f : Y →* Q} {z : ∀ i, L i → Q → M}
    (h : IsRestriction f a z) (φ : M →+ N) : IsRestriction f a fun i c x => φ (z i c x) := by
  obtain ⟨w, t, hw, ht⟩ := h
  exact ⟨fun y x => φ (w y x), fun i x => φ (t i x), fun g h x => by simp [hw],
    fun i c x => by simp [ht]⟩

/-- The values of a real restriction of a cocycle of a finitely generated group lie in a finitely
generated group. -/
theorem IsRestriction.exists_fg [Group.FG Y] [Finite ι] [Finite Q] {f : Y →* Q}
    {z : ∀ i, L i → Q → ℝ} (h : IsRestriction f a z) :
    ∃ (H : AddSubgroup ℝ) (z' : ∀ i, L i → Q → H), H.FG ∧ IsRestriction f a z' ∧
      ∀ i c x, z i c x = z' i c x := by
  obtain ⟨w, t, hw, ht⟩ := h
  obtain ⟨S, hS⟩ := Group.fg_def.1 (inferInstance : Group.FG Y)
  set H := AddSubgroup.closure (Set.range (fun p : S × Q => w p.1 p.2) ∪
    Set.range fun p : ι × Q => t p.1 p.2) with hH
  have h1 : ∀ x, w 1 x = 0 := fun x => by simpa using hw 1 1 x
  have hwH : ∀ y x, w y x ∈ H := fun y => by
    have hy : y ∈ Subgroup.closure (S : Set Y) := hS ▸ Subgroup.mem_top y
    induction hy using Subgroup.closure_induction with
    | mem y hy => exact fun x => AddSubgroup.subset_closure (Or.inl ⟨(⟨y, hy⟩, x), rfl⟩)
    | one => exact fun x => h1 x ▸ H.zero_mem
    | mul y y' _ _ hy hy' => exact fun x => hw y y' x ▸ H.add_mem (hy x) (hy' _)
    | inv y _ hy =>
      intro x
      have := hw y⁻¹ y x
      rw [inv_mul_cancel, h1] at this
      rw [eq_neg_of_add_eq_zero_left this.symm]
      exact H.neg_mem (hy _)
  have htH : ∀ i x, t i x ∈ H := fun i x => AddSubgroup.subset_closure (Or.inr ⟨(i, x), rfl⟩)
  refine ⟨H, fun i c x => ⟨z i c x, ht i c x ▸ H.sub_mem (H.add_mem (hwH _ _) (htH _ _)) (htH _ _)⟩,
    (AddSubgroup.fg_iff H).2 ⟨_, rfl, (Set.finite_range _).union (Set.finite_range _)⟩,
    ⟨fun y x => ⟨w y x, hwH y x⟩, fun i x => ⟨t i x, htH i x⟩, fun g h x => Subtype.ext (hw g h x),
      fun i c x => Subtype.ext (ht i c x)⟩, fun i c x => rfl⟩

/-- **From finite to real values.** -/
theorem IsRestriction.real_of_zmod [Group.FG Y] [Finite ι] [Finite Q] {f : Y →* Q} {f' : Z →* Q}
    {g : ι → Q} (h : ∀ (m : ℕ) [NeZero m] (z : ∀ i, L i → Q → ZMod m), IsRestriction f a z →
      IsRestriction f' b fun i c x => z i c (x * g i)) {z : ∀ i, L i → Q → ℝ}
    (hz : IsRestriction f a z) : IsRestriction f' b fun i c x => z i c (x * g i) := by
  obtain ⟨H, z', hH, hz', hzz'⟩ := hz.exists_fg
  let U := ((Z × Q) ⊕ (ι × Q)) →₀ ℤ
  let u : (Z × Q) ⊕ (ι × Q) → U := fun p => Finsupp.single p 1
  let r : (Z × Z × Q) ⊕ (Σ i, L i × Q) → U := Sum.elim
    (fun p => u (.inl (p.1 * p.2.1, p.2.2)) - (u (.inl (p.1, p.2.2)) +
      u (.inl (p.2.1, p.2.2 * f' p.1))))
    fun p => u (.inl (b p.1 p.2.1, p.2.2)) + u (.inr (p.1, p.2.2 * f' (b p.1 p.2.1))) -
      u (.inr (p.1, p.2.2))
  obtain ⟨ψ, hψ⟩ := exists_real_solution r H hH
    (Sum.elim (fun _ => 0) fun p => z' p.1 p.2.1 (p.2.2 * g p.1)) fun m _ φ => by
      obtain ⟨w, t, hw, ht⟩ := h m _ (hz'.map φ)
      let v : (Z × Q) ⊕ (ι × Q) → ZMod m := Sum.elim (fun p => w p.1 p.2) fun p => t p.1 p.2
      let ψ : U →+ ZMod m := Finsupp.liftAddHom fun p => zmultiplesHom _ (v p)
      have hψ : ∀ p, ψ (u p) = v p := fun p =>
        (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _)
      refine ⟨ψ, ?_⟩
      rintro (⟨y, y', x⟩ | ⟨i, c, x⟩)
      · simp [r, hψ, v, hw]
      · exact Eq.trans (by simp [r, hψ, v]) (ht i c x).symm
  refine ⟨fun y x => ψ (u (.inl (y, x))), fun i x => ψ (u (.inr (i, x))), fun y y' x => ?_,
    fun i c x => ?_⟩
  · have := hψ (.inl (y, y', x))
    simpa [r, sub_eq_zero] using this
  · have := hψ (.inr ⟨i, c, x⟩)
    exact (hzz' i c _).trans (by simpa [r] using this.symm)

theorem IsRestriction.conj [Group.FG Y] [Finite ι] (he : IsCompletionMap e)
    (hq : ∀ i c, e' (b i c) = q i * e (a i c) * (q i)⁻¹) {k : ℕ} [Finite (X ⧸ permKernel X k)]
    {z : ∀ i, L i → X ⧸ permKernel X k → ℝ} (h : IsRestriction ((permProj X k).comp e) a z) :
    IsRestriction ((permProj X k).comp e') b fun i c x => z i c (x * permProj X k (q i)) :=
  h.real_of_zmod fun _ _ _ h' => h'.of_finite he hq

/-- **The same real cocycles extend to groups with a common completion.**  Let `Y` and `Z` have a
common completion, in which the maps from groups `L i` to them are conjugate.  For functions on a
finite quotient of the completion as coefficients, the restrictions of cocycles of `Y` to the `L i`
are, up to coboundaries and right translations, the restrictions of cocycles of `Z`. -/
theorem isRestriction_iff [Group.FG Y] [Group.FG Z] [Finite ι] (he : IsCompletionMap e)
    (he' : IsCompletionMap e') (hq : ∀ i c, e' (b i c) = q i * e (a i c) * (q i)⁻¹) (k : ℕ)
    [Finite (X ⧸ permKernel X k)] (z : ∀ i, L i → X ⧸ permKernel X k → ℝ) :
    IsRestriction ((permProj X k).comp e) a z ↔
      IsRestriction ((permProj X k).comp e') b fun i c x => z i c (x * permProj X k (q i)) := by
  refine ⟨fun h => h.conj he hq, fun h => ?_⟩
  have := h.conj (e' := e) (b := a) (q := fun i => (q i)⁻¹) he' fun i c => by
    rw [hq]
    group
  simpa using this

end Restriction

end UniversalPairing
