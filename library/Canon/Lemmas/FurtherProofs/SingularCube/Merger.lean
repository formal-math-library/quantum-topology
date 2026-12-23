/-
Groups through which the multiplication by the label of the marked circle factors.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Edges
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# The group of a diagram without its marked circle

The multiplication by the label of the marked circle forgets this label.  If it is a composite of
two maps, and the group between them has the rank of the labellings of the other circles, then the
first map forgets the label, up to an isomorphism.

## Main result

* `FurtherProofs.SingularCube.exists_equiv_of_circleMap`
-/

open Function Diagram KhovanovB

noncomputable section

namespace FurtherProofs.SingularCube

/-- The group `H` lies between a free group and a direct summand of it. -/
private theorem exists_equiv_of_comp {A B H : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup H] [Module.Free ℤ B] [Module.Finite ℤ B] (e : H ≃+ B) {r : A →+ B} {σ : B →+ A}
    (hr : ∀ b, r (σ b) = b) {j : B →+ A} (hj : Injective j)
    (hj' : ∀ (n : ℤ) a b, n ≠ 0 → n • a = j b → ∃ b, a = j b) {m : A →+ H} {m' : H →+ A}
    (h : ∀ a, m' (m a) = j (r a)) : ∃ φ : B ≃+ H, ∀ a, m a = φ (r a) := by
  let θ : B →ₗ[ℤ] B := (e.toAddMonoidHom.comp (m.comp σ)).toIntLinearMap
  have h1 (b) : m' (m (σ b)) = j b := by rw [h, hr]
  have hθ : Injective θ := fun a b hab => hj (by
    rw [← h1, ← h1]
    exact congrArg m' (e.injective hab))
  have h2 : Finite (B ⧸ θ.range) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj hθ)
  have hnB (x : H) : ∃ b, (Nat.card (B ⧸ θ.range) : ℤ) • x = m (σ b) := by
    have h3 : (Nat.card (B ⧸ θ.range) : ℤ) • e x ∈ θ.range := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, natCast_zsmul]
      exact card_nsmul_eq_zero'
    obtain ⟨b, hb⟩ := h3
    exact ⟨b, e.injective (by rw [map_zsmul, ← hb]; rfl)⟩
  have hn : (Nat.card (B ⧸ θ.range) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h3 : Injective m' := (injective_iff_map_eq_zero m').2 fun x hx => by
    obtain ⟨b, hb⟩ := hnB x
    have h4 : b = 0 := hj (by rw [← h1, ← hb, map_zsmul, hx, smul_zero, map_zero])
    rw [h4, map_zero, map_zero] at hb
    have h5 := congrArg e hb
    rw [map_zsmul, map_zero] at h5
    exact e.injective (((smul_eq_zero.1 h5).resolve_left hn).trans (map_zero e).symm)
  refine ⟨.ofBijective (m.comp σ) ⟨fun a b hab => hθ (congrArg e hab), fun x => ?_⟩, fun a => ?_⟩
  · obtain ⟨b, hb⟩ := hnB x
    obtain ⟨b', hb'⟩ := hj' _ (m' x) b hn (by rw [← map_zsmul, hb, h1])
    exact ⟨b', h3 (by rw [hb']; exact h1 b')⟩
  · refine h3 ?_
    rw [h]
    exact (h1 _).symm

/-- **The first map forgets the label** of the marked circle, if the composite multiplies by it. -/
theorem exists_equiv_of_circleMap {P : PD} {p : P.mirror.Edge} {v : Fin P.numCrossings → Fin 2}
    {H : Type*} [AddCommGroup H] (e : H ≃+ (ReducedLabelling p v → ℤ))
    {m : ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) →+ H}
    {m' : H →+ ((P.mirror.Circle (mirrorState v) → Bool) → ℤ)} {s : ℤˣ}
    (h : ∀ g, m' (m g) = s • circleMap v (P.mirror.circleOf _ p) g) :
    ∃ φ : (ReducedLabelling p v → ℤ) ≃+ H, ∀ g, m g = φ fun x => g x.1 := by
  set C := P.mirror.circleOf (mirrorState v) p
  let J (b : ReducedLabelling p v → ℤ) (l : P.mirror.Circle (mirrorState v) → Bool) : ℤ :=
    if l C then b ⟨update l C false, update_self ..⟩ else 0
  have hJ (b) (x : ReducedLabelling p v) : J b (update x.1 C true) = b x := by
    simp only [J, update_self, if_true, update_idem]
    congr 1
    exact Subtype.ext (update_eq_self_iff.2 x.2.symm)
  let r : ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) →+ (ReducedLabelling p v → ℤ) :=
    .mk' (fun g x => g x.1) fun _ _ => rfl
  let σ : (ReducedLabelling p v → ℤ) →+ ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) :=
    .mk' (fun b l => if h : l C = false then b ⟨l, h⟩ else 0) fun a b => funext fun l => by
      by_cases h : l C = false <;> simp [h]
  let j : (ReducedLabelling p v → ℤ) →+ ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) :=
    .mk' J fun a b => funext fun l => by by_cases h : l C = true <;> simp [J, h]
  refine exists_equiv_of_comp e (r := r) (σ := σ) (fun b => funext fun x => dif_pos x.2) (j := j)
    (fun a b hab => funext fun x => ?_) (fun n a b hn hab => ⟨fun x => a (update x.1 C true), ?_⟩)
    (m' := s • m') fun g => ?_
  · rw [← hJ a, ← hJ b]
    exact congrFun hab _
  · ext l
    by_cases hl : l C = true
    · have h1 : J (fun x => a (update x.1 C true)) l = a l := by
        simp only [J, hl, if_true, update_idem]
        rw [← hl, update_eq_self]
      exact h1.symm
    · have h1 (b) : j b l = 0 := if_neg hl
      rw [h1]
      exact (smul_eq_zero.1 ((congrFun hab l).trans (h1 b))).resolve_left hn
  · rw [AddMonoidHom.smul_apply, h, smul_smul, Int.units_mul_self, one_smul]
    rfl

end FurtherProofs.SingularCube
