/-
Contraction of a complex of two terms to a direct summand of one of them.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.Cancellation

/-!
# Two terms and a summand

When the local complexes are steps `t` from one term to the next and, up to a summand of the first
term, `t` is split surjective, they contract to that summand; in the same way to a summand of the
second term when `t` is split injective.

* `GlFoam.StateFamily.equivalent_of_split_source`: the summand in the first term.
* `GlFoam.StateFamily.equivalent_of_split_target`: the summand in the second term.
-/

namespace GlFoam

namespace StateFamily

variable {k R : Type} [CommRing k] [CommRing R] {O Λ Λ' : Type} [DecidableEq Λ] [DecidableEq Λ']
  {M : O → Λ → Type} [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)]
  [∀ o l, Module k (M o l)] {M' : O → Λ' → Type} [∀ o l, AddCommGroup (M' o l)]
  [∀ o l, Module R (M' o l)] [∀ o l, Module k (M' o l)]
  {F : StateFamily k R M} {F' : StateFamily k R M'}

omit [DecidableEq Λ'] in
/-- Integer multiples of natural maps are natural. -/
theorem IsNaturalMap.zsmul {n : ℤ} {f : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l} (c : ℤ)
    (hf : IsNaturalMap F F' n f) : IsNaturalMap F F' n fun o => c • f o :=
  ⟨fun o => (hf.1 o).zsmul c, fun o o' a => by simp [hf.2 o o']⟩

omit [DecidableEq Λ] in
/-- A complex with one term has no differential. -/
theorem IsNaturalComplex.diff_eq_zero [Subsingleton Λ'] [Fintype Λ'] (hF : F'.IsNaturalComplex)
    (o : O) (v : ∀ l, M' o l) : F'.diff o v = 0 := by
  rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_eq_zero fun l _ => funext fun l' => (hF.1.1 o l l' (v l)).1 ?_
  rw [Subsingleton.elim l' l]
  omega

variable {a b : Λ} (hab : a ≠ b) (hall : ∀ l, l = a ∨ l = b) (hdeg : F.deg b = F.deg a + 1)
  {c : ℤ} {t : ∀ o, M o a →ₗ[R] M o b} (ht : ∀ o x, F.diff o (Pi.single a x) b = c • t o x)
include hab hall hdeg ht

omit [DecidableEq Λ'] in
/-- The differential of two terms is the step. -/
theorem IsNaturalComplex.diff_two [Fintype Λ] (hF : F.IsNaturalComplex) (o : O) (v : ∀ l, M o l) :
    F.diff o v = Pi.single b (c • t o (v a)) := by
  have hz : ∀ (x y : Λ) (z : M o x), F.deg y ≠ F.deg x + 1 → F.diff o (Pi.single x z) y = 0 :=
    fun x y z h => (hF.1.1 o x y z).1 h
  have e : v = Pi.single a (v a) + Pi.single b (v b) := funext fun l => by
    rcases hall l with rfl | rfl <;> simp [hab, hab.symm]
  conv_lhs => rw [e, map_add]
  funext l
  rcases hall l with h | h <;> subst l
  · rw [Pi.add_apply, hz _ _ _ (by omega), hz _ _ _ (by omega), add_zero,
      Pi.single_eq_of_ne hab]
  · rw [Pi.add_apply, hz _ _ (v b) (by omega), ht, add_zero, Pi.single_eq_same]

variable [Fintype Λ] [Fintype Λ'] [Subsingleton Λ'] {z : Λ'}

/-- **A summand of the first term.** -/
theorem equivalent_of_split_source (hF : F.IsNaturalComplex) (hF' : F'.IsNaturalComplex)
    (hc : c * c = 1) {i : ∀ o, M' o z →ₗ[R] M o a} {r : ∀ o, M o a →ₗ[R] M' o z}
    {s : ∀ o, M o b →ₗ[R] M o a}
    (hi : IsNaturalMap F' F 0 fun o =>
      (LinearMap.single R _ a).comp ((i o).comp (LinearMap.proj z)))
    (hr : IsNaturalMap F F' 0 fun o =>
      (LinearMap.single R _ z).comp ((r o).comp (LinearMap.proj a)))
    (hs : IsNaturalMap F F (-1) fun o =>
      (LinearMap.single R _ a).comp ((s o).comp (LinearMap.proj b)))
    (ri : ∀ o x, r o (i o x) = x) (ts : ∀ o y, t o (s o y) = y) (rs : ∀ o y, r o (s o y) = 0)
    (hsum : ∀ o x, s o (t o (x - i o (r o x))) + i o (r o x) = x) : Equivalent F F' := by
  have hd := fun o v => hF.diff_two hab hall hdeg ht o v
  refine (equivalent_of_contraction hF _ _ _ (hs.zsmul c) hi hr (fun o v => ?_) (fun o v => ?_)
    (fun o v => ?_) (fun o v => ?_) (fun o v => ?_) (fun o p hp v => ?_) fun o v => ?_).1
  · simp [hab.symm]
  · simp [hd, ts, smul_smul, hc]
  · simp [hab.symm]
  · simp [rs]
  · funext l
    rw [Subsingleton.elim l z]
    simp [ri]
  · have hp' : ∀ w, p w = Pi.single a (w a - s o (t o (w a))) := fun w => by
      funext l
      rcases hall l with rfl | rfl <;>
        simp [hp, hd, ts, smul_smul, hc, hab, hab.symm]
    have key : ∀ x, i o (r o x) - s o (t o (i o (r o x))) = x - s o (t o x) := fun x => by
      have h := hsum o x
      rw [map_sub, map_sub] at h
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      abel
    simp [hp', key, map_sub, rs]
  · rw [hF'.diff_eq_zero]
    funext l
    rw [Subsingleton.elim l z]
    simp [hd, hab]

/-- **A summand of the second term.** -/
theorem equivalent_of_split_target (hF : F.IsNaturalComplex) (hF' : F'.IsNaturalComplex)
    (hc : c * c = 1) {i : ∀ o, M' o z →ₗ[R] M o b} {r : ∀ o, M o b →ₗ[R] M' o z}
    {s : ∀ o, M o b →ₗ[R] M o a}
    (hi : IsNaturalMap F' F 0 fun o =>
      (LinearMap.single R _ b).comp ((i o).comp (LinearMap.proj z)))
    (hr : IsNaturalMap F F' 0 fun o =>
      (LinearMap.single R _ z).comp ((r o).comp (LinearMap.proj b)))
    (hs : IsNaturalMap F F (-1) fun o =>
      (LinearMap.single R _ a).comp ((s o).comp (LinearMap.proj b)))
    (ri : ∀ o x, r o (i o x) = x) (st : ∀ o x, s o (t o x) = x) (si : ∀ o x, s o (i o x) = 0)
    (hsum : ∀ o y, i o (r o (y - t o (s o y))) + t o (s o y) = y) : Equivalent F F' := by
  have hd := fun o v => hF.diff_two hab hall hdeg ht o v
  refine (equivalent_of_contraction hF _ _ _ (hs.zsmul c) hi hr (fun o v => ?_) (fun o v => ?_)
    (fun o v => ?_) (fun o v => ?_) (fun o v => ?_) (fun o p hp v => ?_) fun o v => ?_).1
  · simp [hab.symm]
  · simp [hd, st, smul_smul, hc]
  · simp [si]
  · simp [hab.symm]
  · funext l
    rw [Subsingleton.elim l z]
    simp [ri]
  · have hp' : ∀ w, p w = Pi.single b (w b - t o (s o (w b))) := fun w => by
      funext l
      rcases hall l with rfl | rfl <;>
        simp [hp, hd, st, smul_smul, hc, hab, hab.symm]
    have key : ∀ y, i o (r o (y - t o (s o y))) = y - t o (s o y) := fun y =>
      eq_sub_of_add_eq (hsum o y)
    simp only [hp', LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
      Pi.single_eq_same, key]
    simp [map_sub, st]
  · rw [hF'.diff_eq_zero]
    funext l
    rw [Subsingleton.elim l z]
    simp [hd, hab.symm]

end StateFamily

end GlFoam
