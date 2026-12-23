/-
Modules induced along a multiplicative map, against strips.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.StrandEnds
import Canon.Lemmas.FloerLinks.Webster.Moves.StripPeel

/-!
# Induced modules and strips

Let `j : B → R` be multiplicative and let `f` be an idempotent of `B` with `j f` under the
idempotent `e` of `R`. A right module `M` over the corner of `f` induces the module
`M ⊗ j f R e` over the corner of `e`. Its higher `Tor` against the strip from `e` to `g` vanishes
once that of `M` against the strips from `j f` vanishes, and its product with that strip is the
module induced towards `g`. If the elements above `g` are free on the left over `B`, this passes
to the pieces inside `B`, and these split further along a map into `B`.

The intended case has for `j` the juxtaposition of two blocks of strands and for `g` the idempotent
of an order of red colours.

## Main definitions

* `FloerLinks.Webster.inducedProductEquiv`: the product of an induced module with a strip.

## Main results

* `FloerLinks.Webster.isTorAcyclic_induced`, `FloerLinks.Webster.isTorAcyclic_of_pieces`,
  `FloerLinks.Webster.isTorAcyclic_piece`: the vanishing.
* `FloerLinks.Webster.IsLeftFree.pushHom_bijective`: products with strips inside `B`.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {B R : Type u} [Ring B] [Ring R] {j : B →ₙ+* R} {e g : R} {f : B}
  {he : IsIdempotentElem e} {hg : IsIdempotentElem g} {hf : IsIdempotentElem f} {M : Type u}
  [AddCommGroup M] [Module hf.Cornerᵐᵒᵖ M]

section Induced

variable (h₁ : j f * e = j f) (h₂ : e * j f = j f)

include h₁ h₂

/-- The higher `Tor` of an induced module against a strip vanishes once that of the module against
the strips from `j f` vanishes. -/
theorem isTorAcyclic_induced
    (he' : IsTorAcyclic hf.Corner M (Strip j hf (NonUnitalRingHom.id R) he))
    (hg' : IsTorAcyclic hf.Corner M (Strip j hf (NonUnitalRingHom.id R) hg)) :
    IsTorAcyclic he.Corner
      (BalancedTensorProduct hf.Corner M (Strip j hf (NonUnitalRingHom.id R) he))
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) := by
  have : Module.Projective he.Cornerᵐᵒᵖ (Strip j hf (NonUnitalRingHom.id R) he) :=
    Strip.projective_of_le_left h₁ h₂
  exact IsTorAcyclic.tensor isTorAcyclic_of_projective_left he' fun n =>
    (hg' n).congr_right (LinearEquiv.ofBijective Strip.mulLinearLeft
      (Strip.mulHom_bijective_of_le_left h₁ h₂)).symm

/-- The product of an induced module with a strip is the module induced towards the end of the
strip. -/
def inducedProductEquiv :
    BalancedTensorProduct he.Corner
        (BalancedTensorProduct hf.Corner M (Strip j hf (NonUnitalRingHom.id R) he))
        (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) ≃ₗ[hg.Cornerᵐᵒᵖ]
      BalancedTensorProduct hf.Corner M (Strip j hf (NonUnitalRingHom.id R) hg) :=
  LinearEquiv.ofBijective
    { toFun := fun z => map (LinearMap.id : M →ₗ[hf.Cornerᵐᵒᵖ] M) Strip.mulLinearLeft
        (tensorAssoc hf.Corner he.Corner M (Strip j hf (NonUnitalRingHom.id R) he)
          (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) z)
      map_add' := fun z z' => by simp only [map_add]
      map_smul' := fun b z => by
        induction z using tmul_induction with
        | zero => simp
        | tmul m y =>
          induction m using tmul_induction with
          | zero => simp
          | tmul m x =>
            simp only [map_tmulHom, tensorAssoc_tmul, smul_tmul_right, LinearMap.id_apply,
              RingHom.id_apply, Strip.mulLinearLeft_apply]
            exact congrArg _ (Strip.ext (by simp [mul_assoc]))
          | add p q hp hq =>
            simp only [map_add, AddMonoidHom.add_apply, smul_add, RingHom.id_apply] at hp hq ⊢
            rw [hp, hq]
        | add p q hp hq => simp only [smul_add, map_add, hp, hq] }
    ((map_id_equiv_bijective (M := M) (LinearEquiv.ofBijective Strip.mulLinearLeft
      (Strip.mulHom_bijective_of_le_left h₁ h₂))).comp (tensorAssoc hf.Corner he.Corner M
        (Strip j hf (NonUnitalRingHom.id R) he)
        (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg)).bijective)

theorem inducedProductEquiv_tmul (m : M) (x : Strip j hf (NonUnitalRingHom.id R) he)
    (y : Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) :
    inducedProductEquiv h₁ h₂ (tmulHom he.Corner _ _ (tmulHom hf.Corner M _ m x) y) =
      tmulHom hf.Corner M _ m (Strip.mulHom (tmulHom he.Corner _ _ x y)) :=
  rfl

end Induced

/-- The higher `Tor` against the elements above `g` vanishes if it does against their pieces. -/
theorem isTorAcyclic_of_pieces {ι : Type v} {u : ι → B} {w : ι → R} (h : IsLeftFree j g u w)
    (hM : ∀ m, IsTorAcyclic hf.Corner M
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) (h.idem m))) :
    IsTorAcyclic hf.Corner M (Strip j hf (NonUnitalRingHom.id R) hg) :=
  fun n => h.torVanishes fun m => hM m n

/-- A piece `v = j' v'` inside `B`, split along a map `j' : A → B` with `j' f'` under `f` over
which the elements under `f` are free on the right: the higher `Tor` against the piece vanishes if
that of the restricted module against the strip from `f'` to `v'` inside `A` does. -/
theorem isTorAcyclic_piece {A : Type u} [Ring A] {j' : A →ₙ+* B} {f' v' : A} {v : B}
    {hf' : IsIdempotentElem f'} {hv' : IsIdempotentElem v'} {hv : IsIdempotentElem v}
    (hjv : j' v' = v) {ι : Type v} {u : ι → A} {w : ι → B} (h : IsRightFree j' f u w)
    (hu : ∀ m, f' * u m = u m ∧ u m * f' = u m) (h₁ : j' f' * f = j' f') (h₂ : f * j' f' = j' f')
    (hM : IsTorAcyclic hf'.Corner
      (BalancedTensorProduct hf.Corner M (Strip (NonUnitalRingHom.id B) hf j' hf'))
      (Strip (NonUnitalRingHom.id A) hf' (NonUnitalRingHom.id A) hv')) :
    IsTorAcyclic hf.Corner M (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hv) := by
  have : Module.Projective hf'.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id B) hf j' hf') :=
    h.projective hu
  have : Module.Projective hf.Corner (Strip (NonUnitalRingHom.id B) hf j' hf') :=
    Strip.projective_of_le_right h₁ h₂
  exact isTorAcyclic_of_factor
    ((LinearEquiv.ofBijective Strip.pullLinear (h.pullHom_bijective hu)).trans
      (Strip.congrRight (hjv : j' v' = NonUnitalRingHom.id B v)))
    (LinearEquiv.refl _ _) hM

/-- The product of a strip inside `B` with the elements above `g` is bijective if their pieces lie
in the middle corner. -/
theorem IsLeftFree.pushHom_bijective {f' : B} {hf' : IsIdempotentElem f'} {ι : Type v}
    {u : ι → B} {w : ι → R} (h : IsLeftFree j g u w)
    (hu : ∀ m, f' * u m = u m ∧ u m * f' = u m) :
    Function.Bijective (Strip.pushHom : BalancedTensorProduct hf'.Corner
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg) →+ Strip j hf (NonUnitalRingHom.id R) hg) := by
  classical
  let x : ι → Strip j hf' (NonUnitalRingHom.id R) hg := fun m => h.single m
    (Strip.mk (u m) (hu m).1 (h.idem m).eq)
  have hmem : ∀ (y : Strip j hf (NonUnitalRingHom.id R) hg) m,
      h.coeff y.val m * f' = h.coeff y.val m := fun y m => by
    rw [← h.coeff_fix y.val m, mul_assoc, (hu m).2]
  let term : Strip j hf (NonUnitalRingHom.id R) hg → ι → BalancedTensorProduct hf'.Corner
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg) := fun y m =>
    tmulHom _ _ _ (Strip.mk (h.coeff y.val m) (h.idem_mul_coeff y m) (hmem y m)) (x m)
  have hterm : ∀ y m, m ∉ (h.coeff y.val).support → term y m = 0 := fun y m hm => by
    show tmulHom _ _ _ _ (x m) = 0
    rw [show Strip.mk (h.coeff y.val m) (h.idem_mul_coeff y m) (hmem y m) =
      (0 : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf') from
        Strip.ext (Finsupp.notMem_support_iff.1 hm), map_zero, AddMonoidHom.zero_apply]
  let inv : Strip j hf (NonUnitalRingHom.id R) hg →+ BalancedTensorProduct hf'.Corner
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg) :=
    AddMonoidHom.mk' (fun y => ∑ m ∈ (h.coeff y.val).support, term y m) fun y z => by
      set T := (h.coeff (y + z).val).support ∪ (h.coeff y.val).support ∪ (h.coeff z.val).support
      rw [Finset.sum_subset (s₁ := (h.coeff (y + z).val).support) (s₂ := T)
          (by intro a ha; simp only [T, Finset.mem_union]; exact Or.inl (Or.inl ha))
          (fun m _ => hterm _ m),
        Finset.sum_subset (s₁ := (h.coeff y.val).support) (s₂ := T) (by intro a ha; simp [T, ha])
          (fun m _ => hterm _ m),
        Finset.sum_subset (s₁ := (h.coeff z.val).support) (s₂ := T) (by intro a ha; simp [T, ha])
          (fun m _ => hterm _ m), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      show tmulHom _ _ _ _ (x m) = tmulHom _ _ _ _ (x m) + tmulHom _ _ _ _ (x m)
      rw [← AddMonoidHom.add_apply, ← map_add]
      refine congrArg (tmulHom hf'.Corner _ _ · (x m)) (Strip.ext ?_)
      simp [h.coeff_add (IsLeftFree.one_mul_val y) (show y.val * g = y.val from y.val_right)
        (IsLeftFree.one_mul_val z) (show z.val * g = z.val from z.val_right)]
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun z => ?_, fun y => Strip.ext ?_⟩
  · refine DFunLike.congr_fun (addHom_ext (φ := inv.comp Strip.pushHom)
      (ψ := AddMonoidHom.id _) fun b y => ?_) z
    set y' := Strip.pushHom (tmulHom hf'.Corner _ _ b y)
    show ∑ m ∈ (h.coeff y'.val).support, term y' m = _
    set T := (h.coeff y'.val).support ∪ (h.coeff y.val).support
    rw [Finset.sum_subset (s₁ := (h.coeff y'.val).support) (s₂ := T)
      (by intro a ha; simp only [T, Finset.mem_union]; exact Or.inl ha)
      (fun m _ => hterm _ m), AddMonoidHom.id_apply]
    conv_rhs => rw [← h.sum_single_component y T (by intro a ha; simp [T, ha]), map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    let c : hf'.Corner := toCorner hf' (h.coeff y.val m)
      (h.idem_mul_coeff y m) (by rw [← h.coeff_fix y.val m, mul_assoc, (hu m).2])
    let t := tmulHom hf'.Corner (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg)
    calc term y' m = t (op c • b) (x m) := by
          refine congrArg (t · (x m)) (Strip.ext ?_)
          simp [y', c, h.coeff_mul (IsLeftFree.one_mul_val y)
            (show y.val * g = y.val from y.val_right)]
      _ = t b (c • x m) := tmulHom_balanced (D := hf'.Corner) b c (x m)
      _ = _ := by
          refine congrArg (t b) (Strip.ext ?_)
          simp [x, c, IsLeftFree.single, IsLeftFree.component, ← mul_assoc, ← map_mul, h.coeff_fix]
  · show (Strip.pushHom (∑ m ∈ (h.coeff y.val).support, term y m)).val = y.val
    rw [map_sum, Strip.val_sum]
    conv_rhs => rw [← h.sum_coeff (IsLeftFree.one_mul_val y) (show y.val * g = y.val from y.val_right)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [term, x, IsLeftFree.single, ← mul_assoc, ← map_mul, h.coeff_fix]

end FloerLinks.Webster

end
