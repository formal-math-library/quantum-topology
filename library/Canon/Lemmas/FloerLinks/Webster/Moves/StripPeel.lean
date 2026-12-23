/-
Strips over a ring with one strand less.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerFreeness

/-!
# Splitting off the last factor of a product of strips

Let `j : B → R` be such that the elements under `e` and under `f` are free on the right over `B`.
If the idempotent `g` of the outer right side is the image of an idempotent `g'` of `B`, then the
product of the strips from `e` to `f` and from `f` to `g` is bijective and has no higher `Tor`
once this holds for the strips of `B` between the pieces of `e`, an idempotent `f'` with
`j f'` under `f`, and `g'`.

## Main results

* `FloerLinks.Webster.IsRightFree.sum`: freeness of a sum of orthogonal idempotents.
* `FloerLinks.Webster.IsRightFree.pullHom_bijective_of_pieces`: bijectivity from the pieces.
* `FloerLinks.Webster.strip_product_of_pieces`: the splitting.
-/

noncomputable section

universe u v w

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

variable {B R : Type u} [Ring B] [Ring R] {j : B →ₙ+* R}

namespace IsRightFree

/-- A sum of orthogonal idempotents is free on the right if each of them is. -/
theorem sum {α : Type w} {U : Finset α} {E : α → R} {ι : α → Type v} {x : ∀ a, ι a → B}
    {y : ∀ a, ι a → R} (hidem : ∀ a ∈ U, IsIdempotentElem (E a))
    (horth : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → E a * E b = 0)
    (h : ∀ a ∈ U, IsRightFree j (E a) (x a) (y a)) :
    IsRightFree j (∑ a ∈ U, E a) (fun m : Σ a : U, ι a => x m.1 m.2) fun m => y m.1 m.2 := by
  classical
  have hleft : ∀ a ∈ U, ∀ b ∈ U, ∀ m, E a * y b m = if a = b then y b m else 0 := by
    intro a ha b hb m
    rw [← (h b hb).left_mul m, ← mul_assoc]
    split_ifs with hab
    · subst hab
      rw [(hidem a ha).eq]
    · rw [horth a ha b hb hab, zero_mul]
  refine ⟨fun m => (h _ m.1.2).idem _, fun m => ?_, fun m => (h _ m.1.2).mul_right _,
    fun z h₁ h₂ => ?_, fun c hc hs => ?_⟩
  · rw [Finset.sum_mul, Finset.sum_eq_single_of_mem (m.1 : α) m.1.2]
    · exact (h _ m.1.2).left_mul _
    · intro b hb hne
      rw [hleft b hb _ m.1.2, if_neg hne]
  · choose c hc hs using fun a : U => (h a a.2).exists_coeff (E a * z)
      (by rw [← mul_assoc, (hidem a a.2).eq]) (by rw [mul_assoc, h₂])
    let d : (Σ a : U, ι a) →₀ B :=
      ∑ a : U, (c a).mapDomain (Sigma.mk (β := fun a : U => ι a) a)
    have hd : ∀ m, d m = c m.1 m.2 := by
      rintro ⟨a, i⟩
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single a]
      · exact Finsupp.mapDomain_apply sigma_mk_injective _ _
      · intro b _ hne
        exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i', e⟩ => hne (congrArg Sigma.fst e)
      · simp
    refine ⟨d, fun m => by rw [hd]; exact hc _ _, ?_⟩
    rw [← Finsupp.sum_finsetSum_index (fun m => by simp)
      (fun m a b => by rw [map_add, mul_add])]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans
      ((Finset.sum_coe_sort U fun a => E a * z).trans (by rw [← Finset.sum_mul, h₁]))
    rw [Finsupp.sum_mapDomain_index (fun m => by simp) (fun m a b => by rw [map_add, mul_add])]
    exact hs a
  · refine Finsupp.ext fun ⟨a, i⟩ => ?_
    have hca : c.split a = 0 := by
      refine (h a a.2).eq_zero _ (fun m => ?_) ?_
      · rw [Finsupp.split_apply]
        exact hc ⟨a, m⟩
      have h0 := congrArg (E a * ·) hs
      simp only [mul_zero] at h0
      rw [Finsupp.sigma_sum, Finset.mul_sum, Finset.sum_eq_single a] at h0
      · rw [← h0, Finsupp.mul_sum]
        refine Finsupp.sum_congr fun m _ => ?_
        rw [← mul_assoc, hleft _ a.2 _ a.2, if_pos rfl]
      · intro b _ hne
        rw [Finsupp.mul_sum]
        refine Finset.sum_eq_zero fun m _ => ?_
        show E a * (y b m * j _) = 0
        rw [← mul_assoc, hleft _ a.2 _ b.2, if_neg fun e => hne (Subtype.ext e.symm), zero_mul]
      · intro hns
        have : c.split a = 0 := by
          by_contra hne
          exact hns ((Finsupp.mem_splitSupport_iff_nonzero c a).2 hne)
        simp [this]
    simpa [Finsupp.split_apply] using DFunLike.congr_fun hca i

variable {e : R} {f g : B} {he : IsIdempotentElem e} {hf : IsIdempotentElem f}
  {hg : IsIdempotentElem g} {ι : Type v} {u : ι → B} {w : ι → R}

/-- The product of a strip with one inside `B` is bijective if it is so for each piece. -/
theorem pullHom_bijective_of_pieces (h : IsRightFree j e u w)
    (hm : ∀ m, Function.Bijective (Strip.mulHom : BalancedTensorProduct hf.Corner
      (Strip (NonUnitalRingHom.id B) (h.idem m) (NonUnitalRingHom.id B) hf)
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) →+
        Strip (NonUnitalRingHom.id B) (h.idem m) (NonUnitalRingHom.id B) hg)) :
    Function.Bijective (Strip.pullHom : BalancedTensorProduct hf.Corner
      (Strip (NonUnitalRingHom.id R) he j hf)
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) →+
        Strip (NonUnitalRingHom.id R) he j hg) := by
  classical
  have hcomp : ∀ m z, Strip.mulHom (map (h.component (he := he) (hf := hf) m)
      (LinearMap.id : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg →ₗ[hf.Corner]
        Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) z) =
        h.component (he := he) (hf := hg) m (Strip.pullHom z) := fun m z =>
    DFunLike.congr_fun (addHom_ext
      (φ := Strip.mulHom.comp (map (h.component (he := he) (hf := hf) m)
        (LinearMap.id : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg →ₗ[hf.Corner]
        Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg)))
      (ψ := (h.component (he := he) (hf := hg) m).toAddMonoidHom.comp Strip.pullHom)
      fun x b => Strip.ext (by
        simp [component, h.coeff_mul (show e * x.val = x.val from x.left_val)
          (val_mul_one x)])) z
  have hsingle : ∀ m q, Strip.pullHom (map (h.single (he := he) (hf := hf) m)
      (LinearMap.id : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg →ₗ[hf.Corner]
        Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) q) =
        h.single (he := he) (hf := hg) m (Strip.mulHom q) := fun m q =>
    DFunLike.congr_fun (addHom_ext
      (φ := Strip.pullHom.comp (map (h.single (he := he) (hf := hf) m)
        (LinearMap.id : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg →ₗ[hf.Corner]
        Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg)))
      (ψ := (h.single (he := he) (hf := hg) m).toAddMonoidHom.comp Strip.mulHom)
      fun x b => Strip.ext (by simp [single, mul_assoc])) q
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · obtain ⟨S, hS⟩ : ∃ S : Finset ι, ∀ T, S ⊆ T →
        ∑ m ∈ T, map (h.single (he := he) (hf := hf) m) (LinearMap.id : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg →ₗ[hf.Corner]
        Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg)
          (map (h.component (he := he) (hf := hf) m) LinearMap.id z) = z := by
      clear hz
      induction z using tmul_induction with
      | zero => exact ⟨∅, fun T _ => by simp⟩
      | tmul x b =>
        refine ⟨(h.coeff x.val).support, fun T hT => ?_⟩
        simp only [map_tmulHom, LinearMap.id_apply]
        rw [← AddMonoidHom.finsetSum_apply, ← map_sum, h.sum_single_component x T hT]
      | add a b ha hb =>
        obtain ⟨S, hS⟩ := ha
        obtain ⟨S', hS'⟩ := hb
        refine ⟨S ∪ S', fun T hT => ?_⟩
        simp only [map_add, Finset.sum_add_distrib, hS T (Finset.union_subset_left hT),
          hS' T (Finset.union_subset_right hT)]
    rw [← hS S subset_rfl]
    refine Finset.sum_eq_zero fun m _ => ?_
    have h0 : map (h.component (he := he) (hf := hf) m) (LinearMap.id : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg →ₗ[hf.Corner]
        Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) z =
        0 := (hm m).1 (by rw [hcomp, hz, map_zero, map_zero])
    rw [h0, map_zero]
  · choose q hq using fun m => (hm m).2 (h.component (he := he) (hf := hg) m y)
    refine ⟨∑ m ∈ (h.coeff y.val).support,
      map (h.single (he := he) (hf := hf) m) LinearMap.id (q m), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← h.sum_single_component y _ subset_rfl]
    exact Finset.sum_congr rfl fun m _ => by rw [hsingle, hq]

end IsRightFree

attribute [local instance] tensorLeftModule tensorRightModule

/-- Tensoring with a linear bijection of the second factor is bijective. -/
theorem map_id_equiv_bijective {A : Type u} [Ring A] {M N N' : Type u} [AddCommGroup M]
    [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    (φ : N ≃ₗ[A] N') :
    Function.Bijective (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) (φ : N →ₗ[A] N')) :=
  Function.bijective_iff_has_inverse.2 ⟨map LinearMap.id (φ.symm : N' →ₗ[A] N),
    fun z => by simp [map_map, map_id], fun z => by simp [map_map, map_id]⟩

/-- Tensoring with a linear bijection of the first factor is bijective. -/
theorem map_equiv_id_bijective {A : Type u} [Ring A] {M M' N : Type u} [AddCommGroup M]
    [Module Aᵐᵒᵖ M] [AddCommGroup M'] [Module Aᵐᵒᵖ M'] [AddCommGroup N] [Module A N]
    (φ : M ≃ₗ[Aᵐᵒᵖ] M') :
    Function.Bijective (map (φ : M →ₗ[Aᵐᵒᵖ] M') (LinearMap.id : N →ₗ[A] N)) :=
  Function.bijective_iff_has_inverse.2 ⟨map (φ.symm : M' →ₗ[Aᵐᵒᵖ] M) LinearMap.id,
    fun z => by simp [map_map, map_id], fun z => by simp [map_map, map_id]⟩

section Factor

variable {A C : Type u} [Ring A] [Ring C] {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
  {X : Type u} [AddCommGroup X] [Module A X] [Module Cᵐᵒᵖ X] [SMulCommClass A Cᵐᵒᵖ X]
  {N' : Type u} [AddCommGroup N'] [Module C N'] {N : Type u} [AddCommGroup N] [Module A N]
  {S : Type u} [AddCommGroup S] [Module Cᵐᵒᵖ S]
  (eN : BalancedTensorProduct C X N' ≃ₗ[A] N) (eM : BalancedTensorProduct A M X ≃ₗ[Cᵐᵒᵖ] S)

/-- Higher `Tor` against a composite with a bimodule that is projective on either side. -/
theorem isTorAcyclic_of_factor [Module.Projective A X] [Module.Projective Cᵐᵒᵖ X]
    (eN : BalancedTensorProduct C X N' ≃ₗ[A] N) (eM : BalancedTensorProduct A M X ≃ₗ[Cᵐᵒᵖ] S)
    (h : IsTorAcyclic C S N') : IsTorAcyclic A M N := fun n =>
  ((torVanishes_tensor_iff (A := A) (B := C) (M := M) (X := X) (N := N') n).1
    ((h n).congr_left eM.symm)).congr_right eN

/-- A product that factors through an associated product is bijective with it. -/
theorem bijective_of_factor {T T' : Type*} [AddCommGroup T] [AddCommGroup T']
    {μ : BalancedTensorProduct A M N →+ T'} {π : BalancedTensorProduct C S N' →+ T}
    (c : T →+ T') (hc : Function.Bijective c) (hπ : Function.Bijective π)
    (key : ∀ m x y, μ (tmulHom A M N m (eN (tmulHom C X N' x y))) =
      c (π (tmulHom C S N' (eM (tmulHom A M X m x)) y))) : Function.Bijective μ := by
  let Φ := (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) (eN : _ →ₗ[A] N)).comp
    (tensorAssoc A C M X N').toAddMonoidHom
  have hΦ : Function.Bijective Φ :=
    (map_id_equiv_bijective eN).comp (tensorAssoc A C M X N').bijective
  have e : μ.comp Φ = c.comp (π.comp
      (map (eM : _ →ₗ[Cᵐᵒᵖ] S) (LinearMap.id : N' →ₗ[C] N'))) :=
    addHom_ext fun z y => by
      induction z using tmul_induction with
      | zero => simp
      | tmul m x => simpa [Φ] using key m x y
      | add p q hp hq => simp only [map_add, AddMonoidHom.add_apply, hp, hq]
  refine (Function.Bijective.of_comp_iff _ hΦ).1 ?_
  rw [show (μ : _ → T') ∘ Φ = _ from congrArg DFunLike.coe e]
  exact hc.comp (hπ.comp (map_equiv_id_bijective eM))

end Factor

/-- The product of the strips from `e` to `f` and from `f` to `g = j g'` is bijective and has no
higher `Tor` if this holds over `B` between the pieces of `e`, `f'` and `g'`. -/
theorem strip_product_of_pieces {e f g : R} {f' g' : B} {he : IsIdempotentElem e}
    {hf : IsIdempotentElem f} {hg : IsIdempotentElem g} {hf' : IsIdempotentElem f'}
    {hg' : IsIdempotentElem g'} (hjg : j g' = g) (h₁ : j f' * f = j f') (h₂ : f * j f' = j f')
    {κ : Type w} {uP : κ → B} {wP : κ → R} (hP : IsRightFree j f uP wP)
    (huP : ∀ m, f' * uP m = uP m ∧ uP m * f' = uP m)
    {ι : Type v} {u : ι → B} {w : ι → R} (hM : IsRightFree j e u w)
    (hIH : ∀ m, IsTorAcyclic hf'.Corner
        (Strip (NonUnitalRingHom.id B) (hM.idem m) (NonUnitalRingHom.id B) hf')
        (Strip (NonUnitalRingHom.id B) hf' (NonUnitalRingHom.id B) hg') ∧
      Function.Bijective (Strip.mulHom : BalancedTensorProduct hf'.Corner
        (Strip (NonUnitalRingHom.id B) (hM.idem m) (NonUnitalRingHom.id B) hf')
        (Strip (NonUnitalRingHom.id B) hf' (NonUnitalRingHom.id B) hg') →+
          Strip (NonUnitalRingHom.id B) (hM.idem m) (NonUnitalRingHom.id B) hg')) :
    IsTorAcyclic hf.Corner (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf)
        (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg) ∧
      Function.Bijective (Strip.mulHom : BalancedTensorProduct hf.Corner
        (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf)
        (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg) →+
          Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) := by
  have : Module.Projective hf'.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hf j hf') :=
    hP.projective huP
  have : Module.Projective hf.Corner (Strip (NonUnitalRingHom.id R) hf j hf') :=
    Strip.projective_of_le_right h₁ h₂
  let eN : BalancedTensorProduct hf'.Corner (Strip (NonUnitalRingHom.id R) hf j hf')
      (Strip (NonUnitalRingHom.id B) hf' (NonUnitalRingHom.id B) hg') ≃ₗ[hf.Corner]
      Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg :=
    (LinearEquiv.ofBijective Strip.pullLinear (hP.pullHom_bijective huP)).trans
      (Strip.congrRight (hjg : j g' = NonUnitalRingHom.id R g))
  let eM : BalancedTensorProduct hf.Corner
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf)
      (Strip (NonUnitalRingHom.id R) hf j hf') ≃ₗ[hf'.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R) he j hf' :=
    LinearEquiv.ofBijective Strip.mulLinearRight (Strip.mulHom_bijective_of_le_right h₁ h₂)
  exact ⟨isTorAcyclic_of_factor eN eM fun n => hM.torVanishes fun m => (hIH m).1 n,
    bijective_of_factor eN eM
      (Strip.congrRight (i := NonUnitalRingHom.id R) (he := he)
        (hjg : j g' = NonUnitalRingHom.id R g)).toLinearMap.toAddMonoidHom
      (LinearEquiv.bijective _) (hM.pullHom_bijective_of_pieces fun m => (hIH m).2)
      fun m x y => Strip.ext (mul_assoc m.val x.val (j y.val)).symm⟩

end FloerLinks.Webster

end
