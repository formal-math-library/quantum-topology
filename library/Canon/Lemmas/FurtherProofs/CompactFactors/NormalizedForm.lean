/-
The normalised invariant form of a simple Lie algebra and of a simple factor.
-/
import Canon.Lemmas.Lie.CartanConjugacy
import Canon.Lie.RootLength
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# The normalised invariant form of a simple Lie algebra

An invariant form on a simple Lie algebra is a multiple of the Killing form, and the condition that
long roots have square length two fixes the multiple.  Cartan subalgebras are conjugate, so it does
not matter in which of them the roots are taken.  In a semisimple Lie algebra the part of a Cartan
subalgebra in a simple ideal is a Cartan subalgebra of the ideal, with the same roots and lengths.

## Main statements

* `eq_of_isLongRootNormalized`: the normalised form does not depend on the Cartan subalgebra.
* `exists_isLongRootNormalized_restrict`: a normalised form is normalised on a simple factor.
-/

open Module LieAlgebra

namespace FurtherProofs.CompactFactors

/-- The value of the induced form on the linear forms of two vectors. -/
theorem dualForm_apply_apply {V : Type*} [AddCommGroup V] [Module ℂ V] {B : LinearMap.BilinForm ℂ V}
    (hB : Function.Bijective B) (x y : V) : B.dualForm (B x) (B y) = B x y := by
  have h (x : V) : (LinearEquiv.ofBijective B hB).symm (B x) = x :=
    (LinearEquiv.ofBijective B hB).symm_apply_apply x
  rw [LinearMap.BilinForm.dualForm, dif_pos hB, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h, h]

/-- The form induced by a multiple of a form. -/
theorem dualForm_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {B : LinearMap.BilinForm ℂ V}
    (hB : Function.Bijective B) (c : ℂ) : (c • B).dualForm = c⁻¹ • B.dualForm := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, inv_zero, zero_smul, LinearMap.BilinForm.dualForm]
    split_ifs <;> rfl
  have hcB : Function.Bijective (c • B) :=
    ((LinearEquiv.ofBijective B hB).trans (LinearEquiv.smulOfNeZero ℂ _ c hc)).bijective
  have h (x : V) : (c • B) (c⁻¹ • x) = B x := by
    rw [LinearMap.smul_apply, map_smul, smul_inv_smul₀ hc]
  refine LinearMap.ext fun l => LinearMap.ext fun m => ?_
  obtain ⟨x, rfl⟩ := hB.2 l
  obtain ⟨y, rfl⟩ := hB.2 m
  have := dualForm_apply_apply hcB (c⁻¹ • x) (c⁻¹ • y)
  rw [h, h] at this
  rw [this, LinearMap.smul_apply, LinearMap.smul_apply, dualForm_apply_apply hB, map_smul]

section Factor

variable {L L₁ : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  [LieRing L₁] [LieAlgebra ℂ L₁] {s : L₁ →ₗ⁅ℂ⁆ L}

/-- An element of the Lie algebra acts on an ideal as an element of the ideal. -/
theorem exists_lie_eq {I : LieIdeal ℂ L} (hI : (I : Set L) = Set.range s) (y : L) :
    ∃ z : L₁, ∀ x, ⁅y, s x⁆ = s ⁅z, x⁆ := by
  have hc := LieIdeal.isCompl_killingCompl I
  obtain ⟨i, hi, j, hj, rfl⟩ :=
    (LieSubmodule.mem_sup _ _ y).1 (hc.sup_eq_top ▸ LieSubmodule.mem_top y)
  obtain ⟨z, rfl⟩ : i ∈ Set.range s := hI ▸ hi
  refine ⟨z, fun x => ?_⟩
  have hx : s x ∈ I := by rw [← SetLike.mem_coe, hI]; exact ⟨x, rfl⟩
  have h0 : ⁅j, s x⁆ ∈ I ⊓ I.killingCompl :=
    ⟨lie_mem_right _ _ _ _ _ hx, lie_mem_left _ _ _ _ _ hj⟩
  rw [hc.inf_eq_bot, LieSubmodule.mem_bot] at h0
  rw [add_lie, h0, add_zero, LieHom.map_lie]

variable [IsSimple ℂ L₁] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

/-- An element of a Cartan subalgebra acts on an ideal as an element of the Cartan subalgebra that
lies in the ideal. -/
theorem exists_comap_lie_eq {I : LieIdeal ℂ L} (hI : (I : Set L) = Set.range s)
    (hs : Function.Injective s) (h : H) :
    ∃ z : H.comap s, ∀ x, ⁅(h : L), s x⁆ = s ⁅(z : L₁), x⁆ := by
  obtain ⟨z, hz⟩ := exists_lie_eq hI (h : L)
  refine ⟨⟨z, ?_⟩, hz⟩
  rw [LieSubalgebra.mem_comap, ← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
    LieSubalgebra.mem_normalizer_iff]
  intro h' hh'
  obtain ⟨z', hz'⟩ := exists_lie_eq hI h'
  have h0 : ⁅h', (h : L)⁆ = 0 := congrArg H.subtype (trivial_lie_zero H H ⟨h', hh'⟩ h)
  have hc : ⁅z', z⁆ ∈ LieAlgebra.center ℂ L₁ := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    refine hs ?_
    rw [← lie_skew, map_neg, lie_lie, map_sub, ← hz, ← hz', ← hz, ← hz', ← lie_lie, h0]
    simp
  rw [center_eq_bot, LieSubmodule.mem_bot] at hc
  rw [← lie_skew, hz', hc, map_zero, neg_zero]
  exact H.zero_mem

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- An invariant form pairs an ideal with an element as with the element of the ideal that acts on
the ideal in the same way. -/
theorem apply_eq_of_lie_eq {B : LinearMap.BilinForm ℂ L} (hB : B.lieInvariant L) {y : L} {z : L₁}
    (hz : ∀ x, ⁅y, s x⁆ = s ⁅z, x⁆) (x : L₁) : B (s x) y = B (s x) (s z) := by
  have hx : x ∈ (⁅(⊤ : LieIdeal ℂ L₁), (⊤ : LieIdeal ℂ L₁)⁆ : LieIdeal ℂ L₁).toSubmodule := by
    rw [lie_eq_self_of_isAtom_of_nonabelian _ (IsSimple.isAtom_top ℂ L₁)
      fun h => IsSimple.non_abelian ℂ ((lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).1 h)]
    trivial
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, -, v, -, rfl⟩ := hx
    rw [LieHom.map_lie, hB, hB, ← lie_skew, hz, ← lie_skew (s u), ← LieHom.map_lie]
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul a u _ hu => simp [hu]

/-- The part of a Cartan subalgebra in a simple ideal is a Cartan subalgebra of the ideal. -/
theorem isCartanSubalgebra_comap {I : LieIdeal ℂ L} (hI : (I : Set L) = Set.range s)
    (hs : Function.Injective s) : (H.comap s).IsCartanSubalgebra := by
  have : IsLieAbelian (H.comap s) := ⟨fun x y => Subtype.ext <| hs <| by
    have h := congrArg H.subtype (trivial_lie_zero H H ⟨s x, x.2⟩ ⟨s y, y.2⟩)
    simpa using h⟩
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)⟩
  rw [LieSubalgebra.mem_comap, ← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
    LieSubalgebra.mem_normalizer_iff']
  intro h hh
  obtain ⟨z, hz⟩ := exists_comap_lie_eq hI hs ⟨h, hh⟩
  rw [hz]
  exact (LieSubalgebra.mem_normalizer_iff' _ _).1 hx z z.2

variable (s H) in
/-- The part of a Cartan subalgebra in an ideal, as a part of the Cartan subalgebra. -/
def comapMap : H.comap s →ₗ[ℂ] H :=
  (s : L₁ →ₗ[ℂ] L).restrict (p := (H.comap s).toSubmodule) (q := H.toSubmodule) fun _ hx => hx

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L₁] [H.IsCartanSubalgebra] in
/-- A root of an ideal takes the same value at elements that act on the ideal in the same way. -/
theorem apply_eq_of_isRootOf {I : LieIdeal ℂ L} (hI : (I : Set L) = Set.range s) {γ : Dual ℂ H}
    (hγ : H.IsRootOf I γ) {h : H} {z : H.comap s} (hz : ∀ x, ⁅(h : L), s x⁆ = s ⁅(z : L₁), x⁆) :
    γ h = γ (comapMap s H z) := by
  obtain ⟨-, x, hxI, hx0, hx⟩ := hγ
  obtain ⟨x, rfl⟩ : x ∈ Set.range s := hI ▸ hxI
  refine smul_left_injective ℂ hx0 ?_
  change γ h • s x = γ (comapMap s H z) • s x
  rw [← hx, ← hx, hz, LieHom.map_lie]
  rfl

/-- The forms induced on the roots of an ideal by a form and by its restriction to the ideal. -/
theorem dualForm_comapMap {I : LieIdeal ℂ L} (hI : (I : Set L) = Set.range s)
    (hs : Function.Injective s) {B : LinearMap.BilinForm ℂ L} (hB : B.lieInvariant L)
    (hB' : B.IsSymm)
    (hb : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[ℂ] L) (H.incl : H →ₗ[ℂ] L)))
    {γ δ : Dual ℂ H} (hγ : H.IsRootOf I γ) (hδ : H.IsRootOf I δ) :
    (H.comap s).dualForm (B.compl₁₂ (s : L₁ →ₗ[ℂ] L) (s : L₁ →ₗ[ℂ] L)) (γ ∘ₗ comapMap s H)
      (δ ∘ₗ comapMap s H) = H.dualForm B γ δ := by
  set C := B.compl₁₂ (H.incl : H →ₗ[ℂ] L) (H.incl : H →ₗ[ℂ] L)
  set C₁ := (B.compl₁₂ (s : L₁ →ₗ[ℂ] L) (s : L₁ →ₗ[ℂ] L)).compl₁₂
    ((H.comap s).incl : H.comap s →ₗ[ℂ] L₁) ((H.comap s).incl : H.comap s →ₗ[ℂ] L₁)
  choose p hp using exists_comap_lie_eq (H := H) hI hs
  have hCp (z : H.comap s) (h : H) : C (comapMap s H z) h = C₁ z (p h) :=
    apply_eq_of_lie_eq hB (hp h) z
  have hcomm (z w : H.comap s) : C₁ z w = C₁ w z := hB'.eq _ _
  have hroot {γ : Dual ℂ H} (hγ : H.IsRootOf I γ) :
      ∃ z, C (comapMap s H z) = γ ∧ C₁ z = γ ∘ₗ comapMap s H := by
    obtain ⟨g, rfl⟩ := hb.2 γ
    have hg : C (comapMap s H (p g)) = C g := by
      ext h
      rw [hCp, apply_eq_of_isRootOf hI hγ (hp h), hcomm, ← hCp]
      exact hB'.eq _ _
    exact ⟨p g, hg, hg ▸ rfl⟩
  have hinj : Function.Injective C₁ := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h0 : comapMap s H z = 0 := hb.1 <| by
      ext h
      rw [hCp, hz]
      simp
    exact Subtype.ext (hs ((congrArg Subtype.val h0).trans (map_zero s).symm))
  have : FiniteDimensional ℂ L₁ := FiniteDimensional.of_injective (s : L₁ →ₗ[ℂ] L) hs
  have hb₁ : Function.Bijective C₁ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℂ) (V := H.comap s)).symm).1 hinj⟩
  obtain ⟨z, hz, hz₁⟩ := hroot hγ
  obtain ⟨w, hw, hw₁⟩ := hroot hδ
  rw [← hz₁, ← hw₁, ← hz, ← hw]
  exact (dualForm_apply_apply hb₁ z w).trans
    (dualForm_apply_apply hb (comapMap s H z) (comapMap s H w)).symm

/-- A root of a simple ideal restricts to a root of the ideal for its own part of the Cartan
subalgebra. -/
theorem isRootOf_comp_comapMap {I : LieIdeal ℂ L} (hI : (I : Set L) = Set.range s)
    (hs : Function.Injective s) {γ : Dual ℂ H} (hγ : H.IsRootOf I γ) :
    (H.comap s).IsRootOf ⊤ (γ ∘ₗ comapMap s H) := by
  refine ⟨fun h0 => hγ.1 ?_, ?_⟩
  · ext h
    obtain ⟨z, hz⟩ := exists_comap_lie_eq hI hs h
    rw [apply_eq_of_isRootOf hI hγ hz]
    exact LinearMap.congr_fun h0 z
  · obtain ⟨-, x, hxI, hx0, hx⟩ := hγ
    obtain ⟨x, rfl⟩ : x ∈ Set.range s := hI ▸ hxI
    refine ⟨x, LieSubmodule.mem_top _, fun h => hx0 (by rw [h, map_zero]), fun z => hs ?_⟩
    rw [LieHom.map_lie, map_smul]
    exact hx (comapMap s H z)

/-- A root of a simple ideal for its own part of the Cartan subalgebra is such a restriction. -/
theorem exists_isRootOf_comp_comapMap {I : LieIdeal ℂ L} (hI : (I : Set L) = Set.range s)
    (hs : Function.Injective s) {γ₁ : Dual ℂ (H.comap s)} (hγ₁ : (H.comap s).IsRootOf ⊤ γ₁) :
    ∃ γ, H.IsRootOf I γ ∧ γ ∘ₗ comapMap s H = γ₁ := by
  obtain ⟨h0, x, -, hx0, hx⟩ := hγ₁
  have hsx : s x ≠ 0 := fun h => hx0 (hs (h.trans (map_zero s).symm))
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℂ L, φ (s x) ≠ 0 := by
    simpa using (forall_dual_apply_eq_zero_iff ℂ (s x)).not.2 hsx
  let γ : Dual ℂ H := (φ (s x))⁻¹ • φ ∘ₗ (-ad ℂ L (s x)) ∘ₗ (H.incl : H →ₗ[ℂ] L)
  have hγ {h : H} {c : ℂ} (hc : ⁅(h : L), s x⁆ = c • s x) : γ h = c := by
    have : γ h = (φ (s x))⁻¹ * φ (-⁅s x, (h : L)⁆) := rfl
    rw [this, lie_skew, hc, map_smul, smul_eq_mul, mul_comm c, inv_mul_cancel_left₀ hφ]
  have hx' (z : H.comap s) : s ⁅(z : L₁), x⁆ = γ₁ z • s x := by rw [hx, map_smul]
  have hγ₁ : γ ∘ₗ comapMap s H = γ₁ := by
    ext z
    exact hγ ((LieHom.map_lie s _ _).symm.trans (hx' z))
  refine ⟨γ, ⟨fun h => h0 ?_, s x, ?_, hsx, fun h => ?_⟩, hγ₁⟩
  · rw [← hγ₁, h, LinearMap.zero_comp]
  · rw [← SetLike.mem_coe, hI]
    exact ⟨x, rfl⟩
  · obtain ⟨z, hz⟩ := exists_comap_lie_eq hI hs h
    have := (hz x).trans (hx' z)
    rw [hγ this, this]

/-- An ideal that is the image of a simple Lie algebra is simple. -/
theorem isSimple_of_range {I : LieIdeal ℂ L} (hI : (I : Set L) = Set.range s)
    (hs : Function.Injective s) : IsSimple ℂ I := by
  have hmem (x : L₁) : s x ∈ I := by
    rw [← SetLike.mem_coe, hI]
    exact ⟨x, rfl⟩
  refine IsSemisimple.isSimple_of_isAtom I ⟨fun h => ?_, fun J hJ => ?_⟩
  · have := IsSimple.nontrivial ℂ L₁
    obtain ⟨x, hx⟩ := exists_ne (0 : L₁)
    exact hx (hs (((LieSubmodule.mem_bot _).1 (h ▸ hmem x)).trans (map_zero s).symm))
  · have hJI {y : L} (hy : y ∈ J) : ∃ x, s x = y := by
      have : y ∈ (I : Set L) := hJ.le hy
      rwa [hI] at this
    rcases IsSimple.eq_bot_or_eq_top (R := ℂ) (J.comap s) with h | h
    · refine (LieSubmodule.eq_bot_iff _).2 fun y hy => ?_
      obtain ⟨x, rfl⟩ := hJI hy
      have : x ∈ J.comap s := LieIdeal.mem_comap.2 hy
      rw [h, LieSubmodule.mem_bot] at this
      rw [this, map_zero]
    · refine absurd (fun y hy => ?_) hJ.not_ge
      obtain ⟨x, rfl⟩ : y ∈ Set.range s := hI ▸ hy
      exact LieIdeal.mem_comap.1 (h ▸ LieSubmodule.mem_top x)

/-- A form that is normalised on a semisimple Lie algebra is normalised on a simple ideal. -/
theorem isLongRootNormalized_comap {I : LieIdeal ℂ L} (hI : (I : Set L) = Set.range s)
    (hs : Function.Injective s) {B : LinearMap.BilinForm ℂ L} (h : H.IsLongRootNormalized B) :
    (H.comap s).IsLongRootNormalized
      (B.compl₁₂ (s : L₁ →ₗ[ℂ] L) (s : L₁ →ₗ[ℂ] L)) := by
  obtain ⟨-, -, hB', hB, h⟩ := h
  have : FiniteDimensional ℂ L₁ := FiniteDimensional.of_injective (s : L₁ →ₗ[ℂ] L) hs
  have := isCartanSubalgebra_comap (H := H) hI hs
  refine ⟨this, inferInstance, ⟨fun x y => hB'.eq _ _⟩, fun x y z => ?_,
    fun I₁ hI₁ γ₁ hγ₁ hlong => ?_⟩
  · simpa using hB (s x) (s y) (s z)
  · obtain rfl : I₁ = ⊤ := (IsSimple.eq_bot_or_eq_top (R := ℂ) I₁).resolve_left fun h =>
      IsSimple.non_abelian ℂ (L := I₁) (h ▸ inferInstance)
    have hIs := isSimple_of_range hI hs
    obtain ⟨γ, hγ, rfl⟩ := exists_isRootOf_comp_comapMap hI hs hγ₁
    have hb : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[ℂ] L) (H.incl : H →ₗ[ℂ] L)) := by
      by_contra hb
      have h0 : H.dualForm B = 0 := dif_neg hb
      have := h I hIs γ hγ fun δ _ => ⟨0, zero_le_one, by simp [h0]⟩
      simp [h0] at this
    rw [dualForm_comapMap hI hs hB hB' hb hγ hγ]
    refine h I hIs γ hγ fun δ hδ => ?_
    have := hlong _ (isRootOf_comp_comapMap hI hs hδ)
    rwa [dualForm_comapMap hI hs hB hB' hb hγ hγ, dualForm_comapMap hI hs hB hB' hb hδ hδ] at this

end Factor

section Simple

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]

/-- An invariant form on a simple Lie algebra is a multiple of the Killing form. -/
theorem exists_eq_smul_killingForm [IsSimple ℂ L] {B : LinearMap.BilinForm ℂ L}
    (hB : B.lieInvariant L) : ∃ c : ℂ, B = c • killingForm ℂ L := by
  have hκ := IsKilling.killingForm_nondegenerate ℂ L
  have := IsSimple.nontrivial ℂ L
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue
    (((killingForm ℂ L).toDual hκ).symm.toLinearMap ∘ₗ B : Module.End ℂ L)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hB' : (B - c • killingForm ℂ L).lieInvariant L := fun x y z => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hB x y z,
      LieModule.traceForm_lieInvariant ℂ L L x y z]
    module
  let N : LieIdeal ℂ L :=
    { LinearMap.ker (B - c • killingForm ℂ L) with
      lie_mem := fun {x y} hy => LinearMap.ext fun z => by
        rw [hB', LinearMap.mem_ker.1 hy, LinearMap.zero_apply, LinearMap.zero_apply, neg_zero] }
  have hN : N = ⊤ := (IsSimple.eq_bot_or_eq_top N).resolve_left fun h => hv.2 <| by
    rw [← LieSubmodule.mem_bot (R := ℂ) (L := L), ← h]
    refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
    have h1 : ((killingForm ℂ L).toDual hκ).symm (B v) = c • v := hv.apply_eq_smul
    have h2 := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hκ) (B v) y
    rw [h1, map_smul] at h2
    exact sub_eq_zero.2 h2.symm
  refine ⟨c, sub_eq_zero.1 (LinearMap.ext fun x => ?_)⟩
  exact LinearMap.mem_ker.1 (show x ∈ N from hN ▸ LieSubmodule.mem_top x)

variable (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

/-- The Killing form identifies a Cartan subalgebra with its dual. -/
theorem bijective_killingForm :
    Function.Bijective ((killingForm ℂ L).compl₁₂ (H.incl : H →ₗ[ℂ] L) (H.incl : H →ₗ[ℂ] L)) :=
  (IsKilling.cartanEquivDual H).bijective

variable {H}

/-- The square length of a root in the Killing form is four by a sum of squares of integers. -/
theorem exists_dualForm_killingForm_eq (α : LieModule.Weight ℂ H L) (hα : α.IsNonZero) :
    ∃ n : ℕ, 0 < n ∧ H.dualForm (killingForm ℂ L) α.toLinear α.toLinear = 4 / n := by
  let t := (IsKilling.cartanEquivDual H).symm α.toLinear
  have ht : α t ≠ 0 := IsKilling.root_apply_cartanEquivDual_symm_ne_zero hα
  have hd : H.dualForm (killingForm ℂ L) α.toLinear α.toLinear = α t := by
    have h := dualForm_apply_apply (bijective_killingForm H) t t
    have ht : (killingForm ℂ L).compl₁₂ (H.incl : H →ₗ[ℂ] L) (H.incl : H →ₗ[ℂ] L) t =
      α.toLinear := (IsKilling.cartanEquivDual H).apply_symm_apply _
    rwa [ht] at h
  have hc := IsKilling.traceForm_coroot α (IsKilling.coroot α)
  rw [IsKilling.root_apply_coroot hα, ← restrict_killingForm,
    IsKilling.restrict_killingForm_eq_sum] at hc
  have hsq (z : ℤ) : (z : ℂ) * z = ((z.natAbs ^ 2 : ℕ) : ℂ) := by
    rw [← Int.cast_mul, ← Int.natAbs_mul_self, ← sq, Int.cast_natCast]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 • (α t)⁻¹ • (2 : ℂ) = n := by
    refine ⟨∑ β ∈ H.root,
      (LieModule.chainBotCoeff α β - LieModule.chainTopCoeff α β : ℤ).natAbs ^ 2, ?_⟩
    rw [← hc, LinearMap.sum_apply, LinearMap.sum_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      LieModule.Weight.toLinear_apply, IsKilling.apply_coroot_eq_cast α β, hsq]
  have hn0 : 2 • (α t)⁻¹ • (2 : ℂ) ≠ 0 := by simpa using ht
  refine ⟨n, Nat.pos_of_ne_zero fun h => hn0 (by rw [hn, h, Nat.cast_zero]), ?_⟩
  rw [hd, ← hn, eq_div_iff hn0, nsmul_eq_mul, smul_eq_mul]
  push_cast
  linear_combination 4 * mul_inv_cancel₀ ht

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] [H.IsCartanSubalgebra] in
/-- A root is a weight. -/
theorem exists_weight_of_isRootOf [LieRing.IsNilpotent H] {γ : Dual ℂ H} (hγ : H.IsRootOf ⊤ γ) :
    ∃ α : LieModule.Weight ℂ H L, (α : H → ℂ) = γ := by
  obtain ⟨-, x, -, hx0, hx⟩ := hγ
  refine ⟨⟨γ, fun h => hx0 ?_⟩, rfl⟩
  rw [← LieSubmodule.mem_bot (R := ℂ) (L := H), ← h, LieModule.mem_genWeightSpace]
  exact fun h => ⟨1, by simp [hx]⟩

/-- A simple Lie algebra has a long root for the Killing form. -/
theorem exists_longRoot [IsSimple ℂ L] :
    ∃ θ : Dual ℂ H, H.IsRootOf ⊤ θ ∧ ∀ γ, H.IsRootOf ⊤ γ → ∃ r : ℚ, r ≤ 1 ∧
      H.dualForm (killingForm ℂ L) γ γ = r * H.dualForm (killingForm ℂ L) θ θ := by
  choose! n hn hd using exists_dualForm_killingForm_eq (L := L) (H := H)
  have hne : H.root.Nonempty := by
    by_contra h
    have := RootPairing.IsIrreducible.nontrivial' (P := IsKilling.rootSystem H)
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    refine hx ((bijective_killingForm H).1 ?_)
    have h0 := IsKilling.restrict_killingForm_eq_sum (K := ℂ) (L := L) (H := H)
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at h0
    exact (LinearMap.congr_fun h0 x).trans (map_zero _).symm
  obtain ⟨θ, hθ, hmin⟩ := H.root.exists_min_image n hne
  replace hθ : θ.IsNonZero := by simpa using hθ
  have hθn : (n θ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hn θ hθ).ne'
  obtain ⟨x, hx0, hx⟩ := LieModule.exists_forall_lie_eq_smul ℂ H L θ
  refine ⟨θ.toLinear, ⟨fun h => hθ (LieModule.Weight.coe_toLinear_eq_zero_iff.1 h), x,
    LieSubmodule.mem_top _, hx0, hx⟩, fun γ hγ => ?_⟩
  obtain ⟨α, hα⟩ := exists_weight_of_isRootOf hγ
  obtain rfl : α.toLinear = γ := DFunLike.coe_injective hα
  have hα0 : α.IsNonZero := fun h => hγ.1 (LieModule.Weight.coe_toLinear_eq_zero_iff.2 h)
  refine ⟨n θ / n α, (div_le_one (by exact_mod_cast hn α hα0)).2
    (by exact_mod_cast hmin α (by simpa using hα0)), ?_⟩
  rw [hd α hα0, hd θ hθ]
  push_cast
  field_simp

/-- The normalised form on a simple Lie algebra does not depend on the Cartan subalgebra. -/
theorem eq_of_isLongRootNormalized [IsSimple ℂ L] {H H' : LieSubalgebra ℂ L}
    {β β' : LinearMap.BilinForm ℂ L} (h : H.IsLongRootNormalized β)
    (h' : H'.IsLongRootNormalized β') : β = β' := by
  have hH := h.1
  have hH' := h'.1
  obtain ⟨c, rfl⟩ := exists_eq_smul_killingForm h.2.2.2.1
  obtain ⟨c', rfl⟩ := exists_eq_smul_killingForm h'.2.2.2.1
  obtain ⟨φ, hφ⟩ := exists_lieEquiv_map_cartan_eq H H'
  obtain ⟨θ, hθ, hlong⟩ := exists_longRoot (H := H')
  have hs : IsSimple ℂ (⊤ : LieIdeal ℂ L) :=
    isSimple_of_range (s := LieHom.id) (by simp) Function.injective_id
  have key {c : ℂ} (h : H'.IsLongRootNormalized (c • killingForm ℂ L)) :
      c⁻¹ * H'.dualForm (killingForm ℂ L) θ θ = 2 := by
    have hd (γ : Dual ℂ H') :
        H'.dualForm (c • killingForm ℂ L) γ γ = c⁻¹ * H'.dualForm (killingForm ℂ L) γ γ :=
      LinearMap.congr_fun₂ (dualForm_smul (bijective_killingForm H') c) γ γ
    rw [← hd]
    refine h.2.2.2.2 ⊤ hs θ hθ fun γ hγ => ?_
    obtain ⟨r, hr, hγr⟩ := hlong γ hγ
    exact ⟨r, hr, by rw [hd, hd, hγr, mul_left_comm]⟩
  have hc := key (c := c) <| by
    have := isLongRootNormalized_comap (s := φ.toLieHom) (I := ⊤) (by
      rw [LieSubmodule.top_coe, eq_comm, Set.range_eq_univ]; exact φ.surjective) φ.injective h
    convert this using 1
    · rw [← hφ]
      ext x
      simp
    · ext x y
      exact (congrArg (c * ·) (killingForm_of_equiv_apply φ x y)).symm
  have h0 : H'.dualForm (killingForm ℂ L) θ θ ≠ 0 := right_ne_zero_of_mul (hc ▸ two_ne_zero)
  rw [inv_injective (mul_right_cancel₀ h0 (hc.trans (key h').symm))]

end Simple

/-- A normalised form on a semisimple Lie algebra is normalised on a simple factor. -/
theorem exists_isLongRootNormalized_restrict {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
    {β : LinearMap.BilinForm ℂ L} (h : H.IsLongRootNormalized β) {L₁ : Type*} [LieRing L₁]
    [LieAlgebra ℂ L₁] [IsSimple ℂ L₁] (s : L₁ →ₗ⁅ℂ⁆ L) (hs : Function.Injective s)
    (hr : ∃ I : LieIdeal ℂ L, (I : Set L) = Set.range s) :
    ∃ H₁ : LieSubalgebra ℂ L₁,
      H₁.IsLongRootNormalized (β.compl₁₂ (s : L₁ →ₗ[ℂ] L) (s : L₁ →ₗ[ℂ] L)) :=
  have := h.1
  have ⟨_, hI⟩ := hr
  ⟨H.comap s, isLongRootNormalized_comap hI hs h⟩

end FurtherProofs.CompactFactors
