import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Stably
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Universal

/-!
# Twisted K-theory on one universal bundle

Over a compact space the group of Fredholm families on all twisted Hilbert bundles is the set of
homotopy classes of families on any one bundle that contains every other.  If there are elements
with `c = -1`, only those families count that do not change when a family of involutions is added;
without such elements all families are of this kind.

## Main definitions

* `FurtherNotions.TwistedFredholm.IsAbsorbing`: the families that do not change when a family of
  involutions is added.

## Main results

* `FurtherNotions.TwistedHilbertBundle.IsUniversal.mk_eq_mk_iff`: absorbing families on a universal
  bundle have one class if and only if they are homotopic.
* `FurtherNotions.TwistedHilbertBundle.IsUniversal.exists_mk_eq`: every class is that of an absorbing
  family.
* `FurtherNotions.TwistedHilbertBundle.IsUniversal.isAbsorbing`: without elements with `c = -1` all
  families are absorbing.
* `FurtherNotions.FredholmK.exists_universalHilbertBundle`: the three statements together.
-/

noncomputable section

open KTheory TopologicalSpace
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

open HilbertSum TwistedHilbertBundle TwistedFredholm

variable {τ : EquivariantTwist}

namespace TwistedHilbertBundle

variable {H H' W : TwistedHilbertBundle τ}

section Doubling

variable {s t : C(τ.space, H.fiber →L[ℂ] H.fiber)} (h : IsDoubling s t) (hs : H.IsEven H s)
  (ht : H.IsEven H t)

include h hs ht

/-- Two complementary isometries split a bundle into two copies of itself. -/
def doublingSplitting : H.Splitting H H where
  fst := adj s
  snd := adj t
  norm_sq x v := by
    have e : s x (adj s x v) + t x (adj t x v) = v :=
      DFunLike.congr_fun (DFunLike.congr_fun h.add_eq x) v
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) (adj t x v),
      ← inner_self_eq_norm_sq (𝕜 := ℂ) v, adj_inner_left, adj_inner_left, ← map_add,
      ← inner_add_right, e]
  surjective x v₁ v₂ := by
    have e₁ : adj s x (s x v₁) = v₁ := DFunLike.congr_fun (DFunLike.congr_fun h.star_mul_left x) v₁
    have e₂ : adj t x (t x v₂) = v₂ :=
      DFunLike.congr_fun (DFunLike.congr_fun h.star_mul_right x) v₂
    have e₃ : adj s x (t x v₂) = 0 :=
      DFunLike.congr_fun (DFunLike.congr_fun h.star_left_mul_right x) v₂
    have e₄ : adj t x (s x v₁) = 0 :=
      DFunLike.congr_fun (DFunLike.congr_fun h.star_right_mul_left x) v₁
    exact ⟨s x v₁ + t x v₂, by rw [map_add, e₁, e₃, add_zero], by rw [map_add, e₂, e₄, zero_add]⟩
  fst_op := hs.adj.map_op
  snd_op := ht.adj.map_op
  fst_grading := hs.adj.map_grading
  snd_grading := ht.adj.map_grading

/-- A block sum of two families is isomorphic to their direct sum. -/
lemma isIso_prod_of_diag {F F' G : H.OddFredholm} (hG : G.toFun = diag s t F.toFun F'.toFun) :
    IsIso ⟨H, G⟩ (.prod ⟨H, F⟩ ⟨H, F'⟩) := by
  have h₁ : star s * G.toFun = F.toFun * star s := by rw [hG, h.star_left_mul_diag]
  have h₂ : star t * G.toFun = F'.toFun * star t := by rw [hG, h.star_right_mul_diag]
  exact isDirectSum_iff.1 ((doublingSplitting h hs ht).isDirectSum (P := ⟨H, G⟩) (Q := ⟨H, F⟩)
    (R := ⟨H, F'⟩) (fun x v => DFunLike.congr_fun (DFunLike.congr_fun h₁ x) v)
    fun x v => DFunLike.congr_fun (DFunLike.congr_fun h₂ x) v)

end Doubling

/-- Isomorphic families on one bundle are conjugate. -/
lemma exists_eq_conj {F F' : H.OddFredholm} (h : IsIso ⟨H, F⟩ ⟨H, F'⟩) :
    ∃ u ∈ H.even, u ∈ unitary C(τ.space, H.fiber →L[ℂ] H.fiber) ∧
      F'.toFun = u * F.toFun * star u := by
  obtain ⟨u, hu⟩ := h
  have hu₁ : u.toFun ∈ unitary C(τ.space, H.fiber →L[ℂ] H.fiber) := by
    rw [Unitary.mem_iff]
    exact ⟨ContinuousMap.ext fun x => ContinuousLinearMap.ext (u.inv_apply x),
      ContinuousMap.ext fun x => ContinuousLinearMap.ext (u.apply_inv x)⟩
  have e : u.toFun * F.toFun = F'.toFun * u.toFun :=
    ContinuousMap.ext fun x => ContinuousLinearMap.ext (hu x)
  exact ⟨u.toFun, ⟨u.map_op, u.map_grading⟩, hu₁, by
    rw [e, mul_assoc, Unitary.mul_star_self_of_mem hu₁, mul_one]⟩

/-- Homotopy up to isomorphism of families on one bundle. -/
lemma exists_homotopic_of_isHomotopic {F F' : H.OddFredholm} (h : IsHomotopic ⟨H, F⟩ ⟨H, F'⟩) :
    ∃ G : H.OddFredholm, Homotopic ⟨H, F⟩ ⟨H, G⟩ ∧ IsIso ⟨H, G⟩ ⟨H, F'⟩ := by
  obtain ⟨T, h, h'⟩ := h
  obtain ⟨H', G, hG, h₀, rfl⟩ := id h
  obtain ⟨rfl, -⟩ := TwistedFredholm.mk.inj h₀
  exact ⟨G 1, h, h'⟩

section Copies

variable [CompactSpace τ.space] [FiniteDimensional ℂ W.fiber] {J : W.OddFredholm}
  (hJ : ∀ x, J.toFun x * J.toFun x = 1) {F F' : W.copies.OddFredholm}

/-- **A family on infinitely many copies that absorbs the involution on every copy is homotopic to
the families to which it is homotopic up to isomorphism.** -/
theorem homotopic_of_isHomotopic
    (hF : IsHomotopic ⟨W.copies, F⟩ (.prod ⟨W.copies, F⟩ ⟨W.copies, J.copies hJ⟩))
    (h : IsHomotopic ⟨W.copies, F⟩ ⟨W.copies, F'⟩) :
    Homotopic ⟨W.copies, F⟩ ⟨W.copies, F'⟩ := by
  let D := absorption J hJ
  obtain ⟨G, hG⟩ := D.diag_mem F.toFun ⟨F, rfl⟩
  have h₁ := isIso_prod_of_diag D.isDoubling D.s_mem D.t_mem (F' := J.copies hJ) hG
  obtain ⟨T, hT, hT'⟩ := exists_homotopic_of_isHomotopic (hF.trans h₁.symm.isHomotopic)
  obtain ⟨S, hS, hS'⟩ := exists_homotopic_of_isHomotopic h
  obtain ⟨v, hv, hv₁, hv'⟩ := exists_eq_conj hT'.symm
  obtain ⟨w, hw, hw₁, hw'⟩ := exists_eq_conj hS'
  rw [homotopic_iff_joinedIn] at hT hS ⊢
  have hc : D.Carries T.toFun (v * D.t) := by
    rw [hv', hG]
    exact (Absorption.carries_diag F.toFun).conj hv hv₁
  rw [hw']
  exact hT.trans ((hc.joinedIn_conj (show T.toFun ∈ D.family from ⟨T, rfl⟩) hw hw₁).trans
    (JoinedIn.conj (D := D) (hT.symm.trans hS) hw (Absorption.proj_mem_unitary hw₁)))

end Copies

namespace Iso

lemma isIso_pull (f : H.Iso H') (F : H'.OddFredholm) : IsIso ⟨H, f.pull F⟩ ⟨H', F⟩ :=
  ⟨f, f.toFun_pull F⟩

lemma pull_pull_symm (f : H.Iso H') (F : H.OddFredholm) : f.pull (f.symm.pull F) = F := by
  have e (x v) : f.symm.toFun x (f.toFun x v) = v := f.inv_apply x v
  refine OddFredholm.ext fun x => ContinuousLinearMap.ext fun v => ?_
  refine f.injective x ((f.toFun_pull _ x v).trans ?_)
  refine f.symm.injective x ((f.symm.toFun_pull F x _).trans ?_)
  rw [e, e]

/-- Homotopies are carried along equivalences. -/
lemma homotopic_pull (f : H.Iso H') {F F' : H'.OddFredholm}
    (h : Homotopic ⟨H', F⟩ ⟨H', F'⟩) : Homotopic ⟨H, f.pull F⟩ ⟨H, f.pull F'⟩ := by
  obtain ⟨K, G, hG, h₀, h₁⟩ := h
  obtain ⟨rfl, h₀⟩ := TwistedFredholm.mk.inj h₀
  obtain rfl := eq_of_heq h₀
  obtain rfl := eq_of_heq (TwistedFredholm.mk.inj h₁).2
  exact ⟨H, fun t => f.pull (G t), (f.symm.toFun.continuous.comp continuous_snd).clm_comp
    (hG.clm_comp (f.toFun.continuous.comp continuous_snd)), rfl, rfl⟩

end Iso

end TwistedHilbertBundle

namespace TwistedFredholm

variable {P Q R : TwistedFredholm τ}

/-- A family that does not change, up to homotopy and isomorphism, when a family of involutions is
added. -/
def IsAbsorbing (P : TwistedFredholm τ) : Prop :=
  ∀ R : TwistedFredholm τ, SeparableSpace R.bundle.fiber → R.IsInvolution →
    (P.prod R).IsHomotopic P

lemma IsAbsorbing.of_isHomotopic (hP : P.IsAbsorbing) (h : P.IsHomotopic Q) : Q.IsAbsorbing :=
  fun R hR hR₁ => (h.symm.prod_left R).trans ((hP R hR hR₁).trans h)

variable [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)]

variable (τ) in
lemma isInvolution_involutions : (involutions τ).IsInvolution := fun x =>
  mapC_mul_self (swap_mul_self x)

/-- Infinitely many exchanges absorb every family of involutions. -/
lemma IsInvolution.isIso_prod (hR : R.IsInvolution) (h : SeparableSpace R.bundle.fiber) :
    (R.prod (involutions τ)).IsIso (involutions τ) := by
  obtain ⟨κ, hκ, hκ₁⟩ := exists_complement (L := R.bundle) (B := .trivial τ)
    (F := (trivial τ).operator) (η := 0) (G := R.operator)
    ⟨fun _ _ _ => (map_zero _).symm, fun _ _ => (map_zero _).symm⟩
    (fun _ v => by rw [Subsingleton.elim v 0, map_zero, norm_zero, norm_zero])
    (fun _ _ => map_zero _) fun x v _ => DFunLike.congr_fun (hR x) v
  exact (hκ.isIso swap_mul_self (F := (trivial τ).operator) (fun _ _ => map_zero _) hκ₁).trans
    ((isIso_prod_comm (trivial τ) _).trans (isIso_prod_trivial _).symm)

/-- Sums with infinitely many exchanges are absorbing. -/
lemma isAbsorbing_prod_involutions (P : TwistedFredholm τ) :
    (P.prod (involutions τ)).IsAbsorbing := fun R hR hR₁ =>
  (isIso_prod_assoc P _ R).isHomotopic.trans ((IsIso.refl P).isHomotopic.prod
    ((isIso_prod_comm _ R).trans (hR₁.isIso_prod hR)).isHomotopic)

/-- A family is absorbing if it absorbs infinitely many exchanges. -/
lemma isAbsorbing_iff : P.IsAbsorbing ↔ (P.prod (involutions τ)).IsHomotopic P :=
  ⟨fun h => h _ inferInstance (isInvolution_involutions τ), fun h =>
    (isAbsorbing_prod_involutions P).of_isHomotopic h⟩

/-- Without elements with `c = -1` every family on infinitely many copies is absorbing. -/
lemma isAbsorbing_copies [CompactSpace τ.space] (hc : ∀ g, τ.paritySign g = 1)
    (F : (double τ).copies.OddFredholm) : IsAbsorbing ⟨(double τ).copies, F⟩ := by
  let D := absorption (swap τ) swap_mul_self
  let ε := (double τ).copies.grading
  have hε : ε ∈ D.even := ⟨fun e x v => by
    have h := (double τ).copies.op_grading e x v
    rw [hc, Units.val_one, Int.cast_one, one_smul] at h
    exact h.symm, fun _ _ => rfl⟩
  have hF : F.toFun * (swaps τ).toFun ∈ D.even := ⟨fun e x v => by
    show F.toFun _ ((swaps τ).toFun _ _) = (double τ).copies.op e x (F.toFun x _)
    rw [OddFredholm.toFun_op, map_smul, OddFredholm.toFun_op, hc, Units.val_one, Int.cast_one,
      one_smul, one_smul]
    rfl, fun x v => by
    show F.toFun x ((swaps τ).toFun x _) = (double τ).copies.grading x (F.toFun x _)
    rw [(swaps τ).odd, map_neg, F.odd, neg_neg]
    rfl⟩
  have h := Absorption.carries_of_grading (D := D) (F := F.toFun) (ε := ε)
    (ContinuousMap.ext fun x => ContinuousLinearMap.ext ((double τ).copies.grading_grading x))
    (ContinuousMap.ext (double τ).copies.isSelfAdjoint_grading) hε ⟨F, rfl⟩
    (mem_family_iff.1 ⟨F, rfl⟩).2.2.1
    (ContinuousMap.ext fun x => ContinuousLinearMap.ext (F.odd x))
    (ContinuousMap.ext (isInvolution_involutions τ))
    (ContinuousMap.ext fun x => ContinuousLinearMap.ext ((swaps τ).odd x)) hF
  obtain ⟨G, hG⟩ := D.diag_mem F.toFun ⟨F, rfl⟩
  have h₁ := isIso_prod_of_diag D.isDoubling D.s_mem D.t_mem (F' := swaps τ) hG
  have h₂ := h.joinedIn_sum (show F.toFun ∈ D.family from ⟨F, rfl⟩)
  rw [← hG] at h₂
  exact isAbsorbing_iff.2 (IsHomotopic.symm ⟨_, homotopic_iff_joinedIn.2 h₂, h₁⟩)

end TwistedFredholm

namespace TwistedHilbertBundle.IsUniversal

variable {H : TwistedHilbertBundle τ} [CompactSpace τ.space] [τ.kernel.FiniteIndex]
  (hH : H.IsUniversal)

include hH

/-- **Without elements with `c = -1` every family on a universal bundle is absorbing.** -/
theorem isAbsorbing (hc : ∀ g, τ.paritySign g = 1) (F : H.OddFredholm) : IsAbsorbing ⟨H, F⟩ := by
  classical
  let +nondep : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  obtain ⟨f⟩ := hH.nonempty_iso (isUniversal_copies_double τ)
  exact (isAbsorbing_copies hc (f.symm.pull F)).of_isHomotopic (f.symm.isIso_pull F).isHomotopic

/-- **Absorbing families on a universal bundle have one class if and only if they are homotopic.**
-/
theorem mk_eq_mk_iff {F F' : H.OddFredholm} (hF : IsAbsorbing ⟨H, F⟩) (hF' : IsAbsorbing ⟨H, F'⟩) :
    FredholmK.mk ⟨H, F⟩ = .mk ⟨H, F'⟩ ↔ Homotopic ⟨H, F⟩ ⟨H, F'⟩ := by
  refine ⟨fun h => ?_, FredholmK.mk_eq_of_homotopic⟩
  classical
  let +nondep : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  obtain ⟨f⟩ := hH.nonempty_iso (isUniversal_copies_double τ)
  have := hH.separableSpace
  have h₁ := (isAbsorbing_iff.1 hF).symm.trans ((isHomotopic_of_mk_eq h).trans
    (isAbsorbing_iff.1 hF'))
  have i (F : H.OddFredholm) := (f.symm.isIso_pull F).isHomotopic
  have h₂ := f.homotopic_pull (homotopic_of_isHomotopic swap_mul_self
    (isAbsorbing_iff.1 (hF.of_isHomotopic (i F).symm)).symm ((i F).trans (h₁.trans (i F').symm)))
  rwa [f.pull_pull_symm, f.pull_pull_symm] at h₂

/-- **Every class is that of an absorbing family on a given universal bundle.** -/
theorem exists_mk_eq (a : FredholmK τ) :
    ∃ F : H.OddFredholm, IsAbsorbing ⟨H, F⟩ ∧ FredholmK.mk ⟨H, F⟩ = a := by
  classical
  let +nondep : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  obtain ⟨P, hP, rfl⟩ := FredholmK.exists_mk_eq a
  obtain ⟨f⟩ := hH.nonempty_iso (isUniversal_copies_double τ)
  obtain ⟨g⟩ := (isUniversal_copies_double τ).nonempty_iso_prod hP
  have h := (f.trans g).isIso_pull (P.operator.prod (swaps τ))
  refine ⟨_, (isAbsorbing_prod_involutions P).of_isHomotopic h.symm.isHomotopic, ?_⟩
  rw [FredholmK.mk_eq_add (isDirectSum_iff (Q := P) (R := involutions τ) |>.2 h),
    FredholmK.mk_eq_zero (isInvolution_involutions τ), add_zero]

end TwistedHilbertBundle.IsUniversal

/-- **Over a compact space twisted K-theory consists of the homotopy classes of Fredholm families on
one universal bundle**, one with separable fibre of which every other is a summand.  The sum of two
classes is that of the direct sum of the families, carried along an equivalence of the bundle with
the sum of two copies of it.  If there are elements with `c = -1`, only absorbing families count,
those that do not change, up to homotopy, when a family of involutions is added. -/
theorem FredholmK.exists_universalHilbertBundle (τ : EquivariantTwist) [CompactSpace τ.space]
    [τ.kernel.FiniteIndex] : ∃ (H : TwistedHilbertBundle τ) (f : H.Iso (H.prod H)), H.IsUniversal ∧
      (∀ a : FredholmK τ, ∃ F : H.OddFredholm, IsAbsorbing ⟨H, F⟩ ∧ mk ⟨H, F⟩ = a) ∧
      (∀ F F' : H.OddFredholm, IsAbsorbing ⟨H, F⟩ → IsAbsorbing ⟨H, F'⟩ →
        (mk ⟨H, F⟩ = mk ⟨H, F'⟩ ↔ Homotopic ⟨H, F⟩ ⟨H, F'⟩)) ∧
      (∀ F F' : H.OddFredholm, mk ⟨H, f.pull (F.prod F')⟩ = mk ⟨H, F⟩ + mk ⟨H, F'⟩) ∧
      ((∀ g, τ.paritySign g = 1) → ∀ F : H.OddFredholm, IsAbsorbing ⟨H, F⟩) := by
  classical
  let +nondep : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  have hH := isUniversal_copies_double τ
  obtain ⟨f⟩ := hH.nonempty_iso_prod hH.separableSpace
  exact ⟨_, f, hH, hH.exists_mk_eq, fun _ _ => hH.mk_eq_mk_iff, fun F F' =>
    mk_eq_add (isDirectSum_iff (Q := ⟨_, F⟩) (R := ⟨_, F'⟩) |>.2 (f.isIso_pull (F.prod F'))),
    hH.isAbsorbing⟩

end FurtherNotions
