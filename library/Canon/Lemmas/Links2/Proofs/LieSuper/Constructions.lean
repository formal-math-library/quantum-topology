/-
Constructions of Lie superalgebras.
-/
import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.OfSubmodule
import Canon.Published2.LieSuper.EvenPart
import Canon.Published2.LieSuper.OfPairing
import Canon.Published2.LieSuper.ParityComponent
import Canon.Published2.LieSuper.Quotient
import Canon.Published2.LieSuper.TripleSystem

/-!
# Constructions of Lie superalgebras

The proofs build the classical Lie superalgebras with a few constructions of their own.  Each is the
official one.

## Main results

* `Published2.Links.LieSuper.parityComponent_eq`: the homogeneous components of a matrix.
* `Published2.Links.LieSuper.evenPartIs_iff`: the Lie algebra of the even elements.
* `Published2.Links.LieSuper.modCentral_isIsomorphic`: the quotient by a central element.
* `Published2.Links.LieSuper.ofPairing_eq`: the Lie superalgebra of a module and a pairing.
* `Published2.Links.LieSuper.planeExtension_isIsomorphic`: the Lie superalgebra with odd part the
  tensor product of the plane and a module.
-/

open LieSuperalgebraB LieAlgebra.SpecialLinear

namespace Published2.Links.LieSuper

/-- The homogeneous components of a matrix are the official ones. -/
theorem parityComponent_eq {R ι : Type*} [CommRing R] (ε : ι → ZMod 2) (i : ZMod 2)
    (X : Matrix ι ι R) :
    LieSuperalgebraB.parityComponent ε i X = Published2.LieSuper.parityComponent ε i X :=
  rfl

section EvenPart

variable {R L K : Type*} [CommRing R] [AddCommGroup L] [Module R L] [LieRing K] [LieAlgebra R K]

/-- The even part of a Lie superalgebra is a copy of the Lie algebra `K` in the sense of the proofs
exactly when it is one in the official sense. -/
theorem evenPartIs_iff (g : LieSuperalgebraB R L) :
    g.EvenPartIs K ↔ Published2.LieSuper.HasEvenPart g K := by
  constructor
  · rintro ⟨f, hf, hr, hb⟩
    let e : K ≃ₗ[R] g.part 0 :=
      (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)
    have he : ∀ a, (e a : L) = f a := fun _ => rfl
    refine ⟨e.symm, fun x y z h => e.injective (Subtype.ext ?_)⟩
    rw [e.apply_symm_apply, he, hb, h, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
  · rintro ⟨e, he⟩
    refine ⟨(g.part 0).subtype ∘ₗ e.symm, Subtype.val_injective.comp e.symm.injective, ?_,
      fun a b => ?_⟩
    · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    · have h := g.bracket_mem 0 0 _ _ (e.symm a).2 (e.symm b).2
      have h' := he (e.symm a) (e.symm b) ⟨_, h⟩ rfl
      rw [e.apply_symm_apply, e.apply_symm_apply] at h'
      rw [← h']
      exact congrArg Subtype.val (e.symm_apply_apply _)

end EvenPart

section Quotient

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A)
  [GradedAlgebra 𝒜] (S : Submodule R A) {c : A} (τ : A →ₗ[R] R)
  (hcl : ∀ x ∈ S, ∀ y ∈ S, LieSuper.superCommutator 𝒜 x y ∈ S)
  (hgr : S ≤ (S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1)) (hcS : c ∈ S) (hc0 : c ∈ 𝒜 0)
  (hcr : ∀ x, LieSuper.superCommutator 𝒜 x c = 0)

include hc0 hcr in
/-- An even central element spans an ideal. -/
theorem isIdeal_span : (ofSubmodule 𝒜 S hcl hgr).IsIdeal (Submodule.span R {(⟨c, hcS⟩ : S)}) := by
  refine ⟨fun x hx => (Submodule.mem_sup_left ⟨hx, ?_⟩), fun x y hy => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact (𝒜 0).smul_mem a hc0
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h : (ofSubmodule 𝒜 S hcl hgr).bracket x ⟨c, hcS⟩ = 0 := Subtype.ext (hcr x)
    rw [map_smul, h, smul_zero]
    exact Submodule.zero_mem _

/-- The quotient by a central element is the official quotient of the Lie superalgebra of all
elements by the ideal that the central element spans. -/
theorem modCentral_isIsomorphic (hτc : τ c = 1) (hτ : ∀ x ∈ 𝒜 1, τ x = 0) :
    (modCentral 𝒜 S c τ hcl hgr hcS hc0 hcr hτc hτ).IsIsomorphic
      (Published2.LieSuper.quotient (ofSubmodule 𝒜 S hcl hgr) _
        (isIdeal_span 𝒜 S hcl hgr hcS hc0 hcr)) := by
  let φ : (S ⊓ LinearMap.ker τ : Submodule R A) →ₗ[R] S ⧸ Submodule.span R {(⟨c, hcS⟩ : S)} :=
    (Submodule.mkQ _) ∘ₗ Submodule.inclusion inf_le_left
  have hφ : Function.Bijective φ := by
    constructor
    · refine (injective_iff_map_eq_zero φ).2 fun x hx => Subtype.ext ?_
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
      have ha' : a • c = x := congrArg Subtype.val ha
      have h := LinearMap.mem_ker.1 x.2.2
      rw [← ha', map_smul, hτc, smul_eq_mul, mul_one] at h
      rw [← ha', h, zero_smul]
      rfl
    · intro y
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine ⟨⟨s - τ s • c, S.sub_mem s.2 (S.smul_mem _ hcS), LinearMap.mem_ker.2 ?_⟩, ?_⟩
      · rw [map_sub, map_smul, hτc, smul_eq_mul, mul_one, sub_self]
      · refine (Submodule.Quotient.eq _).2 (Submodule.mem_span_singleton.2 ⟨-τ s, Subtype.ext ?_⟩)
        change -τ s • c = s - τ s • c - s
        rw [neg_smul]
        abel
  refine ⟨LinearEquiv.ofBijective φ hφ, fun i x hx => ⟨_, hx, rfl⟩, fun x y => ?_⟩
  refine (Submodule.Quotient.eq _).2 (Submodule.mem_span_singleton.2
    ⟨-τ (LieSuper.superCommutator 𝒜 x y), Subtype.ext ?_⟩)
  change -τ (LieSuper.superCommutator 𝒜 x y) • c = LieSuper.superCommutator 𝒜 (x : A) y -
    τ (LieSuper.superCommutator 𝒜 x y) • c - LieSuper.superCommutator 𝒜 (x : A) y
  rw [neg_smul]
  abel

end Quotient

section Pairing

variable {R G M : Type*} [CommRing R] [LieRing G] [LieAlgebra R G] [AddCommGroup M] [Module R M]

/-- The Lie module given by an action of a Lie algebra. -/
@[reducible]
def actionModule (act : G →ₗ[R] M →ₗ[R] M)
    (hact : ∀ a b m, act ⁅a, b⁆ m = act a (act b m) - act b (act a m)) : LieRingModule G M where
  bracket a m := act a m
  add_lie a b m := by rw [map_add, LinearMap.add_apply]
  lie_add a m n := map_add _ _ _
  leibniz_lie a b m := by rw [hact, sub_add_cancel]

/-- The Lie module given by a linear action is linear. -/
theorem isLieModule_actionModule (act : G →ₗ[R] M →ₗ[R] M)
    (hact : ∀ a b m, act ⁅a, b⁆ m = act a (act b m) - act b (act a m)) :
    letI := actionModule act hact
    LieModule R G M :=
  letI := actionModule act hact
  { smul_lie := fun r a m => by
      change act (r • a) m = r • act a m
      rw [map_smul, LinearMap.smul_apply]
    lie_smul := fun r a m => map_smul (act a) r m }

/-- The Lie superalgebra of a pairing is the official one, for the Lie module given by the
action. -/
theorem ofPairing_eq (act : G →ₗ[R] M →ₗ[R] M) (P : M →ₗ[R] M →ₗ[R] G)
    (hact : ∀ a b m, act ⁅a, b⁆ m = act a (act b m) - act b (act a m))
    (hsymm : ∀ m n, P m n = P n m)
    (hequi : ∀ a m n, ⁅a, P m n⁆ = P (act a m) n + P m (act a n))
    (hcub : ∀ l m n, act (P m n) l + act (P n l) m + act (P l m) n = 0) :
    letI := actionModule act hact
    haveI := isLieModule_actionModule act hact
    LieSuperalgebraB.ofPairing act P hact hsymm hequi hcub =
      Published2.LieSuper.ofPairing P hsymm hequi fun u v w => hcub w u v :=
  rfl

end Pairing

section Plane

variable {R K V : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [AddCommGroup V] [Module R V]
  {ρ : K →ₗ[R] V →ₗ[R] V} {B : V →ₗ[R] V →ₗ[R] R} {Φ : V →ₗ[R] V →ₗ[R] K} {c : R}

/-- The Lie superalgebra with even part `sl(2) × K` and odd part the tensor product of the plane and
a `K`-module `V` is the one of the official orthogonal triple system on `V` whose bilinear form is
`-c B` and whose pairing with values in `K` is `Φ`. -/
theorem planeExtension_isIsomorphic (hρ : ∀ X Y v, ρ ⁅X, Y⁆ v = ρ X (ρ Y v) - ρ Y (ρ X v))
    (hBs : ∀ s t, B s t = B t s) (hBρ : ∀ X s t, B (ρ X s) t + B s (ρ X t) = 0)
    (hΦa : ∀ s t, Φ s t = -Φ t s)
    (hΦρ : ∀ X s t, ⁅X, Φ s t⁆ = Φ (ρ X s) t + Φ s (ρ X t))
    (hF : ∀ s t u, ρ (Φ t u) s + ρ (Φ s u) t = c • (B t u • s + B s u • t - (2 * B s t) • u)) :
    letI := actionModule ρ hρ
    haveI := isLieModule_actionModule ρ hρ
    (planeExtension hρ hBs hBρ hΦa hΦρ hF).IsIsomorphic
      (Published2.LieSuper.ofTripleSystem (-c • B) Φ (fun x y => by simp [hBs x y])
        (fun X x y => by
          have h := hBρ X x y
          change (-c • B) (ρ X x) y + (-c • B) x (ρ X y) = 0
          simp only [LinearMap.smul_apply, smul_eq_mul]
          rw [← mul_add, h, mul_zero]) hΦa hΦρ (fun x y z => by
          have h := hF z y x
          change ρ (Φ x y) z + ρ (Φ x z) y = _
          rw [hΦa x y, hΦa x z, map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
            ← neg_add, h]
          simp only [LinearMap.smul_apply, smul_eq_mul, hBs y x, hBs z x, hBs z y]
          module)) := by
  let := actionModule ρ hρ
  have := isLieModule_actionModule ρ hρ
  refine ⟨(LinearEquiv.refl R _).prodCongr (LinearEquiv.finTwoArrow R V).symm, fun i x hx => ?_,
    fun x y => ?_⟩
  · rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · have hx' : x.2 = 0 := mem_pairingPart_zero.1 hx
      refine ⟨trivial, ?_⟩
      change (LinearEquiv.finTwoArrow R V).symm x.2 = 0
      rw [hx', map_zero]
    · have hx' : x.1 = 0 := mem_pairingPart_one.1 hx
      exact ⟨hx', trivial⟩
  · obtain ⟨⟨A, X⟩, S⟩ := x
    obtain ⟨⟨A', X'⟩, T⟩ := y
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (funext fun i => by fin_cases i <;> rfl)
    refine congrArg (⁅A, A'⁆.1 + ·) (?_ : c • !![-(B S.1 T.2 + B S.2 T.1), 2 * B S.1 T.1;
        -(2 * B S.2 T.2), B S.1 T.2 + B S.2 T.1] =
      !![-c * B S.1 T.2 + -c * B S.2 T.1, -2 * (-c * B S.1 T.1);
        2 * (-c * B S.2 T.2), -(-c * B S.1 T.2 + -c * B S.2 T.1)])
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

end Plane

end Published2.Links.LieSuper
