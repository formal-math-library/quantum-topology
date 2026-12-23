import Canon.AlgebraicTopology.StableHomotopy.DiscreteTheory
import Canon.Lemmas.FurtherNotions.CharacterDual.FibreHomotopy
import Canon.Lemmas.FurtherNotions.CharacterDual.SerreFiniteness
import Canon.Lemmas.FurtherNotions.TheorySpaces.AndersonSpectrum
import Canon.Lemmas.StableHomotopy.EquivariantLoop
import Canon.Lemmas.StableHomotopy.EquivariantProducts
import Canon.Lemmas.StableHomotopy.SignLoopFunctor
import Canon.Lemmas.StableHomotopy.SignTwistPeriod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The inclusion of `Iℤ(1)` in `Hℂ` with real structures

The projection of `Iℤ(1)`, the homotopy fibre of the exponential `Hℂ → I_{ℂˣ}`, is the inclusion of
the periods `ℤ(1)` in `ℂ` on `π_0`. Its suspensions give equivariant inclusions: the imaginary part
of `ℂ` is a twist of `Σᵈ Hℂ`, in which the twist of `Σᵈ Iℤ(1)` lies, and the real part is `Σᵈ Hℂ`
with the trivial involution.

## Main results

* `FurtherNotions.TheorySpaces.IsPeriodMap.suspensionMap`: suspensions of inclusions of the periods.
* `FurtherNotions.TheorySpaces.nonempty_realExponentialSequence_andersonDual`: the exponential sequence
  of spectra with real structures.
-/

noncomputable section

open CategoryTheory SequentialSpectrum

namespace FurtherNotions.TheorySpaces

/-- The groups `ℂ × ℂ` and `ℂ` are isomorphic in such a way that the inversion of the second factor
becomes complex conjugation and the periods of the exponential in the second factor stay fixed. -/
theorem exists_addEquiv_conj : ∃ e : ℂ × ℂ ≃+ ℂ,
    (∀ a b, e (a, -b) = (starRingEnd ℂ) (e (a, b))) ∧ ∀ z, Complex.exp z = 1 → e (0, z) = z := by
  let L : ℂ ≃+ ℝ := (LinearEquiv.ofRankEq (R := ℚ) ℂ ℝ
    (Complex.rank_rat_complex.trans Real.rank_rat_real.symm)).toAddEquiv
  let r : ℝ := 2 * Real.pi / L (2 * Real.pi * Complex.I)
  have hL : L (2 * Real.pi * Complex.I) ≠ 0 :=
    (map_ne_zero_iff L L.injective).2 Complex.two_pi_I_ne_zero
  have hr : r ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hL
  let e : ℂ × ℂ ≃+ ℂ :=
    (L.prodCongr (L.trans (AddEquiv.mk' (Equiv.mulLeft₀ r hr) (mul_add r)))).trans
      Complex.equivRealProdAddHom.symm
  have he (a b : ℂ) : e (a, b) = ⟨L a, r * L b⟩ := rfl
  refine ⟨e, fun a b => ?_, fun z hz => ?_⟩
  · rw [he, he, map_neg, mul_neg]
    rfl
  · obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 hz
    rw [he, map_zero, ← zsmul_eq_mul, map_zsmul, mul_smul_comm, div_mul_cancel₀ _ hL]
    exact Complex.ext (by simp) (by simp)

/-- A map of spectra is the inclusion of the periods `ℤ(1)` in `ℂ` on `π_d`, and its target has no
other homotopy groups. -/
def IsPeriodMap {K H : SequentialSpectrum.{0}} (q : K ⟶ H) (d : ℤ) : Prop :=
  (∀ k : ℤ, k ≠ d → Subsingleton (H.homotopyGroup k)) ∧
    ∃ θ : H.homotopyGroup d →* Multiplicative ℂ, Function.Bijective θ ∧
      Function.Injective (θ.comp (q.homotopyGroupMap d)) ∧
      Set.range (θ.comp (q.homotopyGroupMap d)) = {z | Complex.exp (Multiplicative.toAdd z) = 1}

/-- The suspension of an inclusion of the periods is one, a degree higher. -/
theorem IsPeriodMap.suspensionMap {K H : SequentialSpectrum.{0}} {q : K ⟶ H} {d : ℤ}
    (h : IsPeriodMap q d) : IsPeriodMap (suspensionMap q) (d + 1) := by
  obtain ⟨hH, θ, hθ, hinj, hr⟩ := h
  let e := H.suspensionHomotopyGroupEquiv d
  let c := K.suspensionHomotopyGroupEquiv d
  have key : (θ.comp e.symm.toMonoidHom).comp
      ((SequentialSpectrum.suspensionMap q).homotopyGroupMap (d + 1)) =
        (θ.comp (q.homotopyGroupMap d)).comp c.symm.toMonoidHom := by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ := c.surjective x
    exact congrArg θ ((congrArg e.symm
      (Hom.homotopyGroupMap_suspensionHomotopyGroupEquiv q d y)).trans
        ((e.symm_apply_apply _).trans (congrArg _ (c.symm_apply_apply y).symm)))
  refine ⟨fun k hk => ?_, θ.comp e.symm.toMonoidHom, hθ.comp e.symm.bijective, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j : ℤ, k = j + 1 := ⟨k - 1, by ring⟩
    have := hH j fun h => hk (h ▸ rfl)
    exact (H.suspensionHomotopyGroupEquiv j).symm.toEquiv.subsingleton
  · rw [key]
    exact hinj.comp c.symm.injective
  · rw [key, ← hr]
    exact c.symm.surjective.range_comp ⇑(θ.comp (q.homotopyGroupMap d))

/-- The iterated suspension of `Iℤ(1)` is included in that of `Hℂ`. -/
theorem exists_isPeriodMap_andersonDual (d : ℕ) :
    ∃ (H : SequentialSpectrum.{0}) (q : suspension^[d] andersonDual ⟶ H), IsPeriodMap q d := by
  induction d with
  | zero =>
    obtain ⟨H, I, θ, ε, f, ⟨hH, -⟩, hI, hf, e⟩ := isExponentialFiber_andersonDual
    rw [← e]
    exact ⟨H, fiberProj f, hH.2, θ, hH.1, CharacterDual.injective_fiberProj hH hI,
      CharacterDual.range_fiberProj hH hI hf⟩
  | succ d ih =>
    obtain ⟨H, q, h⟩ := ih
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    exact ⟨H.suspension, SequentialSpectrum.suspensionMap q, h.suspensionMap⟩

/-- The homotopy groups of a product of two spectra. -/
def homotopyGroupProdEquiv (X Y : SequentialSpectrum.{0}) (k : ℤ) :
    (SequentialSpectrum.prod X Y).homotopyGroup k ≃* X.homotopyGroup k × Y.homotopyGroup k :=
  MulEquiv.ofBijective (((prodFst X Y).homotopyGroupMap k).prod ((prodSnd X Y).homotopyGroupMap k))
    ⟨fun _ _ h => homotopyGroupMap_prod_injective k (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2,
      fun ⟨x, y⟩ => by
        let a : X ⟶ SequentialSpectrum.prod X Y := prodLift (𝟙 X) 0
        let b : Y ⟶ SequentialSpectrum.prod X Y := prodLift 0 (𝟙 Y)
        refine ⟨a.homotopyGroupMap k x * b.homotopyGroupMap k y, Prod.ext ?_ ?_⟩
        · change (prodFst X Y).homotopyGroupMap k (a.homotopyGroupMap k x *
            b.homotopyGroupMap k y) = x
          rw [map_mul, ← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, prodLift_fst,
            prodLift_fst, Hom.homotopyGroupMap_id, homotopyGroupMap_zero_apply, mul_one]
        · change (prodSnd X Y).homotopyGroupMap k (a.homotopyGroupMap k x *
            b.homotopyGroupMap k y) = y
          rw [map_mul, ← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, prodLift_snd,
            prodLift_snd, Hom.homotopyGroupMap_id, homotopyGroupMap_zero_apply, one_mul]⟩

/-- An inclusion of the periods in `ℂ` on `π_d` gives an equivariant one: the imaginary part of `ℂ`
is a twist of its target, and the real part is the target with the trivial involution. -/
theorem IsPeriodMap.exists_isPeriodInclusion {K H : SequentialSpectrum.{0}} {q : K ⟶ H} {d : ℤ}
    (h : IsPeriodMap q d) :
    ∃ (C : GSpectrum.{0} ℤˣ) (i : ((GSpectrum.trivial ℤˣ).obj K).gammaTwist ⟶ C),
      (∀ k : ℤ, k ≠ d → Subsingleton (C.toSequentialSpectrum.homotopyGroup k)) ∧
        Complex.IsPeriodInclusion (Hom.homotopyGroupMap (C.actMap (-1)) d)
          (Hom.homotopyGroupMap i.hom d) := by
  obtain ⟨hH, θ, hθ, hinj, hr⟩ := h
  obtain ⟨e, heconj, heper⟩ := exists_addEquiv_conj
  let A := (GSpectrum.trivial ℤˣ).obj H
  let B := A.gammaTwist
  let b : ((GSpectrum.trivial ℤˣ).obj K).gammaTwist ⟶ B :=
    GSpectrum.signLoopMap (GSpectrum.suspensionMap ((GSpectrum.trivial ℤˣ).map q))
  let i := GSpectrum.prodLift (0 : _ ⟶ A) b
  let t := MulEquiv.ofBijective θ hθ
  let u (k : ℤ) : H.homotopyGroup k ≃* B.toSequentialSpectrum.homotopyGroup k :=
    MulEquiv.ofBijective _ (H.weakEquivalences_loopUnit k)
  let v : K.homotopyGroup d ≃* ((GSpectrum.trivial ℤˣ).obj K).gammaTwist.homotopyGroup d :=
    MulEquiv.ofBijective _ (K.weakEquivalences_loopUnit d)
  let p₁ : (GSpectrum.prod A B).toSequentialSpectrum.homotopyGroup d →* H.homotopyGroup d :=
    (prodFst H B.toSequentialSpectrum).homotopyGroupMap d
  let p₂ : (GSpectrum.prod A B).toSequentialSpectrum.homotopyGroup d →*
      B.toSequentialSpectrum.homotopyGroup d :=
    (prodSnd H B.toSequentialSpectrum).homotopyGroupMap d
  let ι := (((homotopyGroupProdEquiv H B.toSequentialSpectrum d).trans
    (t.prodCongr ((u d).symm.trans t))).trans (MulEquiv.prodMultiplicative ℂ ℂ).symm).trans
      e.toMultiplicative
  have hι (z) : Multiplicative.toAdd (ι z) = e (Multiplicative.toAdd (θ (p₁ z)),
    Multiplicative.toAdd (θ ((u d).symm (p₂ z)))) := rfl
  have hi (x : K.homotopyGroup d) : ι (i.hom.homotopyGroupMap d (v x)) =
      θ (q.homotopyGroupMap d x) := by
    have h₁ : p₁ (i.hom.homotopyGroupMap d (v x)) = 1 :=
      (Hom.homotopyGroupMap_comp i.hom (prodFst _ _) d (v x)).symm.trans
        (homotopyGroupMap_zero_apply d (v x))
    have h₂ : p₂ (i.hom.homotopyGroupMap d (v x)) = u d (q.homotopyGroupMap d x) :=
      (Hom.homotopyGroupMap_comp i.hom (prodSnd _ _) d (v x)).symm.trans
        ((Hom.homotopyGroupMap_comp K.loopUnit b.hom d x).symm.trans
          (Hom.homotopyGroupMap_comp q H.loopUnit d x))
    refine Multiplicative.toAdd.injective ((hι _).trans ?_)
    rw [h₁, h₂, (u d).symm_apply_apply, map_one, toAdd_one]
    exact heper _ ((Set.ext_iff.1 hr _).1 ⟨x, rfl⟩)
  refine ⟨GSpectrum.prod A B, i, fun k hk => ?_, ι.toMonoidHom, ι.bijective, fun z => ?_,
    fun x y h => ?_, ?_⟩
  · have hA : Subsingleton (H.homotopyGroup k) := hH k hk
    have hB := (u k).toEquiv.subsingleton_congr.1 hA
    exact (homotopyGroupProdEquiv H B.toSequentialSpectrum k).toEquiv.subsingleton
  · have h₁ : p₁ (Hom.homotopyGroupMap ((GSpectrum.prod A B).actMap (-1)) d z) = p₁ z :=
      (Hom.homotopyGroupMap_comp _ (prodFst _ _) d z).symm
    have h₂ : p₂ (Hom.homotopyGroupMap ((GSpectrum.prod A B).actMap (-1)) d z) = (p₂ z)⁻¹ :=
      (Hom.homotopyGroupMap_comp _ (prodSnd _ _) d z).symm.trans
        ((Hom.homotopyGroupMap_comp (prodSnd _ _) (B.actMap (-1)) d z).trans
          (homotopyGroupMap_eq_inv_of_loopUnit_comp H (B.actMap (-1)) rfl d (p₂ z)))
    refine (hι _).trans (Eq.trans ?_ (congrArg (starRingEnd ℂ) (hι z)).symm)
    rw [h₁, h₂, map_inv, map_inv, toAdd_inv, heconj]
  · obtain ⟨x, rfl⟩ := v.surjective x
    obtain ⟨y, rfl⟩ := v.surjective y
    exact congrArg v (hinj ((hi x).symm.trans ((congrArg ι h).trans (hi y))))
  · rw [← hr]
    exact (v.surjective.range_comp _).symm.trans (congrArg Set.range (funext hi))

/-- **The exponential sequence of spectra with real structures exists**: an equivariant map from
`Σᵈ Iℤ(1)^γ` to `Σᵈ Hℂ` with complex conjugation that is the inclusion of `ℤ(1)` in `ℂ`, and its
homotopy fibre. -/
theorem nonempty_realExponentialSequence_andersonDual (d : ℕ) :
    Nonempty (GSpectrum.RealExponentialSequence andersonDual d) := by
  obtain ⟨H, q, h⟩ := exists_isPeriodMap_andersonDual d
  obtain ⟨C, i, hC, hi⟩ := h.exists_isPeriodInclusion
  exact ⟨⟨GSpectrum.fiber i,
    (GSpectrum.toBorelHomotopyCategory ℤˣ).map (GSpectrum.fiberProjection i), C, i,
    ⟨isExponentialFiber_andersonDual.isAndersonDual, hC, hi⟩, Iso.refl _,
    (Category.id_comp _).symm⟩⟩

end FurtherNotions.TheorySpaces
