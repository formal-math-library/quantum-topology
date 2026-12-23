import Canon.HomologyCylinder.Surface
import Canon.Lemmas.GroupTheory.JohnsonTransition
import Canon.Lemmas.GroupTheory.LieClassUnique
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.KernelCovering

/-!
# Existence and uniqueness of Johnson homomorphisms

For two homomorphisms from the fundamental group of the surface that are bijective on nilpotent
quotients and agree modulo the term `k ≥ 1` of the lower central series, the Johnson homomorphism
exists and is unique; it vanishes exactly when the two agree modulo the next term, and exchanging
the two changes its sign.

## Main results

* `Group.map_lowerCentralQuotient_eq_of_le`: agreement passes to earlier terms.
* `Surface.OneBoundary.exists_isJohnsonPair`, `Surface.OneBoundary.IsJohnsonPair.eq`: existence
  and uniqueness.
* `Surface.OneBoundary.IsJohnsonPair.eq_zero_iff`: when it vanishes.
* `Surface.OneBoundary.IsJohnsonPair.swap`: exchanging the homomorphisms.
-/

noncomputable section

open AlgebraicTopology
open scoped commutatorElement

namespace Group

variable {G K : Type*} [Group G] [Group K]

/-- Two homomorphisms that agree modulo a term of the lower central series agree modulo every
earlier term. -/
theorem map_lowerCentralQuotient_eq_of_le {f f' : G →* K} {j k : ℕ} (hjk : j ≤ k)
    (h : (QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ k)) =
        QuotientGroup.map _ _ f' (Group.lowerCentralSeries_le_comap _ k)) :
    (QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ j)) = QuotientGroup.map _ _ f'
        (Group.lowerCentralSeries_le_comap _ j) := by
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => ?_)
  have hx := DFunLike.congr_fun h (QuotientGroup.mk x)
  simp only [QuotientGroup.map_mk, QuotientGroup.eq] at hx
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.map_mk,
    QuotientGroup.eq]
  exact Subgroup.lowerCentralSeries_antitone _ hjk hx

end Group

namespace Surface.OneBoundary

/-- For two homomorphisms `f, f'` from `π` to a group, `τ` is the Johnson homomorphism of the
pair: the map induced by `f` sends `τ([x]) x` to the value of that induced by `f'` at `x`.  For
bijective induced maps it is the Johnson homomorphism of `f⁻¹ ∘ f'`. -/
def IsJohnsonPair {g : ℕ} (S : OneBoundary g) {P : Type} [Group P]
    (f f' : FundamentalGroup S.carrier S.basepoint →* P) (k : ℕ)
    (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)) : Prop :=
  ∀ x : FundamentalGroup S.carrier S.basepoint, QuotientGroup.map _ _ f
      (Group.lowerCentralSeries_le_comap _ (k + 1))
      ((τ (S.homologyClass x)).toMul.1 * QuotientGroup.mk x) =
    QuotientGroup.map _ _ f' (Group.lowerCentralSeries_le_comap _ (k + 1)) (QuotientGroup.mk x)

variable {g : ℕ} {S : OneBoundary g} {P : Type} [Group P]
  {f f' : FundamentalGroup S.carrier S.basepoint →* P} {k : ℕ}
  {τ τ' : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
    Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}

/-- Every class of first homology is the class of a loop. -/
theorem homologyClass_surjective (S : OneBoundary g) : Function.Surjective S.homologyClass := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  intro h
  obtain ⟨x, hx⟩ := Hurewicz.loopClass_surjective
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) S.basepoint h
  exact ⟨x.toMul, hx⟩

/-- The Johnson homomorphism exists for homomorphisms that agree modulo the term `k`, the first
being bijective modulo the terms `k` and `k + 1`. -/
theorem exists_isJohnsonPair (hf : Function.Injective (QuotientGroup.map _ _ f
    (Group.lowerCentralSeries_le_comap _ k)))
    (hf' : Function.Bijective (QuotientGroup.map _ _ f
        (Group.lowerCentralSeries_le_comap _ (k + 1))))
    (h : (QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ k)) =
        QuotientGroup.map _ _ f' (Group.lowerCentralSeries_le_comap _ k)) :
    ∃ τ, S.IsJohnsonPair f f' k τ := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  let e := MulEquiv.ofBijective _ hf'
  let σ : FundamentalGroup S.carrier S.basepoint →*
      FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1) :=
    e.symm.toMonoidHom.comp
      ((QuotientGroup.map _ _ f' (Group.lowerCentralSeries_le_comap _ (k + 1))).comp
          (QuotientGroup.mk' _))
  have hσ : ∀ x, QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ (k + 1)) (σ x) =
      QuotientGroup.map _ _ f' (Group.lowerCentralSeries_le_comap _ (k + 1))
          (QuotientGroup.mk x) := fun x =>
    e.apply_symm_apply _
  have hmem : ∀ x, σ x * (QuotientGroup.mk x)⁻¹ ∈
      Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k := by
    intro x
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (σ x)
    have hwx := hσ x
    rw [← hw, QuotientGroup.map_mk, QuotientGroup.map_mk,
      QuotientGroup.eq] at hwx
    have hx := DFunLike.congr_fun h (QuotientGroup.mk x)
    rw [QuotientGroup.map_mk, QuotientGroup.map_mk] at hx
    refine ⟨w * x⁻¹, (QuotientGroup.eq_one_iff _).1 (hf ?_), ?_⟩
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, map_one,
        QuotientGroup.map_mk, QuotientGroup.map_mk, hx, mul_inv_eq_one,
        QuotientGroup.eq]
      exact Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ k) hwx
    · rw [map_mul, map_inv, ← hw]
      rfl
  let _ : CommGroup (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) :=
    { (inferInstance : Group (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k))
      with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1
        (Group.lowerCentralPiece_le_center k b.2) a) }
  let d : FundamentalGroup S.carrier S.basepoint →*
      Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k :=
    MonoidHom.mk' (fun x => ⟨_, hmem x⟩) fun x y => Subtype.ext <| by
      change σ (x * y) * (QuotientGroup.mk (x * y))⁻¹ =
        σ x * (QuotientGroup.mk x)⁻¹ * (σ y * (QuotientGroup.mk y)⁻¹)
      have hc := Subgroup.mem_center_iff.1 (Group.lowerCentralPiece_le_center k (hmem y))
        (QuotientGroup.mk x)⁻¹
      rw [map_mul, QuotientGroup.mk_mul, mul_inv_rev, mul_assoc (σ x) (QuotientGroup.mk x)⁻¹, hc]
      simp only [mul_assoc]
  refine ⟨(MonoidHom.toAdditive (Abelianization.lift d)).comp
    (Hurewicz.hurewiczAddEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))
      S.basepoint).symm.toAddMonoidHom, fun x => ?_⟩
  have hx : (Hurewicz.hurewiczAddEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))
      S.basepoint).symm (S.homologyClass x) = Additive.ofMul (Abelianization.of x) :=
    (AddEquiv.symm_apply_eq _).2 (Hurewicz.hurewiczAddEquiv_apply _ _ x).symm
  change QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ (k + 1))
    ((Abelianization.lift d ((Hurewicz.hurewiczAddEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))
      S.basepoint).symm (S.homologyClass x)).toMul).1 * QuotientGroup.mk x) = _
  rw [hx]
  change QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ (k + 1))
    (σ x * (QuotientGroup.mk x)⁻¹ * QuotientGroup.mk x) = _
  rw [inv_mul_cancel_right, hσ]

/-- The Johnson homomorphism is unique when the first homomorphism is injective modulo the term
`k + 1`. -/
theorem IsJohnsonPair.eq (hf' : Function.Injective (QuotientGroup.map _ _ f
    (Group.lowerCentralSeries_le_comap _ (k + 1))))
    (h : S.IsJohnsonPair f f' k τ) (h' : S.IsJohnsonPair f f' k τ') : τ = τ' := by
  refine AddMonoidHom.ext fun c => ?_
  obtain ⟨x, rfl⟩ := S.homologyClass_surjective c
  exact Additive.toMul.injective (Subtype.ext (mul_right_cancel (hf' ((h x).trans (h' x).symm))))

/-- The Johnson homomorphism vanishes exactly when the homomorphisms agree modulo the term
`k + 1`. -/
theorem IsJohnsonPair.eq_zero_iff
    (hf' : Function.Injective (QuotientGroup.map _ _ f
        (Group.lowerCentralSeries_le_comap _ (k + 1))))
    (h : S.IsJohnsonPair f f' k τ) :
    τ = 0 ↔ QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ (k + 1)) =
        QuotientGroup.map _ _ f' (Group.lowerCentralSeries_le_comap _ (k + 1)) := by
  constructor
  · rintro rfl
    refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => ?_)
    have hx := h x
    simp only [AddMonoidHom.zero_apply, toMul_zero, OneMemClass.coe_one, one_mul] at hx
    exact hx
  · intro e
    refine h.eq hf' fun x => ?_
    rw [AddMonoidHom.zero_apply, toMul_zero, OneMemClass.coe_one, one_mul, e]

/-- A Johnson homomorphism with `k ≥ 1` takes no account of commutators: the two homomorphisms
agree on the piece of degree `k + 1`. -/
theorem IsJohnsonPair.map_lowerCentralPiece (hk : 1 ≤ k) (h : S.IsJohnsonPair f f' k τ)
    (u : Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) :
    (QuotientGroup.map _ _ f' (Group.lowerCentralSeries_le_comap _ (k + 1))) u =
        QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ (k + 1)) u := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  obtain ⟨w, hw, hwu⟩ := u.2
  have h0 : S.homologyClass w = 0 := by
    have hab : Abelianization.of w = Abelianization.of 1 := by
      rw [map_one]
      refine (QuotientGroup.eq_one_iff w).2 ?_
      rw [← Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.lowerCentralSeries_antitone _ hk hw
    have h1 := (Hurewicz.loopClass_eq_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) S.basepoint w 1).2 hab
    exact h1.trans (map_zero _)
  have hw' := h w
  rw [h0, map_zero, toMul_zero, OneMemClass.coe_one, one_mul] at hw'
  rw [← hwu]
  exact hw'.symm

/-- Exchanging the two homomorphisms changes the sign of the Johnson homomorphism. -/
theorem IsJohnsonPair.swap (hk : 1 ≤ k) (h : S.IsJohnsonPair f f' k τ) :
    S.IsJohnsonPair f' f k
      (τ.comp (-AddMonoidHom.id ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))) := by
  intro x
  have hx := h x
  have hu := h.map_lowerCentralPiece hk (τ (S.homologyClass x)).toMul
  rw [map_mul, ← hu] at hx
  change QuotientGroup.map _ _ f' (Group.lowerCentralSeries_le_comap _ (k + 1))
    ((τ (-(S.homologyClass x))).toMul.1 * QuotientGroup.mk x) = _
  rw [map_neg, toMul_neg, Subgroup.coe_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul]
  exact hx.symm

/-- When the automorphism `σ` is `f⁻¹ ∘ f'` on the quotients, the Johnson homomorphism of `σ`
is that of the pair. -/
theorem isJohnsonHom_iff_pair
    {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))}
    (hσ : ∀ x, QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ (k + 1)) (σ x) =
      QuotientGroup.map _ _ f' (Group.lowerCentralSeries_le_comap _ (k + 1)) x)
    (hf : Function.Injective (QuotientGroup.map _ _ f
        (Group.lowerCentralSeries_le_comap _ (k + 1)))) :
    S.IsJohnsonHom k σ τ ↔ S.IsJohnsonPair f f' k τ :=
  forall_congr' fun x => ⟨fun h => (congrArg _ h.symm).trans (hσ _),
    fun h => hf ((hσ _).trans h.symm)⟩

end Surface.OneBoundary

end
