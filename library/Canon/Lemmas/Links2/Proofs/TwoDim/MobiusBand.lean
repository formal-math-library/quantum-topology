import Canon.Bridge.Proofs.Bordism.Unoriented.Functor
import Canon.Lemmas.Links2.Bordism.SymmetricReparam
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedGeneration
import Canon.Published2.TwoDimBordism.MobiusBand

/-!
# The Möbius band

The proofs fold the cylinder on the circle along the half turn of the circle with the interval
reversed. Officially the Möbius band is the quotient of the strip `[0, 1] × ℝ` by a glide
reflection. The two are equivalent bordisms from the empty manifold to the circle.

## Main result

* `Published2.Links.TwoDim.toUnorientedBord_mobiusBand`: the equivalence of the two unoriented
  bordism categories carries the class of the official Möbius band to that of the proofs.
-/

open Set Filter Function CategoryTheory Manifold
open scoped Manifold ContDiff Topology Real
open _root_.BordismB (IsCylinderReparam)

noncomputable section

namespace Published2.Links.TwoDim

open Canon.TQFT (circleHalfTurn)

/-- The strip, wrapped around the folded cylinder, with its interval reparametrised. -/
def stripFold (β : ℝ → ℝ) (p : Icc (0 : ℝ) 1 × ℝ) : circleHalfTurn.Space :=
  circleHalfTurn.fold (Circle.exp (π * p.2), projIcc 0 1 zero_le_one (β p.1))

section Reparam

variable {β : ℝ → ℝ} (hβ : IsCylinderReparam β)
include hβ

/-- Wrapping the strip is a local diffeomorphism. -/
theorem isLocalDiffeomorph_stripFold :
    IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Canon.collarModel 1) ∞ (stripFold β) := fun p => by
  have h1 := hβ.isLocalDiffeomorph_prodIcc (I := 𝓘(ℝ, ℝ)) (X := ℝ) p
  have h2 : IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (fun t : ℝ => Circle.exp (π * t))) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph
      (isLocalDiffeomorph_circleExp_mul Real.pi_ne_zero)
  exact ((h1.comp _ _ (h2 _)).comp _ _
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 1) (Icc (0 : ℝ) 1) Circle ∞).isLocalDiffeomorph _)).comp _ _
      (circleHalfTurn.isLocalDiffeomorph_fold _)

/-- Wrapping the strip reaches every point of the folded cylinder. -/
theorem surjective_stripFold : Surjective (stripFold β) := fun w => by
  obtain ⟨⟨z, v⟩, rfl⟩ := circleHalfTurn.surjective_fold w
  obtain ⟨u, hu, hv⟩ := hβ.exists_eq v.2
  refine ⟨(⟨u, hu⟩, Complex.arg z / π), congrArg circleHalfTurn.fold (Prod.ext ?_ ?_)⟩
  · show Circle.exp (π * (Complex.arg z / π)) = z
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  · show projIcc 0 1 zero_le_one (β u) = v
    rw [hv, projIcc_val]

/-- If the reparametrisation commutes with the reversal of the interval, then two points of the
strip meet in the folded cylinder exactly if they meet in the quotient by the glide reflection. -/
theorem stripFold_eq_iff (hs : ∀ u, β (1 - u) = 1 - β u) {p q : Icc (0 : ℝ) 1 × ℝ} :
    stripFold β p = stripFold β q ↔ MobiusSurface.mk p = MobiusSurface.mk q := by
  have hc : ∀ u : Icc (0 : ℝ) 1, (projIcc 0 1 zero_le_one (β u) : ℝ) = β u := fun u =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hβ.nonneg u.2.1, hβ.le_one u.2.2⟩)
  have hk : ∀ u v : Icc (0 : ℝ) 1,
      projIcc 0 1 zero_le_one (β u) = projIcc 0 1 zero_le_one (β v) ↔ u = v := fun u v => by
    rw [Subtype.ext_iff, hc, hc, hβ.strictMono.injective.eq_iff, Subtype.coe_inj]
  have hf : ∀ u : Icc (0 : ℝ) 1, Canon.Manifold.intervalFlip (projIcc 0 1 zero_le_one (β u)) =
      projIcc 0 1 zero_le_one (β (unitInterval.symm u)) := fun u => Subtype.ext <|
    (congrArg (1 - ·) (hc u)).trans ((hs u).symm.trans (hc (unitInterval.symm u)).symm)
  have he : ∀ t t' : ℝ, Circle.exp (π * t') = Circle.exp (π * t) ↔ ∃ m : ℤ, t' = t + 2 * m :=
    fun t t' => by
    rw [Circle.exp_eq_exp]
    refine exists_congr fun m => ?_
    rw [← mul_right_inj' Real.pi_ne_zero (b := t')]
    ring_nf
  refine (circleHalfTurn.fold_eq_fold_iff.trans ?_).trans MobiusSurface.mk_eq_mk_iff.symm
  constructor
  · rintro (h | h)
    · obtain ⟨m, hm⟩ := (he _ _).1 (congrArg Prod.fst h)
      refine ⟨2 * m, Prod.ext ?_ ?_⟩
      · rw [MobiusSurface.intervalFlip_zpow_two_mul]
        exact (hk _ _).1 (congrArg Prod.snd h)
      · push_cast
        exact hm
    · obtain ⟨m, hm⟩ := (he (p.2 + 1) _).1 ((congrArg Prod.fst h).trans (by
        rw [mul_add, mul_one, add_comm, Circle.exp_add]
        rfl))
      refine ⟨2 * m + 1, Prod.ext ?_ ?_⟩
      · rw [MobiusSurface.intervalFlip_zpow_two_mul_add_one]
        exact (hk _ _).1 ((congrArg Prod.snd h).trans (hf p.1))
      · push_cast
        rw [hm]
        ring
  · rintro ⟨n, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · refine Or.inl (Prod.ext ((he _ _).2 ⟨m, by push_cast; rfl⟩) ?_)
      rw [MobiusSurface.intervalFlip_zpow_two_mul]
    · refine Or.inr (Prod.ext (((he (p.2 + 1) _).2 ⟨m, by push_cast; ring⟩).trans (by
        rw [mul_add, mul_one, add_comm, Circle.exp_add]
        rfl)) ?_)
      rw [MobiusSurface.intervalFlip_zpow_two_mul_add_one]
      exact (hf p.1).symm

/-- Near the boundary, wrapping the strip carries the one collar to the other. -/
theorem stripFold_cylinderInCollar {s : EuclideanHalfSpace 1} (h : halfLineCoord s ≤ 1 / 16)
    (z : Circle) :
    stripFold β (_root_.BordismB.cylinderInCollar ℝ (s, Complex.arg z / π)) =
      circleHalfTurn.collar (z, s) := by
  have h0 := halfLineCoord_nonneg s
  have h1 := hβ.apply_collarProfile h0 (by linarith)
  refine congrArg circleHalfTurn.fold (Prod.ext ?_ (Subtype.ext ?_))
  · show Circle.exp (π * (Complex.arg z / π)) = z
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  · show (projIcc 0 1 zero_le_one (β (_root_.BordismB.cylinderInCollar ℝ
      (s, Complex.arg z / π)).1) : ℝ) = Canon.Manifold.collarProfile (halfLineCoord s)
    rw [_root_.BordismB.cylinderInCollar_fst, h1, Canon.Manifold.collarProfile_of_le h,
      projIcc_of_mem zero_le_one ⟨h0, by linarith⟩]

end Reparam

/-- **Möbius bands agree**: the equivalence of the two unoriented bordism categories carries the
class of the official Möbius band to that of the proofs. -/
theorem toUnorientedBord_mobiusBand :
    (Unoriented.BordismB.toUnorientedBord 1).map
      (Unoriented.BordismB.Hom.mk TwoDimBordism.mobiusBand) = Canon.TQFT.mobiusHom := by
  obtain ⟨β, hβ, hs⟩ := _root_.BordismB.exists_isCylinderReparam_one_sub
  let Ψ : MobiusSurface → circleHalfTurn.Space :=
    stripFold β ∘ surjInv MobiusSurface.surjective_mk
  have hΨ : Ψ ∘ MobiusSurface.mk = stripFold β := funext fun p =>
    (stripFold_eq_iff hβ hs).2 (surjInv_eq MobiusSurface.surjective_mk _)
  have hloc : IsLocalDiffeomorph (𝓡∂ 2) (Canon.collarModel 1) ∞ Ψ := fun w => by
    obtain ⟨p, rfl⟩ := MobiusSurface.surjective_mk w
    exact (MobiusSurface.isLocalDiffeomorph_mk p).of_comp_right
      (hΨ ▸ isLocalDiffeomorph_stripFold hβ p)
  have hbij : Bijective Ψ := by
    refine ⟨fun w w' h => ?_, Surjective.of_comp (g := MobiusSurface.mk)
      (hΨ ▸ surjective_stripFold hβ)⟩
    obtain ⟨p, rfl⟩ := MobiusSurface.surjective_mk w
    obtain ⟨q, rfl⟩ := MobiusSurface.surjective_mk w'
    exact (stripFold_eq_iff hβ hs).1 ((congrFun hΨ p).symm.trans (h.trans (congrFun hΨ q)))
  refine Canon.UnorientedBord.homMk_sound
    ⟨TwoDimBordism.mobiusBand.toOtherDiffeomorph.symm.trans (hloc.diffeomorphOfBijective hbij),
      fun x => isEmptyElim x,
      fun x => (_root_.BordismB.eventually_halfLineCoord_le x).mono fun p hp => ?_⟩
  exact (congrFun hΨ _).trans (stripFold_cylinderInCollar hβ hp p.1)

end Published2.Links.TwoDim
