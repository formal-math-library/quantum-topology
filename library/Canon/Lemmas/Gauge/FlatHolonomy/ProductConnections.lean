/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.FlatHolonomy.GaugeQuotient
import Canon.Lemmas.Gauge.TrivialBundleConnection
import Canon.Lemmas.Geometry.Manifold.FlatConnection.GaugeModuli

/-!
# Flat connections on the product bundle: holonomy and moduli

A connection on the product bundle `M × G` is a one-form `A` on `M` with values in the Lie algebra.
Its holonomy along a curve is the value at the end of the solution of `h⁻¹ h' = A` that begins at
`1`.  Over a compact surface with boundary every flat connection is gauge equivalent to one on the
product bundle, so the moduli space of flat connections with holonomies in given conjugacy classes
is the quotient of the flat one-forms with these holonomies by the maps of the surface to `G`.

## Main results

* `FlatConnection.GaugeModuli.hasHolonomy_mk_trivial_iff`: the holonomy solves `h⁻¹ h' = A`.
* `FlatConnection.boundaryGaugeModuli.exists_isQuotientMap_mk`: the moduli space as a quotient.
-/

open MulOpposite PrincipalBundle Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {Q : PrincipalBundle.{u} G B} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]

/-- A connection on the velocity of the curve `t ↦ r t · h t` in a part of the line. -/
theorem IsConnection.apply_mfderivWithin_smul
    {Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}
    {hQ : Q.IsSmooth IB I IQ} (hΘ : Q.IsConnection I IQ hQ Θ) {r : ℝ → Q.E} {h : ℝ → G} {s : Set ℝ}
    {t : ℝ} (hs : UniqueMDiffWithinAt 𝓘(ℝ) s t) (hr : MDifferentiableWithinAt 𝓘(ℝ) IQ r s t)
    (hh : MDifferentiableWithinAt 𝓘(ℝ) I h s t) :
    @id E (Θ (op (h t) • r t) (mfderivWithin 𝓘(ℝ) IQ (fun z ↦ op (h z) • r z) s t (1 : ℝ))) =
      @id E (LieGroup.adjoint I G (h t)⁻¹ (Θ (r t) (mfderivWithin 𝓘(ℝ) IQ r s t (1 : ℝ)))) +
        @id E (mfderivWithin 𝓘(ℝ) I (fun z ↦ (h t)⁻¹ * h z) s t (1 : ℝ)) := by
  have hA : ContMDiff (IQ.prod I) IQ ∞ (fun z : Q.E × G ↦ op z.2 • z.1) := hQ.contMDiff_smul
  have e1 : mfderivWithin 𝓘(ℝ) IQ (fun z ↦ op (h z) • r z) s t =
      (mfderiv (IQ.prod I) IQ (fun z : Q.E × G ↦ op z.2 • z.1) (r t, h t)).comp
        (mfderivWithin 𝓘(ℝ) (IQ.prod I) (fun w ↦ (r w, h w)) s t) :=
    mfderiv_comp_mfderivWithin (g := fun z : Q.E × G ↦ op z.2 • z.1) (f := fun w ↦ (r w, h w)) t
      (hA.mdifferentiableAt (by simp)) (hr.prodMk hh) hs
  have e0 : mfderivWithin 𝓘(ℝ) (IQ.prod I) (fun w ↦ (r w, h w)) s t =
      (mfderivWithin 𝓘(ℝ) IQ r s t).prod (mfderivWithin 𝓘(ℝ) I h s t) :=
    (hr.hasMFDerivWithinAt.prodMk hh.hasMFDerivWithinAt).mfderivWithin hs
  have e2 := mfderiv_prod_eq_add_apply (I := IQ) (I' := I) (I'' := IQ)
    (f := fun z : Q.E × G ↦ op z.2 • z.1) (p := (r t, h t))
    (v := ((mfderivWithin 𝓘(ℝ) IQ r s t (1 : ℝ) : EQ), (mfderivWithin 𝓘(ℝ) I h s t (1 : ℝ) : E)))
    (hA.mdifferentiableAt (by simp))
  let L : EQ →L[ℝ] E := Θ (op (h t) • r t)
  have e3 : (mfderivWithin 𝓘(ℝ) IQ (fun z ↦ op (h z) • r z) s t (1 : ℝ) : EQ) =
      (mfderiv IQ IQ (fun p : Q.E ↦ op (h t) • p) (r t)
          (mfderivWithin 𝓘(ℝ) IQ r s t (1 : ℝ)) : EQ) +
        (mfderiv I IQ (fun z : G ↦ op z • r t) (h t)
          (mfderivWithin 𝓘(ℝ) I h s t (1 : ℝ)) : EQ) := by
    rw [e1, e0]
    exact e2
  have e4 : mfderivWithin 𝓘(ℝ) I (fun z ↦ (h t)⁻¹ * h z) s t =
      (mfderiv I I (fun z : G ↦ (h t)⁻¹ * z) (h t)).comp (mfderivWithin 𝓘(ℝ) I h s t) :=
    mfderiv_comp_mfderivWithin (g := fun z : G ↦ (h t)⁻¹ * z) (f := h) t
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) hh hs
  rw [e4]
  exact (congrArg L e3).trans ((map_add L _ _).trans (congrArg₂ (· + ·)
    (hΘ.equivariant (h t) (r t) (mfderivWithin 𝓘(ℝ) IQ r s t (1 : ℝ)))
    (hΘ.apply_mfderiv_orbit (r t) (h t) (mfderivWithin 𝓘(ℝ) I h s t (1 : ℝ)))))

end PrincipalBundle

namespace FlatConnection

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

section Holonomy

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G M : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- Holonomies are carried along gauge equivalences. -/
theorem FlatBundle.HasHolonomy.of_isGaugeEquivalent {X Y : FlatBundle.{u} IM I G M} {x : M}
    {φ : FundamentalGroup.Concat M x →* G} (h : X.HasHolonomy x φ) (hXY : X.IsGaugeEquivalent Y) :
    Y.HasHolonomy x φ := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨Φ, hΦ, hs, hf⟩ := hXY
  refine ⟨Φ p, (hΦ p).trans hp, fun γ hγ => ?_⟩
  obtain ⟨c, ⟨hc, hh⟩, h0, h1⟩ := h γ hγ
  refine ⟨fun t => Φ (c t), ⟨Φ.contMDiff.comp_contMDiffOn hc, fun t ht => ⟨(hΦ _).trans (hh t ht).1,
    ?_⟩⟩, congrArg Φ h0, by rw [← hs, h1]⟩
  have e : mfderivWithin 𝓘(ℝ) (IM.prod I) (fun s => Φ (c s)) (Icc 0 1) t =
      (mfderiv (IM.prod I) (IM.prod I) Φ (c t)).comp
        (mfderivWithin 𝓘(ℝ) (IM.prod I) c (Icc 0 1) t) :=
    mfderiv_comp_mfderivWithin (g := Φ) (f := c) t (Φ.contMDiff.mdifferentiableAt (by simp))
      ((hc t ht).mdifferentiableWithinAt (by simp))
      (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one) t ht)
  rw [e]
  exact (hf _ _).trans (hh t ht).2

variable [ContinuousMul G]
  {Θ : ∀ p : (trivial M G).E, TangentSpace (IM.prod I) p →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ x : M, TangentSpace IM x →L[ℝ] GroupLieAlgebra I G}

/-- On the product bundle with the connection of the one-form `A` the curve `(γ, h⁻¹ g)` is
horizontal where `h⁻¹ h' = A γ'`. -/
private theorem apply_curve_eq_zero_iff
    (hΘ : (trivial M G).IsConnection I (IM.prod I) (isSmooth_trivial IM I M G) Θ)
    (hA : ∀ (x : M) (v : EM), Θ ((x, 1) : M × G) ((v, 0) : EM × E) = A x v) {γ : ℝ → M} {h : ℝ → G}
    (g : G) {s : Set ℝ} {t : ℝ} (hs : UniqueMDiffWithinAt 𝓘(ℝ) s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) IM γ s t) (hh : MDifferentiableWithinAt 𝓘(ℝ) I h s t) :
    Θ ((γ t, (h t)⁻¹ * g) : M × G) (mfderivWithin 𝓘(ℝ) (IM.prod I)
        (fun r => ((γ r, (h r)⁻¹ * g) : M × G)) s t (1 : ℝ)) = 0 ↔
      mfderivWithin 𝓘(ℝ) I (fun r => (h t)⁻¹ * h r) s t (1 : ℝ) =
        A (γ t) (mfderivWithin 𝓘(ℝ) IM γ s t (1 : ℝ)) := by
  have hi : MDifferentiableWithinAt 𝓘(ℝ) I (fun r => (h r)⁻¹ * g) s t :=
    ((contMDiff_inv I ∞).mul contMDiff_const : ContMDiff I I ∞ fun a : G => a⁻¹ * g)
      |>.mdifferentiableAt (by simp) |>.comp_mdifferentiableWithinAt t hh
  have hm : MDifferentiableWithinAt 𝓘(ℝ) I (fun r => g⁻¹ * h r) s t :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := g⁻¹)).mdifferentiableAt (by simp)
      |>.comp_mdifferentiableWithinAt t hh
  let c : ℝ → (trivial M G).E := fun r => ((γ r, (h r)⁻¹ * g) : M × G)
  have e := hΘ.apply_mfderivWithin_smul (r := c) (h := fun r => g⁻¹ * h r) hs (hγ.prodMk hi) hm
  have e1 : (fun r => op (g⁻¹ * h r) • c r) = fun r => ((γ r, 1) : M × G) := funext fun r =>
    Prod.ext rfl (by
      show (h r)⁻¹ * g * (g⁻¹ * h r) = 1
      group)
  have e2 : (fun r => (g⁻¹ * h t)⁻¹ * (g⁻¹ * h r)) = fun r => (h t)⁻¹ * h r :=
    funext fun r => by group
  have e3 : mfderivWithin 𝓘(ℝ) (IM.prod I) (fun r => ((γ r, 1) : M × G)) s t =
      (mfderivWithin 𝓘(ℝ) IM γ s t).prod 0 :=
    (hγ.hasMFDerivWithinAt.prodMk (hasMFDerivWithinAt_const (1 : G) s t)).mfderivWithin hs
  have e4 : @id E (A (γ t) (mfderivWithin 𝓘(ℝ) IM γ s t (1 : ℝ))) =
      @id E (LieGroup.adjoint I G (g⁻¹ * h t)⁻¹ (Θ ((γ t, (h t)⁻¹ * g) : M × G)
        (mfderivWithin 𝓘(ℝ) (IM.prod I) (fun r => ((γ r, (h r)⁻¹ * g) : M × G)) s t (1 : ℝ)))) +
        @id E (mfderivWithin 𝓘(ℝ) I (fun r => (h t)⁻¹ * h r) s t (1 : ℝ)) := by
    rw [← e2]
    refine Eq.trans ?_ e
    refine (hA _ _).symm.trans ((form_apply_congr Θ (congrFun e1 t).symm _).trans ?_)
    refine congrArg (fun w : EM × E => (Θ (op (g⁻¹ * h t) • c t) w : E)) ?_
    rw [e1]
    exact congrArg (fun L : ℝ →L[ℝ] EM × E => L 1) e3.symm
  have hinj : ∀ w : E, (LieGroup.adjoint I G (g⁻¹ * h t)⁻¹ w : E) = 0 → w = 0 := fun w hw => by
    have h1 := LieGroup.adjoint_mul_apply I (g⁻¹ * h t) (g⁻¹ * h t)⁻¹ w
    have h2 : (fun b : G => g⁻¹ * h t * (g⁻¹ * h t)⁻¹ * b *
        (g⁻¹ * h t * (g⁻¹ * h t)⁻¹)⁻¹) = id := by
      funext b
      simp
    have h3 : (LieGroup.adjoint I G (g⁻¹ * h t * (g⁻¹ * h t)⁻¹) w : E) = w := by
      show mfderiv I I (fun b : G => g⁻¹ * h t * (g⁻¹ * h t)⁻¹ * b *
        (g⁻¹ * h t * (g⁻¹ * h t)⁻¹)⁻¹) 1 w = w
      rw [h2, mfderiv_id]
      rfl
    exact h3.symm.trans (h1.trans ((congrArg (fun b : E =>
      (LieGroup.adjoint I G (g⁻¹ * h t) b : E)) hw).trans (map_zero _)))
  have key : ∀ a b z : E, a = z + b → (z = 0 ↔ b = a) := fun a b z hz =>
    ⟨fun h0 => by rw [hz, h0, zero_add], fun h1 => by rwa [h1, right_eq_add] at hz⟩
  exact Iff.trans ⟨fun h0 => (congrArg (fun b : E =>
    (LieGroup.adjoint I G (g⁻¹ * h t)⁻¹ b : E)) h0).trans (map_zero _), hinj _⟩ (key _ _ _ e4)

/-- **The holonomy is the path ordered exponential.**  Let the one-form `A` on `M` with values in
the Lie algebra give a flat connection on the product bundle `M × G`.  A homomorphism `φ` is a
holonomy of its class at `x` if and only if, up to one conjugation, it takes every smooth loop `γ`
at `x` to the end `h 1` of the solution of `h⁻¹ h' = A γ'`, `h 0 = 1`. -/
theorem GaugeModuli.hasHolonomy_mk_trivial_iff
    (hΘ : Θ ∈ (trivial M G).flatConnections I (IM.prod I) (isSmooth_trivial IM I M G))
    (hA : ∀ (x : M) (v : EM), Θ ((x, 1) : M × G) ((v, 0) : EM × E) = A x v) {x : M}
    {φ : FundamentalGroup.Concat M x →* G} :
    GaugeModuli.HasHolonomy (Quot.mk _ ⟨trivial M G, isSmooth_trivial IM I M G, Θ, hΘ⟩) x φ ↔
      ∃ g : G, ∀ γ : Path x x, ContMDiffOn 𝓘(ℝ) IM ∞ γ.extend (Icc 0 1) →
        ∃ h : ℝ → G, ContMDiffOn 𝓘(ℝ) I ∞ h (Icc 0 1) ∧ h 0 = 1 ∧
          (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) I (fun s => (h t)⁻¹ * h s) (Icc 0 1) t (1 : ℝ) =
            A (γ.extend t) (mfderivWithin 𝓘(ℝ) IM γ.extend (Icc 0 1) t (1 : ℝ))) ∧
          φ (FundamentalGroup.Concat.mk γ) = g⁻¹ * h 1 * g := by
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)
  constructor
  · rintro ⟨X, hX, hφ⟩
    obtain ⟨⟨y, g⟩, hp, h⟩ := hφ.of_isGaugeEquivalent (FlatBundle.mk_eq_mk_iff.1 hX)
    obtain rfl : y = x := hp
    refine ⟨g, fun γ hγ => ?_⟩
    obtain ⟨c, ⟨hc, hh⟩, h0, h1⟩ := h γ hγ
    let c' : ℝ → M × G := c
    have hc2 : ContMDiffOn 𝓘(ℝ) I ∞ (fun t => (c' t).2) (Icc 0 1) :=
      contMDiff_snd.comp_contMDiffOn hc
    have ec : ∀ t ∈ Icc (0 : ℝ) 1, ((γ.extend t, (g * (c' t).2⁻¹)⁻¹ * g) : M × G) = c' t :=
      fun t ht => Prod.ext (hh t ht).1.symm (by simp)
    refine ⟨fun t => g * (c' t).2⁻¹, contMDiffOn_const.mul hc2.inv, ?_, fun t ht => ?_, ?_⟩
    · have e0 : (c' 0).2 = g := congrArg Prod.snd h0
      simp [e0]
    · refine (apply_curve_eq_zero_iff (h := fun t => g * (c' t).2⁻¹) hΘ.1 hA g (hu t ht)
        ((hγ t ht).mdifferentiableWithinAt (by simp))
        (((contMDiffOn_const (c := g)).mul hc2.inv t ht).mdifferentiableWithinAt (by simp))).1 ?_
      refine (form_apply_congr Θ (ec t ht) _).trans (Eq.trans ?_ (hh t ht).2)
      exact congrArg (fun L : ℝ →L[ℝ] EM × E => (Θ (c' t) (L 1) : E))
        (mfderivWithin_congr ec (ec t ht))
    · have e1 : (c' 1).2 * φ (FundamentalGroup.Concat.mk γ) = g := congrArg Prod.snd h1
      rw [eq_inv_mul_of_mul_eq e1]
      group
  · rintro ⟨g, h⟩
    refine ⟨_, rfl, (x, g), rfl, fun γ hγ => ?_⟩
    obtain ⟨k, hk, hk0, hkA, hk1⟩ := h γ hγ
    refine ⟨fun t => (γ.extend t, (k t)⁻¹ * g), ⟨hγ.prodMk (hk.inv.mul contMDiffOn_const),
      fun t ht => ⟨rfl, ?_⟩⟩, ?_, ?_⟩
    · exact (apply_curve_eq_zero_iff hΘ.1 hA g (hu t ht)
        ((hγ t ht).mdifferentiableWithinAt (by simp))
        ((hk t ht).mdifferentiableWithinAt (by simp))).2 (hkA t ht)
    · exact Prod.ext γ.extend_zero (by simp [hk0])
    · refine Prod.ext γ.extend_one ?_
      show (k 1)⁻¹ * g * φ (FundamentalGroup.Concat.mk γ) = g
      rw [hk1]
      group

end Holonomy

section Moduli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G] [ConnectedSpace G] [ContinuousMul G]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {x : S}

/-- **The moduli space is the quotient of the flat connections by the gauge group.**  On the product
bundle `S × G` over a compact surface with boundary take the flat connections with holonomies in
the classes `C` round the boundary circles, with the smooth topology.  The passage to the classes is
a quotient map of this space onto the moduli space, and two connections have the same class if and
only if a gauge transformation `(s, a) ↦ (s, u s * a)`, for a smooth map `u : S → G`, carries one to
the other. -/
theorem boundaryGaugeModuli.exists_isQuotientMap_mk {ι : Type*} [Nonempty ι]
    {ℓ : ι → FundamentalGroup.Concat S x} (hℓ : RunsRoundBoundary (𝓡∂ 2) ℓ)
    (C : ι → ConjClasses G) :
    ∃ f : {Θ : (trivial S G).flatConnections I ((𝓡∂ 2).prod I) (isSmooth_trivial (𝓡∂ 2) I S G) //
        ∃ φ, FlatBundle.HasHolonomy ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ.1, Θ.2⟩ x φ ∧
          ∀ j, ConjClasses.mk (φ (ℓ j)) = C j} → boundaryGaugeModuli.{0} (𝓡∂ 2) I ℓ C,
      @IsQuotientMap _ _ (.induced (fun Θ p => .ofSubsingleton ℝ _ E (0 : Fin 1) (Θ.1.1 p))
        (Manifold.smoothFormTopology ((𝓡∂ 2).prod I) (trivial S G).E E 1)) _ f ∧
      (∀ Θ, (f Θ).1 = Quot.mk _ ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ.1.1, Θ.1.2⟩) ∧
      ∀ Θ Θ', f Θ = f Θ' ↔ ∃ u : S → G, ContMDiff (𝓡∂ 2) I ∞ u ∧ ∀ (p : S × G) v,
        Θ'.1.1 (p.1, u p.1 * p.2) (mfderiv ((𝓡∂ 2).prod I) ((𝓡∂ 2).prod I)
          (fun p : S × G => (p.1, u p.1 * p.2)) p v) = Θ.1.1 p v := by
  let _ := Goldman.homConjTopology (FundamentalGroup.Concat S x) G
  obtain ⟨f, hf, hfφ, hfΘ⟩ := boundaryHolonomyModuli.exists_isQuotientMap_trivial (I := I) hℓ C
  obtain ⟨e, he⟩ := exists_homeomorph_boundaryHolonomyModuli.{0} (I := I) hℓ C
  refine ⟨fun Θ => e.symm (f Θ), @IsQuotientMap.comp _ _ _ f e.symm (.induced _ _) _ _
    e.symm.isQuotientMap hf, fun Θ => ?_, fun Θ Θ' => e.symm.injective.eq_iff.trans (hfΘ Θ Θ')⟩
  obtain ⟨φ, hφ, hC⟩ := Θ.2
  let A : boundaryGaugeModuli.{0} (𝓡∂ 2) I ℓ C := ⟨Quot.mk _ _, hℓ, φ, ⟨_, rfl, hφ⟩, hC⟩
  have h : e A = f Θ := Subtype.ext (((he A φ).1 ⟨_, rfl, hφ⟩).trans (hfφ Θ φ hφ).symm)
  exact congrArg Subtype.val (e.symm_apply_eq.2 h.symm)

end Moduli

end FlatConnection
