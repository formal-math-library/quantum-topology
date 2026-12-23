/-
The translation between the structures of a field and of its twist along a knot.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Charge
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorFields
import Canon.Bridge.Proofs.CGP.Torsion.PositiveGluing
import Canon.Bridge.Proofs.EulerStructure.CopyQuotient
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Lemmas.EulerStructure.Quotient
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.Balance
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.GluingMeridians
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.SpaceKnot
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.TubeTwist
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ScaledTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeBoundaryChain

/-!
# Twisting translates by the knot

On a closed connected three-manifold a field twisted along a knot represents the structure of the
field translated by the class of the knot, in the coordinate of canonical combinatorial structures.
The knot is moved into the exterior of a surgery presentation, where the twist changes the charges
by twice the linking numbers with the components.

## Main results

* `FurtherTheory.ChargeChern.sub_eq_cycleClass_of_isTwistOn`
-/

noncomputable section

open scoped Manifold ContDiff Real
open Set Function Metric Canon Canon.FieldDegree AlgebraicTopology SingularHomology
open Canon.Link.IsSurgeryGluing (coordField)

namespace FurtherTheory.ChargeChern

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A connected closed manifold is surgery along positive framed tubes with the cores and the
added point off a given knot; tubes thinner than these miss it. -/
theorem exists_gluing_avoiding (o : Manifold.Orientation (𝓡 3) M)
    (l : Knot.Link (𝓡 3) M 1) :
    ∃ (F : SpatialFramedLink) (τ : Fin F.numComponents → ℝ × ℂ → E3) (ψ : SphereThree → M)
      (σ : Fin F.numComponents → ℝ × ℂ → M) (c : ℝ),
      F.toLink.IsSurgeryGluing o.toOther τ ψ σ ∧
      (∀ i p, PreservesOrientationAt SolidTorus.coverManifoldOrientation (standardOrientation 3)
        (τ i) p) ∧
      F.toLink.HasTubeFramings τ F.framingNumber ∧ 0 < c ∧
      (∀ t, l 0 t ≠ ψ SphereThree.northPole) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 2 * c → ∀ t, σ i p ≠ l 0 t := by
  let X : ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  obtain ⟨F₀, τ, ψ, σ, g, hpos⟩ := X.exists_positive_gluing
  let F : SpatialFramedLink :=
    ⟨F₀.toLink, Canon.Link.normalField τ 1, g.tubes.isFraming_normalField⟩
  have hτ : F.toLink.HasTubeFramings τ F.framingNumber :=
    Canon.Link.hasTubeFramings_of_hasPushOffLinking g.tubes fun i =>
      F.hasPushOffLinking_framingNumber i
  have hl : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (l 0) := l.contMDiff 0
  obtain ⟨h, hh, hd⟩ := exists_isIsotopicToIdIn_disjoint_of_subset_curves (M := M)
    (k := fun _ : Unit => l 0) (m := ∞) (fun _ => hl) (K := range (l 0))
    (l.isCompact_range_component 0).isClosed (fun x hx => mem_iUnion.2 ⟨(), hx⟩)
    (γ := Sum.elim (fun i t => σ i (t, 0)) fun (_ : Unit) _ => ψ SphereThree.northPole)
    (S := fun _ => univ) (fun _ => convex_univ) (by
      rintro (i | _)
      · have hσ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) := fun p =>
          (g.solid_localDiffeomorph i p).contMDiffAt
        exact (hσ.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℂ))
          (contDiff_id.prodMk contDiff_const).contMDiff).contMDiffOn
      · exact contMDiffOn_const)
    (A := tubeCores σ ∪ {ψ SphereThree.northPole})
    (g.isTubeSystem_solid.isCompact_tubeCores.union isCompact_singleton) (by
      rintro q (hq | rfl)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
        exact mem_iUnion.2 ⟨.inl i, t, trivial, rfl⟩
      · exact mem_iUnion.2 ⟨.inr (), 0, trivial, rfl⟩)
    isCompact_empty (empty_disjoint _) isOpen_univ (subset_univ _)
  have hoff : ∀ x ∈ tubeCores σ ∪ {ψ SphereThree.northPole}, h x ∉ range (l 0) := fun x hx hm =>
    disjoint_left.1 hd ⟨x, Or.inr hx, rfl⟩ hm
  obtain ⟨h, rfl⟩ := hh.exists_diffeomorph
  have g₁ := g.comp_isIsotopicToIdIn hh
  obtain ⟨R, hR, hsub⟩ := g₁.exists_solid_subset
    (l.isCompact_range_component 0).isClosed.isOpen_compl (fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact hoff _ (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))
  refine ⟨F, τ, h ∘ ψ, fun i => h ∘ σ i, R / 2, g₁, hpos, hτ, half_pos hR,
    fun t e => hoff _ (.inr rfl) ⟨t, e⟩, fun i p hp t e => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (g₁.solid_mem_iUnion (R := R) i p (by linarith))
  exact hsub j hj ⟨t, e.symm⟩

omit [CompactSpace M] in
/-- **The charges of a twist.**  With the thin tube of the knot in the exterior the charge of the
twisted field exceeds that of the field by twice the linking numbers of the knot, up to twice the
image of the linking matrix. -/
theorem exists_charge_sub_eq {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin F.numComponents → ℝ × ℂ → M} (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (hs : ∀ i, tubeSign (τ i) = 1)
    {T : Fin 1 → ℝ × ℂ → M} (hT : IsTubeSystem T) (hmem : ∀ j p, T j p ∈ exteriorDomain ψ σ)
    (hoff : ∀ a (q : ℝ × ℂ), ‖q.2‖ < 2 → ∀ j p, σ a q ≠ T j p)
    (u v : NonsingularVectorField 3 M) {a : ℝ} (ha : 0 < a)
    (huσ : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 →
      (u (σ i p) : E3) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (-1, 0))
    (hvσ : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 →
      (v (σ i p) : E3) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (-1, 0))
    (hu : ∀ j p, (u (T j p) : E3) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p (a, 0))
    (hv : ∀ j (p : ℝ × ℂ), (v (T j p) : E3) =
      Real.cos (π * max 0 (min 1 (3 - 4 * ‖p.2‖))) •
          differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p (a, 0) +
        Real.sin (π * max 0 (min 1 (3 - 4 * ‖p.2‖))) •
          differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p (0, p.2))
    (hvu : ∀ x, (∀ j (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 4 → x ≠ T j p) → (v x : E3) = (u x : E3))
    {d : ℝ → E3} (hd : ∀ t, g.exteriorCoord (T 0 (t, 0)) = d (-t))
    (h : ∀ i, AreDisjointLoops d (F.curve i)) {ka kb : Fin F.numComponents → ℤ}
    (hka : F.toLink.HasCharge o τ ψ σ u ka) (hkb : F.toLink.HasCharge o τ ψ σ v kb) :
    ∃ e : Fin F.numComponents → ℤ, ∀ i,
      kb i - ka i = 2 * (Canon.linkingNumber (h i) + ∑ j, F.linkingMatrix i j * e j) := by
  obtain ⟨-, va, wa, Ca, hCa, hua, hca, hka⟩ := hka
  obtain ⟨-, vb, wb, Cb, hCb, hvb, hcb, hkb⟩ := hkb
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hr4 : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  have hr1 : (1 / 8 : ℝ) < 1 := by norm_num
  set A : Set M := {ψ Knot.spherePole}ᶜ
  obtain ⟨d₁, hd₁⟩ := g.exists_balance_sub hr (A := A) (hua.areHomotopicOn _).symm
    (fun i z _ => g.solid_ne_pole i _) (fun j t => g.solid_ne_pole j _) neg_axis_ne_zero
    neg_axis_ne_zero (hca.isRimConstant g hs hr hr1) (isRimConstant_of_against g huσ hr hr1)
  obtain ⟨d₂, hd₂⟩ := g.exists_balance_sub hr (A := A) (hvb.areHomotopicOn _).symm
    (fun i z _ => g.solid_ne_pole i _) (fun j t => g.solid_ne_pole j _) neg_axis_ne_zero
    neg_axis_ne_zero (hcb.isRimConstant g hs hr hr1) (isRimConstant_of_against g hvσ hr hr1)
  obtain ⟨ε, -, hε⟩ := F.exists_chain_boundary_eq_tubeBoundary hτ
  refine ⟨fun j => ε j * (d₁ j - d₂ j), fun i => ?_⟩
  set c : Fin F.numComponents → ℤ := fun j => ε j * F.linkingMatrix i j with hc
  obtain ⟨S₀, hS₀, hS₀b⟩ := hε i hr
  obtain ⟨S, hS, hSb, hdeg⟩ := exists_hasDegree_twist_knot g hT hmem i c hr
    (fun a q hq => hoff a q (by linarith)) u v ha hu hv hvu hd (h i) hS₀ hS₀b
  have hSA : S ∈ chainsWithin (g.spaceDomain A) 2 :=
    chainsWithin_mono (show F.toLink.complement ⊆ g.spaceDomain A from fun x hx =>
      ⟨hx, fun e => g.apply_mem_exteriorDomain hx (Or.inl (by
        rw [← Knot.spherePole_eq_northPole]; exact e))⟩) hS
  have hfu := g.continuousOn_pullVector u.continuous_toFun
  obtain ⟨nu, hnu⟩ := exists_hasBalance g i c hr hfu
    (fun x hx => (g.pullVector_eq_zero_iff _ hx).not.2 (u.ne_zero _)) neg_axis_ne_zero
    (isRimConstant_of_against g huσ hr hr1) hS hSb
  have hnv := hasBalance_add g i c hr hfu (g.continuousOn_pullVector v.continuous_toFun) hS hdeg hnu
  obtain ⟨Wu, hWu, hWud⟩ := exists_hasDiscDegree_of_against g huσ i hr hr1 (hs i)
  obtain ⟨Wv, hWv, hWvd⟩ := exists_hasDiscDegree_of_against g hvσ i hr hr1 (hs i)
  have hW : ∀ {w : NonsingularVectorField 3 M} {w' : ∀ x : M, TangentSpace (𝓡 3) x}
      {C : Canon.Link}, F.toLink.IsChargeField τ ψ σ w w' C → ∀ z : ℂ, ‖z‖ ≤ 1 →
        ContinuousMap.const ℂ (-axis) z =
          coordField (σ i) (fun q => w q) (0, ((1 / 8 : ℝ) : ℂ) * z) := fun hw z hz =>
    (hw.coordField_left g hs i (by
      show ‖((1 / 8 : ℝ) : ℂ) * z‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      linarith)).symm
  have e₁ := hd₁ i c S hSA hSb _ _ _ _ _ Wu (hW hca) hWu
    (hca.hasDiscDegree g hs i hr hr1 (hW hca)) hWud
    (hca.hasBalance g hs hCa i c hr hr4 hS hSb) hnu
  have e₂ := hd₂ i c S hSA hSb _ _ _ _ _ Wv (hW hcb) hWv
    (hcb.hasDiscDegree g hs i hr hr1 (hW hcb)) hWvd
    (hcb.hasBalance g hs hCb i c hr hr4 hS hSb) hnv
  rw [← hka] at e₁
  rw [← hkb] at e₂
  have hsum : ∑ j, F.linkingMatrix i j * (ε j * (d₁ j - d₂ j)) =
      ∑ j, c j * d₁ j - ∑ j, c j * d₂ j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hc]; ring
  rw [hsum]
  linarith

/-- **Twisting along a knot translates the structure by the class of the knot.** -/
theorem sub_eq_cycleClass_of_isTwistOn (o : Manifold.Orientation (𝓡 3) M) {T : TriangulationB M}
    [Topology.CWComplex (univ : Set M)] [Topology.RelCWComplex.Finite (univ : Set M)]
    {e₀ : Topology.CWComplex.EulerStructure M}
    {δ : _root_.SmoothEulerStructure (𝓡 3) M ≃ integralH1 M}
    (hcan : ∀ S, _root_.SmoothEulerStructure.IsCanonical (𝓡 3) T (δ S +ᵥ e₀) S)
    (l : Knot.Link (𝓡 3) M 1) (V : Knot.Tube l) (γ : C(stdSimplex ℝ (Fin 2), M))
    (hγ : ∀ s, γ s = l 0 (2 * π * s.1 1)) {u v : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hv : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (htw : Manifold3.IsChargeStructure.IsTwistOn univ V u v) :
    δ (_root_.SmoothEulerStructure.mk v hv) - δ (_root_.SmoothEulerStructure.mk u hu) =
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) := by
  obtain ⟨F, τ, ψ, σ, c, g, hpos, hτ, hc, hlp, hlσ⟩ := exists_gluing_avoiding o l
  have g₂ := g.scale hc
  -- a thin tube of the knot in the exterior
  set K : Set M := insert (ψ SphereThree.northPole)
    (⋃ j, (σ j ∘ tubeScale c) '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 2)) with hKdef
  have hK : IsClosed K := ((g₂.isCompact_iUnion_solid 2).insert _).isClosed
  obtain ⟨ρ, hρ, hmiss⟩ := exists_radius_notMem (f := fun q => V 0 (2 * π * q.1, q.2))
    ((V.continuous 0).comp (by fun_prop))
    (fun t z => by simp only [mul_add, mul_one]; exact V.periodic 0 _ z) hK fun t hm => by
      rw [V.core, hKdef, mem_insert_iff] at hm
      rcases hm with e | e
      · exact hlp _ e
      · obtain ⟨j, ⟨s, z⟩, ⟨-, hz⟩, e⟩ := mem_iUnion.1 e
        refine hlσ j (tubeScale c (s, z)) ?_ _ e
        rw [mem_closedBall_zero_iff] at hz
        simp only [tubeScale_apply, norm_smul, Real.norm_of_nonneg hc.le]
        nlinarith
  set κ : ℝ := (ρ ^ 2)⁻¹ + 1 with hκdef
  have hκ : 1 ≤ κ := le_add_of_nonneg_left (by positivity)
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hsys := isTubeSystem_knotTube V hκ0
  have hKσ : ∀ j p, knotTube V κ j p ∉ K := fun j p e => by
    refine hmiss (-p.1) (Knot.radialShrink κ (starRingEnd ℂ p.2)) ?_ (by
      simpa [knotTube, mul_neg] using e)
    have h := Knot.mul_normSq_radialShrink_lt hκ0 (starRingEnd ℂ p.2)
    rw [Complex.normSq_eq_norm_sq] at h
    have hlt : (ρ ^ 2)⁻¹ * ‖Knot.radialShrink κ (starRingEnd ℂ p.2)‖ ^ 2 < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by simp [hκdef]) (sq_nonneg _)) h
    rwa [inv_mul_lt_iff₀ (pow_pos hρ 2), mul_one,
      pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero] at hlt
  have hoff : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → ∀ j q,
      (σ i ∘ tubeScale c) p ≠ knotTube V κ j q := fun i p hp j q e =>
    hKσ j q (e ▸ mem_insert_of_mem _ (g₂.solid_mem_iUnion i p hp.le))
  have hmem : ∀ j p, knotTube V κ j p ∈
      exteriorDomain ψ fun i => σ i ∘ tubeScale c := by
    rintro j p (e | e)
    · exact hKσ j p (mem_insert_iff.2 (.inl e))
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 e
      exact hoff i (t, 0) (by simp) j p ht
  -- the fields and their charges
  obtain ⟨u', v', hu', hv', huσ, hvσ, huT, hvT, hvu⟩ :=
    exists_twistedFields V g₂ hu hv htw hκ hoff
  have hpull : ∀ w : NonsingularVectorField 3 M, _root_.SmoothEulerStructure.pullField
      (Diffeomorph.refl (𝓡 3) M ∞) w.toFun
        (SeibergWitten.TorsionSide.isRelativeVectorField_nonsingular w) = w := fun w => by
    have hext : ∀ a b : NonsingularVectorField 3 M, a.toFun = b.toFun → a = b := by
      rintro ⟨f, _, _⟩ ⟨f', _, _⟩ (rfl : f = f')
      rfl
    refine hext _ _ (funext fun x => ?_)
    show mfderiv (𝓡 3) (𝓡 3) (id : M → M) x (w x) = w x
    rw [mfderiv_id]
    rfl
  obtain ⟨ka, hka⟩ := g₂.exists_hasCharge u'
  obtain ⟨kb, hkb⟩ := g₂.exists_hasCharge v'
  -- the knot as a loop of space
  let l₀ : C(Circle, M) :=
    ⟨fun z => Canon.Link.onSolidTorus (knotTube V κ 0) (z⁻¹, 0),
      (Canon.Link.continuous_onSolidTorus (hsys.periodic 0)
        (hsys.isLocalDiffeomorph 0).contMDiff.continuous).comp
          (continuous_inv.prodMk continuous_const)⟩
  have hl₀ : ∀ t : ℝ, l₀ (Circle.exp (2 * π * t)) = knotTube V κ 0 (-t, 0) := fun t => by
    show Canon.Link.onSolidTorus (knotTube V κ 0) ((Circle.exp (2 * π * t))⁻¹, 0) = _
    rw [← Circle.exp_neg, ← mul_neg]
    exact Canon.Link.onSolidTorus_tubeCover (hsys.periodic 0) (-t, (0 : ℂ))
  have hdom : ∀ z, l₀ z ∈ exteriorDomain ψ fun i => σ i ∘ tubeScale c := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, hl₀]
    exact hmem 0 _
  have hgc : ContinuousOn g₂.exteriorCoord
      (exteriorDomain ψ fun i => σ i ∘ tubeScale c) := fun q hq =>
    (g₂.exteriorCoord_spec hq).2.2.1.contMDiffAt.continuousAt.continuousWithinAt
  let d₀ : C(Circle, E3) :=
    ⟨fun z => g₂.exteriorCoord (l₀ z), hgc.comp_continuous l₀.continuous hdom⟩
  have hK' := isTubeSystem_exteriorCoord g₂ hsys hmem
  have hd₀ : ∀ t : ℝ, d₀ (Circle.exp (2 * π * t)) = g₂.exteriorCoord (knotTube V κ 0 (-t, 0)) :=
    fun t => congrArg g₂.exteriorCoord (hl₀ t)
  have hdis : ∀ i, AreDisjointLoops (fun t => d₀ (Circle.exp (2 * π * t))) (F.curve i) := fun i =>
    { contDiff_left := by
        simp only [hd₀]
        exact ((hK'.contDiff 0).comp (contDiff_neg.prodMk contDiff_const)).of_le (by simp)
      contDiff_right := (F.smooth i).of_le (by simp)
      periodic_left := fun t => by simp [mul_add, Circle.periodic_exp _]
      periodic_right := F.periodic i
      apply_ne := fun s t e => (g₂.exteriorCoord_spec (hdom _)).1 (mem_iUnion.2 ⟨i, t, e.symm⟩) }
  obtain ⟨e, he⟩ := exists_charge_sub_eq g₂ (hτ.scale hc) (fun i => by
      rw [g.tubes.tubeSign_scale hc, g.tubes.tubeSign_eq_one hpos i])
    hsys hmem hoff u' v' (by positivity) huσ hvσ huT hvT hvu
    (fun t => by rw [hd₀, neg_neg]) hdis hka hkb
  -- the translation
  obtain ⟨μ, hμ, hμlk, hμrel⟩ := exists_meridianClasses g hpos hτ
  let X : ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  obtain ⟨m, hm, hvadd⟩ :=
    (hcan (_root_.SmoothEulerStructure.mk v hv)).exists_vadd_eq_of_hasCharge
      (hcan (_root_.SmoothEulerStructure.mk u hu)) X (Diffeomorph.refl (𝓡 3) M ∞) F
      (fun i => τ i ∘ tubeScale c) ψ (fun i => σ i ∘ tubeScale c)
      (hτ.scale hc) v'.toFun _ hv'.symm u'.toFun _ hu'.symm
      (by rw [hpull]; exact hkb) (by rw [hpull]; exact hka) μ
      fun i α α' hα hα' => by
        refine (hμ i α α' hα hα').trans ?_
        rw [integralH1.map_circleGenerator]
        rfl
  rw [vadd_vadd] at hvadd
  have hδ : δ (_root_.SmoothEulerStructure.mk v hv) =
      (∑ j, m j • μ j) + δ (_root_.SmoothEulerStructure.mk u hu) :=
    (Topology.CWComplex.EulerStructure.existsUnique_vadd_eq e₀ _).unique rfl hvadd.symm
  have hmi : ∀ i, m i = Canon.linkingNumber (hdis i) + ∑ j, F.linkingMatrix i j * e j := fun i => by
    linarith [he i, hm i]
  rw [(cycleClass_eq_curveLoopClass l₀ γ fun q => by
      rw [hl₀, hγ]
      simp [knotTube, V.core, mul_neg]
      rfl).trans (integralH1.map_circleGenerator l₀).symm,
    hμlk l₀ d₀ hdis fun z => (g₂.exteriorCoord_spec (hdom z)).2.1.symm, hδ, add_sub_cancel_right]
  simp only [hmi, add_zsmul, Finset.sum_add_distrib]
  rw [add_eq_left]
  have hz : ∀ (f : Fin F.numComponents → ℤ) (x : integralH1 M),
      (∑ j, f j) • x = ∑ j, f j • x :=
    fun f x => map_sum (zmultiplesHom _ x) f Finset.univ
  calc ∑ i, (∑ j, F.linkingMatrix i j * e j) • μ i
      = ∑ i, ∑ j, e j • F.linkingMatrix i j • μ i := Finset.sum_congr rfl fun i _ => by
        simp only [hz, mul_comm (F.linkingMatrix i _), mul_zsmul]
    _ = ∑ j, e j • ∑ i, F.linkingMatrix j i • μ i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ =>
          (Finset.sum_congr rfl fun i _ =>
            congrArg (fun a : ℤ => e j • a • μ i) (F.isSymm_linkingMatrix.apply j i)).trans
            (map_sum (zsmulAddGroupHom (e j)) (fun i => F.linkingMatrix j i • μ i) _).symm
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hμrel]; exact zsmul_zero _

end FurtherTheory.ChargeChern
