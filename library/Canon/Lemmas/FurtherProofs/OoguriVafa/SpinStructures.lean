/-
The skein-valued counts for the two spin structures of a solid torus.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.SpinTest
import Canon.Lemmas.BareCurves.Linear.TurnedFrames
import Canon.Lemmas.BareCurves.Official.Count
import Canon.Lemmas.BareCurves.TwoTests
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FurtherProofs.SkeinCount.AxisFrame
import Canon.Lemmas.FurtherProofs.SkeinCount.Degree
import Canon.Lemmas.Topology.AnnulusCore
import Canon.FurtherProofs.OoguriVafa.ClosedCount

/-!
# The two spin structures of the Lagrangian

The signs of the curves with boundary on a solid torus `L` depend on the spin structure of `L`.
There are two spin structures.  They differ by a sign along the core, so the signs of a curve differ
by the `k`-th power of this sign, where `k` is the winding number of its boundary.

## Main results

* `FurtherProofs.OoguriVafa.iff_iff_zpow_eq_one`: two spin structures on a loop of frames.
* `FurtherProofs.OoguriVafa.exists_equiv_units`: there are two spin structures.
* `FurtherProofs.OoguriVafa.IsTotalCount.zpow_smul`,
  `FurtherProofs.OoguriVafa.IsOpenCurveCount.zpow_smul`,
  `FurtherProofs.OoguriVafa.IsClosedCount.of_spinStructure`: the counts for the other one.
-/

open AlgebraicTopology BareCurves Filter Manifold Set SkeinCount Topology
open Homfly hiding thickening
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff LaurentPolynomial LaurentSeries Real

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {ε : ℤˣ}
  {closes₁ closes₂ : C(Circle, OrientedFrameBundle (thickeningOrientation Annulus.region)) → Prop}

/-- The solid torus misses the axis. -/
private theorem ne_zero_or_ne_zero :
    ∀ x ∈ SkeinCount.thickening Annulus.region, x 0 ≠ 0 ∨ x 1 ≠ 0 := fun x hx => by
  by_contra! h1
  have h2 : shadow x = 0 := Complex.ext h1.1 h1.2
  have h3 := (Annulus.mem_thickening_region.1 hx).1
  rw [h2, norm_zero] at h3
  exact absurd h3 (by norm_num)

/-- **Two tests of loops of frames** on the solid torus that do not always agree differ on the loops
that wind round the torus an odd number of times. -/
theorem iff_iff_zpow_eq_one (h₁ : IsSpinTest closes₁) (h₂ : IsSpinTest closes₂)
    (hε : ε = 1 ↔ ∀ c, closes₁ c ↔ closes₂ c)
    (c : C(Circle, OrientedFrameBundle (thickeningOrientation Annulus.region)))
    {f : C(Circle, Circle)}
    (hf : ∀ z, (f z : ℂ) = shadow (c z).1.1.1 / (‖shadow (c z).1.1.1‖ : ℂ)) :
    (closes₁ c ↔ closes₂ c) ↔ ε ^ Circle.degree f = 1 := by
  obtain ⟨h, hh⟩ : ∃ h : ContinuousMap.HomotopyEquiv (SkeinCount.thickening Annulus.region) Circle,
    ∀ p, (h.toFun p : ℂ) = shadow p / (‖shadow p‖ : ℂ) := exists_annulusHomotopyEquiv
  let c₀ : C(Circle, OrientedFrameBundle (thickeningOrientation Annulus.region)) :=
    (axisFrame ne_zero_or_ne_zero).comp h.invFun
  -- loops of frames are compared with powers of a loop over the core
  have key (c : C(Circle, OrientedFrameBundle (thickeningOrientation Annulus.region)))
      (f : C(Circle, Circle)) (hf : h.toFun.comp (OrientedFrameBundle.proj.comp c) = f) :
      (closes₁ c ↔ closes₂ c) ↔ (closes₁ c₀ ↔ closes₂ c₀) ∨ Even (Circle.degree f) := by
    have h2 : (OrientedFrameBundle.proj.comp c).Homotopic
        (h.invFun.comp ⟨fun z => z ^ Circle.degree f, continuous_zpow _⟩) := by
      have h3 := h.left_inv.comp (.refl (OrientedFrameBundle.proj.comp c))
      rw [ContinuousMap.comp_assoc, hf, ContinuousMap.id_comp] at h3
      exact h3.symm.trans ((ContinuousMap.Homotopic.refl _).comp
        (Circle.homotopic_of_degree_eq (Circle.degree_zpow _).symm))
    rw [h₁.iff_iff_of_homotopic h₂ (c' := c₀.comp ⟨fun z => z ^ Circle.degree f,
      continuous_zpow _⟩) h2, h₁.comp_zpow_iff, h₂.comp_zpow_iff]
    tauto
  rw [key c f (ContinuousMap.ext fun z => Circle.ext ((hh _).trans (hf z).symm))]
  have h3 : (closes₁ c₀ ↔ closes₂ c₀) ↔ ε = 1 :=
    ⟨fun h4 => hε.2 fun c => (key c _ rfl).2 (.inl h4), fun h4 => hε.1 h4 c₀⟩
  rw [h3]
  obtain rfl | rfl := Int.units_eq_one_or ε
  · simp
  · obtain hw | hw := Int.even_or_odd (Circle.degree f)
    · simp [hw, hw.neg_one_zpow]
    · simp [Int.not_even_iff_odd.2 hw, hw.neg_one_zpow]

variable {X : Type} [TopologicalSpace X] {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
  {i : SkeinCount.thickening Annulus.region → X}
  {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}

/-- **Two tests of loops of frames along the boundary** of a curve differ by the power of the sign
whose exponent is the winding number of the boundary. -/
theorem prod_eq_zpow (h₁ : IsSpinTest closes₁) (h₂ : IsSpinTest closes₂)
    (hε : ε = 1 ↔ ∀ c, closes₁ c ↔ closes₂ c) (hd : IsDegree e i d) {u : BareMap (range i)}
    (hA : HasClass (range i) u.toFun A) {n : ℕ} {γ : Fin n → ℝ → u.carrier} (hγ : IsBoundaryLoops γ)
    {b : Fin n → C(Circle, OrientedFrameBundle (thickeningOrientation Annulus.region))}
    (hb : ∀ j t, i (b j (Circle.exp (2 * π * t))).1.1 = u.toFun (γ j t)) {δ : Fin n → ℤˣ}
    (hδ : ∀ j, δ j = 1 ↔ (closes₁ (b j) ↔ closes₂ (b j))) : ∏ j, δ j = ε ^ (d A).1 := by
  obtain ⟨h, hh⟩ := exists_torusHomotopyEquiv hd.2.2.1
  let f (j : Fin n) : C(Circle, Circle) := h.toFun.comp
    ((⟨fun p => ⟨i p, mem_range_self p⟩, hd.2.2.1.continuous.subtype_mk _⟩ :
      C(SkeinCount.thickening Annulus.region, range i)).comp (OrientedFrameBundle.proj.comp (b j)))
  choose G hG using fun j => Circle.exists_lift (f j)
  have h1 := hA.turn_boundary (fun j => ⟨(hγ.1 j).1, fun t => ((hγ.1 j).2 t).1⟩)
    (fun j t => ((hγ.1 j).2 t).2) hγ.2 h.toFun (g := fun j t => G j (2 * π * t))
    (fun j => by fun_prop) fun j t ht =>
      (hG j _).trans (congrArg h.toFun (Subtype.ext (hb j t)))
  have h2 (j) : G j (2 * π * 1) - G j (2 * π * 0) = 2 * π * Circle.degree (f j) := by
    have h3 := Circle.lift_add_two_pi (G j).continuous (hG j) 0
    rw [zero_add] at h3
    rw [mul_one, mul_zero, h3]
    ring
  rw [hd.turn_boundary hh, Finset.sum_congr rfl fun j _ => h2 j, ← Finset.mul_sum] at h1
  have h3 : (d A).1 = ∑ j, Circle.degree (f j) := by
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h1
  have h4 (j) : δ j = ε ^ Circle.degree (f j) := by
    have h5 := (hδ j).trans (iff_iff_zpow_eq_one h₁ h₂ hε (b j) (f := f j) fun z => hh _)
    obtain h6 | h6 := Int.units_eq_one_or (ε ^ Circle.degree (f j))
    · rw [h5.2 h6, h6]
    · rw [h6]
      exact (Int.units_eq_one_or (δ j)).resolve_left fun h7 => by
        rw [h5.1 h7] at h6
        exact absurd h6 (by decide)
  rw [h3, Finset.prod_congr rfl fun j _ => h4 j]
  exact (map_prod (zpowersHom ℤˣ ε) (fun j => Multiplicative.ofAdd (Circle.degree (f j)))
    Finset.univ).symm

variable {p₁ p₂ : OrientedFrameBundle (thickeningOrientation Annulus.region)}
  {𝔰 : SpinStructureB _ p₁} {𝔱 : SpinStructureB _ p₂}

/-- **There are two spin structures** of the solid torus: they correspond to the signs. -/
theorem exists_equiv_units (𝔰 : SpinStructureB (thickeningOrientation Annulus.region) p₁)
    (p₂ : OrientedFrameBundle (thickeningOrientation Annulus.region)) :
    ∃ s : SpinStructureB (thickeningOrientation Annulus.region) p₂ ≃ ℤˣ,
      ∀ 𝔱, s 𝔱 = 1 ↔ ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c := by
  classical
  let s (𝔱 : SpinStructureB (thickeningOrientation Annulus.region) p₂) : ℤˣ :=
    if ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c then 1 else -1
  have hs (𝔱) : s 𝔱 = 1 ↔ ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c := by
    simp only [s]
    split_ifs with h <;> simp [h]
  obtain ⟨h, hh⟩ : ∃ h : ContinuousMap.HomotopyEquiv (SkeinCount.thickening Annulus.region) Circle,
    ∀ p, (h.toFun p : ℂ) = shadow p / (‖shadow p‖ : ℂ) := exists_annulusHomotopyEquiv
  have hinj : Function.Injective s := fun 𝔱 𝔲 h1 => by
    refine Subtype.ext (MonoidHom.ext fun g => ?_)
    obtain ⟨c, hc⟩ : ∃ c, FundamentalGroup.RepresentsLoop g c := by
      induction g using Quotient.inductionOn with | _ l =>
      obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap l
      exact ⟨c, FundamentalGroup.representsLoop_fromPath l c hc⟩
    have h2 (𝔱 : SpinStructureB (thickeningOrientation Annulus.region) p₂) :=
      iff_iff_zpow_eq_one (isSpinTest_spinStructure 𝔰) (isSpinTest_spinStructure 𝔱) (hs 𝔱) c
        (f := h.toFun.comp (OrientedFrameBundle.proj.comp c)) fun z => hh _
    have h3 (𝔱 : SpinStructureB (thickeningOrientation Annulus.region) p₂) :
        spinTest 𝔱 c ↔ 𝔱.1 g = 1 :=
      ⟨fun h => h g hc, fun h x hx => (hx.map_eq 𝔱.1 hc).trans h⟩
    have h4 : spinTest 𝔱 c ↔ spinTest 𝔲 c := by
      have h5 := (h2 𝔱).trans ((congrArg (· ^ _ = 1) h1).to_iff.trans (h2 𝔲).symm)
      change (spinTest 𝔰 c ↔ spinTest 𝔱 c) ↔ (spinTest 𝔰 c ↔ spinTest 𝔲 c) at h5
      tauto
    rw [h3, h3] at h4
    obtain h5 | h5 := Int.units_eq_one_or (𝔱.1 g)
    · rw [h5, h4.1 h5]
    · rw [h5]
      exact ((Int.units_eq_one_or (𝔲.1 g)).resolve_left fun h6 =>
        absurd (h5.symm.trans (h4.2 h6)) (by decide)).symm
  -- the frames around the axis close up in one spin structure only
  obtain ⟨𝔱, 𝔲, h1⟩ := exists_spinStructure_axisFrame ne_zero_or_ne_zero p₂
  have h2 : 𝔱 ≠ 𝔲 := by
    rintro rfl
    have h3 (z : Circle) : (3 / 2 : ℝ) • !₂[(z : ℂ).re, (z : ℂ).im, 0] ∈
        SkeinCount.thickening Annulus.region := Annulus.mem_thickening_region.2 (by
      have h4 : shadow ((3 / 2 : ℝ) • !₂[(z : ℂ).re, (z : ℂ).im, 0]) = ((3 / 2 : ℝ) : ℂ) * z := by
        apply Complex.ext <;> simp [shadow]
      rw [h4, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      norm_num)
    let c : C(Circle, OrientedFrameBundle (thickeningOrientation Annulus.region)) :=
      (axisFrame ne_zero_or_ne_zero).comp ⟨fun z => ⟨_, h3 z⟩, by fun_prop⟩
    have : PathConnectedSpace (OrientedFrameBundle (thickeningOrientation Annulus.region)) :=
      ⟨⟨p₂⟩, OrientedFrameBundle.joined⟩
    obtain ⟨x, hx⟩ := FundamentalGroup.exists_representsLoop p₂ c
    obtain ⟨h4, h5⟩ := h1 _ x hx
    exact absurd (h4.symm.trans (h5 (3 / 2) (by norm_num) fun _ => rfl)) (by decide)
  refine ⟨.ofBijective s ⟨hinj, fun ε => ?_⟩, hs⟩
  have h3 := hinj.ne h2
  obtain h4 | h4 := Int.units_eq_one_or (s 𝔱) <;> obtain h5 | h5 := Int.units_eq_one_or (s 𝔲) <;>
    obtain rfl | rfl := Int.units_eq_one_or ε
  all_goals first | exact ⟨𝔱, h4⟩ | exact ⟨𝔲, h5⟩ | exact absurd (h4.trans h5.symm) h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The sign of a curve for the other spin structure. -/
theorem hasSign_zpow_mul (hε : ε = 1 ↔ ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c) (hd : IsDegree e i d)
    {u : BareMap (range i)} (hA : HasClass (range i) u.toFun A)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {τ : ℤˣ}
    (h : HasSign J u.toFun i 𝔰 τ) : HasSign J u.toFun i 𝔱 (ε ^ (d A).1 * τ) := by
  classical
  obtain ⟨hJ, ⟨η, hη, hi⟩, hS, hs⟩ := (hasSign_iff_hasSignFor _ _ _ _ _).1 h
  have h1 : u.IsHolomorphic fun _ => J := ⟨hu, fun p => by
    have h2 := hs.1 p (EuclideanSpace.single 1 1)
    rwa [show turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 by simp [turn]] at h2⟩
  obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation u.carrier) fun _ => rfl
  obtain ⟨b, hb, hb'⟩ := hs.exists_mul_prod (isBorderedCurve_of_isHolomorphic hi hJ hη h1 hu')
    (isSpinTest_spinStructure 𝔱) hγ
  have h3 (j) : (if spinTest 𝔰 (b j) ↔ spinTest 𝔱 (b j) then (1 : ℤˣ) else -1) = 1 ↔
      (spinTest 𝔰 (b j) ↔ spinTest 𝔱 (b j)) := by
    split_ifs with h <;> simp [h]
  have h4 := hb' _ h3
  rw [prod_eq_zpow (isSpinTest_spinStructure 𝔰) (isSpinTest_spinStructure 𝔱) hε hd hA hγ hb h3,
    mul_comm] at h4
  exact (hasSign_iff_hasSignFor _ _ _ _ _).2 ⟨hJ, ⟨η, hη, hi⟩, hS, h4⟩

variable {Λ : Perturbation σ J (range i)} {u : BareMap (range i)}

/-- The weight of a curve for the other spin structure. -/
theorem hasWeight_zpow_mul (hε : ε = 1 ↔ ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c) (hd : IsDegree e i d)
    (hA : HasClass (range i) u.toFun A) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {w : ℚ}
    (h : SkeinCount.HasWeight 𝔰 Λ u w) :
    SkeinCount.HasWeight 𝔱 Λ u (((ε ^ (d A).1 : ℤˣ) : ℤ) * w) := by
  obtain ⟨h0, J', τ, h1, h2, rfl⟩ := h
  refine ⟨h0, J', fun k => ε ^ (d A).1 * τ k, fun k hk => ⟨(h1 k hk).1,
    hasSign_zpow_mul hε hd hA hu hu' (h1 k hk).2⟩, h2, ?_⟩
  have h3 := mul_finsum_mem (s := {k | u.IsHolomorphic (Λ.branch u k)}) (fun k => (τ k : ℤ))
    ((ε ^ (d A).1 : ℤˣ) : ℤ)
  rw [← mul_div_assoc]
  congr 1
  exact_mod_cast h3

variable {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}

/-- **The term of a curve for the other spin structure.** -/
theorem hasTerm_zpow_smul (hε : ε = 1 ↔ ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c) (hd : IsDegree e i d)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hA : HasClass (range i) u.toFun A)
    {x : CountSkein Annulus.region} (h : HasTerm B Λ u hJ x) :
    HasTerm (⟨B.field, B.chain⟩ : Brane J i 𝔱) Λ u hJ (ε ^ (d A).1 • x) := by
  have := hd.1.t2Space
  obtain ⟨⟨hu, -, hu', -⟩, -⟩ := isGood_of_hasTerm hi h
  obtain ⟨h1, h2, h3, w, D, hw, hD, rfl⟩ := h
  refine ⟨h1, h2, h3, _, D, hasWeight_zpow_mul hε hd hA hu hu' hw, hD, ?_⟩
  obtain h4 | h4 := Int.units_eq_one_or (ε ^ (d A).1) <;> simp [h4]

/-- The regular perturbations are the same for both spin structures. -/
theorem isRegular_of_spinStructure (hε : ε = 1 ↔ ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c)
    (hd : IsDegree e i d) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) {n : ℤ}
    (h : IsRegular B Λ hJ (ofClass A) n) :
    IsRegular (⟨B.field, B.chain⟩ : Brane J i 𝔱) Λ hJ (ofClass A) n :=
  ⟨h.1, fun u hu => (h.2 u hu).elim fun _ hy => ⟨_, hasTerm_zpow_smul hε hd hi hu.1 hy⟩⟩

/-- The relation of two spin structures is symmetric. -/
private theorem eq_one_iff_symm (hε : ε = 1 ↔ ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c) :
    ε = 1 ↔ ∀ c, spinTest 𝔱 c ↔ spinTest 𝔰 c :=
  hε.trans (forall_congr' fun _ => iff_comm)

/-- **The count of all curves for the other spin structure** is the count for the given one times
the power of the sign whose exponent is the winding number. -/
theorem IsTotalCount.zpow_smul (hε : ε = 1 ↔ ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c)
    (hd : IsDegree e i d) {y : CountSkein Annulus.region} (h : IsTotalCount B σ hJ A y) :
    IsTotalCount (⟨B.field, B.chain⟩ : Brane J i 𝔱) σ hJ A (ε ^ (d A).1 • y) := by
  obtain ⟨hM, h⟩ := h
  have hi := hM.2.1
  refine ⟨hM, fun n => ⟨(h n).1.mono fun Λ => isRegular_of_spinStructure hε hd hi,
    (h n).2.mono fun Λ hΛ hreg => ?_⟩⟩
  obtain ⟨m, u, t, hu, ht, hy⟩ :=
    hΛ (isRegular_of_spinStructure (𝔱 := 𝔰) (eq_one_iff_symm hε) hd hi hreg)
  refine ⟨m, u, fun k => ε ^ (d A).1 • t k, hu, fun k =>
    hasTerm_zpow_smul hε hd hi (hu.1 k).1 (ht k), ?_⟩
  rw [Finset.sum_congr rfl fun k _ => smul_comm _ _ (t k), ← Finset.smul_sum, ← smul_sub]
  exact AddSubgroup.zsmul_mem _ hy _

/-- **The count of the curves without closed components for the other spin structure.** -/
theorem IsOpenCurveCount.zpow_smul (hε : ε = 1 ↔ ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c)
    (hd : IsDegree e i d) {y : CountSkein Annulus.region} (h : IsOpenCurveCount B σ hJ A y) :
    IsOpenCurveCount (⟨B.field, B.chain⟩ : Brane J i 𝔱) σ hJ A (ε ^ (d A).1 • y) := by
  obtain ⟨hM, A', f, hA', hf, h⟩ := h
  have hi := hM.2.1
  refine ⟨hM, A', fun Λ => ((ε ^ (d A).1 : ℤˣ) : ℤ) • f Λ, hA', ?_, fun n =>
    ⟨(h n).1.mono fun Λ => isRegular_of_spinStructure hε hd hi,
      (h n).2.mono fun Λ hΛ hreg => ?_⟩⟩
  · refine Germ.coe_eq.2 ((Germ.coe_eq.1 hf).mono fun Λ hΛ => ?_)
    change CompletedSkein.of y = f Λ at hΛ
    change CompletedSkein.of (((ε ^ (d A).1 : ℤˣ) : ℤ) • y) = _
    rw [map_zsmul, hΛ]
  · obtain ⟨m, u, t, hu, ht, hy⟩ :=
      hΛ (isRegular_of_spinStructure (𝔱 := 𝔰) (eq_one_iff_symm hε) hd hi hreg)
    refine ⟨m, u, fun k => ε ^ (d A).1 • t k, hu, fun k =>
      hasTerm_zpow_smul hε hd hi (hu.1 k).1.2 (ht k), ?_⟩
    rw [← Finset.smul_sum, Units.smul_def, QuotientAddGroup.mk_zsmul, ← hy]
    rfl

/-- **The count of the closed curves** does not depend on the spin structure. -/
theorem IsClosedCount.of_spinStructure (hε : ε = 1 ↔ ∀ c, spinTest 𝔰 c ↔ spinTest 𝔱 c)
    (hd : IsDegree e i d) {y : ℚ[T;T⁻¹]⸨X⸩} (h : IsClosedCount B σ hJ A y) :
    IsClosedCount (⟨B.field, B.chain⟩ : Brane J i 𝔱) σ hJ A y := by
  obtain ⟨hM, h⟩ := h
  have hi := hM.2.1
  have := hd.1.t2Space
  refine ⟨hM, fun n => ⟨(h n).1.mono fun Λ => isRegular_of_spinStructure hε hd hi,
    (h n).2.mono fun Λ hΛ hreg => ?_⟩⟩
  obtain ⟨m, u, w, hu, hw, hy⟩ :=
    hΛ (isRegular_of_spinStructure (𝔱 := 𝔰) (eq_one_iff_symm hε) hd hi hreg)
  refine ⟨m, u, w, hu, fun k => ?_, hy⟩
  obtain ⟨⟨hA, h0⟩, h1⟩ := hu.1 k
  obtain ⟨x, hx⟩ := hreg.2 (u k) ⟨hA, h1⟩
  obtain ⟨⟨h2, -, h3, -⟩, -⟩ := isGood_of_hasTerm hi hx
  have h4 := hasWeight_zpow_mul hε hd hA h2 h3 (hw k)
  rwa [hd.fst_eq_zero h0 hA, zpow_zero, Units.val_one, Int.cast_one, one_mul] at h4

end FurtherProofs.OoguriVafa
