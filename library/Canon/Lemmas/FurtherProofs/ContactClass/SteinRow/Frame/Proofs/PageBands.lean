/-
The surface of a tube with tunnels in a page has upper bands.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.LowerCircles
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.UpperBands
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CircleDuals
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CirclePosition
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.RadialChange
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.SideBand

/-!
# The upper bands of a page with tunnels

The middle lines of the tunnels over the page, continued by discs of the exterior, are lower
circles of the surface of the tube with the tunnels.  They are made smooth and transverse to the
upper circles, and the circle in the page, the halves of the upper circles over the page and a part
of the meridian are fixed meanwhile.  So each of them still crosses the upper circles over the page
once, and the lower circles do not separate the surface.

## Main results

* `FurtherProofs.ContactClass.exists_upperBands_of_radialBands`: from topological circles to
  smooth ones with bands.
* `FurtherProofs.ContactClass.exists_upperBands`: the upper bands of a page with tunnels.
-/

open Set Metric Filter Function Topology Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)
open FarFloer.LensSpace
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K}
  {φ : Fin d → EuclideanSpace ℝ (Fin 3) → M} {oM : Manifold.Orientation (𝓡 3) M}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [ConnectedSpace S]

/-- A point of the right half of the circle with vanishing imaginary part is `1`. -/
theorem eq_one_of_re_pos {u : Circle} (hu : 0 < (u : ℂ).re) (h0 : (u : ℂ).im = 0) : u = 1 := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply, h0, mul_zero, add_zero] at h
  exact Circle.ext (Complex.ext (by rw [Circle.coe_one, Complex.one_re]; nlinarith) (by simp [h0]))

/-- The side of the angle of a point of a tunnel. -/
theorem im_exp_neg_arctan (t : ℝ) :
    ((Circle.exp (-Real.arctan t) : Circle) : ℂ).im = -(t / √(1 + t ^ 2)) := by
  rw [im_coe_exp, Real.sin_neg, Real.sin_arctan]

/-- A negative value of a periodic function with zeros lies between two zeros. -/
theorem exists_Ioo_neg {F : ℝ → ℝ} (hF : Continuous F) {p : ℝ} (hp : 0 < p) (hper : Periodic F p)
    {z s : ℝ} (hz : F z = 0) (hs : F s < 0) :
    ∃ l r, s ∈ Ioo l r ∧ F l = 0 ∧ F r = 0 ∧ r ≤ l + p ∧ ∀ x ∈ Ioo l r, F x < 0 := by
  set Z : Set ℝ := {x | F x = 0}
  have hZ : IsClosed Z := isClosed_eq hF continuous_const
  obtain ⟨y, hy, hyF⟩ := hper.exists_mem_Ico hp z s
  obtain ⟨w, hw, hwF⟩ := hper.exists_mem_Ioc hp z (s - p)
  rw [sub_add_cancel] at hw
  have hyZ : y ∈ Z ∩ Ici s := ⟨hyF.symm.trans hz, hy.1⟩
  have hwZ : w ∈ Z ∩ Iic s := ⟨hwF.symm.trans hz, hw.2⟩
  have hbr : BddBelow (Z ∩ Ici s) := ⟨s, fun _ h => h.2⟩
  have hbl : BddAbove (Z ∩ Iic s) := ⟨s, fun _ h => h.2⟩
  have hr := (hZ.inter isClosed_Ici).csInf_mem ⟨y, hyZ⟩ hbr
  have hl := (hZ.inter isClosed_Iic).csSup_mem ⟨w, hwZ⟩ hbl
  set l := sSup (Z ∩ Iic s)
  set r := sInf (Z ∩ Ici s)
  have hne : ∀ x ∈ Ioo l r, F x ≠ 0 := fun x hx h0 => by
    rcases le_total x s with h | h
    · exact hx.1.not_ge (le_csSup hbl ⟨h0, h⟩)
    · exact hx.2.not_ge (csInf_le hbr ⟨h0, h⟩)
  have hsr : s ∈ Ioo l r := ⟨hl.2.lt_of_ne fun h => hs.ne (h ▸ hl.1),
    hr.2.lt_of_ne fun h => hs.ne (h ▸ hr.1)⟩
  refine ⟨l, r, hsr, hl.1, hr.1, csInf_le hbr ⟨(hper l).trans hl.1, ?_⟩, fun x hx => ?_⟩
  · have := le_csSup hbl hwZ
    rw [mem_Ici]
    linarith [hw.1]
  · by_contra! h0
    obtain ⟨v, hv, hv0⟩ := intermediate_value_uIcc (a := s) (b := x) hF.continuousOn
      (Icc_subset_uIcc ⟨hs.le, h0⟩)
    exact hne v ((ordConnected_Ioo.uIcc_subset hsr hx) hv) hv0

/-- **Lower circles that meet the upper arcs once.**  The lower circles other than the last one
are replaced by smooth ones. -/
theorem exists_upperBands_of_radialBands (h : SurfaceCollar oM T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {A : M → Circle}
    (hA : Continuous fun x => A (level C x))
    (hAT : ∀ a s : ℝ, A (T 0 (a, (Circle.exp s : ℂ))) = Circle.exp s)
    (hAφ : ∀ i q, A (φ i q) = Circle.exp (-Real.arctan (q 0))) {a₀ δ θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (π / 2) π) {α : Fin (d + 1) → Circle → S} {B : Fin (d + 1) → ℝ × ℝ → S}
    {c : Circle → S} {σ : ℝ × ℝ → ℝ} (R : IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B c δ σ)
    (hαD : Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (α (Fin.last d))))
    (hZ : ∀ x, x ∈ range (α (Fin.last d)) ↔ A (level C (Φ x)) = 1)
    {l : Fin d → Circle → M} (hl : ∀ i, IsEmbedding (l i))
    (hld : Pairwise fun i j => Disjoint (range (l i)) (range (l j)))
    (hls : ∀ i, range (l i) ⊆ frontier (tunnelBody T φ)) (hlA : ∀ i u, A (l i u) ≠ 1)
    (hlD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) (range (l i)))
    (hlφ : ∀ i j (q : EuclideanSpace ℝ (Fin 3)), 0 < q 0 → |q 2| ≤ 1 →
      q 0 ^ 2 + q 1 ^ 2 = sideSq (q 2) → (φ j q ∈ range (l i) ↔ i = j ∧ q 1 = 0))
    (hlT : ∀ i, ∀ s ∈ Ico θ₀ (2 * π), T 0 (a₀, (Circle.exp s : ℂ)) ∉ range (l i)) :
    ∃ (α' : Fin (d + 1) → Circle → S) (B' : Fin (d + 1) → ℝ × ℝ → S) (δ' : ℝ) (σ' : ℝ × ℝ → ℝ),
      IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α' B' c δ' σ' ∧
      IsPreconnected (⋃ i, range (α' i))ᶜ ∧
      (∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α' i))) ∧
      (∀ x, x ∈ range (α' (Fin.last d)) ↔ A (level C (Φ x)) = 1) ∧
      (∀ (i j : Fin d) (x : S) (u : Circle), 0 < (u : ℂ).re →
        level C (Φ x) = φ j (sidePoint 0 u) → (x ∈ range (α' i.castSucc) ↔ i = j ∧ u = 1)) ∧
      ∀ i, ∀ s ∈ Ico θ₀ (2 * π), B' (Fin.last d) (s, 0) ∉ range (α' i) := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  set ι : S → M := level C ∘ Φ with hιd
  have hι : IsEmbedding ι :=
    ((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous).isClosedEmbedding
      (fun x y e => Φ.injective (congrArg Prod.fst (h.injective e))) |>.isEmbedding
  have hιr : range ι = frontier (tunnelBody T φ) := by
    rw [hιd, (show Surjective (Φ : S → X) from Φ.surjective).range_comp, h.range_level]
  have hAι : Continuous fun x => A (ι x) := hA.comp Φ.continuous
  have hαs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i) :=
    (R.isRadial_lower (Fin.last d)).isSmoothEmbedding
  have hBs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (B j) 0) := fun j =>
    (R.isBand j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  have hcl : ∀ {a : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a →
      IsClosed (range a) := fun ha => (isCompact_range ha.contMDiff.continuous).isClosed
  -- the given circles on the surface
  choose k hk using fun i u => (hιr.symm ▸ hls i (mem_range_self u) : l i u ∈ range ι)
  have hkc : ∀ i, ι ∘ k i = l i := fun i => funext (hk i)
  have hke : ∀ i, IsEmbedding (k i) := fun i => hι.of_comp_iff.1 (hkc i ▸ hl i)
  have hkr : ∀ i x, x ∈ range (k i) ↔ ι x ∈ range (l i) := fun i x => by
    rw [← hkc, range_comp, hι.injective.mem_set_image]
  have hkA : ∀ i x, x ∈ range (k i) → A (ι x) ≠ 1 := fun i x hx => by
    obtain ⟨u, hu⟩ := (hkr i x).1 hx
    exact hu ▸ hlA i u
  -- the upper circles
  have hcore : ∀ (j : Fin d) x, x ∈ range (graphCircle (B j.castSucc) 0) ↔
      ∃ u, ι x = φ j (sidePoint 0 u) := fun j x => by
    rw [← hι.injective.mem_set_image, R.level_core]
    simp [upperCircle, eq_comm]
  have hmer : ∀ s, ι (B (Fin.last d) (s, 0)) = T 0 (a₀, (Circle.exp s : ℂ)) := fun s => by
    rw [R.level_band (s, 0) (by simp), R.angle_zero, mul_zero, sub_zero]
  have hside : ∀ {j x u}, ι x = φ j (sidePoint 0 u) →
      A (ι x) = Circle.exp (-Real.arctan (√(sideSq 0) * (u : ℂ).re)) := fun {j x u} e => by
    rw [e, hAφ]
    rfl
  have htor : ∀ {j x u}, ι x = φ j (sidePoint 0 u) → ι x ∉ T.boundaryTorus 0 := fun {j x u} e =>
    e ▸ sideCircle_notMem_boundaryTorus hφ j (by simp) u
  have hρ : 0 < √(sideSq 0) := Real.sqrt_pos.2 (sideSq_pos (by simp))
  have htop : ∀ {i j x} {u : Circle}, 0 < (u : ℂ).re → ι x = φ j (sidePoint 0 u) →
      (x ∈ range (k i) ↔ i = j ∧ u = 1) := fun {i j x u} hu e => by
    rw [hkr, e, hlφ i j _ (mul_pos hρ hu) (by simp [Surgery.sidePoint]) (sidePoint_sq 0 u)]
    refine and_congr_right fun _ => ⟨fun h0 => eq_one_of_re_pos hu ?_, fun h0 => ?_⟩
    · exact (mul_eq_zero.1 h0).resolve_left hρ.ne'
    · simp [h0, Surgery.sidePoint]
  have hpos : ∀ {j x} {u : Circle}, ι x = φ j (sidePoint 0 u) → ((A (ι x) : Circle) : ℂ).im ≤ 0 →
      A (ι x) ≠ 1 → 0 < (u : ℂ).re := fun {j x u} e h0 h1 => by
    rw [hside e, im_exp_neg_arctan, neg_nonpos] at h0
    rw [hside e] at h1
    by_contra! hu
    have ht : √(sideSq 0) * (u : ℂ).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ.le hu
    rcases ht.eq_or_lt with h2 | h2
    · exact h1 (by rw [h2, Real.arctan_zero, neg_zero, Circle.exp_zero])
    · exact h0.not_gt (div_neg_of_neg_of_pos h2 (by positivity))
  -- the set that is kept
  choose N hN hNι using fun i => exists_sideBand h hφ Φ i
  have hN0 : ∀ i, ι (N i 0) = φ i (sidePoint 0 1) := fun i => by
    simpa using show ι (N i 0) = _ from hNι i 0 (by simp)
  set P : Set S := {x | ((A (ι x) : Circle) : ℂ).im ≤ 0} ∩
    (⋃ j : Fin d, range (graphCircle (B j.castSucc) 0)) ∪ range (α (Fin.last d)) ∪
      B (Fin.last d) '' (Icc θ₀ (2 * π) ×ˢ {0}) with hP
  have hPk : ∀ i x, x ∈ P → x ∈ range (k i) → x = N i 0 := by
    rintro i x ((⟨h0, hx⟩ | hx) | ⟨⟨s, _⟩, ⟨hs, rfl⟩, rfl⟩) hxk
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      obtain ⟨u, hu⟩ := (hcore j x).1 hj
      have hre := hpos hu h0 (hkA i x hxk)
      obtain ⟨rfl, rfl⟩ := (htop hre hu).1 hxk
      exact hι.injective (hu.trans (hN0 i).symm)
    · exact absurd ((hZ x).1 hx) (hkA i x hxk)
    · rcases hs.2.eq_or_lt with rfl | hlt
      · refine absurd ?_ (hkA i _ hxk)
        rw [hmer, hAT, Circle.exp_two_pi]
      · exact absurd (hmer s ▸ (hkr i _).1 hxk) (hlT i s ⟨hs.1, hlt⟩)
  have hPc : IsClosed P := by
    refine ((((isClosed_le (f := fun x => ((A (ι x) : Circle) : ℂ).im)
      (Complex.continuous_im.comp (continuous_subtype_val.comp hAι)) continuous_const).inter
        (isClosed_iUnion_of_finite fun j => hcl (hBs _))).union (hcl (hαs _))).union ?_)
    exact ((isCompact_Icc.prod isCompact_singleton).image
      (R.isBand _).contMDiff.continuous).isClosed
  have hN2 : ∀ᶠ p : ℝ × ℝ in 𝓝 0, |p.2| < 1 :=
    (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const (by simp)
  have hNk : ∀ i, ∀ᶠ p : ℝ × ℝ in 𝓝 0, N i p ∈ (⋃ j, range (k j)) ↔ p.1 = 0 := fun i => by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 0, |p.1| < π / 2 :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
        (by simp [Real.pi_pos])
    filter_upwards [h1, hN2] with p hp1 hp2
    have hs : |p.2 / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
    have hρ' : 0 < √(sideSq (p.2 / 2)) := Real.sqrt_pos.2 (sideSq_pos hs)
    have e : ι (N i p) = φ i (Surgery.sidePoint (p.2 / 2) (Circle.exp p.1)) := hNι i p hp2
    have hm : ∀ j, N i p ∈ range (k j) ↔ j = i ∧ p.1 = 0 := fun j => by
      rw [hkr, e, hlφ j i _ (by
        simpa [Surgery.sidePoint] using mul_pos hρ' (Real.cos_pos_of_mem_Ioo (abs_lt.1 hp1)))
        (by rwa [sidePoint_two]) (by rw [sidePoint_sq, sidePoint_two])]
      refine and_congr_right fun _ => ⟨fun h0 => ?_, fun h0 => by simp [h0, Surgery.sidePoint]⟩
      obtain ⟨h2, h3⟩ := abs_lt.1 hp1
      refine (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1
        ((mul_eq_zero.1 ?_).resolve_left hρ'.ne')
      rw [← im_coe_exp]
      exact h0
    rw [mem_iUnion]
    exact ⟨fun ⟨j, hj⟩ => ((hm j).1 hj).2, fun h0 => ⟨i, (hm i).2 ⟨rfl, h0⟩⟩⟩
  -- the upper circles and the parallel
  set b : Fin (d + 2) → Circle → S :=
    Fin.cons (α := fun _ => Circle → S) c fun j => graphCircle (B j) 0 with hb
  have hbN : ∀ i j, N i 0 ∈ range (b j) →
      ∀ᶠ p : ℝ × ℝ in 𝓝 0, N i p ∈ range (b j) → p.2 = 0 := by
    intro i j hm
    induction j using Fin.cases with
    | zero =>
      obtain ⟨u, hu⟩ := hm
      refine absurd ?_ (htor (hN0 i))
      obtain ⟨a, ha⟩ := R.level_long.le (mem_range_self (f := fun u => ι (c u)) u)
      rw [← hu]
      exact (ha : _ = ι (c u)) ▸ T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        refine absurd ?_ (htor (hN0 i))
        obtain ⟨u, hu⟩ := hm
        obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (R.isBand (Fin.last d)) u
        rw [← hu]
        exact (hs.symm ▸ hmer s : ι (graphCircle (B (Fin.last d)) 0 u) = _) ▸
          T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩
      | cast j =>
        filter_upwards [hN2] with p hp hm
        obtain ⟨u, hu⟩ := (hcore j _).1 hm
        have e := (show ι (N i p) = _ from hNι i p hp).symm.trans hu
        obtain rfl : i = j := by
          by_contra hne
          exact disjoint_left.1 (hφ.2.1 hne) ⟨_, e⟩ (mem_range_self _)
        have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) ((hφ.1 i).2 e)
        simp only [sidePoint_two] at e2
        linarith
  -- the smooth circles
  obtain ⟨e, k', he, he0, heP, hk's, hk'r, hk'b⟩ := exists_transverse_circles_rel hke
    (fun i j hij => disjoint_left.2 fun x hi hj =>
      disjoint_left.1 (hld hij) ((hkr i x).1 hi) ((hkr j x).1 hj)) (b := b)
    (fun j => by
      induction j using Fin.cases with
      | zero => exact R.isSmoothEmbedding_long
      | succ j => exact hBs j) hPc hN (fun i x hx => hPk i x hx.1 hx.2) hNk hbN
  have hPm : ∀ i x, x ∈ P → (x ∈ range (k' i) ↔ x ∈ range (k i)) := fun i x hx => by
    rw [hk'r]
    refine ⟨?_, fun h => ⟨x, h, heP 1 x hx⟩⟩
    rintro ⟨y, hy, hyx⟩
    rwa [(e 1).injective (hyx.trans (heP 1 x hx).symm)] at hy
  set α' : Fin (d + 1) → Circle → S := Fin.snoc (α := fun _ => Circle → S) k' (α (Fin.last d))
    with hα'
  have hα'l : α' (Fin.last d) = α (Fin.last d) := by simp [hα']
  have hα'c : ∀ i : Fin d, α' i.castSucc = k' i := fun i => by simp [hα']
  have hlP : range (α (Fin.last d)) ⊆ P := fun x hx => Or.inl (Or.inr hx)
  have hα's : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α' i) := fun i => by
    induction i using Fin.lastCases with
    | last => rw [hα'l]; exact hαs _
    | cast i => rw [hα'c]; exact hk's i
  have hk'l : ∀ i, Disjoint (range (k' i)) (range (α (Fin.last d))) := fun i =>
    disjoint_left.2 fun x hx hx' => hkA i x ((hPm i x (hlP hx')).1 hx) ((hZ x).1 hx')
  have hα'd : Pairwise fun i j => Disjoint (range (α' i)) (range (α' j)) := fun i j hij => by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa only [hα'l, hα'c] using (hk'l j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa only [hα'l, hα'c] using hk'l i
      | cast j =>
        rw [hα'c, hα'c, hk'r, hk'r, disjoint_image_iff (e 1).injective]
        exact disjoint_left.2 fun x hi hj => disjoint_left.1 (hld fun e => hij (congrArg _ e))
          ((hkr i x).1 hi) ((hkr j x).1 hj)
  have hα'x : CurveFamily.Crosses α' fun j => graphCircle (B j) 0 := fun i j u v huv => by
    induction i using Fin.lastCases with
    | last =>
      rw [hα'l] at huv ⊢
      exact R.crosses_core _ j u v huv
    | cast i =>
      rw [hα'c] at huv ⊢
      exact hk'b i j.succ u v huv
  have hα'long : ∀ i u v, α' i u = c v →
      (conj (velocity (α' i) u) * velocity c v).im ≠ 0 := fun i u v huv => by
    induction i using Fin.lastCases with
    | last =>
      rw [hα'l] at huv ⊢
      exact R.crosses_long _ u v huv
    | cast i =>
      rw [hα'c] at huv ⊢
      exact hk'b i 0 u v huv
  -- the bands
  have hfin : ∀ j, ((⋃ i, range (α' i)) ∩ range (graphCircle (B j) 0)).Finite := fun j => by
    refine (finite_iUnion fun i => (FloerAnalysis.finite_crossings
      (isCurveFamily_of_isSmoothEmbedding hα's hα'd) (isCurveFamily_of_isSmoothEmbedding hBs ?_)
        hα'x i j).image fun z => α' i z.1).subset ?_
    · intro i i' hi
      refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (R.isBand i) u
      obtain ⟨r', -, hr'⟩ := exists_graphCircle_zero_eq (R.isBand i') v
      exact hi (R.band_disjoint i i' (r, 0) (r', 0) (by simp) (by simp)
        (hr.symm.trans (hv.symm.trans hr')))
    · rintro x ⟨hx, v, hv⟩
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, (u, v), hu.trans hv.symm, hu⟩
  choose ph hph using fun j => exists_shift_notMem (R.isBand j) (hfin j)
  obtain ⟨B', δ', σ', R', hB'⟩ := exists_radialBands_of_crosses R
    (ψ := fun j => if j = Fin.last d then 0 else ph j) (by simp) hα's hα'd hα'x hα'long
    fun j i m hm => by
      by_cases hj : j = Fin.last d
      · subst hj
        rw [if_pos rfl, if_pos rfl, add_zero] at hm
        induction i using Fin.lastCases with
        | last =>
          rw [hα'l] at hm
          exact R.zero_notMem (Fin.last d) (Fin.last d) m (by simpa using hm)
        | cast i =>
          rw [hα'c] at hm
          obtain ⟨o, ho⟩ := exists_halfTurn_eq (R.isBand (Fin.last d)) θ₀ m
          rw [ho] at hm
          have hs : θ₀ + (if o then π else 0) ∈ Icc θ₀ (2 * π) := by
            cases o <;> constructor <;> simp <;> linarith [hθ₀.2, Real.pi_pos]
          have hP' : B (Fin.last d) (θ₀ + (if o then π else 0), 0) ∈ P :=
            Or.inr ⟨(_, 0), ⟨hs, rfl⟩, rfl⟩
          refine htor (hN0 i) ?_
          rw [← hPk i _ hP' ((hPm i _ hP').1 hm), hmer]
          exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩
      · rw [if_neg hj, if_neg hj, zero_add, add_comm] at hm
        exact hph j m (mem_iUnion.2 ⟨i, hm⟩)
  have hB'l : ∀ s, B' (Fin.last d) (s, 0) = B (Fin.last d) (s, 0) := fun s => by simp [hB']
  have hlast : ∀ x, x ∈ range (α' (Fin.last d)) ↔ A (ι x) = 1 := fun x => hα'l ▸ hZ x
  have htop' : ∀ (i j : Fin d) (x : S) (u : Circle), 0 < (u : ℂ).re →
      ι x = φ j (sidePoint 0 u) → (x ∈ range (α' i.castSucc) ↔ i = j ∧ u = 1) := by
    intro i j x u hu hx
    have hxP : x ∈ P := by
      refine Or.inl (Or.inl ⟨?_, mem_iUnion.2 ⟨j, (hcore j x).2 ⟨u, hx⟩⟩⟩)
      rw [mem_ofPred_eq, hside hx, im_exp_neg_arctan, neg_nonpos]
      positivity
    rw [hα'c, hPm i x hxP, htop hu hx]
  refine ⟨α', B', δ', σ', R', ?_, fun i => ?_, hlast, htop', fun i s hs hm => ?_⟩
  · -- the complement
    set g : S → ℝ := fun x => ((A (ι x) : Circle) : ℂ).im
    have hg : Continuous g := Complex.continuous_im.comp (continuous_subtype_val.comp hAι)
    have hgμ : ∀ x, g (B' (Fin.last d) (x, 0)) = Real.sin x := fun x => by
      simp only [g]
      rw [hB'l, hmer, hAT, im_coe_exp]
    have hcore' : ∀ (j : Fin d) x, x ∈ range (graphCircle (B' j.castSucc) 0) ↔
        ∃ u, ι x = φ j (sidePoint 0 u) := fun j x => by
      rw [← hι.injective.mem_set_image, R'.level_core]
      simp [upperCircle, eq_comm]
    have harc : ∀ i : Fin (d + 1), ∃ s lo hi : ℝ, (i = Fin.last d → s = 0) ∧ (i ≠ Fin.last d →
        s ∈ Ioo lo hi ∧ B' i (lo, 0) ∈ range (α' (Fin.last d)) ∧
          B' i (hi, 0) ∈ range (α' (Fin.last d)) ∧ (∀ x ∈ Ioo lo hi, g (B' i (x, 0)) < 0) ∧
            ∀ x ∈ Ioo lo hi, ∀ t : ℝ, |t| < 1 → ∀ j,
              (B' i (x, t) ∈ range (α' j) ↔ j = i ∧ x = s)) := fun i => by
      induction i using Fin.lastCases with
      | last => exact ⟨0, 0, 0, fun _ => rfl, fun h => absurd rfl h⟩
      | cast i =>
        have hcir : ∀ x, ∃ u, ι (B' i.castSucc (x, 0)) = φ i (sidePoint 0 u) := fun x =>
          (hcore' i _).1 ⟨Circle.exp x, graphCircle_zero_exp (R'.isBand _) x⟩
        have hex : ∀ (p : S) (u : Circle), ι p = φ i (sidePoint 0 u) →
            ∃ x, B' i.castSucc (x, 0) = p := fun p u hp => by
          obtain ⟨v, hv⟩ := (hcore' i p).2 ⟨u, hp⟩
          obtain ⟨x, -, hx⟩ := exists_graphCircle_zero_eq (R'.isBand i.castSucc) v
          exact ⟨x, hx.symm.trans hv⟩
        obtain ⟨s, hs⟩ := hex _ 1 (hN0 i)
        obtain ⟨p, hp⟩ := hιr.superset (sideCircle_mem_frontier hφ i (z := 0) (by simp)
          (Circle.exp (π / 2)))
        obtain ⟨z, hz⟩ := hex p _ hp
        have hs1 : g (B' i.castSucc (s, 0)) < 0 := by
          simp only [g]
          rw [hs, hside (hN0 i), im_exp_neg_arctan, neg_lt_zero]
          simpa using div_pos hρ (by positivity)
        have hz0 : g (B' i.castSucc (z, 0)) = 0 := by
          simp only [g]
          rw [hz, hside hp, im_exp_neg_arctan]
          simp
        obtain ⟨lo, hi, hslh, hlo, hhi, hlh, hneg⟩ := exists_Ioo_neg
          (hg.comp ((R'.isBand i.castSucc).contMDiff.continuous.comp (Continuous.prodMk_left 0)))
          Real.two_pi_pos (fun x => congrArg g ((R'.isBand i.castSucc).periodic x 0)) hz0 hs1
        have hend : ∀ x, g (B' i.castSucc (x, 0)) = 0 →
            B' i.castSucc (x, 0) ∈ range (α' (Fin.last d)) := fun x hx => by
          obtain ⟨u, hu⟩ := hcir x
          simp only [g] at hx
          rw [hside hu, im_exp_neg_arctan, neg_eq_zero, div_eq_zero_iff] at hx
          rw [hlast, hside hu, hx.resolve_right (by positivity)]
          simp
        refine ⟨s, lo, hi, fun h => absurd h (Fin.castSucc_ne_last i), fun _ => ⟨hslh, hend _ hlo,
          hend _ hhi, hneg, fun x hx t ht j => ?_⟩⟩
        rw [(R'.isRadial_lower _).mem_iff j (x, t) ht, mem_ofPred_eq]
        obtain ⟨u, hu⟩ := hcir x
        have hA1 : A (ι (B' i.castSucc (x, 0))) ≠ 1 := fun h1 => (hneg x hx).ne (by simp [g, h1])
        have hre := hpos hu (hneg x hx).le hA1
        induction j using Fin.lastCases with
        | last =>
          exact ⟨fun h1 => absurd ((hlast _).1 h1) hA1,
            fun h1 => absurd h1.1.symm (Fin.castSucc_ne_last i)⟩
        | cast j =>
          rw [htop' j i _ u hre hu, Fin.castSucc_inj]
          refine and_congr_right fun _ => ⟨?_, ?_⟩
          · rintro rfl
            have h1 := hι.injective (hu.trans (hN0 i).symm)
            exact congrArg Prod.fst ((R'.isBand i.castSucc).eq_of_abs_lt (p := (x, 0)) (q := (s, 0))
              (by simp) (by simp) (h1.trans hs.symm) (abs_lt.2
                ⟨by simp only; linarith [hx.1, hslh.2], by simp only; linarith [hx.2, hslh.1]⟩))
          · rintro rfl
            rw [hs, hN0] at hu
            exact (sidePoint_injective (by simp) ((hφ.1 i).2 hu)).2.symm
    choose s lo hi hs0 harc using harc
    refine isPreconnected_compl_of_crossed hα's hα'd (i₀ := Fin.last d) hg ?_ R'.isBand (s := s)
      (l := lo) (r := hi) (fun x t ht => ?_) ?_ ?_ (fun i hi => (harc i hi).1)
      (fun i hi => (harc i hi).2.1) (fun i hi => (harc i hi).2.2.1)
      (fun i hi => (harc i hi).2.2.2.1) fun i hi => (harc i hi).2.2.2.2
    · have ho : IsOpen {x | 0 < ((A (ι x) : Circle) : ℂ).re} :=
        isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp hAι))
      filter_upwards [ho.mem_nhdsSet.2 fun x hx => by
        rw [mem_ofPred_eq, (hlast x).1 hx]
        simp] with x hx
      rw [hlast]
      exact ⟨eq_one_of_re_pos hx, fun h0 => by simp [g, h0]⟩
    · rw [hs0 _ rfl, (R'.isRadial_lower _).mem_iff _ (x, t) ht, mem_ofPred_eq, hlast, hB'l, hmer,
        hAT, Circle.exp_eq_one]
      simp
    · rw [hs0 _ rfl]
      have h1 : ∀ᶠ x : ℝ in 𝓝[<] 0, g (B' (Fin.last d) (x, 0)) < 0 := by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 Real.pi_pos)] with x hx
        rw [hgμ]
        exact Real.sin_neg_of_neg_of_neg_pi_lt hx.2 hx.1
      exact h1.frequently.filter_mono nhdsWithin_le_nhds
    · rw [hs0 _ rfl]
      have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < g (B' (Fin.last d) (x, 0)) := by
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
        rw [hgμ]
        exact Real.sin_pos_of_mem_Ioo hx
      exact h1.frequently.filter_mono nhdsWithin_le_nhds
  · induction i using Fin.lastCases with
    | last => rw [hα'l]; exact hαD
    | cast i =>
      have h2 : Bridge.BoundsSingularDisc (tunnelExterior T φ) (ι '' range (k i)) := by
        rw [← range_comp, hkc]
        exact hlD i
      rw [hα'c, hk'r]
      have h3 := h2.of_homotopy hι (fun x => (h.mem_exterior_iff (Φ x) 0).2 le_rfl)
        (Φ := fun t => e (projIcc 0 1 zero_le_one t))
        (he.comp (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk
          continuous_snd))
        (fun x => by simp only [projIcc_left]; exact he0 x) (by
          simp only [projIcc_right]
          exact (e 1).isEmbedding) (hke i) rfl
      simp only [projIcc_right] at h3
      exact h3
  · rw [hB'l] at hm
    induction i using Fin.lastCases with
    | last =>
      have h1 := (hlast _).1 hm
      rw [hmer, hAT] at h1
      obtain ⟨m, rfl⟩ := Circle.exp_eq_one.1 h1
      have h2 : (0 : ℝ) < m := by nlinarith [hs.1, hθ₀.1, Real.pi_pos]
      have h3 : (m : ℝ) < 1 := by nlinarith [hs.2, Real.pi_pos]
      norm_cast at h2 h3
      omega
    | cast i =>
      rw [hα'c] at hm
      have hxP : B (Fin.last d) (s, 0) ∈ P := Or.inr ⟨(s, 0), ⟨⟨hs.1, hs.2.le⟩, rfl⟩, rfl⟩
      exact hlT i s hs (hmer s ▸ (hkr i _).1 ((hPm i _ hxP).1 hm))

section Page

variable {θ : M → ℂ} {H : ℝ → M ≃ₜ M} {G : Fin d → ℝ × ℝ → M} {Q : ℂ → M}
  {a : Fin d × Bool → ℝ → ℂ} {c : M × ℝ → M} {δ₀ δ₁ δ₂ : ℂ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The lower circles miss the meridian from an angle before the half turn up to the page. -/
theorem exists_free_meridian (h : IsPageTunnels θ H T G) {a₀ : ℝ}
    (ha₀ : T 0 (a₀, -1) ∉ ⋃ i, pageTunnel H G i '' closedFeet) {l : Fin d → Circle → M}
    (hl : ∀ i, Continuous (l i))
    (hlT : ∀ i t, ∀ u ∈ Ioc (0 : ℝ) π, T 0 (t, -(Circle.exp u : ℂ)) ∈ range (l i) →
      ∃ r : ℝ, |r| = 1 ∧ T 0 (t, -1) = G i (0, r)) :
    ∃ θ₀ ∈ Ioo (π / 2) π, ∀ i, ∀ s ∈ Ico θ₀ (2 * π),
      backTube T 0 (a₀, (Circle.exp s : ℂ)) ∉ range (l i) := by
  have h1 : ∀ i, ∀ s ∈ Ico π (2 * π), backTube T 0 (a₀, (Circle.exp s : ℂ)) ∉ range (l i) := by
    intro i s hs hm
    have e : conj (Circle.exp s : ℂ) = (Circle.exp (2 * π - s) : ℂ) := by
      rw [Circle.exp_sub, Circle.exp_two_pi, one_div, Circle.coe_inv_eq_conj]
    rw [backTube_apply, e] at hm
    obtain ⟨r, hr, he⟩ := hlT i a₀ _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ hm
    refine ha₀ (mem_iUnion.2 ⟨i, WithLp.toLp 2 ![0, 0, r], ⟨by simpa using hr, by simp⟩, ?_⟩)
    rw [he]
    exact h.pageTunnel_flat i (0, r)
  set U : Set ℝ := {s | ∀ i, backTube T 0 (a₀, (Circle.exp s : ℂ)) ∉ range (l i)}
  have hU : IsOpen U := by
    rw [show U = ⋂ i, (fun s => backTube T 0 (a₀, (Circle.exp s : ℂ))) ⁻¹' (range (l i))ᶜ by
      ext s
      simp [U]]
    exact isOpen_iInter_of_finite fun i => (isCompact_range (hl i)).isClosed.isOpen_compl.preimage
      (((backTube T).continuous 0).comp (by fun_prop))
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU π fun i =>
    h1 i π ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hπ := Real.pi_pos
  refine ⟨max (π - ε / 2) (3 * π / 4), ⟨lt_max_of_lt_right (by linarith),
    max_lt (by linarith) (by linarith)⟩, fun i s hs => ?_⟩
  rcases le_or_gt π s with h2 | h2
  · exact h1 i s ⟨h2, hs.2⟩
  · refine hεU ?_ i
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_left _ _).trans hs.1], by linarith⟩

omit [ConnectedSpace S] in
/-- **The upper bands of a page with tunnels.** -/
theorem exists_upperBands (h : IsPageTunnels θ H T G) (hD : IsPageDiscs θ H T G Q a c δ₀ δ₁ δ₂)
    (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ (⋃ j, range (K j))ᶜ)
    (ho : (backTube T).PreservesOrientation oM)
    (hC : SurfaceCollar oM (backTube T) (pageTunnel H G) oX C)
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hΦ : oS.Preserves oX Φ) :
    ∃ (a₀ θ₀ : ℝ) (α : Fin (d + 1) → Circle → S) (B : Fin (d + 1) → ℝ × ℝ → S) (c : Circle → S)
      (δ : ℝ) (σ : ℝ × ℝ → ℝ),
      IsUpperBands θ (backTube T) (pageTunnel H G) (level C ∘ Φ) a₀ θ₀ α B c δ σ := by
  have : Nonempty M := ⟨T 0 (0, 0)⟩
  obtain ⟨hH, a', hemb, hdis, hsub, hlast, hoff, hconn, hdisc⟩ :=
    hD.isSmoothHandlebody_and_exists_circles h oM
  obtain ⟨l, hl, hld, hls, hlθ, hlD, hlφ, hlT⟩ := exists_lowerCircles h hD
  obtain ⟨A, hAθ, hAs, hAT, hAφ⟩ := exists_backAngle h hθ
  obtain ⟨a₀, δ, hδ, hδ1, hfeet, -⟩ := h.exists_offset
  obtain ⟨θ₀, hθ₀, hfree⟩ := exists_free_meridian h (a₀ := a₀) (by
    simpa [scale_neg_one_apply] using hfeet a₀ 0 (by simp [hδ.le])) (fun i => (hl i).continuous) hlT
  have hbody : tunnelBody (backTube T) (pageTunnel H G) = tunnelBody T (pageTunnel H G) := by
    rw [tunnelBody, tunnelBody, closedTube_backTube]
  have hext : tunnelExterior (backTube T) (pageTunnel H G) = tunnelExterior T (pageTunnel H G) := by
    rw [tunnelExterior, tunnelExterior, hbody]
  have hφ : IsTunnelCharts (backTube T).closedTube (pageTunnel H G) :=
    (closedTube_backTube T).symm ▸ h.isTunnelCharts
  rw [← hext] at hH hdisc
  simp only [← hext] at hlD
  rw [← hbody] at hsub hlast hconn
  simp only [← hbody] at hls
  have hout : ∀ x ∈ frontier (tunnelBody (backTube T) (pageTunnel H G)), x ∉ ⋃ j, range (K j) :=
    fun x hx => by
      rw [← tunnelExterior_inter_tunnelBody hφ] at hx
      exact tunnelExterior_subset_complement hx.1
  have hone : ∀ x ∈ frontier (tunnelBody (backTube T) (pageTunnel H G)), A x = 1 ↔ θ x = -1 :=
    fun x hx => by
      rw [← Circle.coe_eq_one, hAθ x (hout x hx), neg_eq_iff_eq_neg]
      exact ⟨fun e => by simpa using congrArg conj e, fun e => by simp [e]⟩
  have hfib : range (a' (Fin.last d)) =
      frontier (tunnelBody (backTube T) (pageTunnel H G)) ∩ {p | A p = 1} := by
    rw [hlast]
    ext x
    exact ⟨fun hx => ⟨hx.1, (hone x hx.1).2 hx.2⟩, fun hx => ⟨hx.1, (hone x hx.1).1 hx.2⟩⟩
  have hcX : ConnectedSpace X := (hC.isOfType ho hφ hH).connectedSpace
  have : ConnectedSpace S := Φ.symm.toHomeomorph.surjective.connectedSpace
    Φ.symm.toHomeomorph.continuous
  obtain ⟨α, B, c₀, δ', ξ, g, R, -, hαD, hg, hg1, -⟩ :=
    exists_radialBands_of_angle hC ho hφ hoS Φ hΦ hδ hδ1 (a₀ := a₀)
      (fun b s hb => by rw [backTube_exp]; exact hfeet b (-s) hb) (θ₀ := θ₀)
      ⟨by linarith [hθ₀.1, Real.pi_pos], hθ₀.2⟩ (A := A) hAs hAT (τ := fun x => -Real.arctan x)
      (by rw [deriv.fun_neg]; simp) (fun x hx => Real.arctan_eq_zero_iff.1 (neg_eq_zero.1 hx))
      (fun x => by
        rw [abs_neg]
        exact (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩).trans
          hθ₀.1) hAφ
      (a := a') hemb hsub hfib (fun i u e => hoff _ (Fin.castSucc_ne_last i) u
        ((hone _ (hsub _ (mem_range_self u))).1 e)) hdis hconn.isPreconnected hdisc
  have hgA : Continuous fun x => A (level C x) := by simpa only [← hg] using g.continuous
  have hιm : ∀ x, level C (Φ x) ∈ frontier (tunnelBody (backTube T) (pageTunnel H G)) := fun x =>
    hC.range_level ▸ mem_range_self (Φ x)
  -- the last circle is the zero of the angle
  have hZ : ∀ x, x ∈ range (α (Fin.last d)) ↔ A (level C (Φ x)) = 1 := by
    have : T2Space S := Φ.symm.toHomeomorph.t2Space
    have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
    have hι : IsEmbedding (level C ∘ Φ) := ((contMDiff_level hC.isLocalDiffeomorph).continuous.comp
      Φ.continuous).isClosedEmbedding (fun x y e =>
        Φ.injective (congrArg Prod.fst (hC.injective e))) |>.isEmbedding
    have hex : ∀ u, ∃ x, level C (Φ x) = a' (Fin.last d) u := fun u => by
      obtain ⟨y, hy⟩ := hC.range_level.superset (hsub (Fin.last d) (mem_range_self u))
      exact ⟨Φ.symm y, by rw [Φ.apply_symm_apply, hy]⟩
    choose k hk using hex
    have hke : IsEmbedding k := hι.of_comp_iff.1 ((funext hk : level C ∘ Φ ∘ k = _) ▸ hemb _)
    have hkr : ∀ x, A (level C (Φ x)) = 1 → x ∈ range k := fun x hx => by
      obtain ⟨u, hu⟩ := hfib.superset ⟨hιm x, hx⟩
      exact ⟨u, hι.injective ((hk u).trans hu)⟩
    have h1 : ∀ x, x ∈ range (α (Fin.last d)) → A (level C (Φ x)) = 1 := by
      rintro _ ⟨u, rfl⟩
      exact (hg _).symm.trans (hg1 u)
    have hαe := ((R.isRadial_lower (Fin.last d)).isSmoothEmbedding (Fin.last d)).isEmbedding
    have e := BordismPresentation.Markings.range_eq_of_subset hke.continuous hke.injective
      hαe.continuous hαe.injective fun x hx => hkr x (h1 x hx)
    exact fun x => ⟨h1 x, fun hx => e ▸ hkr x hx⟩
  obtain ⟨α', B', δ'', σ', R', hc', hD', hlast', htop', hmer'⟩ :=
    exists_upperBands_of_radialBands hC hφ Φ hgA hAT hAφ hθ₀ R (hαD _) hZ hl hld hls
      (fun i u e => hlθ i u ((hone _ (hls i (mem_range_self u))).1 e)) hlD hlφ hfree
  exact ⟨a₀, θ₀, α', B', c₀, δ'', σ', R', hθ₀, hc', hD', fun x =>
    (hlast' x).trans (hone _ (hιm x)), htop', hmer'⟩

end Page

end FurtherProofs.ContactClass

end
