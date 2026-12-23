/-
Functions on a page with prescribed germs and saddles only.
-/
import Canon.Bridge.Proofs.Export.Manifold.MorseSplitting
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.OnlySaddles

/-!
# Functions on a page with saddles only

On a closed surface let the page be the region where a smooth function `R` with regular value `0`
is positive, and let `C` be a closed part of the page with a smooth function `m` near it which is at
least `1` exactly on `C` and regular at the value `1`.  If every component of the rest of the page
comes to the edge of the page and to `C`, there is one smooth function which is `m` near `C`, is `R`
near the edge and beyond, and has between only values in the open unit interval and only saddles.

## Main results

* `FurtherProofs.ContactClass.exists_saddleFunction`: the function;
* `FurtherProofs.ContactClass.exists_saddleChart`: the real part of the square as the normal form
  of a saddle.
-/

noncomputable section

open Set Function Filter Canon HandleCalculus
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] {R m f : M → ℝ} {C U W : Set M}

/-- The two germs are joined by a smooth function with values in the unit interval between. -/
private theorem exists_start (hR : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ R) (hC : IsClosed C)
    (hRC : ∀ x ∈ C, 0 < R x) (hU : IsOpen U) (hCU : C ⊆ U)
    (hm : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ m U) (hmC : ∀ x ∈ U, x ∈ C ↔ 1 ≤ m x) :
    ∃ f : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ C, f =ᶠ[𝓝 x] m) ∧
      (∀ x, R x ≤ 0 → f =ᶠ[𝓝 x] R) ∧ ∀ x, 0 < R x → x ∉ C → f x ∈ Ioo 0 1 := by
  have hRc := hR.continuous
  have hV : IsOpen ((U ∩ m ⁻¹' Ioi 0) ∩ {x | 0 < R x}) :=
    (hm.continuousOn.isOpen_inter_preimage hU isOpen_Ioi).inter (isOpen_lt continuous_const hRc)
  obtain ⟨V, hVo, hCV, hVV⟩ := normal_exists_closure_subset hC hV fun x hx =>
    ⟨⟨hCU hx, one_pos.trans_le ((hmC x (hCU hx)).1 hx)⟩, hRC x hx⟩
  obtain ⟨a, ha1, ha0, ha⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 2) (n := ⊤) hC
    (hCV.trans hVo.interior_eq.superset)
  have hZ : IsOpen ({x | R x < 1} ∩ (closure V)ᶜ) :=
    (isOpen_lt hRc continuous_const).inter isClosed_closure.isOpen_compl
  obtain ⟨b, hb1, hb0, hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 2) (n := ⊤)
    (isClosed_le hRc continuous_const : IsClosed {x | R x ≤ 0}) (t := {x | R x < 1} ∩ (closure V)ᶜ)
    fun x hx => hZ.interior_eq.superset ⟨show R x < 1 from lt_of_le_of_lt hx one_pos,
      fun h => (show R x ≤ 0 from hx).not_gt (hVV h).2⟩
  have hbV : ∀ x ∈ V, b x = 0 := fun x hx => hb0 x fun h => h.2 (subset_closure hx)
  refine ⟨fun x => a x * (m x - 1 / 2) + (b x * (R x - 1 / 2) + 1 / 2), ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx hxC => ?_⟩
  · refine ContMDiff.add (contMDiff_of_tsupport fun x hx => ?_)
      ((b.contMDiff.mul (hR.sub contMDiff_const)).add contMDiff_const)
    have hxU : x ∈ U := by
      refine (hVV (closure_mono (fun y hy => ?_) hx)).1.1
      by_contra hyV
      exact hy (by simp [ha0 y hyV])
    exact a.contMDiff.contMDiffAt.mul ((hm.contMDiffAt (hU.mem_nhds hxU)).sub contMDiffAt_const)
  · filter_upwards [ha1.filter_mono (nhds_le_nhdsSet hx), hVo.mem_nhds (hCV hx)] with y hy hyV
    simp [hy, hbV y hyV]
  · filter_upwards [hb1.filter_mono (nhds_le_nhdsSet (s := {x | R x ≤ 0}) hx),
      isClosed_closure.isOpen_compl.mem_nhds
        (show x ∈ (closure V)ᶜ from fun h => hx.not_gt (hVV h).2)] with y hy hyV
    simp [hy, ha0 y fun h => hyV (subset_closure h)]
  · by_cases hxV : x ∈ V
    · have hxU := (hVV (subset_closure hxV)).1
      have h0 : 0 < m x := hxU.2
      have h1 : m x < 1 := not_le.1 fun h => hxC ((hmC x hxU.1).2 h)
      have := ha x
      simp only [hbV x hxV, mem_Ioo, mem_Icc] at this ⊢
      constructor <;> nlinarith
    · by_cases hxZ : x ∈ {x | R x < 1} ∩ (closure V)ᶜ
      · have h1 : R x < 1 := hxZ.1
        have := hb x
        simp only [ha0 x hxV, mem_Ioo, mem_Icc] at this ⊢
        constructor <;> nlinarith
      · simp only [ha0 x hxV, hb0 x hxZ, mem_Ioo]
        norm_num

omit [T2Space M] in
/-- A smooth function on an open region stays below a bound that holds at its critical points and
on the frontier. -/
private theorem lt_of_forall_isCriticalPoint {c : ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hW : IsOpen W) (hcr : ∀ x ∈ W, IsCriticalPoint (𝓡 2) f x → f x < c)
    (hend : ∀ x ∈ closure W, x ∉ W → f x ≤ c) : ∀ x ∈ W, f x < c := by
  have key : ∀ u ∈ W, IsMaxOn f (closure W) u → f u < c := fun u hu h =>
    hcr u hu (isCriticalPoint_of_isLocalExtr hf BoundarylessManifold.isInteriorPoint
      (.inr (h.isLocalMax (mem_of_superset (hW.mem_nhds hu) subset_closure))))
  intro x hx
  obtain ⟨u, hu, hmax⟩ := (isClosed_closure.isCompact (s := closure W)).exists_isMaxOn
    ⟨x, subset_closure hx⟩ hf.continuous.continuousOn
  have hxu : f x ≤ f u := hmax (subset_closure hx)
  by_cases huW : u ∈ W
  · exact hxu.trans_lt (key u huW hmax)
  · rcases (hxu.trans (hend u hu huW)).lt_or_eq with h | h
    · exact h
    · exact key x hx fun z hz => (hmax hz).trans ((hend u hu huW).trans h.ge)

/-- A smooth function with values in the unit interval on an open region and regular on its
frontier becomes, without a change near the frontier, a Morse function with Morse charts, distinct
critical values and such values on the region. -/
private theorem exists_morse (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (hW : IsOpen W)
    (hval : ∀ x ∈ W, f x ∈ Ioo 0 1) (hreg : ∀ x ∈ closure W, x ∉ W → ¬IsCriticalPoint (𝓡 2) f x)
    (hend : ∀ x ∈ closure W, x ∉ W → f x = 0 ∨ f x = 1) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 2) g ∧ (∀ x ∈ closure W, x ∉ W → g =ᶠ[𝓝 x] f) ∧
      (∀ x ∈ W, g x ∈ Ioo 0 1) ∧ InjOn g {x | IsCriticalPoint (𝓡 2) g x} ∧
      ∀ p, IsCriticalPoint (𝓡 2) g p → ∃ i, HasMorseIndex 2 g p i := by
  have hcr : IsClosed {x | IsCriticalPoint (𝓡 2) f x} :=
    Manifold.isClosed_setOf_isCriticalPoint (hf.of_le (by simp))
  -- nothing is changed on a neighbourhood of the frontier
  obtain ⟨N₂, hN₂, hFN₂, hcr₂⟩ := normal_exists_closure_subset
    (isClosed_closure.inter hW.isClosed_compl : IsClosed (closure W ∩ Wᶜ)) hcr.isOpen_compl
    fun x hx => hreg x hx.1 hx.2
  obtain ⟨N₁, hN₁, hFN₁, hN₁₂⟩ := normal_exists_closure_subset
    (isClosed_closure.inter hW.isClosed_compl) hN₂ hFN₂
  obtain ⟨N, hN, hFN, hNN₁⟩ := normal_exists_closure_subset
    (isClosed_closure.inter hW.isClosed_compl) hN₁ hFN₁
  have hK : IsCompact (closure W \ N) := isClosed_closure.isCompact.diff hN
  have hKW : closure W \ N ⊆ W := fun x hx => not_not.1 fun h => hx.2 (hFN ⟨hx.1, h⟩)
  obtain ⟨η, hη, hηK⟩ : ∃ η > 0, ∀ x ∈ closure W \ N, 2 * η ≤ f x ∧ f x ≤ 1 - 2 * η := by
    rcases (closure W \ N).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by simp [he] at hx⟩
    obtain ⟨l, hl, hmin⟩ := hK.exists_isMinOn hne hf.continuous.continuousOn
    obtain ⟨u, hu, hmax⟩ := hK.exists_isMaxOn hne hf.continuous.continuousOn
    have h0 := (hval l (hKW hl)).1
    have h1 := (hval u (hKW hu)).2
    refine ⟨min (f l) (1 - f u) / 2, half_pos (lt_min h0 (by linarith)), fun x hx => ?_⟩
    have h2 : f l ≤ f x := hmin hx
    have h3 : f x ≤ f u := hmax hx
    constructor <;> linarith [min_le_left (f l) (1 - f u), min_le_right (f l) (1 - f u)]
  obtain ⟨f₁, hf₁, hf₁N, hf₁η, hnd₁⟩ := BordismPresentation.exists_contMDiff_forall_nondegenerate hf
    (Z₀ := closure N₂) (C := N₂ᶜ) (S := closure N₁) isClosed_closure.isCompact
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x hx hc => absurd hc (hcr₂ hx))
    hN₂.isClosed_compl.isCompact (fun _ _ => BoundarylessManifold.isInteriorPoint) isClosed_closure
    (disjoint_left.2 fun x hx hx' => hx (hN₁₂ hx')) hη
  have hnd₁' : ∀ x, Manifold.IsCriticalPoint (𝓡 2) f₁ x →
      Manifold.IsNondegenerateCriticalPointB (𝓡 2) f₁ x := fun x =>
    hnd₁ x ((em (x ∈ N₂)).imp (fun h => subset_closure h) id)
  have hreg₁ : ∀ x ∈ N₁, ¬Manifold.IsCriticalPoint (𝓡 2) f₁ x := fun x hx h => by
    have he : f₁ =ᶠ[𝓝 x] f := by
      filter_upwards [hN₁.mem_nhds hx] with y hy using hf₁N y (subset_closure hy)
    exact hcr₂ (subset_closure (hN₁₂ (subset_closure hx)))
      ((isCriticalPoint_iff_of_eventuallyEq he).1 h)
  obtain ⟨f₂, hf₂, hf₂N, hf₂η, hcr₁₂, hnd₂, hinj⟩ :=
    BordismPresentation.exists_injOn_criticalPoints hf₁ hnd₁' (isClosed_closure (s := N))
      (fun x hx => hreg₁ x (hNN₁ hx)) hη
  have hmorse := Export.Manifold3.isMorseFunction_of_nondegenerate hf₂ hnd₂
  have hregN : ∀ x ∈ closure N, ¬IsCriticalPoint (𝓡 2) f₂ x := fun x hx h =>
    hreg₁ x (hNN₁ hx) (hcr₁₂.subset h)
  obtain ⟨g, hg, hgN, -, hgcr, hgval, hchart⟩ :=
    exists_isMorseFunction_forall_isMorseChart_of_finite hmorse hmorse.finite_setOf_isCriticalPoint
      (isClosed_closure (s := N))
  have hgf : ∀ x ∈ closure W, x ∉ W → g =ᶠ[𝓝 x] f := fun x hx hxW => by
    have hxN : x ∈ N := hFN ⟨hx, hxW⟩
    filter_upwards [hN.mem_nhds hxN] with y hy
    rw [hgN (subset_closure hy), hf₂N y (subset_closure hy),
      hf₁N y (subset_closure (hNN₁ (subset_closure hy)))]
  have hcrW : ∀ x ∈ W, IsCriticalPoint (𝓡 2) g x → g x ∈ Ioo 0 1 := fun x hx h => by
    have h' := (hgcr x).1 h
    rw [hgval x h']
    have h1 := hηK x ⟨subset_closure hx, fun hxN => hregN x (subset_closure hxN) h'⟩
    have h2 := abs_lt.1 (hf₁η x)
    have h3 := abs_lt.1 (hf₂η x)
    exact ⟨by linarith, by linarith⟩
  refine ⟨g, hg, hgf, fun x hx => ⟨?_, ?_⟩, fun p hp q hq e => ?_, fun p hp => ?_⟩
  · refine neg_lt_zero.1 (lt_of_forall_isCriticalPoint hg.neg.1 hW (fun y hy h => ?_)
      (fun y hy hyW => ?_) x hx)
    · exact neg_lt_zero.2 (hcrW y hy (isCriticalPoint_neg_iff.1 h)).1
    · rw [(hgf y hy hyW).eq_of_nhds]
      rcases hend y hy hyW with h | h <;> simp [h]
  · refine lt_of_forall_isCriticalPoint hg.1 hW (fun y hy h => (hcrW y hy h).2)
      (fun y hy hyW => ?_) x hx
    rw [(hgf y hy hyW).eq_of_nhds]
    rcases hend y hy hyW with h | h <;> simp [h]
  · have hp' := (hgcr p).1 hp
    have hq' := (hgcr q).1 hq
    rw [hgval p hp', hgval q hq'] at e
    exact hinj hp' hq' e
  · have hp' := (hgcr p).1 hp
    obtain ⟨i, φ, hφ⟩ := hchart p hp' fun h => hregN p h hp'
    exact ⟨min i 2, min_le_right _ _, φ, hφ.1, hφ.2.1, hφ.2.2.1, fun w hw => by
      simpa only [morseSign_min] using hφ.2.2.2 w hw⟩

/-- **A function on the page with saddles only.**  Let `R` be smooth with regular value `0`, and let
`m` be smooth near the closed set `C`, where `R` is positive, at least `1` exactly on `C` and
regular at the value `1`.  If each component of `{R > 0} \ C` comes to `{R = 0}` and to `C`, a
smooth function is `m` near `C`, is `R` near `{R ≤ 0}`, and has between values in the open unit
interval and only saddles. -/
theorem exists_saddleFunction (hR : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ R)
    (hR0 : ∀ x, R x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) R x ≠ 0) (hC : IsClosed C)
    (hRC : ∀ x ∈ C, 0 < R x) (hU : IsOpen U) (hCU : C ⊆ U)
    (hm : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ m U) (hmC : ∀ x ∈ U, x ∈ C ↔ 1 ≤ m x)
    (hm1 : ∀ x ∈ C, m x = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) m x ≠ 0)
    (hlow : ∀ x, 0 < R x → x ∉ C →
      ∃ y ∈ closure (connectedComponentIn ({x | 0 < R x} \ C) x), R y = 0)
    (hhigh : ∀ x, 0 < R x → x ∉ C →
      ∃ y ∈ closure (connectedComponentIn ({x | 0 < R x} \ C) x), y ∈ C) :
    ∃ μ : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ μ ∧ (∀ x ∈ C, μ =ᶠ[𝓝 x] m) ∧
      (∀ x, R x ≤ 0 → μ =ᶠ[𝓝 x] R) ∧ (∀ x, 0 < R x → x ∉ C → μ x ∈ Ioo 0 1) ∧
      ∀ q, 0 < R q → q ∉ C → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) μ q = 0 → HasMorseIndex 2 μ q 1 := by
  obtain ⟨f, hf, hfm, hfR, hfv⟩ := exists_start hR hC hRC hU hCU hm hmC
  set W : Set M := {x | 0 < R x} \ C
  have hW : IsOpen W := (isOpen_lt continuous_const hR.continuous).sdiff hC
  -- the frontier of the region
  have hfr : ∀ x ∈ closure W, x ∉ W → R x = 0 ∧ f x = 0 ∨ x ∈ C ∧ m x = 1 ∧ f x = 1 :=
    fun x hx hxW => by
      have h0 : 0 ≤ R x := closure_minimal (fun y hy => (show 0 < R y from hy.1).le)
        (isClosed_le continuous_const hR.continuous) hx
      by_cases hxC : x ∈ C
      · have h1 : m x = 1 := by
          refine le_antisymm (not_lt.1 fun h => ?_) ((hmC x (hCU hxC)).1 hxC)
          obtain ⟨y, ⟨hy, hyU⟩, hyW⟩ := mem_closure_iff_nhds.1 hx _
            (((hm.continuousOn.continuousAt (hU.mem_nhds (hCU hxC))).eventually
              (lt_mem_nhds h)).and (hU.mem_nhds (hCU hxC)))
          exact hyW.2 ((hmC y hyU).2 (le_of_lt hy))
        exact .inr ⟨hxC, h1, (hfm x hxC).eq_of_nhds.trans h1⟩
      · have h : R x = 0 := le_antisymm (not_lt.1 fun h => hxW ⟨h, hxC⟩) h0
        exact .inl ⟨h, (hfR x h.le).eq_of_nhds.trans h⟩
  have hfreg : ∀ x ∈ closure W, x ∉ W → ¬IsCriticalPoint (𝓡 2) f x := fun x hx hxW h => by
    rcases hfr x hx hxW with ⟨h0, -⟩ | ⟨hxC, h1, -⟩
    · exact hR0 x h0 ((isCriticalPoint_iff_of_eventuallyEq (hfR x h0.le)).1 h).2
    · exact hm1 x hxC h1 ((isCriticalPoint_iff_of_eventuallyEq (hfm x hxC)).1 h).2
  have hfend : ∀ x ∈ closure W, x ∉ W → f x = 0 ∨ f x = 1 := fun x hx hxW =>
    (hfr x hx hxW).imp (fun h => h.2) fun h => h.2.2
  obtain ⟨g, hg, hgf, hgv, hinj, hidx⟩ :=
    exists_morse hf hW (fun x hx => hfv x hx.1 hx.2) hfreg hfend
  -- the components are bands
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have hsub : ∀ {p x}, x ∈ closure (connectedComponentIn W p) → x ∈ closure W := fun {p x} hx =>
    closure_mono (connectedComponentIn_subset W p) hx
  have hcl : ∀ {p x}, x ∈ closure (connectedComponentIn W p) →
      x ∉ connectedComponentIn W p → x ∉ W := fun {p x} hx hxO hxW => hxO <| by
    obtain ⟨y, hyx, hyp⟩ := mem_closure_iff.1 hx _ hW.connectedComponentIn
      (mem_connectedComponentIn hxW)
    rw [connectedComponentIn_eq hyp, ← connectedComponentIn_eq hyx]
    exact mem_connectedComponentIn hxW
  obtain ⟨g', hg', hg'v, hg'g, hg'1⟩ := exists_only_saddles_region hW (fun p hp =>
    { isOpen := hW.connectedComponentIn
      isPreconnected := isPreconnected_connectedComponentIn
      lt := one_pos
      mem_Ioo := fun x hx => hgv x (connectedComponentIn_subset W p hx)
      eq_or_eq := fun x hx hxO => by
        rw [(hgf x (hsub hx) (hcl hx hxO)).eq_of_nhds]
        exact hfend x (hsub hx) (hcl hx hxO)
      not_critical := fun x hx hxO hc => hfreg x (hsub hx) (hcl hx hxO)
        ((isCriticalPoint_iff_of_eventuallyEq (hgf x (hsub hx) (hcl hx hxO))).1 hc)
      exists_eq_low := by
        obtain ⟨y, hy, h0⟩ := hlow p hp.1 hp.2
        refine ⟨y, hy, ((hgf y (hsub hy) fun h => h.1.ne' h0).eq_of_nhds).trans ?_⟩
        exact (hfR y h0.le).eq_of_nhds.trans h0
      exists_eq_high := by
        obtain ⟨y, hy, hyC⟩ := hhigh p hp.1 hp.2
        have hyW : y ∉ W := fun h => h.2 hyC
        refine ⟨y, hy, ((hgf y (hsub hy) hyW).eq_of_nhds).trans ?_⟩
        exact ((hfr y (hsub hy) hyW).resolve_left fun h => (hRC y hyC).ne' h.1).2.2 }) hg
    (hinj.mono inter_subset_left) hidx
  classical
  -- beyond the region the first function is kept
  have hin : ∀ x ∈ W, W.piecewise g' f =ᶠ[𝓝 x] g' := fun x hx => by
    filter_upwards [hW.mem_nhds hx] with y hy using piecewise_eq_of_mem _ _ _ hy
  have hout : ∀ x ∉ W, W.piecewise g' f =ᶠ[𝓝 x] f := fun x hx => by
    by_cases hxc : x ∈ closure W
    · filter_upwards [hg'g x hx, hgf x hxc hx] with y hy hy'
      by_cases hyW : y ∈ W
      · rw [piecewise_eq_of_mem _ _ _ hyW, hy, hy']
      · exact piecewise_eq_of_notMem _ _ _ hyW
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy using
        piecewise_eq_of_notMem _ _ _ fun h => hy (subset_closure h)
  refine ⟨W.piecewise g' f, fun x => ?_, fun x hx => (hout x fun h => h.2 hx).trans (hfm x hx),
    fun x hx => (hout x fun h => hx.not_gt h.1).trans (hfR x hx), fun x hx hxC => ?_,
    fun q hq hqC h => ?_⟩
  · by_cases hx : x ∈ W
    · exact (hg'.1 x).congr_of_eventuallyEq (hin x hx)
    · exact (hf x).congr_of_eventuallyEq (hout x hx)
  · rw [piecewise_eq_of_mem _ _ _ (show x ∈ W from ⟨hx, hxC⟩)]
    exact hg'v x ⟨hx, hxC⟩
  · have hqW : q ∈ W := ⟨hq, hqC⟩
    have he := hin q hqW
    exact (Cerf.hasMorseIndex_congr he).2 (hg'1 q hqW ⟨hg'.1.mdifferentiableAt (by simp),
      he.mfderiv_eq.symm.trans h⟩)

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] in
/-- At a saddle of a surface the function is, in a complex coordinate, its value plus the real part
of the square. -/
theorem exists_saddleChart {q : M} (h : HasMorseIndex 2 f q 1) :
    ∃ c : ℂ → M, (∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c z) ∧ c 0 = q ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0) ∧ ∀ᶠ z in 𝓝 0, f (c z) = f q + (z ^ 2).re := by
  obtain ⟨-, φ, hφ, hq, hφq, hf⟩ := h
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ φ.target := hφq ▸ φ.map_source hq
  have hq0 : φ.symm 0 = q := hφq ▸ φ.left_inv hq
  -- the coordinates with the negative one first
  let T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] _).comp
      (ContinuousLinearMap.mul ℝ ℂ Complex.I)
  have hT : ∀ z, T z 0 = -z.im ∧ T z 1 = z.re := fun z => by
    simp [T]
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), T z ∈ φ.target :=
    T.continuous.continuousAt.eventually (by rw [map_zero]; exact φ.open_target.mem_nhds h0)
  have hcs : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => φ.symm (T z)) z :=
    hev.mono fun z hz => (contMDiffAt_symm_of_mem_maximalAtlas hφ hz).comp z T.contMDiff.contMDiffAt
  have hc := hcs.self_of_nhds
  refine ⟨fun z => φ.symm (T z), hcs, by simp [hq0], ?_, hev.mono fun z hz => ?_⟩
  · have hd := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) (I'' := 𝓡 2) (0 : ℂ) (g := φ)
      (f := fun z => φ.symm (T z))
      ((contMDiffAt_of_mem_maximalAtlas hφ (by simpa [hq0] using hq)).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))
    have he : φ ∘ (fun z => φ.symm (T z)) =ᶠ[𝓝 0] T := hev.mono fun z hz => φ.right_inv hz
    rw [he.mfderiv_eq, mfderiv_eq_fderiv, T.fderiv] at hd
    refine Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 2) φ (φ.symm (T 0))) fun z w hzw => ?_
    have hzw' : T z = T w := by
      rw [hd]
      exact hzw
    exact Complex.ext (by rw [← (hT z).2, ← (hT w).2, hzw'])
      (neg_injective (by rw [← (hT z).1, ← (hT w).1, hzw']))
  · rw [hf _ (φ.map_target hz), φ.right_inv hz]
    simp [morseSign, Fin.sum_univ_two, hT, sq]
    ring

end FurtherProofs.ContactClass
