import Canon.Lemmas.FloerTheory.RectangleSigns.TorusValues.Proofs.MapBase
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.ModelFrames
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.TopCountsTransfer
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.RectangleSigns.TorusValues.Proofs.TopLabels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.RectangleSigns.TorusValues.Proofs.TopSide
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.SignedRectangles.Loops.Proofs.UnitQuadruple

/-!
# The top counts of the auxiliary quadruple

Near the complex structure the regular paths of the auxiliary quadruple have one turn for the
transported systems, and there are families with one triangle at each corner of the tops and at
each label next to the base.  With class sums of the transported signs the turned signs make a
unit quadruple, so with the jumps at the loops and one across the meridian as weights the tops
are cycles with product zero (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants:
properties and applications*, proof of Theorem 9.12, with signs).

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.quadrupleSystem`: the six systems of
  transported signs.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasTopCounts_auxQuadruple`: the counts.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasTopCounts_model`: those of a model, in the
  common frames.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasSignedTriangles_of_plumbedSums`: the signed
  inequality from class sums alone.
-/

open scoped Manifold ContDiff ENNReal Topology

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

open FloerAnalysis.Degeneration (Gen Disc)

open FloerAnalysis.Orientation (IsSignSystem)

open FloerTheory.SignedRectangles FurtherProofs.DInvariant.FloerTheory.SignedRectangles

open FarFloer.ContactIndependence (TriangleOrientation)

open FarFloer.Signs (SignFunction IsNormalised IsTriangleSignSystem triangleOrientationSign)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory _root_.FloerTheory.InfinityPrime

open FurtherProofs.DInvariant

section Systems

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M)
  {F : RectangleSigns.FramedQuadruple (d := M.d) (torus (range ∘ M.curve 0))
    (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)) (torus (range ∘ M.curve 3))}
  {s : (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d}
  (hF : F.ExtendsLocally) (hs : IsSignSystem s) (hins : IsNormalised s)

/-- The systems of transported signs of the six pairs of a framed quadruple. -/
def quadrupleSystem : ∀ (a b : Fin 4) (h : a < b),
    CoherentOrientation {P : M.PathOn | (Δ.pairData a b h.ne).IsPath P}
      (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b))
  | 0, 1, _ => pathSystem Δ hs hins (by decide) hF.1.1
  | 0, 2, _ => pathSystem Δ hs hins (by decide) hF.1.2.2
  | 0, 3, _ => pathSystem Δ hs hins (by decide) hF.2.1.2.2
  | 1, 2, _ => pathSystem Δ hs hins (by decide) hF.1.2.1
  | 1, 3, _ => pathSystem Δ hs hins (by decide) hF.2.2
  | 2, 3, _ => pathSystem Δ hs hins (by decide) hF.2.1.2.1
  | 0, 0, h | 1, 0, h | 1, 1, h | 2, 0, h | 2, 1, h | 2, 2, h | 3, 0, h | 3, 1, h | 3, 2, h
  | 3, 3, h => absurd h (by decide)

end Systems

/-- Arbitrarily near the complex structure the six pairs have good paths that are regular at a
further exponent. -/
theorem exists_paths_good_regular {M : MultiDiagram 4} (Δ : MultiAnalyticData M)
    [Fact (1 ≤ (3 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))] (hadm : M.IsAdmissible)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d))) :
    ∃ J : Fin 4 → Fin 4 → M.PathOn,
      (∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b)) ∧
      ∀ a b (h : a < b), J a b ∈ O ∧ Δ.IsGoodPath 4 a b h.ne (J a b) ∧
        Δ.IsRegularPath 3 a b h.ne (J a b) := by
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ hO
    (![fun a b h P => Δ.IsGoodPath 4 a b h.ne P, fun a b h P => Δ.IsRegularPath 3 a b h.ne P] :
      Fin 2 → ∀ a b : Fin 4, a < b → M.PathOn → Prop) fun k a b h => by
    fin_cases k
    exacts [Δ.holdsForGenericPath_isGoodPath (by norm_num) (by norm_num) h.ne (hadm.pair h.ne),
      Δ.holdsForGenericPath_isRegularPath (by norm_num) (by norm_num) h.ne]
  have h01 : (0 : Fin 4) < 1 := by decide
  obtain ⟨J', hlt, hge⟩ : ∃ J' : Fin 4 → Fin 4 → M.PathOn,
      (∀ a b, a < b → J' a b = J a b) ∧ ∀ a b, ¬a < b → J' a b = J 0 1 :=
    ⟨fun a b => if a < b then J a b else J 0 1, fun a b h => if_pos h, fun a b h => if_neg h⟩
  refine ⟨J', fun a b => ?_, fun a b h => ?_⟩
  · by_cases h : a < b
    · rw [hlt a b h]
      exact ((hJ a b h).2.2 0).path
    · rw [hge a b h]
      exact ((hJ 0 1 h01).2.2 0).path
  · rw [hlt a b h]
    exact ⟨(hJ a b h).1, (hJ a b h).2.2 0, (hJ a b h).2.2 1⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q' : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {hε8 : ε < 1 / 8}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}

open scoped Classical in
/-- **Top counts of the auxiliary quadruple** from its class sums at the tops. -/
theorem hasTopCounts_auxQuadruple [Fact (1 ≤ (3 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (h : F.IsSmall Q K circ lo hi ch q' hε hε') (hε20 : ε < 1 / 20)
    (hεr : ε ≤ F.radius / 2)
    (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 h.le_radius hS hc))
    {Fa : RectangleSigns.FramedQuadruple (d := t + 1)
      (torus (range ∘ F.auxFamilies hε hε' 0)) (torus (range ∘ F.auxFamilies hε hε' 1))
      (torus (range ∘ F.auxFamilies hε hε' 2)) (torus (range ∘ F.auxFamilies hε hε' 3))}
    {s : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → SignFunction (t + 1)}
    {sgn : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → SignFunction (t + 1)}
    (hFa : Fa.ExtendsLocally) (hs : IsSignSystem s) (hins : IsNormalised s)
    (hsgn : IsTriangleSignSystem s sgn)
    {θ : (F.auxQuadruple hε hε' hε8 h.le_radius hS hc).Generator 1 2}
    {θ' : (F.auxQuadruple hε hε' hε8 h.le_radius hS hc).Generator 2 3}
    (hθ : θ.1 = F.topFirst ε) (hθ' : θ'.1 = F.topSecond ε)
    (hsums : HasPlumbedSums Δ sgn (F := Fa) hFa hs hins θ θ' (0 : Fin 1)) (q : ℕ) :
    HasTopCounts Δ sgn (F := Fa) hFa hs hins θ θ' (0 : Fin 1) q := by
  intro U hU
  have hr := h.le_radius
  have hε16 : ε < 1 / 16 := hε20.trans (by norm_num)
  have hε4 : ε < 1 / 4 := by linarith
  have : ConnectedSpace S := hS.connectedSpace
  obtain ⟨θ, hθmem⟩ := θ
  obtain ⟨θ', hθmem'⟩ := θ'
  obtain rfl : θ = F.topFirst ε := hθ
  obtain rfl : θ' = F.topSecond ε := hθ'
  let M := F.auxQuadruple hε hε' hε8 hr hS hc
  have hadm : M.IsAdmissible := F.auxQuadruple_isAdmissible hS hε hε' hε8 hr hc
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hp3 : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨T₁⟩ := F.nonempty_topRegions hε hε' hε4 hr (σ := -1) (m := 0) (c := 3 / 10)
    (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨T₂⟩ := F.nonempty_topRegions hε hε' hε4 hr (σ := 1) (m := 1) (c := 7 / 10)
    (Or.inr ⟨rfl, rfl, rfl⟩)
  have hfred := fun {i j l : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' hij hjl hil 1
  obtain ⟨hf₁, hi₁⟩ := hfred (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide)
  obtain ⟨hf₂, hi₂⟩ := hfred (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide)
  obtain ⟨O₁, hO₁, hcorners⟩ :=
    RectangleSigns.exists_nhds_forall_corners hadm hp hp' Δ hf₁ hi₁ T₁ T₂
  obtain ⟨O₂, hO₂, hauxTop⟩ :=
    RectangleSigns.exists_nhds_forall_auxTop_triangle hε20 hr hS hc Δ hp hp' hf₂ hi₂
  obtain ⟨O₃, hO₃, hturn⟩ := exists_nhds_turn F hε hε' hε8 hr hS hc hε20 Δ
  obtain ⟨J, hJsym, hJ⟩ := exists_paths_good_regular Δ hadm
    (Filter.inter_mem hU (Filter.inter_mem hO₁ (Filter.inter_mem hO₂ hO₃)))
  have hgood : ∀ a b (h : a < b), Δ.IsGoodPath 4 a b h.ne (J a b) := fun a b h => (hJ a b h).2.1
  obtain ⟨u, hu⟩ := hturn J (fun a b h => ⟨(hJ a b h).1.2.2.2, (hJ a b h).2.2⟩)
    (quadrupleSystem Δ hFa hs hins)
  refine ⟨J, hJsym, ⟨(hJ 1 2 (by decide)).1.1, (hJ 2 3 (by decide)).1.1, (hJ 1 3 (by decide)).1.1⟩,
    ⟨hgood _ _ (by decide), hgood _ _ (by decide), hgood _ _ (by decide)⟩,
    ⟨(hJ 1 2 (by decide)).2.2, (hJ 2 3 (by decide)).2.2, (hJ 1 3 (by decide)).2.2⟩,
    fun o123 e123 => ?_⟩
  -- the families
  have hgen : ∀ {a b c : Fin 4} (hab : a < b) (hbc : b < c),
      HoldsForGenericTriangleFamily (range ∘ M.curve a) (range ∘ M.curve b) (range ∘ M.curve c)
        Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c) (J a c) (Δ.IsRegularFamily 4 J a b c) :=
    fun {a b c} hab hbc T hT => by
      obtain ⟨hex, V, hV, hd, hVP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hab.ne
        hbc.ne (hab.trans hbc).ne (hgood a b hab).path (hgood b c hbc).path
        (hgood a c (hab.trans hbc)).path hp hp'
        (fun T _ => Δ.hasTriangleCoefficients hab.ne hbc.ne _ _ _ T)
        (fun T _ => Δ.hasTriangleFredholm hab.ne hbc.ne (hab.trans hbc).ne (hgood a b hab).path
          (hgood b c hbc).path (hgood a c (hab.trans hbc)).path hp hp' T) T hT
      exact ⟨hex, V, hV, hd, fun L hL => ⟨hVP L hL, T, hT, L.2⟩⟩
  have hexists : ∀ {a b c : Fin 4}, a < b → b < c → ∃ L, Δ.IsRegularFamily 4 J a b c L := by
    intro a b c hab hbc
    obtain ⟨⟨K₀, hK₀⟩, V, -, hd, hVP⟩ := hgen hab hbc 1 le_rfl
    obtain ⟨L, hL⟩ := @Dense.nonempty _ _ _ ⟨⟨K₀, hK₀⟩⟩ hd
    exact ⟨L.1, hVP L hL⟩
  obtain ⟨L₁, hL₁⟩ := hexists (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  obtain ⟨L₂, hL₂⟩ := hexists (a := 0) (b := 2) (c := 3) (by decide) (by decide)
  obtain ⟨L₃, hL₃, -, hone₁, hone₂⟩ := hcorners _ (hJ 1 2 (by decide)).1.2.1
    _ (hJ 2 3 (by decide)).1.2.1 _ (hJ 1 3 (by decide)).1.2.1 (hJsym 1 2) (hJsym 2 3) (hJsym 1 3)
    _ (hgen (a := 1) (b := 2) (c := 3) (by decide) (by decide))
  obtain ⟨L₄, hL₄, -, hmap₀⟩ := hauxTop _ (hJ 0 1 (by decide)).1.2.2.1
    _ (hJ 1 3 (by decide)).1.2.2.1 _ (hJ 0 3 (by decide)).1.2.2.1 (hJsym 0 1) (hJsym 1 3)
    (hJsym 0 3) _ (hgen (a := 0) (b := 1) (c := 3) (by decide) (by decide))
  -- the systems
  obtain ⟨o012, o023, -, o013, e012, e023, -, e013⟩ :=
    exists_quadrupleSystems Δ hFa hs hins hsgn (J := J) fun a b h => (hgood a b h).path
  have hβ := hsums J hJsym hgood L₁ L₂ L₃ L₄ hL₁ hL₂ hL₃ hL₄ o012 o023 o123 o013 e012 e023 e123
    e013
  -- the signs
  let os := quadrupleSystem Δ hFa hs hins
  let θη : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) :=
    ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' hε4 hr⟩
  let θN : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3) :=
    ⟨F.topThird, F.topThird_mem ε⟩
  let θW : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) :=
    ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' hε4 hr⟩
  let θ₁ : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2) :=
    ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
  let θ₂ : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) :=
    ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩
  let sg := fun a b => turnedDiscs F hε hε' u (systemSigns F hε hε' hε8 hr hS hc os J a b)
  let s₁ := turnedTriangles F hε hε' u (a := 0) (b := 1) (c := 2) (K := L₁)
    fun x y v d => o012.triangleSign (x := x) (y := y) (v := v) L₁ d.1.1 d.2.1
  let s₂ := turnedTriangles F hε hε' u (a := 0) (b := 2) (c := 3) (K := L₂)
    fun x y v d => o023.triangleSign (x := x) (y := y) (v := v) L₂ d.1.1 d.2.1
  let s₃ := turnedTriangles F hε hε' u (a := 1) (b := 2) (c := 3) (K := L₃)
    fun x y v d => o123.triangleSign (x := x) (y := y) (v := v) L₃ d.1.1 d.2.1
  let s₄ := turnedTriangles F hε hε' u (a := 0) (b := 1) (c := 3) (K := L₄)
    fun x y v d => o013.triangleSign (x := x) (y := y) (v := v) L₄ d.1.1 d.2.1
  have hN : ∀ N : ℕ, ∃ Jr r κ κ' μ κ₂ κ₃ κ₄, IsUnitQuadruple F hε hε' hε8 hr hS hc (0 : ℤ)
      (J := fun a b => J a b) (K₁ := L₁) (K₂ := L₂) (K₃ := L₃) (K₄ := L₄) (Jr := Jr)
      sg s₁ s₂ s₃ s₄ r κ κ' μ κ₂ κ₃ κ₄ θη θ₁ θ₂ N := fun N => by
    obtain ⟨σ, T, a, b, Jr, r, κ, κ', μ, hμ, hPl, hsum⟩ := hβ N
    exact ⟨_, _, _, _, _, _, _, _, hu.isUnitQuadruple hadm hJsym hp hp' hgood
      (fun a b h => (hJ a b h).2.2) hL₁ hL₂ hL₃ hL₄ o012 (mem_tamedFamilies Δ hL₁)
      o023 (mem_tamedFamilies Δ hL₂) o123 (mem_tamedFamilies Δ hL₃)
      o013 (mem_tamedFamilies Δ hL₄) hPl θη θ₁ θ₂ (hsum θη) (hμ θη)⟩
  obtain ⟨_, _, _, _, _, _, _, _, h₀⟩ := hN 0
  have hloop : ∀ M : S → ℤ → Prop, IsUnit (loopTurn F ε u M) := fun M => isUnit_multiWeight _ _ _
  have hbase : F.auxPoints ε (auxBaseIndex t) = F.base := (F.auxPoints_base ε 0 1).1
  -- the corners
  obtain ⟨D, hD, hD0⟩ := F.exists_indexCount hε hε' hε20 hr hS hc (a := 1) (b := 3) (by decide)
    (by decide) ((F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2 (Or.inl rfl))
    (top := ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩) (F.topThird_eq_auxTuple ε)
  obtain ⟨T₃, hT₃⟩ : ∃ T, IsTriangleFamily (range ∘ M.curve 1) (range ∘ M.curve 2)
      (range ∘ M.curve 3) Δ.marked Δ.nearDiagonal Δ.metric (J 1 2) (J 2 3) (J 1 3) T L₃ :=
    let ⟨_, T, _, hT⟩ := hL₃; ⟨T, hT⟩
  -- the weights
  let us : Fin t × Fin 4 → (ZMod q)ˣ :=
    fun c => Units.map (Int.castRingHom (ZMod q)).toMonoidHom (u c.1 c.2)
  let Ps : Fin t × Fin 4 → S := fun c => F.loopPoint ε c.1 (ε / 10) c.2
  let Qs : Fin t × Fin 4 → S := fun c => F.loopPoint ε c.1 (-(ε / 10)) c.2
  obtain ⟨v, hd₁, hd₂, ht⟩ := RectangleSigns.exists_weight_tops_eq_zero (Δ := Δ) (U := (0 : ℤ))
    (J := fun a b => J a b) (sg := sg) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄)
    (θη := θη) (θ := θ₁) (θ' := θ₂) (θN := θN) (θW := θW) (o := o123)
    hε20 hT₃ hN rfl rfl rfl rfl rfl
    (by
      intro k hk
      obtain ⟨t₀, ht₀⟩ := RectangleSigns.exists_coeff_topProduct h hε16 hεr Δ hT₃ hone₁ hone₂ hD hD0
        (fun z => s₃ θ₁ θ₂ z) (fun z n => by
          have := (h₀.levels₃ θ₁ θ₂ z).finite n
          rwa [hbase] at this) hk
      refine ⟨t₀, (hloop _).mul (Int.isUnit_iff.2 (FarFloer.Signs.triangleSign_eq_one_or o123
        (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ (by decide) (by decide)
          (by decide) hp hp' (hgood 1 2 (by decide)).toIsRegularPath
          (hgood 2 3 (by decide)).toIsRegularPath (hgood 1 3 (by decide)).toIsRegularPath hL₃ o123
          (mem_tamedFamilies Δ hL₃) t₀.1.2 t₀.2.2))), fun y n => ?_⟩
      have := ht₀ y n
      rw [← hbase] at this
      exact this)
    (by
      intro j hj
      obtain ⟨t₀, ht₀⟩ := hmap₀ j hj
      have := (h₀.levels₄ θη θN θW).finite 0
      rw [RectangleSigns.coeff_labelledLevels_eq (auxSteps t) s₄ t₀ ht₀]
      exact (hloop _).mul (Int.isUnit_iff.2 (FarFloer.Signs.triangleSign_eq_one_or o013
        (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ (by decide) (by decide)
          (by decide) hp hp' (hgood 0 1 (by decide)).toIsRegularPath
          (hgood 1 3 (by decide)).toIsRegularPath (hgood 0 3 (by decide)).toIsRegularPath hL₄ o013
          (mem_tamedFamilies Δ hL₄) t₀.1.2 t₀.2.2))))
    us Ps Qs
    (fun y d => intCast_turnedDiscs_systemSigns (os := os) (J := J) (u := u) (by decide) θ₁ y d)
    (fun y d => intCast_turnedDiscs_systemSigns (os := os) (J := J) (u := u) (by decide) θ₂ y d)
    (fun y d => intCast_turnedTriangles (u := u) _ θ₁ θ₂ y d)
    (0 : Fin 1)
  refine ⟨L₃, Option (Fin t × Fin 4), inferInstance, Option.elim' v us,
    Option.elim' (RectangleSigns.meridianPoint (S := S) F ε true) Ps,
    Option.elim' (RectangleSigns.meridianPoint (S := S) F ε false) Qs, hL₃, ⟨?_, ?_⟩, hd₁, hd₂, ht⟩
  · rintro (_ | c) a k hk
    · exact (RectangleSigns.meridianPoint_notMem F hε hε' (by linarith) hr true).2 a
        (mem_iUnion.2 ⟨k, hk⟩)
    · exact F.loopPoint_notMem hε hε' hε8 hr c.1 c.2 (abs_of_pos (by linarith))
        (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, hk⟩⟩)
  · rintro (_ | c) a k hk
    · exact (RectangleSigns.meridianPoint_notMem F hε hε' (by linarith) hr false).2 a
        (mem_iUnion.2 ⟨k, hk⟩)
    · exact F.loopPoint_notMem hε hε' hε8 hr c.1 c.2
        (by rw [abs_neg]; exact abs_of_pos (by linarith))
        (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, hk⟩⟩)

/-- **Top counts of a model** in the common frames of the five families, from the class sums of
the auxiliary quadruple at the tops. -/
theorem hasTopCounts_model [Fact (1 ≤ (3 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (h : F.IsAuxSmall Q K circ lo hi ch q' hε hε') (hε32 : ε < 1 / 32) (hεr : ε ≤ F.radius / 2)
    (P : MultiAnalyticData (auxPentagon h hS hc))
    {f : Fin 5 → SymmetricProductSpace (auxPentagon h hS hc).Surface (auxPentagon h hS hc).d →
      (Fin (auxPentagon h hS hc).d → ℂ) →L[ℂ] (Fin (auxPentagon h hS hc).d → ℂ)}
    (T : ∀ i j, i < j → Orientation.FramedTori (d := (auxPentagon h hS hc).d)
      (torus (range ∘ (auxPentagon h hS hc).curve i))
      (torus (range ∘ (auxPentagon h hS hc).curve j)))
    (hT : ∀ i j l, (T i j l).ExtendsLocally ∧ (T i j l).frameα = f i ∧ (T i j l).frameβ = f j)
    {s : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → SignFunction (t + 1)}
    {sgn : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → SignFunction (t + 1)}
    (hs : IsSignSystem s) (hins : IsNormalised s) (hsgn : IsTriangleSignSystem s sgn)
    (hsums : HasPlumbedSums (h.auxQuadrupleData hε8 P) sgn (F := auxFrames h hS hc T hT)
      (RectangleSigns.FramedQuadruple.extendsLocally_ofCommon T hT _ _ _) hs hins
      (h.isSmall.topFirst hS hc) (h.isSmall.topSecond hS hc) (0 : Fin 1)) (q : ℕ) :
    HasTopCounts (h.quadrupleData P) sgn (extendsLocally_modelFrames h hS hc T hT) hs hins
      (h.isSmall.topFirst hS hc) (h.isSmall.topSecond hS hc) ⟨0, Nat.one_pos⟩ q :=
  hasTopCounts_quadruple h hε8 P sgn (Fa := auxFrames h hS hc T hT)
    (RectangleSigns.FramedQuadruple.extendsLocally_ofCommon T hT _ _ _)
    (extendsLocally_modelFrames h hS hc T hT) hs hins (bcd_auxFrames h hS hc T hT).symm
    (hasTopCounts_auxQuadruple h.isSmall (by linarith) hεr
      (h.auxQuadrupleData hε8 P) _ hs hins hsgn rfl rfl hsums q)

/-- **The signed inequality of a frame from class sums alone**: where the transported signs of
admissible diagrams of four families with one basepoint add up to zero over the classes at any
two middle generators, the models have their top counts and their sums. -/
theorem hasSignedTriangles_of_plumbedSums [Fact (1 ≤ (3 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (F : TriangleFrame S t) {q : ℕ} (hq : q.Prime)
    (hsums : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M), M.k = 1 → M.IsAdmissible →
      ∀ (G : RectangleSigns.FramedQuadruple (d := M.d) (torus (range ∘ M.curve 0))
          (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)) (torus (range ∘ M.curve 3)))
        (hG : G.ExtendsLocally) (s : (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d)
        (sgn : (Fin M.d → ℝ) → (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d)
        (hs : IsSignSystem s) (hins : IsNormalised s), IsTriangleSignSystem s sgn →
        ∀ (θ : M.Generator 1 2) (θ' : M.Generator 2 3) (m : Fin M.k),
          HasPlumbedSums Δ sgn hG hs hins θ θ' m) :
    HasSignedTriangles F q :=
  hasSignedTriangles_of_topCounts F hq fun hS _ _ _ _ _ _ _ _ ε hε hε' hε32 hεr h hc P _ _ _ hadm _
      _ T hT s sgn hs hins hsgn =>
    have hε8 : ε < 1 / 8 := hε32.trans (by norm_num)
    ⟨hasTopCounts_model (hε8 := hε8) h hε32 hεr P T hT hs hins hsgn
        (hsums _ (h.auxQuadrupleData hε8 P) rfl
          (F.auxQuadruple_isAdmissible hS hε hε' hε8 h.isSmall.le_radius hc) _ _ s sgn hs hins hsgn
          _ _ _) q,
      hsums _ (h.quadrupleData P) rfl hadm _ _ s sgn hs hins hsgn _ _ _⟩

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
