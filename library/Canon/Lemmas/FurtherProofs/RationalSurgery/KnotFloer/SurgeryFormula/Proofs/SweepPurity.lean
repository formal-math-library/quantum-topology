/-
The counts of a sweep between the copies have one degree.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.LINK.SpannedPotentials
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.MoveDegrees
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductCut
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductTip
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepMoves

/-!
# The degree of a sweep

The three families of a sweep are homotopic to the cores, so with the lower circles they span the
surface as the cores do: their generators are joined by classes and a periodic domain is the
difference of two constants, hence zero at a point where it vanishes.  The pairs of the moves have
at every corner the periodic classes of the tunnels and of the band of the meridian, of index
twice their multiplicity at the point at which the move is read.  So each move changes the grading
by one number and twice the multiplicity.  The second basepoint is that of the first two moves and
the first that of the third, and on the middle family both have one grading: the composite takes
the grading at `z` to that at `w` by one number and twice the sum of the multiplicities.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.exists_grading_of_spanned`: joined generators and the grading.
* `KnotFloer.SurgeryFormula.IsMovePair.exists_cornerDegree`: the degree of one move.
* `KnotFloer.SurgeryFormula.IsFingerPush.exists_sweep_degree`: the degree of the sweep.
-/

open scoped Manifold ContDiff Topology Real unitInterval
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand periodic_wave contDiff_wave wave)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

omit [ChartedSpace ℂ S] in
/-- Loops at the two ends of a continuous family of loops have one degree. -/
theorem degree_comp_eq_of_homotopy {H : ℝ × Circle → S} (hH : Continuous H)
    {γ γ' : C(Circle, S)} (h₀ : ∀ z, H (0, z) = γ z) (h₁ : ∀ z, H (1, z) = γ' z)
    (u : C(S, Circle)) : Circle.degree (u.comp γ') = Circle.degree (u.comp γ) :=
  (Circle.degree_eq_of_homotopic ⟨{
    toFun := fun p : I × Circle => u (H ((p.1 : ℝ), p.2))
    continuous_toFun := u.continuous.comp
      (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    map_zero_left := fun z => by simp [h₀]
    map_one_left := fun z => by simp [h₁] }⟩).symm

/-- A graph has the degree of the core of its band. -/
theorem degree_comp_graphCircle {G : ℝ × ℝ → S} (hG : IsBand G) {h : ℝ → ℝ} (hc : Continuous h)
    (hper : Periodic h (2 * π)) {γ γ' : C(Circle, S)}
    (h₀ : ⇑γ = graphCircle G fun _ => (0 : ℝ)) (h₁ : ⇑γ' = graphCircle G h) (u : C(S, Circle)) :
    Circle.degree (u.comp γ') = Circle.degree (u.comp γ) :=
  degree_comp_eq_of_homotopy (continuous_graphCircle_smul hG hc hper)
    (fun z => by simp [h₀]) (fun z => by simp [h₁]) u

variable [RiemannSurface S] [Nonempty S] {t : ℕ} {F : WindingFrame S (t + 1)}

/-- **Generators joined and graded**: a family that with the lower circles spans as the cores do,
and does not disconnect the surface, has with them all generators joined and, at a point off both,
a grading. -/
theorem exists_grading_of_spanned
    (hspan : ∀ c : C(Circle, S), ∃ i j : Fin (t + 1) → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp c) =
        ∑ k, i k * Circle.degree (u.comp ⟨F.lower k, F.isCurveFamily_lower.continuous k⟩) +
          ∑ k, j k * Circle.degree (u.comp ⟨F.core k, F.isCurveFamily_core.continuous k⟩))
    {B : Fin (t + 1) → Circle → S}
    (hBs : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B k)) (hB : IsCurveFamily B)
    (hAB : Crosses F.lower B) (hpre : IsPreconnected (circleSet B)ᶜ)
    (hdeg : ∀ k (u : C(S, Circle)), Circle.degree (u.comp ⟨B k, hB.continuous k⟩) =
      Circle.degree (u.comp ⟨F.core k, F.isCurveFamily_core.continuous k⟩))
    {p : S} (hp : p ∉ circleSet F.lower ∪ circleSet B) :
    (∀ x x' : Gen F.lower B,
      Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ B)) x.1 x'.1)) ∧
    ∃ M : Gen F.lower B → ℤ, ∀ x x'
      (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ B)) x.1 x'.1) (μ n : ℤ),
      IsMaslovIndex (range ∘ F.lower) (range ∘ B) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ B) p φ n → M x - M x' = μ - 2 * n := by
  let D : PointedDiagram :=
    { genus := t + 1
      k := 1
      d := t + 1
      d_add_one := rfl
      d_pos := Nat.succ_pos t
      Surface := S
      isOfType := F.isOfType
      lower := F.lower
      upper := B
      w := fun _ => p
      lower_isSmoothEmbedding := F.lower_isSmoothEmbedding
      upper_isSmoothEmbedding := hBs
      lower_disjoint := F.lower_disjoint
      upper_disjoint := hB.disjoint
      transverse := hAB
      w_injective := fun _ _ _ => Subsingleton.elim _ _
      w_notMem := fun _ => hp
      lower_component := fun _ hx => existsUnique_of_exists_of_unique
        ⟨0, F.lower_isPreconnected.subset_connectedComponentIn hx subset_rfl
          fun e => hp (Or.inl e)⟩ fun _ _ _ _ => Subsingleton.elim _ _
      upper_component := fun _ hx => existsUnique_of_exists_of_unique
        ⟨0, hpre.subset_connectedComponentIn hx subset_rfl fun e => hp (Or.inr e)⟩
        fun _ _ _ _ => Subsingleton.elim _ _ }
  have hsp : D.IsSpanned := by
    intro c
    obtain ⟨i, j, hij⟩ := hspan c
    have hc : Bruschlinsky.degree c =
        ∑ k, i k • Bruschlinsky.degree ⟨F.lower k, F.isCurveFamily_lower.continuous k⟩ +
          ∑ k, j k • Bruschlinsky.degree ⟨B k, hB.continuous k⟩ :=
      LinearMap.ext fun a => by
        obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
        simp [Bruschlinsky.degree_cls, hij u, hdeg]
    rw [hc]
    refine add_mem (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
    · exact degree_mem_windingSpan (F.lower_isSmoothEmbedding k).isEmbedding (Or.inl ⟨k, rfl⟩)
    · exact degree_mem_windingSpan (hBs k).isEmbedding (Or.inr ⟨k, rfl⟩)
  refine ⟨fun x x' => PointedDiagram.nonempty_whitneyClass_of_isSpanned (D := D) hsp x x', ?_⟩
  have : Subsingleton (Fin D.k) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨M, hM⟩ := D.exists_grading_of_periodic_null (0 : Fin 1) fun f hf y hy => by
    obtain ⟨a, c, ha, hc, hac⟩ := Link.exists_potentials_of_isSpanned hsp hf
    have h0 : f p = 0 := hf.2.1 p ⟨(0 : Fin 1), rfl⟩
    have e₁ : a y = a p := ha _ F.lower_isPreconnected subset_rfl y (fun e => hy (Or.inl e)) p
      fun e => hp (Or.inl e)
    have e₂ : c y = c p := hc _ hpre subset_rfl y (fun e => hy (Or.inr e)) p
      fun e => hp (Or.inr e)
    have e₃ : (f y : ℝ) = (f p : ℝ) := by rw [hac y hy, hac p hp, e₁, e₂]
    rw [h0] at e₃
    exact_mod_cast e₃
  exact ⟨M, fun x x' φ μ n hμ hn => (hM x x' φ μ n hμ hn).symm⟩

omit [RiemannSurface S] [Nonempty S] in
/-- A point of the radius of the basepoints off two families is out of their tunnels. -/
theorem radius_mem_tunnelOutside {B C : Fin (t + 1) → Circle → S} {r : ℝ} (hr : |r| < 1)
    (hB : F.band F.μ (F.s₀, r) ∉ circleSet B) (hC : F.band F.μ (F.s₀, r) ∉ circleSet C) :
    F.band F.μ (F.s₀, r) ∈ tunnelOutside F B C := by
  refine ⟨by simpa [offCurves, curveUnion, circleSet] using And.intro hB hC, fun j hj x hx h => ?_⟩
  refine hj (F.band_disjoint j F.μ (x.1, x.2 / 2) (F.s₀, r) ?_ hr h)
  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

/-- **The degree of one move**: if at every corner the pair has periodic classes at the meridian
of index twice their multiplicity at `p`, triangles of index zero at a corner change the gradings
of joined generators by one number and twice their multiplicity at `p`. -/
theorem IsMovePair.exists_cornerDegree {v v' : ℝ × ℝ} {γ γ' : Circle → S}
    {B C : Fin (t + 1) → Circle → S} (h : IsMovePair F v v' γ γ') (hB : B = waveFamily F v γ)
    (hC : C = waveFamily F v' γ') (hAB : Crosses F.lower B) (hAC : Crosses F.lower C) {p : S}
    (hpA : p ∉ circleSet F.lower) (hp : p ∈ tunnelOutside F B C) {θ : Gen B C} {T : Set S}
    (hP : HasMeridianClasses F B C p T θ) {MB : Gen F.lower B → ℤ} {MC : Gen F.lower C → ℤ}
    (hjoin : ∀ x x' : Gen F.lower B,
      Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ B)) x.1 x'.1))
    (hMB : ∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ B)) x.1 x'.1)
      (μ n : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ B) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ B) p φ n → MB x - MB x' = μ - 2 * n)
    (hMC : ∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ C)) x.1 x'.1)
      (μ n : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ C) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ C) p φ n → MC x - MC x' = μ - 2 * n) :
    ∃ e : ℤ, ∀ (x : Gen F.lower B) (v : Gen F.lower C)
      (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ B)) (torus (range ∘ C))
        x.1 θ.1 v.1) (l : ℤ),
      IsTriangleIndex (range ∘ F.lower) (range ∘ B) (range ∘ C) ψ 0 →
        IsTriangleMultiplicity p ψ l → MC v = MB x + e + 2 * l := by
  subst hB hC
  obtain ⟨hpB, hpC⟩ : p ∉ circleSet (waveFamily F v γ) ∧ p ∉ circleSet (waveFamily F v' γ') := by
    simpa [offCurves, curveUnion, circleSet] using hp.1
  have hbc := h.crosses_families
  have hloop : ∀ n : ℤ, ∃ P Q, HasDiscArcs (waveFamily F v γ) (waveFamily F v' γ') p θ.1 θ.1 P Q
      0 ∧ P F.μ = (n : ℝ) * (2 * π) := fun n => by
    obtain ⟨c, g, hg, hμ, hj, -⟩ := hP n
    exact exists_hasDiscArcs_loop h.isCurveFamily h.isCurveFamily' hbc hpB hpC hμ hg hj
  have hper : ∀ N : Fin (t + 1) → ℤ, N F.μ = 0 → ∃ Q, HasDiscArcs (waveFamily F v γ)
      (waveFamily F v' γ') p θ.1 θ.1 (turnLengths N) Q 0 := fun N hN => by
    obtain ⟨c, f, hf, hμ, hout, hja, hjb⟩ := h.exists_periodic_tunnels θ N hN
    have hd := exists_hasDiscArcs_of_jumps h.isCurveFamily h.isCurveFamily' hbc hpB hpC hμ hf
      (N := N) hja hjb
    rw [hout p hp] at hd
    exact ⟨_, by simpa using hd⟩
  obtain ⟨e, he⟩ := exists_degree_of_label F.isOfType
    (by rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ t + 1) with e | e
        exacts [Or.inr ⟨e.symm, e.symm.le⟩, Or.inl e])
    F.isCurveFamily_lower h.isCurveFamily h.isCurveFamily' hAB hbc hAC hpA hpB hpC hMB hMC hloop
    hper (lab := fun _ => ()) fun x x' _ => hjoin x x'
  exact ⟨e (), fun x v ψ l hμ hl => by simpa using he x v ψ 0 l hμ hl⟩

/-- **The classes of the first move**: the dip stays below the second basepoint. -/
theorem hasMeridianClasses_dip {κ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ < 1 / 8)
    (h : IsMovePair F 0 dipWave (F.core F.μ) (graphCircle (F.band F.μ) (dipHeight κ F.s₀)))
    (hz : F.zPoint ∉ circleSet F.core ∪ circleSet (dipFamily F κ))
    (θ : Gen F.core (dipFamily F κ)) :
    ∃ T, HasMeridianClasses F F.core (dipFamily F κ) F.zPoint T θ := by
  have := F.isOfType.connectedSpace
  obtain ⟨⟨hs, hp⟩, -⟩ := moveHeight_spec κ 0 F.s₀
  obtain ⟨Z₁, -, hX⟩ := exists_isTwoCrossing_dippedHeight hκ
  have hX' : FloerAnalysis.Isotopy.IsTwoCrossing (fun s => dipHeight κ F.s₀ s - 0)
      (Z₁ + (F.s₀ + π)) (4 - Z₁ + (F.s₀ + π)) := by
    simp only [sub_zero]
    exact isTwoCrossing_comp_sub hX (F.s₀ + π)
  have hcr := h.crosses_families
  rw [waveFamily_core] at hcr
  refine ⟨_, hasMeridianClasses_of_graphs (f := fun _ => 0) (g := dipHeight κ F.s₀)
    F.isCurveFamily_core h.isCurveFamily' hcr rfl (waveFamily_self _ _) ?_ contDiff_const hs
    (fun _ => rfl) hp (fun _ => by norm_num) (fun s => (moveHeight_mem hκ le_rfl (by linarith)
      F.s₀ s).1) hX' (s₁ := (Z₁ + (F.s₀ + π) + (4 - Z₁ + (F.s₀ + π))) / 2)
    (s₂ := (4 - Z₁ + (F.s₀ + π) + (Z₁ + (F.s₀ + π) + 2 * π)) / 2) ?_ ?_ hz ?_ θ⟩
  · intro k hk p hp' hm
    rw [← waveFamily_core (F := F)] at hm
    exact hm.elim (band_notMem_wave (by norm_num) _ hk hp')
      (band_notMem_wave (by norm_num [dipWave]) _ hk hp')
  · linarith [hX'.pos _ (show (Z₁ + (F.s₀ + π) + (4 - Z₁ + (F.s₀ + π))) / 2 ∈ Ioo _ _ from
      ⟨by linarith [hX'.lt], by linarith [hX'.lt]⟩)]
  · linarith [hX'.neg _
      (show (4 - Z₁ + (F.s₀ + π) + (Z₁ + (F.s₀ + π) + 2 * π)) / 2 ∈ Ioo _ _ from
      ⟨by linarith [hX'.lt_add], by linarith [hX'.lt_add]⟩)]
  · intro s r hr e hm
    obtain ⟨h2, -⟩ := (F.isBand F.μ).injective (s, r) (F.s₀, 1 / 4) (hr.trans (by norm_num))
      (by norm_num) e
    simp only at h2
    subst h2
    rcases mem_uIcc.1 hm with ⟨-, h3⟩ | ⟨-, h3⟩ <;> linarith [(dipHeight_facts hκ F.s₀ s).1]

variable {κ ν : ℝ} {a₀ δ₀ : ℝ} {q : ℕ} {i : ℤ} {δ : Circle → S} {Z : Set S} {G : ℝ × ℝ → S}
  {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e)
  (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8)

include P hκ hν hκν

/-- **The classes of the second move**: the push fixes the dip and the second basepoint. -/
theorem IsFingerPush.hasMeridianClasses_low
    (h : IsMovePair F dipWave lowWave (graphCircle (F.band F.μ) (dipHeight κ F.s₀))
      (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
    (hdip : ∀ u, e (graphCircle (F.band F.μ) (dipHeight κ F.s₀) u) =
      graphCircle (F.band F.μ) (dipHeight κ F.s₀) u)
    (hzfix : e F.zPoint = F.zPoint)
    (hz : F.zPoint ∉ circleSet (dipFamily F κ) ∪ circleSet (pushedFamily F κ ν e))
    (θ : Gen (dipFamily F κ) (pushedFamily F κ ν e)) :
    ∃ T, HasMeridianClasses F (dipFamily F κ) (pushedFamily F κ ν e) F.zPoint T θ := by
  have := F.isOfType.connectedSpace
  obtain ⟨⟨hfs, hfp⟩, hgs, hgp⟩ := moveHeight_spec κ ν F.s₀
  have hm := fun s => moveHeight_mem hκ hν.le hκν F.s₀ s
  have hband : ∀ x ∈ halfBands F, e x = x := fun x hx => P.apply_eq_self (Or.inl (Or.inr hx))
  have sdip : |dipWave.1| + |dipWave.2| ≤ 1 / 2 := by norm_num [dipWave]
  have slow : |lowWave.1| + |lowWave.2| ≤ 1 / 2 := by norm_num [lowWave]
  have hBimg : dipFamily F κ = fun k => e ∘ dipFamily F κ k := by
    rw [dipFamily, ← waveFamily_comp hband sdip]
    exact congrArg _ (funext fun u => (hdip u).symm)
  obtain ⟨Z₁, -, hX⟩ := exists_isTwoCrossing_loweredHeight κ hν
  have hX' := isTwoCrossing_comp_sub hX (F.s₀ + π)
  set f := dipHeight κ F.s₀
  set g := lowHeight κ ν F.s₀
  have hd₁ : f ((Z₁ + (F.s₀ + π) + (3 / 2 - Z₁ + (F.s₀ + π))) / 2) <
      g ((Z₁ + (F.s₀ + π) + (3 / 2 - Z₁ + (F.s₀ + π))) / 2) :=
    sub_pos.1 (hX'.pos _ ⟨by linarith [hX'.lt], by linarith [hX'.lt]⟩)
  have hd₂ : g ((3 / 2 - Z₁ + (F.s₀ + π) + (Z₁ + (F.s₀ + π) + 2 * π)) / 2) <
      f ((3 / 2 - Z₁ + (F.s₀ + π) + (Z₁ + (F.s₀ + π) + 2 * π)) / 2) :=
    sub_neg.1 (hX'.neg _ ⟨by linarith [hX'.lt_add], by linarith [hX'.lt_add]⟩)
  refine ⟨_, hasMeridianClasses_of_graphs (F := F.transport e P.det_pos) (f := f) (g := g)
    h.isCurveFamily h.isCurveFamily' h.crosses_families
    ((waveFamily_self _ _).trans (funext fun u => (hdip u).symm)) (waveFamily_self _ _) ?_ hfs hgs
    hfp hgp (fun s => (hm s).1) (fun s => (hm s).2.1) hX' hd₁ hd₂ hz ?_ θ⟩
  · intro k hk x hx hmem
    replace hmem : e (F.band F.μ x) ∈
        range (dipFamily F κ k) ∪ range (pushedFamily F κ ν e k) := hmem
    rw [hBimg, pushedFamily, waveFamily_comp hband slow, range_comp, range_comp] at hmem
    rcases hmem with ⟨y, hy, he⟩ | ⟨y, hy, he⟩ <;> rw [e.injective he] at hy
    exacts [band_notMem_wave (F := F) sdip _ hk hx hy, band_notMem_wave (F := F) slow _ hk hx hy]
  · intro s r hr he hmem
    obtain ⟨h2, -⟩ := (F.isBand F.μ).injective (s, r) (F.s₀, 1 / 4) (hr.trans (by norm_num))
      (by norm_num) (e.injective (he.trans hzfix.symm))
    simp only at h2
    subst h2
    rcases mem_uIcc.1 hmem with ⟨-, h3⟩ | ⟨-, h3⟩ <;>
      linarith [(dipHeight_facts hκ F.s₀ s).1, (hm s).2.2]

/-- **A sweep has one degree.**  Counts between the copies that are only where three triangles
of index zero compose, the multiplicities at `z`, `z` and `w` adding up, take the grading at `z`
to that at `w` by one number and twice the multiplicity. -/
theorem IsFingerPush.exists_sweep_degree (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
    (hZ : ∀ r : ℝ, |r| ≤ 1 / 4 → F.band F.μ (F.s₀, r) ∈ Z)
    (hdip : ∀ u, e (graphCircle (F.band F.μ) (dipHeight κ F.s₀) u) =
      graphCircle (F.band F.μ) (dipHeight κ F.s₀) u)
    (h₁ : IsMovePair F 0 dipWave (F.core F.μ) (graphCircle (F.band F.μ) (dipHeight κ F.s₀)))
    (h₂ : IsMovePair F dipWave lowWave (graphCircle (F.band F.μ) (dipHeight κ F.s₀))
      (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
    (h₃ : IsMovePair F lowWave 0 (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))
      (F.core F.μ))
    (hA₀ : Crosses F.lower F.core) (hA₁ : Crosses F.lower (dipFamily F κ))
    (hA₂ : Crosses F.lower (pushedFamily F κ ν e))
    (hspan : ∀ c : C(Circle, S), ∃ i j : Fin (t + 1) → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp c) =
        ∑ k, i k * Circle.degree (u.comp ⟨F.lower k, F.isCurveFamily_lower.continuous k⟩) +
          ∑ k, j k * Circle.degree (u.comp ⟨F.core k, F.isCurveFamily_core.continuous k⟩))
    {Mw Mz : Gen F.lower F.core → ℤ}
    (hMw : ∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x.1 x'.1)
      (μ n : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.wPoint φ n →
          Mw x - Mw x' = μ - 2 * n)
    (hMz : ∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x.1 x'.1)
      (μ n : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.zPoint φ n →
          Mz x - Mz x' = μ - 2 * n)
    {T₁ T₂ T₃ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (τ₁ : Gen F.core (dipFamily F κ)) (τ₂ : Gen (dipFamily F κ) (pushedFamily F κ ν e))
    (τ₃ : Gen (pushedFamily F κ ν e) F.core) {N₀ : ℕ}
    {kz : Gen F.lower F.core → Gen F.lower F.core → ℤ → ZMod 2}
    (hkz : ∀ x v, ∀ n < (N₀ : ℤ), kz x v n ≠ 0 →
      ∃ (v₁ : Gen F.lower (dipFamily F κ)) (v₂ : Gen F.lower (pushedFamily F κ ν e))
        (u₁ : Weighted.Triangle F.lower F.core (dipFamily F κ) T₁ x τ₁ v₁)
        (u₂ : Weighted.Triangle F.lower (dipFamily F κ) (pushedFamily F κ ν e) T₂ v₁ τ₂ v₂)
        (u₃ : Weighted.Triangle F.lower (pushedFamily F κ ν e) F.core T₃ v₂ τ₃ v) (n₁ n₂ n₃ : ℤ),
        IsTriangleMultiplicity F.zPoint u₁.1.1 n₁ ∧ IsTriangleMultiplicity F.zPoint u₂.1.1 n₂ ∧
          IsTriangleMultiplicity F.wPoint u₃.1.1 n₃ ∧ n₁ + n₂ + n₃ = n) :
    ∃ k : ℤ, ∀ x v, ∀ n < (N₀ : ℤ), kz x v n ≠ 0 → Mw v = Mz x + k + 2 * n := by
  have := F.isOfType.t2Space
  have hν8 : ν < 1 / 8 := by linarith
  have hκ' : κ < 1 / 8 := by linarith
  obtain ⟨⟨hfs, hfp⟩, hgs, hgp⟩ := moveHeight_spec κ ν F.s₀
  have hm := fun s => moveHeight_mem hκ hν.le hκν F.s₀ s
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hm s).2.1.trans (by norm_num)
  have hr4 : |(1 / 4 : ℝ)| ≤ 1 / 4 := by norm_num
  have hr4' : |(-(1 / 4) : ℝ)| ≤ 1 / 4 := by norm_num
  obtain ⟨hzfix, hzP⟩ := P.radius_notMem_pushed hκ hν hκν hr4 (hZ _ hr4)
  obtain ⟨-, hwP⟩ := P.radius_notMem_pushed hκ hν hκν hr4' (hZ _ hr4')
  have hzl : F.zPoint ∉ circleSet F.lower := F.notMem_lower (by norm_num)
  have hwl : F.wPoint ∉ circleSet F.lower := F.notMem_lower (by norm_num)
  have hzc : F.zPoint ∉ circleSet F.core := F.notMem_core (by norm_num) (by norm_num)
  have hwc : F.wPoint ∉ circleSet F.core := F.notMem_core (by norm_num) (by norm_num)
  have hzd : F.zPoint ∉ circleSet (dipFamily F κ) := fun hd => by
    have := eq_height_of_mem_waveFamily (by norm_num [dipWave]) hfp
      (fun s => (hm s).1.trans (by norm_num)) (by norm_num) hd
    linarith [(dipHeight_facts hκ F.s₀ F.s₀).1]
  -- the middle families are homotopic to the cores
  have hdeg : ∀ {v : ℝ × ℝ} {γ : Circle → S}, ∀ hW : IsCurveFamily (waveFamily F v γ),
      (∀ (u : C(S, Circle)) (γ' : C(Circle, S)), ⇑γ' = γ → Circle.degree (u.comp γ') =
        Circle.degree (u.comp ⟨F.core F.μ, F.isCurveFamily_core.continuous F.μ⟩)) →
      ∀ k (u : C(S, Circle)), Circle.degree (u.comp ⟨waveFamily F v γ k, hW.continuous k⟩) =
        Circle.degree (u.comp ⟨F.core k, F.isCurveFamily_core.continuous k⟩) := by
    intro v γ hW hγ k u
    rcases eq_or_ne k F.μ with rfl | hk
    · exact hγ u _ (waveFamily_self v γ)
    · exact degree_comp_graphCircle (F.isBand k) (contDiff_wave v).continuous (periodic_wave v)
        rfl (waveFamily_of_ne v γ hk) u
  have hpre₁ : IsPreconnected (circleSet (dipFamily F κ))ᶜ := h₁.preconnected'
  have hs₁ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (dipFamily F κ k) :=
    isSmoothEmbedding_waveFamily (h₁.small'.trans_lt (by norm_num)) h₁.smooth'
  obtain ⟨hj₁, M₁, hM₁⟩ := exists_grading_of_spanned hspan hs₁ h₁.isCurveFamily' hA₁ hpre₁
    (hdeg h₁.isCurveFamily' fun u γ' hγ' =>
      degree_comp_graphCircle (F.isBand F.μ) hfs.continuous hfp rfl hγ' u)
    (fun hd : F.zPoint ∈ _ => hd.elim hzl hzd)
  have hlow : Continuous (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) :=
    ((F.isBand F.μ).isSmoothEmbedding_graph hgs hgp hb1).isEmbedding.continuous
  have hs₂ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (pushedFamily F κ ν e k) :=
    isSmoothEmbedding_waveFamily (h₂.small'.trans_lt (by norm_num)) h₂.smooth'
  obtain ⟨hj₂, M₂, hM₂⟩ := exists_grading_of_spanned hspan hs₂ h₂.isCurveFamily' hA₂
    h₂.preconnected' (hdeg h₂.isCurveFamily' fun u γ' hγ' => by
      obtain ⟨H, hH, h0, h1⟩ := P.exists_pushed_homotopy hq hδ hδ1 hν hν8
      exact (degree_comp_eq_of_homotopy hH (γ := ⟨_, hlow⟩) (γ' := γ') (congrFun h0)
        (fun z => (congrFun h1 z).trans (congrFun hγ'.symm z)) u).trans
        (degree_comp_graphCircle (F.isBand F.μ) hgs.continuous hgp rfl rfl u))
    (fun hd : F.zPoint ∈ _ => hd.elim hzl hzP)
  obtain ⟨hj₀, -⟩ := exists_grading_of_spanned hspan F.isSmoothEmbedding_core F.isCurveFamily_core
    hA₀ F.core_isPreconnected (fun _ _ => rfl) (fun hd : F.zPoint ∈ _ => hd.elim hzl hzc)
  -- the grading of the middle family at `z` is that at `w`
  have hM₂w : ∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ pushedFamily F κ ν e)) x.1 x'.1) (μ n : ℤ),
      IsMaslovIndex (range ∘ F.lower) (range ∘ pushedFamily F κ ν e) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ pushedFamily F κ ν e) F.wPoint φ n →
          M₂ x - M₂ x' = μ - 2 * n := fun x x' φ μ n hμ hn => by
    refine hM₂ x x' φ μ n hμ ((isClassMultiplicity_iff_of_isPreconnected F.isCurveFamily_lower
      h₂.isCurveFamily' (isPreconnected_Icc.image (fun r => F.band F.μ (F.s₀, r))
        ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn) ?_
      (p := F.wPoint) (p' := F.zPoint) ⟨-(1 / 4), ⟨le_rfl, by norm_num⟩, rfl⟩
      ⟨1 / 4, ⟨by norm_num, le_rfl⟩, rfl⟩ φ n).1 hn)
    rintro _ ⟨r, hr, rfl⟩ (hm' | hm')
    · exact F.notMem_lower ((abs_le.2 hr).trans_lt (by norm_num)) hm'
    · exact (P.radius_notMem_pushed hκ hν hκν (abs_le.2 hr) (hZ _ (abs_le.2 hr))).2 hm'
  -- the periodic classes of the third move
  have hwb : F.wPoint ∈ belowCore F κ ν := by
    refine ⟨F.s₀, -(1 / 4), ⟨?_, by norm_num⟩, rfl⟩
    rw [lowHeight, show F.s₀ - (F.s₀ + π) = π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (productHeight_spec κ ν).2.2.int_mul (-1) π, productHeight_pi.2]
    linarith
  obtain ⟨T, hT₁⟩ := hasMeridianClasses_dip hκ hκ' h₁ (fun hd => hd.elim hzc hzd) τ₁
  obtain ⟨T', hT₂⟩ := P.hasMeridianClasses_low hκ hν hκν h₂ hdip hzfix
    (fun hd => hd.elim hzd hzP) τ₂
  have hall := P.hasMeridianClasses_pushed (v := lowWave) hq hδ hδ1 hν hν8
    (by norm_num [lowWave]) (by simp [lowWave]) (fun s => (hm s).2.1.trans (by norm_num))
    (fun s => (hm s).2.2) hwb (hZ _ hr4')
    (band_notMem_belowCore hb1 (s := F.s₀) (r := 1 / 4) ⟨by norm_num, by norm_num⟩) (hZ _ hr4)
  rw [waveFamily_core] at hall
  -- the three moves
  obtain ⟨e₁, he₁⟩ := h₁.exists_cornerDegree waveFamily_core.symm rfl hA₀ hA₁ hzl
    (radius_mem_tunnelOutside (by norm_num) hzc hzd) hT₁ hj₀ hMz hM₁
  obtain ⟨e₂, he₂⟩ := h₂.exists_cornerDegree rfl rfl hA₁ hA₂ hzl
    (radius_mem_tunnelOutside (by norm_num) hzd hzP) hT₂ hj₁ hM₁ hM₂
  obtain ⟨e₃, he₃⟩ := h₃.exists_cornerDegree rfl waveFamily_core.symm hA₂ hA₀ hwl
    (radius_mem_tunnelOutside (by norm_num) hwP hwc) (hall τ₃) hj₂ hM₂w hMw
  refine ⟨e₁ + e₂ + e₃, fun x v n hn hk => ?_⟩
  obtain ⟨v₁, v₂, u₁, u₂, u₃, n₁, n₂, n₃, m₁, m₂, m₃, hsum⟩ := hkz x v n hn hk
  rw [he₃ v₂ v u₃.1.1 n₃ u₃.1.2 m₃, he₂ v₁ v₂ u₂.1.1 n₂ u₂.1.2 m₂,
    he₁ x v₁ u₁.1.1 n₁ u₁.1.2 m₁, ← hsum]
  ring

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
