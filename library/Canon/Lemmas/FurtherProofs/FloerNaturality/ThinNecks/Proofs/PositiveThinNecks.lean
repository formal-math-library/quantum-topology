/-
Short thin necks over a positive path are positive.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.StripChains
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.StripSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.ThinDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.ThinSquares
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.OldThin
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinDegrees

/-!
# Positive paths of thin necks

At a path of structures whose non-constant discs have positive index, the paths of short necks with
a thin pair of circles have this property too.  Otherwise there are discs of index at most zero on
shorter and shorter necks.  Their points on the torus tend to holomorphic strips between the
circles, whose index is not negative, and their points outside tend to a chain of discs of positive
index.  So both indices are zero and the discs are constant.

## Main result

* `FurtherProofs.FloerNaturality.exists_isPositivePath_of_isThinNeck`: the length of the necks.
-/

open MeasureTheory Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open FurtherProofs.NeckTriangles
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : MultiDiagram 3} {N : MultiPlace D} {h R : ℝ} {q : Fin 3 → ℂ} {h0 : 0 < h}
  {h1 : h ≤ 1 / 8} {hq : IsThinMarking h q R} {h01 : (0 : Fin 3) ≠ 1}
  {A : AnalyticData (D.pair 0 1 h01)} {J : D.PathOn} {S : Set (D.Generator 0 1)} {B : ℕ}
  {κ : Type*} [TopologicalSpace κ] [CompactSpace κ] [SeqCompactSpace κ]
  {P : κ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {U : Set AngleTorus}
  (hk : D.k = 1) (hJ : A.IsPath J) (hpos : IsPositivePath (D := D.pair 0 1 h01) S J)
  (hB : HasLowDomainBound (D.pair 0 1 h01) S B)
  (hI : ∀ e, (thinCircles h0 h1 hq).IsDisc 0 1 e → ∀ z, e z ∈ markDiscs q (2 * R) →
    ∀ x, ∀ v : Fin D.d → ℂ, J (stripCoordinate z) x v = Complex.I • v)
  (hP : Continuous P) (hstr : ∀ i, IsTorusStructure (P i))
  (hflat : ∀ i, ∀ z : ℂ, |z.im| < 1 / 4 → ∀ u : ℂ,
    P i (AngleTorus.proj z) u = (Complex.I * u : ℂ))
  (hU : ∀ z : ℂ, |z.im| ≤ 1 / 8 → AngleTorus.proj z ∉ markDiscs q R → U ∈ 𝓝 (AngleTorus.proj z))

include hk hJ hpos hB hI hP hstr hflat hU

/-- Some discs of index at most zero of a sequence of thin necks whose bands shrink are constant. -/
theorem exists_thinDisc_eq {x y : D.Generator 0 1} (hx : x ∈ S) (hy : y ∈ S) {e e' : AngleTorus}
    {he : e ∈ range (thinTriple h 0) ∩ range (thinTriple h 1)}
    {he' : e' ∈ range (thinTriple h 0) ∩ range (thinTriple h 1)} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) {K : ℝ≥0} {r : ℕ → κ}
    {M : ∀ n, ThinNeck N (thinCircles h0 h1 hq) A J U K (b n) (P (r n))}
    (X : ∀ n, (M n).ThinDisc x y he he') :
    ∃ n, (X n).IsConstant := by
  have Y := fun n => ((X n).nonempty_domain (hasOldDiscs_thinCircles h0 h1 hq) le_rfl hk
    (neg_one_le_discIndex_thinCircles h0 h1 hq 0 1 e e') hB hx hy).some
  -- infinitely many discs have the same multiplicity at the neck
  obtain ⟨k₀, hinf⟩ := Finite.exists_infinite_fiber fun n =>
    (⟨(Y n).value, Nat.lt_succ_of_le (Y n).value_le⟩ : Fin (B + 1))
  obtain ⟨φ, hφ, hφk⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hinf))
  have hv := fun n => (Y (φ n)).isNeckStrip (congrArg Fin.val (hφk n))
  -- the squares
  have hU' : ∀ z : ℂ, |z.im| ≤ 1 / 8 → AngleTorus.proj z ∉ markDiscs q R →
      U ∩ (newMap (M 0).small).source ∈ 𝓝 (AngleTorus.proj z) := fun z hz hm =>
    inter_mem (hU z hz hm) ((newMap (M 0).small).open_source.mem_nhds
      (mem_newMap_source_crossNbhd (M 0).shrunk.target (proj_mem_crossNbhd_iff.2 (.inr ⟨0, by
        simpa using hz.trans_lt (by norm_num)⟩))).1)
  obtain ⟨hee, ψ, l, Z, ε, hψ, hε, hZ⟩ := exists_strip_squares hP hstr
    (hasConfinedStrips_thinCircles h0 h1 hq hP hstr hflat
      (I := {s | ∀ x, ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v}) hI hU') hv (fun _ => rfl)
    (hb.comp hφ.tendsto_atTop)
  have hprod : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, ε n < dist z (Z n i)) →
      (X (φ (ψ n))).strip z ∈ (M (φ (ψ n))).split.target ∧
        (M (φ (ψ n))).IsProductAt J z.1 ((X (φ (ψ n))).strip z) := fun n z hz hfar => by
    obtain ⟨h1, h2⟩ := hZ n z hz hfar
    refine ⟨h1, (interior_subset h2 hz.1).elim (fun h3 => ?_) fun h3 =>
      (M (φ (ψ n))).isProductAt_of_eq_I hz.1 h1 (h3 _)⟩
    refine ((M (φ (ψ n))).exists_isProductAt hz.1 h1).2 ⟨h3.1, ?_⟩
    have h4 := h3.2
    rwa [newMap_source _ (M 0).shrunk.target, ← newMap_source _ (M (φ (ψ n))).shrunk.target] at h4
  -- the index of the torus is not negative, so that of the points outside is not positive
  have hτ := (isCrossingDegree_thinCircles h0 h1 hq (by decide : (0 : Fin 3) < 1)).discIndex_eq
  have hle : thinDegree 0 1 e' ≤ thinDegree 0 1 e := by
    have h2 := hee.lift (p := (· ≥ ·)) (thinDegree 0 1) fun p r h =>
      sub_nonneg.1 (h.trans_eq (hτ p r))
    rwa [Relation.reflTransGen_eq_self] at h2
  have hp : AngleTorus.proj 0 = AngleTorus.mk 1 1 := by
    simp [AngleTorus.proj]
  have hone : AngleTorus.mk 1 1 ∈ U := hp ▸ mem_of_mem_nhds (hU 0 (by simp) fun h =>
    disjoint_left.1 ((thinCircles h0 h1 hq).markDiscs_disjoint 0)
      (markDiscs_mono q (le_mul_of_one_le_left hq.pos.le one_le_two) h) ⟨1, hp.symm⟩)
  obtain ⟨n, hxy, hzero, hdom⟩ := exists_outer_domain_eq_zero hP hstr hJ hpos hk hone hx
    ((hb.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop) (fun n => hv (ψ n)) hε hprod
    (fun n => (Y (φ (ψ n))).isWhitneyDisk) (fun n => (Y (φ (ψ n))).isDomain_outer)
    (fun n => (Y (φ (ψ n))).isMaslovIndex)
    (fun n => by linarith [(Y (φ (ψ n))).index_eq, (X (φ (ψ n))).index_le, hτ e e'])
    (fun n => (Y (φ (ψ n))).turnsAs) (N.coord.point_mem 0)
    fun n => (Y (φ (ψ n))).outer_add_shift.trans
      (congrArg (fun k : Fin (B + 1) => ((k : ℕ) : ℤ)) (hφk (ψ n)))
  have heq : thinDegree 0 1 e = thinDegree 0 1 e' := by
    linarith [(Y (φ (ψ n))).index_eq, (X (φ (ψ n))).index_le, hτ e e']
  exact ⟨φ (ψ n), (Y _).isConstant hxy (injOn_thinDegree h0 h1 he he' heq) hdom⟩

/-- The discs of index at most zero on thin necks that are short enough are constant. -/
theorem eventually_thinDisc_eq {x y : D.Generator 0 1} (hx : x ∈ S) (hy : y ∈ S) {e e' : AngleTorus}
    (he : e ∈ range (thinTriple h 0) ∩ range (thinTriple h 1))
    (he' : e' ∈ range (thinTriple h 0) ∩ range (thinTriple h 1)) (K : ℝ≥0) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ (i : κ) (M : ThinNeck N (thinCircles h0 h1 hq) A J U K b (P i))
      (X : M.ThinDisc x y he he'), X.IsConstant := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨b, hb, hb'⟩ := exists_seq_forall_of_frequently hcon
  push Not at hb'
  choose r M X hX using hb'
  obtain ⟨n, hn⟩ := exists_thinDisc_eq hk hJ hpos hB hI hP hstr hflat hU hx hy
    (hb.mono_right nhdsWithin_le_nhds) X
  exact hX n hn

variable (N h0 h1 hq) in
/-- **Short thin necks over a positive path are positive**, for a compact family of structures of
the torus that are flat near the thin circles: there is one length below which every such neck has
this property.  The path is the complex structure when a disc of the torus passes a marked point. -/
theorem exists_isPositivePath_of_isThinNeck (K : ℝ≥0) :
    ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ l ≤ b, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : IsShrunkCoordinate c N.coord l) (i : κ) (X : MarkedSurface (ModelSurface c))
      (A₀ : AnalyticData ((N.pair h01).model hc))
      (A' : AnalyticData (N.thinModel hc (thinCircles h0 h1 hq)))
      (Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace X.Carrier (D.d + 1))),
      IsThinNeck N hc (thinCircles h0 h1 hq) A J U K b (P i) X A₀ A' Q →
        IsPositivePath (D := markedDiagram (N.thinModel hc (thinCircles h0 h1 hq)) X)
          (markedGenerator (N.thinModel hc (thinCircles h0 h1 hq)) X ''
            N.thinGenerators hc (thinCircles h0 h1 hq) S) Q := by
  have : Finite (D.Generator 0 1) := (D.pair 0 1 h01).finite_generator
  let E := range (thinTriple h 0) ∩ range (thinTriple h 1)
  have : Finite E :=
    ((thinCircles h0 h1 hq).isTorusSystem.finite_inter (by decide : (0 : Fin 3) ≠ 1)).to_subtype
  have key := (eventually_all.2 fun x : S => eventually_all.2 fun y : S =>
    eventually_all.2 fun e : E => eventually_all.2 fun e' : E =>
      eventually_thinDisc_eq (N := N) hk hJ hpos hB hI hP hstr hflat hU x.2 y.2 e.2 e'.2 K).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 256))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 key
  refine ⟨δ, hδ, fun b hb l hl c hc i X A₀ A' Q hQ => ?_⟩
  obtain ⟨hdisc, hb0, hb1⟩ := hsub hb
  let M : ThinNeck N (thinCircles h0 h1 hq) A J U K b (P i) :=
    ⟨⟨l, c, hc, hl, by linarith, hstr i, X, A₀, Q, hQ.toIsShortNeck⟩, A', hQ⟩
  refine isPositivePath_of_lowDisc (isClassClosed_marked _ fun x' hx' y' ⟨φ⟩ => ?_) ?_
  · obtain ⟨x, hx, e, he, rfl⟩ := MultiPlace.exists_eq_overGenerator hx'
    obtain ⟨y, e', he', rfl⟩ := exists_eq_overGenerator hc.target
      (disjoint_source_of_shrunk hc N.disjoint) (thinCircles h0 h1 hq).isTorusSystem y'
    exact ⟨y, hpos.mem x hx y (MarkedCircles.HasOldDiscs.nonempty_class
      (hasOldDiscs_thinCircles h0 h1 hq) hk (by decide) rfl rfl φ), e', rfl⟩
  · rintro - ⟨x', hx', rfl⟩ - ⟨y', hy', rfl⟩ X'
    obtain ⟨x, hx, e, he, rfl⟩ := MultiPlace.exists_eq_overGenerator hx'
    obtain ⟨y, hy, e', he', rfl⟩ := MultiPlace.exists_eq_overGenerator hy'
    exact hdisc ⟨x, hx⟩ ⟨y, hy⟩ ⟨e, he⟩ ⟨e', he'⟩ i M X'

end FurtherProofs.FloerNaturality
