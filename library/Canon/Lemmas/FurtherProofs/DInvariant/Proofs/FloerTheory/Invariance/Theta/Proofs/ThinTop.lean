import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Signs.Marked.MoveTriple
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.Loops
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.Zone
import Canon.Lemmas.FloerTheory.Invariance.Theta.Proofs.ThinLenses
import Canon.Lemmas.FloerTheory.Invariance.Theta.Proofs.TopCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.IsotopyInvariance
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.SlideCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Proofs.BaseSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.TriangleLaws

/-!
# A top generator among finitely many systems

If one of finitely many systems has zero signed hat differential at generic paths, one of them
has this arbitrarily near the complex structure in every generic set of paths, so it can be chosen
before the paths.  At a generator of top degree it then has a signed cycle of every multiplicity.
The rising zeros of a thin slide are of top degree, so the middle pair of a thin slide has such a
system, as isotopies keep the signed hat groups (Ozsváth and Szabó, Lemma 9.4, with signs).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Theta.exists_system_signedDiscs_eq_zero_of_top`: from
  finitely many systems.
* `FurtherProofs.DInvariant.FloerTheory.Theta.eventually_signedDiscs_thinTop_eq_zero`: the middle
  pairs of thin slides.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)

open FarFloer.Signs (SlideFrame IsThinParam thinFamily thinTop moveTriple toBasedDiagram
  toBasedData)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Theta

open _root_.FloerTheory _root_.FloerTheory.Theta

/-- **A system with a top cycle.**  If at generic paths one of finitely many systems has zero
signed hat differential, some system makes a generator of top degree with periodic classes of all
jumps a signed cycle of every multiplicity at good paths in every generic set and every
neighbourhood of the complex structure. -/
theorem exists_system_signedDiscs_eq_zero_of_top {N : ℕ} {D : MultiDiagram N} {j l : Fin N}
    {p : ENNReal} [Fact (1 ≤ p)] (Δ : MultiAnalyticData D) (hk : D.k = 1) (m : Fin D.k)
    (hjl : j ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : (D.pair j l hjl).IsAdmissible)
    {θ : D.Generator j l}
    (hjumps : ∀ n : Fin D.d → ℤ, ∃ (π : WhitneyClass (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) θ.1 θ.1) (g : D.Surface → ℤ),
      IsDomain (range ∘ D.curve j) (range ∘ D.curve l) π g ∧
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) π 0 ∧ (∀ i, g (D.w i) = 0) ∧
      ∀ k t, (∀ i, D.curve j k (Circle.exp t) ∉ range (D.curve l i)) →
        HasJump g (D.curve j k) t (n k))
    (htop : ∀ y : D.Generator j l, ∃ (ψ : WhitneyClass (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) θ.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
        IsWFree (range ∘ D.curve j) (range ∘ D.curve l) D.w ψ ∧ 0 ≤ μ)
    {W : Set (FarFloer.Based.Systems (toBasedData (Δ.pairData j l hjl)))} (hW : W.Finite)
    (hzero : (Δ.pairData j l hjl).HoldsForGenericPath fun J =>
      ∃ o ∈ W, FarFloer.Based.hatSigned (A := toBasedData (Δ.pairData j l hjl)) o J = 0) :
    ∃ obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)),
      ∀ Good, (Δ.pairData j l hjl).HoldsForGenericPath Good →
      ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
        ∃ P ∈ O, Δ.IsGoodPath p j l hjl P ∧ Good P ∧
          ∀ (y : D.Generator j l) (k : ℤ),
            TriangleLevels.signedDiscs obc P (D.w m) θ y k = 0 := by
  classical
  have : Subsingleton (Fin (D.pair j l hjl).k) := Fin.subsingleton_iff_le_one.2 hk.le
  obtain ⟨l', w, hw⟩ := (Δ.pairData j l hjl).exists_range_eq_marked
  -- a system with zero hat differential makes the top a cycle
  have hcyc : ∀ o ∈ W, ∀ P, Δ.IsGoodPath p j l hjl P →
      FarFloer.Based.hatSigned (A := toBasedData (Δ.pairData j l hjl)) o P = 0 →
      ∀ (y : D.Generator j l) (k : ℤ),
        TriangleLevels.signedDiscs o P (D.w m) θ y k = 0 := by
    intro o _ P hP h0 y k
    refine weightCount_eq_zero_of_top (D := D.pair j l hjl) (A := Δ.pairData j l hjl) o m
      (fun y t n hn => multiplicity_nonpos_of_top (D := D.pair j l hjl) hjumps htop m t.1.2 hn)
      (fun y t n hn => Δ.disc_nonneg_basepoint m hjl hP.path θ y t n hn)
      (fun y => (Δ.pairData j l hjl).finite_levelDisc hp hp' hP.path hP.isMinusRegular hk m hw
        (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ) (mem_univ θ) (mem_univ y) 0)
      (fun y => ?_) y k
    have h := DFunLike.congr_fun (LinearMap.congr_fun h0
      (Finsupp.single (⟨θ, mem_univ _⟩ : ↥(univ : Set (D.pair j l hjl).Generator)) 1))
      ⟨y, mem_univ y⟩
    exact (FarFloer.Based.hatSigned_single_apply (A := toBasedData (Δ.pairData j l hjl)) o P
      ⟨θ, mem_univ _⟩ ⟨y, mem_univ y⟩).symm.trans h
  by_contra! hno
  choose Good hGood O hO hbad using hno
  have := hW.to_subtype
  obtain ⟨U, hU, hd, h⟩ := (Δ.pairData j l hjl).holdsForGenericPath_forall (ι := Option ↥W)
    (P := fun i J => i.elim
      (Δ.IsGoodPath p j l hjl J ∧
        ∃ o ∈ W, FarFloer.Based.hatSigned (A := toBasedData (Δ.pairData j l hjl)) o J = 0)
      fun o => Good o J)
    fun i => by
      rcases i with _ | o
      · obtain ⟨U, hU, hd, h⟩ := (Δ.pairData j l hjl).holdsForGenericPath_forall (ι := Bool)
          (P := fun b => cond b (Δ.IsGoodPath p j l hjl) fun J =>
            ∃ o ∈ W, FarFloer.Based.hatSigned (A := toBasedData (Δ.pairData j l hjl)) o J = 0)
          (Bool.forall_bool.2 ⟨hzero, Δ.holdsForGenericPath_isGoodPath hp hp' hjl hadm⟩)
        exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩
      · exact hGood o
  obtain ⟨P, hP, -, hPall⟩ :=
    (Δ.pairData j l hjl).toNearlySymmetricData.exists_generic_near_complexStructure
      (P := fun J => ∀ i : Option ↥W, i.elim
        (Δ.IsGoodPath p j l hjl J ∧
          ∃ o ∈ W, FarFloer.Based.hatSigned (A := toBasedData (Δ.pairData j l hjl)) o J = 0)
        fun o => Good o J)
      ⟨U, hU, hd, h⟩ ((biInter_mem hW).2 fun o _ => hO o)
  obtain ⟨hgood, o, ho, h0⟩ := hPall none
  obtain ⟨y, k, hyk⟩ := hbad o P (mem_iInter₂.1 hP o ho) hgood (hPall (some ⟨o, ho⟩))
  exact hyk (hcyc o ho P hgood h0 y k)

/-- **The rising zeros of a thin slide are a signed cycle of every multiplicity** for small
parameters, when their pair is admissible. -/
theorem eventually_signedDiscs_thinTop_eq_zero {D : PointedDiagram} {K : Set D.Surface}
    {B : SlideFrame D.Surface D.d K} {a : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hwK : range D.w ⊆ K) (hk : D.k = 1) (m : Fin D.k) {p : ENNReal} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
      ∀ (hcore : IsDiagramFamily D B.coreCurve) (hc : IsDiagramFamily D (thinFamily B ν η))
        (hab : CurveFamily.Crosses a B.coreCurve)
        (hbc : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
        (hac : CurveFamily.Crosses a (thinFamily B ν η))
        (h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅),
        (withCircles hcore hc hbc).IsAdmissible →
        ∀ (Δ : MultiAnalyticData (moveTriple ha hcore hc hab hbc hac h3))
          (θ : (moveTriple ha hcore hc hab hbc hac h3).Generator 1 2),
          θ.1 = SymmetricProductSpace.mk (thinTop B ν η) →
          ∃ obc : CoherentOrientation
              {P : (moveTriple ha hcore hc hab hbc hac h3).PathOn |
                (Δ.pairData 1 2 (by decide)).IsPath P}
              (torus (range ∘ (moveTriple ha hcore hc hab hbc hac h3).curve 1))
              (torus (range ∘ (moveTriple ha hcore hc hab hbc hac h3).curve 2)),
            ∀ Good : (moveTriple ha hcore hc hab hbc hac h3).PathOn → Prop,
              (Δ.pairData 1 2 (by decide)).HoldsForGenericPath Good →
            ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
              ∃ P ∈ O, Δ.IsGoodPath p 1 2 (by decide) P ∧ Good P ∧
                ∀ (y : (moveTriple ha hcore hc hab hbc hac h3).Generator 1 2) (k : ℤ),
                  TriangleLevels.signedDiscs obc P (D.w m) θ y k = 0 := by
  obtain ⟨ν₀, hν₀, H⟩ := Slide.exists_offZone (B := B) (finite_range D.w)
    (fun y hy l hl => by
      obtain ⟨t, rfl⟩ := (B.range_coreCurve l).subset hl
      exact B.isBandFamily_shell.notMem l _ (by simp) (hwK hy))
    (disjoint_left.2 fun y hy ⟨z, hz, e⟩ => disjoint_left.1 B.disjoint_avoid
      (mem_image_of_mem _ (FarFloer.Signs.segment_subset_window B hz)) (e ▸ hwK hy))
  filter_upwards [eventually_exists_class_thinTop (B := B)
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint) haA hwK,
    Ioo_mem_nhdsGT hν₀] with ν hν hνIoo
  filter_upwards [hν, H ν hνIoo] with η ⟨P, hη⟩ hz
  refine ⟨P, fun hcore hc hab hbc hac h3 hadm Δ θ hθ => ?_⟩
  obtain ⟨hO, hpants, hband⟩ := hz P
  have hjumps : ∀ n : Fin D.d → ℤ,
      ∃ (π : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ thinFamily B ν η)) θ.1 θ.1)
        (g : D.Surface → ℤ), IsDomain (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) π g ∧
        IsMaslovIndex (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) π 0 ∧
        (∀ i, g (D.w i) = 0) ∧
        ∀ k t, (∀ i, B.coreCurve k (Circle.exp t) ∉ range (thinFamily B ν η i)) →
          HasJump g (B.coreCurve k) t (n k) := fun n =>
    let ⟨φ, f, h1, h2, h3, h4⟩ :=
      (Slide.exists_loop_thin P hcore hc (θ := θ.1) θ.2.1 θ.2.2 hO hpants hband n).1
    ⟨φ, f, h1, h2, fun i => h3 _ (mem_range_self i), h4⟩
  have hconst : IsSmoothCircleIsotopy (range D.w) B.coreCurve B.coreCurve :=
    ⟨fun i q => B.coreCurve i q.2, fun i => (hcore.isSmoothEmbedding i).contMDiff.comp
      contMDiff_snd, rfl, rfl, fun _ _ => ⟨fun i => ⟨hcore.isSmoothEmbedding i, disjoint_left.2
        fun q hq ⟨r, hr⟩ => hcore.w_notMem r (hr ▸ mem_iUnion.2 ⟨i, hq⟩)⟩, hcore.disjoint⟩⟩
  have : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  have htamed := FarFloer.Signs.hasTamedTriangleSystems
  obtain ⟨W, hW, hzero⟩ := FarFloer.Based.exists_systems_hatSigned_eq_zero_thin
    (D := toBasedDiagram D) P hwK
    ⟨hcore.isSmoothEmbedding, hcore.disjoint, hcore.w_notMem, hcore.component⟩
    ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩ hbc
    (fun c hc' hxc hadm' hmove => (FarFloer.Based.hasSameHatGroups_of_isotopic
      FarFloer.Based.hasHatSignedEnds
      (fun Δ _ => FarFloer.Based.hasTamedTriangleBase_of_tamed htamed Δ (by decide) (by decide)
        (by decide))
      (fun _ Δ _ => FarFloer.Based.hasTamedTriangleBase_of_tamed htamed Δ (by decide) (by decide)
        (by decide))
      (D := toBasedDiagram (withCircles hcore hc hbc)) hadm
      ⟨hcore.isSmoothEmbedding, hcore.disjoint, hcore.w_notMem, hcore.component⟩
      ⟨hc'.isSmoothEmbedding, hc'.disjoint, hc'.w_notMem, hc'.component⟩ hxc hadm' hconst hmove).1)
    (toBasedData (D := withCircles hcore hc hbc) (Δ.pairData 1 2 (by decide)))
  exact exists_system_signedDiscs_eq_zero_of_top
    (D := moveTriple ha hcore hc hab hbc hac h3) (j := 1) (l := 2) Δ hk m (by decide) hp hp' hadm
    (θ := θ) hjumps (hη hcore hc hbc θ hθ) (W := W) hW hzero

end FurtherProofs.DInvariant.FloerTheory.Theta

end
