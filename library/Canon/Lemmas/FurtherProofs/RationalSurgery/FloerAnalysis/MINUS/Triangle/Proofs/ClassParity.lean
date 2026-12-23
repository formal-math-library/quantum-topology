/-
The configurations over a class of index one of any multiplicity are evenly many.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.EndsBound
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsIncoming
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DegenerationInputs

/-!
# Even configurations over any class of index one

At regular paths every non-constant disc has index at least one, whatever its multiplicities at the
basepoints, and at a regular family every holomorphic triangle has index at least zero.  So when
the triangles of a class of index one have bounded charts they lose at most one disc, of index
one, which leaves a triangle of index zero.  These configurations can be glued, so if they are
finitely many they are evenly many (Ozsváth and Szabó, proof of Theorem 8.12).  Nothing is asked
of the multiplicities at the basepoints.

## Main results

* `FloerAnalysis.MultiAnalyticData.IsRegularPath.isMinusRegular`: regular paths are regular in all
  classes.
* `FloerAnalysis.MultiAnalyticData.IsRegularPath.hasPositiveIndex`: their discs have positive index.
* `FloerAnalysis.MultiAnalyticData.natCast_card_glue_eq_zero`: the parity.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- Orbits of index one with translated discs are equal. -/
theorem MinusDifferential.indexOneDiscs_eq_of_isTranslate {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y : SymmetricProductSpace S d}
    {o o' : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a b J x y}
    {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y o.1.1 ∧
      (o.2 : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) = {w | IsTranslate u w})
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y o'.1.1 ∧
      (o'.2 : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) = {w | IsTranslate u' w})
    (h : IsTranslate u' u) : o = o' := by
  obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq h
  have hw := translate_mem_moduliSpace hu'.1 τ
  rw [hτ] at hw
  obtain ⟨⟨φ, hφ⟩, ⟨A, hA⟩⟩ := o
  obtain ⟨⟨φ', hφ'⟩, ⟨A', hA'⟩⟩ := o'
  obtain rfl : φ = φ' := hu.1.2.snd.1.symm.trans hw.2.snd.1
  obtain rfl : A = A' := hu.2.trans ((IsTranslate.setOf_eq h).trans hu'.2.symm)
  rfl

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A regular path is regular for all classes.** -/
theorem IsRegularPath.isMinusRegular {Δ : MultiAnalyticData D} {hij : i ≠ j}
    {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (h : Δ.IsRegularPath p i j hij P) : (D.pair i j hij).IsMinusRegular p P := by
  intro x y φ u hu hne
  obtain ⟨-, hW, -, hhol⟩ := hu
  exact h.regular h.path x y u ⟨hW, hhol⟩ (exists_apply_ne_apply (Or.inl hW.1) hne)

/-- **The non-constant discs of a regular path have index at least one**, in all classes. -/
theorem IsRegularPath.hasPositiveIndex {Δ : MultiAnalyticData D} {hij : i ≠ j}
    {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hp : 2 < p) (hp' : p ≠ ⊤) (h : Δ.IsRegularPath p i j hij P) : D.HasPositiveIndex i j P :=
  fun x y φ w hw hne μ hμ => (Δ.pairData i j hij).one_le_index_of_isMinusRegular hp hp' h.path
    h.isMinusRegular x y φ w hw hne μ hμ

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK

set_option maxHeartbeats 1600000 in
/-- **The parity over a class.**  When the triangles of a class of index one have bounded charts,
and the configurations over it are finitely many, these are evenly many. -/
theorem natCast_card_glue_eq_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
    (hk : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1)
    [Finite {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = k}]
    (hcharts : ∀ u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      (∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) → ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' (fun _ => K) K (J i j) u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' (fun _ => K) K (J j l) u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' (fun _ => K) K (J i l) u) :
    (Nat.card {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = k} : ZMod 2) = 0 := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := D.transverse i j hij
  have hbc := D.transverse j l hjl
  have hac := D.transverse i l hil
  have hnd := fun q => D.notMem_torus_of_mem (p := q) hij hjl hil
  -- one disc of each orbit
  choose r₁ hr₁ hr₁' using fun (q q' : D.Generator i j) (o : MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j) (J i j) q.1 q'.1) => o.2.2
  choose r₂ hr₂ hr₂' using fun (q q' : D.Generator j l) (o : MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ D.curve j) (range ∘ D.curve l) (J j l) q.1 q'.1) => o.2.2
  choose r₃ hr₃ hr₃' using fun (q q' : D.Generator i l) (o : MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l) (J i l) q.1 q'.1) => o.2.2
  let vert : MinusTriangle.Configurations (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v → Fin 3 :=
    Sum.elim (Sum.elim (fun _ => 2) fun _ => 1) fun _ => 0
  let pt : MinusTriangle.Configurations (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim (Sum.elim (fun t => t.2.2.2.1) fun t => t.2.2.2.1) fun t => t.2.1.2.1
  let dsc : MinusTriangle.Configurations (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim (Sum.elim (fun t => Duality.halfTurn (r₁ x t.1 t.2.1))
      fun t => Duality.halfTurn (r₂ y t.1 t.2.1)) fun t => r₃ t.1 v t.2.2
  have hspec : ∀ t, pt t (vertexPoint (vert t - 1)) = ![v.1, y.1, x.1] (vert t - 1) ∧
      pt t (vertexPoint (vert t - 1)) ≠ pt t (vertexPoint (vert t)) ∧
      dsc t (vertexPoint 2) = pt t (vertexPoint (vert t)) ∧
      dsc t (vertexPoint 0) = ![v.1, y.1, x.1] (vert t) ∧
      ∃ c c', dsc t c ≠ dsc t c' := by
    rintro ((⟨q, o, ψ, a, hA⟩ | ⟨q, o, ψ, a, hA⟩) | ⟨q, ⟨ψ, a, hA⟩, o⟩) <;>
      obtain ⟨hU, -⟩ := id hA
    · obtain ⟨-, hD, hq, -⟩ := hr₁ x q o
      obtain ⟨c, c', hc'⟩ := GLUA.exists_ne_of_isMaslovIndex ha hb hab x.2
        (show IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) o.1.1 1 from o.1.2)
        one_ne_zero hD hq
      exact ⟨hU.apply_vertexPoint _, hU.apply_vertexPoint_ne hnd _,
        ((Duality.isWhitneyDisk_halfTurn hD).1 _ rfl).trans (hU.apply_vertexPoint 2).symm,
        (Duality.isWhitneyDisk_halfTurn hD).2.1 _ rfl, Duality.negDisk c, Duality.negDisk c',
        fun h => hc' ((congrArg (r₁ x q o) (Subtype.ext (neg_neg (c : ℂ)).symm)).trans
          (h.trans (congrArg (r₁ x q o) (Subtype.ext (neg_neg (c' : ℂ))))))⟩
    · obtain ⟨-, hD, hq, -⟩ := hr₂ y q o
      obtain ⟨c, c', hc'⟩ := GLUA.exists_ne_of_isMaslovIndex hb hc hbc y.2
        (show IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) o.1.1 1 from o.1.2)
        one_ne_zero hD hq
      exact ⟨hU.apply_vertexPoint _, hU.apply_vertexPoint_ne hnd _,
        ((Duality.isWhitneyDisk_halfTurn hD).1 _ rfl).trans (hU.apply_vertexPoint 1).symm,
        (Duality.isWhitneyDisk_halfTurn hD).2.1 _ rfl, Duality.negDisk c, Duality.negDisk c',
        fun h => hc' ((congrArg (r₂ y q o) (Subtype.ext (neg_neg (c : ℂ)).symm)).trans
          (h.trans (congrArg (r₂ y q o) (Subtype.ext (neg_neg (c' : ℂ))))))⟩
    · obtain ⟨-, hD, hq, -⟩ := hr₃ q v o
      exact ⟨hU.apply_vertexPoint _, hU.apply_vertexPoint_ne hnd _,
        (hD.1 _ rfl).trans (hU.apply_vertexPoint 0).symm, hD.2.1 _ rfl,
        GLUA.exists_ne_of_isMaslovIndex ha hc hac q.2
          (show IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) o.1.1 1 from o.1.2)
          one_ne_zero hD hq⟩
  have hgl : ∀ t : {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v t = k},
      IsVertexGluable (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (vert t.1) (pt t.1) (dsc t.1) := by
    rintro ⟨(⟨q, o, ⟨c, hc0⟩, a⟩ | ⟨q, o, ⟨c, hc0⟩, a⟩) | ⟨q, ⟨⟨c, hc0⟩, a⟩, o⟩, rfl⟩
    · exact Δ.isVertexGluable_breaking_first hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK he
        (c' := c) hc0 a.2 o.1.2 (hr₁ x q o)
    · exact Δ.isVertexGluable_breaking_second hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK he
        (c' := c) hc0 a.2 o.1.2 (hr₂ y q o)
    · exact Δ.isVertexGluable_breaking_top hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK
        (he i l hil) hc0 a.2 o.1.2 (hr₃ q v o)
  refine natCast_card_eq_zero_of_configurations (A := triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k)
    (ev := Subtype.val) (fun a => ?_) continuous_subtype_val
    (k := fun t => vert t.1) (U := fun t => pt t.1) (D := fun t => dsc t.1) (fun t => ?_)
    (fun t a => ?_) (fun t => (hspec t.1).2.2.1) (fun t a => ?_)
    (fun t => (hspec t.1).2.2.2.2) (fun t t' hk' hU' _ hτ => ?_) hgl fun w => ?_
  · obtain ⟨c, hc⟩ := Δ.exists_chart_regularTriangle (J := ⟨K, hfam⟩) (n := 1) hij hjl hil
      hJij.path hJjl.path hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
      (hfred T hT) (hindex T hT) hreg (by exact_mod_cast hk) a
    let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
      (PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans (Homeomorph.funUnique (Fin 1) ℝ)
    exact ⟨c.trans φ.toOpenPartialHomeomorph, by simpa using hc⟩
  · obtain ⟨R, hR⟩ := (hasLimits_vertexReading (pt t.1) (vert t.1)).atTop _
      (dist_pos.2 (hspec t.1).2.1)
    refine ⟨0, R, fun h => ?_⟩
    have h' := hR 0 R le_rfl
    rw [h] at h'
    exact lt_irrefl _ h'
  · rw [(hspec t.1).1, (a.2.fst).apply_vertexPoint]
  · rw [(hspec t.1).2.2.2.1, (a.2.fst).apply_vertexPoint]
  · obtain ⟨τ, hτ⟩ := hτ
    have hF := GLUB.isTranslate_of_stripCurve_eq (e := id) Function.injective_id hτ
    refine Subtype.ext ?_
    revert hk' hU' hF
    rcases t.1 with ((⟨q, o, ⟨c, hc0⟩, a⟩ | ⟨q, o, ⟨c, hc0⟩, a⟩) | ⟨q, ⟨⟨c, hc0⟩, a⟩, o⟩) <;>
      rcases t'.1 with ((⟨q', o', ⟨c', hc0'⟩, a'⟩ | ⟨q', o', ⟨c', hc0'⟩, a'⟩) |
        ⟨q', ⟨⟨c', hc0'⟩, a'⟩, o'⟩) <;>
      simp only [vert, pt, dsc, Sum.elim_inl, Sum.elim_inr, Fin.reduceEq, false_implies,
        true_implies] <;>
      intro hU' hF
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 2).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 2))
      have hF' := Duality.isTranslate_halfTurn hF
      rw [Duality.halfTurn_halfTurn, Duality.halfTurn_halfTurn] at hF'
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₁ x q o, hr₁' x q o⟩ ⟨hr₁ x q o', hr₁' x q o'⟩ hF'
      obtain ⟨u, hu⟩ := a
      obtain ⟨u', hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 1).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 1))
      have hF' := Duality.isTranslate_halfTurn hF
      rw [Duality.halfTurn_halfTurn, Duality.halfTurn_halfTurn] at hF'
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₂ y q o, hr₂' y q o⟩ ⟨hr₂ y q o', hr₂' y q o'⟩ hF'
      obtain ⟨u, hu⟩ := a
      obtain ⟨u', hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 0).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 0))
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₃ q v o, hr₃' q v o⟩ ⟨hr₃ q v o', hr₃' q v o'⟩ hF
      obtain ⟨u, hu⟩ := a
      obtain ⟨u', hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
  -- a sequence without limit breaks once
  obtain ⟨T', A', h₁, h₂, h₃⟩ := hcharts (fun m => (w m).1) fun m => (w m).2
  have hpab := hJij.hasPositiveIndex hp hp'
  have hpbc := hJjl.hasPositiveIndex hp hp'
  have hpac := hJil.hasPositiveIndex hp hp'
  have huniq : ∀ {q : D.Generator i j} {q' : D.Generator j l} {m : D.Generator i l}
      (c : D.TriClass q q' m), ∃! μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ :=
    fun c => Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac c
  have hzero : ∀ {q : D.Generator i j} {q' : D.Generator j l} {m : D.Generator i l}
      (c : D.TriClass q q' m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Nonempty →
      D.IndexAtLeast c 0 := fun c h => by
    obtain ⟨μ, hμ, -⟩ := huniq c
    exact ⟨μ, hμ, Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij hJjl hJil h hμ⟩
  obtain ⟨φ, hφ, halt⟩ := D.exists_subseq_tendsto_or_breaking_once hij hjl hil
    (fun m => (w m).2)
    (fun z hz => (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    hJij.path.1 hJjl.path.1 hJil.path.1 he h₁ h₂ h₃
    (fun b _ _ _ c => D.IndexAtLeast c (b : ℤ))
    (fun _ _ _ c h => Nat.cast_zero (R := ℤ) ▸ hzero c h)
    (fun b _ _ _ _ _ _ hd h => Nat.cast_succ (R := ℤ) b ▸ h.spliceFirst hij hjl hil hpab hd)
    (fun b _ _ _ _ _ _ hd h => Nat.cast_succ (R := ℤ) b ▸ h.spliceSecond hij hjl hil hpbc hd)
    (fun b _ _ _ _ _ _ hd h => Nat.cast_succ (R := ℤ) b ▸ h.spliceThird hij hjl hil hpac hd)
    (fun b hb' => by
      obtain ⟨ν, hν, hle⟩ := hb'
      obtain rfl : ν = 1 := (huniq k).unique hν hk
      exact_mod_cast hle)
  rcases halt with ⟨U, hU, hlim⟩ | ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩ |
    ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩ | ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩
  · exact Or.inl ⟨⟨U, hU⟩, φ, hφ, tendsto_subtype_rng.2 hlim⟩
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab d
    obtain ⟨ν, hν, hν0⟩ := hzero c ⟨U, hU⟩
    have hρ1 := hpab _ _ d w' hw' (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) ⟨z, hz⟩) ρ hρ
    have hsum : ρ + ν = 1 := (huniq k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hρ hν) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    let o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve i)
        (range ∘ D.curve j) (J i j) x.1 q.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inl (.inl ⟨q, o, ⟨⟨c, hν⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ, fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq (Duality.isTranslate_halfTurn
      (show r₁ x q o ∈ {w'' | IsTranslate w' w''} from
        show r₁ x q o ∈ (o.2 : Set _) from by rw [hr₁' x q o]; exact IsTranslate.refl _))
    filter_upwards [hnear τ ε hε] with m hm
    simp only [vert, pt, dsc, Sum.elim_inl, ← hτ, GLUB.translate_stripPointIn]
    exact hm
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc d
    obtain ⟨ν, hν, hν0⟩ := hzero c ⟨U, hU⟩
    have hρ1 := hpbc _ _ d w' hw' (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) ⟨z, hz⟩) ρ hρ
    have hsum : ρ + ν = 1 := (huniq k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hρ hν) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    let o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve j)
        (range ∘ D.curve l) (J j l) y.1 q.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inl (.inr ⟨q, o, ⟨⟨c, hν⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ, fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq (Duality.isTranslate_halfTurn
      (show r₂ y q o ∈ {w'' | IsTranslate w' w''} from
        show r₂ y q o ∈ (o.2 : Set _) from by rw [hr₂' y q o]; exact IsTranslate.refl _))
    filter_upwards [hnear τ ε hε] with m hm
    simp only [vert, pt, dsc, Sum.elim_inl, Sum.elim_inr, ← hτ, GLUB.translate_stripPointIn]
    exact hm
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hc hac d
    obtain ⟨ν, hν, hν0⟩ := hzero c ⟨U, hU⟩
    have hρ1 := hpac _ _ d w' hw' (exists_apply_ne_apply (Or.inl hw'.2.choose.1) ⟨z, hz⟩) ρ hρ
    have hsum : ν + ρ = 1 := (huniq k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac hν hρ) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    let o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve i)
        (range ∘ D.curve l) (J i l) q.1 v.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inr ⟨q, ⟨⟨c, hν⟩, ⟨U, hU⟩⟩, o⟩, hsp⟩, φ, hφ, fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show r₃ q v o ∈ {w'' | IsTranslate w' w''} from
        show r₃ q v o ∈ (o.2 : Set _) from by rw [hr₃' q v o]; exact IsTranslate.refl _)
    filter_upwards [hnear τ ε hε] with m hm
    simp only [vert, pt, dsc, Sum.elim_inr, ← hτ, GLUB.translate_stripPointIn]
    exact hm

end MultiAnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis
