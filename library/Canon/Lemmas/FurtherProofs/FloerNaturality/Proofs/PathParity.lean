/-
The configurations of a regular homotopy over a class of index zero of any multiplicity.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyPathPoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConvergingEnergy
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.LowClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.LowRegular
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.PathVertexGluing

/-!
# Parity along a regular homotopy

Let a path of families over the triangle join two families and be regular with the time up to the
multiplicity `b`.  Over a class of index zero and multiplicity at most `b` the triangles of the two
families and the configurations of a disc of index one next to a triangle of index minus one of the
path are evenly many, once they are finitely many (Ozsváth and Szabó, Proposition 8.13).  Nothing
else is asked of the multiplicities at the basepoint, and nothing of the diagram.

## Main results

* `FurtherProofs.FloerNaturality.IsRegularHomotopy.neg_one_le_index`: the index along the path.
* `FurtherProofs.FloerNaturality.natCast_card_pathGlue_add_eq_zero`: the parity.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {b : ℤ} {T : ℝ} {K K' : D.FamilyOn}
  {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}

section Index

variable {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hH : IsRegularHomotopy Δ p i j l Jab Jbc Jac b T K K' H)

include hij hjl hil hp hp' hab hbc hac hH

/-- The triangles of the path of multiplicity at most `b` have index at least minus one. -/
theorem IsRegularHomotopy.neg_one_le_index (hk : MultiplicityLE b k) {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ)
    (a : pathModuli H k) : -1 ≤ μ := by
  by_contra hlt
  exact hlt (Δ.neg_one_le_index_of_mem_path hij hjl hil hab hbc hac hH.isTriangleFamily
    hH.contDiffOn hp hp' (Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T)
    (Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' T) hμ
    (hH.surjective x y v k μ hμ (by omega) hk) a)

/-- Those of index minus one are isolated. -/
theorem IsRegularHomotopy.discreteTopology (hk : MultiplicityLE b k)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k (-1)) :
    DiscreteTopology (pathModuli H k) :=
  Δ.discreteTopology_pathModuli hij hjl hil hab hbc hac hH.isTriangleFamily hH.contDiffOn
    hH.continuous hp hp' (Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T)
    (Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' T) hμ
    (hH.surjective x y v k (-1) hμ (by norm_num) hk) rfl

/-- Those of negative index lie at times strictly inside the interval, when the two families are
regular up to the same multiplicity. -/
theorem IsRegularHomotopy.time_mem_Ioo {T₀ T₁ : ℝ}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T₀ K)
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T₁ K')
    (hreg : IsRegularUpTo p i j l b K) (hreg' : IsRegularUpTo p i j l b K')
    (hk : MultiplicityLE b k) {μ : ℤ} (hneg : μ < 0)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ)
    (a : pathModuli H k) : a.1.1 ∈ Ioo (0 : ℝ) 1 := by
  constructor <;> refine lt_of_not_ge fun hle => hneg.not_ge ?_
  · exact hreg.index_nonneg Δ hij hjl hil hab hbc hac hK hp hp'
      ⟨_, (triangleModuli_congr (hH.eq_start _ hle) k).subset a.2⟩ hk hμ
  · exact hreg'.index_nonneg Δ hij hjl hil hab hbc hac hK' hp hp'
      ⟨_, (triangleModuli_congr (hH.eq_end _ hle) k).subset a.2⟩ hk hμ

end Index

variable {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {b₀ : ℕ} (hH : IsRegularHomotopy Δ p i j l (J i j) (J j l) (J i l) b₀ T K K' H)

include hp hp' hJij hJjl hJil hH

set_option maxHeartbeats 1600000 in
/-- **The parity along a regular homotopy.**  The triangles of the two families in a class of index
zero and the configurations over it are evenly many. -/
theorem natCast_card_pathGlue_add_eq_zero [Subsingleton (Fin D.k)] (m₀ : Fin D.k) {T₀ T₁ : ℝ}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T₀ K)
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T₁ K')
    (hreg : IsRegularUpTo p i j l (b₀ : ℤ) K) (hreg' : IsRegularUpTo p i j l (b₀ : ℤ) K')
    (hk : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
    (hkb : MultiplicityLE b₀ k)
    [Finite {t // pathGlue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) H x y v t = k}]
    [Finite (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k)]
    [Finite (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k)] :
    (Nat.card {t // pathGlue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) H x y v t = k} : ZMod 2) +
      (Nat.card (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) +
        Nat.card (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k)) = 0 := by
  classical
  obtain ⟨nE, e, he⟩ := Δ.exists_isStripTarget
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have hab' := hJij.path
  have hbc' := hJjl.path
  have hac' := hJil.path
  have hfred := Δ.hasTriangleFredholm hij hjl hil hab' hbc' hac' hp hp' T
  have hindex := Δ.hasTriangleFredholmIndex hij hjl hil hab' hbc' hac' hp hp' T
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
  let vert : PathConfigurations (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) H x y v → Fin 3 :=
    Sum.elim (Sum.elim (fun _ => 2) fun _ => 1) fun _ => 0
  let pt : PathConfigurations (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) H x y v →
      ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim (Sum.elim (fun t => t.2.2.2.1) fun t => t.2.2.2.1) fun t => t.2.1.2.1
  let dsc : PathConfigurations (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) H x y v →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim (Sum.elim (fun t => Duality.halfTurn (r₁ x t.1 t.2.1))
      fun t => Duality.halfTurn (r₂ y t.1 t.2.1)) fun t => r₃ t.1 v t.2.2
  have hspec : ∀ t, (pt t).2 (vertexPoint (vert t - 1)) = ![v.1, y.1, x.1] (vert t - 1) ∧
      (pt t).2 (vertexPoint (vert t - 1)) ≠ (pt t).2 (vertexPoint (vert t)) ∧
      dsc t (vertexPoint 2) = (pt t).2 (vertexPoint (vert t)) ∧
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
  have hgl : ∀ t : {t // pathGlue (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) (J i j) (J j l) (J i l) H x y v t = k},
      IsPathVertexGluable (pathModuli H k) (pt t.1).1 (vert t.1) (pt t.1).2 (dsc t.1) := by
    rintro ⟨(⟨q, o, ⟨c, hc0⟩, a⟩ | ⟨q, o, ⟨c, hc0⟩, a⟩) | ⟨q, ⟨⟨c, hc0⟩, a⟩, o⟩, rfl⟩
    · exact isPathVertexGluable_first Δ he hp hp' hij hjl hil hJij hJjl hJil hH.isTriangleFamily
        hH.contDiffOn hfred hindex hc0 a.2 (hH.surjective _ _ _ c (-1) hc0 (by norm_num)
          (MultiplicityLE.of_spliceFirst Δ hij hab' hkb ⟨_, hr₁ x q o⟩) a) o.1.2 (hr₁ x q o)
    · exact isPathVertexGluable_second Δ he hp hp' hij hjl hil hJij hJjl hJil hH.isTriangleFamily
        hH.contDiffOn hfred hindex hc0 a.2 (hH.surjective _ _ _ c (-1) hc0 (by norm_num)
          (MultiplicityLE.of_spliceSecond Δ hjl hbc' hkb ⟨_, hr₂ y q o⟩) a) o.1.2 (hr₂ y q o)
    · exact isPathVertexGluable_third Δ he hp hp' hij hjl hil hJij hJjl hJil hH.isTriangleFamily
        hH.contDiffOn hfred hindex hc0 a.2 (hH.surjective _ _ _ c (-1) hc0 (by norm_num)
          (MultiplicityLE.of_spliceThird Δ hil hac' hkb ⟨_, hr₃ q v o⟩) a) o.1.2 (hr₃ q v o)
  choose Φ hΦ hex huniq using hgl
  -- the triangles are not constant in the coordinates of their vertices
  have hnc : ∀ t, ∃ s r, (pt t).2 (vertexReading (vert t) s r) ≠
      (pt t).2 (vertexPoint (vert t - 1)) := fun t => by
    obtain ⟨R, hR⟩ := (hasLimits_vertexReading (pt t).2 (vert t)).atTop _
      (dist_pos.2 (hspec t).2.1)
    refine ⟨0, R, fun h => ?_⟩
    have h' := hR 0 R le_rfl
    rw [h] at h'
    exact lt_irrefl _ h'
  -- configurations with the same pieces are equal
  have hsame : ∀ t t' : {t // pathGlue (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) (J i j) (J j l) (J i l) H x y v t = k}, (pt t.1).1 = (pt t'.1).1 →
      vert t.1 = vert t'.1 → (pt t.1).2 = (pt t'.1).2 →
      (∃ σ : ℝ, ∀ s r, dsc t.1 (GLUB.stripPointIn s r) = dsc t'.1 (GLUB.stripPointIn s (r - σ))) →
      t = t' := by
    intro t t' hτ hv hU htr
    obtain ⟨σ, hσ⟩ := htr
    have hF := GLUB.isTranslate_of_stripCurve_eq (e := id) Function.injective_id hσ
    refine Subtype.ext ?_
    revert hv hU hF hτ
    rcases t.1 with ((⟨q, o, ⟨c, hc0⟩, a⟩ | ⟨q, o, ⟨c, hc0⟩, a⟩) | ⟨q, ⟨⟨c, hc0⟩, a⟩, o⟩) <;>
      rcases t'.1 with ((⟨q', o', ⟨c', hc0'⟩, a'⟩ | ⟨q', o', ⟨c', hc0'⟩, a'⟩) |
        ⟨q', ⟨⟨c', hc0'⟩, a'⟩, o'⟩) <;>
      simp only [vert, pt, dsc, Sum.elim_inl, Sum.elim_inr, Fin.reduceEq, false_implies,
        true_implies, implies_true] <;>
      intro hτ hU' hF
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 2).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 2))
      have hF' := Duality.isTranslate_halfTurn hF
      rw [Duality.halfTurn_halfTurn, Duality.halfTurn_halfTurn] at hF'
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₁ x q o, hr₁' x q o⟩ ⟨hr₁ x q o', hr₁' x q o'⟩ hF'
      obtain ⟨⟨τ, u⟩, hu⟩ := a
      obtain ⟨⟨τ', u'⟩, hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : τ = τ' := hτ
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 1).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 1))
      have hF' := Duality.isTranslate_halfTurn hF
      rw [Duality.halfTurn_halfTurn, Duality.halfTurn_halfTurn] at hF'
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₂ y q o, hr₂' y q o⟩ ⟨hr₂ y q o', hr₂' y q o'⟩ hF'
      obtain ⟨⟨τ, u⟩, hu⟩ := a
      obtain ⟨⟨τ', u'⟩, hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : τ = τ' := hτ
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 0).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 0))
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₃ q v o, hr₃' q v o⟩ ⟨hr₃ q v o', hr₃' q v o'⟩ hF
      obtain ⟨⟨τ, u⟩, hu⟩ := a
      obtain ⟨⟨τ', u'⟩, hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : τ = τ' := hτ
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
  refine natCast_card_path_ends_eq_zero (X := SymmetricProductSpace D.Surface D.d) hH.eq_start
    hH.eq_end (Δ.exists_realChart_path hij hjl hil hab' hbc' hac' hH.isTriangleFamily hH.contDiffOn
      hH.continuous hp hp' hfred hindex hk (hH.surjective x y v k 0 hk le_rfl hkb) rfl)
    (τ₀ := fun t => (pt t.1).1) (fun t => ?_)
    (P := fun t => vert t.1) (U := fun t => (pt t.1).2)
    (f := fun t s r => dsc t.1 (GLUB.stripPointIn s r))
    (z := fun t => dsc t.1 (vertexPoint 0))
    (fun t a => ?_) (fun t a => ?_) (fun t => hnc t.1) (fun t => ?_)
    (fun t => (dsc t.1).continuous.comp GLUB.continuous_stripPointIn)
    (fun t => GLUB.exists_stripCurve_ne (e := id) Function.injective_id (hspec t.1).2.2.2.2 _)
    hΦ hex huniq (fun t t' hne => ?_) (fun w s hs => ?_)
  · rcases t with ⟨(⟨q, o, ⟨c, hc0⟩, a⟩ | ⟨q, o, ⟨c, hc0⟩, a⟩) | ⟨q, ⟨⟨c, hc0⟩, a⟩, o⟩, rfl⟩
    · exact hH.time_mem_Ioo hij hjl hil hp hp' hab' hbc' hac' hK hK' hreg hreg'
        (MultiplicityLE.of_spliceFirst Δ hij hab' hkb ⟨_, hr₁ x q o⟩) (by norm_num) hc0 a
    · exact hH.time_mem_Ioo hij hjl hil hp hp' hab' hbc' hac' hK hK' hreg hreg'
        (MultiplicityLE.of_spliceSecond Δ hjl hbc' hkb ⟨_, hr₂ y q o⟩) (by norm_num) hc0 a
    · exact hH.time_mem_Ioo hij hjl hil hp hp' hab' hbc' hac' hK hK' hreg hreg'
        (MultiplicityLE.of_spliceThird Δ hil hac' hkb ⟨_, hr₃ q v o⟩) (by norm_num) hc0 a
  · rw [(hspec t.1).1, (a.2.fst).apply_vertexPoint]
  · rw [(hspec t.1).2.2.2.1, (a.2.fst).apply_vertexPoint]
  · exact (hspec t.1).2.2.1 ▸ hasLimits_stripPointIn _
  · -- configurations that differ are apart
    by_cases hτ : (pt t.1).1 = (pt t'.1).1
    swap
    · refine ⟨|(pt t.1).1 - (pt t'.1).1| / 3,
        div_pos (abs_pos.2 (sub_ne_zero.2 hτ)) (by norm_num), fun a h₁ h₂ _ => hτ ?_⟩
      have := abs_sub_le (pt t.1).1 a.1.1 (pt t'.1).1
      rw [abs_sub_comm (pt t.1).1 a.1.1] at this
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))
    obtain ⟨ε, hε, h⟩ := exists_forall_not_isNearVertex_configuration
      (ev := fun a : pathModuli H k => a.1.2) (U := (pt t.1).2)
      (U' := (pt t'.1).2) (D := dsc t.1) (D' := dsc t'.1)
      (k := vert t.1) (k' := vert t'.1) (hnc t.1) (hspec t.1).2.2.1
      (hspec t'.1).2.2.1 (fun a => by rw [(hspec t.1).2.2.2.1, (a.2.fst).apply_vertexPoint])
      (fun a => by rw [(hspec t'.1).2.2.2.1, (a.2.fst).apply_vertexPoint]) (hspec t.1).2.2.2.2
      (hspec t'.1).2.2.2.2 fun hv hU _ htr => hne (hsame t t' hτ hv hU htr)
    exact ⟨ε, hε, fun a _ _ => h a⟩
  -- a sequence at bounded times without limit breaks once
  have hKs : Tendsto (fun n => H (w n).1.1) atTop (𝓝 (H s)) := (hH.continuous.tendsto s).comp hs
  have hF := fun n => hH.isTriangleFamily (w n).1.1
  obtain ⟨A, hA⟩ := exists_energy_bound_class_of_tendsto Δ G hij hjl hil (fun _ => hab')
    (fun _ => hbc') (fun _ => hac') hab' hbc' hac' hF (hH.isTriangleFamily s) hKs k
  have hpab := hJij.hasPositiveIndex hp hp'
  have hpbc := hJjl.hasPositiveIndex hp hp'
  have hpac := hJil.hasPositiveIndex hp hp'
  have hlow : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H s) ψ).Nonempty →
      MultiplicityLE b₀ ψ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → -1 ≤ μ :=
    fun _ _ _ _ _ ⟨u, hu⟩ hle hμ =>
      hH.neg_one_le_index hij hjl hil hp hp' hab' hbc' hac' hle hμ ⟨(s, u), hu⟩
  obtain ⟨T', A', h₁, h₂, h₃⟩ := exists_isBoundedChart_of_tendsto Δ hij hjl hil hab' hbc' hac' hF
    (hH.isTriangleFamily s) hKs he hpab hpbc hpac hlow m₀ G (u := fun n => (w n).1.2)
    (ψ := fun _ => k) (fun n => (w n).2) (fun _ => ⟨0, by norm_num, hk⟩) (fun _ => hkb)
    fun n => hA n _ (w n).2
  have huniq' : ∀ {q : D.Generator i j} {q' : D.Generator j l} {m : D.Generator i l}
      (c : D.TriClass q q' m), ∃! μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ :=
    fun c => Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac c
  have hbase : ∀ {q : D.Generator i j} {q' : D.Generator j l} {m : D.Generator i l}
      (c : D.TriClass q q' m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H s) c).Nonempty →
      MultiplicityLE b₀ c → D.IndexAtLeast c (-1) := fun c h hle => by
    obtain ⟨μ, hμ, -⟩ := huniq' c
    exact ⟨μ, hμ, hlow _ _ _ c μ h hle hμ⟩
  obtain ⟨φ, hφ, halt⟩ := D.exists_subseq_tendsto_or_breaking_once hij hjl hil
    (fun n => (w n).2)
    (fun z hz => ((hH.isTriangleFamily s).2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    hab'.1 hbc'.1 hac'.1 he h₁ h₂ h₃
    (fun n _ _ _ c => MultiplicityLE b₀ c → D.IndexAtLeast c ((n : ℤ) - 1))
    (fun _ _ _ c h hle => by simpa using hbase c h hle)
    (fun n _ _ _ _ _ _ hd h hle => by
      have := (h (hle.of_spliceFirst Δ hij hab' (hd.imp fun _ h => h.1))).spliceFirst hij hjl hil
        hpab hd
      simpa using this)
    (fun n _ _ _ _ _ _ hd h hle => by
      have := (h (hle.of_spliceSecond Δ hjl hbc' (hd.imp fun _ h => h.1))).spliceSecond hij hjl hil
        hpbc hd
      simpa using this)
    (fun n _ _ _ _ _ _ hd h hle => by
      have := (h (hle.of_spliceThird Δ hil hac' (hd.imp fun _ h => h.1))).spliceThird hij hjl hil
        hpac hd
      simpa using this)
    (fun n hn => by
      obtain ⟨ν, hν, hle⟩ := hn hkb
      obtain rfl : ν = 0 := (huniq' k).unique hν hk
      omega)
  rcases halt with ⟨U, hU, hlim⟩ | ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩ |
    ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩ | ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩
  · exact Or.inl ⟨⟨(s, U), hU⟩, φ, hφ,
      tendsto_subtype_rng.2 ((hs.comp hφ.tendsto_atTop).prodMk_nhds hlim)⟩
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab d
    obtain ⟨ν, hν, hν0⟩ := hbase c ⟨U, hU⟩
      (MultiplicityLE.of_spliceFirst Δ hij hab' (hsp ▸ hkb) ⟨w', hw'⟩)
    have hρ1 := hpab _ _ d w' hw' (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) ⟨z, hz⟩) ρ hρ
    have hsum : ρ + ν = 0 := (huniq' k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hρ hν) hk
    obtain rfl : ν = -1 := by omega
    obtain rfl : ρ = 1 := by omega
    let o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve i)
        (range ∘ D.curve j) (J i j) x.1 q.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inl (.inl ⟨q, o, ⟨⟨c, hν⟩, ⟨(s, U), hU⟩⟩⟩), hsp⟩, rfl, φ, hφ,
      fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq (Duality.isTranslate_halfTurn
      (show r₁ x q o ∈ {w'' | IsTranslate w' w''} from
        show r₁ x q o ∈ (o.2 : Set _) from by rw [hr₁' x q o]; exact IsTranslate.refl _))
    filter_upwards [hnear τ ε hε] with m hm
    simp only [vert, pt, dsc, Sum.elim_inl, ← hτ, GLUB.translate_stripPointIn]
    exact hm
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc d
    obtain ⟨ν, hν, hν0⟩ := hbase c ⟨U, hU⟩
      (MultiplicityLE.of_spliceSecond Δ hjl hbc' (hsp ▸ hkb) ⟨w', hw'⟩)
    have hρ1 := hpbc _ _ d w' hw' (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) ⟨z, hz⟩) ρ hρ
    have hsum : ρ + ν = 0 := (huniq' k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hρ hν) hk
    obtain rfl : ν = -1 := by omega
    obtain rfl : ρ = 1 := by omega
    let o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve j)
        (range ∘ D.curve l) (J j l) y.1 q.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inl (.inr ⟨q, o, ⟨⟨c, hν⟩, ⟨(s, U), hU⟩⟩⟩), hsp⟩, rfl, φ, hφ,
      fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq (Duality.isTranslate_halfTurn
      (show r₂ y q o ∈ {w'' | IsTranslate w' w''} from
        show r₂ y q o ∈ (o.2 : Set _) from by rw [hr₂' y q o]; exact IsTranslate.refl _))
    filter_upwards [hnear τ ε hε] with m hm
    simp only [vert, pt, dsc, Sum.elim_inl, Sum.elim_inr, ← hτ, GLUB.translate_stripPointIn]
    exact hm
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hc hac d
    obtain ⟨ν, hν, hν0⟩ := hbase c ⟨U, hU⟩
      (MultiplicityLE.of_spliceThird Δ hil hac' (hsp ▸ hkb) ⟨w', hw'⟩)
    have hρ1 := hpac _ _ d w' hw' (exists_apply_ne_apply (Or.inl hw'.2.choose.1) ⟨z, hz⟩) ρ hρ
    have hsum : ν + ρ = 0 := (huniq' k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac hν hρ) hk
    obtain rfl : ν = -1 := by omega
    obtain rfl : ρ = 1 := by omega
    let o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve i)
        (range ∘ D.curve l) (J i l) q.1 v.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inr ⟨q, ⟨⟨c, hν⟩, ⟨(s, U), hU⟩⟩, o⟩, hsp⟩, rfl, φ, hφ, fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show r₃ q v o ∈ {w'' | IsTranslate w' w''} from
        show r₃ q v o ∈ (o.2 : Set _) from by rw [hr₃' q v o]; exact IsTranslate.refl _)
    filter_upwards [hnear τ ε hε] with m hm
    simp only [vert, pt, dsc, Sum.elim_inr, ← hτ, GLUB.translate_stripPointIn]
    exact hm

end FurtherProofs.FloerNaturality
