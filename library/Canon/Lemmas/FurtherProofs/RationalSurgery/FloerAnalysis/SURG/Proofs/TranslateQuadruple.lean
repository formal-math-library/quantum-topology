/-
The translates in a quadruple whose last family is a small wave about the second.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.AddFamily
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegionsMeet
import Canon.Lemmas.FloerAnalysis.HS.TranslateList
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassTranslate
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.EndClassQuadruple

/-!
# Translates in a quadruple

To three families with the first pair admissible add the graphs of a small wave in positive bands
about the second, with zeros off the others.  The generators of the first pair then have
translates: the triangle steps between them form no cycle, no non-negative domain leads from a
generator to its own translate through another point than the top, and for paths near the complex
structure every generic set of families has one with coefficient one at all translates.

## Main results

* `FloerAnalysis.Surgery.eventually_translateQuadruple`: all this for all small waves.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer Finsupp Manifold3
open scoped Manifold ContDiff Real ENNReal TensorProduct

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBandFamily IsPositiveAt wave bandCurve)

/-- **The translates of a small wave about the second family.** -/
theorem eventually_translateQuadruple (T : MultiDiagram 3)
    (hadm : IsAdmissibleDiagram univ (T.curve 0) (T.curve 1) (range T.w))
    {G : Fin T.d → ℝ × ℝ → T.Surface} (hG : IsBandFamily (range T.w) G)
    (hpos : ∀ k, IsPositiveAt (G k) 0) (hcore : ∀ k s, T.curve 1 k (Circle.exp s) = G k (s, 0))
    {φ : ℝ} (hzeros : ∀ k s, Real.sin (s - φ) = 0 → G k (s, 0) ∉ circleSet (T.curve 0)) :
    ∀ᶠ A in 𝓝[>] (0 : ℝ),
      ∀ (h : T.IsFurtherFamily (bandCurve G (A * Real.cos φ, -(A * Real.sin φ))))
        (θ : (T.addFamily h).Generator 1 3),
        θ.1 = SymmetricProductSpace.mk (fun k => G k (φ, 0)) →
        ∃ e : (T.addFamily h).Generator 0 1 ≃ (T.addFamily h).Generator 0 3,
          (∀ x, ¬ Relation.TransGen (TriangleStep e) x x) ∧
          (∀ (x : (T.addFamily h).Generator 0 1) (v : (T.addFamily h).Generator 1 3)
            (f : T.Surface → ℤ), v ≠ θ →
            HS.IsTriangleDomain ((T.addFamily h).curve 0) ((T.addFamily h).curve 1)
              ((T.addFamily h).curve 3) x.1 v.1 (e x).1 f →
            (∀ q ∈ range (T.addFamily h).w, f q = 0) →
            ¬ ∀ q ∈ (univ \ (circleSet ((T.addFamily h).curve 0) ∪
              circleSet ((T.addFamily h).curve 1))) \ circleSet ((T.addFamily h).curve 3),
                0 ≤ f q) ∧
          (∀ x, Nonempty (TriangleClass (torus (range ∘ (T.addFamily h).curve 0))
            (torus (range ∘ (T.addFamily h).curve 1)) (torus (range ∘ (T.addFamily h).curve 3))
            x.1 θ.1 (e x).1)) ∧
          ∀ (Δ : MultiAnalyticData (T.addFamily h)) {p : ℝ≥0∞} [Fact (1 ≤ p)], 2 < p → p ≠ ⊤ →
            (T.addFamily h).IsAdmissible →
            HasTriangleFredholm (range ∘ (T.addFamily h).curve 0)
              (range ∘ (T.addFamily h).curve 1) (range ∘ (T.addFamily h).curve 3) Δ.marked
              Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
              (complexStructurePath _) 1 p →
            HasTriangleFredholmIndex (range ∘ (T.addFamily h).curve 0)
              (range ∘ (T.addFamily h).curve 1) (range ∘ (T.addFamily h).curve 3) Δ.marked
              Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
              (complexStructurePath _) 1 p →
            ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace T.Surface T.d)),
              ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
                (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
                ∀ P, HoldsForGenericTriangleFamily (range ∘ (T.addFamily h).curve 0)
                    (range ∘ (T.addFamily h).curve 1) (range ∘ (T.addFamily h).curve 3)
                    Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
                  ∃ K, P K ∧ ∀ x, triangleMap (range ∘ (T.addFamily h).curve 0)
                    (range ∘ (T.addFamily h).curve 1) (range ∘ (T.addFamily h).curve 3)
                    (T.addFamily h).w K (single x 1 ⊗ₜ single θ 1) (e x) = 1 := by
  classical
  have : PreconnectedSpace T.Surface := T.isOfType.connectedSpace.toPreconnectedSpace
  have : T2Space T.Surface := T.isOfType.t2Space
  have : Nonempty (Fin T.d) := ⟨⟨0, T.d_pos⟩⟩
  have hoff : range T.w ⊆ univ \ (circleSet (T.curve 0) ∪ circleSet (T.curve 1)) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨trivial, fun e => e.elim (T.w_notMem m 0) (T.w_notMem m 1)⟩
  obtain ⟨A₁, hA₁, htr⟩ := exists_pos_translate (T.isCurveFamily_curve 0) (T.isCurveFamily_curve 1)
    (T.transverse 0 1 (by decide)) (finite_range T.w) hoff hadm hG.isBand hpos hcore
    hG.eq_of_apply_eq hzeros (U := fun _ => univ) fun _ _ => univ_mem
  filter_upwards [Ioo_mem_nhdsGT hA₁.1, Ioo_mem_nhdsGT one_pos,
    HS.eventually_meetsEveryRegion hG.isBand hG.eq_of_apply_eq (T.isCurveFamily_curve 0)
      (T.isCurveFamily_curve 1) (T.transverse 0 1 (by decide)) hcore φ] with A hA hA1 hmeet h θ htop
  let Q := T.addFamily h
  have hGc : ∀ k s, bandCurve G (A * Real.cos φ, -(A * Real.sin φ)) k (Circle.exp s) =
      G k (s, A * Real.sin (s - φ)) := fun k s => by
    rw [← Isotopy.wave_phase]
    exact Manifold.circleDescent_exp (fun t => by
      simp only [Isotopy.waveGraph, Isotopy.periodic_wave _ t, (hG.isBand k).periodic]) s
  obtain ⟨-, -, e, -, -, hacyc, hbot, hH, hreg⟩ := htr A hA
    (bandCurve G (A * Real.cos φ, -(A * Real.sin φ))) (Q.isCurveFamily_curve 3) hGc (h.crosses 0)
    (h.crosses 1)
  -- the regions and the points outside them
  choose τ K E Φ Ψ χ hR hband hdisj hown hx hy hv using hreg
  have hKc : ∀ x, IsClosed (⋃ k, K x k) := fun x => isClosed_iUnion_of_finite fun k =>
    ((hR x k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR x k).region.inv_continuousOn).isClosed
  set P := fun x => (⋃ k, K x k)ᶜ ∩ (⋃ i : Fin 4, ⋃ k, range (Q.curve i k))ᶜ
  have hwP : ∀ x, range Q.w ⊆ P x := fun x => by
    rintro _ ⟨m, rfl⟩
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      obtain ⟨z, ⟨-, hz⟩, hze⟩ := hband x k hk
      exact hG.notMem (τ x k) z hz ⟨m, hze.symm⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact Q.w_notMem m i hi
  have hoffP : ∀ x, ∀ q ∈ P x, q ∉ circleSet (Q.curve 0) ∪ circleSet (Q.curve 1) ∪
      circleSet (Q.curve 3) := fun x q hq hm => hq.2 (mem_iUnion.2 (hm.elim
    (fun hm => hm.elim (fun hm => ⟨0, hm⟩) fun hm => ⟨1, hm⟩) fun hm => ⟨3, hm⟩))
  have hdense : ∀ x, (⋃ k, K x k)ᶜ ⊆ closure (P x) := fun x =>
    Q.dense_compl_curves.open_subset_closure_inter (hKc x).isOpen_compl
  have hPK : ∀ x, ∀ q ∈ P x, ∀ k, q ∉ K x k := fun x q hq k hk => hq.1 (mem_iUnion.2 ⟨k, hk⟩)
  have hbase : ∀ x : Q.Generator 0 1,
      ∃ (ψ₀ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 3)) x.1 θ.1 (e x).1)
      (u₀ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace T.Surface T.d)),
      (∀ q ∈ P x, IsTriangleMultiplicity q ψ₀ 0) ∧
        u₀ ∈ triangleModuli 𝓘(ℝ, Fin T.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀ := fun x => by
    obtain ⟨u, -, -, -, -, huniq⟩ := HS.exists_translateTriangle (Q.isCurveFamily_curve 0)
      (Q.isCurveFamily_curve 1) (Q.isCurveFamily_curve 3) (τ x) (hR x) (hdisj x) (hown x) (hx x)
      (htop.trans (hy x)) (hv x) (hdense x) (hoffP x) (hPK x)
    obtain ⟨ψ, hψ, hmem⟩ : u ∈ _ := huniq.superset rfl
    exact ⟨ψ, u, hψ, hmem⟩
  refine ⟨e, fun x hx' => hacyc x (Relation.TransGen.mono ?_ x x hx'),
    fun x v g hne hg hgw hnn => ?_, fun x => let ⟨ψ, _⟩ := hbase x; ⟨ψ⟩,
    fun Δ p _ hp hp' hadmQ hfred hindex => ?_⟩
  · rintro y z ⟨hyz, u, g, hg, hgw, hnn⟩
    exact ⟨hyz, u, g, hg, hgw, hnn⟩
  · exact hbot x v.1 v.2 (fun e' => hne (Subtype.ext (e'.trans htop.symm))) g hg hgw hnn
  have hH' : HS.HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) ∅ θ.1 e :=
    by rw [htop]; exact hH
  obtain ⟨O, hO, hcount⟩ := HS.exists_nhds_forall_odd_translate Δ hH' P hwP hoffP hbase fun x =>
    have hm := hmeet (bandCurve G (A * Real.cos φ, -(A * Real.sin φ))) hGc (τ x) (K x) (hband x)
      (fun k => ⟨E x k, Φ x k, Ψ x k, (hR x k).region⟩) (P x) (hdense x)
    Δ.eventually_odd_translateTriangle hp hp' hfred hindex (τ x) (K x) (E x) (Φ x) (Ψ x) (χ x) x
      θ (e x) (P x) (hR x) (hdisj x) (hown x) (hx x) (htop.trans (hy x)) (hv x) (hwP x)
      (hdense x) (hoffP x) (hPK x) hadmQ hm.1 hm.2.1 hm.2.2
  refine ⟨O, hO, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P' hP' => ?_⟩
  obtain ⟨K', hK', hodd'⟩ := hcount J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P' hP'
  refine ⟨K', hK', fun x => ?_⟩
  have : Finite (Q.Generator 0 3) := (Q.pair 0 3 (by decide)).finite_generator
  rw [triangleMap_single_tmul_single_apply]
  exact ZMod.natCast_eq_one_iff_odd.2 (hodd' x)

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
