/-
Labels of the generators of a triple with one more handle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.LabelSystems
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ModelDegrees

/-!
# Labels on the model of a triple

A torus with three circles is sewn into the surface of a triple. A generator of the model lies over
a generator of the triple and a crossing of two circles of the torus. It has the label of a map that
is one along the new circle exactly when the generator of the triple has that of the map on the old
circles: loops of discs come from loops of the triple, with the index that is their own.
-/

open Set Function Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FloerAnalysis.DomainDetermines Bruschlinsky FurtherProofs.NeckTriangles
open FloerTheory.AbsoluteGrading (circleSum circleSum_cls)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {T : MarkedCircles}
  {i j : Fin 3} (hij : i < j) {v : C(D.Surface, Circle)} {v' : C(ModelSurface c, Circle)}
  (hv : ∀ k t, v' (oldMap c (D.curve i k t)) = v (D.curve i k t))
  (hv₀ : ∀ t, v' (newMap c (T.circle i t)) = 1)
include hij hv hv₀

/-- The turns along the old circles count, as the map is one along the new one. -/
private theorem circleSum_modelMultiDiagram {f : D.Surface → ℤ} {g : ModelSurface c → ℤ} {n : ℤ}
    (hold : ∀ q ∈ (oldMap c).source, q ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) →
      g (oldMap c q) = f q + n) {p : Fin D.d → ℤ} (hp : HasTurns (D.curve i) (D.curve j) f p)
    {p' : Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℤ}
    (hp' : HasTurns ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) g p')
    (ha : ∀ k, Continuous (D.curve i k))
    (ha' : ∀ k, Continuous ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i k)) :
    circleSum ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i) ha' p' (cls v') =
      circleSum (D.curve i) ha p (cls v) := by
  let M := modelMultiDiagram D c hc hdis T.isTorusSystem
  obtain ⟨hcast, hlast⟩ := curve_modelMultiDiagram hc hdis T.isTorusSystem i
  have hcast' := (curve_modelMultiDiagram hc hdis T.isTorusSystem j).1
  have hpk : ∀ k : Fin D.d, p' k.castSucc = p k := fun k => by
    obtain ⟨θ, hθ⟩ := exists_angle_notMem (M.isCurveFamily_curve i) (M.isCurveFamily_curve j)
      (M.transverse i j hij.ne) k.castSucc
    have hθ' : ∀ l, D.curve i k (Circle.exp θ) ∉ range (D.curve j l) := by
      rintro l ⟨s, hs⟩
      refine hθ l.castSucc ⟨s, ?_⟩
      rw [hcast, hcast']
      exact congrArg (oldMap c) hs
    exact (hasJump_old_of_hasJump_model (D := D.pair i j hij.ne) (fun t => by
      rw [oldMap_source]
      exact notMem_small_disc c ((curve_notMem_coord_source hdis).1 i k t))
      (eventually_sidePoint_mem_offCurves (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) hθ')
        hold (hcast k ▸ hp' k.castSucc θ hθ)).unique (hp k θ hθ')
  refine (circleSum_cls _ _ _ _).trans ((Fin.sum_univ_castSucc (n := D.d) _).trans
    (Eq.trans ?_ (circleSum_cls _ _ _ _).symm))
  have h₀ : Circle.degree (v'.comp ⟨M.curve i (Fin.last D.d), ha' (Fin.last D.d)⟩) = 0 := by
    rw [show v'.comp ⟨M.curve i (Fin.last D.d), ha' (Fin.last D.d)⟩ = 1 from
      ContinuousMap.ext fun t => (congrArg v' (congrFun hlast t)).trans (hv₀ t)]
    exact Circle.degree_const 1
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_)
    ((congrArg (p' (Fin.last D.d) * ·) h₀).trans (mul_zero _))).trans (add_zero _)
  exact congrArg₂ (· * ·) (hpk k) (congrArg Circle.degree (ContinuousMap.ext fun t =>
    (congrArg v' (congrFun (hcast k) t)).trans (hv k t)))

/-- **Labels on the model of a triple**: a generator has the labels of the generator of the triple
under it, for maps that are one along the new circle. -/
theorem hasLabel_overGenerator_iff {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1)
    (m : Fin D.k) {τ : AngleTorus → ℤ} (hτ : T.IsCrossingDegree i j τ) {x : D.Generator i j}
    {e : AngleTorus} (he : e ∈ range (T.circle i) ∩ range (T.circle j)) :
    HasLabel (cls v') ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m)
      (overGenerator hc hdis T.isTorusSystem x he).1 ↔
        HasLabel (cls v) (D.curve i) (D.curve j) (D.w m) x.1 := by
  let M := modelMultiDiagram D c hc hdis T.isTorusSystem
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have ha' := M.isCurveFamily_curve i
  have hb' := M.isCurveFamily_curve j
  have hw : D.w m ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) :=
    (D.pair i j hij.ne).w_notMem m
  have hws : D.w m ∈ (oldMap c).source := by
    rw [oldMap_source]
    exact notMem_small_disc c ((curve_notMem_coord_source hdis).2 m)
  have h₀ : T.discIndex i j e e = 0 := (hτ.discIndex_eq e e).trans (sub_self _)
  constructor
  · intro hx φ μ f p hac hμ hf hp
    obtain ⟨φ', g, κ, hg, hgf⟩ := exists_sumDisc hc hdis hk hij.ne
      (x' := overGenerator hc hdis T.isTorusSystem x he)
      (y' := overGenerator hc hdis T.isTorusSystem x he) rfl rfl φ hf
      (hτ.nonempty_class e he e he).some
    obtain ⟨μ', hμ', -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha' hb'
      (M.transverse i j hij.ne) φ'
    obtain ⟨φ₁, f₁, μ₁, n, -, hf₁, hμ₁, hμn, hgf₁, -⟩ := hold hk hc hdis hij rfl rfl φ' hg hμ'
    obtain ⟨p', -, hp', -⟩ := exists_hasTurns ha' hb' hg
    have hdis' : Disjoint (c.coord 0).source (circleUnion D) := hdis.mono_right subset_union_left
    have hneck := (neck_coord c hc).1
    have heq : ∀ r ∈ (oldMap c).source, r ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) →
        f₁ r = f r + (κ - n) := fun r hr hr' => by
      have := (hgf₁ r hr hr').symm.trans (hgf r hr)
      omega
    have key := (D.pair i j hij.ne).isMaslovIndex_eq_add hμ hμ₁ hf hf₁ (n := κ - n) fun r hr => by
      by_cases hrc : r ∈ (c.coord 0).source
      · rw [domain_eq_of_mem_coord_source hc hdis' hf hrc,
          domain_eq_of_mem_coord_source hc hdis' hf₁ hrc,
          ← domain_eq_of_mem_coord_source hc hdis' hf hneck.2,
          ← domain_eq_of_mem_coord_source hc hdis' hf₁ hneck.2]
        exact heq _ hneck.1 (mem_offCurves_of_notMem_circleUnion (disjoint_left.1 hdis' hneck.2))
      · exact heq r (by rw [oldMap_source]; exact notMem_small_disc c hrc) hr
    have hk' : ((D.pair i j hij.ne).k : ℤ) = 1 := by exact_mod_cast hk
    have h₁ := (hx φ' μ' g p' ha'.continuous hμ' hg hp').trans
      (circleSum_modelMultiDiagram hc hdis hij hv hv₀ (fun q hq _ => hgf q hq) hp hp' hac _)
    have h₂ : g (M.w m) = f (D.w m) + κ := hgf _ hws
    rw [← h₁, h₂, hμn, key, hk', h₀]
    ring
  · intro hx φ' μ' g p' hac' hμ' hg hp'
    obtain ⟨φ, f, μ, n, -, hf, hμ, hμn, hgf, -⟩ := hold hk hc hdis hij rfl rfl φ' hg hμ'
    obtain ⟨p, -, hp, -⟩ := exists_hasTurns ha hb hf
    have h₂ : g (M.w m) = f (D.w m) + n := hgf _ hws hw
    refine Eq.trans ?_ ((hx φ μ f p ha.continuous hμ hf hp).trans
      (circleSum_modelMultiDiagram hc hdis hij hv hv₀ hgf hp hp' ha.continuous hac').symm)
    rw [h₂, hμn, h₀]
    ring

end FurtherProofs.FloerNaturality

end
