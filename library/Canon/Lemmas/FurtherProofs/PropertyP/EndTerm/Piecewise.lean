/-
Perturbations with other averages.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Pointwise
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum

/-!
# Perturbations with other averages

A perturbation comes with averages of connections which bound it.  Where it agrees with another
perturbation, the averages of the latter may be taken instead.

## Main result

* `FurtherProofs.PropertyP.Perturbation.exists_majorant_eq`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

open scoped Classical in
/-- The average `J'` on the set `O`, and the average `J` outside. -/
private def Majorant.piecewise {M : Type*} [MeasurableSpace M] {μ : Measure M} (J J' : Majorant μ)
    {O : Set M} (hO : MeasurableSet O) : Majorant μ where
  toFun f := O.piecewise (J'.toFun f) (J.toFun f)
  bound := (J + J').bound
  mono h := piecewise_mono (fun x _ => J'.mono h x) fun x _ => J.mono h x
  add_le hf hh x := by
    by_cases hx : x ∈ O
    · simpa [hx] using J'.add_le hf hh x
    · simpa [hx] using J.add_le hf hh x
  smul c f hf := by
    funext x
    by_cases hx : x ∈ O
    · simpa [hx] using congrFun (J'.smul c hf) x
    · simpa [hx] using congrFun (J.smul c hf) x
  measurable hf := (J'.measurable hf).piecewise hO (J.measurable hf)
  eLpNorm_le {f p} hf hp := by
    refine (eLpNorm_mono_enorm fun x => ?_).trans ((J + J').eLpNorm_le hf hp)
    by_cases hx : x ∈ O
    · simp [hx, Majorant.add_toFun]
    · simp [hx, Majorant.add_toFun]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Other averages.**  If the perturbations `P` and `Q` agree on the open set `O`, then the
averages of `P` may be replaced there by those of `Q`. -/
theorem Perturbation.exists_majorant_eq (P Q : Perturbation (I := I) e q) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) {O : Set M} (hO : IsOpen O)
    (h : ∀ A, IsConnection I q A → ∀ i, EqOn (P.toFun A i) (Q.toFun A i) O)
    (h' : ∀ A a, IsConnection I q A → IsConnection I q a →
      ∀ i, EqOn (P.deriv A a i) (Q.deriv A a i) O) :
    ∃ P' : Perturbation (I := I) e q, P'.toFun = P.toFun ∧ P'.deriv = P.deriv ∧
      P'.support = P.support ∧ ∀ f x, (x ∈ O → P'.majorant.toFun f x = Q.majorant.toFun f x) ∧
        (x ∉ O → P'.majorant.toFun f x = P.majorant.toFun f x) := by
  classical
  obtain ⟨c, hc⟩ := P.exists_isPerturbationAt he
  obtain ⟨d, hd⟩ := Q.exists_isPerturbationAt he
  set J := P.majorant.piecewise Q.majorant hO.measurableSet
  have hJ : ∀ f x, (x ∈ O → J.toFun f x = Q.majorant.toFun f x) ∧
      (x ∉ O → J.toFun f x = P.majorant.toFun f x) := fun f x =>
    ⟨fun hx => piecewise_eq_of_mem _ _ _ hx, fun hx => piecewise_eq_of_notMem _ _ _ hx⟩
  have h1 : ∀ x, IsPerturbationAt e q P.toFun P.deriv J.toFun (P + Q).bound (c + d) x := fun x => by
    by_cases hx : x ∈ O
    · exact ((hd x).mono le_add_self fun m => le_add_self).congr
        (fun A hA i => (h A hA i).eventuallyEq_of_mem (hO.mem_nhds hx))
        (fun A a hA ha i => (h' A a hA ha i).eventuallyEq_of_mem (hO.mem_nhds hx))
        fun f => (hJ f x).1 hx
    · exact ((hc x).mono le_self_add fun m => le_self_add).congr
        (fun _ _ _ => .rfl) (fun _ _ _ _ _ => .rfl) fun f => (hJ f x).2 hx
  have h2 : ∀ f x, J.toFun f x ≤ (P + Q).majorant.toFun f x := fun f x => by
    by_cases hx : x ∈ O
    · exact ((hJ f x).1 hx).trans_le le_add_self
    · exact ((hJ f x).2 hx).trans_le le_self_add
  obtain ⟨P', h3, h4, h5, -, h6⟩ := exists_perturbation_of_isPerturbationAt ht he J h1
    (fun A hA i => ⟨P.contMDiff i hA, fun x => P.re_eq_zero i x hA, P.isTwisted i hA⟩)
    (fun A a hA ha i => P.contMDiff_deriv i hA ha) (fun A a b hA ha hb => P.deriv_add hA ha hb)
    (fun t A a hA ha => P.deriv_smul t hA ha) (fun K hK => by
      obtain ⟨L, hL, h3⟩ := P.exists_isCompact hK
      obtain ⟨L', hL', h4⟩ := Q.exists_isCompact hK
      refine ⟨L ∪ L', hL.union hL', fun f g hfg x hx => ?_⟩
      by_cases hxO : x ∈ O
      · rw [(hJ f x).1 hxO, (hJ g x).1 hxO, h4 f g (hfg.mono subset_union_right) hx]
      · rw [(hJ f x).2 hxO, (hJ g x).2 hxO, h3 f g (hfg.mono subset_union_left) hx])
    (fun a ha => (eLpNorm_mono_enorm fun x => h2 _ x).trans ((P + Q).eLpNorm_six_le ha))
    (S := P.support) fun A i x hx => P.eq_zero i hx
  exact ⟨P', h3, h4, h6, fun f x => h5 ▸ hJ f x⟩

end FurtherProofs.PropertyP
