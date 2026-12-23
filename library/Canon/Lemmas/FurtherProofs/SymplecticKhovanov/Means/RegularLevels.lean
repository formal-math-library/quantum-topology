/-
Almost every value of a further condition is regular on the discs that regular conditions cut out.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Orientation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Orientation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RegularValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Velocity

/-!
# Regular levels

Let conditions cut out a set of regular discs transversally.  Then the discs near one of them form a
manifold, and almost every value of a smooth function of further means on it is regular: at the
discs with this value the derivative of the function gives conditions that are cut out transversally
together with the given ones.

## Main definitions

* `SeidelSmith.firstForm k l`, `SeidelSmith.lastForm k l`: the parts of a list of conditions.
* `SeidelSmith.afterForm k L`: a linear function of the conditions after the first `k`.

## Main results

* `SeidelSmith.IsCutOut.setOf_eq`: the discs of a level are cut out by all the conditions.
* `SeidelSmith.ae_exists_isRegularAt_fderiv_of_isCutOut`: almost every value is regular.
* `SeidelSmith.ae_exists_isRegularAt_of_isCutOut`: almost every level is regular.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)

noncomputable section

namespace SeidelSmith

variable {d k l m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {w : C(closedBall (0 : ℂ) 1, X)} {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
  {f : C(closedBall (0 : ℂ) 1, X) → Fin l → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
  {Q : Set (Fin l → ℝ)} {Θ : (Fin l → ℝ) → Fin m → ℝ}

/-- The first conditions of a list. -/
def firstForm (k l : ℕ) : (Fin (k + l) → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i => .proj (Fin.castAdd l i)

/-- The last conditions of a list. -/
def lastForm (k l : ℕ) : (Fin (k + l) → ℝ) →L[ℝ] (Fin l → ℝ) :=
  ContinuousLinearMap.pi fun i => .proj (Fin.natAdd k i)

theorem firstForm_append (x : Fin k → ℝ) (y : Fin l → ℝ) : firstForm k l (Fin.append x y) = x :=
  funext fun i => Fin.append_left x y i

theorem lastForm_append (x : Fin k → ℝ) (y : Fin l → ℝ) : lastForm k l (Fin.append x y) = y :=
  funext fun i => Fin.append_right x y i

/-- A linear function of the conditions after the first `k`, which are kept. -/
def afterForm (k : ℕ) (L : (Fin l → ℝ) →L[ℝ] (Fin m → ℝ)) :
    (Fin (k + l) → ℝ) →L[ℝ] (Fin (k + m) → ℝ) :=
  .pi (Fin.addCases (fun i => .proj (Fin.castAdd l i)) fun i =>
    (ContinuousLinearMap.proj i).comp (L.comp (lastForm k l)))

theorem firstForm_afterForm (L : (Fin l → ℝ) →L[ℝ] (Fin m → ℝ)) (z : Fin (k + l) → ℝ) :
    firstForm k m (afterForm k L z) = firstForm k l z :=
  funext fun i => by simp [afterForm, firstForm]

theorem lastForm_afterForm (L : (Fin l → ℝ) →L[ℝ] (Fin m → ℝ)) (z : Fin (k + l) → ℝ) :
    lastForm k m (afterForm k L z) = L (lastForm k l z) :=
  funext fun i => by simp [afterForm, lastForm]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The level of further conditions in a set that conditions cut out is cut out by all of them. -/
theorem IsCutOut.setOf_eq (hG : IsCutOut J φ G S) {c : Fin l → ℝ}
    (hf : ∀ w ∈ S, f w = c → ∃ H : MeanCondition d X (k + l), H.IsGermAt
      (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u => Fin.append (G u) (f u)) w) :
    IsCutOut J φ (fun u => Fin.append (G u) (f u)) {u ∈ S | f u = c} where
  subset u hu := hG.subset hu.1
  eventually_mem_iff w hw := (hG.eventually_mem_iff w hw.1).mono fun u hu => by
    rw [← hw.2]
    exact (and_congr_left' hu).trans (Prod.mk_inj.symm.trans
      (Fin.appendEquiv (α := ℝ) k l).injective.eq_iff.symm)
  exists_isGermAt w hw := hf w hw.1 hw.2

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

/-- **Near a disc of a regular level** almost every value of a smooth function of further means is
regular. -/
theorem IsCutOut.exists_nhdsWithin_ae_isRegularAt [T2Space X] (hG : IsCutOut J φ G S)
    (hw : w ∈ S) (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w n) {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w)
    (hr : h.IsRegularAt p Tα Tβ J (a : X) a' w) {H : MeanCondition d X (k + l)}
    (hH : H.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
      (fun u => Fin.append (G u) (f u)) w) (hQ : IsOpen Q) (hΘ : ContDiffOn ℝ ∞ Θ Q)
    (hwQ : f w ∈ Q) :
    ∃ N ∈ 𝓝[S] w, ∀ᵐ c : Fin m → ℝ, ∀ u ∈ N, Θ (f u) = c →
      H.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
        (fun u => Fin.append (G u) (f u)) u ∧
      (H.map (afterForm k (fderiv ℝ Θ (f u)))).IsRegularAt p Tα Tβ J (a : X) a' u := by
  have hwM := hG.subset hw
  have hM := fun {u} => mem_moduliSpace_iff (u := u) hJ.1 a.2 a'.2 (φ := φ)
  have hfirst : (H.map (firstForm k l)).IsGermAt
      (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w := by
    simpa only [firstForm_append] using hH.map (firstForm k l)
  have hw' := hH.2.self_of_nhdsWithin hwM
  obtain ⟨N, hN, hae⟩ := H.exists_nhds_ae_isRegularAt_level hp hp' hT hJ
    (PointCondition.hasFredholmDiscs_of_extendsLocally hT hJ hF hp hp') (hM.1 hwM).1 hH.1
    (hh.isRegularAt hT hJ (hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ) hwM hreg hfirst hr)
    (hQ.preimage (lastForm k l).continuous)
    (hΘ.comp (lastForm k l).contDiff.contDiffOn fun _ h => h) (by
      rwa [mem_preimage, ← hw', lastForm_append])
  refine ⟨_, Filter.inter_mem self_mem_nhdsWithin (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hN)
    (nhdsWithin_mono w hG.subset (hH.eventually.and (hG.eventually_mem_iff w hw)))),
      hae.mono fun c hc u ⟨huS, huN, hHu, hu⟩ huc => ⟨hHu, ?_⟩⟩
  have huM := hG.subset huS
  have hu' := hHu.2.self_of_nhdsWithin huM
  have hul : lastForm k l (H.value (stripForm u)) = f u := by rw [← hu', lastForm_append]
  obtain ⟨huQ, hc⟩ := hc u huN (hM.1 huM).1 (by
    rw [← hu', ← hw', firstForm_append, firstForm_append, hu.1 huS]) (by
      rw [Function.comp_apply, hul, huc])
  refine hc _ _ fun b => ⟨firstForm k m b, lastForm k m b, fun z h1 h2 => funext fun i =>
    Fin.addCases (fun i => ?_) (fun i => ?_) i⟩
  · exact (congrFun (firstForm_afterForm _ _) i).trans (congrFun h1 i)
  · rw [mem_preimage, hul] at huQ
    rw [fderiv_comp _ (hul ▸ (hΘ.contDiffAt (hQ.mem_nhds huQ)).differentiableAt (by simp))
      (lastForm k l).differentiableAt, (lastForm k l).fderiv, hul] at h2
    exact (congrFun (lastForm_afterForm _ _) i).trans (congrFun h2 i)

omit φ in
/-- **Almost every value is regular.**  On a set of regular discs, of any class, that conditions cut
out transversally almost every value of a smooth function of further means is regular together with
them. -/
theorem ae_exists_isRegularAt_fderiv_of_isCutOut [T2Space X] [SecondCountableTopology X]
    (hG : ∀ φ : WhitneyClass Tα Tβ (a : X) a',
      IsCutOut J φ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ))
    (hreg : ∀ φ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ,
      (∃ n, IsRegularOfIndex p Tα Tβ J (a : X) a' w n) ∧ ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w)
    (hf : ∀ φ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ, f w ∈ Q →
      ∃ H : MeanCondition d X (k + l), H.IsGermAt
        (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u => Fin.append (G u) (f u)) w)
    (hQ : IsOpen Q) (hΘ : ContDiffOn ℝ ∞ Θ Q) :
    ∀ᵐ c : Fin m → ℝ, ∀ φ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ, f w ∈ Q →
      Θ (f w) = c → ∃ H : MeanCondition d X (k + l), H.IsGermAt
        (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u => Fin.append (G u) (f u)) w ∧
          (H.map (afterForm k (fderiv ℝ Θ (f w)))).IsRegularAt p Tα Tβ J (a : X) a' w := by
  suffices h : ∀ᵐ c : Fin m → ℝ, ∀ w ∈ S ∩ {u | IsDiscBetween Tα Tβ J (a : X) a' u} ∩ f ⁻¹' Q, ∀ φ,
      w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ → Θ (f w) = c →
        ∃ H : MeanCondition d X (k + l), H.IsGermAt
          (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u => Fin.append (G u) (f u)) w ∧
            (H.map (afterForm k (fderiv ℝ Θ (f w)))).IsRegularAt p Tα Tβ J (a : X) a' w from
    h.mono fun c hc φ w hw hwQ =>
      hc w ⟨⟨hw.1, ((mem_moduliSpace_iff hJ.1 a.2 a'.2).1 hw.2).1⟩, hwQ⟩ φ hw.2
  refine ae_forall_mem_of_nhdsWithin fun w ⟨hw, hwQ⟩ => ?_
  set φ : WhitneyClass Tα Tβ (a : X) a' := Quot.mk _ ⟨w, hw.2.isWhitneyDisk⟩
  have hwM : w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ :=
    ⟨hw.1, (mem_moduliSpace_iff hJ.1 a.2 a'.2).2 ⟨hw.2, rfl⟩⟩
  obtain ⟨⟨n, hn⟩, h, hh, hr⟩ := hreg φ w hwM
  obtain ⟨H, hH⟩ := hf φ w hwM hwQ
  obtain ⟨N, hN, hae⟩ := (hG φ).exists_nhdsWithin_ae_isRegularAt hp hp' hα hβ hT hJ hF hwM hn hh hr
    hH hQ hΘ hwQ
  have hcl := (hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ).eventually_class w
    hw.2.isWhitneyDisk
  obtain ⟨U, hU, hUN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (inter_mem hU hcl)),
    hae.mono fun c hc u ⟨huS, huU, hucl⟩ φ' hu' huc => ?_⟩
  obtain ⟨hu, hφ'⟩ := (mem_moduliSpace_iff hJ.1 a.2 a'.2).1 hu'
  obtain rfl : φ' = φ := hφ'.symm.trans (hucl hu.isWhitneyDisk)
  exact ⟨H, hc u (hUN ⟨huU, huS.1.1, hu'⟩) huc⟩

omit φ in
/-- **Almost every level is regular.**  So almost every value of one further function is regular. -/
theorem ae_exists_isRegularAt_of_isCutOut [T2Space X] [SecondCountableTopology X]
    {f : C(closedBall (0 : ℂ) 1, X) → ℝ}
    (hG : ∀ φ : WhitneyClass Tα Tβ (a : X) a',
      IsCutOut J φ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ))
    (hreg : ∀ φ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ,
      (∃ n, IsRegularOfIndex p Tα Tβ J (a : X) a' w n) ∧ ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w)
    (hf : ∀ φ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ,
      ∃ H : MeanCondition d X (k + 1), H.IsGermAt
        (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
          (fun u => Fin.append (G u) fun _ : Fin 1 => f u) w) :
    ∀ᵐ δ : ℝ, ∀ φ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ,
      f w = δ → ∃ H : MeanCondition d X (k + 1), H.IsGermAt
        (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
          (fun u => Fin.append (G u) fun _ : Fin 1 => f u) w ∧
            H.IsRegularAt p Tα Tβ J (a : X) a' w := by
  have key := ae_exists_isRegularAt_fderiv_of_isCutOut hp hp' hα hβ hT hJ hF hG hreg (Q := univ)
    (Θ := id) (fun φ w hw _ => hf φ w hw) isOpen_univ contDiff_id.contDiffOn
  refine ((volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae key).mono
    fun δ hδ φ w hw hwδ => (hδ φ w hw trivial (funext fun _ => hwδ)).imp fun H hH => ⟨hH.1, ?_⟩
  have h1 : afterForm k (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) = .id ℝ _ := by
    ext z i
    exact Fin.addCases (congrFun (firstForm_afterForm _ _)) (congrFun (lastForm_afterForm _ _)) i
  have h2 := hH.2
  rwa [fderiv_id, h1] at h2

end SeidelSmith
