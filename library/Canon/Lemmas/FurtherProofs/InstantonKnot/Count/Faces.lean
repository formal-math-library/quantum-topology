/-
The boundary of a family whose parameters have faces at infinity.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.DimensionsFrom
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Face
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FaceRegion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.LevelDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Families with faces at infinity

The parameters of a family of metrics and perturbations are not compact.  Far out its solutions of
small dimension lie over bounded parts of several faces.  Then the faces are the boundary of the
family: the numbers of solutions over them add up to the boundary of the number of all solutions.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.eventually_sum_face_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Metric Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.SingularCube (faceTime faceMap contDiff_faceMap contDiff_faceTime)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {σ : SignSystem W Q o₀ r r'}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- **The boundary of a family whose parameters have faces at infinity.**  Far out the solutions of
dimension at most one lie near one of the faces, over a compact part of it.  Then the numbers of
solutions on the faces add up to the boundary of the number of all solutions. -/
theorem ComparisonLaws.eventually_sum_face_eq (h : ComparisonLaws σ 𝒟) {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
    (hP : P.IsOver W Q)
    (h1 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1) {β : Type}
    [Fintype β] {Λ' : β → Type} [∀ w, NormedAddCommGroup (Λ' w)] [∀ w, NormedSpace ℝ (Λ' w)]
    [∀ w, FiniteDimensional ℝ (Λ' w)] (e : ∀ w, (Λ' w × ℝ) ≃L[ℝ] Λ)
    (he : Pairwise fun w w' => ¬SameRay ℝ (e w (0, 1)) (e w' (0, 1))) {g : ∀ w, Λ' w → ℝ}
    (hg : ∀ w, ContDiff ℝ ∞ (g w)) {U : ∀ w, Set (Λ' w)} (hU : ∀ w, IsOpen (U w))
    (hUc : ∀ w, IsCompact (closure (U w)))
    (hfar : ∀ᶠ l in cocompact Λ, P.HasDimensionsFrom W {l} 2 ∨
      ∃ w, ((e w).symm l).1 ∈ U w ∧ 0 < faceTime (e w) (g w) l)
    (h0 : ∀ w x, ∀ᶠ t in atTop, ((P.comp (contDiff_faceMap (e w) (hg w) t)).problem
      fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U w} 0) (x y) :
    let K : Entries N N' := fun x y => σ.number hP univ (limits x y)
    ∀ᶠ t in atTop, ((∑ w, basisSign (e w) * (lastSign (Λ' w) * lastSign Unit) *
      σ.number (hP.comp (contDiff_faceMap (e w) (hg w) t)) (U w) (limits x y) : ℤ) : ℂ) =
      boundarySign Λ *
        (K.differentialRight r x y + (-1) ^ (finrank ℝ Λ + 1) * K.differentialLeft r' x y) := by
  intro K
  obtain ⟨C, hC⟩ : ∃ C, F.imaginaryForms.IsEmbedded C :=
    W.isEndSystem.exists_isSobolevPiece_univ.imp' _ fun _ => F.imaginaryForms.isEmbedded
  obtain ⟨K₀, hK₀, hK⟩ := mem_cocompact.1 hfar
  have h2 (e) : Finite (slice N N' e).CriticalClass := by
    rcases e with i | k
    · exact .of_equiv (N i).Generator (N i).classEquiv.symm
    · exact .of_equiv (N' k).Generator (N' k).classEquiv.symm
  obtain ⟨t₀, h3⟩ := eventually_atTop.1 (eventually_all.2 fun w => eventually_all.2 (h0 w))
  let P' : Problem F.theory Λ Unit := P.problem fun _ _ => ()
  have h4 {t w} (ht : t₀ ≤ t) (x) := isRegularTo_level_faceTime hC (hg w) (h3 t ht w x)
  have h5 (w) : F.theory.IsCondition fun (l : Λ) (_ : M → FormSpace) => faceTime (e w) (g w) l :=
    F.theory.isCondition_of_contDiff (contDiff_faceTime (e w) (hg w))
  -- solutions of dimension zero do not come far out
  have h6 {x z} (hz : z ∈ P'.solutions {z | z.2 ∈ W.withLimits x}) (hz0 : P'.HasDimension z 0) {w}
      (hw : ((e w).symm z.1).1 ∈ U w) : faceTime (e w) (g w) z.1 < t₀ := by
    by_contra! ht
    have h6 := (h4 ht x).nonneg (Problem.mem_solutions_level.2 ⟨⟨hz.1, hz.2, hw⟩, rfl⟩)
      (hz0.level hz.1.isField (h5 w) _) (by norm_num)
    norm_num at h6
  filter_upwards [eventually_exists_levelFunction he hg hU (fun w => (hUc w).isBounded.subset
    subset_closure) hK₀, eventually_ge_atTop t₀, eventually_gt_atTop 0]
    with t ⟨hd, φ, hφ, hφc, hφK, hφw⟩ ht ht0
  have h7 {x z} (hz : z ∈ P'.solutions {z | z.2 ∈ W.withLimits x}) {d : ℤ} (hd1 : d ≤ 1)
      (hzd : P'.HasDimension z d) : φ z.1 < 0 ∨
        ∃ w, ((e w).symm z.1).1 ∈ U w ∧ 0 < faceTime (e w) (g w) z.1 := by
    by_cases h7 : z.1 ∈ K₀
    · exact .inl (hφK _ h7)
    · exact (hK h7).imp_left fun h8 => absurd (h8 z ⟨hz.1, hz.2, hzd⟩ rfl) (by omega)
  -- near the level the function is the distance to a face
  have h8 {w l} (hw : ((e w).symm l).1 ∈ U w) (hw0 : 0 < faceTime (e w) (g w) l)
      (hl : faceTime (e w) (g w) l = t) : (P'.level (fun l _ => φ l) 0).AgreesNear
        (P'.level (fun l _ => faceTime (e w) (g w) l) t) l :=
    ((hφw w l hw hw0).2.2 hl).mono fun m hm =>
      ⟨rfl, rfl, funext fun A => congrArg (Prod.mk ()) ((sub_zero (φ m)).trans hm)⟩
  have h9 {x z} (hz : z ∈ P'.solutions {z | z.2 ∈ W.withLimits x}) {d : ℤ} (hd1 : d ≤ 1)
      (hzd : P'.HasDimension z d) (hz0 : φ z.1 = 0) : ∃ w, ((e w).symm z.1).1 ∈ U w ∧
        0 < faceTime (e w) (g w) z.1 ∧ faceTime (e w) (g w) z.1 = t := by
    obtain ⟨w, hw, hw0⟩ := (h7 hz hd1 hzd).resolve_left hz0.not_lt
    obtain ⟨h9, h10, -⟩ := hφw w z.1 hw hw0
    exact ⟨w, hw, hw0, le_antisymm (not_lt.1 fun h => (h10 h).ne' hz0)
      (not_lt.1 fun h => (h9 h).ne hz0)⟩
  have h10 (x) : (P'.level (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 := by
    intro z hz L hL hF hd
    obtain ⟨hz1, hz2⟩ := Problem.mem_solutions_level.1 hz
    obtain ⟨w, hw, hw0, hwt⟩ := h9 hz1 (by linarith) (Problem.HasDimension.of_level
      ⟨L, hL, hF, rfl⟩) hz2
    exact h4 ht x z ⟨(h8 hw hw0 hwt).isSolution hz.1, hz.2, hw⟩ L
      ((h8 hw hw0 hwt).isLinearization hL) hF hd
  obtain ⟨h11, h12⟩ := h.number_level_eq hP hφ one_half_pos hφc
    (fun x => (h1 x).mono fun z hz => hz.1) h10 x y
  have h13 : entries (σ.signs hP) P' {l | φ l < 0} = K := by
    funext x y
    refine congrArg _ (σ.number_congr hP (U' := univ) fun z hz hz0 => ⟨fun _ => trivial,
      fun _ => ?_⟩)
    rcases h7 hz zero_le_one hz0 with h | ⟨w, hw, hw0⟩
    · exact h
    · exact (hφw w z.1 hw hw0).1 ((h6 hz hz0 hw).trans_le ht)
  rw [h13] at h12
  refine (congrArg Int.cast ?_).trans h12
  -- the solutions on the level are those over the faces
  let R (w : β) : Problem F.theory Λ (Unit × ℝ) := P'.level (fun l _ => faceTime (e w) (g w) l) t
  let S (w : β) : Set (Λ × (M → FormSpace)) :=
    {z | z.2 ∈ W.withLimits (limits x y) ∧ ((e w).symm z.1).1 ∈ U w}
  have h14 {w z} (hz : z ∈ (R w).solutions (S w)) : (P'.level (fun l _ => φ l) 0).AgreesNear
      (R w) z.1 := by
    have h14 := (Problem.mem_solutions_level.1 hz).2
    exact h8 hz.2.2 (ht0.trans_eq h14.symm) h14
  have h15 (w) : (R w).IsCounted (S w) fun z =>
      (σ.signs hP (limits x y)).sgn (Ψ := Unit × ℝ) z ((R w).linearization z) := by
    have h15 : F.theory.IsCondition fun (l : Λ) (_ : M → FormSpace) =>
        ((), faceTime (e w) (g w) l - t) :=
      F.theory.isCondition_of_contDiff (f := fun l => ((), faceTime (e w) (g w) l - t))
        (contDiff_const.prodMk ((contDiff_faceTime (e w) (hg w)).sub contDiff_const))
    refine Problem.isCounted_of_finite (fun z hz z' hz' h h' hr =>
      ((σ.isCoherent hP).isInvariant _).sgn_eq h15 hz.1.isField hz'.1.isField hz.2.1 hz'.2.1 h h'
        hr) (.of_injective (fun c => (⟦⟨c.1.out.1, (h14 c.1.out.2).symm.isSolution c.1.out.2.1,
          c.1.out.2.2.1, c.2.hasDimension.of_level⟩⟧ : Quotient ((P'.level (fun l _ => φ l)
            0).setoid (W.ofDimension P' (limits x y) 1)))) fun c c' hc => Subtype.ext ?_)
    obtain ⟨h16, h17⟩ := Quotient.exact (s := Problem.setoid _ _) hc
    rw [← c.1.out_eq, ← c'.1.out_eq]
    exact Quotient.sound (s := (R w).setoid (S w)) ⟨h16, h17⟩
  rw [Problem.number, Problem.count_eq_sum_count (fun _ l => l) h15]
  · exact Finset.sum_congr rfl fun w _ =>
      (σ.number_level_faceTime hP hC (e w) (hg w) t (U w) _).symm
  · rintro w z hz ⟨L, hL, hi⟩
    have h16 := (h14 hz).symm.isLinearization hL
    exact ⟨⟨(h14 hz).symm.isSolution hz.1, hz.2.1⟩, ⟨L, h16, hi⟩, congrArg _
      (h16.linearization_eq.trans hL.linearization_eq.symm)⟩
  · intro z hz hr
    obtain ⟨h16, h17⟩ := Problem.mem_solutions_level.1 hz
    obtain ⟨w, hw, hw0, hwt⟩ := h9 h16 le_rfl hr.hasDimension.of_level h17
    obtain ⟨L, hL, hi⟩ := hr
    exact ⟨w, z.1, rfl, ⟨L, (h8 hw hw0 hwt).isLinearization hL, hi⟩, fun A hA =>
      ⟨(h8 hw hw0 hwt).isSolution hA.1, hA.2, hw⟩⟩
  · intro w z hz _ w' z' hz' _ h
    have h16 := (Problem.mem_solutions_level.1 hz').2.symm.le
    rw [← h] at h16
    exact ⟨hd w w' z.1 hz.2.2 (h ▸ hz'.2.2)
      (ht0.trans_eq (Problem.mem_solutions_level.1 hz).2.symm) h16, h⟩

end FurtherProofs.InstantonKnot.Bordism
