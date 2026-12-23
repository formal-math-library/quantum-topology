/-
Framings of the linearised equation along a trajectory of singular connections.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.PathPairs
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.InstantonFloer.SobolevSections.Framings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OneEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.ConstantSign
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.EndSigns
import Canon.Lemmas.FurtherProofs.SingularForms.CriticalPoints
import Canon.Lemmas.FurtherProofs.SingularSigns.LineFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.PathTerms
import Canon.Lemmas.FurtherProofs.SingularSigns.Structures
import Canon.Lemmas.FurtherProofs.SingularSigns.TransitionLines

/-!
# Framings along trajectories

The linearised equation along a trajectory of singular connections is an operator over the cylinder
over an orbifold.  With a small weight it has framings by smooth sections with compact support.  For
a trajectory of index one some of them are positive on its velocity.  They have the sign of the
equation without a weight.

## Main results

* `FurtherProofs.Orbifold.IsSphere.operator_mem_lines`: the linearised equation.
* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.index_eq`: its framings and its index.
* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.hasSign_velocity`: **framings which are positive
  on the velocity**.
-/

open scoped Manifold Quaternion BoundedContinuousFunction Topology
open Set SingularInstanton MeasureTheory Filter Module
open ContinuousLinearMap (IsFredholm)
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (Cover)
open InstantonKnot (BorderFunction ImaginaryForm IsOperatorClass Orients OrientsMoving carried
  corner corner_carried imaginaryPair imaginaryPart isInvertible_carried pathForm pathVelocity)

set_option maxSynthPendingDepth 3

section Operators

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

private theorem sub_const_zero (c : ℝ →ᵇ C →L[ℝ] C) : c - .const ℝ ((0 : ℝ) • .id ℝ C) = c := by
  ext t x
  simp

private theorem sub_zero_smul_id (c : C →L[ℝ] C) : c - (0 : ℝ) • .id ℝ C = c := by
  simp

private theorem eq_one_sub_zero_smul_add (x y : C) : x = (1 - (0 : ℝ)) • x + (0 : ℝ) • y := by
  simp

variable {E F P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {a : E ≃L[ℝ] P} {a' : F ≃L[ℝ] Q} {L : E →L[ℝ] F} {K : P →L[ℝ] Q}
  {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 1 → ℝ)} {j : E}

/-- The index in other coordinates. -/
private theorem index_eq_of_carried (hK : ∀ x, a' (L x) = K (a x)) (hF : IsFredholm K) :
    K.toLinearMap.index = L.toLinearMap.index := by
  have h1 : (a'.symm : Q →L[ℝ] F) ∘L K ∘L (a : E →L[ℝ] P) = L :=
    ContinuousLinearMap.ext fun x => a'.symm_apply_eq.2 (hK x).symm
  rw [← h1]
  exact (FloerAnalysis.isFredholm_equiv_comp hF a a'.symm).2.symm

/-- The solutions of an equation which one further equation makes an isomorphism. -/
private theorem surjective_of_carried (hS : S.IsInvertible) (h0 : (S (j, 0)).1 = 0)
    (hj : 0 < (S (j, 0)).2 0) (hK : ∀ x, a' (corner S x) = K (a x)) {p : P} (hp : p = a j) :
    Function.Surjective K ∧ K.ker = ℝ ∙ p ∧ p ≠ 0 := by
  subst hp
  have h1 (x : E × (Fin 0 → ℝ)) : a' (S x).1 = K (a x.1) :=
    (congrArg (fun p => a' (S (x.1, p)).1) (Subsingleton.elim _ _)).trans (hK x.1)
  refine ⟨fun y => ?_, le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    ((h1 (j, 0)).symm.trans ((congrArg a' h0).trans (map_zero a')))), fun h => hj.ne' ?_⟩
  · obtain ⟨x, hx⟩ := hS.surjective (a'.symm y, 0)
    exact ⟨a x.1, (h1 x).symm.trans ((congrArg (a' ·.1) hx).trans (a'.apply_symm_apply y))⟩
  · obtain ⟨x, rfl⟩ := a.surjective x
    have h2 : (S (x, 0)).1 = 0 :=
      a'.injective ((h1 (x, 0)).trans ((show K (a x) = 0 from hx).trans (map_zero a').symm))
    have h3 : S (x, 0) = S (((S (x, 0)).2 0 / (S (j, 0)).2 0) • (j, 0)) := by
      rw [map_smul]
      refine Prod.ext (h2.trans (by rw [Prod.smul_fst, h0, smul_zero])) (funext fun i => ?_)
      rw [Subsingleton.elim i 0]
      exact (div_mul_cancel₀ _ hj.ne').symm
    exact Submodule.mem_span_singleton.2 ⟨_, (map_smul a _ _).symm.trans
      (congrArg (a ·.1) (hS.injective h3)).symm⟩
  · rw [a.map_eq_zero_iff.1 h, Prod.mk_zero_zero, map_zero]
    rfl

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace P] [CompleteSpace Q] {X : Type*}
  [AddCommGroup X] [Module ℝ X] {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
  {W : Realisation U₀ T₀ Q₀ P Q} {D : X → X} {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}
  {b : Border X X} {u : U₀}

/-- Framings by one equation which is positive on the solutions have the same sign. -/
private theorem hasSign_of_orients (hσ : Orients 𝒟 σ) (h𝒟 : IsOperatorClass 𝒟) (hS : corner S ∈ 𝒟)
    (hSi : S.IsInvertible) (h0 : (S (j, 0)).1 = 0) (hj : 0 < (S (j, 0)).2 0)
    (hK : ∀ x, a' (corner S x) = K (a x)) (hD : W.Realises D K) (hF : IsFredholm K)
    (hb : b.IsFraming D U₀ T₀ Q₀) (hm : b.m = 0) (hn : b.n = 1) (hu : W.emb u = a j)
    (hbu : ∀ i, 0 < b.Q u i) : W.HasSign K (σ.carried a a') b (σ S) := by
  obtain ⟨R, hR⟩ := W.exists_isExtension hb.1 hb.2.1 K
  have hRi := hR.isInvertible hD hF hb
  refine ⟨R, hR, hRi, ?_⟩
  have h1 : corner (carried a.symm a'.symm R) = corner S := by
    rw [corner_carried, hR.corner_eq]
    exact ContinuousLinearMap.ext fun x => a'.symm_apply_eq.2 (hK x).symm
  have i : Fin b.n := ⟨0, hn ▸ one_pos⟩
  have h2 := (hσ.orientation h𝒟).sign_eq_sign_apply_mul (z := ⟨corner S, hS⟩) hm hn rfl hSi h1
    (isInvertible_carried hRi) h0 hj i
  have h3 : (carried a.symm a'.symm R (j, 0)).2 i = b.Q u i := by
    have h4 := congrFun (hR.snd_eq u 0) i
    rw [hu, Matrix.mulVec_zero, add_zero] at h4
    exact h4
  rw [h3, sign_pos (hbu i)] at h2
  exact h2.trans (one_mul _)

end Operators

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm} {𝒮 : WeightedSpaces N V G}
  {D : PairPath → PairPath} {c : ℝ →ᵇ N.ZeroTerm} {c₀ c₁ : N.ZeroTerm}
  {b : Border PairPath PairPath} {ε₀ ε : ℝ}

namespace WeightedSpaces.IsLine

/-- The index does not depend on the weight. -/
private theorem index_pairLine_sub (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁))
    (hi : ∀ ε ∈ Icc 0 ε₀, (N.line (.const ℝ (c₀ - ε • .id ℝ _))).IsInvertible ∧
      (N.line (.const ℝ (c₁ - ε • .id ℝ _))).IsInvertible) (hε : ε ∈ Icc 0 ε₀) :
    (N.pairLine (c - .const ℝ (ε • .id ℝ _))).toLinearMap.index = (N.line c).toLinearMap.index := by
  have hF (ε : Icc 0 ε₀) : IsFredholm (N.pairLine (c - .const ℝ ((ε : ℝ) • .id ℝ _))) :=
    SliceDatum.isFredholm_pairLine (h₀.sub_const _) (h₁.sub_const _) (hi ε ε.2).1 (hi ε ε.2).2
  have : PreconnectedSpace (Icc 0 ε₀) := Subtype.preconnectedSpace isPreconnected_Icc
  have h0 : (0 : ℝ) ∈ Icc 0 ε₀ := ⟨le_rfl, hε.1.trans hε.2⟩
  have h1 : Continuous fun ε : ℝ => N.pairLine (c - .const ℝ (ε • .id ℝ _)) :=
    (continuous_lineOperator (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) N.bundle.imaginaryPairs
      _).comp (continuous_sub_const c _)
  have h2 := (FloerAnalysis.isFredholm_index_eq_of_preconnected (h1.comp continuous_subtype_val)
    (fun ε => ⟨(hF ε).finite_ker, (hF ε).isClosed_range⟩) (hF ⟨0, h0⟩) ⟨ε, hε⟩).2
  exact h2.trans ((index_eq_of_carried (toPairs_line_eq _) (hF ⟨0, h0⟩)).trans
    (congrArg (fun c => (N.line c).toLinearMap.index) (sub_const_zero c)))

/-- The index of a framing is that of the operator. -/
private theorem index_eq (hD : 𝒮.IsLine D c) (h₀ : Tendsto c atBot (𝓝 c₀))
    (h₁ : Tendsto c atTop (𝓝 c₁)) (hε₀ : 0 < ε₀) (hi : ∀ ε ∈ Icc 0 ε₀,
      (N.line (.const ℝ (c₀ - ε • .id ℝ _))).IsInvertible ∧
        (N.line (.const ℝ (c₁ - ε • .id ℝ _))).IsInvertible)
    (hb : (cylinderData V G).IsFraming D b) :
    (b.n : ℤ) - b.m = (N.line c).toLinearMap.index := by
  obtain ⟨ε, hbε, hε⟩ := (hb.2.and (Ioc_mem_nhdsGT hε₀)).exists
  rw [hD.domain_eq ε, ← 𝒮.coe_values ε] at hbε
  have hε' := Ioc_subset_Icc_self hε
  have hF : IsFredholm (N.pairLine (c - .const ℝ (ε • .id ℝ _))) :=
    SliceDatum.isFredholm_pairLine (h₀.sub_const _) (h₁.sub_const _) (hi ε hε').1 (hi ε hε').2
  obtain ⟨S, hS⟩ := (𝒮.realisation ε).exists_isExtension hbε.1 hbε.2.1 _
  have h1 := (PropertyP.isFredholm_of_prod (hS.isInvertible (hD.realises ε) hF hbε)).2
  rw [← index_pairLine_sub h₀ h₁ hi hε', ← hS.corner_eq]
  exact Eq.trans (by simp; rfl) h1.symm

/-- A form which is positive on the solutions frames the operator without a weight. -/
private theorem exists_isFraming_zero (hD : 𝒮.IsLine D c) {u : 𝒮.unknowns 0}
    (hu : (𝒮.realisation 0).emb u ≠ 0)
    (hs : Function.Surjective (N.pairLine (c - .const ℝ ((0 : ℝ) • .id ℝ _))))
    (hk : (N.pairLine (c - .const ℝ ((0 : ℝ) • .id ℝ _))).ker = ℝ ∙ (𝒮.realisation 0).emb u) :
    ∃ q ∈ (cylinderData V G).testForms, 0 < q (ofClass u) ∧
      (classBorder (⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ : Border PairPath PairPath)).IsFraming
        ((cylinderData V G).extend D 0) (𝒮.unknowns 0) (𝒮.values 0) (cylinderData V G).forms := by
  have h1 : ∃ q ∈ (cylinderData V G).testForms, q (ofClass u) ≠ 0 := by
    by_contra! h
    have h0 : (u : SectionClass) = 0 := by
      refine 𝒮.eq_zero ((𝒮.areWeightedPaths 0).le u.2) fun q hq => ?_
      obtain ⟨q, hq, rfl⟩ := hq
      exact h q hq
    exact hu ((congrArg _ (Subtype.ext h0 : u = 0)).trans (map_zero _))
  have h2 : ∃ q ∈ (cylinderData V G).testForms, 0 < q (ofClass u) := by
    obtain ⟨q, hq, hqu⟩ := h1
    rcases hqu.lt_or_gt with h | h
    · exact ⟨_, SobolevData.neg_mem_testForms hq, neg_pos.2 h⟩
    · exact ⟨q, hq, h⟩
  obtain ⟨q, hq, hqu⟩ := h2
  have h3 := Realisation.isFraming_of_ker_eq_span (hD.realises 0) hs hk
    (q := fun u => q (ofClass u)) ⟨q, hq, rfl⟩ hqu
  refine ⟨q, hq, hqu, ?_⟩
  have h4 : (Fin.elim0 : Fin 0 → SectionClass) = fun j => toClass (j.elim0 : PairPath) :=
    funext fun j => j.elim0
  rw [h4] at h3
  exact h3

variable (hD : 𝒮.IsLine D c) (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁))
  (hε₀ : 0 < ε₀) (hi : ∀ ε ∈ Icc 0 ε₀, (N.line (.const ℝ (c₀ - ε • .id ℝ _))).IsInvertible ∧
    (N.line (.const ℝ (c₁ - ε • .id ℝ _))).IsInvertible)
  {S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 1 → ℝ)} (hS : S.IsInvertible)
  (hSc : corner S = N.line c) {j : N.bundle.cylinder.imaginaryForms.jets}
  (h0 : (S (j, 0)).1 = 0) (hj : 0 < (S (j, 0)).2 0) {u : 𝒮.unknowns 0}
  (hu : (𝒮.realisation 0).emb u = N.bundle.toPairJets j)

include hSc in
private theorem toPairs_corner (x : N.bundle.cylinder.imaginaryForms.jets) :
    toPairs N.frame (corner S x) =
      N.pairLine (c - .const ℝ ((0 : ℝ) • .id ℝ _)) (N.bundle.toPairJets x) :=
  (congrArg (toPairs N.frame) (DFunLike.congr_fun hSc x)).trans ((toPairs_line_eq c x).trans
    (congrArg (fun c => N.pairLine c (N.bundle.toPairJets x)) (sub_const_zero c).symm))

include hD h₀ h₁ hε₀ hi hS hSc h0 hj hu

/-- Framings which are positive on the solutions. -/
private theorem exists_isFraming_pos : ∃ q ∈ (cylinderData V G).testForms, 0 < q (ofClass u) ∧
    (cylinderData V G).IsFraming D ⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ := by
  have h2 := surjective_of_carried hS h0 hj (toPairs_corner hSc) hu
  have h3 := exists_isFraming_zero hD h2.2.2 h2.1 h2.2.1
  obtain ⟨q, hq, hqu, h3⟩ := h3
  have h4 : (cylinderData V G).IsTestBorder ⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ :=
    ⟨fun j => j.elim0, fun _ => hq⟩
  refine ⟨q, hq, hqu, h4, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  rw [hD.domain_eq, ← 𝒮.coe_values]
  exact hD.isFraming_of_isFraming h₀ h₁ ordConnected_Icc hi h4 (left_mem_Icc.2 hε₀.le)
    (Ioc_subset_Icc_self hε) h3

/-- Framings which are positive on the solutions have the sign of the operator without a weight. -/
private theorem hasSign_of_pos {σ : N.WeightSigns} (hσ : ∃ D, OrientsMoving D (fun ε : Icc 0 ε₀ =>
      N.lines (-1) (c₁ - (ε : ℝ) • .id ℝ _) (c₀ - (ε : ℝ) • .id ℝ _)) fun ε => σ ε)
    (hb : (cylinderData V G).IsFraming D b) (hm : b.m = 0) (hn : b.n = 1)
    (hbu : ∀ i, 0 < b.Q (ofClass u) i) : 𝒮.HasSign c σ b (σ 0 S) := by
  have hz := left_mem_Icc.2 hε₀.le
  have h1 := (hb.2.and (Ioc_mem_nhdsGT hε₀)).exists
  obtain ⟨ε, hbε, hε⟩ := h1
  rw [hD.domain_eq ε, ← 𝒮.coe_values ε] at hbε
  have hf (ε' : ℝ) (hε' : ε' ∈ Icc 0 ε₀) := hD.isFraming_of_isFraming h₀ h₁ ordConnected_Icc hi hb.1
    (Ioc_subset_Icc_self hε) hε' hbε
  have h2 : corner S ∈ N.lines (-1) (c₁ - (0 : ℝ) • .id ℝ _) (c₀ - (0 : ℝ) • .id ℝ _) := by
    have h2 (t : ℝ) : c (-t) = c (-1 * t) := congrArg c (neg_one_mul t).symm
    have h3 : corner S ∈ N.lines (-1) c₁ c₀ := ⟨c, (h₁.comp tendsto_neg_atBot_atTop).congr h2,
      (h₀.comp tendsto_neg_atTop_atBot).congr h2, hSc⟩
    exact (congrArg₂ (fun c₁ c₀ => corner S ∈ N.lines (-1) c₁ c₀) (sub_zero_smul_id c₁)
      (sub_zero_smul_id c₀)).mpr h3
  have h3 := hσ
  obtain ⟨_, h3⟩ := h3
  have h4 := hasSign_of_orients (h3.orients ⟨0, hz⟩) (h3.isOperatorClass ⟨0, hz⟩) h2 hS h0 hj
    (toPairs_corner hSc) (hD.realises 0) (SliceDatum.isFredholm_pairLine (h₀.sub_const _)
      (h₁.sub_const _) (hi 0 hz).1 (hi 0 hz).2) (hf 0 hz) hm hn hu hbu
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε' hε'
  exact hD.hasSign_of_hasSign h₀ h₁ ordConnected_Icc hσ hb.1 hf hz (Ioc_subset_Icc_self hε') h4

/-- Framings which are positive on a solution `p`. -/
private theorem hasSign_of_forall_eq {p : PairPath} (hp : ∀ q ∈ (cylinderData V G).testForms,
      q (ofClass u) = q p) (hε : 0 < ε) {σ : N.WeightSigns} (hσ : ∃ D, OrientsMoving D
        (fun ε : Icc 0 ε => N.lines (-1) (c₁ - (ε : ℝ) • .id ℝ _) (c₀ - (ε : ℝ) • .id ℝ _))
          fun ε => σ ε) :
    (∃ b : Border PairPath PairPath, b.m = 0 ∧ b.n = 1 ∧ (cylinderData V G).IsFraming D b ∧
      ∀ i, 0 < b.Q p i) ∧
    ∀ b : Border PairPath PairPath, b.m = 0 → b.n = 1 → (cylinderData V G).IsFraming D b →
      (∀ i, 0 < b.Q p i) → 𝒮.HasSign c σ b (σ 0 S) := by
  have h1 := lt_min hε₀ hε
  replace hi (ε' : ℝ) (hε' : ε' ∈ Icc 0 (min ε₀ ε)) := hi ε' ⟨hε'.1, hε'.2.trans (min_le_left _ _)⟩
  refine ⟨?_, fun b hm hn hb hbu => hD.hasSign_of_pos h₀ h₁ h1 hi hS hSc h0 hj hu
    (exists_orientsMoving_mono
      (𝒟 := fun ε => N.lines (-1) (c₁ - ε • .id ℝ _) (c₀ - ε • .id ℝ _))
      (Icc_subset_Icc_right (min_le_right ε₀ ε)) hσ) hb hm hn fun i =>
        (hbu i).trans_eq (hp _ (hb.1.2 i)).symm⟩
  have h2 := hD.exists_isFraming_pos h₀ h₁ h1 hi hS hSc h0 hj hu
  obtain ⟨q, hq, hqu, h2⟩ := h2
  exact ⟨_, rfl, rfl, h2, fun _ => hqu.trans_eq (hp q hq)⟩

end WeightedSpaces.IsLine

/-- Forms which integrate against smooth sections with compact support see the values over the
complement. -/
private theorem testForms_congr {q : PairPath → ℝ} (hq : q ∈ (cylinderData V G).testForms)
    {u u' : PairPath}
    (h : ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V → valueAt u p = valueAt u' p) :
    q u = q u' := by
  obtain ⟨η, ⟨-, -, -, K, -, hKV, h0⟩, rfl⟩ := hq
  refine integral_congr_ae ?_
  filter_upwards [h] with p hp
  by_cases hV : toQuaternion p.2 ∈ V
  · rw [hp hV]
  · have h1 := h0 p.1 (toQuaternion p.2) fun h2 => hV (hKV _ h2)
    simp [valueAt, h1.1, h1.2]

variable [CompactSpace (Cover (𝓡 3) N.Slice)]

/-- **The linearised equation along a trajectory** is an operator over the cylinder whose limits are
those of the critical connections. -/
theorem IsSphere.operator_mem_lines (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) {α β : Form} (hα : α ∈ criticalSet V G A₀ f)
    (hβ : β ∈ criticalSet V G A₀ f) {A : ℝ → Form} (hA : IsFlowLine V G A₀ f α β A)
    {X Y : {B // N.term.IsCritical B}} (hX : X.1 = toForm V R r N.bundle (α - A₀))
    (hY : Y.1 = toForm V R r N.bundle (β - A₀)) :
    N.operator (pathForm fun t => toForm V R r N.bundle (A t - A₀)) ∈
      N.lines (-1) (N.term.limitTerm Y.2.1) (N.term.limitTerm X.2.1) :=
  SliceDatum.operator_mem_lines finrank_euclideanSpace_fin
    (hX ▸ hY ▸ h.isTrajectory_toForm hf hα.1 hβ.1 hA)

namespace WeightedSpaces.IsReadBy

variable (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
  (hf : IsTermOf V R r G A₀ f N.term) (hN : N.term.IsRegular) (hw : ∀ a, SmoothOn (w a) V)
  (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x) {α β : Form}
  (hα : α ∈ criticalSet V G A₀ f) (hβ : β ∈ criticalSet V G A₀ f) {A : ℝ → Form}
  (hA : IsFlowLine V G A₀ f α β A)

include h𝒮 h hα hβ hA

/-- **The velocity** of a trajectory as an official section. -/
private theorem exists_velocity {j : N.bundle.cylinder.imaginaryForms.jets}
    (hj : N.bundle.cylinder.imaginaryForms.IsJet j.1 fun p => imaginaryPart
      (pathForm (pathVelocity fun t => toForm V R r N.bundle (A t - A₀)) p)) :
    ∃ u : 𝒮.unknowns 0, (𝒮.realisation 0).emb u = N.bundle.toPairJets j ∧
      ∀ q ∈ (cylinderData V G).testForms,
        q (ofClass u) = q fun t => (0, fun a x => deriv (fun s => A s a x) t) := by
  have hw := 𝒮.areWeightedPaths 0
  have h0 := hw.surjective_emb (N.bundle.toPairJets j)
  obtain ⟨u, hu⟩ := h0
  refine ⟨u, hu, fun q hq => testForms_congr hq (h𝒮.valueAt_ofClass_eq h ⟨u, hw.le u.2⟩ ?_)⟩
  have h1 : (𝒮.realisation 0).tgt ⟨u, hw.le u.2⟩ =
      toPairs N.frame (N.bundle.cylinder.imaginaryForms.jetValue j) :=
    (hw.jetValue_emb u).symm.trans ((congrArg _ hu).trans (QuaternionBundle.jetValue_toPairJets j))
  rw [h1]
  have h2 := (h.isConnectionPath_toForm hα.1 hβ.1 hA).velocity
  filter_upwards [coeFn_toPairs (N.bundle.cylinder.imaginaryForms.jetValue j), hj.fst_ae_eq]
    with p h3 h4 hx
  rw [h3, zero_mul, Real.exp_zero, one_smul]
  exact (congrArg (fun a => (imaginaryPair a).1) h4).trans ((imaginaryPair_pathForm
    ((h2.isConnection p.1).2 p.2)).trans (congrArg (fun b => WithLp.toLp 2 ((0 : ℍ[ℝ]), b))
      (h.hasDerivAt_toForm hA p.1 hx).deriv))

include hf hw hv

/-- The linearised equation on the official sections. -/
private theorem isLine_linearizedOperator (hc : ∀ t (ht : N.bundle.IsConnection
    (toForm V R r N.bundle (A t - A₀))), c t = N.term.limitTerm ht) :
    𝒮.IsLine (linearizedOperator V G f A) c := by
  have h1 := h.isConnectionPath_toForm hα.1 hβ.1 hA
  have h2 : linearizedOperator V G f A = transitionOperator V G f w A fun _ => 0 := by
    funext u t
    simp [linearizedOperator, transitionOperator]
  rw [h2]
  exact h𝒮.isLine_transitionOperator h hf hw hv hA.2.2.1 h1 continuous_const fun t =>
    (hc t (h1.isConnection t)).trans (eq_one_sub_zero_smul_add _ _)

variable [ConnectedSpace N.Slice]
include hN

/-- **The linearised operator** of a trajectory has framings, and they have its index. -/
theorem index_eq : (∃ b, (cylinderData V G).IsFraming (linearizedOperator V G f A) b) ∧
    ∀ b, (cylinderData V G).IsFraming (linearizedOperator V G f A) b → (b.n : ℤ) - b.m =
      (N.operator (pathForm fun t => toForm V R r N.bundle (A t - A₀))).toLinearMap.index := by
  have h1 := h.isConnectionPath_toForm hα.1 hβ.1 hA
  have hα' := (h.isCritical_toForm_iff hf hα.1).2 hα.2
  have hβ' := (h.isCritical_toForm_iff hf hβ.1).2 hβ.2
  have h2 := h.exists_limitTerm_path hf hα.1 hβ.1 hA h1 hα'.1 hβ'.1
  obtain ⟨c, hc, h₀, h₁⟩ := h2
  have hD := isLine_linearizedOperator h𝒮 h hf hw hv hα hβ hA fun t _ => hc t
  have := N.term.finite_criticalClass hN
  have h3 := SliceDatum.exists_forall_isInvertible_line hN v
  obtain ⟨ε₀, hε₀, hi⟩ := h3
  have h4 := SliceDatum.exists_areSmallSigns (N.term.inner_limitTerm hα'.1)
    (N.term.inner_limitTerm hβ'.1)
  obtain ⟨σ, hσ⟩ := h4
  refine ⟨hD.exists_isFraming hσ h₀ h₁, fun b hb => ?_⟩
  rw [hD.index_eq h₀ h₁ hε₀ (fun ε hε => ⟨hi ε hε (.inl ⟨_, hα'⟩), hi ε hε (.inl ⟨_, hβ'⟩)⟩) hb]
  exact congrArg (fun L => LinearMap.index (ContinuousLinearMap.toLinearMap L))
    (SliceDatum.operator_eq_line h1 (SliceDatum.isField_pathForm finrank_euclideanSpace_fin
      (h.isTrajectory_toForm hf hα.1 hβ.1 hA)) hc).symm

variable {X Y : {B // N.term.IsCritical B}} (hX : X.1 = toForm V R r N.bundle (α - A₀))
  (hY : Y.1 = toForm V R r N.bundle (β - A₀)) {j : N.bundle.cylinder.imaginaryForms.jets}
  {S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 1 → ℝ)}
  (hS : N.IsVelocityOperator (fun t => toForm V R r N.bundle (A t - A₀)) j S)

include hX hY hS

/-- **A framing which is positive on the velocity** has the sign of the linearised equation without
a weight. -/
theorem hasSign_velocity (hε₀ : 0 < ε₀) {σ : N.WeightSigns} (hσ : ∃ D, OrientsMoving D
      (fun ε : Icc 0 ε₀ => SliceDatum.endLines v ε (.inl Y) (.inl X)) fun ε => σ ε) :
    (∃ b : Border PairPath PairPath, b.m = 0 ∧ b.n = 1 ∧
      (cylinderData V G).IsFraming (linearizedOperator V G f A) b ∧
        ∀ i, 0 < b.Q (fun t => (0, fun a x => deriv (fun s => A s a x) t)) i) ∧
    ∀ b : Border PairPath PairPath, b.m = 0 → b.n = 1 →
      (cylinderData V G).IsFraming (linearizedOperator V G f A) b →
      (∀ i, 0 < b.Q (fun t => (0, fun a x => deriv (fun s => A s a x) t)) i) →
      ∀ c : ℝ →ᵇ N.ZeroTerm, (∀ t (ht : N.bundle.IsConnection (toForm V R r N.bundle (A t - A₀))),
        c t = N.term.limitTerm ht) → 𝒮.HasSign c σ b (σ 0 S) := by
  have h1 := h.isConnectionPath_toForm hα.1 hβ.1 hA
  have ht : N.term.IsTrajectory X.1 Y.1 fun t => toForm V R r N.bundle (A t - A₀) :=
    hX ▸ hY ▸ h.isTrajectory_toForm hf hα.1 hβ.1 hA
  have h2 := ht.exists_limitTerm finrank_euclideanSpace_fin h1.isConnection X.2.1 Y.2.1
  obtain ⟨c, hc, h₀, h₁⟩ := h2
  have hD := isLine_linearizedOperator h𝒮 h hf hw hv hα hβ hA fun t _ => hc t
  have := N.term.finite_criticalClass hN
  have h3 := SliceDatum.exists_forall_isInvertible_line hN v
  obtain ⟨ε₁, hε₁, hi⟩ := h3
  have h3 := exists_velocity h𝒮 h hα hβ hA hS.isJet
  obtain ⟨u, hu, hq⟩ := h3
  have h4 := hD.hasSign_of_forall_eq h₀ h₁ hε₁ (fun ε hε => ⟨hi ε hε (.inl X), hi ε hε (.inl Y)⟩)
    hS.isInvertible (hS.corner_eq.trans (SliceDatum.operator_eq_line h1
      (SliceDatum.isField_pathForm finrank_euclideanSpace_fin ht) hc)) hS.apply_eq_zero hS.pos hu hq
        hε₀ hσ
  refine ⟨h4.1, fun b hm hn hb hbu c' hc' => ?_⟩
  have h5 : c' = c :=
    BoundedContinuousFunction.ext fun t => (hc' t (h1.isConnection t)).trans (hc t).symm
  exact h5 ▸ h4.2 b hm hn hb hbu

end WeightedSpaces.IsReadBy

end FurtherProofs.Orbifold
