/-
Twisted functions on disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumPerturbation

/-!
# Twisted functions on disjoint unions

Twisted functions of class `L²` and `L²_1` on the disjoint union of finitely many framed
four-manifolds are families of such functions on the parts.  The linearised equation of
anti-self-duality is the family of the linearised equations on the parts.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_sigma_lp`,
  `FurtherProofs.PropertyP.Piece.exists_sigma_jets`: twisted functions on disjoint unions.
* `FurtherProofs.PropertyP.Perturbation.IsSum.isLinearization`: the linearised equation.
* `FurtherProofs.PropertyP.Piece.sigma_leftLp`,
  `FurtherProofs.PropertyP.Piece.sigma_leftJets`: the complex structures on forms.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {α : Type*} {M : α → Piece G q} {X : Piece G q}
  {j : ∀ a, M a → X} (hj : ∀ a, IsEmbedding (j a)) (hb : Bijective fun p : Σ a, M a => j p.1 p.2)
include hj hb

/-- Each part of a disjoint union is cut off by a function without derivative. -/
private theorem exists_isTwistedCutoff (a : α) [Nonempty (M a)] :
    ∃ (i : OpenPartialHomeomorph (M a) X) (χ : X → ℝ), ⇑i = j a ∧ i.source = univ ∧
      IsTwistedCutoff G (M a).frame X.frame i 0 (fun _ => 1) χ ∧ ∀ b x, b ≠ a → χ (j b x) = 0 := by
  classical
  obtain ⟨i, hi, his, hit, hij⟩ := (hj a).exists_identification
  set χ : X → ℝ := sigmaElim hb fun b _ => if b = a then 1 else 0
  have h1 : ∀ b x, χ (j b x) = if b = a then 1 else 0 := sigmaElim_apply hb _
  have h2 : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ := contMDiff_of_sigma hj hb fun b => by
    simp only [h1]
    exact contMDiff_const
  refine ⟨i, χ, hi, his, ⟨hij, ⟨contMDiff_const, h2, fun x _ => his ▸ mem_univ x, ?_,
    fun x _ => by rw [hi, h1, if_pos rfl], fun z => ?_, le_rfl, fun k z => ?_⟩,
    fun g x _ => his ▸ mem_univ _, fun g x _ => by rw [hi, (hj a).map_smul], fun g z => ?_⟩,
    fun b x hba => by rw [h1, if_neg hba]⟩
  · rw [hit]
    refine closure_minimal (fun z hz => ?_) (isClosedEmbedding_sigma hj hb a).isClosed_range
    obtain ⟨b, x, rfl⟩ := exists_eq_of_sigma hb z
    rw [mem_support, h1] at hz
    obtain rfl : b = a := by_contra fun h => hz (if_neg h)
    exact ⟨x, rfl⟩
  · obtain ⟨b, x, rfl⟩ := exists_eq_of_sigma hb z
    rw [h1]
    split_ifs <;> simp
  · obtain ⟨b, x, rfl⟩ := exists_eq_of_sigma hb z
    rw [(hj b).frameDeriv_comp h2]
    simp only [h1]
    rw [frameDeriv_fun_const, abs_zero]
  · obtain ⟨b, x, rfl⟩ := exists_eq_of_sigma hb z
    rw [← (hj b).map_smul, h1, h1]

variable [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [MeasurableSpace X] [BorelSpace X]
  [Fintype α]

omit [Fintype α] in
/-- A property holds almost everywhere on a disjoint union if it does on the parts. -/
theorem ae_sigma_iff [Countable α] {p : X → Prop} : (∀ᵐ z ∂frameVolume X.frame, p z) ↔
    ∀ a, ∀ᵐ x ∂frameVolume (M a).frame, p (j a x) := by
  have h1 : ⋃ a, range (j a) = univ := eq_univ_of_forall fun z => by
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    exact mem_iUnion.2 ⟨a, x, rfl⟩
  rw [← Measure.restrict_univ (μ := frameVolume X.frame), ← h1, ae_restrict_iUnion_iff]
  refine forall_congr' fun a => ?_
  rw [← (hj a).map_frameVolume, (hj a).measurableEmbedding.ae_map_iff]

/-- Spaces of classes of functions on a disjoint union are products. -/
private theorem exists_sigma_equiv {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Z : α → Type*} [∀ a, NormedAddCommGroup (Z a)]
    [∀ a, NormedSpace ℝ (Z a)] {v : Y → Lp W 2 (frameVolume X.frame)} (hv : Injective v)
    {w : ∀ a, Z a → Lp W 2 (frameVolume (M a).frame)} (hw : ∀ a, Injective (w a))
    (h : ∀ a (i : OpenPartialHomeomorph (M a) X) (χ : X → ℝ),
      IsTwistedCutoff G (M a).frame X.frame i 0 (fun _ => 1) χ →
        ∃ (R : Y →L[ℝ] Z a) (S : Z a →L[ℝ] Y),
          (∀ F, w a (R F) =ᵐ[frameVolume (M a).frame] fun x => v F (i x)) ∧
          ∀ F, v (S F) =ᵐ[frameVolume X.frame] fun z => χ z • w a F (i.symm z)) :
    ∃ T : Y ≃L[ℝ] ∀ a, Z a, ∀ F a,
      w a (T F a) =ᵐ[frameVolume (M a).frame] fun x => v F (j a x) := by
  classical
  have h1 : ∀ a, ∃ (R : Y →L[ℝ] Z a) (S : Z a →L[ℝ] Y),
      (∀ F, w a (R F) =ᵐ[frameVolume (M a).frame] fun x => v F (j a x)) ∧
      (∀ F, (fun x => v (S F) (j a x)) =ᵐ[frameVolume (M a).frame] w a F) ∧
      ∀ F b, b ≠ a → (fun x => v (S F) (j b x)) =ᵐ[frameVolume (M b).frame] fun x => v 0 (j b x) :=
    fun a => by
    rcases isEmpty_or_nonempty (M a) with ha | ha
    · exact ⟨0, 0, fun F => .of_forall fun x => isEmptyElim x, fun F => .of_forall isEmptyElim,
        fun F b _ => .rfl⟩
    · obtain ⟨i, χ, hi, his, hχ, hχ0⟩ := exists_isTwistedCutoff hj hb a
      obtain ⟨R, S, hR, hS⟩ := h a i χ hχ
      refine ⟨R, S, hi ▸ hR, fun F => ?_, fun F b hba => ?_⟩
      · filter_upwards [(ae_sigma_iff hj hb).1 (hS F) a] with x hx
        have hx' : x ∈ i.source := his ▸ mem_univ x
        rw [hx, ← hi, hχ.cutoff.apply_eq x hx', one_smul, i.left_inv hx']
      · filter_upwards [(ae_sigma_iff hj hb).1 (hS F) b, (ae_sigma_iff hj hb).1 (hS 0) b]
          with x hx hx0
        rw [hx, hχ0 b x hba, zero_smul, ← map_zero S, hx0, hχ0 b x hba, zero_smul]
  choose R S hR hS hS0 using h1
  have h2 : ∀ b F a, R a (S b F) = Pi.single (M := Z) b F a := fun b F a => by
    rcases eq_or_ne a b with rfl | hab
    · rw [Pi.single_eq_same]
      exact hw a (Lp.ext ((hR a (S a F)).trans (hS a F)))
    · rw [Pi.single_eq_of_ne hab, ← map_zero (R a)]
      exact hw a (Lp.ext ((hR a (S b F)).trans ((hS0 b F a hab).trans (hR a 0).symm)))
  have h3 : ∀ F, (∀ a, R a F = 0) → F = 0 := fun F hF =>
    hv (Lp.ext ((ae_sigma_iff hj hb).2 fun a => by
      have h3 := hR a F
      rw [hF, ← map_zero (R a)] at h3
      exact h3.symm.trans (hR a 0)))
  have h4 : ∀ K, ContinuousLinearMap.pi R ((∑ b, S b ∘L .proj b) K) = K := fun K =>
    funext fun a => by simp [h2]
  exact ⟨.equivOfInverse (.pi R) (∑ b, S b ∘L .proj b) (fun F => sub_eq_zero.1 (h3 _ fun a => by
    rw [map_sub, sub_eq_zero]
    exact congrFun (h4 _) a)) h4, fun F a => hR a F⟩

/-- **Twisted square integrable functions** on a disjoint union. -/
theorem exists_sigma_lp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (s : G → W →L[ℝ] W)
    (W₀ : Submodule ℝ W) :
    ∃ T : TwistedLp s W₀ 2 (frameVolume X.frame) ≃L[ℝ]
        ∀ a, TwistedLp s W₀ 2 (frameVolume (M a).frame),
      ∀ F a, (T F a).1 =ᵐ[frameVolume (M a).frame] fun x => F.1 (j a x) := by
  refine exists_sigma_equiv hj hb (W := W) (Y := TwistedLp s W₀ 2 (frameVolume X.frame))
    (Z := fun a => TwistedLp s W₀ 2 (frameVolume (M a).frame)) (v := fun F => F.1)
    Subtype.val_injective (w := fun a F => F.1) (fun a => Subtype.val_injective) fun a i χ h => ?_
  obtain ⟨R, -, hR⟩ := h.exists_cutLp (s := s) (W₀ := W₀)
  obtain ⟨S, -, hS⟩ := h.symm.exists_cutLp (s := s) (W₀ := W₀)
  exact ⟨R, S, fun F => (hR F).trans (.of_forall fun x => one_smul ℝ _), hS⟩

/-- **Twisted functions of class `L²_1`** on a disjoint union. -/
theorem exists_sigma_jets {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (r : G → V →L[ℝ] V) (V₀ : Submodule ℝ V) :
    ∃ T : TwistedJets r V₀ X.isLocalFrameOn ≃L[ℝ] ∀ a, TwistedJets r V₀ (M a).isLocalFrameOn,
      ∀ J a, (T J a).1.1 =ᵐ[frameVolume (M a).frame] fun x => J.1.1 (j a x) := by
  refine exists_sigma_equiv hj hb (W := V × (Fin 4 → V)) (Y := TwistedJets r V₀ X.isLocalFrameOn)
    (Z := fun a => TwistedJets r V₀ (M a).isLocalFrameOn) (v := fun J => J.1.1)
    (Subtype.val_injective.comp Subtype.val_injective) (w := fun a J => J.1.1)
    (fun a => Subtype.val_injective.comp Subtype.val_injective) fun a i χ h => ?_
  obtain ⟨R, -, hR⟩ := h.exists_cutJets (r := r) (V₀ := V₀) (M a).isTwist X.isLocalFrameOn
    (M a).isLocalFrameOn
  obtain ⟨S, -, hS⟩ := h.symm.exists_cutJets (r := r) (V₀ := V₀) X.isTwist (M a).isLocalFrameOn
    X.isLocalFrameOn
  refine ⟨R, S, fun J => (hR J).trans (.of_forall fun x => ?_), fun J => (hS J).trans
    (.of_forall fun z => Prod.ext rfl (funext fun k => ?_))⟩
  · simp [frameDeriv_fun_const]
  · simp [abs_nonpos_iff.1 (h.cutoff.abs_frameDeriv_le k z)]

end Piece

/-- This instance is found in families, too. -/
local instance : NormedSpace ℝ FormSpace := inferInstance

open Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {α : Type*} {M : α → Piece G q} {X : Piece G q}
  {j : ∀ a, M a → X} (hj : ∀ a, IsEmbedding (j a)) (hb : Bijective fun p : Σ a, M a => j p.1 p.2)
  [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [MeasurableSpace X] [BorelSpace X]
  [Fintype α]
  {T : TwistedJets (twistForm q) imaginaryForms X.isLocalFrameOn ≃L[ℝ]
    ∀ a, TwistedJets (twistForm q) imaginaryForms (M a).isLocalFrameOn}
  (hT : ∀ J a, (T J a).1.1 =ᵐ[frameVolume (M a).frame] fun x => J.1.1 (j a x))
  {S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume X.frame) ≃L[ℝ]
    ∀ a, TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (M a).frame)}
  (hS : ∀ F a, (S F a).1 =ᵐ[frameVolume (M a).frame] fun x => F.1 (j a x))
include hj hb

include hT hS in
/-- **The linearised equation** on a disjoint union is given by those on the parts. -/
theorem Perturbation.IsSum.isLinearization {P : Perturbation (I := 𝓡 4) X.frame q}
    {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).frame q} (h : P.IsSum Q j) {A : Fin 4 → X → ℍ[ℝ]}
    {D : TwistedJets (twistForm q) imaginaryForms X.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume X.frame)}
    {D' : ∀ a, TwistedJets (twistForm q) imaginaryForms (M a).isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (M a).frame)}
    (hD' : ∀ a, IsLinearization (M a).isLocalFrameOn (Q a) (fun i x => A i (j a x)) (D' a))
    (hD : ∀ J a, S (D J) a = D' a (T J a)) :
    IsLinearization X.isLocalFrameOn P A D := fun J w hw => (ae_sigma_iff hj hb).2 fun a => by
  have hw' : IsSmoothJet (T J a) fun x => w (j a x) := by
    refine ⟨hw.contMDiff.comp (hj a).contMDiff, ⟨fun x => hw.isCarried.mem _, fun g x => ?_⟩, ?_⟩
    · rw [(hj a).map_smul, hw.isCarried.smul]
    · filter_upwards [hT J a, (ae_sigma_iff hj hb).1 hw.ae_eq a] with x h1 h2
      rw [h1, h2]
      exact Prod.ext rfl (funext fun i => (hj a).frameDeriv_comp hw.contMDiff i x)
  have h1 : ∀ x, selfDualForm (P.deriv A (components w)) (j a x) =
      selfDualForm ((Q a).deriv (fun i x => A i (j a x)) (components fun x => w (j a x))) x :=
    fun x => by
      ext i : 1
      exact Fin.cases rfl (fun i => h.deriv_eq a A (components w) i x) i
  filter_upwards [hS (D J) a, hD' a _ _ hw'] with x h2 h3
  have : Nonempty (M a) := ⟨x⟩
  obtain ⟨i, hi, his, -, hij⟩ := (hj a).exists_identification
  rw [← h2, hD, h3, h1, ← hi, deformationPotential_comp (he := X.isLocalFrameOn) hij
    (his ▸ mem_univ x) fun _ => rfl, hi]
  simp only [(hj a).frameDeriv_comp hw.contMDiff]

variable {s : X → ℍ[ℝ]} (hs : IsComplexField X.isLocalFrameOn G s) {s' : ∀ a, M a → ℍ[ℝ]}
  (hs' : ∀ a, IsComplexField (M a).isLocalFrameOn G (s' a)) (hss : ∀ a x, s (j a x) = s' a x)
include hss

include hS in
/-- **The complex structures** on forms of class `L²` on a disjoint union. -/
theorem Piece.sigma_leftLp (F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume X.frame))
    (a : α) : S (leftLp q hs F) a = leftLp q (hs' a) (S F a) := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hS (leftLp q hs F) a, hS F a, (ae_sigma_iff hj hb).1
    (coeFn_twistedField hs.isBoundedField.memLp_top (hs.isTwistedField q) F) a,
    coeFn_twistedField (hs' a).isBoundedField.memLp_top ((hs' a).isTwistedField q) (S F a)]
    with x h1 h2 h3 h4
  exact h1.trans (h3.trans (.trans (by rw [h2, hss]) h4.symm))

include hT in
/-- **The complex structures** on forms of class `L²_1` on a disjoint union. -/
theorem Piece.sigma_leftJets (J : TwistedJets (twistForm q) imaginaryForms X.isLocalFrameOn)
    (a : α) : T (leftJets X.isTwist hs J) a = leftJets (M a).isTwist (hs' a) (T J a) := by
  refine Subtype.ext (injective_jetValue (M a).isLocalFrameOn (Lp.ext ?_))
  filter_upwards [hT (leftJets X.isTwist hs J) a, hT J a, (ae_sigma_iff hj hb).1
    (coeFn_twistedJetMul X.isLocalFrameOn X.isTwist hs.isBoundedField (hs.isTwistedField q) J) a,
    coeFn_twistedJetMul (M a).isLocalFrameOn (M a).isTwist (hs' a).isBoundedField
      ((hs' a).isTwistedField q) (T J a), SeibergWitten.coeFn_jetValue (M a).isLocalFrameOn
        (T (leftJets X.isTwist hs J) a).1, SeibergWitten.coeFn_jetValue (M a).isLocalFrameOn
        (leftJets (M a).isTwist (hs' a) (T J a)).1] with x h1 h2 h3 h4 h5 h6
  refine h5.trans (.trans ?_ h6.symm)
  exact (congrArg Prod.fst (h1.trans h3)).trans
    (.trans (by rw [h2, hss]) (congrArg Prod.fst h4).symm)

end FurtherProofs.PropertyP
