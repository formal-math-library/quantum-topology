/-
Regularity of the discs near a given one, for generic structures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SingularParameters
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SmallZeros
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Transfer
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.UniversalMap
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndWeight
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators

/-!
# The local step for generic structures

The linearised equation of a disc may not be onto for its own structure, but onto together with the
variations of the structure.  Then the linearised equations of all discs near it are onto, except
for structures in a closed set without interior.

## Main results

* `KnotContact.IsVariedFamily.exists_eventually_isOnto`: the local step.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness (Cylinders IsEndDisc IsSetting Target TendstoTarget punctured)
open Gluing (MarkedDisc HasRate endWeight exists_le_endWeight isWeight_endWeight)
open ScaledHalfPlane (IsMarking IsWeight area operator scale sections)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {R δ δ₀ : ℝ} {ι : Type*} {V : Cylinders ι} {k : ℕ} {c : ι}
  {e : Fin k → ι} {t₀ : Parameters} {E : MarkedDisc k 0}

/-- Discs are holomorphic off their marks. -/
theorem holomorphic_of_isEndDisc (hd : IsEndDisc E.target L R V E.point c e E.map)
    (hJ : EqOn E.target.acs J punctured) {z : ℂ} (hz : z ∈ upperHalf \ E.marks) :
    fderivWithin ℝ E.map upperHalf z 1 +
      J (E.map z) (fderivWithin ℝ E.map upperHalf z Complex.I) = 0 :=
  (hd.isBoundedCurve.toIsCurve.congr hJ).holomorphic z
    ⟨fun i hi => hz.2 (hi ▸ MarkedDisc.ofReal_mem_marks.2 ⟨i, rfl⟩), hz.1⟩

/-- Discs are bounded maps, with the constant of the weight. -/
theorem exists_isWeight_isBoundedMap (h𝒯 : IsSetting 𝒯 L R V) (hE : E.target ∈ 𝒯)
    (hd : IsEndDisc E.target L R V E.point c e E.map) (δ : ℝ) :
    ∃ C, IsWeight E.marks C (endWeight E.marks δ δ) ∧ IsBoundedMap L E.marks C E.map := by
  obtain ⟨C, hC⟩ := isWeight_endWeight (MarkedDisc.isMarking (D := E)) δ δ
  obtain ⟨C', hC'⟩ := hd.exists_isBoundedMap h𝒯 hE
  exact ⟨_, hC.mono (le_max_left C C'), hC'.contDiffOn, hC'.fibre_ne_zero,
    fun z hz => (hC'.norm_le z hz).trans (le_max_right C C'),
    fun z hz => (hC'.gradient_le z hz).trans (le_max_right C C'), hC'.boundary⟩

/-- **The local step.**  Near a disc whose linearised equation is onto together with the variations
of the structure, the linearised equations of all discs are onto, except for structures in a closed
set without interior. -/
theorem IsVariedFamily.exists_eventually_isOnto (h : IsVariedFamily J W μ)
    (h𝒯 : IsSetting 𝒯 L R V) (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hE : E.target ∈ 𝒯) (hs : E.IsSpread) (hm : StrictMono E.point)
    (hd : IsEndDisc E.target L R V E.point c e E.map) (ht₀ : ‖t₀‖ < 1)
    (hTt : EqOn E.target.acs (vary J (W + combine μ t₀)) punctured)
    (hfred : let P := E.closedPiece.operator N (endWeight E.marks δ δ)
      (operator P.marks P.weight P.boundary P.term).IsFredholm)
    (hdecay : ∃ g : ℂ → ℝ, MemLp g 4 (area E.marks (endWeight E.marks δ δ)) ∧
      ∀ i, ∀ z ∈ upperHalf \ E.marks, scale E.marks z *
        ‖(complexFrame E.target.acs (E.map z)).inverse (μ i (E.map z)
          (fderivWithin ℝ E.map upperHalf z 1 -
            J (E.map z) (fderivWithin ℝ E.map upperHalf z Complex.I)))‖ ≤ g z)
    (honto : let P := E.closedPiece.operator N (endWeight E.marks δ δ)
      ∀ g : Lp Vec 4 (area E.marks (endWeight E.marks δ δ)),
        ∃ (ξ : sections P.marks P.weight P.boundary) (s : Parameters), g =ᵐ[area P.marks P.weight]
          fun z => operator P.marks P.weight P.boundary P.term ξ z + scale E.marks z •
            variationVector E.target.acs J (W + combine μ t₀) (combine μ s) E.map z) :
    ∃ S : Set Parameters, IsClosed S ∧ interior S = ∅ ∧ ∀ 𝒯' : Set Target, IsSetting 𝒯' L R V →
      HasRate 𝒯' L R V δ₀ → E.target ∈ 𝒯' → ∀ (t : ℕ → Parameters) (E' : ℕ → MarkedDisc k 0),
        Tendsto t atTop (𝓝 t₀) → TendstoTarget (fun n => (E' n).target) E.target →
        TendstoLocallyUniformlyOn (fun n => (E' n).map) E.map atTop {z | 0 < z.im} →
        (∀ n, ‖t n‖ < 1 ∧ (E' n).target ∈ 𝒯' ∧
          EqOn (E' n).target.acs (vary J (W + combine μ (t n))) punctured ∧ (E' n).IsSpread ∧
          StrictMono (E' n).point ∧ IsEndDisc (E' n).target L R V (E' n).point c e (E' n).map ∧
          let P := (E' n).closedPiece.operator N (endWeight (E' n).marks δ δ)
          (operator P.marks P.weight P.boundary P.term).IsFredholm) →
        ∀ᶠ n in atTop, t n ∉ S →
          ((E' n).closedPiece.operator N (endWeight (E' n).marks δ δ)).IsOnto := by
  have hX : IsMarking E.marks := MarkedDisc.isMarking
  obtain ⟨κ, hκ, hκw⟩ := exists_le_endWeight hX.1 hδ.le
  obtain ⟨C, hw, hu⟩ := exists_isWeight_isBoundedMap h𝒯 hE hd δ
  have hZ (a : ℝ) (ha : (a : ℂ) ∈ E.marks) : a ∈ Finset.univ.image E.point := by
    simpa using MarkedDisc.ofReal_mem_marks.1 ha
  have hol {E : MarkedDisc k 0} (hd : IsEndDisc E.target L R V E.point c e E.map) :=
    fun z (hz : z ∈ upperHalf \ E.marks) => holomorphic_of_isEndDisc hd (fun _ _ => rfl) hz
  obtain ⟨ρ, Φ, hΦ⟩ := h.exists_isUniversalMap h𝒯.isFamily hN hE hX hw hκ hκw hu hs.isMotion hZ ht₀
    (fun z hz => holomorphic_of_isEndDisc hd hTt hz) hdecay
    fun s => boundarySpace N E.target.acs (E.map s)
  obtain ⟨ε₁, hε₁, S, hS, hSi, hsing⟩ := hΦ.exists_singular_parameters h h𝒯.isFamily hN hE hX hu
    hs.isMotion ht₀ hTt (hol hd) hfred honto
  refine ⟨S, hS, hSi, fun 𝒯' h𝒯' hV hE' t E' ht htarget hconv hE'n => ?_⟩
  obtain ⟨ε₂, hε₂, htransfer⟩ :=
    hΦ.exists_isOnto h h𝒯'.isFamily h𝒯'.isLagrangianCone hN hE' hs hδ hu
  obtain ⟨η, hη, hzero⟩ := hΦ.exists_zero h h𝒯'.isFamily h𝒯'.isLagrangianCone hN hE' hX hu
    hs.isMotion ht₀ hTt (hol hd) hfred (lt_min hε₁ hε₂)
  filter_upwards [MarkedDisc.exists_motion h𝒯' hV hE' hs hm hd (fun n => (hE'n n).2.1) htarget
    (fun n => (hE'n n).2.2.2.2.1) (fun n => (hE'n n).2.2.2.2.2.1) hconv hη,
    (Metric.tendsto_nhds.1 ht) _ (lt_min hη hε₁)] with n ⟨q, hq, hpt, hrel, hends, htop⟩ htn htS
  obtain ⟨ht1, hT, hTn, hsn, -, hdn, hfredn⟩ := hE'n n
  rw [dist_eq_norm, lt_min_iff] at htn
  have hset : {z : ℂ | ∀ a : ℝ, (a : ℂ) ∈ E.marks → z ≠ E.closedPiece.motion.map q a} =
      {z : ℂ | ∀ i, z ≠ (E' n).point i} := by
    ext z
    simp only [MarkedDisc.ofReal_mem_marks, mem_ofPred_eq, forall_exists_index,
      forall_apply_eq_imp_iff, hpt]
  obtain ⟨v, ξ, hvs, hξ, hvn, hlt, hΦ0⟩ := hzero (t n) q (E' n).map htn.1.le hq
    (hset ▸ hdn.isBoundedCurve.toIsCurve.congr hTn) hrel
    (fun a ha => by
      obtain ⟨i, rfl⟩ := MarkedDisc.ofReal_mem_marks.1 ha
      exact ⟨δ₀, hδ₀, hends i⟩) ⟨δ₀, hδ₀, htop⟩
  obtain ⟨C', hC'⟩ := hdn.exists_isBoundedMap h𝒯' hT
  rw [lt_min_iff] at hlt
  exact htransfer (E' n) C' (t n) ξ q v ht1 hlt.2 hvs hξ hT hTn hsn hC' (hol hdn) hpt hvn hfredn
    (hsing (ξ, q) (t n) hlt.1 htn.2 hΦ0 htS)

end KnotContact

end
