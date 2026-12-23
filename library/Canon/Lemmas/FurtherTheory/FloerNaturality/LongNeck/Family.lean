/-
A family over the triangle with a family over the strip inserted at its top vertex.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyMono

/-!
# A strip at the top vertex

A family over the triangle that at the vertex `i` is a path `J`, and a family over the strip from
`J` to a path `J'`, give a family over the triangle with the path `J'` at `i`: the second family
is moved up by `2R` and follows the first one after a neck on which both are `J`.

## Main definitions

* `FloerAnalysis.insertTop`: the family with the strip inserted.

## Main results

* `FloerAnalysis.mem_outgoingEnd_iff`: the end at `i` through the time of the strip.
* `FloerAnalysis.contDiffOn_stripTime`: the time is smooth up to the boundary.
* `FloerAnalysis.stripTime_le_of_mem_incomingEnd`: the ends at `-1` and `i` are apart.
* `FloerAnalysis.insertTop_eq_left`, `FloerAnalysis.insertTop_eq_right`: the two parts.
* `FloerAnalysis.IsTriangleFamily.insertTop`: it is a family over the triangle.
-/

open Complex Filter Set HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- The time of the strip as a difference of logarithms. -/
theorem stripTime_eq_log_sub {z : ℂ} (h₁ : z ≠ -I) (h₂ : z ≠ I) :
    stripTime z = (Real.log ‖1 - I * z‖ - Real.log ‖1 + I * z‖) / π := by
  have hd : (1 : ℂ) - I * z ≠ 0 := fun h => h₁ (by linear_combination I * h + z * I_mul_I)
  have hn : (1 : ℂ) + I * z ≠ 0 := fun h => h₂ (by linear_combination (-I) * h + z * I_mul_I)
  rw [stripTime, norm_div, norm_mul, norm_I, one_mul,
    Real.log_div (norm_ne_zero_iff.2 hn) (norm_ne_zero_iff.2 hd)]
  ring

/-- The end at `i` consists of the points of large time. -/
theorem mem_outgoingEnd_iff {z : ℂ} (h₁ : z ≠ -I) (h₂ : z ≠ I) {T : ℝ} :
    z ∈ outgoingEnd T ↔ T < stripTime z := by
  have hd : 0 < ‖(1 : ℂ) - I * z‖ :=
    norm_pos_iff.2 fun h => h₁ (by linear_combination I * h + z * I_mul_I)
  have hn : 0 < ‖(1 : ℂ) + I * z‖ :=
    norm_pos_iff.2 fun h => h₂ (by linear_combination (-I) * h + z * I_mul_I)
  rw [outgoingEnd, mem_ofPred_eq, stripTime_eq_log_sub h₁ h₂, lt_div_iff₀ Real.pi_pos,
    ← Real.log_lt_log_iff (by positivity) hd, Real.log_mul (Real.exp_pos _).ne' hn.ne',
    Real.log_exp]
  constructor <;> intro h <;> linarith

/-- The end at `-i` consists of the points of very negative time. -/
theorem mem_incomingEnd_iff {z : ℂ} (h₁ : z ≠ -I) (h₂ : z ≠ I) {T : ℝ} :
    z ∈ incomingEnd T ↔ stripTime z < -T := by
  have hd : 0 < ‖(1 : ℂ) - I * z‖ :=
    norm_pos_iff.2 fun h => h₁ (by linear_combination I * h + z * I_mul_I)
  have hn : 0 < ‖(1 : ℂ) + I * z‖ :=
    norm_pos_iff.2 fun h => h₂ (by linear_combination (-I) * h + z * I_mul_I)
  rw [incomingEnd, mem_ofPred_eq, stripTime_eq_log_sub h₁ h₂, div_lt_iff₀ Real.pi_pos,
    ← Real.log_lt_log_iff (by positivity) hn, Real.log_mul (Real.exp_pos _).ne' hd.ne',
    Real.log_exp]
  constructor <;> intro h <;> linarith

/-- The time of the strip is smooth on the closed disc without `±i`, boundary included. -/
theorem contDiffOn_stripTime :
    ContDiffOn ℝ ∞ stripTime {z : ℂ | z ≠ -I ∧ z ≠ I} := by
  have h : ContDiffOn ℝ ∞ (fun z : ℂ => (Real.log ‖1 - I * z‖ - Real.log ‖1 + I * z‖) / π)
      {z : ℂ | z ≠ -I ∧ z ≠ I} := by
    intro z hz
    have hd : (1 : ℂ) - I * z ≠ 0 := fun h => hz.1 (by linear_combination I * h + z * I_mul_I)
    have hn : (1 : ℂ) + I * z ≠ 0 := fun h => hz.2 (by linear_combination (-I) * h + z * I_mul_I)
    have e₁ : ContDiffAt ℝ ∞ (fun z : ℂ => 1 - I * z) z :=
      contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
    have e₂ : ContDiffAt ℝ ∞ (fun z : ℂ => 1 + I * z) z :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    exact ((((e₁.norm ℝ hd).log (norm_ne_zero_iff.2 hd)).sub
      ((e₂.norm ℝ hn).log (norm_ne_zero_iff.2 hn))).div_const π).contDiffWithinAt
  exact h.congr fun z hz => stripTime_eq_log_sub hz.1 hz.2

/-- A point of the triangle without vertices is none of the vertices. -/
theorem ne_of_mem_puncturedTriangle {z : ℂ} (hz : z ∈ puncturedTriangle) :
    ‖z‖ ≤ 1 ∧ z ≠ -I ∧ z ≠ I :=
  ⟨by simpa using hz.1, fun h => hz.2 (by simp [h]), fun h => hz.2 (by simp [h])⟩

/-- The ends at `-1` and at `i` are apart. -/
theorem stripTime_le_of_mem_incomingEnd {T : ℝ} (hT : 1 ≤ T) {z : ℂ} (hz : z ∈ puncturedTriangle)
    (he : I * z ∈ incomingEnd T) : stripTime z ≤ T := by
  by_contra hno
  obtain ⟨-, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
  have h4 := norm_add_I_le_of_mem_end hT (z := I * z) he
  have h5 := norm_add_I_le_of_mem_end hT (z := -z) (by
    have := (mem_outgoingEnd_iff h₁ h₂).2 (not_le.1 hno)
    simpa [outgoingEnd, sub_eq_add_neg] using this)
  have h6 : ‖z + 1‖ ≤ 1 / 7 := by
    have : I * z + I = I * (z + 1) := by ring
    rwa [this, norm_mul, norm_I, one_mul] at h4
  have h7 : ‖(1 : ℂ) + I‖ ≤ ‖z + 1‖ + ‖-z + I‖ := by
    have : (1 : ℂ) + I = z + 1 + (-z + I) := by ring
    rw [this]
    exact norm_add_le _ _
  have h8 : (1 : ℝ) ≤ ‖(1 : ℂ) + I‖ := by
    simpa using abs_re_le_norm ((1 : ℂ) + I)
  linarith

/-- The family `K` over the triangle with the family `S` over the strip, moved up by `2R`, in
place of its values at the times beyond `R`. -/
def insertTop {α : Type*} (R : ℝ) (K : ℂ → α) (S : ℝ → ℝ → α) (z : ℂ) : α :=
  if R < stripTime z then S (stripCoordinate z) (stripTime z - 2 * R) else K z

section Parts

variable {α : Type*} {R T T' : ℝ} {K : ℂ → α} {S : ℝ → ℝ → α} {J : ℝ → α}
  (hK : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → K z = J (stripCoordinate z))
  (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t < -T', S s t = J s)
include hK hS

/-- Below the time `2R - T'` the family is the first one. -/
theorem insertTop_eq_left (hT : T ≤ R) {z : ℂ} (hz : z ∈ puncturedTriangle)
    (ht : stripTime z < 2 * R - T') : insertTop R K S z = K z := by
  obtain ⟨h0, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
  rw [insertTop]
  split_ifs with h
  · rw [hS _ (stripCoordinate_mem_Icc_of_norm_le h0 h₁ h₂) _ (by linarith),
      hK z hz ((mem_outgoingEnd_iff h₁ h₂).2 (hT.trans_lt h))]
  · rfl

/-- Above the time `T` the family is the second one, moved up. -/
theorem insertTop_eq_right (hT' : T' < R) {z : ℂ} (hz : z ∈ puncturedTriangle)
    (ht : T < stripTime z) :
    insertTop R K S z = S (stripCoordinate z) (stripTime z - 2 * R) := by
  obtain ⟨h0, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
  rw [insertTop]
  split_ifs with h
  · rfl
  · rw [hS _ (stripCoordinate_mem_Icc_of_norm_le h0 h₁ h₂) _ (by linarith),
      hK z hz ((mem_outgoingEnd_iff h₁ h₂).2 ht)]

end Parts

section Families

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {Jab Jbc Jac J' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {T T' R : ℝ}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {L : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- The family over the strip read on the disc, moved, is smooth. -/
theorem IsAlmostComplexFamily.contMDiffOn_disc (hL : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) L)
    (r : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨p.2.1, L (stripCoordinate p.1) (stripTime p.1 - r) p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      (puncturedTriangle ×ˢ univ) := by
  have hs : ContDiffOn ℝ ∞ (fun z => (stripCoordinate z, stripTime z - r)) puncturedTriangle :=
    (contDiffOn_stripCoordinate.mono fun _ => ne_of_mem_puncturedTriangle).prodMk
      ((contDiffOn_stripTime.mono fun _ hz => (ne_of_mem_puncturedTriangle hz).2).sub
        contDiffOn_const)
  have hm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        ((stripCoordinate p.1, stripTime p.1 - r), p.2)) (puncturedTriangle ×ˢ univ) :=
    (hs.contMDiffOn.comp contMDiffOn_fst fun p hp => hp.1).prodMk contMDiffOn_snd
  exact hL.2.comp hm fun p hp => by
    obtain ⟨h0, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hp.1
    exact ⟨⟨stripCoordinate_mem_Icc_of_norm_le h0 h₁ h₂, mem_univ _⟩, mem_univ _⟩

/-- **A strip inserted at the top vertex.**  With a long neck the family over the triangle with a
family over the strip inserted at the vertex `i` is a family over the triangle, with the end of
the strip as its path there. -/
theorem IsTriangleFamily.insertTop (hK : IsTriangleFamily a b c B V g Jab Jbc Jac T K)
    (hL : IsStripFamily a c B V g U Jac J' T' L) (hT1 : 1 ≤ T) (hT : T < R) (hT' : T' < R) :
    IsTriangleFamily a b c B V g Jab Jbc J' (2 * R + max T' 0) (insertTop R K L) := by
  obtain ⟨hsm, hns, hin, hmid, hout⟩ := hK
  have hLb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t < -T', L s t = Jac s := fun s hs t ht => (hL.2 s hs t).2.1 ht
  have hleft : ∀ z ∈ puncturedTriangle, stripTime z < 2 * R - T' →
      FloerAnalysis.insertTop R K L z = K z := fun z hz ht =>
    insertTop_eq_left hout hLb hT.le hz ht
  have hright : ∀ z ∈ puncturedTriangle, T < stripTime z →
      FloerAnalysis.insertTop R K L z = L (stripCoordinate z) (stripTime z - 2 * R) :=
    fun z hz ht => insertTop_eq_right hout hLb hT' hz ht
  have hcase : ∀ z : ℂ, stripTime z < 2 * R - T' ∨ T < stripTime z := fun z => by
    rcases lt_or_ge (stripTime z) (2 * R - T') with h | h
    exacts [Or.inl h, Or.inr (by linarith)]
  have hTm : T ≤ 2 * R + max T' 0 := by linarith [le_max_right T' 0]
  have hcont : ContinuousOn stripTime puncturedTriangle :=
    contDiffOn_stripTime.continuousOn.mono fun _ hz => (ne_of_mem_puncturedTriangle hz).2
  refine ⟨fun p hp => ?_, fun z hz => ?_, fun z hz he => ?_, fun z hz he => ?_, fun z hz he => ?_⟩
  · have hev : ∀ {P : ℂ → Prop}, (∀ᶠ z in 𝓝[puncturedTriangle] p.1, P z) →
        ∀ᶠ q in 𝓝[puncturedTriangle ×ˢ univ] p, P q.1 := fun h =>
      (tendsto_fst.mono_left (nhdsWithin_prod_eq p.1 p.2 _ _).le).eventually h
    rcases hcase p.1 with h | h
    · refine (hsm p hp).congr_of_eventuallyEq ?_ (by simp only [hleft p.1 hp.1 h])
      filter_upwards [hev ((hcont p.1 hp.1).eventually_lt_const h), self_mem_nhdsWithin]
        with q hq hq'
      simp only [hleft q.1 hq'.1 hq]
    · refine (hL.1.contMDiffOn_disc (2 * R) p hp).congr_of_eventuallyEq ?_
        (by simp only [hright p.1 hp.1 h])
      filter_upwards [hev ((hcont p.1 hp.1).eventually_const_lt h), self_mem_nhdsWithin]
        with q hq hq'
      simp only [hright q.1 hq'.1 hq]
  · rcases hcase z with h | h
    · rw [hleft z hz h]
      exact hns z hz
    · obtain ⟨h0, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
      have hn := (hL.2 _ (stripCoordinate_mem_Icc_of_norm_le h0 h₁ h₂) (stripTime z - 2 * R)).1.1
      rw [hright z hz h]
      exact ⟨⟨(hns z hz).1.1, hn.2⟩, ⟨(hns z hz).2.1, hn.2⟩⟩
  · obtain ⟨h0, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
    have ht := (mem_incomingEnd_iff h₁ h₂).1 he
    rw [hleft z hz (by linarith [le_max_right T' 0])]
    exact hin z hz (incomingEnd_antitone hTm he)
  · have he' := incomingEnd_antitone hTm he
    rw [hleft z hz, hmid z hz he']
    linarith [stripTime_le_of_mem_incomingEnd hT1 hz he']
  · obtain ⟨h0, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
    have ht := (mem_outgoingEnd_iff h₁ h₂).1 he
    rw [hright z hz (by linarith)]
    exact (hL.2 _ (stripCoordinate_mem_Icc_of_norm_le h0 h₁ h₂) _).2.2
      (by linarith [le_max_left T' 0])

end Families

end FloerAnalysis
