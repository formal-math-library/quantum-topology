/-
The rigid discs of links and of cobordisms as signed marked discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OnePuncture
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CountData
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.RealisedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RigidDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.UpperDiscs

/-!
# Signed marked discs of a kind

The rigid discs of a link, those of a cobordism and those of its upper data are marked discs of each
setting in which they are realised.  Their signs are those of the marked discs.

## Main definition

* `KnotContact.DiscKind.IsSigned`: kinds whose rigid discs are signed marked discs.

## Main results

* `KnotContact.CountData.IsGeneric.isSigned`, `KnotContact.Cobordism.IsGeneric.isSigned`,
  `KnotContact.Cobordism.IsGeneric.isSigned_upper`
-/

open Set

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {X Y ι : Type}
  {M : CountData K p X} {S : LinkCoordinates K p} {𝒯 : Set Target} {T : Target} {R : ℝ}
  {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ} {N : Phase → Phase} {x : X → ι}

/-- The rigid discs of the kind, carried over by `back`, are marked discs of a setting.  Their signs
are those of the marked discs for the operators `cap` at infinity and `cap'` at the punctures. -/
def DiscKind.IsSigned (𝒟 : DiscKind X Y) (back : HalfMap → HalfMap) (𝒯 : Set Target) (T : Target)
    (L : Set Phase) (R : ℝ) (V : Cylinders ι) (N : Phase → Phase) (x : X → ι) (y : Y → ι)
    (F : FramedTarget) (n : ℕ) (r : X → Vec) (cap : X → EndOperator) (cap' : Y → EndOperator) :
    Prop :=
  ∀ d σ, 𝒟.IsRigid d → 𝒟.HasSign d σ → ∃ D : MarkedDisc (𝒟.arity d) n,
    𝒟.IsMarked back 𝒯 T L R V N x y d D ∧
      D.IsSigned F (r (𝒟.top d)) (cap (𝒟.top d)) (fun i => cap' (𝒟.chord d i)) σ

/-- A rigid disc of a link with one puncture has less action there than at infinity. -/
theorem CountData.sum_action_lt {K' : SpaceKnot} {p' : Space} {S : LinkCoordinates K' p'}
    {L : Set Phase} {F : ι → S.FramedChord} {back : HalfMap → HalfMap} (hs : IsSetting 𝒯 L R V)
    (hT : T ∈ 𝒯) (hr : (M.kind J).IsRealised back T L R V F κ x x) {d : (M.kind J).Disc}
    (hd : (M.kind J).IsRigid d) (hk : (M.kind J).arity d = 1) :
    ∑ i, V.action (x ((M.kind J).chord d i)) < V.action (x ((M.kind J).top d)) := by
  obtain ⟨-, u, -, hu, -⟩ := hr.exists_isEndDisc d
  refine hu.sum_action_lt hs hT hk fun i hi => ?_
  have : Subsingleton (Fin ((M.kind J).arity d)) := Fin.subsingleton_iff_le_one.2 hk.le
  have hdeg : (M.chord ((M.kind J).top d)).degree =
      ∑ i, (M.chord ((M.kind J).chord d i)).degree + 1 := hd
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj =>
    (hj (Subsingleton.elim j i)).elim, hr.injective.1 hi] at hdeg
  omega

/-- **Rigid discs of a link are signed marked discs** of any setting in which they are realised. -/
theorem CountData.IsGeneric.isSigned (h : M.IsGeneric J)
    (hs : IsSetting 𝒯 (conormalCone K ∪ fibreCone p) R V)
    (hr : (M.kind J).IsRealised id T (conormalCone K ∪ fibreCone p) R V F κ x x)
    (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) (hT : T ∈ 𝒯)
    (hTJ : EqOn T.acs J punctured) :
    (M.kind J).IsSigned id 𝒯 T (conormalCone K ∪ fibreCone p) R V N x x (linkTarget K p J) 3
      (fun c => (M.chord c).radial J) M.cap M.cap := by
  intro d σ hd hσ
  have hreg := h.isRegular d
  obtain ⟨D₀, ⟨a, c⟩, ha, hc⟩ := d
  dsimp only at ha c hc
  have hdeg : (M.chord a).degree = ∑ i, (M.chord (c i)).degree + 1 := hd
  have hdim : D₀.dimension = 1 := by
    simp only [LinkDisc.dimension, ha, hc, hdeg, Bool.false_eq_true, if_false,
      Finset.sum_neg_distrib]
    push_cast
    ring
  obtain ⟨D, hDT, hDp, hDm, hDr, hDs⟩ := D₀.exists_isSigned h.isAdmissible
    h.hasMorseLinkChords hreg hdim (top := M.cap a) (E := fun i => M.cap (c i))
    (ha ▸ h.isCapping a) (fun i => by
      rw [(hc i).1, (hc i).2]
      exact h.isCapping _) hσ hN hT hTJ
  rw [ha] at hDs
  refine ⟨D, hr.isMarked (d := ⟨D₀, ⟨a, c⟩, ha, hc⟩) hDT hDp (fun z => (congrFun hDm z).symm) ?_ hDr
    (.inr ⟨rfl, rfl⟩) fun _ hk => M.sum_action_lt hs hT hr hd hk, hDs⟩
  rw [hDm, hDp]
  exact D₀.contDiffOn.continuousOn

namespace Cobordism.IsGeneric

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord} {S : LinkCoordinates K₀ p₀}
  {F : ι → S.FramedChord} {y : Y → ι}

/-- **Rigid discs of a cobordism are signed marked discs** of any setting in which they are
realised. -/
theorem isSigned (h : C.IsGeneric M₁ M₀ τ)
    (hr : (C.countKind M₁ M₀ τ).IsRealised id T (conormalCone K₀ ∪ fibreCone p₀) R V F κ x y)
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) (hT : T ∈ 𝒯)
    (hTC : EqOn T.acs C.acs punctured) :
    (C.countKind M₁ M₀ τ).IsSigned id 𝒯 T (conormalCone K₀ ∪ fibreCone p₀) R V N x y C.target 2
      (fun c => (M₁.chord c).radial J₁) M₁.cap M₀.cap := by
  intro d σ hd hσ
  have hreg := h.isRegular d
  obtain ⟨D₀, ⟨a, c⟩, ha, hc⟩ := d
  dsimp only at ha c hc
  have hdeg : (M₁.chord a).degree = ∑ i, (M₀.chord (c i)).degree := hd
  have hdim : (D₀.top.degree : ℤ) + ∑ i, (D₀.chord i).elim (fun c => -(c.degree : ℤ))
      (fun c => (c.degree : ℤ)) = 0 := by
    simp only [ha, hc, hdeg, Sum.elim_inl, Finset.sum_neg_distrib]
    push_cast
    ring
  obtain ⟨D, hDT, hDp, hDm, hDr, hDs⟩ := D₀.exists_isSigned h.isShort h.lower.isAdmissible
    h.upper.isAdmissible h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords hreg
    hdim (top := M₁.cap a) (E := fun i => M₀.cap (c i)) (ha ▸ h.upper.isCapping a) (fun i => by
      rw [hc i]
      exact h.lower.isCapping _) hσ hN hT hTC
  rw [ha] at hDs
  refine ⟨D, hr.isMarked (d := ⟨D₀, ⟨a, c⟩, ha, hc⟩) hDT hDp (fun z => (congrFun hDm z).symm) ?_ hDr
    (.inl ⟨rfl, rfl⟩) fun h1 => (h1 rfl).elim, hDs⟩
  rw [hDm, hDp]
  exact D₀.isDisc.contDiffOn.continuousOn

/-- **Rigid discs of the upper link**, carried back to a cobordism, are signed marked discs. -/
theorem isSigned_upper (h : C.IsGeneric M₁ M₀ τ)
    (hs : IsSetting 𝒯 (conormalCone K₀ ∪ fibreCone p₀) R V)
    (hr : (M₁.kind J₁).IsRealised C.back T (conormalCone K₀ ∪ fibreCone p₀) R V F κ x x)
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) (hT : T ∈ 𝒯)
    (hTJ : EqOn T.acs (pullBack (cotangentLift C.map) J₁) punctured) :
    (M₁.kind J₁).IsSigned C.back 𝒯 T (conormalCone K₀ ∪ fibreCone p₀) R V N x x
      ((linkTarget K₁ p₁ J₁).pullBack (cotangentLift C.map)) 3 (fun c => (M₁.chord c).radial J₁)
      M₁.cap M₁.cap := by
  intro d σ hd hσ
  have hreg := h.upper.isRegular d
  obtain ⟨D₀, ⟨a, c⟩, ha, hc⟩ := d
  dsimp only at ha c hc
  have hdeg : (M₁.chord a).degree = ∑ i, (M₁.chord (c i)).degree + 1 := hd
  have hdim : D₀.dimension = 1 := by
    simp only [LinkDisc.dimension, ha, hc, hdeg, Bool.false_eq_true, if_false,
      Finset.sum_neg_distrib]
    push_cast
    ring
  obtain ⟨D, hDT, hDp, hDm, hDr, hDs⟩ := C.exists_isSigned_upper D₀
    h.upper.hasMorseLinkChords hreg hdim (top := M₁.cap a) (E := fun i => M₁.cap (c i))
    (ha ▸ h.upper.isCapping a) (fun i => by
      rw [(hc i).1, (hc i).2]
      exact h.upper.isCapping _) hσ hN hT hTJ
  rw [ha] at hDs
  refine ⟨D, hr.isMarked (d := ⟨D₀, ⟨a, c⟩, ha, hc⟩) hDT hDp (fun z => (hDm z).symm) ?_ hDr
    (.inr ⟨rfl, rfl⟩) fun _ hk => M₁.sum_action_lt hs hT hr hd hk, hDs⟩
  rw [hDp]
  exact ((contDiff_cotangentLift C.map.symm).continuous.comp_continuousOn
    D₀.contDiffOn.continuousOn).congr fun z _ => hDm z

end Cobordism.IsGeneric

end KnotContact

end
