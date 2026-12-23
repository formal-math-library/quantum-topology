/-
Rigid discs of a kind, turned about, as marked discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SignedKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.TurnedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedRigid

/-!
# Turned discs of a kind

The rigid discs of a link and those of a cobordism, turned about such that the first puncture is at
infinity, are signed marked discs.

## Main results

* `KnotContact.DiscKind.IsRealised.isMarkedTurned`
* `KnotContact.CountData.IsGeneric.exists_isMarkedTurned`,
  `KnotContact.Cobordism.IsGeneric.exists_isMarkedTurned`
-/

open Set UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing
open LinkCoordinates (turnedPoint)

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {X Y ι : Type} {𝒟 : DiscKind X Y}
  {𝒯 : Set Target} {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord}
  {κ : ℤ →+ ℤ} {flip : ι → ι} {N : Phase → Phase} {x : X → ι} {y : Y → ι}

/-- A disc whose first puncture is carried to infinity. -/
private theorem isEndDisc_turned (h : IsSetting 𝒯 L R V) (hf : IsFlip V F flip) (hT : T ∈ 𝒯)
    {r k : ℕ} (hk : k + 1 = r) {b : Fin r → ℝ} {e : Fin r → ι} {c : ι} {u : ℂ → Phase}
    (hu : IsEndDisc T L R V b c e u) :
    IsEndDisc T L R V (Fin.snoc (fun i : Fin k => (b (Fin.cast hk 0) -
      b (Fin.cast hk i.succ))⁻¹) 0 : Fin (k + 1) → ℝ) (flip (e (Fin.cast hk 0)))
        (Fin.snoc (fun i : Fin k => e (Fin.cast hk i.succ)) (flip c) : Fin (k + 1) → ι)
          fun z => u (b (Fin.cast hk 0) - z⁻¹) := by
  subst hk
  have h1 := (hu.turn h hf.map_flip hf.action_flip hT 0).comp_equiv (finRotate (k + 1))
  have h2 : (fun i => (b 0 - b (finRotate (k + 1) i))⁻¹) =
      (Fin.snoc (fun i : Fin k => (b 0 - b i.succ)⁻¹) 0 : Fin (k + 1) → ℝ) :=
    funext (Fin.lastCases (by simp) fun i => by simp)
  have h3 : (fun i => if finRotate (k + 1) i = 0 then flip c else e (finRotate (k + 1) i)) =
      (Fin.snoc (fun i : Fin k => e i.succ) (flip c) : Fin (k + 1) → ι) :=
    funext (Fin.lastCases (by simp) fun i => by simp)
  rw [h2, h3] at h1
  exact h1

/-- Inverted points are in the lower half plane. -/
private theorem im_sub_inv_pos (b : ℝ) {z : ℂ} (hz : 0 < z.im) : 0 < ((b : ℂ) - z⁻¹).im := by
  simpa using div_neg_of_neg_of_pos (neg_lt_zero.2 hz) (Complex.normSq_pos.2 fun h => by
    simp [h] at hz)

/-- **Realised discs turned about**, as marked discs. -/
theorem DiscKind.IsRealised.isMarkedTurned (h𝒟 : 𝒟.IsRealised id T L R V F κ x y)
    (h : IsSetting 𝒯 L R V) (hf : IsFlip V F flip) (hT : T ∈ 𝒯) {d : 𝒟.Disc} {k n : ℕ}
    {hk : k + 1 = 𝒟.arity d} {D : MarkedDisc (k + 1) n} (hDT : D.target = T)
    (hp : D.point = turnedPoint fun i => 𝒟.puncture d (Fin.cast hk i)) {u : ℂ → Phase}
    (hu : ∀ z : ℍ, 𝒟.map d z = u z) (hD : D.map = fun z => u (𝒟.puncture d (Fin.cast hk 0) - z⁻¹))
    (hc : ContinuousOn D.map (puncturedHalf D.point)) (hreg : D.IsRegular 𝒯 L N)
    (hn : 𝒟.scalings = ⊥ ∧ n = 2 ∨ 𝒟.scalings = Units.posSubgroup ℝ ∧ n = 3)
    (hlt : 𝒟.scalings ≠ ⊥ → 𝒟.arity d = 1 →
      ∑ i, V.action (y (𝒟.chord d i)) < V.action (x (𝒟.top d))) :
    𝒟.IsMarkedTurned 𝒯 T L R V flip N x y d hk D := by
  have h1 (z : ℂ) (hz : 0 < z.im) : D.map z =
      (𝒟.map d).toComplex (𝒟.puncture d (Fin.cast hk 0) - z⁻¹) := by
    rw [hD]
    exact (hu ⟨_, im_sub_inv_pos _ hz⟩).symm.trans
      ((𝒟.map d).toComplex_coe ⟨_, im_sub_inv_pos _ hz⟩).symm
  refine ⟨hDT, hp, h1, ?_, hreg, hn, hlt⟩
  obtain ⟨-, v, hv, hv', -⟩ := h𝒟.exists_isEndDisc d
  rw [hp] at hc ⊢
  refine (isEndDisc_turned h hf hT hk hv').congr hc fun z => ?_
  rw [h1 z z.im_pos]
  exact ((𝒟.map d).toComplex_coe ⟨_, im_sub_inv_pos _ z.im_pos⟩).trans (hv _)

variable {J : Phase → Phase →L[ℝ] Phase} {k : ℕ} {C D : EndOperator} {σ : ℤˣ}

/-- **The rigid discs of a link, turned about**, are signed marked discs. -/
theorem CountData.IsGeneric.exists_isMarkedTurned {M : CountData K p X} (h : M.IsGeneric J)
    (hs : IsSetting 𝒯 (conormalCone K ∪ fibreCone p) R V)
    (hr : (M.kind J).IsRealised id T (conormalCone K ∪ fibreCone p) R V F κ x x)
    (hf : IsFlip V F flip) (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) (hT : T ∈ 𝒯)
    (hTJ : EqOn T.acs J punctured) {d : (M.kind J).Disc} (hd : (M.kind J).IsRigid d)
    (hk : k + 1 = (M.kind J).arity d)
    (hC : IsCocapping J (M.chord ((M.kind J).chord d (Fin.cast hk 0))) C)
    (hD : IsCocapping J (M.chord ((M.kind J).top d)) D)
    (hσ : (linkTarget K p J).HasSign (turnedPoint fun i => d.1.puncture (Fin.cast hk i))
      (fun z => d.1.toFun (d.1.puncture (Fin.cast hk 0) - z⁻¹))
      ((M.chord ((M.kind J).chord d (Fin.cast hk 0))).radial J)
      ((linkTarget K p J).symmetries (turnedPoint fun i => d.1.puncture (Fin.cast hk i))
        (fun z => d.1.toFun (d.1.puncture (Fin.cast hk 0) - z⁻¹)) 3) C
      (Fin.snoc (α := fun _ => EndOperator)
        (fun i : Fin k => M.cap ((M.kind J).chord d (Fin.cast hk i.succ))) D) σ) :
    ∃ E : MarkedDisc (k + 1) 3,
      (M.kind J).IsMarkedTurned 𝒯 T (conormalCone K ∪ fibreCone p) R V flip N x x d hk E ∧
        E.IsSigned (linkTarget K p J) ((M.chord ((M.kind J).chord d (Fin.cast hk 0))).radial J) C
          (Fin.snoc (α := fun _ => EndOperator)
            (fun i : Fin k => M.cap ((M.kind J).chord d (Fin.cast hk i.succ))) D) σ := by
  have hreg := h.isRegular d
  have hlt := fun hk' => M.sum_action_lt hs hT hr hd hk'
  obtain ⟨D₀, ⟨a, c⟩, ha, hc⟩ := d
  dsimp only at ha c hc hσ
  have hu := D₀.isDisc
  rw [ha] at hu
  simp only [hc] at hu
  obtain ⟨r, pt, hpt, pos, u, top, ch, h0, h1, h2, h3, h4, h5, h6, h7⟩ := D₀
  change k + 1 = r at hk
  subst hk
  obtain ⟨E, hET, hEp, hEm, hEr, hEs⟩ := hu.exists_isSigned_turn h.isAdmissible
    h.hasMorseLinkChords (ha ▸ hreg) hd hC (E := Fin.snoc (fun i => M.cap (c i.succ)) D)
    (fun i => by simpa using h.isCapping _) (by rw [Fin.snoc_last]; exact hD) hσ hN hT hTJ
  refine ⟨E, hr.isMarkedTurned hs hf hT hET hEp (fun _ => rfl) hEm ?_ hEr (.inr ⟨rfl, rfl⟩)
    (fun _ => hlt), hEs⟩
  rw [hEm, hEp]
  exact (hu.turn_cylinder h.isAdmissible.1.apply_apply).contDiffOn.continuousOn

/-- **The rigid discs of a cobordism, turned about**, are signed marked discs. -/
theorem Cobordism.IsGeneric.exists_isMarkedTurned {K₁ : SpaceKnot} {p₁ : Space}
    {J₁ : Phase → Phase →L[ℝ] Phase} {B : Cobordism K p J K₁ p₁ J₁} {M₁ : CountData K₁ p₁ X}
    {M₀ : CountData K p Y} {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
    (h : B.IsGeneric M₁ M₀ τ) (hs : IsSetting 𝒯 (conormalCone K ∪ fibreCone p) R V)
    (hr : (B.countKind M₁ M₀ τ).IsRealised id T (conormalCone K ∪ fibreCone p) R V F κ x y)
    (hf : IsFlip V F flip) (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) (hT : T ∈ 𝒯)
    (hTB : EqOn T.acs B.acs punctured) {d : (B.countKind M₁ M₀ τ).Disc}
    (hd : (B.countKind M₁ M₀ τ).IsRigid d) (hk : k + 1 = (B.countKind M₁ M₀ τ).arity d)
    (hC : IsCocapping J (M₀.chord ((B.countKind M₁ M₀ τ).chord d (Fin.cast hk 0))) C)
    (hD : IsCocapping J₁ (M₁.chord ((B.countKind M₁ M₀ τ).top d)) D)
    (hσ : B.target.HasSign (turnedPoint fun i => d.1.puncture (Fin.cast hk i))
      (fun z => d.1.toFun (d.1.puncture (Fin.cast hk 0) - z⁻¹))
      ((M₀.chord ((B.countKind M₁ M₀ τ).chord d (Fin.cast hk 0))).radial J)
      (B.target.symmetries (turnedPoint fun i => d.1.puncture (Fin.cast hk i))
        (fun z => d.1.toFun (d.1.puncture (Fin.cast hk 0) - z⁻¹)) 2) C
      (Fin.snoc (α := fun _ => EndOperator)
        (fun i : Fin k => M₀.cap ((B.countKind M₁ M₀ τ).chord d (Fin.cast hk i.succ))) D) σ) :
    ∃ E : MarkedDisc (k + 1) 2, (B.countKind M₁ M₀ τ).IsMarkedTurned 𝒯 T
      (conormalCone K ∪ fibreCone p) R V flip N x y d hk E ∧
        E.IsSigned B.target ((M₀.chord ((B.countKind M₁ M₀ τ).chord d (Fin.cast hk 0))).radial J) C
          (Fin.snoc (α := fun _ => EndOperator)
            (fun i : Fin k => M₀.cap ((B.countKind M₁ M₀ τ).chord d (Fin.cast hk i.succ))) D)
              σ := by
  have hreg := h.isRegular d
  obtain ⟨D₀, ⟨a, c⟩, ha, hc⟩ := d
  dsimp only at ha c hc hσ
  have hu := D₀.isDisc
  rw [ha] at hu
  simp only [hc] at hu
  obtain ⟨r, pt, u, top, ch, h1⟩ := D₀
  change k + 1 = r at hk
  subst hk
  obtain ⟨E, hET, hEp, hEm, hEr, hEs⟩ := exists_isSigned_turn h.isShort hu h.lower.isAdmissible
    h.upper.isAdmissible h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords
    (ha ▸ hreg) hd hC (E := Fin.snoc (fun i => M₀.cap (c i.succ)) D)
    (fun i => by simpa using h.lower.isCapping _) (by rw [Fin.snoc_last]; exact hD) hσ hN hT hTB
  refine ⟨E, hr.isMarkedTurned hs hf hT hET hEp (fun _ => rfl) hEm ?_ hEr (.inl ⟨rfl, rfl⟩)
    (fun h => (h rfl).elim), hEs⟩
  rw [hEm, hEp]
  exact (isDisc_turn hu).contDiffOn.continuousOn

end KnotContact

end
