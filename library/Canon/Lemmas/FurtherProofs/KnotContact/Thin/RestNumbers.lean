/-
The numbers of strips of short chords between resting strands.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.CarriedStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CarriedSteps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyLocal
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LimitTotals
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelCaps

/-!
# Strips at rest

Near the model, a short chord between resting strands bounds a fixed number of strips to each of its
neighbours. The number is the same for all knots and steps and, up to sign, on both sides.

## Main definitions

* `KnotContact.Thin.KnotFamily.HasStrips`: the number of strips from a short chord to a neighbour.

## Main results

* `KnotContact.Thin.KnotFamily.HasStrips.eq_of_rest`: a rotation compares the steps.
* `KnotContact.Thin.KnotFamily.HasStrips.natAbs_eq`: a reflection compares the two sides.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Thin

open NgDGA

private theorem carry_modelStructure {K K₁ : SpaceKnot} (σ : KnotIsometry K K₁) :
    σ.carry modelStructure = modelStructure :=
  σ.carry_quadricStructure fun r => Real.smoothTransition (5 - r ^ 2)

/-- Structures near the model that are regular for one knot and, carried by an isometry, for another
one. -/
theorem exists_isRegularStructure_carry {K K₁ K' : SpaceKnot} (σ : KnotIsometry K K₁) {p p' : Space}
    (hp : HasMorseLinkChords K p) (hp' : HasMorseLinkChords K' p')
    (hl : HasSimpleLines (unitConormal K ∪ unitFibre p))
    (hl' : HasSimpleLines (unitConormal K' ∪ unitFibre p'))
    (hR : (∀ s, ‖K 0 s‖ < 3) ∧ ‖p‖ < 3) (hR' : (∀ s, ‖K' 0 s‖ < 3) ∧ ‖p'‖ < 3) :
    ∃ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure ∧
      StructureTendsto 3 (fun j => σ.carry (J j)) modelStructure ∧
      ∀ j, (IsStandardRegular K (J j) ∧ ∀ {c : ReebChord K} (C : FramedCapping modelStructure c),
          ∃ C' : FramedCapping (J j) c, C'.toEndOperator = C.toEndOperator) ∧
        IsStandardRegular K' (σ.carry (J j)) ∧
          ∀ {c : ReebChord K'} (C : FramedCapping modelStructure c),
            ∃ C' : FramedCapping (σ.carry (J j)) c, C'.toEndOperator = C.toEndOperator := by
  have hR₁ : (∀ s, ‖K₁ 0 s‖ < 3) ∧ ‖σ.map p‖ < 3 :=
    ⟨σ.norm_knot_lt hR.1, (σ.map.norm_map p).trans_lt hR.2⟩
  obtain ⟨J, hJ, h⟩ := exists_isRegularStructure (ι := Bool) (K := fun i => i.rec K' K₁)
    (p := fun i => i.rec p' (σ.map p))
    (fun i => i.rec hp' (σ.hasMorseLinkChords hp))
    (fun i => i.rec hl' (σ.hasSimpleLines hl)) fun i => i.rec hR' hR₁
  obtain ⟨J, rfl⟩ : ∃ J', J = fun j => σ.carry (J' j) :=
    ⟨fun j => σ.symm.carry (J j), funext fun j => σ.symm.carry_symm_carry.symm⟩
  have h1 (j) : σ.symm.carry (σ.carry (J j)) = J j := σ.carry_symm_carry
  refine ⟨J, ?_, hJ, fun j => ⟨⟨?_, ?_⟩, h j false⟩⟩
  · have h2 := hJ.carry σ.symm
    simp only [h1, carry_modelStructure] at h2
    exact h2
  · exact h1 j ▸ σ.symm.isRegularStructure_carry (h j true).1
  · intro c C
    exact h1 j ▸ σ.symm.exists_framedCapping_carry (carry_modelStructure _) (h j true).2 C

namespace KnotFamily

variable {n M q : ℕ} {δ b : ℝ}

/-- The discs of short chords stay near their steps, for structures near the model. -/
def StaysNear (T : KnotFamily n M q) (δ b ε : ℝ) (β : Blocks n) : Prop :=
  ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
    (∀ l, IsCylindrical (J l)) → ∀ᶠ l in atTop, ∀ (D : ConeDisc (T.knot β) (J l)) s p,
      D.positive = T.name β (.b s p) → D.IsOver (stepPart δ b ε β s)

theorem eventually_staysNear (hm : 0 < M * q) (δ b : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ T : KnotFamily n M q, T.IsThin δ b ε → ∀ β, β.IsClosed M → T.StaysNear δ b ε β := by
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  have h1 := (eventually_all_finite hfin).2 fun β _ => eventually_imp_distrib_left.2
    fun hβ : β.IsClosed M ∧ IsSliced (M * q) (β.slot M) (ripple (M * q) b (b ^ 2) (β.radius δ))
        (ripple (M * q) b 0 (β.height δ)) =>
      (hβ.2.eventually_isOver hm hβ.1.sameCycle).and
        (eventually_one_le_length_iff hm hβ.2.toIsConfLoop)
  filter_upwards [h1] with ε h1 T hT β hβ J hJ hJl
  obtain ⟨h2, h3⟩ := h1 β hβ.length_eq ⟨hβ, hT.isSliced β hβ⟩
  filter_upwards [h2 (T.knot β) ⟨_, hT.knot_eq β hβ⟩ J hJ hJl] with l h2 D s p hD
  have hN := hT.isNaming β hβ
  have h4 := (h2 D (β.strandAt q s p.1.1) (wideAngle s) (by rw [hD, hN.finish]; rfl)).1
    (by rw [hD, ← not_le, h3 hN]; exact id)
  have h5 : strandsOver (ripple (M * q) b (b ^ 2) (β.radius δ)) (ripple (M * q) b 0 (β.height δ)) ε
      (Icc (wideAngle s - 3 * (Real.pi / (2 * (M * q : ℕ))))
        (wideAngle s + 3 * (Real.pi / (2 * (M * q : ℕ))))) ⊆ stepPart δ b ε β s := by
    intro x hx
    obtain ⟨i, θ, hθ, rfl⟩ := mem_strandsOver.1 hx
    refine ⟨θ - wideAngle s, (β.strandAt q s).symm i, ?_, by simp [place]⟩
    have hm' : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 hm
    have h6 : 3 * (Real.pi / (2 * (M * q : ℕ))) ≤ 2 * Real.pi / (M * q : ℕ) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hm']
      nlinarith [mul_pos Real.pi_pos hm']
    rw [abs_le]
    constructor <;> linarith [hθ.1, hθ.2]
  exact ⟨h4.positive.imp (@h5 _) (@h5 _), fun i => (h4.negative i).imp (@h5 _) (@h5 _),
    fun a ha => h5 (h4.boundary a ha)⟩

/-- The knots are in general position and in a ball. -/
def IsGeneral (T : KnotFamily n M q) : Prop :=
  ∀ β : Blocks n, β.IsClosed M → HasMorseLinkChords (T.knot β) (T.base β) ∧
    HasSimpleLines (unitConormal (T.knot β) ∪ unitFibre (T.base β)) ∧ ∀ s, ‖T.knot β 0 s‖ < 2

/-- Near the model there are `k` strips from the short chord `p` of the step `s` to its neighbour at
the narrow slice before or after the step. -/
def HasStrips (T : KnotFamily n M q) (cap : ∀ K : SpaceKnot, ReebChord K → EndOperator)
    (β : Blocks n) (s : ZMod (2 * (M * q))) (p : OffDiag (Fin n)) (v : Bool) (k : ℤ) : Prop :=
  HasLimitTotal (cap (T.knot β)) (T.name β (.b s p)) [T.name β (β.short q s (p, v))] k

variable {T : KnotFamily n M q} {ε : ℝ} {cap : ∀ K : SpaceKnot, ReebChord K → EndOperator}
  {β β' : Blocks n} {s s' : ZMod (2 * (M * q))} {p : OffDiag (Fin n)} {v v' : Bool} {k k' : ℤ}

private theorem planar_start_ne_zero (hT : T.IsThin δ b ε) (hε : 0 < ε) (hβ : β.IsClosed M)
    (c : ReebChord (T.knot β)) : planar c.start.1 ≠ 0 := by
  obtain ⟨a, ha, -⟩ := c.start_mem
  rw [← ha, hT.knot_eq β hβ]
  exact (hasArg_point (hT.isSliced β hβ).toIsConfLoop hε.le _ _).ne_zero

/-- **Strips between resting strands** are counted alike in all steps. -/
theorem HasStrips.eq_of_rest (hk : T.HasStrips cap β s p v k) (hk' : T.HasStrips cap β' s' p v k')
    (hT : T.IsThin δ b ε) (hcap : IsUniformCapping cap modelStructure) (hl : T.IsGeneral)
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) (hq : 24 ≤ q) (hε : 0 < ε) (hβ : β.IsClosed M)
    (hβ' : β'.IsClosed M) (hstay : T.StaysNear δ b ε β) (hstay' : T.StaysNear δ b ε β')
    (hs : β.letter q s = none) (hs' : β'.letter q s' = none) : k = k' := by
  have hm : 0 < M * q := Nat.mul_pos hM (by omega)
  have hR {β : Blocks n} (hβ : β.IsClosed M) : (∀ s, ‖T.knot β 0 s‖ < 3) ∧ ‖T.base β‖ < 3 :=
    ⟨fun s => ((hl β hβ).2.2 s).trans (by norm_num), (hT.norm_base_le β hβ).trans_lt (by norm_num)⟩
  let σ := KnotIsometry.turn (T.knot β) (wideAngle s' - wideAngle s)
  have hσ : CarriesStep δ b ε β β' σ s s' := carriesStep_turn hδ hM hβ hβ' hq hs hs'
  obtain ⟨hA, hA'⟩ := hσ.agreesOver hm hT hε hβ hβ'
  obtain ⟨J, hJ, hJ', h⟩ := exists_isRegularStructure_carry σ (hl β hβ).1 (hl β' hβ').1
    (hl β hβ).2.1 (hl β' hβ').2.1 (hR hβ) (hR hβ')
  have hmodel {β : Blocks n} (hβ : β.IsClosed M) (c : ReebChord (T.knot β)) :=
    hcap.exists_eq (nonempty_framedCapping isCylindrical_modelStructure (hl β hβ).1 c)
  have h1 (j) (c) : ∃ C : FramedCapping (J j) c, C.toEndOperator = cap (T.knot β) c := by
    obtain ⟨C, hC⟩ := hmodel hβ c
    exact hC ▸ (h j).1.2 C
  have h2 (j) (c) : ∃ C : FramedCapping (σ.carry (J j)) c,
      C.toEndOperator = cap (T.knot β') c := by
    obtain ⟨C, hC⟩ := hmodel hβ' c
    exact hC ▸ (h j).2.2 C
  choose C hC using h1
  choose C' hC' using h2
  choose x hx using fun j => exists_isSumOverClasses (h j).1.1 (hl β hβ).1 (T.coordinates β)
    (T.path β) (C j)
  choose x' hx' using fun j => exists_isSumOverClasses (h j).2.1 (hl β' hβ').1 (T.coordinates β')
    (T.path β') (C' j)
  obtain ⟨j, ⟨h3, h4⟩, h5, h6⟩ := (((hk J hJ fun j => (h j).1.1).and
    (hk' _ hJ' fun j => (h j).2.1)).and ((hstay J hJ fun j => (h j).1.1.admissible.1).and
      (hstay' _ hJ' fun j => (h j).2.1.admissible.1))).exists
  rw [← h3 _ ⟨_, _, _, C j, hC j, hx j _⟩, ← h4 _ ⟨_, _, _, C' j, hC' j, hx' j _⟩]
  refine hσ.wordTotal_eq hm hT hβ hβ' hA hA' (fun D => h5 D s p) (fun D => h6 D s' p)
    (fun c hc => ?_) (hx j _) (hx' j _) (one_mul _)
  rw [hC', hC, hcap.eq_of_jet_eq (ReebChord.jet_carry hA _ hc)]
  exact hcap.turn σ _ rfl rfl c (planar_start_ne_zero hT hε hβ c)

/-- Capping operators for the part where the image of a knot agrees with another one. -/
private theorem exists_framedCapping_image {K K₁ K' : SpaceKnot} (σ : KnotIsometry K K₁)
    {U : Set Space} (hA : AgreesOver U K₁ K') {J : Phase → Phase →L[ℝ] Phase}
    (C : ∀ c : ReebChord K, FramedCapping J c)
    (h : ∀ c : ReebChord K', Nonempty (FramedCapping (σ.carry J) c)) (c' : ReebChord K') :
    ∃ C' : FramedCapping (σ.carry J) c', ∀ c hc, (σ.chord c).carry hA hc = c' →
      C'.toEndOperator = (C c).toEndOperator.conj σ.coordinates σ.frameSigns := by
  by_cases h1 : ∃ c hc, (σ.chord c).carry hA hc = c'
  · obtain ⟨c, hc, rfl⟩ := h1
    obtain ⟨C₁, h2⟩ := σ.exists_framedCapping (C c)
    obtain ⟨C₂, h3⟩ := C₁.exists_of_jet_eq (a := 1) one_pos (c' := (σ.chord c).carry hA hc) (by
      rw [ReebChord.jet_carry]
      exact Prod.ext rfl (funext fun i => by simp [speedJet]))
    have h4 : speedFrame 1 = .refl ℝ _ := by
      ext v i
      fin_cases i <;> simp [speedFrame_apply]
    rw [h4] at h3
    refine ⟨C₂, fun a ha e => ?_⟩
    obtain rfl := σ.bijective_chord.1 ((ReebChord.carry_inj hA ha hc).1 e)
    exact h3.trans h2
  · exact ⟨(h c').some, fun c hc e => absurd ⟨c, hc, e⟩ h1⟩

/-- **The two strips** of a short chord between resting strands are counted alike up to sign. -/
theorem HasStrips.natAbs_eq (hk : T.HasStrips cap β (-1) p false k)
    (hk' : T.HasStrips cap β (-1) p true k')
    (hT : T.IsThin δ b ε) (hcap : IsUniformCapping cap modelStructure) (hl : T.IsGeneral)
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) (hq : 24 ≤ q) (hε : 0 < ε) (hβ : β.IsClosed M)
    (hstay : T.StaysNear δ b ε β)
    (hdir : IsDirect modelStructure (T.name β (.b (-1) p)) [T.name β (β.short q (-1) (p, true))]) :
    k.natAbs = k'.natAbs := by
  have hm : 0 < M * q := Nat.mul_pos hM (by omega)
  have hR : (∀ s, ‖T.knot β 0 s‖ < 3) ∧ ‖T.base β‖ < 3 :=
    ⟨fun s => ((hl β hβ).2.2 s).trans (by norm_num), (hT.norm_base_le β hβ).trans_lt (by norm_num)⟩
  let σ := KnotIsometry.flip (T.knot β)
  have hσ : CarriesStep (M := M) (q := q) δ b ε β β σ (-1) (-1) := carriesStep_flip hδ hM hβ hq
  obtain ⟨hA, hA'⟩ := hσ.agreesOver hm hT hε hβ hβ
  obtain ⟨J, hJ, hJ', h⟩ := exists_isRegularStructure_carry σ (hl β hβ).1 (hl β hβ).1
    (hl β hβ).2.1 (hl β hβ).2.1 hR hR
  have hmodel (c : ReebChord (T.knot β)) :=
    hcap.exists_eq (nonempty_framedCapping isCylindrical_modelStructure (hl β hβ).1 c)
  have h1 (j) (c) : ∃ C : FramedCapping (J j) c, C.toEndOperator = cap (T.knot β) c := by
    obtain ⟨C, hC⟩ := hmodel c
    exact hC ▸ (h j).1.2 C
  choose C hC using h1
  choose C' hC' using fun j => exists_framedCapping_image σ hA (C j) fun c =>
    ((h j).2.2 (hmodel c).choose).nonempty
  choose x hx using fun j => exists_isSumOverClasses (h j).1.1 (hl β hβ).1 (T.coordinates β)
    (T.path β) (C j)
  choose x' hx' using fun j => exists_isSumOverClasses (h j).2.1 (hl β hβ).1 (T.coordinates β)
    (T.path β) (C' j)
  obtain ⟨j, ⟨h3, h4⟩, h5, h6⟩ := (((hk J hJ fun j => (h j).1.1).and
    (hk'.eventually_associated (hl β hβ).1 (hl β hβ).2.1 hR hmodel le_rfl hdir hJ'
      fun j => ⟨(h j).2.1, _, _, _, _, hx' j⟩)).and ((hstay J hJ fun j =>
        (h j).1.1.admissible.1).and (hstay _ hJ' fun j => (h j).2.1.admissible.1))).exists
  have h7 := hσ.wordTotal_eq hm hT hβ hβ hA hA' (fun D => h5 D _ p) (fun D => h6 D _ p)
    (fun c hc => hC' j _ c hc rfl) (hx j _) (hx' j _) (v := false) (v' := true)
    (by simp [σ, KnotIsometry.flip, narrowGap])
  rw [← h3 _ ⟨_, _, _, C j, hC j, hx j _⟩, h7]
  exact Int.associated_iff_natAbs.1 h4

end KnotFamily

end KnotContact.Thin

end
