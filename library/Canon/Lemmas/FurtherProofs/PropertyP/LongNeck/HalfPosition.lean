/-
Equations with insertions on a half of a twisted space in general position.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LoopAdjustment
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfAdjustable
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MorePaths

/-!
# General position on a half

On a half of a twisted space there are a perturbation and insertions at given places in general
position, if the neck has a system of quiet critical points and if the index of the linearised
equation is given by the charge and by the limit on the neck.  The end of the half has to start
late.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsStartTerm.exists_isRegularData`
* `FurtherProofs.PropertyP.TwistedHalf.IsStartTerm.exists_isRegularData_mem`: the perturbation
  lies in a given class.
* `FurtherProofs.PropertyP.TwistedHalf.IsStartTerm.exists_isRegularData_of_hasStrip`: the regions
  of the insertions lie in a given set.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {κ κ' : Type*} [Finite κ] [Finite κ']
  {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {S : SliceTerm hf pairTwist} {V : Set N} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {a : ℝ}
  {Ψ : κ' → TorusColumn J N (Fin 2 → ℤˣ)}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {ht : IsTwist f pairTwist}

/-- **General position on a half.**  There are a perturbation and insertions at given places in
general position, with any large number of paths, if the end starts late.  The further terms of the
perturbation lie in the strips over the columns `Ψ`, and the regions of the insertions in the open
set `W`, if the components of `W` which contain the places contain strips.  The perturbation may be
chosen in a class which is closed under the addition of small terms. -/
theorem IsStartTerm.exists_isRegularData_mem (hP : L.IsStartTerm S V P)
    (hSl : S.IsLoopSum ht V) (hS : S.IsNeckSystem V x m) (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y) (hi : L.HasIndexFormula S x m a)
    {W : Set L.toPiece} (hW : IsOpen W) (hWG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W)
    (hWV : W ⊆ L.startPart V) {l : List (Place L.toPiece)} (hl : IsSeparated l)
    (hlW : ∀ i, ∃ z, (l.get i).zeros ⊆ connectedComponentIn W z ∧
      L.HasStrip (connectedComponentIn W z))
    {𝒬 : Set (Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)} (hP𝒬 : P ∈ 𝒬)
    (h𝒬 : ∀ P' ∈ 𝒬, ∀ R : Finset (FiniteTerm (𝓡 4) L.toPiece.frame pairTwist),
      ↑R ⊆ L.lateTerms hf Ψ 1 →
        ∀ᶠ w in 𝓝 (0 : R → ℝ), P'.addTerms (fun m => m.1.1) w ∈ 𝒬) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) (Fin n) ℂ) (b₀ : ℝ≥0),
      P' ∈ 𝒬 ∧ (∃ T ≥ 1, L.IsLateChange hf Ψ T P P') ∧ (∀ i, C.region i ⊆ W) ∧
        ∀ b ≥ b₀, (L.later b).IsRegularData S V x m a l P' C := by
  have : Fact (IsTwist L.toPiece.frame pairTwist) := ⟨L.toPiece.isTwist⟩
  obtain ⟨C₁, hC₁⟩ := L.exists_isSobolevPiece_univ
  obtain ⟨χ, hχ⟩ := L.exists_isSlowCutoff
  obtain ⟨β, hβ⟩ := hS.exists_abs_function_le
  obtain ⟨M₀, hM₀⟩ := (finite_range m).bddBelow
  obtain ⟨E₀, hE₀⟩ := hP.exists_mem_solutionsAt (Ψ := Ψ) ht hS.isQuietSystem hβ
    ((2 * (l.length : ℝ) + a - M₀) / 2)
  obtain ⟨T, C, hT, hC, hCl, hC'⟩ :=
    hP.exists_insertions hS.isQuietSystem ht hW hWG hWV hl hlW 1 E₀
  obtain ⟨n₁, D, -, hDG, hD1, hDs⟩ := Insertions.exists_adjustment (C := C) (O := C.region)
    (L := fun i => (l.get i).zeros) L.toPiece.isLocalFrameOn L.toPiece.isTwist hC.isOpen_region
    (fun i => (hC' i).1.isPreconnected) (fun i g _ => hCl.smul_mem_region i g) (fun i => subset_rfl)
    (fun i => (hC' i).2.1) hC.isOpen_domain (fun i g _ => hCl.smul_mem_domain i g)
    (fun i => (l.get i).isCompact) hCl.zeros_subset
    (fun i => (hCl.zeros_subset i).trans (hC.domain_subset i)) (fun B hB => hB.1)
    fun i => (hC' i).2.2.2.2.2
  have hT0 : (1 / 2 : ℝ) ≤ T + 1 := by linarith
  have hC₁' := L.isExhaustion.isEmbedded L.toPiece.isLocalFrameOn hC₁ pairTwist
  have hd := denseRange_smoothJet (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist
    L.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion
  have hCT : ∀ i, ∀ y ∈ C.region i, L.neckTime y < T + 1 := fun i y hy =>
    ((hC' i).2.2.2.1 y hy).trans (lt_add_one T)
  have hadj := hP.isAdjustable (hN := L.exists_structureFunction_le) (hC₁ := hC₁') (hd := hd) hSl hS
    hΨ hL hi hT0 hC hCT (fun y => (hCl.ncard_le y).trans_lt (by simp)) (D := D)
    (fun i y hy h0 => (hD1 i).filter_mono (nhds_le_nhdsSet ((hC' i).2.2.2.2.1 y hy h0))) (E₀ := E₀)
    fun P' hP' B hB => (hE₀ hT (lt_add_one T) hP' hB).imp_right fun h k hk i y hy =>
      hDs B (h (by
        rw [Fintype.card_fin] at hk
        linarith [hM₀ (mem_range_self k)])) i y hy
  obtain ⟨P', hP'', p, -, hgen⟩ := (hadj.subset
    (𝒜' := {P' | ∀ t, P' t ∈ L.lateChanges hf Ψ (T + 1) P ∧ P' t ∈ 𝒬}) (fun P' h t => (h t).1)
    fun {P' R} hP' hR => by
      filter_upwards [hadj.termFamily_mem (fun t => (hP' t).1) hR, h𝒬 _ (hP' 0).2 R fun r hr => by
        obtain ⟨k, a, b, ha, hr⟩ := mem_iUnion.1 (hR hr)
        exact mem_iUnion.2 ⟨k, a, b, by linarith, hr⟩] with w h1 h2 t
      refine ⟨h1 t, ?_⟩
      rwa [termFamily, one_smul, Subsingleton.elim t 0]).exists_isInGeneralPosition
    (P := fun _ => P) (fun _ => ⟨self_mem_lateChanges, hP𝒬⟩) hχ L.isExhaustion (by simp)
    (fun P' hP' t _ =>
      ({ hC with disjoint_support := fun i => hadj.disjoint_support i t fun t => (hP' t).1 } :
        (C.vary C.weight C.place).IsAdmissible (P' t))) univ_mem
  have hP' := fun t => (hP'' t).1
  obtain ⟨b₀, hb₀⟩ := (hP' 0).1.exists_isCountData hP hSl hΨ hV hVG hT0 hC hCl (fun i k => k.elim)
    hCT D hDG p (0 : Fin 0 → ℝ)
  obtain ⟨b₁, hb₁⟩ := (hP' 0).1.exists_isLateEndTerm hP (one_half_pos.trans_le hT0)
  obtain ⟨N₀, hN₀⟩ := L.exists_structureFunction_le
  have hlin : ∀ {B}, IsSolution L.toPiece.isLocalFrameOn (P' 0) B → (∃ K : ℝ, ∀ i y, ‖B i y‖ ≤ K) →
      ∀ {b k}, IsAsymptotic pairTwist hf A (L.later b).neck B (x k) →
        ∃ D, IsLinearization L.toPiece.isLocalFrameOn (P' 0) B D ∧ (D.toLinearMap.index : ℝ) =
          2 * charge L.toPiece.isLocalFrameOn B + m k - a := fun {B} hB hb {b k} hk => by
    have h1 := isLinearization_sliceDeriv (P := P' 0) L.toPiece.isTwist hB.isConnection
      (memLp_top_deformationPotential (fun i => (hB.isConnection i).1.continuous) hN₀
        hb.choose_spec) hC₁' hd
    exact ⟨_, h1, (hi hb₁ hB hb ((isAsymptotic_later hB.isConnection b).1 hk) h1).2⟩
  refine ⟨n₁, fun n hn => ⟨P' 0, (D.insertions (fun _ => C.weight) (fun _ => C.place) (fun _ => 1)
    (p, (0 : Fin 0 → ℝ))).extend fun s => Fin.castLE hn (s.elim Empty.elim id), b₀, (hP'' 0).2,
    ⟨T + 1, by linarith, (hP' 0).1⟩, fun i => (hC' i).2.2.1, fun b hb =>
      IsRegularData.extend ⟨hb₀ b hb, ?_, ?_⟩ ?_⟩⟩
  · exact
    { isAdmissible := (hb₀ b hb).isAdmissible
      isCompact := (hb₀ b hb).isAt.isCompact_zeros
      ncard_lt := fun y => ((hb₀ b hb).isAt.ncard_le y).trans_lt (by simp)
      two_mul_card_le := fun {k B K y} hB hb hk hy => by
        obtain ⟨D', hD', h1⟩ := hlin hB hb hk
        rw [← h1]
        exact_mod_cast (hgen 0 (mem_univ _)).two_mul_card_le hB hb hD' hy }
  · rintro k r z hr ⟨hB, hb, hk, hz, h1, h2⟩
    obtain ⟨D', hD', h3⟩ := hlin hB hb hk
    refine (hgen 0 (mem_univ _)).isRegularInsertion hB hb hD' h1 h2 ?_
    rw [hz, hr] at h3
    rw [Fintype.card_fin]
    exact_mod_cast h3
  · rintro (s | s) (t | t) h
    exacts [s.elim, s.elim, t.elim, congrArg _ (Fin.castLE_injective hn h)]

/-- **General position on a half** with insertions in an open set whose components contain
strips. -/
theorem IsStartTerm.exists_isRegularData_of_hasStrip (hP : L.IsStartTerm S V P)
    (hSl : S.IsLoopSum ht V) (hS : S.IsNeckSystem V x m) (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y) (hi : L.HasIndexFormula S x m a)
    {W : Set L.toPiece} (hW : IsOpen W) (hWG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W)
    (hWV : W ⊆ L.startPart V) {l : List (Place L.toPiece)} (hl : IsSeparated l)
    (hlW : ∀ i, ∃ z, (l.get i).zeros ⊆ connectedComponentIn W z ∧
      L.HasStrip (connectedComponentIn W z)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) (Fin n) ℂ) (b₀ : ℝ≥0),
      (∃ T ≥ 1, L.IsLateChange hf Ψ T P P') ∧ (∀ i, C.region i ⊆ W) ∧
        ∀ b ≥ b₀, (L.later b).IsRegularData S V x m a l P' C := by
  obtain ⟨n₀, h⟩ := hP.exists_isRegularData_mem hSl hS hΨ hV hVG hL hi hW hWG hWV hl hlW
    (mem_univ P) fun _ _ _ _ => .of_forall fun _ => mem_univ _
  exact ⟨n₀, fun n hn => let ⟨P', C, b₀, _, h⟩ := h n hn; ⟨P', C, b₀, h⟩⟩

/-- **General position on a half** if all components of the half meet the neck. -/
theorem IsStartTerm.exists_isRegularData (hP : L.IsStartTerm S V P) (hSl : S.IsLoopSum ht V)
    (hS : S.IsNeckSystem V x m) (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y) (hi : L.HasIndexFormula S x m a)
    {l : List (Place L.toPiece)} (hl : IsSeparated l)
    (hlV : ∀ i, (l.get i).zeros ⊆ L.startPart V)
    (hlz : ∀ i, ∃ z : L.toPiece, (l.get i).zeros ⊆ connectedComponent z) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) (Fin n) ℂ) (b₀ : ℝ≥0),
      ∀ b ≥ b₀, (L.later b).IsRegularData S V x m a l P' C := by
  obtain ⟨n₀, h⟩ := hP.exists_isRegularData_of_hasStrip hSl hS hΨ hV hVG hL hi
    (isOpen_startPart hV) (fun g x hx => smul_mem_startPart hVG g hx) subset_rfl hl fun i => by
      obtain ⟨z, hz⟩ := hlz i
      obtain ⟨z', hz', h⟩ := exists_hasStrip hΨ (hL z)
      exact ⟨z', fun x hx => hz' ⟨hlV i hx, hz hx⟩, h⟩
  exact ⟨n₀, fun n hn => let ⟨P', C, b₀, _, _, h⟩ := h n hn; ⟨P', C, b₀, h⟩⟩

end FurtherProofs.PropertyP.TwistedHalf
