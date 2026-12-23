/-
Loops in a part of a surface belong to as many loops as there can be.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.LoopCount
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.Proofs.PeakExists
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.SaddleLoop
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.InteriorConnected
import Canon.Lemmas.Surface.FaceEuler
import Canon.Lemmas.Surface.TypeCompact

/-!
# As many loops as there can be

A regular level cuts a closed surface into two parts of one type.  Loops in one part that do not
close off a piece of it belong to as many such loops as there can be: if a function with its peaks
on the loops has a saddle in this part, a loop runs through the saddle.  The surface off the loops
is connected, so its Euler characteristic bounds their number.

## Main results

* `FurtherProofs.ContactClass.IsPositiveSystem.card_le`: the bound.
* `FurtherProofs.ContactClass.IsPositiveSystem.exists_card_add_one_eq`: the loops.
-/

open Set Function Filter Topology AlgebraicTopology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {h : X → ℝ}
  {w : X} {χ : ℂ → X}

/-- Loops with other names. -/
theorem IsPositiveSystem.comp_equiv {κ κ' : Type*} {g : κ → ℝ → X} {a : κ × Bool → ℂ}
    {S : κ → ℝ × ℝ → X} (hg : IsPositiveSystem h g w χ a S) (e : κ' ≃ κ) :
    IsPositiveSystem h (fun i => g (e i)) w χ (fun p => a (e p.1, p.2)) fun i => S (e i) where
  contMDiff i := hg.contMDiff _
  mfderiv_ne_zero i := hg.mfderiv_ne_zero _
  apply_zero i := hg.apply_zero _
  apply_one i := hg.apply_one _
  eq_of_eq i k u hu v hv h := (hg.eq_of_eq _ _ u hu v hv h).imp_left fun h => e.injective h
  isLocalDiffeomorphAt_star := hg.isLocalDiffeomorphAt_star
  injective_ray p q h := by simpa [Prod.ext_iff] using hg.injective_ray h
  norm_ray p := hg.norm_ray _
  apply_ray i := hg.apply_ray _
  isLocalDiffeomorphAt_strip i := hg.isLocalDiffeomorphAt_strip _
  exists_apply_half i := hg.exists_apply_half _
  pos i := hg.pos _
  exists_reaching := by
    rw [e.surjective.iUnion_comp fun i => g i '' Icc 0 1]
    exact hg.exists_reaching

variable [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X]

/-- Near a point of a loop there are points off the loops. -/
theorem IsLoopSystem.frequently_notMem {κ : Type*} [Finite κ] {g : κ → ℝ → X}
    {a : κ × Bool → ℂ} {S : κ → ℝ × ℝ → X}
    (hg : IsLoopSystem (E := EuclideanSpace ℝ (Fin 2)) g w χ a S) (i : κ) :
    ∃ᶠ x in 𝓝 (g i (1 / 2)), x ∉ ⋃ i, g i '' Icc 0 1 := fun h1 => by
  simp only [not_not] at h1
  have : Nonempty κ := ⟨i⟩
  obtain ⟨V, ε, ρ, f, -, -, hρ, -, hf⟩ := hg.exists_isSurfaceRibbon
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) univ_mem one_pos
  obtain ⟨c, -, hci⟩ := hg.exists_apply_half i
  have h2 : g i (1 / 2) = S i (1 / 2, 0) := by simpa using hci.self_of_nhds
  have h3 : Tendsto (fun s : ℝ => S i (1 / 2 + s, 0)) (𝓝[>] 0) (𝓝 (g i (1 / 2))) := by
    have h4 : ContinuousAt (fun s : ℝ => S i (1 / 2 + s, 0)) 0 := ContinuousAt.comp (g := S i)
      (by simpa using (hg.isLocalDiffeomorphAt_strip i).contMDiffAt.continuousAt)
      (by fun_prop : ContinuousAt (fun s : ℝ => ((1 / 2 + s, 0) : ℝ × ℝ)) 0)
    rw [ContinuousAt, add_zero, ← h2] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨s, h5, h6⟩ := ((h3.eventually h1).and (Ioo_mem_nhdsGT hρ)).exists
  obtain ⟨h7, h8⟩ := hf.apply_square i (1 / 2 + s, 0)
    ⟨⟨by linarith [h6.1], by linarith [h6.2]⟩, by linarith, hρ.le⟩
  rw [(hf.eq_zero_iff _ h7).2 h5, add_sub_cancel_left, eq_comm, abs_eq_zero] at h8
  exact h6.1.ne' h8

/-- **The number of the loops is bounded**: the surface off them is connected and not compact. -/
theorem IsPositiveSystem.card_le {κ : Type} [Finite κ] [Nonempty κ] {g : κ → ℝ → X}
    {a : κ × Bool → ℂ} {S : κ → ℝ × ℝ → X} (hg : IsPositiveSystem h g w χ a S)
    (hc : IsConnected {y | h y ≤ 0}) : (Nat.card κ : ℤ) ≤ 2 - eulerCharacteristic X := by
  set Γ := ⋃ i, g i '' Icc 0 1 with hΓ
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 2) X
  have h1 := Surface.lowersEuler_loops hN (fun i => (hg.contMDiff i).continuous) hg.apply_zero
    hg.apply_one hg.eq_of_eq
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  have h0 : {y | h y ≤ 0} ⊆ Γᶜ := fun y hy hyΓ => by
    obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hyΓ
    exact (hg.pos i u).not_ge hy
  -- the complement is connected
  have h2 : IsConnected Γᶜ := by
    refine ⟨⟨x₀, h0 hx₀⟩, isPreconnected_of_forall x₀ fun x hx => ?_⟩
    rcases le_or_gt (h x) 0 with h2 | h2
    · exact ⟨_, h0, hx₀, h2, hc.isPreconnected⟩
    · obtain ⟨C, hC, hCc, hxC, y, hy, hy0⟩ := hg.exists_reaching x h2 hx
      exact ⟨_, union_subset h0 fun z hz => (hC hz).2, Or.inl hx₀, Or.inr hxC,
        hc.isPreconnected.union y hy0.le hy hCc⟩
  let U : TopologicalSpace.Opens X := ⟨Γᶜ, h1.isClosed.isOpen_compl⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 h2
  -- it is not compact
  have : NoncompactSpace U := not_compactSpace_iff.1 fun h3 => by
    obtain ⟨i⟩ := ‹Nonempty κ›
    have h4 : IsOpen Γ := isClosed_compl_iff.1 (isCompact_iff_compactSpace.2 h3).isClosed
    exact hg.toIsLoopSystem.frequently_notMem i ((h4.eventually_mem (mem_iUnion.2
      ⟨i, 1 / 2, by norm_num, rfl⟩)).mono fun x hx => not_not.2 hx)
  have h3 := Surface.eulerCharacteristic_le_one (S := U)
  have h4 := h1.eq
  change eulerCharacteristic U = _ at h4
  linarith

omit [T2Space X] [CompactSpace X] in
/-- The part of a surface where a regular function is positive is connected if it is so with its
boundary. -/
theorem isPreconnected_pos (o : Manifold.Orientation (𝓡 2) X) (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y)) {G n : ℕ}
    (hT : Surface.IsOfType {y | 0 ≤ h y} G n 0) : IsPreconnected {y | 0 < h y} := by
  obtain ⟨_, _, -, -, hb, -⟩ := exists_superlevelSurface o hh hreg
  have : ConnectedSpace {y | 0 ≤ h y} := hT.connectedSpace
  convert (Manifold.isPreconnected_interior (n := 2) (M := {y | 0 ≤ h y})).image Subtype.val
    continuous_subtype_val.continuousOn
  ext y
  rw [← ModelWithCorners.compl_boundary, hb]
  constructor
  · exact fun (hy : 0 < h y) => ⟨⟨y, hy.le⟩, hy.ne', rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact lt_of_le_of_ne x.2 (Ne.symm hx)

/-- **Loops belong to as many loops as there can be.** -/
theorem IsPositiveSystem.exists_card_add_one_eq {κ : Type} [Finite κ] [Nonempty κ]
    {g : κ → ℝ → X} {a : κ × Bool → ℂ} {S : κ → ℝ × ℝ → X} (hg : IsPositiveSystem h g w χ a S)
    (o : Manifold.Orientation (𝓡 2) X) (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y)) {G n : ℕ}
    (hT : Surface.IsOfType {y | 0 ≤ h y} G n 0) (hT' : Surface.IsOfType {y | h y ≤ 0} G n 0) :
    ∃ (d : ℕ) (g' : Fin d → ℝ → X) (a' : Fin d × Bool → ℂ) (S' : Fin d → ℝ × ℝ → X) (i : κ → Fin d),
      IsPositiveSystem h g' w χ a' S' ∧ Injective i ∧ (∀ k, g' (i k) = g k) ∧
        d + 1 = 2 * G + n := by
  have hreg' : ∀ y, h y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y ≠ 0 := fun y hy h0 => by
    obtain ⟨u, hu⟩ := hreg y hy (1 : ℝ)
    rw [h0] at hu
    exact zero_ne_one (α := ℝ) hu
  have hneg : IsConnected {y | h y ≤ 0} := isConnected_iff_connectedSpace.2 hT'.connectedSpace
  -- the largest number of loops
  let A : Set ℕ := {d | ∃ (g' : Fin d → ℝ → X) (a' : Fin d × Bool → ℂ) (S' : Fin d → ℝ × ℝ → X)
    (i : κ → Fin d), IsPositiveSystem h g' w χ a' S' ∧ Injective i ∧ ∀ k, g' (i k) = g k}
  have hA : ∀ {κ' : Type} [Finite κ'] {g' : κ' → ℝ → X} {a' : κ' × Bool → ℂ} {S' : κ' → ℝ × ℝ → X}
      {i : κ → κ'}, IsPositiveSystem h g' w χ a' S' → Injective i → (∀ k, g' (i k) = g k) →
      Nat.card κ' ∈ A := fun {κ'} _ {g' a' S' i} hg' hi hgi => by
    let e := Finite.equivFin κ'
    exact ⟨_, _, _, fun k => e (i k), hg'.comp_equiv e.symm, e.injective.comp hi,
      fun k => by rw [e.symm_apply_apply, hgi]⟩
  have hbdd : BddAbove A := ⟨(2 - eulerCharacteristic X).toNat, fun d ⟨_, _, _, i, hg', _⟩ => by
    have : Nonempty (Fin d) := ‹Nonempty κ›.map i
    have h1 := hg'.card_le hneg
    rw [Nat.card_fin] at h1
    omega⟩
  obtain ⟨g', a', S', i, hg', hi, hgi⟩ := Nat.sSup_mem ⟨_, hA hg injective_id fun _ => rfl⟩ hbdd
  refine ⟨_, g', a', S', i, hg', hi, hgi, ?_⟩
  -- there are no saddles off them
  have : Nonempty (Fin (sSup A)) := ‹Nonempty κ›.map i
  obtain ⟨c, ν, hν⟩ := hg'.exists_isPeakFunction hh hreg' (isPreconnected_pos o hh hreg hT)
  rw [← hg'.card_add_one_eq o hh hreg hT hT' hν fun q hq hqΓ hq0 => ?_, Nat.card_fin]
  obtain ⟨γ, b, S'', h1⟩ := hg'.exists_option hν hq hqΓ hq0
  have h2 := le_csSup hbdd (hA h1 ((Option.some_injective _).comp hi) hgi)
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h2
  omega

end FurtherProofs.ContactClass
