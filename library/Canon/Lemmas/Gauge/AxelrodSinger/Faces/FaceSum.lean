/-
The coloured faces summed over the connected graphs: only the full face survives.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.PairFace
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceSum

/-!
# The faces with colours, summed

Summed over the colourings a face of a connected graph is zero, unless it is a pair of vertices
with a single edge or the block of all vertices.  Summed over the connected graphs the pairs with
a single edge cancel too.  The block of all vertices gives the weight of the graph, the colours
agreeing along every edge, times the face of the scalar form.

## Main definitions

* `Gauge.AxelrodSinger.colourGraphFace`: the face of a named graph summed over colourings.
* `Gauge.AxelrodSinger.pairedWeight`: the weight of a graph in colours.

## Main results

* `Gauge.AxelrodSinger.colourGraphFace_eq`
* `Gauge.AxelrodSinger.sum_colourGraphFace_eq_full`
* `Gauge.AxelrodSinger.sum_colourFaces_eq_full`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi Jacobi.PointClusters Jacobi.Diagram
open Manifold3.KKT
open scoped Classical

noncomputable section

namespace Gauge.AxelrodSinger

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ}

/-- The weight of a pairing of the slots: the colours agree along the pairs. -/
def pairedWeight (σ : κ → κ → κ → ℝ) (p : Fin m × Fin 3 → Fin m × Fin 3) : ℝ :=
  ∑ c : Fin m × Fin 3 → κ, if ∀ s, c s = c (p s) then vertexWeight σ c else 0

section Weight

open Module
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- With the structure constants it is the weight of the graph in the colours. -/
theorem pairedWeight_structureConstant (D : Diagram (Fin m) Empty) (B : LinearMap.BilinForm ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    pairedWeight (structureConstant I (G := G) B b) D.slotPair = colourWeight I G D B b := by
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : ∀ s, c s = c (D.slotPair s)
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]

end Weight

variable {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι}

/-- The face of a named graph with its normalisation, summed over the colourings. -/
def colourGraphFace (f : BlockMap cl) (σ : κ → κ → κ → ℝ) (W : (Fin m → R3) → ℝ)
    (γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (t : ℝ)
    (D : Diagram (Fin m) Empty) : ℝ :=
  ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ∫ q, colourFaceDensity f σ W γ t D q

variable {f : BlockMap cl} {σ : κ → κ → κ → ℝ}
  {γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ω : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ρ : κ → κ → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} (hσ : IsBracketTensor σ)
  (hγ : HasColourShape f σ γ ω ρ I U) {t : ℝ} (ht : t ∈ I) {W : (Fin m → R3) → ℝ}
  (hWU : tsupport W ⊆ U)

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] hσ hγ ht hWU in
/-- In a full face that is a pair all slots of the first vertex go to the second. -/
theorem slotPair_eq_of_full_pair {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree) {v w : Fin m}
    (hp : f.IsPairFace v w) (hfull : f.IsFullFace) (l : Fin 3) : (D.slotPair (v, l)).1 = w := by
  obtain ⟨v₀, hv₀⟩ := hfull
  have hloop := (Vacuum.isLoopFree_iff D).1 hD (v, l)
  set u := (D.slotPair (v, l)).1
  have h1 := hv₀ u
  have h2 := hv₀ v
  rw [hp.first_eq f] at h1 h2
  rw [if_neg hp.1] at h2
  split_ifs at h1 with e
  · exact e
  · exact absurd (Option.some_inj.1 (h1.trans h2.symm)) hloop

include hγ ht hWU

/-- On the full face a colouring with one colour on every edge has almost everywhere the density
of the scalar form. -/
theorem faceDensity_colouringForms_ae_eq_of_full {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree)
    (hfull : f.IsFullFace) {c : Fin m × Fin 3 → κ} (hc : ∀ h, c h = c (D.slotPair h)) :
    f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (colouringForms D.slotPair γ c) t =ᵐ[volume]
      f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (pairForms D.slotPair ω) t := by
  obtain ⟨v, hv⟩ := hfull
  filter_upwards [ae_cross_ne f, f.ae_block_ne] with q hcq hb
  by_cases hW0 : W (f.scaleMap 0 q) = 0
  · simp [BlockMap.faceDensity, hW0]
  have hq : q ∈ f.genericSet U := ⟨hWU (subset_tsupport _ hW0), hb, hcq⟩
  simp only [BlockMap.faceDensity, fluxDensity]
  refine congrArg (W _ * ·) (DFunLike.congr_fun (fluxForm_congr _ _ _ (fun s _ => ?_) _) _)
  have h := colouringForms_of_seen hγ ht c ((Vacuum.isLoopFree_iff D).1 hD) hq
    (h := s) ⟨(hv _).trans (hv _).symm, hc s⟩
  exact LinearMap.ext fun ξ => LinearMap.ext fun η => by simp only [formsAt_apply, pairForms, h]

/-- On the full face a colouring with one colour on every edge has the face of the scalar form. -/
theorem integral_colouringForms_of_full {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree)
    (hfull : f.IsFullFace) {c : Fin m × Fin 3 → κ} (hc : ∀ h, c h = c (D.slotPair h)) :
    ∫ q, f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (colouringForms D.slotPair γ c) t q =
      ∫ q, f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (pairForms D.slotPair ω) t q :=
  integral_congr_ae (faceDensity_colouringForms_ae_eq_of_full hγ ht hWU hD hfull hc)

include hσ

/-- **The face of one graph.**  Away from the pairs with a single edge only the full face
survives. -/
theorem colourGraphFace_eq {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree) (hconn : D.Connected)
    (hf : f.Nontrivial) (hsingle : ∀ v w, f.IsPairFace v w → ¬IsSingleEdge D v w)
    (hi : ∀ c : Fin m × Fin 3 → κ, Integrable (f.faceDensity (slotPair_involutive D)
      (mem_tailSlots_iff D) W (colouringForms D.slotPair γ c) t)) :
    colourGraphFace f σ W γ t D =
      if f.IsFullFace then pairedWeight σ D.slotPair * f.graphFace W ω t D else 0 := by
  set F := fun (c : Fin m × Fin 3 → κ) => f.faceDensity (slotPair_involutive D)
    (mem_tailSlots_iff D) W (colouringForms D.slotPair γ c) t with hF
  set P : (Fin m × Fin 3 → κ) → Prop := fun c =>
    ∃ v w, f.IsPairFace v w ∧ ∃! i, IsSeen f D.slotPair c (v, i) with hP
  set Q : (Fin m × Fin 3 → κ) → Prop := fun c =>
    f.IsFullFace ∧ ∀ h, c h = c (D.slotPair h) with hQ
  have hdisj : ∀ c, Q c → ¬P c := by
    rintro c ⟨hfull, hc⟩ ⟨v, w, hvw, i, -, hu⟩
    obtain ⟨v₀, hv₀⟩ := hfull
    have hs : ∀ l, IsSeen f D.slotPair c (v, l) := fun l =>
      ⟨(hv₀ _).trans (hv₀ _).symm, hc _⟩
    exact absurd ((hu 0 (hs 0)).trans (hu 1 (hs 1)).symm) (by decide)
  -- the colourings of the pairs
  have hpairs : ∫ q, ∑ c, (if P c then vertexWeight σ c else 0) * F c q = 0 := by
    by_cases hex : ∃ v w, f.IsPairFace v w
    swap
    · have : ∀ c, ¬P c := fun c ⟨v, w, h, _⟩ => hex ⟨v, w, h⟩
      simp [this]
    obtain ⟨v, w, hvw⟩ := hex
    have hsplit : ∀ c, (if P c then vertexWeight σ c else 0) = ∑ i, if IsSeen f D.slotPair c (v, i) ∧
        ∀ l, l ≠ i → ¬IsSeen f D.slotPair c (v, l) then vertexWeight σ c else 0 := by
      intro c
      split_ifs with hc
      · obtain ⟨v', w', h', i, hsi, hu⟩ := hc
        obtain ⟨rfl, rfl⟩ := hvw.unique f h'
        rw [Finset.sum_eq_single i (fun l _ hl => if_neg fun h => hl (hu l h.1)) (by simp),
          if_pos ⟨hsi, fun l hl hsl => hl (hu l hsl)⟩]
      · exact (Finset.sum_eq_zero fun i _ => if_neg fun h =>
          hc ⟨v, w, hvw, i, h.1, fun l hl => by_contra fun hne => h.2 l hne hl⟩).symm
    have hi0 : ∀ i : Fin 3, (fun q => ∑ c, (if IsSeen f D.slotPair c (v, i) ∧
        ∀ l, l ≠ i → ¬IsSeen f D.slotPair c (v, l) then vertexWeight σ c else 0) * F c q)
          =ᵐ[volume] 0 := by
      intro i
      by_cases hiw : (D.slotPair (v, i)).1 = w
      · obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ (D.slotPair (v, j)).1 = w := by
          by_contra! h
          exact hsingle v w hvw ⟨i, hiw, fun j hj => by_contra fun e => h j e hj⟩
        exact sum_onlySeen_eq_zero hσ hγ ht hWU hD hvw hji.symm hiw hj
      · refine Eventually.of_forall fun q => Finset.sum_eq_zero fun c _ => ?_
        have hno : ¬IsSeen f D.slotPair c (v, i) := fun h => by
          have h1 := h.1
          rw [hvw.first_eq f, hvw.first_eq f v, if_neg hvw.1, if_neg hiw] at h1
          exact (Vacuum.isLoopFree_iff D).1 hD (v, i) (Option.some_inj.1 h1)
        rw [if_neg fun h => hno h.1, zero_mul]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [eventually_all.2 hi0] with q hq
    simp only [hsplit, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => hq i
  have hterm : ∀ c, vertexWeight σ c * ∫ q, F c q =
      (if P c then vertexWeight σ c else 0) * (∫ q, F c q) +
        (if Q c then vertexWeight σ c else 0) * ∫ q, f.faceDensity (slotPair_involutive D)
          (mem_tailSlots_iff D) W (pairForms D.slotPair ω) t q := by
    intro c
    by_cases hq : Q c
    · rw [if_neg (hdisj c hq), if_pos hq, zero_mul, zero_add]
      exact congrArg (_ * ·) (integral_colouringForms_of_full hγ ht hWU hD hq.1 hq.2)
    by_cases hp : P c
    · rw [if_pos hp, if_neg hq, zero_mul, add_zero]
    · rw [if_neg hp, if_neg hq, zero_mul, zero_mul, add_zero]
      refine mul_eq_zero_of_right _ (integral_colouringForms_eq_zero hD hconn _ _ hγ ht hWU hf
        (fun v w h hu => hp ⟨v, w, h, hu⟩) hq (hi c))
  have hsum : ∫ q, colourFaceDensity f σ W γ t D q =
      (∑ c, if Q c then vertexWeight σ c else 0) * ∫ q, f.faceDensity (slotPair_involutive D)
        (mem_tailSlots_iff D) W (pairForms D.slotPair ω) t q := by
    unfold colourFaceDensity
    rw [integral_finsetSum _ fun c _ => (hi c).const_mul _]
    simp only [integral_const_mul]
    rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [integral_finsetSum _ fun c _ => (hi c).const_mul _] at hpairs
    simp only [integral_const_mul] at hpairs
    rw [hpairs, zero_add]
  rw [colourGraphFace, hsum]
  by_cases hfull : f.IsFullFace
  · rw [if_pos hfull, BlockMap.graphFace, pairedWeight]
    simp only [hQ, hfull, true_and]
    ring
  · simp [hQ, hfull]

/-- **Summed over the connected graphs only the full face survives.** -/
theorem sum_colourGraphFace_eq_full (hf : f.Nontrivial) {S : Finset (Diagram (Fin m) Empty)}
    (hS : ∀ D, D ∈ S ↔ D.IsLoopFree ∧ D.Connected)
    (hi : ∀ D ∈ S, ∀ c : Fin m × Fin 3 → κ, Integrable (f.faceDensity (slotPair_involutive D)
      (mem_tailSlots_iff D) W (colouringForms D.slotPair γ c) t)) :
    ∑ D ∈ S, colourGraphFace f σ W γ t D =
      if f.IsFullFace then ∑ D ∈ S, pairedWeight σ D.slotPair * f.graphFace W ω t D else 0 := by
  by_cases hex : ∃ v w, f.IsPairFace v w ∧ ∃ D ∈ S, IsSingleEdge D v w
  swap
  · push Not at hex
    split_ifs with hfull
    · refine Finset.sum_congr rfl fun D hD => ?_
      rw [colourGraphFace_eq hσ hγ ht hWU ((hS D).1 hD).1 ((hS D).1 hD).2 hf
        (fun v w h => hex v w h D hD) (hi D hD), if_pos hfull]
    · refine Finset.sum_eq_zero fun D hD => ?_
      rw [colourGraphFace_eq hσ hγ ht hWU ((hS D).1 hD).1 ((hS D).1 hD).2 hf
        (fun v w h => hex v w h D hD) (hi D hD), if_neg hfull]
  obtain ⟨v, w, hvw, D₀, hD₀, hone⟩ := hex
  have hfull : ¬f.IsFullFace := fun h => by
    obtain ⟨i, -, hu⟩ := hone
    have hall := slotPair_eq_of_full_pair ((hS D₀).1 hD₀).1 hvw h
    exact absurd ((hu 0 (hall 0)).trans (hu 1 (hall 1)).symm) (by decide)
  rw [if_neg hfull, ← Finset.sum_filter_add_sum_filter_not S fun D => IsSingleEdge D v w,
    Finset.sum_eq_zero (s := S.filter fun D => ¬IsSingleEdge D v w) fun D hD => ?_, add_zero]
  swap
  · obtain ⟨hD, hns⟩ := Finset.mem_filter.1 hD
    rw [colourGraphFace_eq hσ hγ ht hWU ((hS D).1 hD).1 ((hS D).1 hD).2 hf
      (fun v' w' h => by obtain ⟨rfl, rfl⟩ := hvw.unique f h; exact hns) (hi D hD), if_neg hfull]
  set S₁ := S.filter fun D => IsSingleEdge D v w
  have hint : ∀ D ∈ S₁, Integrable fun q => colourFaceDensity f σ W γ t D q := fun D hD =>
    integrable_finsetSum _ fun c _ => (hi D (Finset.mem_filter.1 hD).1 c).const_mul _
  have hcard : ∀ D ∈ S₁, D.tailSlots.card = D₀.tailSlots.card := fun D _ => by
    have h1 := two_mul_card_chosen (slotPair_involutive D) (mem_tailSlots_iff D)
    have h2 := two_mul_card_chosen (slotPair_involutive D₀) (mem_tailSlots_iff D₀)
    omega
  calc ∑ D ∈ S₁, colourGraphFace f σ W γ t D
      = ((2 : ℝ) ^ D₀.tailSlots.card)⁻¹ * ∑ D ∈ S₁, ∫ q, colourFaceDensity f σ W γ t D q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun D hD => by rw [colourGraphFace, hcard D hD]
    _ = 0 := by
        rw [← integral_finsetSum _ hint, integral_eq_zero_of_ae
          (sum_singleEdge_colourFaceDensity hσ hγ ht hWU hvw S₁
            fun D => by rw [Finset.mem_filter, hS]), mul_zero]

omit hγ in
/-- **Over all faces of a piece only those of the full block survive.** -/
theorem sum_colourFaces_eq_full [Fintype (BlockMap cl)]
    {γ : BlockMap cl → κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
    {ω : BlockMap cl → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
    {ρ : BlockMap cl → κ → κ → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
    (hγ : ∀ f : BlockMap cl, f.Nontrivial → HasColourShape f σ (γ f) (ω f) (ρ f) I U)
    {S : Finset (Diagram (Fin m) Empty)} (hS : ∀ D, D ∈ S ↔ D.IsLoopFree ∧ D.Connected)
    (hi : ∀ f : BlockMap cl, f.Nontrivial → ∀ D ∈ S, ∀ c : Fin m × Fin 3 → κ,
      Integrable (f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (colouringForms D.slotPair (γ f) c) t)) :
    ∑ D ∈ S, ∑ f : BlockMap cl with f.Nontrivial, colourGraphFace f σ W (γ f) t D =
      ∑ D ∈ S, ∑ f : BlockMap cl with f.Nontrivial ∧ f.IsFullFace,
        pairedWeight σ D.slotPair * f.graphFace W (ω f) t D := by
  rw [Finset.sum_comm, Finset.sum_comm (s := S),
    ← Finset.filter_filter (fun f : BlockMap cl => f.Nontrivial), Finset.sum_filter
      (p := fun f : BlockMap cl => f.IsFullFace)]
  refine Finset.sum_congr rfl fun f hf => ?_
  exact sum_colourGraphFace_eq_full hσ (hγ f (Finset.mem_filter.1 hf).2) ht hWU
    (Finset.mem_filter.1 hf).2 hS (hi f (Finset.mem_filter.1 hf).2)

end Gauge.AxelrodSinger

end
