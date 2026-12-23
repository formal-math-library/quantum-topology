/-
The windows of the triangles of the product of the twisted surgery triangle.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductPairs

/-!
# The windows of a triangle of the product

A triangle at a first and a second corner runs from the window of its first corner to one window
on both twisted curves, as the horizontal circle below the descent sees their windows cancel and
the lift of the angle closes up.  So its third corner is at the meridian that of the residue of
the second, it jumps on both curves along the segments between the two windows, and beside the
radius of the longitude it gains on the meridian `m` for every window that it passes, plus `m - a -
1`.  In the same way a disc of the waves and cores from a third corner keeps it at the meridian.

## Main definitions

* `KnotFloer.SurgeryFormula.HasWindowJumps`: the jumps between two windows.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_windows`: the two windows of a triangle.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.hasFlatDiscs_thirdCorner`: the discs from the third
  corners.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- A jump only sees the values off two families, at an angle off the second. -/
theorem hasJump_congr_offCurves {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {A B : Fin d → Circle → S} (hA : IsCurveFamily A)
    (hB : IsCurveFamily B) {k : Fin d} {θ : ℝ} (hθ : ∀ j, A k (Circle.exp θ) ∉ range (B j))
    {f g : S → ℤ} (hfg : ∀ x ∈ offCurves (range ∘ A) (range ∘ B), g x = f x) {n : ℤ}
    (h : HasJump f (A k) θ n) : HasJump g (A k) θ n := by
  filter_upwards [h, Stab.eventually_sidePoint_mem_offCurves hA hB hθ] with ε h₁ h₂
  rwa [hfg _ h₂.1, hfg _ h₂.2]

/-- *The jumps between two windows*: on the twisted curves those of the arcs between the corner
of the window `W` and the meridian of the window `V`. -/
def HasWindowJumps {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (F : WindingFrame S (t + 1)) (φ : ℝ) (γ δ : Circle → S) (a₀ δ₀ : ℝ) (q m a : ℕ) (c : ℝ)
    (f : S → ℤ) (W V : ℤ) : Prop :=
  (∀ θ, γ (Circle.exp θ) ∉ circleSet (fractionalFamily F δ) ∪ circleSet F.core →
    HasJump f γ θ (crossCount θ ((a₀ + W * (2 * π) - δ₀ * cornerHeight m a c) / q)
      ((a₀ + V * (2 * π)) / q))) ∧
  ∀ θ, δ (Circle.exp θ) ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet F.core →
    HasJump f δ θ (crossCount θ ((a₀ + V * (2 * π)) / q)
      ((a₀ + W * (2 * π) - δ₀ * cornerHeight m a c) / q))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

omit [RiemannSurface S] [Nonempty S] in
/-- Both windows may be moved by the periods of the curves. -/
theorem HasWindowJumps.add_mul (hq : 0 < q) {f : S → ℤ} {W V : ℤ}
    (h : HasWindowJumps F φ γ δ a₀ δ₀ q m a c f W V) (r : ℤ) :
    HasWindowJumps F φ γ δ a₀ δ₀ q m a c f (W + q * r) (V + q * r) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e₁ : (a₀ + ((W + q * r : ℤ) : ℝ) * (2 * π) - δ₀ * cornerHeight m a c) / q =
      (a₀ + W * (2 * π) - δ₀ * cornerHeight m a c) / q + r * (2 * π) := by
    push_cast; field_simp; ring
  have e₂ : (a₀ + ((V + q * r : ℤ) : ℝ) * (2 * π)) / q = (a₀ + V * (2 * π)) / q + r * (2 * π) := by
    push_cast; field_simp; ring
  refine ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩ <;> rw [e₁, e₂, Bubble.crossCount_add_two_pi_both]
  exacts [h.1 θ hθ, h.2 θ hθ]

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (hη : b + ε * q ≤ F.s₀ + η / 2) (hι : Topology.IsEmbedding ι)

include D hη hι

/-- **The two windows of a triangle** at a first and a second corner. -/
theorem exists_windows {i : ℤ} {k : Fin q} {v : Gen (shiftedFamily F φ γ) F.core}
    (ψ : TriangleClass (HeegaardFloer.torus (range ∘ shiftedFamily F φ γ))
      (HeegaardFloer.torus (range ∘ fractionalFamily F δ)) (HeegaardFloer.torus (range ∘ F.core))
      (D.firstCorner i).1 (D.secondCorner k).1 v.1) :
    ∃ (f : S → ℤ) (W V : ℤ),
      (∀ u ∈ (circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
          circleSet F.core)ᶜ,
        ∀ u' ∈ connectedComponentIn (circleSet (shiftedFamily F φ γ) ∪
          circleSet (fractionalFamily F δ) ∪ circleSet F.core)ᶜ u, f u' = f u) ∧
      HS.IsTriangleMultiplicities (shiftedFamily F φ γ) (fractionalFamily F δ) F.core ψ f ∧
      (q : ℤ) ∣ i - n * W ∧ (q : ℤ) ∣ ((k : ℕ) : ℤ) - n * V ∧
      γ (strandParam a₀ δ₀ q n (k : ℕ) 0) ∈ SymmetricProductSpace.points v.1 ∧
      HasWindowJumps F φ γ δ a₀ δ₀ q m a c f W V ∧
      f (F.band F.μ (F.s₀, 1 / 4)) - f (F.band F.μ (F.s₀, -(1 / 4))) =
        m * (V - W + 1) - a - 1 := by
  have hA := D.isCurveFamily_first
  have hB : IsCurveFamily (fractionalFamily F δ) := D.isCurveFamily 2
  have hC := F.isCurveFamily_core
  have hq := D.first.strands.pos
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hconst, hmult, ha, hc, hb, hsum⟩ :=
    exists_triangle_edges hA hB hC ψ
  have hxa : ∀ j, shiftedFamily F φ γ j (Circle.exp (sa j)) =
      fractionalFamily F δ j (Circle.exp (eb j)) :=
    eq_of_mk_eq (fun i j u v e => (D.first_second_cases e).1)
      (s := fun k => Circle.exp (sa k)) (e := fun k => Circle.exp (eb k))
      (ha.start.trans hb.finish.symm)
  have hva : ∀ j, shiftedFamily F φ γ j (Circle.exp (ea j)) = F.core j (Circle.exp (sc j)) :=
    eq_of_mk_eq (fun i j u v e => (D.first_core_cases e).1)
      (s := fun k => Circle.exp (ea k)) (e := fun k => Circle.exp (sc k))
      (ha.finish.trans hc.start.symm)
  have hyb : ∀ j, fractionalFamily F δ j (Circle.exp (sb j)) = F.core j (Circle.exp (ec j)) :=
    eq_of_mk_eq (fun i j u v e => D.second_core_index e)
      (s := fun k => Circle.exp (sb k)) (e := fun k => Circle.exp (ec k))
      (hb.start.trans hc.finish.symm)
  -- the lifts
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  obtain ⟨R, Hγ, Hδ, -, hγ, hδ, hlγ, hlδ, hlβ⟩ := D.exists_family_lifts hη hι hM
  have hlift : Hγ (ea F.μ) - Hγ (sa F.μ) + (Hδ (eb F.μ) - Hδ (sb F.μ)) +
      (M F.μ (ec F.μ, 0) - M F.μ (sc F.μ, 0)) = 0 := by
    have h := hsum F.map _ _ _ hlγ hlδ hlβ
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Fintype.sum_eq_single F.μ fun j hj => ?_] at h
    · simpa only [update_self] using h
    have k₁ : M j (sa j, shiftHeight φ (sa j)) = M j (eb j, translateHeight (eb j)) := by
      have e := hxa j
      rw [shiftedFamily_exp φ γ hj, fractionalFamily_exp δ hj] at e
      exact hM.congr hj (((shiftHeight_spec φ).2.2 _).trans_lt (by norm_num))
        ((translateHeight_spec.2.2 _).trans_lt (by norm_num)) e
    have k₂ : M j (ea j, shiftHeight φ (ea j)) = M j (sc j, 0) := by
      have e := hva j
      rw [shiftedFamily_exp φ γ hj, F.core_exp] at e
      exact hM.congr hj (((shiftHeight_spec φ).2.2 _).trans_lt (by norm_num)) (by simp) e
    have k₃ : M j (sb j, translateHeight (sb j)) = M j (ec j, 0) := by
      have e := hyb j
      rw [fractionalFamily_exp δ hj, F.core_exp] at e
      exact hM.congr hj ((translateHeight_spec.2.2 _).trans_lt (by norm_num)) (by simp) e
    simp only [update_of_ne hj, k₁, k₂, k₃]
    ring
  -- the horizontal circle
  obtain ⟨-, s₁, s₂, s₃⟩ := subset_families (F := F) (φ := φ) (γ := γ) (δ := δ)
  have hpass := D.circle_passages_eq_zero
    (const_of_subset (union_subset (union_subset s₁ s₂) s₃) hconst) Subset.rfl hconst
    (sγ := sa F.μ) (eγ := ea F.μ) (sδ := sb F.μ) (eδ := eb F.μ)
    (fun u hu => by
      rw [← shiftedFamily_self (F := F) φ γ] at hu ⊢
      exact ha.jump F.μ u fun h => hu (h.elim (fun h => Or.inl (Or.inr h)) Or.inr))
    (fun u hu => by
      rw [← fractionalFamily_self (F := F) δ] at hu ⊢
      exact hb.jump F.μ u fun h => hu (h.elim (fun h => Or.inl (Or.inr h)) Or.inr))
  -- the strands of the vertices
  obtain ⟨hθ, hW⟩ := D.cornerHeight_spec
  have hθa : |cornerHeight m a c| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h0 : |(0 : ℝ)| ≤ 3 / 4 := by norm_num
  have hinj := D.first.curve.isSmoothEmbedding.isEmbedding.injective
  have hinj' := D.second.curve.isSmoothEmbedding.isEmbedding.injective
  have hsa : Circle.exp (sa F.μ) = strandParam a₀ δ₀ q n i (cornerHeight m a c) := by
    have e := congrFun ((isClosedEmbedding_mk_curves hA).injective (ha.start.trans rfl :
      SymmetricProductSpace.mk (fun j => shiftedFamily F φ γ j (Circle.exp (sa j))) =
        SymmetricProductSpace.mk fun j => shiftedFamily F φ γ j (D.cornerTuple i j))) F.μ
    simpa [cornerTuple, cornerParam] using e
  have hsb : Circle.exp (sb F.μ) = strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 := by
    have e := congrFun ((isClosedEmbedding_mk_curves hB).injective (hb.start.trans rfl :
      SymmetricProductSpace.mk (fun j => fractionalFamily F δ j (Circle.exp (sb j))) =
        SymmetricProductSpace.mk fun j => fractionalFamily F δ j
          (spiralCorner F.μ a₀ δ₀ q (n + q * m) k j))) F.μ
    simpa [spiralCorner] using e
  have hlev : twistLevel q n m a ε (b + c) (i + m * q) (cornerHeight m a c) =
      b + turnLevel q n ε i (cornerHeight m a c) := by
    rw [twistLevel, hW, turnLevel_add_mul hq]
    push_cast
    ring
  have heb : Circle.exp (eb F.μ) =
      strandParam a₀ δ₀ q (n + q * m) (i + m * q) (cornerHeight m a c) := by
    refine hinj' ?_
    have e := hxa F.μ
    rw [shiftedFamily_self, fractionalFamily_self] at e
    rw [← e, hsa, D.first.apply_strandParam i hθa, D.second.apply_strandParam _ hθa, hlev]
  have hea := hva F.μ
  rw [shiftedFamily_self, F.core_exp] at hea
  obtain ⟨j, hj⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
    D.first.injective h0).1 ⟨_, hea⟩
  have hej : Circle.exp (ea F.μ) = strandParam a₀ δ₀ q n j 0 :=
    hinj (hea.trans (by rw [hj, D.first.apply_strandParam j h0]))
  have hec := hyb F.μ
  rw [fractionalFamily_self, F.core_exp] at hec
  obtain ⟨j', hj'⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
    D.second.injective h0).1 ⟨_, hec⟩
  have hsj : Circle.exp (sb F.μ) = strandParam a₀ δ₀ q (n + q * m) j' 0 :=
    hinj' (hec.trans (by rw [hj', D.second.apply_strandParam j' h0]))
  obtain ⟨W, l, eW, yW, fW⟩ := D.first.exists_strand_window (by linarith [hθ.1])
    (by linarith [hθ.2]) hsa
  obtain ⟨W', l', eW', yW', fW'⟩ := D.second.exists_strand_window (by linarith [hθ.1])
    (by linarith [hθ.2]) heb
  obtain ⟨V, k₁, eV, yV, fV⟩ := D.first.exists_strand_window (by norm_num) (by norm_num) hej
  obtain ⟨V', k₂, eV', yV', fV'⟩ := D.second.exists_strand_window (by norm_num) (by norm_num) hsj
  obtain ⟨V'', k₃, eV'', yV'', -⟩ := D.second.exists_strand_window (by norm_num) (by norm_num) hsb
  have eVV : V'' = V' := by
    have h : ((V'' : ℝ) - V') * (2 * π) = 0 := by linarith
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right Real.two_pi_pos.ne')
  rw [eVV] at eV''
  rw [hγ.apply_strand D.first h0 eV yV hM, hγ.apply_strand D.first hθa eW yW hM,
    hδ.apply_strand D.second hθa eW' yW' hM, hδ.apply_strand D.second h0 eV' yV' hM, hlev,
    ← hj, ← hj'] at hlift
  rw [crossCount, crossCount, fW, fV, fW', fV'] at hpass
  have hl : k₂ - k₁ = l' - l := by
    have h1 : ((k₂ - k₁ - (l' - l) : ℤ) : ℝ) * (2 * π) = 0 := by push_cast; linarith
    have h2 : ((k₂ - k₁ - (l' - l) : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.1 h1).resolve_right Real.two_pi_pos.ne'
    have : k₂ - k₁ - (l' - l) = 0 := by exact_mod_cast h2
    omega
  have hVW : V' - V = W' - W := by omega
  obtain ⟨r, hr⟩ : (q : ℤ) ∣ W' - W := D.first.strands.coprime.dvd_of_dvd_mul_left
    ⟨m + l - l' - m * W', by linear_combination eW - eW'⟩
  have hjj : j' = j + (m * (V - W + 1)) * q := by
    linear_combination eV' - eV + eW - eW' + (n + q * m) * hVW + (q : ℤ) * hl
  refine ⟨f, W, V, hconst, fun x h₁ h₂ h₃ => (hmult x (fun h => (mem_iUnion.1 h).elim h₁)
    (fun h => (mem_iUnion.1 h).elim h₂) (fun h => (mem_iUnion.1 h).elim h₃) _).2 rfl,
    ⟨l, by linear_combination eW⟩,
    ⟨k₃ - k₂ + m * (V - W + 1) + k₁, by linear_combination eV'' - eV' + hjj + eV⟩, ?_,
    ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩, ?_⟩
  · have ek : strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp (ea F.μ) := by
      rw [hej, show ((k : ℕ) : ℤ) = j + (m * (V - W + 1) + k₃ - k₂) * q by
        linear_combination eV'' - eV' + hjj, D.first.strandParam_add_mul]
    rw [ek, ← ha.finish]
    exact SymmetricProductSpace.mem_points_mk.2 ⟨F.μ, by rw [shiftedFamily_self]⟩
  · have h := ha.jump F.μ θ (by rwa [shiftedFamily_self])
    rwa [shiftedFamily_self, show sa F.μ = (a₀ + W * (2 * π) - δ₀ * cornerHeight m a c) / q by
        rw [← yW, mul_div_cancel_left₀ _ hq'],
      show ea F.μ = (a₀ + V * (2 * π)) / q by
        rw [show a₀ + V * (2 * π) = q * ea F.μ by linarith, mul_div_cancel_left₀ _ hq']] at h
  · have h := hb.jump F.μ θ (by rwa [fractionalFamily_self])
    have hV' : V' = V + q * r := by omega
    have hW' : W' = W + q * r := by omega
    rw [hV'] at yV'
    rw [hW'] at yW'
    push_cast at yV' yW'
    rwa [fractionalFamily_self, show sb F.μ = (a₀ + V * (2 * π)) / q + r * (2 * π) by
        field_simp; linarith,
      show eb F.μ = (a₀ + W * (2 * π) - δ₀ * cornerHeight m a c) / q + r * (2 * π) by
        field_simp; linarith, Bubble.crossCount_add_two_pi_both] at h
  -- the passage of the meridian beside the radius of the longitude
  have hband : ∀ {x : ℝ}, |x| ≤ 1 / 4 → x ≠ 0 →
      F.band F.μ (F.s₀, x) ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core := fun {x} hx hne h => by
    have := D.segment_notMem hx
    simp only [mem_union, not_or] at this
    rcases h with (h | h) | h
    exacts [this.1.2 h, this.2 h,
      band_radius_notMem_core hne (hx.trans_lt (by norm_num)) h]
  have hjump := hc.jump F.μ F.s₀ (by
    rw [F.core_exp]
    intro h
    have := D.segment_notMem (x := 0) (by norm_num)
    simp only [mem_union, not_or] at this
    exact h.elim this.1.2 this.2)
  have hcl : ∀ {A : Fin (t + 1) → Circle → S}, IsCurveFamily A → IsClosed (circleSet A) :=
    fun hA => isClosed_iUnion_of_finite fun i => (isCompact_range (hA.continuous i)).isClosed
  have key := (F.isBand F.μ).sub_eq_of_segment (F.isPositiveAt_band F.μ)
    (((hcl hA).union (hcl hB)).union (hcl hC)) hconst hC (k := F.μ) (φ := F.s₀)
    (w := fun _ => (0 : ℝ)) (differentiableAt_const _)
    (Eventually.of_forall fun s => F.core_exp F.μ s) hjump
    (C' := circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
      ⋃ (i : Fin (t + 1)) (_ : i ≠ F.μ), range (F.core i))
    (((hcl hA).union (hcl hB)).union (isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun _ => (isCompact_range (hC.continuous i)).isClosed))
    (fun x hx => by
      rcases hx with (h | h) | h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        by_cases hi' : i = F.μ
        · exact Or.inl (hi' ▸ hi)
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, hi', hi⟩)))
    (fun h => by
      have := D.segment_notMem (x := 0) (by norm_num)
      simp only [mem_union, not_or] at this
      rcases h with (h | h) | h
      · exact this.1.2 h
      · exact this.2 h
      · obtain ⟨i, hi, u, hu⟩ := mem_iUnion₂.1 h
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [F.core_exp] at hu
        exact hi (F.band_disjoint i F.μ _ _ (by simp) (by simp) hu))
    (r₁ := -(1 / 4)) (r₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun x hx hne => hband (abs_le.2 hx) hne
  rw [key, crossCount]
  -- the levels of the two ends
  have hε := D.width_pos
  have hsj₀ : sc F.μ = b + slotLevel q ε j := by rw [hj, turnLevel_of_le (by norm_num)]
  have hsj' : ec F.μ = b + c + slotLevel q ε j + ((m * (V - W + 1) : ℤ) : ℝ) * (2 * π) -
      π * (2 * a + 1) := by
    rw [hj', twistLevel_middle ⟨by norm_num, by norm_num⟩, hjj, slotLevel_add_mul hq]
    ring
  have h1 : (0 : ℝ) ≤ ε * (j % q : ℤ) := mul_nonneg hε.le (by
    exact_mod_cast Int.emod_nonneg j (by exact_mod_cast hq.ne'))
  have h2 : ε * (j % q : ℤ) ≤ ε * q := mul_le_mul_of_nonneg_left (by
    exact_mod_cast (Int.emod_lt_of_pos j (by exact_mod_cast hq)).le) hε.le
  have hlo := D.radius_lt
  have hhi := D.lt_half
  have hπ := Real.two_pi_pos
  have hf₁ : ⌊(sc F.μ - F.s₀) / (2 * π)⌋ = j / (q : ℤ) := by
    rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ, hsj₀, slotLevel]
    constructor <;> linarith [D.neg, Real.pi_pos]
  have hf₂ : ⌊(ec F.μ - F.s₀) / (2 * π)⌋ = j / (q : ℤ) + m * (V - W + 1) - a - 1 := by
    rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ, hsj', slotLevel]
    push_cast
    constructor <;> linarith [D.neg, Real.pi_pos]
  rw [hf₁, hf₂]
  ring

/-- **The discs from a third corner are flat** at the meridian and keep its point there. -/
theorem hasFlatDiscs_thirdCorner (k : Fin q) :
    HasFlatDiscs F (shiftedFamily F φ γ) F.core (D.thirdCorner k) := by
  intro z ψ g hg
  have hA := D.isCurveFamily_first
  have hC := F.isCurveFamily_core
  obtain ⟨f, sa, ea, sb, eb, hconst, hmult, ha, hb, hsum⟩ := exists_disc_edges hA hC ψ
  have hx := eq_of_mk_eq (fun i j u v e => (D.first_core_cases e).1)
    (s := fun k => Circle.exp (sa k)) (e := fun k => Circle.exp (eb k))
    (ha.start.trans hb.finish.symm)
  have hy := eq_of_mk_eq (fun i j u v e => (D.first_core_cases e).1)
    (s := fun k => Circle.exp (ea k)) (e := fun k => Circle.exp (sb k))
    (ha.finish.trans hb.start.symm)
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  obtain ⟨R, Hγ, -, -, hγ, -, hlγ, -, hlβ⟩ := D.exists_family_lifts hη hι hM
  have hlift : Hγ (ea F.μ) - Hγ (sa F.μ) + (M F.μ (eb F.μ, 0) - M F.μ (sb F.μ, 0)) = 0 := by
    have h := hsum F.map _ _ hlγ hlβ
    rw [← Finset.sum_add_distrib, Fintype.sum_eq_single F.μ fun j hj => ?_] at h
    · simpa only [update_self] using h
    have key : ∀ {r r' : ℝ}, shiftedFamily F φ γ j (Circle.exp r) =
        F.core j (Circle.exp r') → M j (r, shiftHeight φ r) = M j (r', 0) := fun {r r'} e => by
      rw [shiftedFamily_exp φ γ hj, F.core_exp] at e
      exact hM.congr hj (((shiftHeight_spec φ).2.2 r).trans_lt (by norm_num)) (by simp) e
    simp only [update_of_ne hj, key (hx j), key (hy j)]
    ring
  obtain ⟨-, s₁, -, s₃⟩ := subset_families (F := F) (φ := φ) (γ := γ) (δ := δ)
  have hcl : IsClosed (circleSet (shiftedFamily F φ γ) ∪ circleSet F.core) :=
    (D.isClosed_member 1).union (D.isClosed_member 3)
  have hpass := D.circle_passages_eq_zero (const_of_subset (union_subset s₁ s₃) hconst)
    (C := circleSet (shiftedFamily F φ γ) ∪ circleSet F.core)
    (union_subset_union_left _ subset_union_left) hconst
    (sγ := sa F.μ) (eγ := ea F.μ) (sδ := 0) (eδ := 0)
    (fun u hu => by
      rw [← shiftedFamily_self (F := F) φ γ] at hu ⊢
      exact ha.jump F.μ u fun h => hu (Or.inr h))
    (fun u hu => by
      rw [crossCount_self]
      exact hasJump_zero hcl hconst fun h => hu (h.imp_left Or.inr))
  rw [mul_zero, crossCount_self, add_zero] at hpass
  -- both ends on the core of the meridian
  have h0 : |(0 : ℝ)| ≤ 3 / 4 := by norm_num
  have hend : ∀ {s r : ℝ}, γ (Circle.exp s) = F.core F.μ (Circle.exp r) →
      ∃ W l : ℤ, (q : ℝ) * s = a₀ + W * (2 * π) - δ₀ * 0 ∧
        ⌊((q : ℝ) * s - (a₀ + δ₀ * (3 / 5))) / (2 * π)⌋ = W - 1 := by
    intro s r h
    rw [F.core_exp] at h
    obtain ⟨j, hj⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
      D.first.injective h0).1 ⟨_, h⟩
    obtain ⟨W, l, -, ey, fe⟩ := D.first.exists_strand_window (θ := 0) (by norm_num) (by norm_num)
      (D.first.curve.isSmoothEmbedding.isEmbedding.injective
        (h.trans (by rw [hj, D.first.apply_strandParam j h0])))
    exact ⟨W, l, ey, fe⟩
  obtain ⟨W, -, eW, fW⟩ := hend (by simpa only [shiftedFamily_self] using hx F.μ)
  obtain ⟨V, -, eV, fV⟩ := hend (by simpa only [shiftedFamily_self] using hy F.μ)
  rw [crossCount, fW, fV] at hpass
  obtain rfl : V = W := by omega
  have e₁ : sa F.μ = ea F.μ :=
    mul_left_cancel₀ (by exact_mod_cast D.first.strands.pos.ne' : (q : ℝ) ≠ 0) (eW.trans eV.symm)
  refine ⟨fun θ hθ => ?_, _, ⟨Circle.exp (sa F.μ), rfl⟩, ?_, ?_⟩
  · have h := ha.jump F.μ θ fun h => (mem_iUnion.1 h).elim fun j hj => hθ j hj
    rw [e₁, crossCount_self] at h
    refine hasJump_congr_offCurves hA hC hθ (fun w hw => ?_) h
    exact (hmult w (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h)) _).1 ((hg w hw _).2 rfl)
  · rw [← ha.start]
    exact SymmetricProductSpace.mem_points_mk.2 ⟨F.μ, rfl⟩
  · rw [← ha.finish, e₁]
    exact SymmetricProductSpace.mem_points_mk.2 ⟨F.μ, rfl⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
