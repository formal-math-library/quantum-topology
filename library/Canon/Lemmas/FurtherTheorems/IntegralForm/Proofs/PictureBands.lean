/-
The bands of a 3-manifold with a tangle continued by flat pictures.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughLinks
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackBox

/-!
# Bands of a continued tangle

A 3-manifold with a tangle is continued by the cylinder over its surface with flat pictures of the
strands of the banded points.  The bands of the tangle and those of the pictures join to bands of
the new 3-manifold.  Read from the surface these end in products of unit speed, their middle lines
are those of the parts, and a field along the bands of the parts and across the seam is one along
the new bands.

## Main results

* `FurtherTheorems.IntegralForm.exists_pictureBands`
-/

noncomputable section

open BordismB Function Set Module
open Canon.Skein.BoxAlgebra (IsFieldAlong)
open Canon.Skein.LineKink (Space)
open GilmerMasbaum
open WRT (BandedPoints PointFilling)
open _root_.Skein (IsRelLinkParam endGerm productEnd seamStrip coreLines bandSet arcSet)
open _root_.Skein.KRel (coreDom)
open scoped Manifold ContDiff

namespace FurtherTheorems.IntegralForm

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- **The bands of a continued tangle.** -/
theorem exists_pictureBands {θ : Fin P.count → ℝ → ℝ} (hθ : ∀ i, IsPictureLevels (θ i) 1)
    (G : PointFilling P) {X : ExtendedBordismB G.1.1 S}
    {j₁ : G.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier}
    (hj : G.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      X j₁ j₂)
    {n₁ m₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → G.2.1.toBordismB.carrier}
    {a₁ : Fin m₁ → ℝ × ℝ → G.2.1.toBordismB.carrier}
    (hp₁ : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun l t => G.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l t)) b₁ a₁)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hprod₁ : ∀ j e l, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (0, t) =
        G.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l t)) →
      ∀ s ∈ Icc (0 : ℝ) δ₁, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (s, t) = productEnd G.2.1.toBordismB.outCollar (P.cable l) 1 (s, t))
    {N M : Fin P.count → ℕ} {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ}
    {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ} {S₀ : Fin P.count → Set (ℝ × ℝ)}
    (h : ∀ i, IsFlatPicture (P.colour i) (P.colour i) (S₀ i) (b i) (a i)) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → X.toBordismB.carrier)
      (r : Fin m → ℝ × ℝ → X.toBordismB.carrier),
      IsRelLinkParam (𝓡∂ (2 + 1)) univ
        (fun l t => X.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l (-t))) c r ∧
      bandSet c ∪ arcSet r = j₁ '' (bandSet b₁ ∪ arcSet a₁) ∪
        j₂ '' ⋃ i, pictureChart P (θ i) i '' (bandSet (b i) ∪ arcSet (a i)) ∧
      coreLines c r = j₁ '' coreLines b₁ a₁ ∪ j₂ '' ⋃ i, pictureChart P (θ i) i '' S₀ i ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ j e l, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (r j) e (0, t) =
          X.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l (-t))) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (r j) e (s, t) =
          productEnd X.toBordismB.outCollar (fun t => P.cable l (-t)) 1 (s, t)) ∧
      ∀ Z : X.toBordismB.carrier → Space,
        (∀ y, ∀ σ ∈ interior (coreDom y),
          IsFieldAlong (𝓡∂ (2 + 1)) (fun q => j₁ (Sum.elim b₁ a₁ y q)) σ Z) →
        (∀ l, IsFieldAlong (𝓡∂ (2 + 1)) (seamStrip
          (bicollar G.2.1.toBordismB (cylinder S.surface) j₁ j₂) (P.cable l) 1) 0 Z) →
        (∀ i y, ∀ σ ∈ interior (coreDom y), IsFieldAlong (𝓡∂ (2 + 1))
          (fun q => j₂ (pictureChart P (θ i) i (Sum.elim (b i) (a i) y q))) σ Z) →
        ∀ y, ∀ σ ∈ interior (coreDom y), IsFieldAlong (𝓡∂ (2 + 1)) (Sum.elim c r y) σ Z := by
  have hg := hj.1
  have := G.1.2
  -- the bands of the cylinder
  obtain ⟨n₂, m₂, b₂, a₂, hp₂, hset₂, hcore₂, hb₂, ha₂, -, δ₂, hδ₂, hpr₂⟩ :=
    exists_cylinderBands (P := P) hθ P.colour P.colour h (b₀ := fun j : Fin 0 => j.elim0)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun j => j.elim0) fun i => disjoint_left.2 fun x ⟨j, _⟩ => j.elim0
  have hb0 : bandSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
  rw [hb0, empty_union] at hset₂
  rw [show (range fun p : Fin 0 × ℝ => (p.1.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)
    (p.2, 0)) = ∅ from range_eq_empty _, empty_union] at hcore₂
  -- the bands of the gluing
  have hp₁' : IsRelLinkParam (𝓡∂ (2 + 1)) univ (Fin.append
      (fun j : Fin 0 => (j.elim0 : ℝ → G.2.1.toBordismB.carrier))
      fun l t => G.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l t)) b₁ a₁ :=
    hp₁.congr_framedPoints (fun l => ⟨Fin.natAdd 0 l, fun t _ => by rw [Fin.append_right]⟩)
      fun l => Fin.addCases (fun j => j.elim0) (fun l => ⟨l, fun t _ => by rw [Fin.append_right]⟩) l
  obtain ⟨n, m, c, r, hp, hset, hcore, hends, hfield⟩ := hg.exists_runsAlong_union
    P.contMDiffOn_cable (fun _ _ _ ht _ ht' => BandedPoints.cable_eq_cable ht ht')
    (F₁ := fun j : Fin 0 => j.elim0) (fun j => j.elim0)
    (F₂ := fun l t => (cylinder S.surface).outCollar (Manifold.halfLineMk 0, P.cable l t))
    (fun l t _ ⟨q, _, he⟩ => disjoint_left.1 (cylinder S.surface).disjoint_range ⟨q, he⟩
      (mem_range_self _)) hp₁' hp₂ one_pos (lt_min hδ₁ hδ₂)
    (fun j e l hl s hs => hprod₁ j e l hl s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
    (fun j e l hl s hs => (hpr₂ j e s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).2 l hl)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  obtain ⟨ε, hε, hout⟩ := hg.exists_outCollar
  have hout0 : ∀ y, j₂ ((cylinder S.surface).outCollar (Manifold.halfLineMk 0, y)) =
      X.toBordismB.outCollar (Manifold.halfLineMk 0, y) := fun y =>
    hout _ (by simpa [Manifold.halfLineMk] using hε)
  have hq : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun l t => X.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l t)) c r := by
    refine hp.congr_framedPoints (fun i => ?_) fun l => ⟨Fin.natAdd 0 l, fun t _ => ?_⟩
    · refine Fin.addCases (fun j => j.elim0) (fun l => ⟨l, fun t _ => ?_⟩) i
      rw [Fin.append_right, hout0]
    · rw [Fin.append_right, hout0]
  -- the ends
  choose ν hν hν' using hends
  have hend : ∀ j e, ∃ l, ∀ s ∈ Icc (0 : ℝ) (min (min δ₂ 1) (ε / 2)), ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (r j) e (ν j e * s, t) =
        X.toBordismB.outCollar (Manifold.halfLineMk s, P.cable l t) := by
    intro j e
    rcases hν' j e with ⟨-, -, i, -⟩ | ⟨j', e', l, hl, hs'⟩
    · exact i.elim0
    refine ⟨l, fun s hs t ht => ?_⟩
    have h1 : s ≤ min δ₂ 1 := hs.2.trans (min_le_left _ _)
    have h2 : s ≤ ε / 2 := hs.2.trans (min_le_right _ _)
    refine (hs' s ⟨hs.1, h1.trans (min_le_right _ _)⟩ t ht).trans ((congrArg j₂
      ((hpr₂ j' e' s ⟨hs.1, h1.trans (min_le_left _ _)⟩).1 l hl t ht)).trans
        ((hout _ ?_).trans (by rw [one_mul]; rfl)))
    show Manifold.halfLineCoord (Manifold.halfLineMk (1 * s)) < ε
    rw [one_mul, Manifold.halfLineCoord_mk_of_nonneg hs.1]
    linarith
  obtain ⟨φ, δ, hδ, hφ, hφ', hφI, hq', hqs, hqe⟩ := hq.exists_endSpeeds hν
  refine ⟨n, m, c, fun j q => r j (φ j (1 - q.1), q.2), hq'.comp_neg, ?_, ?_, ?_, ?_⟩
  · rw [Skein.arcSet_reverse fun j q => r j (φ j q.1, q.2), hqs, hset]
    exact congrArg (fun A => j₁ '' (bandSet b₁ ∪ arcSet a₁) ∪ j₂ '' A) hset₂
  · have hI : ∀ j, (fun s => r j (φ j (1 - s), 0)) '' Icc 0 1 = (fun s => r j (s, 0)) '' Icc 0 1 :=
      fun j => by
        rw [← image_image (fun s => r j (s, 0)) (fun s => φ j (1 - s)),
          ← image_image (φ j) (fun s => 1 - s), image_const_sub_Icc, sub_zero, sub_self, hφI]
    have e1 : coreLines c (fun j q => r j (φ j (1 - q.1), q.2)) = coreLines c r := by
      rw [coreLines, coreLines, iUnion_sum, iUnion_sum]
      exact congrArg₂ _ rfl (iUnion_congr hI)
    rw [e1]
    refine (Skein.iUnion_middle_coreDom c r).trans (hcore.trans ?_)
    rw [coreLines, Skein.iUnion_middle_coreDom b₁ a₁]
    exact congrArg (fun A => _ ∪ j₂ '' A) hcore₂
  · have hδ' : 0 < min δ (min (min δ₂ 1) (ε / 2)) :=
      lt_min hδ (lt_min (lt_min hδ₂ one_pos) (half_pos hε))
    have hr : ∀ j e s t, endGerm (fun q => r j (φ j (1 - q.1), q.2)) e (s, t) =
        endGerm (fun q => r j (φ j q.1, q.2)) (!e) (s, -t) := fun j e s t => by
      cases e <;> simp [endGerm]
    refine ⟨_, hδ', fun j e l hl s hs t ht => ?_⟩
    obtain ⟨l', hl'⟩ := hend j (!e)
    have key : ∀ s ∈ Icc (0 : ℝ) (min δ (min (min δ₂ 1) (ε / 2))), ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (fun q => r j (φ j (1 - q.1), q.2)) e (s, t) =
          X.toBordismB.outCollar (Manifold.halfLineMk s, P.cable l' (-t)) := fun s hs t ht => by
      rw [hr, (hqe j (!e) s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).2,
        hl' s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ _ (hneg t ht)]
    obtain rfl : l' = l := (BandedPoints.cable_eq_cable (hneg 0 h0) (hneg 0 h0)
      (Prod.ext_iff.1 (X.toBordismB.injective_outCollar
        ((key 0 ⟨le_rfl, hδ'.le⟩ 0 h0).symm.trans (hl 0 h0)))).2).1
    rw [key s hs t ht, productEnd, one_mul]
  · intro Z h1 h2 h3
    have g1 : ∀ j σ, IsFieldAlong (𝓡∂ (2 + 1)) (fun q => j₂ (b₂ j q)) σ Z := fun j σ => by
      rcases hb₂ j with ⟨j₀, -⟩ | ⟨i, j₀, hj₀⟩
      · exact j₀.elim0
      · refine (h3 i (.inl j₀) σ (by simp [coreDom])).of_germ ?_
        filter_upwards [strip_mem_nhds σ] with q hq
        exact congrArg j₂ (hj₀ q.1 q.2 hq)
    have g2 : ∀ j, ∀ σ ∈ Ioo (0 : ℝ) 1,
        IsFieldAlong (𝓡∂ (2 + 1)) (fun q => j₂ (a₂ j q)) σ Z := fun j σ hσ => by
      obtain ⟨i, j₀, hj₀⟩ := ha₂ j
      refine (h3 i (.inr j₀) σ (by simpa [coreDom] using hσ)).of_germ ?_
      filter_upwards [prod_mem_nhds (Icc_mem_nhds hσ.1 hσ.2)
        (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))] with q hq
      exact congrArg j₂ (hj₀ q hq)
    obtain ⟨f1, f2⟩ := hfield (I' := 𝓡∂ (2 + 1)) id Z
      (fun j σ => h1 (.inl j) σ (by simp [coreDom]))
      (fun j σ hσ => h1 (.inr j) σ (by simpa [coreDom] using hσ)) g1 g2 h2
    rintro (j | j) σ hσ
    · exact f1 j σ
    · have hσ' : σ ∈ Ioo (0 : ℝ) 1 := by simpa [coreDom] using hσ
      have h01 : ∀ s ∈ Icc (0 : ℝ) 1, φ j s ∈ Icc (0 : ℝ) 1 := fun s hs =>
        hφI j ▸ mem_image_of_mem _ hs
      have hm : StrictMono (φ j) := strictMono_of_deriv_pos (hφ' j)
      refine (f2 j (φ j (1 - σ)) ⟨(h01 0 (by norm_num)).1.trans_lt (hm (by linarith [hσ'.2])),
        (hm (show 1 - σ < 1 by linarith [hσ'.1])).trans_le (h01 1 (by norm_num)).2⟩).comp_reparam
        (φ := fun s => φ j (1 - s)) ((hφ j).comp (contDiff_const.sub contDiff_id)) ?_
          fun _ _ => rfl
      rw [deriv_comp_const_sub]
      exact neg_ne_zero.2 (hφ' j _).ne'

end FurtherTheorems.IntegralForm

end
