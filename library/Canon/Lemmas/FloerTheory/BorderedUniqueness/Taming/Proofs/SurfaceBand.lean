/-
Bands about circles of closed surfaces and what lies outside them.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.CircleBands
import Canon.Lemmas.Surface.CircleGraph
import Canon.Lemmas.Surface.CircleReparam
import Canon.Lemmas.Surface.MarkedNormalForm
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.Topology.FinitePieces

/-!
# Bands in closed surfaces

A circle embedded in a closed surface is the core of a band, and outside a band whose core does
not separate lies a surface of genus one less with two boundary circles.  Two discs on these
circles close it.

Route: straighten the circle on a Riemann surface of the same genus and take the band of a smooth
parametrisation; outside the open band the surface has a type by
its two collars, and the Euler characteristic gives the genus.

## Main results

* `FloerTheory.BorderedUniqueness.exists_band_of_isEmbedding`: the band.
* `FloerTheory.BorderedUniqueness.isOfType_compl_band`: its outside.
* `FloerTheory.BorderedUniqueness.isOfType_two_caps`: the surface closed by two discs.
-/

open Set Metric Topology Function AlgebraicTopology Surface
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type} [TopologicalSpace S] {g : ℕ}

/-- A space of closed type is a copy of the standard surface. -/
theorem nonempty_homeomorph_standard (hS : IsOfType S g 0 0) :
    Nonempty (S ≃ₜ standard g) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  exact ⟨e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))⟩

/-- **A band about a circle.** An embedded circle of a closed surface is the middle circle of a
band. -/
theorem exists_band_of_isEmbedding (hS : IsOfType S g 0 0) {γ : Circle → S}
    (hγ : IsEmbedding γ) :
    ∃ β : Circle × ℝ → S, IsOpenEmbedding β ∧ ∀ u, β (u, 0) = γ u := by
  obtain ⟨e⟩ := nonempty_homeomorph_standard hS
  obtain ⟨θ⟩ := FloerAnalysis.Diag.Hyperelliptic.exists_homeomorph_standard g
  let Y : Type := FloerAnalysis.Diag.Hyperelliptic.Curve g
  have : IsManifold 𝓘(ℝ, ℂ) ∞ Y := RiemannSurface.isManifold_real
  let Ψ : Y ≃ₜ S := θ.symm.trans e.symm
  obtain ⟨T, -, -, -, hline⟩ := Surface.exists_isotopy_straight (X := Y)
    (a := fun _ : Unit => Ψ.symm ∘ γ) (fun _ => Ψ.symm.isEmbedding.comp hγ) finite_empty
    (fun i k hik => absurd (Subsingleton.elim i k) hik) (fun y => chartAt ℂ y)
    fun p hp => hp.elim
  have ha : IsEmbedding (T 1 ∘ Ψ.symm ∘ γ) := (T 1).isEmbedding.comp (Ψ.symm.isEmbedding.comp hγ)
  obtain ⟨b, hb, hbr, -⟩ := Surface.exists_isSmoothEmbedding_range_eq ha fun z => by
    obtain ⟨φ, hφ, hev⟩ := hline _ (mem_iUnion.2 ⟨(), mem_range_self z⟩) (notMem_empty _)
    exact ⟨φ, hφ, (ha.continuous.continuousAt.eventually hev).mono fun w hw =>
      hw.1 (mem_image_of_mem _ (mem_iUnion.2 ⟨(), mem_range_self w⟩))⟩
  obtain ⟨d, hd, -, hd0⟩ := Surface.exists_bands (c := fun _ : Unit => b) (fun _ => hb)
    Subsingleton.pairwise
  let Θ : Y ≃ₜ S := (T 1).symm.trans Ψ
  obtain ⟨β, hβ, hr⟩ : ∃ β : Circle × ℝ → S, IsOpenEmbedding β ∧
      range (fun u => β (u, 0)) = range γ := by
    refine ⟨Θ ∘ d (), Θ.isOpenEmbedding.comp (hd ()), ?_⟩
    rw [show (fun u => (Θ ∘ d ()) (u, 0)) = Θ ∘ b from funext fun u => congrArg Θ (hd0 () u),
      range_comp, hbr, ← range_comp]
    congr 1
    funext u
    simp [Θ]
  -- turned so that it starts on the given parametrisation
  have hcore' : IsEmbedding fun u : Circle => β (u, 0) :=
    hβ.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let ρ : Circle ≃ₜ Circle :=
    hγ.toHomeomorph.trans ((Homeomorph.setCongr hr.symm).trans hcore'.toHomeomorph.symm)
  refine ⟨fun p => β (ρ p.1, p.2),
    hβ.comp (ρ.isOpenEmbedding.prodMap IsOpenEmbedding.id), fun u => ?_⟩
  exact congrArg Subtype.val
    (hcore'.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hr.symm (hγ.toHomeomorph u)))

/-- Outside a band of the standard surface whose core does not separate lies a surface of genus
one less with two boundary circles. -/
theorem isOfType_compl_band_standard {β : Circle × ℝ → standard g} (hβ : IsOpenEmbedding β)
    (hconn : IsConnected (range fun u : Circle => β (u, 0))ᶜ) :
    ∃ k, k + 1 = g ∧ IsOfType ↥(β '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ k 2 0 := by
  classical
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  set Q : Set (standard g) := (β '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ
  have hQA : ∀ p : Circle × ℝ, β p ∈ Q ↔ 1 ≤ |p.2| := fun p => by
    simp [Q, hβ.injective.mem_set_image, ← not_lt, abs_lt]
  have hband : ∀ K : Set ℝ, IsCompact K → IsClosed (β '' (univ ×ˢ K)) := fun K hK =>
    ((isCompact_univ.prod hK).image hβ.continuous).isClosed
  have hQc : IsCompact Q :=
    ((hβ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl).isCompact
  -- connected: the two halves of the band are pushed to the heights beyond one
  let f : ℝ → ℝ := fun t => if t ≤ 0 then min t (-1) else max t 1
  have hfQ : ∀ t, 1 ≤ |f t| := fun t => by
    simp only [f]
    split_ifs
    · exact le_abs.2 (Or.inr (by linarith [min_le_right t (-1 : ℝ)]))
    · exact le_abs.2 (Or.inl (le_max_right _ _))
  have hfix : ∀ t, 1 ≤ |t| → f t = t := fun t ht => by
    simp only [f]
    rcases le_abs.1 ht with h | h
    · rw [if_neg (by linarith), max_eq_left h]
    · rw [if_pos (by linarith), min_eq_left (by linarith)]
  let r : standard g → standard g := extend β (fun p => β (p.1, f p.2)) id
  have hr : ∀ p, r (β p) = β (p.1, f p.2) := hβ.injective.extend_apply _ _
  have hrid : ∀ x ∉ β '' (univ ×ˢ Icc (-1 : ℝ) 1), r x = x := fun x hx => by
    by_cases h : x ∈ range β
    · obtain ⟨p, rfl⟩ := h
      rw [hr, hfix]
      exact (not_le.1 fun h => hx ⟨p, ⟨mem_univ _, abs_le.1 h⟩, rfl⟩).le
    · exact extend_apply' _ _ _ h
  have hrQ : ∀ x, r x ∈ Q := fun x => by
    by_cases h : x ∈ range β
    · obtain ⟨p, rfl⟩ := h
      rw [hr, hQA]
      exact hfQ _
    · rw [show r x = x from extend_apply' _ _ _ h]
      exact fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
  have hQconn : IsConnected Q := by
    have hc : ContinuousOn r (range fun u : Circle => β (u, 0))ᶜ := fun x hx => by
      refine ContinuousAt.continuousWithinAt ?_
      by_cases h : x ∈ β '' (univ ×ˢ Icc (-1 : ℝ) 1)
      · obtain ⟨⟨u, t⟩, -, rfl⟩ := h
        refine hβ.continuousAt_iff.1 ?_
        rw [show r ∘ β = fun p => β (p.1, f p.2) from funext hr]
        have ht : t ≠ 0 := fun h0 => hx ⟨u, by rw [h0]⟩
        have hf : ContinuousAt f t := by
          rcases ht.lt_or_gt with h | h
          · exact (continuous_id.min continuous_const).continuousAt.congr
              (Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun s hs => (if_pos (le_of_lt hs)).symm)
          · exact (continuous_id.max continuous_const).continuousAt.congr
              (Filter.eventuallyEq_of_mem (Ioi_mem_nhds h) fun s hs => (if_neg (not_le.2 hs)).symm)
        have h2 : ContinuousAt (fun p : Circle × ℝ => f p.2) (u, t) :=
          ContinuousAt.comp (f := Prod.snd) (g := f) hf continuousAt_snd
        exact hβ.continuous.continuousAt.comp (continuousAt_fst.prodMk h2)
      · exact continuousAt_id.congr ((Filter.eventually_of_mem
          ((hband _ isCompact_Icc).isOpen_compl.mem_nhds h) hrid).mono fun _ h' => h'.symm)
    have himg : r '' (range fun u : Circle => β (u, 0))ᶜ = Q := by
      refine Subset.antisymm (image_subset_iff.2 fun x _ => hrQ x) fun x hx => ⟨x, ?_, ?_⟩
      · rintro ⟨u, rfl⟩
        exact absurd ((hQA _).1 hx) (by norm_num)
      · by_cases h : x ∈ range β
        · obtain ⟨p, rfl⟩ := h
          rw [hr, hfix _ ((hQA p).1 hx)]
        · exact extend_apply' _ _ _ h
    exact himg ▸ hconn.image r hc
  -- the two collars
  let φ : ℝ → ℝ := OpenPartialHomeomorph.univUnitBall
  have hφe : IsOpenEmbedding φ :=
    OpenPartialHomeomorph.isOpenEmbedding _ OpenPartialHomeomorph.univUnitBall_source
  have hφ : ∀ t, |φ t| < 1 ∧ (0 ≤ φ t ↔ 0 ≤ t) ∧ φ 0 = 0 := fun t => by
    refine ⟨?_, ?_, by simp [φ]⟩
    · simpa [φ] using mem_ball_zero_iff.1
        ((OpenPartialHomeomorph.univUnitBall (E := ℝ)).map_source (mem_univ t))
    · simp only [φ, OpenPartialHomeomorph.univUnitBall_apply, smul_eq_mul]
      exact mul_nonneg_iff_of_pos_left (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  let σ : Bool → ℝ := fun b => bif b then 1 else -1
  have hσ : ∀ b, |σ b| = 1 ∧ σ b ≠ 0 := fun b => by cases b <;> simp [σ]
  let κ : Bool → Circle × ℝ → standard g := fun b p => β (p.1, σ b * (1 + φ p.2))
  have hpos : ∀ t, 0 < 1 + φ t := fun t => by linarith [(abs_lt.1 (hφ t).1).1]
  have hκ : ∀ b, IsOpenEmbedding (κ b) := fun b => by
    show IsOpenEmbedding (β ∘ Prod.map id fun t => σ b * (1 + φ t))
    exact hβ.comp (IsOpenEmbedding.id.prodMap (((Homeomorph.addLeft (1 : ℝ)).trans
      (Homeomorph.mulLeft₀ (σ b) (hσ b).2)).isOpenEmbedding.comp hφe))
  have hκd : Pairwise fun b c => Disjoint (range (κ b)) (range (κ c)) := by
    intro b c hbc
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h := congrArg Prod.snd (hβ.injective hq)
    refine hbc ?_
    cases b <;> cases c <;> simp [σ] at h ⊢ <;> linarith [hpos p.2, hpos q.2]
  have hκmem : ∀ b p, κ b p ∈ Q ↔ 0 ≤ p.2 := fun b p => by
    rw [hQA, abs_mul, (hσ b).1, one_mul, abs_of_pos (hpos _), le_add_iff_nonneg_right,
      (hφ p.2).2.1]
  have hrim : ∀ b z, κ b (z, 0) = β (z, σ b) := fun b z => by simp [κ, (hφ 0).2.2]
  have hor : ∀ y ∈ Q, y ∈ interior Q ∨ ∃ b z, κ b (z, 0) = y := by
    intro y hy
    by_cases h : y ∈ β '' (univ ×ˢ Icc (-1 : ℝ) 1)
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := h
      rcases (abs_eq zero_le_one).1 (le_antisymm (abs_le.2 ht) ((hQA _).1 hy)) with h1 | h1
      · exact Or.inr ⟨true, z, (hrim _ _).trans (by simp [σ]; rw [show t = 1 from h1])⟩
      · exact Or.inr ⟨false, z, (hrim _ _).trans (by simp [σ]; rw [show t = -1 from h1])⟩
    · refine Or.inl (interior_maximal (fun x hx => ?_) (hband _ isCompact_Icc).isOpen_compl h)
      exact fun hb => hx (image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) hb)
  have hY : Canon.HasPlaneCharts (standard g) := fun y => by
    obtain ⟨c, hc⟩ := StandardModel.exists_chart g y
    exact ⟨c.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
      hc, trivial⟩
  obtain ⟨k, n, hkn, hnp⟩ := BordismPresentation.Markings.exists_isOfType_of_collars hY
    (Canon.isOrientableManifold_of_manifoldOrientation (standardOrientation g).toOther)
    hκ hκd hQc hQconn hκmem hor
  -- two circles
  have hn : n = 2 := by
    obtain ⟨D, P, hD, hDd, hDP, -, ⟨e⟩⟩ := id hkn
    have h1 := card_connectedComponents_not_isPlanarAt_of_homeomorph D (P : Set (standard k))
      (StandardModel.exists_chart k) (fun j => (hD j).continuous) (fun j => (hD j).injective)
      hDd P.finite_toSet hDP e
    let eU : {x : Q // ¬ IsPlanarAt x} ≃ₜ ↥(⋃ b : Bool, range fun z => κ b (z, 0)) :=
      { toFun := fun x => ⟨x.1.1, by
          obtain ⟨b, z, hz⟩ := (hnp x.1).1 x.2
          exact mem_iUnion.2 ⟨b, z, hz⟩⟩
        invFun := fun c => ⟨⟨c.1, by
          obtain ⟨b, z, hz⟩ := mem_iUnion.1 c.2
          exact hz ▸ (hκmem b (z, 0)).2 le_rfl⟩, (hnp _).2 (by
          obtain ⟨b, z, hz⟩ := mem_iUnion.1 c.2
          exact ⟨b, z, hz⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hcc : ∀ b, Continuous fun z => κ b (z, 0) := fun b => (hκ b).continuous.comp (by fun_prop)
    rw [FinitePieces.card_connectedComponents_congr eU,
      FinitePieces.card_connectedComponents (fun b => isConnected_range (hcc b))
        (fun b => (isCompact_range (hcc b)).isClosed)
        (fun b c hbc => (hκd hbc).mono (range_subset_iff.2 fun z => mem_range_self _)
          (range_subset_iff.2 fun z => mem_range_self _))] at h1
    simpa using h1.symm
  subst hn
  refine ⟨k, ?_, hkn⟩
  -- the Euler characteristic
  obtain ⟨⟨N, fQ⟩, hχQ⟩ := hkn.eulerCharacteristic_eq_of_compact
  set A : Set (standard g) := β '' (univ ×ˢ Ioo (-2 : ℝ) 2)
  set J : Set ℝ := Ioo (-2 : ℝ) 2 \ Ioo (-1) 1
  let eA : Circle × ↥(Ioo (-2 : ℝ) 2) ≃ₜ ↥A :=
    (((Homeomorph.Set.univ Circle).symm.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod univ _).symm).trans (hβ.isEmbedding.homeomorphImage _)
  let eI : Circle × ↥J ≃ₜ ↥(A ∩ Q) :=
    ((((Homeomorph.Set.univ Circle).symm.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod univ _).symm).trans (hβ.isEmbedding.homeomorphImage _)).trans
        (Homeomorph.setCongr (by
          show _ = β '' _ ∩ (β '' _)ᶜ
          rw [← Set.sdiff_eq, ← image_sdiff hβ.injective]
          congr 1
          ext p
          simp [J, and_assoc]))
  have hJ : ∀ x : ↥J, (x : ℝ) ≤ -1 ∨ 1 ≤ (x : ℝ) := fun x =>
    (le_or_gt (x : ℝ) (-1)).imp id fun h => not_lt.1 fun h' => x.2.2 ⟨h, h'⟩
  obtain ⟨fA, χA⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_convex (convex_Ioo (-2 : ℝ) 2))
  obtain ⟨fJ, -⟩ := IsHomologyFinite.of_cover
    (Subtype.val ⁻¹' Iio (0 : ℝ) : Set ↥J) (Subtype.val ⁻¹' Ioi (0 : ℝ))
    (by
      rw [(isOpen_Iio.preimage continuous_subtype_val).interior_eq,
        (isOpen_Ioi.preimage continuous_subtype_val).interior_eq]
      refine eq_univ_of_forall fun x => ?_
      rcases hJ x with h | h
      · exact Or.inl (show (x : ℝ) < 0 by linarith)
      · exact Or.inr (show 0 < (x : ℝ) by linarith))
    ((isHomologyFinite_of_convex (convex_Ioc (-2 : ℝ) (-1))).of_homeomorph
      (SingularHomology.subspaceHomeomorph (T := J) (W := Ioc (-2 : ℝ) (-1)) _
        (fun t ht => ⟨⟨ht.1, by linarith [ht.2]⟩, fun h => h.1.not_ge ht.2⟩) fun x => by
          show (x : ℝ) < 0 ↔ _
          rcases hJ x with h | h
          · exact iff_of_true (by linarith) ⟨x.2.1.1, h⟩
          · exact iff_of_false (by linarith) fun h' => by linarith [h'.2]).symm)
    ((isHomologyFinite_of_convex (convex_Ico (1 : ℝ) 2)).of_homeomorph
      (SingularHomology.subspaceHomeomorph (T := J) (W := Ico (1 : ℝ) 2) _
        (fun t ht => ⟨⟨by linarith [ht.1], ht.2⟩, fun h => h.2.not_ge ht.1⟩) fun x => by
          show 0 < (x : ℝ) ↔ _
          rcases hJ x with h | h
          · exact iff_of_false (by linarith) fun h' => by linarith [h'.1]
          · exact iff_of_true (by linarith) ⟨h, x.2.1.2⟩).symm)
    (by
      have : IsEmpty ↥((Subtype.val ⁻¹' Iio (0 : ℝ) : Set ↥J) ∩ Subtype.val ⁻¹' Ioi (0 : ℝ)) :=
        ⟨fun x => lt_asymm (show (x.1 : ℝ) < 0 from x.2.1) (show 0 < (x.1 : ℝ) from x.2.2)⟩
      exact isHomologyFinite_of_isEmpty.mono zero_le_one)
  obtain ⟨fI, χI⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero fJ
  have hcov : interior A ∪ interior Q = univ := by
    rw [(hβ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).interior_eq]
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · refine Or.inr (interior_maximal (compl_subset_compl.2
        (image_mono (prod_mono_right Ioo_subset_Icc_self))) (hband _ isCompact_Icc).isOpen_compl
        fun h => hx (image_mono (prod_mono_right (show Icc (-1 : ℝ) 1 ⊆ Ioo (-2) 2 from
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)) h))
  set K := N + 4
  obtain ⟨-, hχ⟩ := IsHomologyFinite.of_cover A Q hcov (N := K)
    ((fA.of_homeomorph eA).mono (by omega)) (fQ.mono (by omega))
    ((fI.of_homeomorph eI).mono (by omega))
  have hS : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  rw [hS.eulerCharacteristic_eq_of_punctured, ← eulerCharacteristic_eq_of_homeomorph eA, χA,
    ← eulerCharacteristic_eq_of_homeomorph eI, χI, hχQ] at hχ
  push_cast at hχ
  omega

/-- **Outside a band.** A closed surface without an open band whose core does not separate it
has genus one less and two boundary circles. -/
theorem isOfType_compl_band (hS : IsOfType S g 0 0) {β : Circle × ℝ → S} (hβ : IsOpenEmbedding β)
    (hconn : IsConnected (range fun u : Circle => β (u, 0))ᶜ) :
    ∃ k, k + 1 = g ∧ IsOfType ↥(β '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ k 2 0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_standard hS
  obtain ⟨k, hk, hQ⟩ := isOfType_compl_band_standard (e.isOpenEmbedding.comp hβ) (by
    rw [show (fun u : Circle => (e ∘ β) (u, 0)) = e ∘ fun u => β (u, 0) from rfl, range_comp e,
      ← image_compl_eq e.bijective]
    exact hconn.image e e.continuous.continuousOn)
  refine ⟨k, hk, hQ.of_homeomorph (e.subtype fun x => ?_).symm⟩
  simp

/-- **Two caps.** A surface with two boundary circles and a disc on each of them make a closed
surface of the same genus. -/
theorem isOfType_two_caps {Y : Type} [TopologicalSpace Y] [T2Space Y] {Q : Set Y} {k : ℕ}
    (hQ : IsOfType ↥Q k 2 0) (d : Fin 2 → C(closedBall (0 : ℂ) 1, Y))
    (hdi : ∀ i, Injective (d i)) (hdd : Pairwise fun i j => Disjoint (range (d i)) (range (d j)))
    (hdQ : ∀ i z, d i z ∈ Q ↔ ‖(z : ℂ)‖ = 1)
    (hnp : ∀ i z (h : d i z ∈ Q), ¬ IsPlanarAt (⟨d i z, h⟩ : Q)) :
    IsOfType ↥(Q ∪ ⋃ i, range (d i)) k 0 0 := by
  classical
  have := hQ.compactSpace
  have hb : ∀ i (u : Circle), d i (Circle.toClosedBall u) ∈ Q := fun i u =>
    (hdQ i _).2 (Circle.norm_coe u)
  let γ : Fin 2 → Circle → Q := fun i u => ⟨d i (Circle.toClosedBall u), hb i u⟩
  have hγc : ∀ i, Continuous (γ i) := fun i => ((d i).continuous.comp (by fun_prop)).subtype_mk _
  have hγi : ∀ i, Injective (γ i) := fun i u v h =>
    Subtype.ext (congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ))
      (hdi i (congrArg Subtype.val h)))
  obtain ⟨D, P, hD, hDd, -, -, -⟩ := id hQ
  obtain ⟨H, ε, hH⟩ := IsOfType.exists_homeomorph_compl_discs_of_circles (k := 2) (m := 0) hQ hγc
    hγi (fun i u => hnp i _ _) (fun i j hij => disjoint_left.2 fun x ⟨u, hu⟩ ⟨v, hv⟩ =>
      disjoint_left.1 (hdd hij) (mem_range_self (Circle.toClosedBall u))
        ⟨Circle.toClosedBall v, congrArg Subtype.val (hv.trans hu.symm)⟩)
    (M := standard k) ⟨Homeomorph.refl _⟩ hD hDd
  choose σ hσ using fun i => exists_linearIsometryEquiv_circlePlane_zpow (ε i)
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hι : ∀ u : Circle, ι (u : ℂ) = circlePlane u := fun u => by
    ext l
    fin_cases l <;> simp [ι, circlePlane]
  let j : Fin 2 → closedBall (0 : ℂ) 1 → standard k := fun i z => D i (σ i (ι z))
  have hjn : ∀ i (z : closedBall (0 : ℂ) 1), σ i (ι z) ∈ closedBall 0 1 := fun i z => by
    rw [mem_closedBall_zero_iff, (σ i).norm_map, ι.norm_map]
    exact mem_closedBall_zero_iff.1 z.2
  have hjH : ∀ i (u : Circle), j i (Circle.toClosedBall u) = H (γ i u) := fun i u => by
    rw [hH]
    show D i (σ i (ι (u : ℂ))) = _
    rw [hι, hσ]
    rfl
  have key : ∀ i z (q : Q), d i z = q ↔ j i z = H q := by
    intro i z q
    constructor
    · intro h
      obtain ⟨u, rfl⟩ : ∃ u, Circle.toClosedBall u = z :=
        ⟨⟨z, mem_sphere_zero_iff_norm.2 ((hdQ i z).1 (h ▸ q.2))⟩, rfl⟩
      rw [hjH, show γ i u = q from Subtype.ext h]
    · intro h
      have h1 : ‖(z : ℂ)‖ = 1 := by
        refine le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hlt => ?_)
        refine (H q).2 (mem_iUnion.2 ⟨i, σ i (ι z), ?_, h⟩)
        rwa [mem_ball_zero_iff, (σ i).norm_map, ι.norm_map]
      obtain ⟨u, rfl⟩ : ∃ u, Circle.toClosedBall u = z :=
        ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
      exact congrArg Subtype.val (H.injective (Subtype.ext ((hjH i u).symm.trans h)))
  have key' : ∀ i i' z z', d i z = d i' z' ↔ j i z = j i' z' := by
    intro i i' z z'
    by_cases hii : i = i'
    · subst hii
      refine ⟨fun h => by rw [hdi i h], fun h => ?_⟩
      rw [show z = z' from Subtype.ext (ι.injective ((σ i).injective ((hD i).injective h)))]
    · exact iff_of_false (fun h => disjoint_left.1 (hdd hii) (mem_range_self z) ⟨z', h.symm⟩)
        fun h => disjoint_left.1 (hDd hii) ⟨_, hjn i z, h⟩ ⟨_, hjn i' z', rfl⟩
  let f : Q ⊕ Fin 2 × closedBall (0 : ℂ) 1 → ↥(Q ∪ ⋃ i, range (d i)) :=
    Sum.elim (fun q => ⟨q, Or.inl q.2⟩)
      fun p => ⟨d p.1 p.2, Or.inr (mem_iUnion.2 ⟨p.1, mem_range_self p.2⟩)⟩
  let g : Q ⊕ Fin 2 × closedBall (0 : ℂ) 1 → standard k :=
    Sum.elim (fun q => (H q : standard k)) fun p => j p.1 p.2
  have hfc : Continuous f := (continuous_subtype_val.subtype_mk _).sumElim
    ((continuous_prod_of_discrete_left.2 fun i => (d i).continuous).subtype_mk _)
  have hgc : Continuous g := (continuous_subtype_val.comp H.continuous).sumElim
    (continuous_prod_of_discrete_left.2 fun i =>
      (hD i).continuous.comp ((σ i).continuous.comp (ι.continuous.comp continuous_subtype_val)))
  have hfib : ∀ a b, f a = f b ↔ g a = g b := by
    rintro (q | ⟨i, z⟩) (q' | ⟨i', z'⟩) <;> refine Subtype.ext_iff.trans ?_
    · show (q : Y) = q' ↔ (H q : standard k) = H q'
      exact ⟨fun h => by rw [Subtype.ext h], fun h => congrArg Subtype.val
        (H.injective (Subtype.ext h))⟩
    · exact eq_comm.trans ((key i' z' q).trans eq_comm)
    · exact key i z q'
    · exact key' i i' z z'
  have hfs : Surjective f := by
    rintro ⟨x, hx | hx⟩
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
      exact ⟨Sum.inr (i, z), rfl⟩
  have hgs : Surjective g := fun y => by
    by_cases hy : y ∈ ⋃ i, D i '' ball 0 1
    · obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hy
      refine ⟨Sum.inr (i, ⟨ι.symm ((σ i).symm v), ?_⟩), ?_⟩
      · rw [mem_closedBall_zero_iff, ι.symm.norm_map, (σ i).symm.norm_map]
        exact (mem_ball_zero_iff.1 hv).le
      · show D i (σ i (ι (ι.symm ((σ i).symm v)))) = _
        rw [ι.apply_symm_apply, (σ i).apply_symm_apply]
    · exact ⟨Sum.inl (H.symm ⟨y, hy⟩), congrArg Subtype.val (H.apply_symm_apply _)⟩
  let Φ : ↥(Q ∪ ⋃ i, range (d i)) → standard k := fun x => g (surjInv hfs x)
  have hΦf : Φ ∘ f = g := funext fun a => (hfib _ a).1 (surjInv_eq hfs _)
  have hΦc : Continuous Φ := (hfc.isClosedMap.isQuotientMap hfc hfs).continuous_iff.2 (hΦf ▸ hgc)
  have hΦb : Bijective Φ := ⟨fun x y h => by
    rw [← surjInv_eq hfs x, ← surjInv_eq hfs y]
    exact (hfib _ _).2 h, fun y => by
    obtain ⟨a, rfl⟩ := hgs y
    exact ⟨f a, congrFun hΦf a⟩⟩
  have : CompactSpace ↥(Q ∪ ⋃ i, range (d i)) := hfs.compactSpace hfc
  exact isOfType_of_homeomorph_standard
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦb) hΦc)

end FloerTheory.BorderedUniqueness

end
