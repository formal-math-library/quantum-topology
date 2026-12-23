/-
Capped tori at the corners of Whitney discs in a spin open set.
-/
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.MeridianDisc
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordCaps

/-!
# Capped tori at the corners

As over a simply connected set, the meridian discs at the corners of Whitney discs continue to thin
tori, when the discs lie in a spin open set whose small circles are contractible off the sheets.

## Main results

* `FurtherProofs.CyclicFour.exists_cornerCharts`: coordinates at the corners.
* `FurtherProofs.CyclicFour.exists_cappedTori`: the capped tori.
-/

open Manifold hiding collarMap
open Set Function Filter Topology Metric Module Canon HandleCalculus.Wall SimplyConnectedFour
open scoped Manifold ContDiff Real

open private cornerCoord cornerCoord_cornerPoint squash_small squash_pos_iff from
  Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordCorner

open private collarCut contDiff_collarCut collarMap isLocalDiffeomorph_collarMap
  injective_collarMap exists_thin exists_collar cornerTorus cornerTorus_properties
  exists_thinRadius from Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordCaps

noncomputable section

namespace FurtherProofs.CyclicFour

variable {X : ClosedFour} {S O : Set X.carrier} {κ : Type}
  {F G : κ → SphereModel → X.carrier} {Φ : κ → ℂ × ℂ → X.carrier} {U N : κ → Set (ℂ × ℂ)}

/-- **Coordinates at the corners.** -/
theorem exists_cornerCharts [Finite κ] (hΦ : ∀ k, IsFullModel S (F k) (G k) (Φ k) (U k) (N k))
    (hdisj : Pairwise (Disjoint on fun k => Φ k '' U k)) :
    ∃ e : κ → ℂ × ℂ → X.carrier,
      (∀ k, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (e k)) ∧ (∀ k, Injective (e k)) ∧
      (∀ k z, e k z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0) ∧
      (∀ k z, e k z ∈ Φ k '' U k) ∧
      Pairwise (Disjoint on fun k => range (e k)) ∧
      (∀ k l v z, modelDisc (Φ l) v = e k z →
        l = k ∧ (0 < z.1.re ∧ z.1.im = 0) ∧ 0 < z.2.re ∧ z.2.im = 0) ∧
      ∀ k (a b : ℝ), 0 < a → 0 < b → ∃! v, modelDisc (Φ k) v = e k ((a : ℂ), (b : ℂ)) := by
  choose ε hε hε4 hr using exists_corner_radius hΦ hdisj
  set e : κ → ℂ × ℂ → X.carrier := fun k w =>
    Φ k (cornerPoint (squash (ε k) w.1, squash (ε k) w.2)) with he
  have hsum := fun k (w : ℂ × ℂ) => squash_small (hε k) (hε4 k) w
  have hsheets : ∀ k (w : ℂ × ℂ), (cornerPoint (squash (ε k) w.1, squash (ε k) w.2) ∈ sheet ↔ w.1 = 0) ∧
      (cornerPoint (squash (ε k) w.1, squash (ε k) w.2) ∈ sheet' ↔ w.2 = 0) := fun k w => by
    obtain ⟨h1, h2⟩ := cornerPoint_mem_sheets (w := (squash (ε k) w.1, squash (ε k) w.2)) (hsum k w).le
    exact ⟨h1.trans (squash_eq_zero_iff (hε k)), h2.trans (squash_eq_zero_iff (hε k))⟩
  have hinj : ∀ k, Injective (e k) := fun k w w' h => by
    have h' := (hΦ k).injOn (hr k w).1 (hr k w').1 h
    have h'' := congrArg cornerCoord h'
    rw [cornerCoord_cornerPoint (hsum k w).le, cornerCoord_cornerPoint (hsum k w').le,
      Prod.mk.injEq] at h''
    exact Prod.ext (injective_squash (hε k) h''.1) (injective_squash (hε k) h''.2)
  -- a point of a disc in the coordinates
  have hdisc : ∀ k l v (z : ℂ × ℂ), modelDisc (Φ l) v = e k z → l = k ∧
      (discPoint (Complex.orthonormalBasisOneI.repr.symm v), (0 : ℂ)) =
        cornerPoint (squash (ε k) z.1, squash (ε k) z.2) := fun k l v z h =>
    (hr k z).2 l _ (whitneyInterior_subset (discPoint_mem _)) h
  refine ⟨e, fun k z => ?_, hinj, fun k z => ?_, fun k z => ⟨_, (hr k z).1, rfl⟩, fun k l hkl => ?_,
    fun k l v z h => ?_, fun k a b ha hb => ?_⟩
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (Prod.map (squash (ε k)) (squash (ε k))) z := by
      have h := ((isLocalDiffeomorph_squash (E := ℂ) (hε k)) z.1).prodMap
        ((isLocalDiffeomorph_squash (E := ℂ) (hε k)) z.2)
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h
    exact IsLocalDiffeomorphAt.comp (g := Φ k) (f := fun w : ℂ × ℂ =>
      cornerPoint (squash (ε k) w.1, squash (ε k) w.2)) _ _
      (IsLocalDiffeomorphAt.comp _ _ h1 (isLocalDiffeomorphAt_cornerPoint (hsum k z)))
      ((hΦ k).isLocalDiffeomorphAt _ ((hΦ k).subset (hr k z).1))
  · refine ((hΦ k).mem_iff _ ((hΦ k).subset (hr k z).1)).trans ?_
    rw [mem_union, not_or, (hsheets k z).1, (hsheets k z).2]
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', hw'⟩ := hx'
    exact disjoint_left.1 (hdisj hkl) ⟨_, (hr k w).1, rfl⟩ ⟨_, (hr l w').1, hw'⟩
  · obtain ⟨hlk, heq⟩ := hdisc k l v z h
    have hp := discPoint_mem (Complex.orthonormalBasisOneI.repr.symm v)
    have hc := congrArg cornerCoord heq
    rw [cornerCoord_cornerPoint (hsum k z).le] at hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    refine ⟨hlk, (squash_pos_iff (hε k) _).1 ?_, (squash_pos_iff (hε k) _).1 ?_⟩
    · simp only at h1
      rw [← h1]
      exact ⟨hp.1, rfl⟩
    · simp only at h2
      rw [← h2]
      exact ⟨sub_pos.2 hp.2, rfl⟩
  · set z : ℂ × ℂ := ((a : ℂ), (b : ℂ))
    have hz1 := (squash_pos_iff (hε k) z.1).2 ⟨by simpa [z] using ha, by simp [z]⟩
    have hz2 := (squash_pos_iff (hε k) z.2).2 ⟨by simpa [z] using hb, by simp [z]⟩
    set P := cornerPoint (squash (ε k) z.1, squash (ε k) z.2) with hP
    have hsq : P.1.re ^ 2 = 1 - (squash (ε k) z.1).re - (squash (ε k) z.2).re := by
      show (-√(1 - (squash (ε k) z.1).re - (squash (ε k) z.2).re)) ^ 2 = _
      rw [neg_sq, Real.sq_sqrt (by linarith [hsum k z])]
    have him : P.1.im = (squash (ε k) z.1).re := rfl
    have hint : P.1 ∈ whitneyInterior := ⟨by rw [him]; exact hz1.1, by rw [him]; linarith [hz2.1]⟩
    have hP2 : P.2 = 0 := Complex.ext hz2.2 hz1.2
    refine ⟨Complex.orthonormalBasisOneI.repr (discCoordinate P.1), ?_, fun v hv => ?_⟩
    · show Φ k (discPoint (Complex.orthonormalBasisOneI.repr.symm
        (Complex.orthonormalBasisOneI.repr (discCoordinate P.1))), 0) = Φ k P
      rw [LinearIsometryEquiv.symm_apply_apply, discPoint_discCoordinate hint, ← hP2]
    · have h' := congrArg Prod.fst (hdisc k k v z hv).2
      rw [← h', discCoordinate_discPoint, LinearIsometryEquiv.apply_symm_apply]

/-- **Capped tori at the corners.** -/
theorem exists_cappedTori [Finite κ] (hS : IsOpen S) [PathConnectedSpace ↥S] (hSO : S ⊆ O)
    {v : singularHomology 1 ↥(framesOn X.orientation O) →+ ZMod 2} (hv : IsTurnOdd v)
    (hΦ : ∀ k, IsFullModel S (F k) (G k) (Φ k) (U k) (N k))
    (hdisj : Pairwise (Disjoint on fun k => Φ k '' U k)) (hUO : ∀ k, MapsTo (Φ k) (U k) O)
    (hnull : ∀ k, IsContracted S (Φ k) (U k)) :
    ∃ (Γ : κ → ℂ × ℂ → X.carrier) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      IsCappedSystem (fun l => modelDisc (Φ l)) Γ ρ ∧ (∀ k, MapsTo (Γ k) cappedTorus S) ∧
      (∀ k, ∃! v, modelDisc (Φ k) v = Γ k (1, 1)) ∧
      (∀ k l v, modelDisc (Φ l) v = Γ k (1, 1) → l = k) ∧
      ∀ k, ∃ c : C(Circle, ↥S), c.Nullhomotopic ∧ ∀ θ : Circle, (c θ : X.carrier) = Γ k (θ, 1) := by
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨e, he, hei, hmem, heU, hedisj, hinc, huniq⟩ := exists_cornerCharts hΦ hdisj
  have heO : ∀ k z, e k z ∈ O := fun k z => (hUO k).image_subset (heU k z)
  have hen : ∀ k, IsContracted S (e k) univ := fun k => (hnull k).of_mapsTo (hΦ k).isOpen_nhd
    (fun z hz => (hΦ k).isLocalDiffeomorphAt z ((hΦ k).subset hz)) (hΦ k).injOn fun z _ => heU k z
  choose E W hE hEi hES hW hθ hEW using fun k =>
    exists_meridianDisc hS hSO hv (he k) (hei k) (hmem k) (heO k)
      (hen k)
  choose δ hδ hδ1 hδW using fun k => exists_collar (hW k) (hθ k)
  set C : Set X.carrier := ⋃ k, E k '' ({(-1 : ℂ)} ×ˢ closedBall (0 : ℂ) 2) with hC
  have hCc : IsCompact C := isCompact_iUnion fun k =>
    (isCompact_singleton.prod (isCompact_closedBall _ _)).image (hE k).contMDiff.continuous
  have hCS : C ⊆ S := iUnion_subset fun k => (image_subset_range _ _).trans (hES k)
  choose η hη hη1 hηC using fun k => exists_thin (he k) (hmem k) hCc hCS
  set L : κ → ℝ := fun k => -2 * Real.log (η k) with hL
  set Γ : κ → ℂ × ℂ → X.carrier := fun k => cornerTorus (e k) (E k) (δ k) (L k) with hΓ
  have hb : ∀ k, 0 < 1 + δ k := fun k => by linarith [hδ k]
  obtain ⟨ρ, hρ0, hρ1, hρg, hρχ⟩ := exists_thinRadius hδ
  have hprop := fun k => cornerTorus_properties (he k) (hmem k) (hE k) (hES k) (hW k) (hEW k)
    (hδ k) (hδW k) (L k)
  -- the parts of a capped torus
  have hcap : ∀ k (w : ℂ × ℂ), ‖w.2‖ < (1 + δ k / 4) / (1 + δ k) → w.1 = -1 →
      Γ k w ∈ C := fun k w h h1 => by
    refine mem_iUnion.2 ⟨k, ⟨collarMap (δ k) 0 w, ⟨?_, ?_⟩, (if_pos h).symm⟩⟩
    · simp [collarMap, h1]
    · rw [mem_closedBall_zero_iff]
      show ‖(1 + δ k) • w.2‖ ≤ 2
      rw [norm_smul, Real.norm_of_nonneg (hb k).le]
      rw [lt_div_iff₀ (hb k)] at h
      nlinarith [hδ1 k]
  have hout : ∀ k (w : ℂ × ℂ), (1 + δ k / 4) / (1 + δ k) ≤ ‖w.2‖ →
      Γ k w = e k (collarMap (δ k) (L k) w) := fun k w h => if_neg (not_lt.2 h)
  have hthin : ∀ k, ∀ w ∈ cappedTorus, ¬(w.1 = -1 ∧ ‖w.2‖ < ρ) →
      (1 + δ k / 4) / (1 + δ k) ≤ ‖w.2‖ ∧ ‖(collarMap (δ k) (L k) w).1‖ ≤ η k ∧
        ‖(collarMap (δ k) (L k) w).2‖ ≤ 2 := fun k w hw hout' => by
    have hn : ‖w.1‖ = 1 ∧ ρ ≤ ‖w.2‖ ∧ ‖w.2‖ ≤ 1 := by
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [mem_sphere_zero_iff_norm] at h1 h2
        exact ⟨h1, h2 ▸ hρ1.le, h2.le⟩
      · exact ⟨by simp [show w.1 = -1 from h1], not_lt.1 fun h => hout' ⟨h1, h⟩,
          mem_closedBall_zero_iff.1 h2⟩
    refine ⟨(hρg k).trans hn.2.1, ?_, ?_⟩
    · show ‖Real.exp (-L k * collarCut (δ k) ((1 + δ k) • w.2)) • w.1‖ ≤ η k
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hn.1, mul_one,
        ← Real.le_log_iff_exp_le (hη k)]
      have := Real.log_neg (hη k) (hη1 k)
      simp only [hL]
      nlinarith [hρχ k w.2 hn.2.1 hn.2.2]
    · show ‖(1 + δ k) • w.2‖ ≤ 2
      rw [norm_smul, Real.norm_of_nonneg (hb k).le]
      nlinarith [norm_nonneg w.2, hn.2.2, hδ1 k, hb k]
  have hone : ∀ k, Γ k (1, 1) = e k ((Real.exp (-L k) : ℝ), ((1 + δ k : ℝ) : ℂ)) := fun k => by
    rw [hout k (1, 1) (by simpa using ((div_lt_one (hb k)).2 (by linarith [hδ k])).le)]
    have h1 : collarCut (δ k) ((1 + δ k) • (1 : ℂ)) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [Complex.real_smul, mul_one, Complex.normSq_ofReal, one_le_div (by nlinarith [hδ k])]
      nlinarith
    simp only [collarMap, h1]
    simp [Complex.real_smul]
  have hsd := fun l => modelDisc_properties (hΦ l)
  refine ⟨Γ, ρ, hρ0, hρ1, ⟨fun k => (hprop k).1, ?_, fun l => (hsd l).1, ?_, ?_⟩,
    fun k => (hprop k).2, fun k => ?_, fun k l v h => (hinc k l v _ (h.trans (hone k))).1,
    fun k => ?_⟩
  · -- meetings
    have key : ∀ k l, ∀ w ∈ cappedTorus, ∀ w' ∈ cappedTorus, ¬(w.1 = -1 ∧ ‖w.2‖ < ρ) →
        Γ k w = Γ l w' → k = l ∧ w = w' := fun k l w hw w' hw' hno heq => by
      obtain ⟨hg, h1, h2⟩ := hthin k w hw hno
      rw [hout k w hg] at heq
      by_cases hin : ‖w'.2‖ < (1 + δ l / 4) / (1 + δ l)
      · have h' : w'.1 = -1 := by
          rcases hw' with ⟨-, h'⟩ | ⟨h', -⟩
          · rw [mem_sphere_zero_iff_norm] at h'
            linarith [(div_lt_one (hb l)).2 (by linarith [hδ l] : 1 + δ l / 4 < 1 + δ l)]
          · exact h'
        exact absurd (heq ▸ hcap l w' hin h') (hηC k _ h1 h2)
      · rw [hout l w' (not_lt.1 hin)] at heq
        have hkl : k = l := by
          by_contra hkl
          exact disjoint_left.1 (hedisj hkl) ⟨_, rfl⟩ ⟨_, heq.symm⟩
        subst hkl
        exact ⟨rfl, injective_collarMap (hδ k) (L k) (hei k heq)⟩
    intro k l w hw w' hw' heq
    by_cases h : w.1 = -1 ∧ ‖w.2‖ < ρ
    · by_cases h' : w'.1 = -1 ∧ ‖w'.2‖ < ρ
      · exact Or.inr ⟨h, h'⟩
      · obtain ⟨h1, h2⟩ := key l k w' hw' w hw h' heq.symm
        exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inl (key k l w hw w' hw' h heq)
  · -- meetings with the discs
    intro k l a w hw heq
    by_cases hno : w.1 = -1 ∧ ‖w.2‖ < ρ
    · exact Or.inr hno
    refine Or.inl ?_
    obtain ⟨hg, -, -⟩ := hthin k w hw hno
    rw [hout k w hg] at heq
    obtain ⟨-, ⟨h1, h1'⟩, h2, h2'⟩ := hinc k l a _ heq
    simp only [collarMap, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      mul_pos_iff_of_pos_left (Real.exp_pos _), mul_pos_iff_of_pos_left (hb k), mul_eq_zero,
      (Real.exp_pos _).ne', (hb k).ne', false_or] at h1 h1' h2 h2'
    have hu : ∀ u : ℂ, ‖u‖ = 1 → 0 < u.re → u.im = 0 → u = 1 := fun u hu hre him => by
      have hre1 : u.re = 1 := by
        have hh := Complex.sq_norm u
        rw [Complex.normSq_apply, him, hu] at hh
        nlinarith
      exact Complex.ext hre1 him
    rcases hw with ⟨ha, hb'⟩ | ⟨ha, -⟩
    · exact Prod.ext (hu _ (mem_sphere_zero_iff_norm.1 ha) h1 h1')
        (hu _ (mem_sphere_zero_iff_norm.1 hb') h2 h2')
    · rw [show w.1 = -1 from ha] at h1
      norm_num at h1
  · -- transversality at the point over `(1, 1)`
    intro k l a heq
    have h0 : eastBranch 0 0 = ((1 : ℂ), (1 : ℂ)) := by simp [eastBranch, Complex.ext_iff]
    have heq' : modelDisc (Φ l) a = e k ((Real.exp (-L k) : ℝ), ((1 + δ k : ℝ) : ℂ)) := by
      rw [← hone k, ← h0]; exact heq
    obtain ⟨hlk, -⟩ := hinc k l a _ heq'
    subst hlk
    refine surjective_sumDeriv_east (he l) (hsd l).1 ((hsd l).2 a)
      (fun u z hz => ⟨(hinc l l u z hz).2.1.2, (hinc l l u z hz).2.2.2⟩)
      (Real.exp_pos (-L l)).ne' (hb l).ne' (Eventually.of_forall fun w => ?_) heq
    have hw := (eastBranch_zero_mem w).2
    rw [mem_sphere_zero_iff_norm] at hw
    have h1 : collarCut (δ l) ((1 + δ l) • (eastBranch w 0).2) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [Complex.normSq_eq_norm_sq, norm_smul, Real.norm_of_nonneg (hb l).le, hw, mul_one,
        one_le_div (by nlinarith [hδ l])]
    show Γ l (eastBranch w 0) = _
    rw [hout l _ (by rw [hw]; exact ((div_lt_one (hb l)).2 (by linarith [hδ l])).le)]
    simp only [collarMap, h1, mul_one]
  · simp only [hone]
    exact huniq k _ _ (Real.exp_pos _) (hb k)
  · let r : C(Circle, ℂ × ℂ) := ⟨fun θ => collarMap (δ k) (L k) (θ, 1),
      (isLocalDiffeomorph_collarMap (hδ k) (L k)).contMDiff.continuous.comp (by fun_prop)⟩
    have hr : ∀ θ : Circle, Γ k (θ, 1) = e k (r θ) := fun θ =>
      hout k _ (by simpa using ((div_lt_one (hb k)).2 (by linarith [hδ k])).le)
    have hrS : ∀ θ : Circle, e k (r θ) ∈ S := fun θ => hr θ ▸ (hprop k).2 (Or.inl ⟨by simp [Circle.norm_coe], by simp⟩)
    exact ⟨⟨fun θ => ⟨e k (r θ), hrS θ⟩, ((he k).contMDiff.continuous.comp r.continuous).subtype_mk _⟩,
      hen k _ ⟨r, fun θ => ⟨mem_univ _, rfl⟩⟩, fun θ => (hr θ).symm⟩

end FurtherProofs.CyclicFour
