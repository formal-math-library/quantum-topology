/-
Moving the two strands of a framed link across a thickened torus.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.CoreSets
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Curves
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.PairSet

/-!
# Moving two strands across a thickened torus

Let a core system of a three-manifold run through the slab of a thickened torus in two strands.
The strands may be replaced by other graphs with the same ends; when they are moved there without
meeting, the classes of the framed links in the skein module change by powers of `-A³` only.

## Main results

* `FurtherProofs.SkeinFloer.IsStrandPair.exists_replace`: both strands are replaced.
* `FurtherProofs.SkeinFloer.IsStrandPair.exists_zpow_smul_mk_eq_of_moves`: both strands are moved,
  one after the other.
* `FurtherProofs.SkeinFloer.exists_hasCoreSet_turn`: framed links whose strands turn around each
  other.
* `FurtherProofs.SkeinFloer.exists_zpow_smul_mk_eq_sway`: the vertical strands are isotopic to the
  swaying strands.
* `FurtherProofs.SkeinFloer.exists_zpow_smul_mk_eq_turn`: the strands turning around each other
  in one direction are isotopic to the strands turning in the other direction.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M} {S : Set M} {n : ℕ} {c : Fin n → ℝ → M} {i₁ i₂ : Fin n}
  {t₁ v₁ t₂ v₂ : ℝ} {f g f' g' : ℝ → ℝ × ℝ}

/-- Both strands are replaced by other graphs with the same ends. -/
theorem IsStrandPair.exists_replace (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ f g)
    (hπ : IsLatticeCover I π gridLattice) (hf' : ContDiff ℝ ∞ f') (hg' : ContDiff ℝ ∞ g')
    (hfe : ∀ z, 3 / 4 ≤ |z| → IntegerApart (f' z) (f z))
    (hge : ∀ z, 3 / 4 ≤ |z| → IntegerApart (g' z) (g z))
    (hfm : ∀ z ∈ Icc (-1 : ℝ) 1, ¬ IntegerApart (f' z) (g z))
    (hgm : ∀ z ∈ Icc (-1 : ℝ) 1, ¬ IntegerApart (g' z) (f' z)) :
    ∃ c' : Fin n → ℝ → M, IsStrandPair I π S c' i₁ i₂ t₁ v₁ t₂ v₂ f' g' := by
  obtain ⟨C, -, hC, -⟩ := h.exists_family hπ (F := fun _ => f') (hf'.comp contDiff_snd)
    (fun _ z hz _ => hfe z hz) (fun _ _ => hfm)
  obtain ⟨D, -, hD, -⟩ := (hC 0 (left_mem_Icc.2 zero_le_one)).symm.exists_family hπ
    (F := fun _ => g') (hg'.comp contDiff_snd) (fun _ z hz _ => hge z hz) (fun _ _ => hgm)
  exact ⟨D 0, (hD 0 (left_mem_Icc.2 zero_le_one)).symm⟩

/-- The set of the points of a core system which runs through the slab in two strands. -/
theorem IsStrandPair.setOf_eq (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ f g)
    (hπ : IsLatticeCover I π gridLattice) : {x | ∃ i s, c i s = x} = pairSet π S f g :=
  Set.ext (h.exists_eq_iff hπ)

/-- The turning strands start and end as the vertical strands. -/
theorem integerApart_turn {z : ℝ} (hz : 3 / 4 ≤ |z|) (r : ℝ) :
    IntegerApart (turn z, r * dent z) (0, 0) ∧
      IntegerApart (1 / 2 - turn z, 1 / 2 - r * dent z) (1 / 2, 1 / 2) := by
  have hd : dent z = 0 := by
    rw [dent_eq_rise, rise_of_ge hz]
    · have := abs_sub_abs_le_abs_sub z (-(1 / 4))
      norm_num at this ⊢
      linarith
    · have := abs_sub_abs_le_abs_sub z (1 / 4)
      norm_num at this ⊢
      linarith
  obtain ⟨a, ha⟩ := exists_turn_eq (by linarith : 1 / 2 ≤ |z|)
  exact ⟨⟨a, 0, by simp [hd, ha]⟩, ⟨-a, 0, by simp [hd, ha, sub_eq_add_neg]⟩⟩

/-- The turning strand does not meet the vertical strand over the middle of the torus. -/
theorem not_integerApart_turn (z : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    ¬ IntegerApart (turn z, r * dent z) (1 / 2, 1 / 2) := by
  rintro ⟨a, b, hab⟩
  have h2 : r * dent z = 1 / 2 + b := congrArg Prod.snd hab
  have h3 : |r * dent z| ≤ 1 / 4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans
      (abs_le.2 ⟨by linarith [le_dent z], dent_le z⟩)
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have h6 : (-1 : ℝ) < b := by linarith
  have h7 : (b : ℝ) < 0 := by linarith
  norm_cast at h6 h7
  omega

/-- The two turning strands do not meet, in all the positions which they take when the sense of the
turning is changed. -/
theorem not_integerApart_turn_turn (z : ℝ) {r s : ℝ} (hrs : |r + s| ≤ 2) :
    ¬ IntegerApart (1 / 2 - turn z, 1 / 2 - s * dent z) (turn z, r * dent z) := by
  rintro ⟨a, b, hab⟩
  have h1 : 1 / 2 - turn z = turn z + a := congrArg Prod.fst hab
  have h2 : 1 / 2 - s * dent z = r * dent z + b := congrArg Prod.snd hab
  rw [dent_of_abs_eq (abs_eq_of_two_mul_turn (a := -a) (by push_cast; linarith))] at h2
  obtain ⟨h3, h4⟩ := abs_le.1 hrs
  have h6 : (0 : ℝ) < b := by linarith
  have h7 : (b : ℝ) < 1 := by linarith
  norm_cast at h6 h7
  omega

/-- The vertical strands may be replaced by strands which turn around each other, in either
sense. -/
theorem IsStrandPair.exists_turn
    (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2))
    (hπ : IsLatticeCover I π gridLattice) {r : ℝ} (hr : |r| ≤ 1) :
    ∃ c' : Fin n → ℝ → M, IsStrandPair I π S c' i₁ i₂ t₁ v₁ t₂ v₂ (fun z => (turn z, r * dent z))
      fun z => (1 / 2 - turn z, 1 / 2 - r * dent z) :=
  h.exists_replace hπ (contDiff_turn.prodMk (contDiff_const.mul contDiff_dent))
    ((contDiff_const.sub contDiff_turn).prodMk
      (contDiff_const.sub (contDiff_const.mul contDiff_dent)))
    (fun _ hz => (integerApart_turn hz r).1) (fun _ hz => (integerApart_turn hz r).2)
    (fun z _ => not_integerApart_turn z hr)
    (fun z _ => not_integerApart_turn_turn z ((abs_add_le r r).trans (by linarith)))

variable [IsManifold I ∞ M] [T2Space M]

/-- **Moving both strands.**  The first strand is moved along the family `F`, missing the second
one, then the second strand along the family `G`, missing the new first one.  The classes of the
framed links with the old and the new core points agree up to a power of `-A³`. -/
theorem IsStrandPair.exists_zpow_smul_mk_eq_of_moves
    (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ f g) (hπ : IsLatticeCover I π gridLattice)
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ)
    {F G : ℝ → ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 q.2)
    (hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 q.2)
    (hFe : ∀ u z, 3 / 4 ≤ |z| → IntegerApart (F u z) (f z))
    (hGe : ∀ u z, 3 / 4 ≤ |z| → IntegerApart (G u z) (g z))
    (hFm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, ¬ IntegerApart (F u z) (g z))
    (hGm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, ¬ IntegerApart (G u z) (F 1 z))
    (hF0 : ∀ z, F 0 z = f z) (hG0 : ∀ z, G 0 z = g z) {L L' : FramedLink I M}
    (hL : HasCoreSet L (pairSet π S f g)) (hL' : HasCoreSet L' (pairSet π S (F 1) (G 1))) :
    ∃ k : ℤ, SkeinModule.mk o R A L' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  obtain ⟨C, hC, hCp, hC0⟩ := h.exists_family hπ hF (fun u z hz _ => hFe u z hz)
    (fun u hu z _ => hFm u hu z)
  have h1 := hCp 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨D, hD, hDp, hD0⟩ := h1.symm.exists_family hπ hG (fun u z hz _ => hGe u z hz)
    (fun u hu z _ => hGm u hu z)
  have h2 := (hDp 1 (right_mem_Icc.2 zero_le_one)).symm
  obtain ⟨K, hK⟩ := exists_hasCoreSet hE h1.core
  obtain ⟨k, hk⟩ := exists_zpow_smul_mk_eq_of_isCoreFamily o hE R A hC (L := L) (L' := K)
    (by rwa [hC0 fun z _ => hF0 z, h.setOf_eq hπ]) hK
  obtain ⟨l, hl⟩ := exists_zpow_smul_mk_eq_of_isCoreFamily o hE R A hD (L := K) (L' := L')
    (by rwa [hD0 fun z _ => hG0 z]) (by rwa [h2.setOf_eq hπ])
  exact ⟨l + k, by rw [hl, hk, smul_smul, zpow_add, Units.val_mul]⟩

/-- **The vertical strands and the swaying strands are isotopic.** -/
theorem exists_zpow_smul_mk_eq_sway
    (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2))
    (hπ : IsLatticeCover I π gridLattice) (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {L L' : FramedLink I M}
    (hL : HasCoreSet L (pairSet π S (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2)))
    (hL' : HasCoreSet L' (pairSet π S (fun z => (sway z, rise z))
      fun z => (1 / 2 - sway z, 1 / 2 - rise z))) :
    ∃ k : ℤ, SkeinModule.mk o R A L' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  have hs := contDiff_sway
  have hr := contDiff_rise
  refine h.exists_zpow_smul_mk_eq_of_moves hπ o hE R A
    (F := fun u z => (u * sway z, u * rise z))
    (G := fun u z => (1 / 2 - u * sway z, 1 / 2 - u * rise z))
    ((contDiff_fst.mul (hs.comp contDiff_snd)).prodMk (contDiff_fst.mul (hr.comp contDiff_snd)))
    ((contDiff_const.sub (contDiff_fst.mul (hs.comp contDiff_snd))).prodMk
      (contDiff_const.sub (contDiff_fst.mul (hr.comp contDiff_snd))))
    (fun u z hz => ⟨0, 0, ?_⟩) (fun u z hz => ⟨0, 0, ?_⟩) (fun u hu z => ?_) (fun u hu z => ?_)
    (fun z => by simp) (fun z => by simp) hL (by simpa using hL')
  · simp [sway_of_ge (by linarith : 1 / 2 ≤ |z|), rise_of_ge hz]
  · simp [sway_of_ge (by linarith : 1 / 2 ≤ |z|), rise_of_ge hz]
  · rintro ⟨a, b, hab⟩
    have h2 : u * rise z = 1 / 2 + b := congrArg Prod.snd hab
    have h3 : 0 ≤ u * rise z := mul_nonneg hu.1 (rise_nonneg z)
    have h4 : u * rise z ≤ 1 / 4 :=
      (mul_le_of_le_one_left (rise_nonneg z) hu.2).trans (rise_le z)
    have h5 : (-1 : ℝ) < b := by linarith
    have h6 : (b : ℝ) < 0 := by linarith
    norm_cast at h5 h6
    omega
  · rintro ⟨a, b, hab⟩
    have h2 : 1 / 2 - u * sway z = 1 * sway z + a := congrArg Prod.fst hab
    obtain ⟨h3, h4⟩ := abs_lt.1 (abs_sway_lt z)
    have h7 : |u * sway z| < 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt (abs_sway_lt z)
    obtain ⟨h8, h9⟩ := abs_lt.1 h7
    have h5 : (0 : ℝ) < a := by linarith
    have h6 : (a : ℝ) < 1 := by linarith
    norm_cast at h5 h6
    omega

/-- There are framed links whose strands turn around each other in the one and in the other
sense. -/
theorem exists_hasCoreSet_turn
    (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2))
    (hπ : IsLatticeCover I π gridLattice) (hE : Module.finrank ℝ E = 3) :
    ∃ T T' : FramedLink I M,
      HasCoreSet T (pairSet π S (fun z => (turn z, dent z))
        fun z => (1 / 2 - turn z, 1 / 2 - dent z)) ∧
      HasCoreSet T' (pairSet π S (fun z => (turn z, -dent z))
        fun z => (1 / 2 - turn z, 1 / 2 + dent z)) := by
  obtain ⟨c₁, h₁⟩ := h.exists_turn hπ (r := 1) (by norm_num)
  obtain ⟨c₂, h₂⟩ := h.exists_turn hπ (r := -1) (by norm_num)
  obtain ⟨T, hT⟩ := exists_hasCoreSet hE h₁.core
  obtain ⟨T', hT'⟩ := exists_hasCoreSet hE h₂.core
  rw [h₁.setOf_eq hπ] at hT
  rw [h₂.setOf_eq hπ] at hT'
  exact ⟨T, T', by simpa using hT, by simpa using hT'⟩

/-- **The two senses of turning are isotopic.**  Two strands which turn around each other once in
the first direction of the torus may be moved through the second direction of the torus, so that
they turn in the other sense. -/
theorem exists_zpow_smul_mk_eq_turn
    (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2))
    (hπ : IsLatticeCover I π gridLattice) (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {T T' : FramedLink I M}
    (hT : HasCoreSet T (pairSet π S (fun z => (turn z, dent z))
      fun z => (1 / 2 - turn z, 1 / 2 - dent z)))
    (hT' : HasCoreSet T' (pairSet π S (fun z => (turn z, -dent z))
      fun z => (1 / 2 - turn z, 1 / 2 + dent z))) :
    ∃ k : ℤ, SkeinModule.mk o R A T' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A T := by
  obtain ⟨c', h'⟩ := h.exists_turn hπ (r := 1) (by norm_num)
  have ht := contDiff_turn
  have hd := contDiff_dent
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - 2 * q.1 := by fun_prop
  refine h'.exists_zpow_smul_mk_eq_of_moves hπ o hE R A
    (F := fun u z => (turn z, (1 - 2 * u) * dent z))
    (G := fun u z => (1 / 2 - turn z, 1 / 2 - (1 - 2 * u) * dent z))
    ((ht.comp contDiff_snd).prodMk (hu.mul (hd.comp contDiff_snd)))
    ((contDiff_const.sub (ht.comp contDiff_snd)).prodMk
      (contDiff_const.sub (hu.mul (hd.comp contDiff_snd))))
    (fun u z hz => (integerApart_turn hz _).1.trans (integerApart_turn hz _).1.symm)
    (fun u z hz => (integerApart_turn hz _).2.trans (integerApart_turn hz _).2.symm)
    (fun u hu z h => not_integerApart_turn_turn z (r := 1 - 2 * u) (s := 1)
      (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩) h.symm)
    (fun u hu z => not_integerApart_turn_turn z
      (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩))
    (fun z => by simp) (fun z => by simp) (by simpa using hT) ?_
  convert hT' using 3 <;> ring_nf

end FurtherProofs.SkeinFloer
