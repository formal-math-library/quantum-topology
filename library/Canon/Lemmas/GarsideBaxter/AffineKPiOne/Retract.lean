import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Frame
import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Inner
import Canon.Lemmas.GarsideBaxter.AffineKPiOne.PiecesFaces
import Canon.Lemmas.GarsideBaxter.Retraction.Complex

/-!
# The retraction of the interval complex onto the dual Salvetti complex

In a frame of an affine Coxeter element the flag complex of the lifted elements whose left
complement is near is the parabolic complex. So the parabolic complex is finitely null exactly when
the flag complex of the whole lifted interval is.

* `GarsideBaxter.Retraction.isFinitelyNull_parabolicComplex_iff`: the retraction.
-/

open Module CoxeterMatrix GarsideBaxter.Polyhedron

namespace GarsideBaxter.Retraction

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  (hl : l.Nodup) (hmem : ∀ b, b ∈ l) (hM : M.IsIrreducibleAffine)
  (F : Frame M.Group) (hlen : F.len = reflectionLength M.toCoxeterSystem)
  (hnear : ∀ x, F.Near x ↔
    ∃ s, IsReflectionBelow M.toCoxeterSystem x (windowReflection M l s))
  (hw : F.w = M.toCoxeterSystem.wordProd l)
  {L : M.Group → M.BraidGroup} (hL : IsArtinLift M (M.toCoxeterSystem.wordProd l) L)

omit [Fintype B] [DecidableEq B] in
include hlen hw hL in
/-- A lift to the Artin group is a lift for the frame. -/
theorem isLift_of_isArtinLift : F.IsLift L (BraidGroup.exponentSum M) := by
  have hI : ∀ {a}, F.Le a F.w →
      a ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) := fun {a} h => by
    simpa [Frame.Le, hlen, hw, mem_reflectionInterval] using h
  refine ⟨fun a b hab habw => ?_, fun a ha => ?_,
    fun a b c ha hb hc => hL.mul_eq a (hI ha) b (hI hb) c (hI hc)⟩
  · have ha := hI (hab.trans habw)
    simp only [Frame.Le, hlen, inv_mul_cancel_left] at hab
    refine hL.graded.map_mul a ha b ?_ (hI habw) hab.symm
    exact mem_reflectionInterval_of_mul M.toCoxeterSystem (a := a) (c := 1)
      (by simpa using hI habw) (by simp [hab])
  · rw [hlen]
    exact hL.graded.deg_map a (hI ha)

include hl hmem hM hlen hnear hw hL in
/-- The flag complex of the lifts of the inner elements is the parabolic complex. -/
theorem flag_inner_eq_parabolicComplex :
    flag (L '' {u | F.Le u F.w ∧ F.Near (F.w * u⁻¹)}) = parabolicComplex M l L := by
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  have hI : ∀ u, F.Le u F.w ↔
      u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) := fun u => by
    simp [Frame.Le, hlen, hw, mem_reflectionInterval]
  have hinner : ∀ u, F.Le u F.w ∧ F.Near (F.w * u⁻¹) ↔
      ∃ T ∈ sphericalTypes M, u ∈ belowParabolic M l T := fun u => by
    rw [hI, hnear, hw]
    exact ⟨fun ⟨hu, hn⟩ => (exists_mem_belowParabolic_iff hl hmem hM hu).2 hn,
      fun ⟨T, hT, huT⟩ => ⟨belowParabolic_subset hl hmem hker T huT,
        (exists_mem_belowParabolic_iff hl hmem hM
          (belowParabolic_subset hl hmem hker T huT)).1 ⟨T, hT, huT⟩⟩⟩
  refine le_antisymm (fun σ hσ => ?_) fun σ ⟨T, hT, hσ⟩ =>
    flag_mono (Set.image_mono fun u hu => (hinner u).2 ⟨T, hT, hu⟩) hσ
  have hsub : L '' {u | F.Le u F.w ∧ F.Near (F.w * u⁻¹)} ⊆
      L '' reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) :=
    Set.image_mono fun u hu => (hI u).1 hu.1
  have hσI := flag_mono hsub hσ
  have h1 : (1 : M.BraidGroup) ∈
      L '' reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) :=
    ⟨1, one_mem_reflectionInterval _ _, hL.graded.map_one⟩
  have hdeg : ∀ x ∈ L '' reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
      x ≠ 1 → 0 < (BraidGroup.exponentSum M x).toAdd :=
    fun x hx hne => hL.graded.deg_pos hx hne
  obtain ⟨g, hg, hmin⟩ := σ.exists_min_image (fun a => (BraidGroup.exponentSum M a).toAdd) hσ.1
  obtain ⟨h, hh, hmax⟩ := σ.exists_max_image (fun a => (BraidGroup.exponentSum M a).toAdd) hσ.1
  refine (mem_parabolicComplex_iff hl hmem hker hL).2 ⟨hσI, g, hg, h, hh, fun b hb =>
    ⟨inv_mul_mem_of_deg_le h1 hdeg hσI hg hb (hmin b hb),
      inv_mul_mem_of_deg_le h1 hdeg hσI hb hh (hmax b hb)⟩, ?_⟩
  rcases hσ.2 g hg h hh with ⟨u, hu, hue⟩ | ⟨u, hu, hue⟩
  · obtain ⟨T, hT, huT⟩ := (hinner u).1 hu
    exact ⟨T, hT, u, huT, hue⟩
  · -- the bottom is the top
    have hge : (BraidGroup.exponentSum M g).toAdd = (BraidGroup.exponentSum M h).toAdd := by
      refine le_antisymm (hmin h hh) ?_
      have := congrArg (fun a => (BraidGroup.exponentSum M a).toAdd) hue
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hL.graded.deg_map u ((hI u).1 hu.1)]
        at this
      omega
    obtain rfl := eq_of_deg_eq hdeg hσI hg hh (Multiplicative.toAdd.injective hge)
    obtain ⟨T, hT, huT⟩ := (hinner u).1 hu
    exact ⟨T, hT, u, huT, hue⟩

omit hlen hw hL in
include hl hmem hM in
/-- **The retraction.**  The parabolic complex is finitely null exactly when the flag complex of
the lifted interval is. -/
theorem isFinitelyNull_parabolicComplex_iff
    (hL : IsArtinLift M (M.toCoxeterSystem.wordProd l) L) :
    IsFinitelyNull (parabolicComplex M l L) ↔
      IsFinitelyNull (flag (L '' reflectionInterval M.toCoxeterSystem
        (M.toCoxeterSystem.wordProd l))) := by
  obtain ⟨F, hw, hlen, hnear⟩ := exists_affineFrame hM hl hmem
  rw [← flag_inner_eq_parabolicComplex hl hmem hM F hlen hnear hw hL,
    ← Frame.isFinitelyNull_flag_iff (isLift_of_isArtinLift F hlen hw hL)]
  simp [Frame.Le, hlen, hw, reflectionInterval]

end GarsideBaxter.Retraction
