/-
The lasagna machine over a commutative ring: shell sphere (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellSphere
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Order
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.SphereValue
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.LevelFamily.Agree

/-!
# Over a commutative ring: shell sphere

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Reading.ShellSphere`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `IsShellOver.pathMap_sectClass`: the slab up the cone carries a class of the mirror of the inner
  link to itself.
* `IsShellOver.topClass_pathMap`: the slab from the second rest to the top keeps the class in the
  sphere.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

open Lasagna.GlTwo.CappedSystem (slabPath slabPath_zero slabPath_one slabPath_eq slabHeight
    contDiff_slabHeight)

namespace IsShellOver

open Lasagna.GlTwo.IsShellOver

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} (h : IsShellOver E r S)
include h

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {k : Type}
  [CommRing k] {A : SpaceTheory k}

omit [FiniteDimensional ℝ P] in
/-- The slab up the cone carries a class of the mirror of the inner link to itself. -/
theorem pathMap_sectClass (hK : IsSkyImage K L) (Bs : SphereTheory A) {p : P} {a : ℝ}
    (ha : (p, a) ∈ ((h.system P).sect ()).dom) (hle : a ≤ -3 / 4)
        (hlev : (h.system P).IsLevel ∅ (p, a))
    (hlink : ((h.system P).family ∅).IsLevelLink (p, a) ((h.system P).sectLink ha))
    (h₀ : (h.system P).IsLevel ∅ (p, -3 / 4)) (n : ℤ) (v : Bs.space (mirrorRound K) n) :
    A.pathMap ((h.system P).isTransversal_slabPath hle hlev h₀)
        (by rw [slabPath_zero]; exact hlink)
        (by rw [slabPath_one]; exact h.isLevelLink_inner hK p ⟨le_rfl, by norm_num⟩) n
        ((CappedSystem.SphereEnds.sectClass (h.reading P).ends) Bs ha n v) =
      Bs.chart L n ((Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
        (Manifold.Orientation.preserves_diffeomorph_refl _) L.round (mirrorRound K)
        (h.isImage_refl_inner hK) n).symm v) := by
  have ha1 : -1 < a := ha.1
  have hmem : ∀ u, -1 < slabHeight a (-3 / 4) u ∧ slabHeight a (-3 / 4) u ≤ -21 / 32 := fun u =>
    ⟨lt_of_lt_of_le ha1 (slabHeight_mem hle u).1, by linarith [(slabHeight_mem hle u).2]⟩
  set φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun u =>
    similarity 0 (shellScale (slabHeight a (-3 / 4) u))⁻¹ (inv_pos.2 (shellScale_pos (hmem u).1))
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun z : ℝ × S3 => (φ z.1).symm z.2 :=
    contMDiff_similarity_family_symm (v := fun _ => 0) contDiff_const
      ((contDiff_shellScale.comp (contDiff_slabHeight _ _)).inv fun u =>
        (shellScale_pos (hmem u).1).ne') fun u => inv_pos.2 (shellScale_pos (hmem u).1)
  have hlevel : ∀ u, ∃ N, ((h.system P).family ∅).IsLevelLink (slabPath p a (-3 / 4) u) N ∧
      RoundLink.IsImage (φ u) N.round (mirrorRound K) := fun u => by
    rw [congrFun (slabPath_eq p a (-3 / 4)) u]
    obtain ⟨N, hN⟩ :=
      LevelFamily.exists_isLevelLink (h.isLevel_rest p (hmem u).1 (Or.inl (hmem u).2)).isRegular
    exact ⟨N, hN, h.isImage_level_inner p (hmem u).1 (hmem u).2 hN⟩
  have hc : a < -1 + (h.reading P).toConed.capOf p := ha.2
  have h8 : 8 * (h.reading P).toConed.capOf p ≤ 1 / 8 := ((h.reading P).toConed.capOf_le p).1
  have e₀ : φ 0 = (h.reading P).inputView () (p, a) := by
    rw [(h.reading P).inputView_eq (show ((h.reading P).centre () p).2 < a from ha1)]
    refine Diffeomorph.ext fun x => ?_
    show similarity 0 _ _ x = mirrorSphere (mirrorSphere (similarity 0 (a - -1)⁻¹ _ x))
    simp [slabHeight, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
      shellScale_of_le (show a ≤ -7 / 8 by linarith)]
  have e₁ : φ 1 = Diffeomorph.refl (𝓡 3) S3 ∞ := by
    simp [φ, slabHeight, restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num),
      shellScale_of_ge le_rfl, similarity_zero_one]
  refine (Bs.chart L n).symm.injective ((Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _) L.round (mirrorRound K)
    (h.isImage_refl_inner hK) n).injective ?_)
  refine (Bs.transport_pathMap ((h.system P).isTransversal_slabPath hle hlev h₀) hφ hlevel
    (L := (h.system P).sectLink ha) (M := L) (by rw [slabPath_zero]; exact hlink)
    (by rw [slabPath_one]; exact h.isLevelLink_inner hK p ⟨le_rfl, by norm_num⟩) e₀ e₁
    ((h.reading P).ends.input_preserves' () _ ha)
    (Manifold.Orientation.preserves_diffeomorph_refl _)
    ((h.reading P).ends.input_image' () _ ha _ ((h.system P).isLevelLink_sectLink ha))
    (h.isImage_refl_inner hK) n _).trans ?_
  simp [CappedSystem.SphereEnds.sectClass, Reading.ends]

omit [FiniteDimensional ℝ P] in
/-- The slab from the second rest to the top keeps the class in the sphere. -/
theorem topClass_pathMap (hT : IsSkyImage T M) (Bs : SphereTheory A) (p : P)
    (h₁ : (h.system P).IsLevel ∅ (p, 1 / 2)) (hle : (1 / 2 : ℝ) ≤ 1) (n : ℤ) (x : A.space M n) :
    (CappedSystem.SphereEnds.topClass (h.reading P).ends) Bs p n
        (A.pathMap ((h.system P).isTransversal_slabPath hle h₁
            ((h.reading P).isLevel_empty p one_pos))
          (by rw [slabPath_zero]; exact h.isLevelLink_outer hT p (by norm_num))
          (by rw [slabPath_one]; exact (h.system P).isLevelLink_link _) n x) =
      Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
        (Manifold.Orientation.preserves_diffeomorph_refl _) M.round (mirrorRound T)
        (h.isImage_refl_outer hT) n ((Bs.chart M n).symm x) := by
  refine Bs.transport_pathMap ((h.system P).isTransversal_slabPath hle h₁
    ((h.reading P).isLevel_empty p one_pos)) (φ := fun _ => Diffeomorph.refl (𝓡 3) S3 ∞)
    contMDiff_snd (fun u => ?_)
        (by rw [slabPath_zero]; exact h.isLevelLink_outer hT p (by norm_num))
    (by rw [slabPath_one]; exact (h.system P).isLevelLink_link _) rfl mirrorConj_refl.symm
    (Manifold.Orientation.preserves_diffeomorph_refl _) _ (h.isImage_refl_outer hT) _ n x
  rw [congrFun (slabPath_eq p (1 / 2) 1) u]
  exact ⟨M, h.isLevelLink_outer hT p (by linarith [(slabHeight_mem hle u).1]),
    h.isImage_refl_outer hT⟩

end IsShellOver

end KhovanovStudies.RingMachine

end
