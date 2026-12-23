/-
The lasagna machine over a commutative ring: shell maps (foam homology).
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.ShellMaps
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Single
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.Value
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.LevelFamily.AgreeAlong
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Reading.ShellSphere

/-!
# Over a commutative ring: shell maps

The statements of
`Canon.Lemmas.FurtherProofs.LasagnaAlgebra.ShellMaps`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `pathMap_eq_map`: **The slab through an oriented shell, or a shell over a product, is the
  cobordism.**
* `sphereValue_eq_map`: **The value of an oriented shell in the sphere is the map of its
  cobordism.**
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Knot Lasagna Lasagna.GlTwo

noncomputable section

open FloerLinks FloerLinks.Ball FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

open Lasagna.GlTwo.CappedSystem (slabPath slabPath_zero slabPath_one slabPath_eq slabHeight
    contDiff_slabHeight)

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : LinkCobordism L.2 M.2}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : Type} [CommRing k]
  {A : SpaceTheory k}

/-- **The slab through an oriented shell, or a shell over a product, is the cobordism.** -/
theorem pathMap_eq_map (h : IsShellOver E r S) (ho : IsProductOver S ∨ OrientsOver E r S)
    (hK : IsSkyImage K L) (hT : IsSkyImage T M) (p : P) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2))
    (hle : (-3 / 4 : ℝ) ≤ τ) (h₀ : (h.system P).IsLevel ∅ (p, -3 / 4))
    (h₁ : (h.system P).IsLevel ∅ (p, τ)) (n : ℤ) :
    A.pathMap ((h.system P).isTransversal_slabPath hle h₀ h₁)
        (by rw [slabPath_zero]; exact h.isLevelLink_inner hK p ⟨le_rfl, by norm_num⟩)
        (by rw [slabPath_one]; exact h.isLevelLink_outer hT p (by linarith [hτ.1])) n =
      A.map S n := by
  set γ := slabPath p (-3 / 4) τ
  have hγ := (h.system P).isTransversal_slabPath hle h₀ h₁
  have hL : ((h.system P).family ∅).IsLevelLink (γ 0) L := by
    simp only [γ, slabPath_zero]; exact h.isLevelLink_inner hK p ⟨le_rfl, by norm_num⟩
  have hM : ((h.system P).family ∅).IsLevelLink (γ 1) M := by
    simp only [γ, slabPath_one]; exact h.isLevelLink_outer hT p (by linarith [hτ.1])
  obtain ⟨S₁, hiso, hθT, hS₁, hl, hm⟩ := exists_slab_cobordism S hτ
  rcases ho with hprod | ho
  · obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism hγ hL hM
    rw [A.pathMap_eq hγ hL hM hS', A.map_isotopic' S' S]
    refine IsProductOver.isotopicB (fun t x => ?_) hprod
    have hge : (-3 / 4 : ℝ) ≤ slabHeight (-3 / 4) τ t :=
      le_add_of_nonneg_right (mul_nonneg (restProfile_mem_Icc t).1 (sub_nonneg.2 hle))
    rw [hS'.1]
    show (slabPath p (-3 / 4) τ t, x) ∈ ((h.system P).family ∅).carrier ↔ _
    rw [congrFun (slabPath_eq p (-3 / 4) τ) t, h.mem_family_empty_iff, h.shellMap_mem_iff,
      shellScale_of_ge hge, inv_one, one_smul]
    exact (and_iff_right (show -1 < slabHeight (-3 / 4) τ t by linarith)).trans (hprod _ x)
  · rw [A.pathMap_eq hγ hL hM
      (hS₁.congr hθT hγ (agreeAlong_slab h ho hK hT p hτ hl hm)), A.map_isotopic' _ _ hiso]

variable [FiniteDimensional ℝ P]

/-- **The value of an oriented shell in the sphere is the map of its cobordism.** -/
theorem sphereValue_eq_map (h : IsShellOver E r S) (ho : IsProductOver S ∨ OrientsOver E r S)
    (hK : IsSkyImage K L) (hT : IsSkyImage T M) (Bs : SphereTheory A)
    (Bp : BallProduct A) (p : P) {d : Unit → ℤ} {m : ℤ}
    (e : ∑ i, d i = m) (v : ∀ i, Bs.space (mirrorRound K) (d i)) :
    Reading.sphereValue (h.reading P) Bs Bp p e v =
      Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
        (Manifold.Orientation.preserves_diffeomorph_refl _) M.round (mirrorRound T)
        (h.isImage_refl_outer hT) m ((Bs.chart M m).symm (A.map S m
          (A.castDeg (by rw [← e, Fintype.sum_unique]) (Bs.chart L (d ())
            ((Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
              (Manifold.Orientation.preserves_diffeomorph_refl _) L.round (mirrorRound K)
              (h.isImage_refl_inner hK) (d ())).symm (v ())))))) := by
  have h₀ := h.isLevel_rest (0 : P) (t := -3 / 4) (by norm_num) (Or.inl (by norm_num))
  have h₁ := h.isLevel_rest (0 : P) (t := 1 / 2) (by norm_num) (Or.inr (by norm_num))
  rw [Reading.sphereValue_eq (h.reading P) Bs Bp p 0]
  have ha : ∀ i, ((0 : P), (h.system P).height i 0 + (h.system P).cap i 0 / 2) ∈
      ((h.system P).sect i).dom := fun i => CappedSystem.SphereEnds.mid_mem (X := h.system P) i 0
  have hempty := fun (s : ℝ) (hs : s ≤ (h.system P).height () 0 + (h.system P).cap () 0 / 2) x =>
    h.notMem_family_univ (ha ()) hs x
  have hlev := (h.system P).isLevel_single ha (hempty _ le_rfl)
  have hlink := (h.system P).isLevelLink_single ha (hempty _ le_rfl)
  have hh : (h.system P).height () 0 + (h.system P).cap () 0 / 2 ≤ -3 / 4 := by
    have h8 : 8 * (h.reading P).toConed.capOf (0 : P) ≤ 1 / 8 :=
      ((h.reading P).toConed.capOf_le (0 : P)).1
    show -1 + (h.reading P).toConed.capOf (0 : P) / 2 ≤ -3 / 4
    linarith
  refine (congrArg ((CappedSystem.SphereEnds.topClass (h.reading P).ends) Bs 0 m)
    (CappedSystem.value_single (h.system P) Bp ha hempty
      ((h.reading P).isLevel_empty 0 one_pos) (hh.trans (by norm_num))
      (injective_of_subsingleton orderRank) e fun i =>
        (CappedSystem.SphereEnds.sectClass (h.reading P).ends) Bs (ha i) (d i) (v i))).trans ?_
  have hM := h.isLevelLink_outer hT (0 : P) (t := 1 / 2) (by norm_num)
  have hL := h.isLevelLink_inner hK (0 : P) (t := -3 / 4) ⟨le_rfl, by norm_num⟩
  have hdm : d () = m := by rw [← e, Fintype.sum_unique]
  subst hdm
  simp only [SpaceTheory.castDeg_rfl]
  rw [← LinearMap.congr_fun ((CappedSystem.pathMap_slab_join (h.system P)) A hh (by norm_num) hlev
      h₀
    ((h.reading P).isLevel_empty 0 one_pos) hlink hL ((h.system P).isLevelLink_link _) (d ())) _,
    LinearMap.comp_apply]
  erw [IsShellOver.pathMap_sectClass h hK Bs (ha ()) hh hlev hlink h₀]
  rw [← LinearMap.congr_fun ((CappedSystem.pathMap_slab_join (h.system P)) A
      (show (-3 / 4 : ℝ) ≤ 1 /
      2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) h₀ h₁ ((h.reading P).isLevel_empty 0 one_pos) hL hM
    ((h.system P).isLevelLink_link _) (d ())) _, LinearMap.comp_apply,
    pathMap_eq_map h ho hK hT (0 : P) (τ := 1 / 2) ⟨by norm_num, le_rfl⟩ (by norm_num) h₀ h₁]
  exact (IsShellOver.topClass_pathMap h) hT Bs 0 h₁ (by norm_num) (d ()) _

end KhovanovStudies.RingMachine

end
