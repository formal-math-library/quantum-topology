/-
The lasagna machine over a commutative ring: moves (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Moves
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Heights
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.LevelFamily.Reparam

/-!
# Over a commutative ring: moves

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.Moves`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.sectMove`: moving classes of a section between two heights of its cap.
* `CappedSystem.pathMap_sect`: **Any path in a cap over one parameter has the map of the straight
  one.**
* `CappedSystem.sectMove_sectMove`: moves compose.
* `CappedSystem.linkCast`: the identification of the links of equal sets.
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine.CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {J K : Finset ι} {i j : ι} {p : P} {a b c : ℝ}
  {k : Type} [CommRing k] (A : SpaceTheory k)

/-- Moving classes of a section between two heights of its cap. -/
def sectMove (ha : (p, a) ∈ (X.sect i).dom) (hb : (p, b) ∈ (X.sect i).dom) (n : ℤ) :
    A.space (X.sectLink ha) n →ₗ[k] A.space (X.sectLink hb) n :=
  A.pathMap (X.isTransversal_sect_slabPath ha hb)
    (by rw [slabPath_zero]; exact X.isLevelLink_sectLink ha)
    (by rw [slabPath_one]; exact X.isLevelLink_sectLink hb) n

/-- **Any path in a cap over one parameter has the map of the straight one.** -/
theorem pathMap_sect {γ : ℝ → P × ℝ} (hγ : (X.sect i).IsTransversal γ) (hp : ∀ t, (γ t).1 = p)
    (e₀ : (γ 0).2 = a) (e₁ : (γ 1).2 = b) (ha : (p, a) ∈ (X.sect i).dom)
    (hb : (p, b) ∈ (X.sect i).dom) (hL : (X.sect i).IsLevelLink (γ 0) (X.sectLink ha))
    (hM : (X.sect i).IsLevelLink (γ 1) (X.sectLink hb)) (n : ℤ) :
    A.pathMap hγ hL hM n = CappedSystem.sectMove X A ha hb n := by
  have T := X.isTransversal_sect_slabPath ha hb
  have hL' : (X.sect i).IsLevelLink (slabPath p a b 0) (X.sectLink ha) := by
    rw [slabPath_zero]; exact X.isLevelLink_sectLink ha
  have hM' : (X.sect i).IsLevelLink (slabPath p a b 1) (X.sectLink hb) := by
    rw [slabPath_one]; exact X.isLevelLink_sectLink hb
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism hγ hL hM
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism T hL' hM'
  rw [sectMove, A.pathMap_eq _ _ _ hS, A.pathMap_eq _ _ _ hS']
  obtain ⟨ε, hε, hγ0, hγ1⟩ := hγ.2.1
  set H : ℝ → ℝ → P × ℝ := fun u t => (p, (γ t).2 + u * (slabHeight a b t - (γ t).2))
  have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => H q.1 q.2 :=
    contDiff_const.prodMk (((contDiff_snd.comp hγ.1).comp contDiff_snd).add
      (contDiff_fst.mul (((contDiff_slabHeight a b).comp contDiff_snd).sub
        ((contDiff_snd.comp hγ.1).comp contDiff_snd))))
  have hends : ∀ u t, (t < min ε (1 / 8) → H u t = H 0 0) ∧
      (1 - min ε (1 / 8) < t → H u t = H 0 1) := by
    intro u t
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h8 : t ≤ 1 / 8 := (h.trans_le (min_le_right _ _)).le
      simp only [H, slabHeight, restProfile_of_le h8,
        congrArg Prod.snd (hγ0 t (h.trans_le (min_le_left _ _))), e₀]
      simp
    · have h8 : 7 / 8 ≤ t := by linarith [min_le_right ε (1 / 8 : ℝ)]
      simp only [H, slabHeight, restProfile_of_ge h8,
        congrArg Prod.snd (hγ1 t (by linarith [min_le_left ε (1 / 8 : ℝ)])), e₁]
      simp
  have hdom : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H u t ∈ (X.sect i).dom := fun u hu t => by
    have h₁ : (p, (γ t).2) ∈ (X.sect i).dom := hp t ▸ hγ.2.2.1 t
    have h₂ : (p, slabHeight a b t) ∈ (X.sect i).dom := by
      have := X.slabPath_mem_sect_dom ha hb t
      rwa [slabPath_eq] at this
    exact X.mem_sect_dom_of_convex h₁ h₂ hu.1 hu.2
  have hW : ∀ u ∈ Icc (0 : ℝ) 1, (X.sect i).IsTransversal (H u) := fun u hu => by
    refine X.isTransversal_sect (hH.comp (contDiff_const.prodMk contDiff_id))
      ⟨_, lt_min hε (by norm_num : (0 : ℝ) < 1 / 8), fun t ht => ?_, fun t ht => ?_⟩ (hdom u hu)
    · exact ((hends u t).1 ht).trans ((hends u 0).1 (lt_min hε (by norm_num))).symm
    · exact ((hends u t).2 ht).trans
        ((hends u 1).2 (by linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 8)])).symm
  have hH0 : H 0 = γ := funext fun t => Prod.ext (hp t).symm (by simp [H])
  have hH1 : H 1 = slabPath p a b := funext fun t => by simp [H, slabPath_eq]
  exact congrFun (A.map_isotopic' S S' (LevelFamily.isotopicB_of_homotopy hH hW
    ⟨_, lt_min hε (by norm_num), hends⟩ S S' (hH0 ▸ hS) (hH1 ▸ hS'))) n

@[simp]
theorem sectMove_self (ha : (p, a) ∈ (X.sect i).dom) (n : ℤ) :
    CappedSystem.sectMove X A ha ha n = LinearMap.id := by
  have hr := X.sect_regular' i _ ha
  rw [← (CappedSystem.pathMap_sect X) A hr.isTransversal_const (fun _ => rfl) rfl rfl ha ha
    (X.isLevelLink_sectLink ha) (X.isLevelLink_sectLink ha) n]
  exact A.pathMap_const hr (X.isLevelLink_sectLink ha) n

/-- Moves compose. -/
theorem sectMove_sectMove (ha : (p, a) ∈ (X.sect i).dom) (hb : (p, b) ∈ (X.sect i).dom)
    (hc : (p, c) ∈ (X.sect i).dom) (n : ℤ) :
    CappedSystem.sectMove X A hb hc n ∘ₗ CappedSystem.sectMove X A ha hb n = CappedSystem.sectMove X
        A ha hc n := by
  have T₁ := X.isTransversal_sect_slabPath ha hb
  have T₂ := X.isTransversal_sect_slabPath hb hc
  have he : slabPath p a b 1 = slabPath p b c 0 := by rw [slabPath_one, slabPath_zero]
  have hj0 : pathJoin (slabPath p a b) (slabPath p b c) 0 = (p, a) := by
    simp only [pathJoin, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero, sub_zero,
      slabPath_zero]
  have hj1 : pathJoin (slabPath p a b) (slabPath p b c) 1 = (p, c) := by
    simp only [pathJoin, if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num), mul_one,
      show (2 : ℝ) - 1 = 1 by norm_num, slabPath_one]
  have hj : ∀ t, (pathJoin (slabPath p a b) (slabPath p b c) t).1 = p := fun t => by
    simp only [pathJoin]
    split_ifs <;> simp [slabPath_eq]
  rw [← (CappedSystem.pathMap_sect X) A (T₁.join T₂ he) hj (congrArg Prod.snd hj0)
      (congrArg Prod.snd hj1) ha hc
    (by rw [hj0]; exact X.isLevelLink_sectLink ha) (by rw [hj1]; exact X.isLevelLink_sectLink hc) n]
  exact (A.pathMap_join T₁ T₂ he _ _ _ _ _ n).symm

theorem sectMove_apply (ha : (p, a) ∈ (X.sect i).dom) (hb : (p, b) ∈ (X.sect i).dom)
    (hc : (p, c) ∈ (X.sect i).dom) (n : ℤ) (y : A.space (X.sectLink ha) n) :
    CappedSystem.sectMove X A hb hc n (CappedSystem.sectMove X A ha hb n y) = CappedSystem.sectMove
        X A ha hc n y :=
  LinearMap.congr_fun (CappedSystem.sectMove_sectMove X A ha hb hc n) y

/-- The identification of the links of equal sets. -/
def linkCast (e : J = K) {q : P × ℝ} (hJ : X.IsLevel J q) (hK : X.IsLevel K q) (n : ℤ) :
    A.space (X.link hJ) n →ₗ[k] A.space (X.link hK) n := by
  subst e
  exact LinearMap.id

end KhovanovStudies.RingMachine.CappedSystem

end
