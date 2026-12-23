/-
Moving classes of sections along their caps, and moving insertions along slabs.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Slide

/-!
# Moves of insertions

Any two paths in a cap over one parameter with the same ends have one map, so classes of a section
move canonically between the heights of its cap.  Slabs, insertions and changes of the set by an
equality of sets commute accordingly.

## Main results

* `CappedSystem.pathMap_sect`: the map of a path in a cap is `sectMove`.
* `CappedSystem.slab_ins`: insertions commute with slabs.
* `CappedSystem.ins_ins_cast`: the exchange of two insertions.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {J K : Finset ι} {i j : ι} {p : P} {a b c : ℝ}
  {k : Type} [Field k] (A : SpaceTheory k)

/-- Heights between two heights of a cap are in the cap. -/
theorem mem_sect_dom_of_convex (ha : (p, a) ∈ (X.sect i).dom) (hb : (p, b) ∈ (X.sect i).dom)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (p, a + r * (b - a)) ∈ (X.sect i).dom := by
  rw [X.dom_sect'] at ha hb ⊢
  simp only [mem_ofPred_eq] at ha hb ⊢
  rcases h0.eq_or_lt with rfl | h0
  · simpa using ha
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 ha.1).le, mul_pos h0 (sub_pos.2 hb.1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 ha.2).le, mul_pos h0 (sub_pos.2 hb.2)]

theorem slabPath_mem_sect_dom (ha : (p, a) ∈ (X.sect i).dom) (hb : (p, b) ∈ (X.sect i).dom)
    (t : ℝ) : slabPath p a b t ∈ (X.sect i).dom := by
  rw [slabPath_eq]
  exact X.mem_sect_dom_of_convex ha hb (restProfile_mem_Icc t).1 (restProfile_mem_Icc t).2

theorem slabPath_rested (p : P) (a b : ℝ) : ∃ ε > 0,
    (∀ t < ε, slabPath p a b t = slabPath p a b 0) ∧
      ∀ t > 1 - ε, slabPath p a b t = slabPath p a b 1 := by
  refine ⟨1 / 8, by norm_num, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [slabPath, restProfile_of_le ht.le,
      restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
  · simp only [slabPath, restProfile_of_ge (show 7 / 8 ≤ t from le_trans (by norm_num) ht.le),
      restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]

theorem contDiff_slabPath (p : P) (a b : ℝ) : ContDiff ℝ ∞ (slabPath p a b) := by
  rw [slabPath_eq]
  exact contDiff_const.prodMk (contDiff_slabHeight a b)

theorem isTransversal_sect_slabPath (ha : (p, a) ∈ (X.sect i).dom)
    (hb : (p, b) ∈ (X.sect i).dom) : (X.sect i).IsTransversal (slabPath p a b) :=
  X.isTransversal_sect (contDiff_slabPath p a b) (slabPath_rested p a b)
    (X.slabPath_mem_sect_dom ha hb)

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
    A.pathMap hγ hL hM n = X.sectMove A ha hb n := by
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
        congrArg Prod.snd (hγ1 t
            ((sub_le_sub (by norm_num) (min_le_left ε (1 / 8 : ℝ))).trans_lt h)), e₁]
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
        ((hends u 1).2 (sub_lt_self _ (lt_min hε (by norm_num : (0 : ℝ) < 1 / 8)))).symm
  have hH0 : H 0 = γ := funext fun t => Prod.ext (hp t).symm (by simp [H])
  have hH1 : H 1 = slabPath p a b := funext fun t => by simp [H, slabPath_eq]
  exact congrFun (A.map_isotopic' S S' (LevelFamily.isotopicB_of_homotopy hH hW
    ⟨_, lt_min hε (by norm_num), hends⟩ S S' (hH0 ▸ hS) (hH1 ▸ hS'))) n

@[simp]
theorem sectMove_self (ha : (p, a) ∈ (X.sect i).dom) (n : ℤ) :
    X.sectMove A ha ha n = LinearMap.id := by
  have hr := X.sect_regular' i _ ha
  rw [← X.pathMap_sect A hr.isTransversal_const (fun _ => rfl) rfl rfl ha ha
    (X.isLevelLink_sectLink ha) (X.isLevelLink_sectLink ha) n]
  exact A.pathMap_const hr (X.isLevelLink_sectLink ha) n

/-- Moves compose. -/
theorem sectMove_sectMove (ha : (p, a) ∈ (X.sect i).dom) (hb : (p, b) ∈ (X.sect i).dom)
    (hc : (p, c) ∈ (X.sect i).dom) (n : ℤ) :
    X.sectMove A hb hc n ∘ₗ X.sectMove A ha hb n = X.sectMove A ha hc n := by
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
  rw [← X.pathMap_sect A (T₁.join T₂ he) hj (congrArg Prod.snd hj0) (congrArg Prod.snd hj1) ha hc
    (by rw [hj0]; exact X.isLevelLink_sectLink ha) (by rw [hj1]; exact X.isLevelLink_sectLink hc) n]
  exact (A.pathMap_join T₁ T₂ he _ _ _ _ _ n).symm

theorem sectMove_apply (ha : (p, a) ∈ (X.sect i).dom) (hb : (p, b) ∈ (X.sect i).dom)
    (hc : (p, c) ∈ (X.sect i).dom) (n : ℤ) (y : A.space (X.sectLink ha) n) :
    X.sectMove A hb hc n (X.sectMove A ha hb n y) = X.sectMove A ha hc n y :=
  LinearMap.congr_fun (X.sectMove_sectMove A ha hb hc n) y

/-- The identification of the links of equal sets. -/
def linkCast (e : J = K) {q : P × ℝ} (hJ : X.IsLevel J q) (hK : X.IsLevel K q) (n : ℤ) :
    A.space (X.link hJ) n →ₗ[k] A.space (X.link hK) n := by
  subst e
  exact LinearMap.id

theorem slab_linkCast (e : J = K) (hab : a ≤ b) (ha : X.IsLevel J (p, a))
    (hb : X.IsLevel J (p, b)) (ha' : X.IsLevel K (p, a)) (hb' : X.IsLevel K (p, b)) (n : ℤ) :
    X.slab A hab ha' hb' n ∘ₗ X.linkCast A e ha ha' n =
      X.linkCast A e hb hb' n ∘ₗ X.slab A hab ha hb n := by
  subst e
  rfl

variable [FiniteDimensional ℝ P] {A} (B : BallProduct A)

/-- Insertions commute with paths in a cap, the ends named. -/
theorem pathMap_ins_ends {γ : ℝ → P × ℝ} {q₀ q₁ : P × ℝ} (e₀ : γ 0 = q₀) (e₁ : γ 1 = q₁)
    (hiJ : i ∈ J) (hγ : (X.family J).IsTransversal γ) (hi : ∀ t, γ t ∈ (X.sect i).dom)
    (h₀ : q₀ ∈ (X.sect i).dom) (h₁ : q₁ ∈ (X.sect i).dom) (ha : X.IsLevel J q₀)
    (hb : X.IsLevel J q₁) {m n o : ℤ} (e : m + n = o) (y : A.space (X.sectLink h₀) n) :
    A.pathMap (X.isTransversal_erase hiJ hγ hi)
        (e₀.symm ▸ X.isLevelLink_link (ha.erase hiJ h₀))
        (e₁.symm ▸ X.isLevelLink_link (hb.erase hiJ h₁)) o ∘ₗ X.ins B hiJ ha h₀ e y =
      X.ins B hiJ hb h₁ e (A.pathMap (X.isTransversal_sect hγ.1 hγ.2.1 hi)
        (e₀.symm ▸ X.isLevelLink_sectLink h₀) (e₁.symm ▸ X.isLevelLink_sectLink h₁) n y) ∘ₗ
      A.pathMap hγ (e₀.symm ▸ X.isLevelLink_link ha) (e₁.symm ▸ X.isLevelLink_link hb) m := by
  subst e₀ e₁
  exact X.pathMap_ins B hiJ hγ hi ha hb e y

/-- **Insertions commute with slabs.** -/
theorem slab_ins (hiJ : i ∈ J) (hab : a ≤ b) (ha : X.IsLevel J (p, a)) (hb : X.IsLevel J (p, b))
    (hai : (p, a) ∈ (X.sect i).dom) (hbi : (p, b) ∈ (X.sect i).dom) {m n o : ℤ} (e : m + n = o)
    (y : A.space (X.sectLink hai) n) :
    X.slab A hab (ha.erase hiJ hai) (hb.erase hiJ hbi) o ∘ₗ X.ins B hiJ ha hai e y =
      X.ins B hiJ hb hbi e (X.sectMove A hai hbi n y) ∘ₗ X.slab A hab ha hb m :=
  X.pathMap_ins_ends B (slabPath_zero p a b) (slabPath_one p a b) hiJ
    (X.isTransversal_slabPath hab ha hb) (X.slabPath_mem_sect_dom hai hbi) hai hbi ha hb e y

/-- **Two insertions at one level commute with the Koszul sign.** -/
theorem ins_ins_cast (hij : i ≠ j) (hiJ : i ∈ J) (hjJ : j ∈ J) {q : P × ℝ} (h : X.IsLevel J q)
    (hi : q ∈ (X.sect i).dom) (hj : q ∈ (X.sect j).dom) (hjiJ : j ∈ J.erase i)
    (hijJ : i ∈ J.erase j) {n d d' nd nd' m : ℤ} (e : n + d = nd) (e' : n + d' = nd')
    (e₁ : nd + d' = m) (e₂ : nd' + d = m) (y : A.space (X.sectLink hi) d)
    (z : A.space (X.sectLink hj) d') :
    X.linkCast A (Finset.erase_right_comm (a := i) (b := j) (s := J))
        ((h.erase hiJ hi).erase hjiJ hj) ((h.erase hjJ hj).erase hijJ hi) m ∘ₗ
      X.ins B hjiJ (h.erase hiJ hi) hj e₁ z ∘ₗ X.ins B hiJ h hi e y =
        ((-1 : k) ^ (d * d')) •
          (X.ins B hijJ (h.erase hjJ hj) hi e₂ y ∘ₗ X.ins B hjJ h hj e' z) := by
  have aux : ∀ {K : Finset ι} (he : (J.erase i).erase j = K) (hK : X.IsLevel K q)
      (hT : (X.family ((J.erase i).erase j)).IsLevelLink q (X.link hK)),
      A.relabel ((h.erase hiJ hi).erase hjiJ hj).isRegular
          (X.isLevelLink_link ((h.erase hiJ hi).erase hjiJ hj)) hT m =
        X.linkCast A he ((h.erase hiJ hi).erase hjiJ hj) hK m := by
    intro K he hK hT
    subst he
    exact A.pathMap_const hK.isRegular hT m
  have hT : (X.family ((J.erase i).erase j)).IsLevelLink q
      (X.link ((h.erase hjJ hj).erase hijJ hi)) := by
    rw [Finset.erase_right_comm (a := i) (b := j)]
    exact X.isLevelLink_link _
  rw [← aux _ _ hT]
  exact X.ins_ins B hij hiJ hjJ h hi hj hjiJ hijJ Finset.erase_right_comm e e' e₁ e₂ y z hT

end Lasagna.GlTwo.CappedSystem

end
