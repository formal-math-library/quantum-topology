/-
Goldman's bracket of interior curves is the gap formula of their words.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.CurveCrossings
import Canon.Lemmas.GoldmanTuraev.Geometry.GapWords
import Canon.Lemmas.GoldmanTuraev.Geometry.RegularRays
import Canon.Lemmas.GoldmanTuraev.Surface.ClassMap

/-!
# The bracket of a generic pair

With rays in general position a generic pair of interior curves gives two cyclic words; the classes
of the curves are those of the words and the crossing sum of Goldman's bracket is the gap formula
of the two words.

## Main result

* `GoldmanTuraev.loopBracket_eq_gap_bracket`
-/

open scoped Manifold ContDiff Real
open Set
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev

variable {n : ℕ} {P : PlanarSurface n} {R : Rays n} {φ : R.Pi →* P.Pi}
  {e : P.Pi ≃* FreeGroup (Fin n)}

/-- The signs of the crossings of a curve off the rays with another one cancel. -/
theorem sum_intersectionSign_eq_zero (hR : P.carrier ⊆ R.space)
    (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (hne : ∀ u, planeVel α u ≠ 0)
    (hne' : ∀ u, planeVel β u ≠ 0) (hα : ∀ u, planeCurve α u ∈ R.slit)
    (hreg' : ∀ u, planeCurve β u ∉ R.slit → planeVel β u 0 ≠ 0)
    (htr : ∀ s t, planeCurve α s = planeCurve β t → planeDet (planeVel α s) (planeVel β t) ≠ 0)
    (S : Finset (Circle × Circle)) (hS : ∀ z, z ∈ S ↔ α z.1 = β z.2) :
    ∑ z ∈ S, Goldman.intersectionSign P.orientation α β z.1 z.2 = 0 := by
  classical
  let X := rayCurve hR α hne fun u hu => absurd (hα u) hu
  let Y := rayCurve hR β hne' hreg'
  obtain ⟨q, hq⟩ := RayCurve.exists_param_ne (S.image Prod.snd)
  have h := RayCurve.sum_crossings_of_slit (X := X) (Y := Y) hα htr S
    (fun s t => (hS _).trans Subtype.ext_iff) (q₀ := q) (q₁ := q + 2 * π)
    (by linarith [Real.two_pi_pos]) le_rfl
    (Or.inr ⟨rfl, fun z hz => hq _ (Finset.mem_image_of_mem _ hz)⟩)
  rw [Finset.filter_true_of_mem fun z hz =>
    ⟨(RayCurve.param_mem q z.2).1.lt_of_ne' (hq _ (Finset.mem_image_of_mem _ hz)),
      (RayCurve.param_mem q z.2).2⟩] at h
  refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) h
  conv_lhs => rw [← Circle.exp_arg z.1, ← RayCurve.exp_param q z.2,
    intersectionSign_eq_sign_planeDet]
  rfl

/-- The signs of the crossings of a curve with one off the rays cancel. -/
theorem sum_intersectionSign_eq_zero' (hR : P.carrier ⊆ R.space)
    (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (hne : ∀ u, planeVel α u ≠ 0)
    (hne' : ∀ u, planeVel β u ≠ 0) (hβ : ∀ u, planeCurve β u ∈ R.slit)
    (hreg : ∀ u, planeCurve α u ∉ R.slit → planeVel α u 0 ≠ 0)
    (htr : ∀ s t, planeCurve α s = planeCurve β t → planeDet (planeVel α s) (planeVel β t) ≠ 0)
    (S : Finset (Circle × Circle)) (hS : ∀ z, z ∈ S ↔ α z.1 = β z.2) :
    ∑ z ∈ S, Goldman.intersectionSign P.orientation α β z.1 z.2 = 0 := by
  classical
  have hdet : ∀ v w : EuclideanSpace ℝ (Fin 2), planeDet v w = -planeDet w v := fun v w => by
    simp only [planeDet]
    ring
  have h := sum_intersectionSign_eq_zero hR β α hne' hne hβ hreg
    (fun s t e0 => by rw [hdet, neg_ne_zero]; exact htr t s e0.symm) (S.image Prod.swap) fun z => by
      simp only [Finset.mem_image, hS, Prod.exists, Prod.swap_prod_mk]
      exact ⟨fun ⟨a, b, h, e⟩ => e ▸ h.symm, fun h => ⟨z.2, z.1, h.symm, rfl⟩⟩
  rw [Finset.sum_image (Prod.swap_injective.injOn)] at h
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) h
  show _ = Goldman.intersectionSign P.orientation β α z.2 z.1
  rw [← Circle.exp_arg z.1, ← Circle.exp_arg z.2, intersectionSign_eq_sign_planeDet,
    intersectionSign_eq_sign_planeDet, hdet (planeVel β _), Left.sign_neg, SignType.coe_neg]

/-- The class of a word through the rays. -/
theorem classMap_wordClass_eq (hcomp : ∀ z, φ (R.toPi z) = e.symm z) (w : List (Gap.Letter n)) :
    classMap e.symm.toMonoidHom (Gap.wordClass w) =
      P.classOf (φ (R.toPi (FreeGroup.mk w))) := by
  rw [hcomp]
  rfl

/-- The class of an interior curve is that of its word. -/
theorem exists_word_interiorClass (hR : P.carrier ⊆ R.space) (hφ : KeepsClasses φ)
    (hcomp : ∀ z, φ (R.toPi z) = e.symm z) (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯)
    (hne : ∀ u, planeVel α u ≠ 0) (hreg : ∀ u, planeCurve α u ∉ R.slit → planeVel α u 0 ≠ 0) :
    (∀ k (c : (rayCurve hR α hne hreg).Crossings k),
      interiorClass ⟨α, α.contMDiff.continuous⟩ =
        classMap e.symm.toMonoidHom (Gap.wordClass c.word)) ∧
    ((∀ u, planeCurve α u ∈ R.slit) →
      interiorClass ⟨α, α.contMDiff.continuous⟩ =
        classMap e.symm.toMonoidHom (Gap.wordClass [])) := by
  refine ⟨fun k c => ?_, fun h => ?_⟩
  · obtain ⟨s, hs⟩ := exists_between (c.time_sub_one_lt ((0 : ℕ) : ℤ))
    rw [← hφ.class_hol_period hR α hne hreg s, classMap_wordClass_eq hcomp,
      c.hol_period (P := ⟨0, c.pos_length⟩) hs, List.rotate_zero]
  · rw [← hφ.class_hol_period hR α hne hreg 0, classMap_wordClass_eq hcomp,
      RayCurve.hol_eq_one_of_slit _ h, ← FreeGroup.one_eq_mk, map_one R.toPi]

variable (K : Type*) [Field K] [CharZero K]

/-- **Goldman's bracket of a generic pair is the gap formula of its words.** -/
theorem loopBracket_eq_gap_bracket {lo hi : Fin n → ℝ} (hlh : ∀ k, lo k < hi k)
    (hrays : ∀ x : Fin n → ℝ, (∀ k, x k ∈ Ioo (lo k) (hi k)) →
      ∃ (R : Rays n) (φ : R.Pi →* P.Pi), (∀ k, R.foot k 0 = x k) ∧ P.carrier ⊆ R.space ∧
        (∀ z, φ (R.toPi z) = e.symm z) ∧ KeepsClasses φ)
    (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (h : Goldman.IsGenericPair α β) :
    ∃ w v : List (Gap.Letter n),
      interiorClass ⟨α, α.contMDiff.continuous⟩ =
          classMap e.symm.toMonoidHom (Gap.wordClass w) ∧
      interiorClass ⟨β, β.contMDiff.continuous⟩ =
          classMap e.symm.toMonoidHom (Gap.wordClass v) ∧
      ((Goldman.loopBracket P.orientation α β).sum fun c k =>
        (k : K) • Finsupp.single (Quotient.map
          (fun f : C(Circle, P.openPart) => P.inclusion.comp f)
          (fun _ _ h => (ContinuousMap.Homotopic.refl P.inclusion).comp h) c) 1) =
        Finsupp.mapDomain (classMap e.symm.toMonoidHom) (Gap.bracket K w v) := by
  classical
  obtain ⟨hne, hne', htr, hfin⟩ := isGenericPair_facts α β h
  obtain ⟨R, φ, hR, hcomp, hφ, hbad, hreg⟩ := exists_regular_rays hlh hrays ![α, β]
    (hfin.image fun z : Circle × Circle => (α z.1 : EuclideanSpace ℝ (Fin 2)))
  have hregα : ∀ u, planeCurve α u ∉ R.slit → planeVel α u 0 ≠ 0 := hreg 0
  have hregβ : ∀ u, planeCurve β u ∉ R.slit → planeVel β u 0 ≠ 0 := hreg 1
  obtain ⟨hwordα, hnilα⟩ := exists_word_interiorClass hR hφ hcomp α hne hregα
  obtain ⟨hwordβ, hnilβ⟩ := exists_word_interiorClass hR hφ hcomp β hne' hregβ
  set S := hfin.toFinset
  have hS : ∀ z, z ∈ S ↔ α z.1 = β z.2 := fun z => hfin.mem_toFinset
  let g : Circle × Circle → (Goldman.FreeLoopClass P.carrier →₀ K) := fun z =>
    if hz : α z.1 = β z.2 then (Goldman.intersectionSign P.orientation α β z.1 z.2 : K) •
      Finsupp.single (interiorClass (Goldman.productLoop α β z.1 z.2 hz)) 1 else 0
  have hsum : ((Goldman.loopBracket P.orientation α β).sum fun c k =>
      (k : K) • Finsupp.single (Quotient.map
        (fun f : C(Circle, P.openPart) => P.inclusion.comp f)
        (fun _ _ h => (ContinuousMap.Homotopic.refl P.inclusion).comp h) c) (1 : K)) =
      ∑ z ∈ S, g z := by
    have : Fintype {st : Circle × Circle // α st.1 = β st.2} := hfin.fintype
    rw [Goldman.loopBracket, finsum_eq_sum_of_fintype,
      ← Finsupp.sum_finsetSum_index (fun _ => by simp)
        (fun _ _ _ => by rw [Int.cast_add, add_smul]),
      Finset.sum_subtype S hS g]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finsupp.sum_single_index (by simp), show g z = _ from dif_pos z.2]
    rfl
  let X := rayCurve hR α hne hregα
  let Y := rayCurve hR β hne' hregβ
  rw [hsum]
  rcases X.forall_mem_slit_or_exists_crossings with hX | ⟨k, ⟨c⟩⟩
  · obtain ⟨v, hv⟩ : ∃ v, interiorClass ⟨β, β.contMDiff.continuous⟩ =
        classMap e.symm.toMonoidHom (Gap.wordClass v) := by
      rcases Y.forall_mem_slit_or_exists_crossings with hY | ⟨l, ⟨d⟩⟩
      exacts [⟨[], hnilβ hY⟩, ⟨_, hwordβ l d⟩]
    refine ⟨[], v, hnilα hX, hv, ?_⟩
    have hg : ∀ z ∈ S, g z = (Goldman.intersectionSign P.orientation α β z.1 z.2 : K) •
        Finsupp.single (interiorClass ⟨β, β.contMDiff.continuous⟩) 1 := fun z hz => by
      rw [show g z = _ from dif_pos ((hS z).1 hz)]
      congr 2
      obtain ⟨a, b⟩ := z
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = b := ⟨_, Circle.exp_arg _⟩
      obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = a := ⟨_, Circle.exp_arg _⟩
      rw [← hφ.class_hol_product hR α β hne hregα hne' hregβ ((hS _).1 hz),
        RayCurve.hol_eq_one_of_slit _ hX, one_mul, hφ.class_hol_period]
    rw [Finset.sum_congr rfl hg, ← Finset.sum_smul, ← Int.cast_sum,
      sum_intersectionSign_eq_zero hR α β hne hne' hX hregβ htr S hS]
    simp [Gap.bracket]
    rfl
  rcases Y.forall_mem_slit_or_exists_crossings with hY | ⟨l, ⟨d⟩⟩
  · refine ⟨c.word, [], hwordα k c, hnilβ hY, ?_⟩
    have hg : ∀ z ∈ S, g z = (Goldman.intersectionSign P.orientation α β z.1 z.2 : K) •
        Finsupp.single (interiorClass ⟨α, α.contMDiff.continuous⟩) 1 := fun z hz => by
      rw [show g z = _ from dif_pos ((hS z).1 hz)]
      congr 2
      obtain ⟨a, b⟩ := z
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = b := ⟨_, Circle.exp_arg _⟩
      obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = a := ⟨_, Circle.exp_arg _⟩
      rw [← hφ.class_hol_product hR α β hne hregα hne' hregβ ((hS _).1 hz),
        RayCurve.hol_eq_one_of_slit _ hY t, mul_one, hφ.class_hol_period]
    rw [Finset.sum_congr rfl hg, ← Finset.sum_smul, ← Int.cast_sum,
      sum_intersectionSign_eq_zero' hR α β hne hne' hY hregα htr S hS]
    simp [Gap.bracket]
    rfl
  refine ⟨c.word, d.word, hwordα k c, hwordβ l d, ?_⟩
  rw [RayCurve.sum_crossings (K := K) c d
      (fun s t h0 => hbad ⟨(Circle.exp s, Circle.exp t), Subtype.ext h0, rfl⟩) htr S
      (fun s t => (hS _).trans Subtype.ext_iff) g
      (fun i j => Finsupp.single (classMap e.symm.toMonoidHom
        (Gap.wordClass (c.word.rotate i ++ d.word.rotate j))) 1) fun i j s t hs ht he => ?_,
    ← sum_endLinking_eq_bracket K c.word d.word (fun i => c.height (i : ℕ))
      (fun i => d.height (i : ℕ)), Finsupp.mapDomain_finsetSum]
  · refine (Fintype.sum_equiv (finCongr c.length_word) _ _ fun i => ?_).symm
    rw [Finsupp.mapDomain_finsetSum]
    refine Fintype.sum_equiv (finCongr d.length_word) _ _ fun j => ?_
    rw [Finsupp.mapDomain_single, c.startEnd_word, c.lastEnd_word, d.startEnd_word,
      d.lastEnd_word, Finsupp.smul_single_one]
    rfl
  · have hαβ : α (Circle.exp s) = β (Circle.exp t) := Subtype.ext he
    rw [show g _ = _ from dif_pos hαβ, intersectionSign_eq_sign_planeDet,
      ← hφ.class_hol_product hR α β hne hregα hne' hregβ hαβ, c.hol_period i hs, d.hol_period j ht,
      ← map_mul R.toPi, FreeGroup.mul_mk, ← classMap_wordClass_eq hcomp]
    rfl

end GoldmanTuraev

end
