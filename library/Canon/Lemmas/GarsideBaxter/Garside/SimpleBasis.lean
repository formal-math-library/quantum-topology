import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Frame
import Canon.Lemmas.GarsideBaxter.Garside.AdaptedFamily
import Canon.Lemmas.GarsideBaxter.Garside.EllipticFrame
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Frame
import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteShelling
import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-!
# Simple systems of the elements of an affine interval

Let `c` be the product of an ordering of the indices of an irreducible affine Coxeter matrix.
Every element of `[1, c]` has a reduced factorisation in whose roots the positive root of every
reflection below it has nonnegative coefficients. It is the increasing factorisation for the
axial key with the horizontal letters replaced by the simple system of their product, which is
that of a finite parabolic subsystem after a power of `c`.

* `GarsideBaxter.exists_horizontal_simpleFactorization`: the simple system of a horizontal element.
* `GarsideBaxter.exists_simpleBasis`: that of every element.
-/

open scoped NNReal

namespace GarsideBaxter

open CoxeterSystem Module Submodule Retraction

/-- A list sorted by the sign of a function splits into its positive, zero and negative parts. -/
theorem exists_eq_append_of_pairwise_sign {α : Type*} (d : α → ℝ) : ∀ L : List α,
    (L.Pairwise fun a b => (0 < d b → 0 < d a) ∧ (d a < 0 → d b < 0)) →
      ∃ P R I : List α, L = P ++ (R ++ I) ∧ (∀ t ∈ P, 0 < d t) ∧ (∀ t ∈ R, d t = 0) ∧
        ∀ t ∈ I, d t < 0
  | [], _ => ⟨[], [], [], by simp⟩
  | t :: L, h => by
    obtain ⟨ht, hL⟩ := List.pairwise_cons.1 h
    obtain ⟨P, R, I, rfl, hP, hR, hI⟩ := exists_eq_append_of_pairwise_sign d L hL
    rcases lt_trichotomy (d t) 0 with h0 | h0 | h0
    · have hneg : ∀ a ∈ P ++ (R ++ I), d a < 0 := fun a ha => (ht a ha).2 h0
      exact ⟨[], [], t :: (P ++ (R ++ I)), by simp, by simp, by simp,
        List.forall_mem_cons.2 ⟨h0, hneg⟩⟩
    · obtain rfl : P = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha =>
        ((ht a (List.mem_append_left _ ha)).1 (hP a ha)).ne' h0
      exact ⟨[], t :: R, I, by simp, by simp, List.forall_mem_cons.2 ⟨h0, hR⟩, hI⟩
    · exact ⟨t :: P, R, I, by simp, List.forall_mem_cons.2 ⟨h0, hP⟩, hR, hI⟩

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- A horizontal element has a reduced factorisation with obtuse roots in whose cone lie the
positive roots of their span. -/
theorem exists_horizontal_simpleFactorization {h : M.Group} (hh : IsHorizontalElement M l h) :
    ∃ Q, IsReducedFactorization M.toCoxeterSystem h Q ∧
      (∀ t ∈ Q, eulerForm M l (nullVector M) (positiveRoot M t) = 0) ∧
      (Q.Pairwise fun s t => eulerForm M l (positiveRoot M s) (positiveRoot M t) ≤ 0) ∧
      ∀ x, IsRoot M x → 0 ≤ x → x ∈ span ℝ (positiveRoot M '' {t | t ∈ Q}) →
        x ∈ span ℝ≥0 (positiveRoot M '' {t | t ∈ Q}) := by
  classical
  set c := M.toCoxeterSystem.wordProd l with hc
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨k, s, hks⟩ := exists_conj_mem_belowParabolic hM hl hmem hh.1 fun h' =>
    hh.not_complement hl hmem hM ⟨complement_mem_reflectionInterval hh.1, h'⟩
  set T : Set B := {s}ᶜ
  have : Finite (M.restrict T).Group :=
    finite_restrict_group hM ((Set.ne_univ_iff_exists_notMem _).2 ⟨s, by simp [T]⟩)
  rw [belowParabolic_eq_image hl hmem hker T] at hks
  obtain ⟨w, hw, hwh⟩ := hks
  have hlen := (reflectionLength_restrictHom_of_mem hl hmem hker T hw).1
  rw [hwh, reflectionLength_conj] at hlen
  have hl' := nodup_restrictList T hl
  have hmem' : ∀ a : T, a ∈ restrictList T l := fun a => (mem_restrictList T).2 (hmem a)
  obtain ⟨ts, ⟨hts, hinc⟩, -⟩ :=
    (hasLeastFirst_reflectionKey hl' hmem').existsUnique_increasing hw
  let f : (M.restrict T).Group →* M.Group :=
    (MulAut.conj (c ^ (-k))).toMonoidHom.comp (M.toCoxeterSystem.restrictHom T)
  let ψ : (T → ℝ) →ₗ[ℝ] (B → ℝ) := M.titsRepresentation (c ^ (-k)) ∘ₗ extendRoot T
  have hf : ∀ r, f r = c ^ (-k) * M.toCoxeterSystem.restrictHom T r * (c ^ (-k))⁻¹ := fun _ => rfl
  have hred : IsReducedFactorization M.toCoxeterSystem h (ts.map f) := by
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
      rw [hf]
      exact ((isReflection_restrictHom_iff M T).2 (hts.isReflection r hr')).conj _
    · rw [← map_list_prod, hts.prod_eq, hf, hwh, hc]
      group
    · rw [List.length_map, hts.length_eq, hlen]
  -- the roots of the new letters are the images of the simple roots of the subsystem
  have hroot : ∀ r ∈ ts,
      eulerForm M l (nullVector M) (positiveRoot M (f r)) = 0 ∧
        positiveRoot M (f r) = ψ (positiveRoot (M.restrict T) r) := by
    intro r hr
    obtain ⟨hβ, hβp, hβe⟩ := positiveRoot_spec (hts.isReflection r hr)
    have hext := (isRoot_extendRoot_iff M T).2 hβ
    have hext0 : 0 ≤ extendRoot T (positiveRoot (M.restrict T) r) := fun b => by
      by_cases hb : b ∈ T
      · rw [show b = ((⟨b, hb⟩ : T) : B) from rfl, extendRoot_coe]
        exact hβp _
      · rw [extendRoot_of_notMem T _ hb, Pi.zero_apply]
    have he : reflectionOf M (ψ (positiveRoot (M.restrict T) r)) = f r := by
      rw [hf, LinearMap.comp_apply, reflectionOf_titsRepresentation hext,
        ← restrictHom_reflectionOf M T hβ, hβe]
    have hd : eulerForm M l (nullVector M) (positiveRoot M (f r)) = 0 :=
      hh.2 (hred.isReflectionBelow (List.mem_map_of_mem hr)).positiveRoot_mem_intervalSpace
    obtain ⟨hα, -, hαe⟩ := positiveRoot_spec (hred.isReflection _ (List.mem_map_of_mem hr))
    have hd' : eulerForm M l (nullVector M) (extendRoot T (positiveRoot (M.restrict T) r)) = 0 := by
      rw [← defect_coxeter_zpow hl hmem (-k)]
      rcases (reflectionOf_eq_iff (hext.apply _) hα).1 (he.trans hαe.symm) with e | e
      · exact e ▸ hd
      · simpa [e] using hd
    refine ⟨hd, ?_⟩
    rw [← he]
    exact positiveRoot_reflectionOf (hext.apply _)
      (nonneg_coxeter_zpow_apply hM hl hmem hext hext0 hd' (-k))
  refine ⟨ts.map f, hred, List.forall_mem_map.2 fun r hr => (hroot r hr).1, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_map.1 hinc).imp_of_mem fun {a b} ha hb hab => ?_
    rw [(hroot a ha).2, (hroot b hb).2]
    simp only [ψ, LinearMap.comp_apply]
    rw [hc, eulerForm_coxeter_zpow hl hmem, eulerForm_extendRoot M T hmem]
    obtain ⟨ha1, ha2, -⟩ := positiveRoot_spec (hts.isReflection a ha)
    obtain ⟨hb1, hb2, -⟩ := positiveRoot_spec (hts.isReflection b hb)
    exact (eulerForm_sign_of_rootKey_lt hl' hmem'
      (fun v => eq_zero_of_coxeter_eq_self (M.restrict T) hl' hmem') ha1 ha2 hb1 hb2 hab).1
  · intro x hx hxp hxs
    have himg : positiveRoot M '' {t | t ∈ ts.map f} =
        ψ '' (positiveRoot (M.restrict T) '' {t | t ∈ ts}) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
        exact ⟨_, ⟨r, hr, rfl⟩, ((hroot r hr).2).symm⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        exact ⟨f r, List.mem_map_of_mem hr, (hroot r hr).2⟩
    have hdx : eulerForm M l (nullVector M) x = 0 :=
      (span_le (p := LinearMap.ker (eulerForm M l (nullVector M)))).2 (by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
        exact (hroot r hr).1) hxs
    rw [himg, span_image] at hxs
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hxs
    have hy : extendRoot T z = M.titsRepresentation (c ^ k) (ψ z) := by
      simp only [ψ, LinearMap.comp_apply]
      rw [← End.mul_apply, ← map_mul, ← zpow_add, add_neg_cancel, zpow_zero, map_one,
        End.one_apply]
    have hzr : IsRoot (M.restrict T) z := (isRoot_extendRoot_iff M T).1 (hy ▸ hx.apply _)
    have hzp : 0 ≤ z := fun t => by
      rw [Pi.zero_apply, ← extendRoot_coe T z t, hy]
      exact nonneg_coxeter_zpow_apply hM hl hmem hx hxp hdx k t
    have hzw : z ∈ intervalSpace (M.restrict T) w := by
      rw [hts.intervalSpace_eq hl' hmem' finrank_ker_cartanForm_le_one hw]
      exact hz
    obtain ⟨e, he, hsum⟩ := exists_nonneg_sum_of_mem_intervalSpace hl' hmem' hw hts hinc hzr hzp hzw
    rw [himg, ← hsum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ (⟨e i, he i⟩ : ℝ≥0)
      (subset_span ⟨_, ⟨ts.get i, ts.get_mem i, rfl⟩, rfl⟩)

include hM hl hmem in
/-- Every element of the interval has a reduced factorisation whose roots are an adapted
family. -/
theorem exists_isAdaptedFamily {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) :
    ∃ L, IsReducedFactorization M.toCoxeterSystem u L ∧
      IsAdaptedFamily M l fun i : Fin L.length => positiveRoot M (L.get i) := by
  classical
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨sgn, tie, hax, hfirst⟩ := exists_axialOrder hM hl hmem
  obtain ⟨L₀, ⟨hL₀, hinc⟩, -⟩ := hfirst.existsUnique_increasing hu
  set key := atomKey (vertIndex M l) tie
  set d : M.Group → ℝ := fun t => eulerForm M l (nullVector M) (positiveRoot M t) with hd
  set c := M.toCoxeterSystem.wordProd l
  -- the classes order the keys
  have hclass : ∀ {a b}, IsReflectionBelow M.toCoxeterSystem c a →
      IsReflectionBelow M.toCoxeterSystem c b → (0 < d a ∧ d b ≤ 0) ∨ (0 ≤ d a ∧ d b < 0) →
      key a < key b := by
    intro a b ha hb hab
    rcases lt_trichotomy (key a) (key b) with h | h | h
    · exact h
    · obtain rfl := hax.injOn ha hb h
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    · have h' := hax.sign_mono b a hb ha h
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h'.1 h1) h2.not_gt
      · exact absurd (h'.2 h2) h1.not_gt
  have hbc₀ : ∀ t ∈ L₀, IsReflectionBelow M.toCoxeterSystem c t := fun t ht =>
    (hL₀.isReflectionBelow ht).of_mem hu
  obtain ⟨P, R, I, hL₀eq, hP, hR, hI⟩ := exists_eq_append_of_pairwise_sign d L₀
    ((List.pairwise_map.1 hinc).imp_of_mem fun {a b} ha hb hab =>
      hax.sign_mono a b (hbc₀ a ha) (hbc₀ b hb) hab)
  subst hL₀eq
  obtain ⟨hRI, hR'⟩ : IsReducedFactorization M.toCoxeterSystem (R ++ I).prod (R ++ I) ∧
      IsReducedFactorization M.toCoxeterSystem R.prod R :=
    ⟨hL₀.of_append.2, hL₀.of_append.2.of_append.1⟩
  -- the product of the horizontal letters is horizontal
  have hh : IsHorizontalElement M l R.prod := by
    have hu' : (R ++ I).prod ∈ reflectionInterval M.toCoxeterSystem c := by
      refine mem_reflectionInterval_right (a := P.prod)
        (by rwa [← List.prod_append, hL₀.prod_eq]) ?_
      rw [← List.prod_append, hL₀.prod_eq, ← hL₀.of_append.1.length_eq, ← hRI.length_eq,
        ← List.length_append, hL₀.length_eq]
    have hR'' : R.prod ∈ reflectionInterval M.toCoxeterSystem c := by
      refine mem_reflectionInterval_left (b := I.prod) (by rwa [← List.prod_append]) ?_
      rw [← List.prod_append, ← hR'.length_eq, ← hRI.of_append.2.length_eq,
        ← List.length_append, hRI.length_eq]
    refine ⟨hR'', ?_⟩
    rw [hR'.intervalSpace_eq hl hmem hker hR'', span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact hR t ht
  obtain ⟨Q, hQ, hQd, hQu, hQc⟩ := exists_horizontal_simpleFactorization hM hl hmem hh
  have hL : IsReducedFactorization M.toCoxeterSystem u (P ++ (Q ++ I)) :=
    ⟨fun t ht => by
      simp only [List.mem_append] at ht
      rcases ht with ht | ht | ht
      · exact hL₀.isReflection t (by simp [ht])
      · exact hQ.isReflection t ht
      · exact hL₀.isReflection t (by simp [ht]),
    by rw [← hL₀.prod_eq]; simp [hQ.prod_eq],
    by rw [← hL₀.length_eq]; simp [hQ.length_eq, hR'.length_eq]⟩
  have hbc : ∀ t ∈ P ++ (Q ++ I), IsReflectionBelow M.toCoxeterSystem c t := fun t ht =>
    (hL.isReflectionBelow ht).of_mem hu
  -- the letters increase, except among the horizontal ones, which are obtuse
  have hrel : (P ++ (Q ++ I)).Pairwise fun a b => (key a < key b ∧ ¬(d a = 0 ∧ d b = 0)) ∨
      (d a = 0 ∧ d b = 0 ∧ eulerForm M l (positiveRoot M a) (positiveRoot M b) ≤ 0) := by
    have hinc' := List.pairwise_map.1 hinc
    rw [List.pairwise_append, List.pairwise_append] at hinc'
    obtain ⟨hPP, ⟨-, hII, -⟩, hPI⟩ := hinc'
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨hPP.imp_of_mem fun {a b} ha _ h => Or.inl ⟨h, fun e => (hP a ha).ne' e.1⟩,
      ⟨hQu.imp_of_mem fun {a b} ha hb h => Or.inr ⟨hQd a ha, hQd b hb, h⟩,
        hII.imp_of_mem fun {a b} ha _ h => Or.inl ⟨h, fun e => (hI a ha).ne e.1⟩,
        fun a ha b hb => Or.inl ⟨hclass (hbc a (by simp [ha])) (hbc b (by simp [hb]))
          (Or.inr ⟨(hQd a ha).ge, hI b hb⟩), fun e => (hI b hb).ne e.2⟩⟩,
      fun a ha b hb => Or.inl ⟨?_, fun e => (hP a ha).ne' e.1⟩⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact hclass (hbc a (by simp [ha])) (hbc b (by simp [hb])) (Or.inl ⟨hP a ha, (hQd b hb).le⟩)
    · exact hPI a ha b (List.mem_append_right _ hb)
  set L := P ++ (Q ++ I)
  have hget : ∀ i j : Fin L.length, i < j →
      (key (L.get i) < key (L.get j) ∧ ¬(d (L.get i) = 0 ∧ d (L.get j) = 0)) ∨
      (d (L.get i) = 0 ∧ d (L.get j) = 0 ∧
        eulerForm M l (positiveRoot M (L.get i)) (positiveRoot M (L.get j)) ≤ 0) :=
    List.pairwise_iff_get.1 hrel
  refine ⟨L, hL,
    { isRoot := fun i => (positiveRoot_spec (hL.isReflection _ (L.get_mem i))).1
      nonneg := fun i => (positiveRoot_spec (hL.isReflection _ (L.get_mem i))).2.1
      triangular := List.pairwise_iff_get.1 (hL.pairwise_positiveRoot hl hmem hker hu)
      upper := fun i j hij => ?_
      sorted := fun i j hij => ?_
      cut := fun x hx hxp hxd => ?_
      horizontal := fun x hx hxp _ hxs => ?_ }⟩
  · rcases hget i j hij with ⟨h, hne⟩ | h
    · exact (hax.vertical _ _ (hbc _ (L.get_mem i)) (hbc _ (L.get_mem j)) h hne).1
    · exact h.2.2
  · rcases hget i j hij with ⟨h, -⟩ | ⟨h1, h2, -⟩
    · exact hax.sign_mono _ _ (hbc _ (L.get_mem i)) (hbc _ (L.get_mem j)) h
    · exact ⟨fun h => absurd h2 h.ne', fun h => absurd h1 h.ne⟩
  · set z := reflectionOf M x with hzdef
    have hzroot : positiveRoot M z = x := positiveRoot_reflectionOf hx hxp
    have hz : IsReflectionBelow M.toCoxeterSystem c z :=
      isReflectionBelow_of_defect_ne_zero hM hl hmem (isReflection_reflectionOf hx)
        (by rwa [hzroot])
    have hzd : d z ≠ 0 := by simpa only [hd, hzroot] using hxd
    refine ⟨fun i => key z ≤ key (L.get i), fun i j hi hij => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rcases hget i j hij with ⟨h, -⟩ | ⟨h1, h2, -⟩
      · exact hi.trans h.le
      · rcases hzd.lt_or_gt with hneg | hpos
        · exact absurd hi (hclass (hbc _ (L.get_mem i)) hz (Or.inr ⟨h1.ge, hneg⟩)).not_ge
        · exact (hclass hz (hbc _ (L.get_mem j)) (Or.inl ⟨hpos, h2.le⟩)).le
    · rcases hi.lt_or_eq with h | h
      · have := (hax.vertical _ _ hz (hbc _ (L.get_mem i)) h fun e => hzd e.1).2
        rwa [hzroot] at this
      · rw [← hax.injOn hz (hbc _ (L.get_mem i)) h, hzroot, hx.eulerForm_self M hmem]
        exact zero_le_one
    · have := (hax.vertical _ _ (hbc _ (L.get_mem i)) hz (not_le.1 hi) fun e => hzd e.2).2
      rwa [hzroot] at this
  · have hsub : (fun i : Fin L.length => positiveRoot M (L.get i)) ''
        {i | eulerForm M l (nullVector M) (positiveRoot M (L.get i)) = 0} ⊆
        positiveRoot M '' {t | t ∈ Q} := by
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨L.get i, ?_, rfl⟩
      rcases List.mem_append.1 (L.get_mem i) with h | h
      · exact absurd hi (hP _ h).ne'
      · rcases List.mem_append.1 h with h | h
        · exact h
        · exact absurd hi (hI _ h).ne
    have hx' : x ∈ span ℝ≥0 (Set.range fun i : Fin L.length => positiveRoot M (L.get i)) := by
      refine span_mono ?_ (hQc x hx hxp (span_mono hsub hxs))
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨i, hi⟩ := List.get_of_mem (show t ∈ L by simp [L, ht.out])
      exact ⟨i, by simp only [hi]⟩
    obtain ⟨e, he⟩ := (mem_span_range_iff_exists_fun ℝ≥0).1 hx'
    exact ⟨fun i => e i, fun i => (e i).2, he⟩

include hM hl hmem in
/-- **Simple systems.** Every element of the interval has a reduced factorisation in whose roots
the positive root of every reflection below it has nonnegative coefficients. -/
theorem exists_simpleBasis {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) :
    ∃ L, IsReducedFactorization M.toCoxeterSystem u L ∧
      ∀ t, IsReflectionBelow M.toCoxeterSystem u t →
        ∃ d : Fin L.length → ℝ, 0 ≤ d ∧
          ∑ i, d i • positiveRoot M (L.get i) = positiveRoot M t := by
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨L, hL, hg⟩ := exists_isAdaptedFamily hM hl hmem hu
  refine ⟨L, hL, fun t ht => ?_⟩
  obtain ⟨hx, hxp, -⟩ := positiveRoot_spec ht.isReflection
  have hrange : intervalSpace M u =
      span ℝ (Set.range fun i : Fin L.length => positiveRoot M (L.get i)) := by
    rw [hL.intervalSpace_eq hl hmem hker hu, ← Set.range_list_get L, ← Set.range_comp]
    rfl
  have hcoeff : ∀ y ∈ intervalSpace M u,
      ∃ c : Fin L.length → ℝ, ∑ i, c i • positiveRoot M (L.get i) = y := fun y hy => by
    rw [hrange] at hy
    exact (mem_span_range_iff_exists_fun ℝ).1 hy
  obtain ⟨c, hc⟩ := hcoeff _ ht.positiveRoot_mem_intervalSpace
  refine ⟨c, ?_, hc⟩
  by_cases hd : eulerForm M l (nullVector M) (positiveRoot M t) = 0
  swap
  · exact hg.coeff_nonneg_of_vertical hmem hx hxp hd hc
  obtain ⟨L', hL'⟩ := exists_isReducedFactorization M.toCoxeterSystem (t * u)
  have hcons := ht.cons hL'
  by_cases hv : ∃ p ∈ L', eulerForm M l (nullVector M) (positiveRoot M p) ≠ 0
  · obtain ⟨p, hp, hpd⟩ := hv
    obtain ⟨hpr, hpp, -⟩ := positiveRoot_spec (hL'.isReflection p hp)
    obtain ⟨e, he⟩ := hcoeff _
      (hcons.isReflectionBelow (List.mem_cons_of_mem t hp)).positiveRoot_mem_intervalSpace
    exact hg.coeff_nonneg_of_horizontal hM hl hmem hx hxp hd hc hpr hpp hpd he
      ((List.pairwise_cons.1 (hcons.pairwise_positiveRoot hl hmem hker hu)).1 p hp)
  · push Not at hv
    -- then the whole subspace is horizontal
    have hker' : intervalSpace M u ≤ LinearMap.ker (eulerForm M l (nullVector M)) := by
      rw [hcons.intervalSpace_eq hl hmem hker hu, span_le]
      rintro _ ⟨s, hs, rfl⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact hd
      · exact hv s hs
    have hall : ∀ i, eulerForm M l (nullVector M) (positiveRoot M (L.get i)) = 0 := fun i =>
      hker' (hL.isReflectionBelow (L.get_mem i)).positiveRoot_mem_intervalSpace
    obtain ⟨e, he, hsum⟩ := hg.horizontal _ hx hxp hd (by
      rw [← hc]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (subset_span ⟨i, hall i, rfl⟩))
    have := hg.coeff_eq_zero hmem (c := e - c)
      (by simpa [sub_smul, sub_eq_zero] using hsum.trans hc.symm)
    rwa [sub_eq_zero.1 this] at he

end GarsideBaxter
