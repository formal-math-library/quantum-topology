import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Complement
import Canon.Lemmas.GarsideBaxter.AffineKPiOne.FrameOfKey
import Canon.Lemmas.GarsideBaxter.Artin.Affine.HorizontalFinite
import Canon.Lemmas.GarsideBaxter.Artin.Affine.Index
import Canon.Lemmas.GarsideBaxter.Artin.Shelling

/-!
# The frame of an affine Coxeter element

For an ordering `l` of the indices of an irreducible affine Coxeter matrix, with product `c`, the
key that orders the vertical reflections by their index, the positive indices first and the others
last, with the horizontal reflections in between, is an axial order of the interval `[1, c]`.
Hence `[1, c]` carries a frame whose window consists of the reflections `t_s`.

* `GarsideBaxter.exists_axialOrder`: the axial order.
* `GarsideBaxter.exists_affineFrame`: the frame, with being near as a condition on the window.
-/

namespace GarsideBaxter

open Module Retraction

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- The three classes of reflections, by index, key and defect. -/
theorem atomKey_cases (tie : M.Group → ℤ) {t : M.Group} (ht : M.toCoxeterSystem.IsReflection t) :
    (∃ n, vertIndex M l t = some n ∧ atomKey (vertIndex M l) tie t = toLex (0, n) ∧ 0 < n ∧
        0 < eulerForm M l (nullVector M) (positiveRoot M t)) ∨
      (atomKey (vertIndex M l) tie t = toLex (1, tie t) ∧
        eulerForm M l (nullVector M) (positiveRoot M t) = 0) ∨
      ∃ n, vertIndex M l t = some n ∧ atomKey (vertIndex M l) tie t = toLex (2, n) ∧ n ≤ 0 ∧
        eulerForm M l (nullVector M) (positiveRoot M t) < 0 := by
  rcases h : vertIndex M l t with _ | n
  · refine Or.inr (Or.inl ⟨by simp [atomKey, h], by_contra fun h0 => ?_⟩)
    have := (vertIndex_isSome_iff hM hl hmem ht).2 h0
    rw [h] at this
    exact Bool.false_ne_true this
  · obtain ⟨m, s, -, -, hroot⟩ := exists_vertIndex_eq hM hl hmem h
    have hd := defect_orbitRoot_pos hM hl hmem m s
    by_cases hn : 0 < n
    · rw [if_pos hn] at hroot
      exact Or.inl ⟨n, rfl, by simp [atomKey, h, hn], hn, by rwa [hroot]⟩
    · rw [if_neg hn] at hroot
      exact Or.inr (Or.inr ⟨n, rfl, by simp [atomKey, h, hn], not_lt.1 hn, by
        rw [hroot, map_neg]; linarith⟩)

include hM hl hmem in
/-- The key of the index with a suitable tie breaker on the horizontal reflections is an axial
order of `[1, c]`. -/
theorem isAxialOrder_atomKey {sgn : M.Group → ℝ} {tie : M.Group → ℤ}
    (hsgn : ∀ t, sgn t = 1 ∨ sgn t = -1)
    (htie : Set.InjOn tie
      {t | IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) t ∧
        eulerForm M l (nullVector M) (positiveRoot M t) = 0})
    (hhor : ∀ s t, IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) s →
      eulerForm M l (nullVector M) (positiveRoot M s) = 0 →
      IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) t →
      eulerForm M l (nullVector M) (positiveRoot M t) = 0 → tie s < tie t →
        (eulerForm M l (sgn s • positiveRoot M s) (sgn t • positiveRoot M t) ≤ 0 ∧
          0 ≤ eulerForm M l (sgn t • positiveRoot M t) (sgn s • positiveRoot M s)) ∨
        sgn t • positiveRoot M t - sgn s • positiveRoot M s ∈
          Submodule.span ℝ {nullVector M}) :
    IsAxialOrder M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) (eulerForm M l)
      (eulerForm M l (nullVector M)) (nullVector M) (positiveRoot M) sgn
      (atomKey (vertIndex M l) tie) where
  injOn s hs t ht he := by
    rcases atomKey_cases hM hl hmem tie hs.isReflection with
        ⟨n, hn, ks, hn0, -⟩ | ⟨ks, hn0⟩ | ⟨n, hn, ks, hn0, -⟩ <;>
      rcases atomKey_cases hM hl hmem tie ht.isReflection with
        ⟨m, hm, kt, hm0, -⟩ | ⟨kt, hm0⟩ | ⟨m, hm, kt, hm0, -⟩ <;>
      simp only [ks, kt, toLex_inj, Prod.mk.injEq] at he <;>
      first
        | omega
        | exact htie ⟨hs, hn0⟩ ⟨ht, hm0⟩ he.2
        | exact eq_of_vertIndex_eq hM hl hmem hn (he.2 ▸ hm)
  apply_self t ht := (positiveRoot_spec ht.isReflection).1.eulerForm_self M hmem
  apply_delta v := eulerForm_nullVector_right hmem v
  sgn_eq t _ := hsgn t
  root_inj s t hs ht := eq_of_positiveRoot_eq_or_eq_neg hs.isReflection ht.isReflection
  sign_mono s t hs ht h := by
    rcases atomKey_cases hM hl hmem tie hs.isReflection with
        ⟨n, -, ks, -, hd⟩ | ⟨ks, hd⟩ | ⟨n, -, ks, -, hd⟩ <;>
      rcases atomKey_cases hM hl hmem tie ht.isReflection with
        ⟨m, -, kt, -, hd'⟩ | ⟨kt, hd'⟩ | ⟨m, -, kt, -, hd'⟩ <;>
      simp only [ks, kt, Prod.Lex.toLex_lt_toLex] at h <;>
      first
        | exact ⟨fun h1 => by linarith, fun h1 => by linarith⟩
        | omega
  vertical s t hs ht h hne := by
    rcases atomKey_cases hM hl hmem tie hs.isReflection with
        ⟨n, hn, ks, hn0, -⟩ | ⟨ks, hn0⟩ | ⟨n, hn, ks, hn0, -⟩ <;>
      rcases atomKey_cases hM hl hmem tie ht.isReflection with
        ⟨m, hm, kt, hm0, -⟩ | ⟨kt, hm0⟩ | ⟨m, hm, kt, hm0, -⟩ <;>
      simp only [ks, kt, Prod.Lex.toLex_lt_toLex] at h <;>
      try omega
    -- two positive indices
    · obtain ⟨i, a, -, rfl, ha⟩ := exists_vertIndex_eq hM hl hmem hn
      obtain ⟨j, b, -, rfl, hb⟩ := exists_vertIndex_eq hM hl hmem hm
      rw [ha, hb, if_pos hn0, if_pos hm0]
      exact eulerForm_orbitRoot_of_lt hM hl hmem (orbit_lt_of_index_lt hmem (by omega))
    -- a positive index and a horizontal root
    · obtain ⟨i, a, -, rfl, ha⟩ := exists_vertIndex_eq hM hl hmem hn
      rw [ha, if_pos hn0]
      obtain ⟨hβ, hp, -⟩ := positiveRoot_spec ht.isReflection
      exact eulerForm_orbitRoot_of_horizontal hM hl hmem hβ hp hm0 i a
    -- a positive and a nonpositive index
    · obtain ⟨i, a, -, rfl, ha⟩ := exists_vertIndex_eq hM hl hmem hn
      obtain ⟨j, b, -, rfl, hb⟩ := exists_vertIndex_eq hM hl hmem hm
      rw [ha, hb, if_pos hn0, if_neg (not_lt.2 hm0)]
      obtain ⟨h1, h2⟩ := eulerForm_orbitRoot_of_lt hM hl hmem
        (orbit_lt_of_index_lt hmem (hm0.trans_lt hn0))
      simp only [map_neg, LinearMap.neg_apply]
      exact ⟨neg_nonpos.2 h2, neg_nonneg.2 h1⟩
    · exact absurd ⟨hn0, hm0⟩ hne
    -- a horizontal root and a nonpositive index
    · obtain ⟨j, b, -, rfl, hb⟩ := exists_vertIndex_eq hM hl hmem hm
      rw [hb, if_neg (not_lt.2 hm0)]
      obtain ⟨hα, hp, -⟩ := positiveRoot_spec hs.isReflection
      obtain ⟨h1, h2⟩ := eulerForm_orbitRoot_of_horizontal hM hl hmem hα hp hn0 j b
      simp only [map_neg, LinearMap.neg_apply]
      exact ⟨neg_nonpos.2 h2, neg_nonneg.2 h1⟩
    -- two nonpositive indices
    · obtain ⟨i, a, -, rfl, ha⟩ := exists_vertIndex_eq hM hl hmem hn
      obtain ⟨j, b, -, rfl, hb⟩ := exists_vertIndex_eq hM hl hmem hm
      rw [ha, hb, if_neg (not_lt.2 hn0), if_neg (not_lt.2 hm0)]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      exact eulerForm_orbitRoot_of_lt hM hl hmem (orbit_lt_of_index_lt hmem (by omega))
  horizontal s t hs ht h hd hd' := by
    have key : ∀ {r}, M.toCoxeterSystem.IsReflection r →
        eulerForm M l (nullVector M) (positiveRoot M r) = 0 →
        atomKey (vertIndex M l) tie r = toLex (1, tie r) := fun hr h0 => by
      rcases atomKey_cases hM hl hmem tie hr with
        ⟨_, -, -, -, hd⟩ | ⟨hk, -⟩ | ⟨_, -, -, -, hd⟩
      exacts [absurd h0 hd.ne', hk, absurd h0 hd.ne]
    simp only [key hs.isReflection hd, key ht.isReflection hd', Prod.Lex.toLex_lt_toLex] at h
    exact hhor s t hs hd ht hd' (by omega)
  triangular u hu L hL := hL.pairwise_positiveRoot hl hmem
    (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) hu
  mem_span u hu L hL s hs := by
    rw [← hL.intervalSpace_eq hl hmem (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) hu]
    exact hs.positiveRoot_mem_intervalSpace

include hM hl hmem in
/-- The reflections below `c`, with the key of their index and a suitable tie breaker on the
horizontal ones, are in an axial order in which every interval has a least first reflection. -/
theorem exists_axialOrder :
    ∃ (sgn : M.Group → ℝ) (tie : M.Group → ℤ),
      IsAxialOrder M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) (eulerForm M l)
        (eulerForm M l (nullVector M)) (nullVector M) (positiveRoot M) sgn
        (atomKey (vertIndex M l) tie) ∧
      HasLeastFirst M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)
        (atomKey (vertIndex M l) tie) := by
  classical
  have hH := finite_isReflectionBelow_horizontal hM hl hmem
  obtain ⟨sgn, tie, hsgn, htie, hfield⟩ :=
    exists_horizontal_tie hM hl hmem hH fun t ht => ⟨ht.1.isReflection, ht.2⟩
  have hax := isAxialOrder_atomKey hM hl hmem hsgn htie fun s t hs hd ht hd' =>
    hfield s ⟨hs, hd⟩ t ⟨ht, hd'⟩
  have hfirst : HasLeastFirst M.toCoxeterSystem
      (M.toCoxeterSystem.wordProd l) (atomKey (vertIndex M l) tie) := by
    refine hax.hasLeastFirst (fun t ht hd => ?_) hH fun t ht hd => ?_
    · rcases atomKey_cases hM hl hmem tie ht.isReflection with
        ⟨n, -, kt, -, -⟩ | ⟨-, h0⟩ | ⟨_, -, -, -, h0⟩
      · refine (finite_vertIndex_range hM hl hmem 0 n).subset fun s ⟨hs, hk⟩ => ?_
        rcases atomKey_cases hM hl hmem tie hs.isReflection with
            ⟨m, hm, ks, hm0, -⟩ | ⟨ks, -⟩ | ⟨m, hm, ks, hm0, -⟩ <;>
          simp only [ks, kt, Prod.Lex.toLex_le_toLex] at hk <;>
          try omega
        exact ⟨m, hm, hm0.le, by omega⟩
      · exact absurd h0 hd.ne'
      · exact absurd h0 hd.not_gt
    · rcases atomKey_cases hM hl hmem tie ht.isReflection with
        ⟨_, -, -, -, h0⟩ | ⟨-, h0⟩ | ⟨n, -, kt, -, -⟩
      · exact absurd h0 hd.not_gt
      · exact absurd h0 hd.ne
      · refine (finite_vertIndex_range hM hl hmem n 0).subset fun s ⟨hs, hk⟩ => ?_
        rcases atomKey_cases hM hl hmem tie hs.isReflection with
            ⟨m, hm, ks, hm0, -⟩ | ⟨ks, -⟩ | ⟨m, hm, ks, hm0, -⟩ <;>
          simp only [ks, kt, Prod.Lex.toLex_le_toLex] at hk <;>
          try omega
        exact ⟨m, hm, by omega, hm0⟩
  exact ⟨sgn, tie, hax, hfirst⟩

include hM hl hmem in
/-- **The frame of an affine Coxeter element**: the top is `c`, the length is the reflection
length, and an element of the interval is near exactly when some `t_s` is below it. -/
theorem exists_affineFrame :
    ∃ F : Frame M.Group, F.w = M.toCoxeterSystem.wordProd l ∧
      F.len = reflectionLength M.toCoxeterSystem ∧
      ∀ x, F.Near x ↔ ∃ s, IsReflectionBelow M.toCoxeterSystem x (windowReflection M l s) := by
  classical
  obtain ⟨sgn, tie, hax, hfirst⟩ := exists_axialOrder hM hl hmem
  have hN : 0 < l.length := List.length_pos_of_mem (hmem hM.1.nonempty.some)
  refine ⟨frameOfKey M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) l.length (vertIndex M l) tie
    hN hfirst
    (fun u hu t L hL hinc s hs => hax.key_le_last hu hL hinc hs)
    (fun r _ => vertIndex_conj hM hl hmem r) (fun L hL => ?_), rfl, rfl, fun x => ?_⟩
  · have hne : nullVector M ≠ 0 := fun h0 =>
      (nullVector_pos hM hM.1.nonempty.some).ne' (congrFun h0 _)
    obtain ⟨t, ht, htd⟩ :=
      exists_eulerForm_delta_ne_zero (ker_cartanForm_eq_span_nullVector hM) hl hmem hne hL
    exact ⟨t, ht, (vertIndex_isSome_iff hM hl hmem (hL.isReflection t ht)).2 htd⟩
  have hwin : ∀ s, reflectionOf M (orbitRoot M l 0 s) = windowReflection M l s := fun s => by
    simp [windowReflection, orbitRoot]
  constructor
  · rintro ⟨n, ⟨r, h1, h2, hn⟩, h0, hN'⟩
    obtain ⟨m, s, hms, rfl⟩ := exists_of_vertIndex_eq hM hl hmem hn
    have hN'' : (l.idxOf s : ℤ) + 1 + l.length * m ≤ l.length := hN'
    have hs : (l.idxOf s : ℤ) < l.length := by
      exact_mod_cast List.idxOf_lt_length_iff.2 (hmem s)
    obtain rfl : m = 0 := by
      rcases lt_trichotomy m 0 with hlt | he | hgt
      · nlinarith
      · exact he
      · nlinarith
    exact ⟨s, hwin s ▸ hms ▸ isReflectionBelow_iff_length.2 ⟨h1, h2⟩⟩
  · rintro ⟨s, hs⟩
    refine ⟨l.idxOf s + 1, ⟨windowReflection M l s, (isReflectionBelow_iff_length.1 hs).1,
      (isReflectionBelow_iff_length.1 hs).2, ?_⟩, by omega, ?_⟩
    · rw [← hwin]
      exact (vertIndex_reflectionOf hM hl hmem 0 s).trans (by simp)
    · have := List.idxOf_lt_length_iff.2 (hmem s)
      change (l.idxOf s : ℤ) + 1 ≤ (l.length : ℤ)
      omega

end GarsideBaxter
