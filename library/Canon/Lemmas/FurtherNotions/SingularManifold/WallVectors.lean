import Canon.Lemmas.FurtherNotions.SingularManifold.Walls

/-!
# The vectors of the cut-open strata

Every point and vector of a cut-open stratum is given by exactly one tangent vector of the stratum
at a point of its core, and changing a small distance changes one coordinate.

## Main results

* `ConeMaps.CollarSystem.IsBody.cut_slide`: changing a small distance.
* `ConeMaps.CollarSystem.IsBody.injective_cut`: the tangent vector is determined.
* `ConeMaps.CollarSystem.IsBody.graphOf_eq`: the cut-open stratum is a stratum of a bordism with
  corners.
-/

open Bundle HigherBord Set Function Real

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

/-- A function applied to the first coordinates after one of them is changed. -/
theorem mapFirst_update {f : ℝ → ℝ} {c q : ℕ} {e : ℕ → ℝ} {t : ℝ} (h : q < c) :
    mapFirst f c (update e q t) = update (mapFirst f c e) q (f t) := by
  funext p
  by_cases hp : p = q
  · subst hp
    rw [mapFirst, if_pos h, update_self, update_self]
  · simp only [mapFirst, update_of_ne hp]

/-- An injective function applied to the first coordinates is injective. -/
theorem mapFirst_injective {f : ℝ → ℝ} (hf : Injective f) (c : ℕ) : Injective (mapFirst f c) := by
  intro e e' h
  funext q
  have hq := congrFun h q
  unfold mapFirst at hq
  split_ifs at hq with h1
  · exact hf hq
  · exact hq

/-- A changed coordinate of a vector is one of the sequence. -/
theorem extendZero_update {r : ℕ} (z : Fin r → ℝ) (p : Fin r) (t : ℝ) :
    extendZero r (update z p t) = update (extendZero r z) p t := by
  funext q
  by_cases hq : q = p
  · subst hq
    rw [update_self, extendZero, dif_pos p.2]
    exact update_self (β := fun _ => ℝ) _ _ _
  · rw [update_of_ne hq]
    unfold extendZero
    split_ifs with h
    · exact update_of_ne (β := fun _ => ℝ) (fun e => hq (congrArg Fin.val e)) _ _
    · rfl

/-- Stretching is injective. -/
theorem stretch_injective {a : ℝ} : Injective (stretch a) :=
  LeftInverse.injective (g := squeeze a) fun _ => squeeze_stretch

/-- The radial coordinates of a stratum are the first ones. -/
theorem radialCoord_lt_sub {k : ℕ} {i : Fin k} {j : ℕ} (h : j ≤ i) : radialCoord k i < k - j := by
  have := i.isLt
  unfold radialCoord
  omega

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ}

/-- Changing a small distance changes one coordinate of the point and of the vector. -/
theorem IsBody.cut_slide (B : C.IsBody r β) {i : Fin k} {j : Fin (k + 1)} (h : (j : ℕ) ≤ i)
    {w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)} (hw : C.height i j w.1 < C.a) {t : ℝ}
    (h0 : 0 < t) (ht : t < C.a) (b : ℝ) :
    C.cut β r j (tangentMap (𝓘(ℝ).prod (𝓡 (n - (j : ℕ)))) (𝓡 (n - (j : ℕ))) (C.slide i j)
      ⟨(t, w.1), (b, w.2)⟩) = (update (C.cut β r j w).1 (radialCoord k i) (stretch C.a t),
        update (C.cut β r j w).2 (radialCoord k i) b) := by
  have ha := C.pos
  refine Prod.ext ?_ ?_
  · show mapFirst (stretch C.a) (k - j) (C.profile β j (C.slide i j (t, w.1))) = _
    rw [cut, ← mapFirst_update (radialCoord_lt_sub h)]
    congr 1
    funext q
    by_cases hq : q = radialCoord k i
    · subst hq
      rw [B.profile_radial h, C.height_slide h (by linarith) h0 (by linarith), update_self,
        levelOff_of_le ha (by linarith)]
    · rw [update_of_ne hq]
      exact B.profile_slide h hw.le h0 ht.le hq
  · refine (congrArg (extendZero r) ((B.isProfile j).mfderiv_slide (C.isCollared j) (i := ⟨i, h⟩)
      hw h0 ht b w.2)).trans ?_
    exact extendZero_update _ _ _

/-- The radial coordinate of the point is the stretched distance. -/
theorem IsBody.cut_fst_radialCoord (B : C.IsBody r β) {i : Fin k} {j : Fin (k + 1)}
    (h : (j : ℕ) ≤ i) (w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)) :
    (C.cut β r j w).1 (radialCoord k i) = stretch C.a (levelOff C.a (C.height i j w.1)) := by
  rw [← B.profile_radial h]
  exact if_pos (radialCoord_lt_sub h)

/-- Near a wall the radial coordinate of the vector is the differential of the distance. -/
theorem IsBody.cut_snd_radialCoord (B : C.IsBody r β) {i : Fin k} {j : Fin (k + 1)}
    (h : (j : ℕ) ≤ i) {w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)}
    (hw : C.height i j w.1 < C.a) : (C.cut β r j w).2 (radialCoord k i) =
      mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (C.height i j) w.1 w.2 :=
  (dif_pos (radialCoord_lt.trans_le B.le)).trans
    ((B.isProfile j).mfderiv_pos (C.isCollared j) (i := ⟨i, h⟩) hw w.2)

/-- A tangent vector is determined by the point and vector of the cut-open stratum that it gives. -/
theorem IsBody.injective_cut (B : C.IsBody r β) (j : Fin (k + 1)) : Injective (C.cut β r j) := by
  rintro ⟨y, v⟩ ⟨y', v'⟩ h
  have h1 : C.profile β j y = C.profile β j y' :=
    mapFirst_injective stretch_injective _ (congrArg Prod.fst h)
  obtain rfl := (B.isProfile j).injective (funext fun p : Fin r => congrFun h1 p)
  have h2 := extendZero_injective r (congrArg Prod.snd h)
  exact congrArg (TotalSpace.mk y) ((B.isProfile j).immersive y h2)

/-- The cut-open stratum, parametrised by the tangent vectors of the stratum at the points of
`core`. -/
theorem IsBody.graphOf_eq (B : C.IsBody r β) (j : Fin (k + 1)) :
    IsProfile.graphOf n C.a (place B.le j) (C.coords β r j) (S.frame j) = C.graph β r j := by
  classical
  have ha := C.pos
  have H := C.isCollared j
  have P : IsProfile (n - (j : ℕ)) C.a (fun (i : Deeper k j) => C.height i j)
    (fun i => C.slide i j) (place B.le j) (C.coords β r j) := B.isProfile j
  have hpos : ∀ (i : Deeper k j) y, C.coords β r j y (place B.le j i) =
      levelOff C.a (C.height i j y) := fun i y => P.apply_pos i y
  have hplace : ∀ p : Fin r, (p : ℕ) < k - j → ∃ i, p = place B.le j i := fun p hp =>
    ⟨⟨⟨k - 1 - (p : ℕ), by omega⟩, by simp only; omega⟩, Fin.ext (by
      show (p : ℕ) = k - (k - 1 - (p : ℕ) + 1)
      omega)⟩
  have hnot : ∀ p : Fin r, ¬ (p : ℕ) < k - j → p ∉ range (place B.le j) := by
    rintro _ hp ⟨i, rfl⟩
    exact hp (radialCoord_lt_sub i.2)
  ext g
  constructor
  · rintro ⟨q, z, hz, hz0, rfl⟩
    let J : Finset (Deeper k j) := Finset.univ.filter fun i => z (place B.le j i) < C.a
    have hJ : ∀ i, i ∈ J ↔ z (place B.le j i) < C.a := fun i => by simp [J]
    have hlt : ∀ i ∈ J, C.height i j q.1 < C.a := fun i hi => by
      refine (P.apply_lt_iff H).1 ?_
      rcases hz.1 i with h | h
      · rw [← h, abs_of_nonneg (hz0 i)]
        exact (hJ i).1 hi
      · exact h.2
    obtain ⟨y, h1, h2⟩ := P.exists_slide H J q.1 (fun i => squeeze C.a (z (place B.le j i)))
      fun i hi => ⟨(hlt i hi).le, by linarith [half_le_squeeze (a := C.a) (hz0 i)],
        (squeeze_lt ((hJ i).1 hi)).le⟩
    have h3 : ∀ i ∉ J, z (place B.le j i) = C.coords β r j y (place B.le j i) := fun i hi => by
      rw [h2 _ fun i' hi' e => hi (by rwa [P.injective_pos e])]
      rcases hz.1 i with h | h
      · rw [← h, abs_of_nonneg (hz0 i)]
      · exact absurd ((hJ i).2 (lt_of_abs_lt h.1)) hi
    have hy : IsOver C.a (place B.le j) (C.coords β r j y) z := by
      refine ⟨fun i => ?_, fun p hp => ?_⟩
      · by_cases hi : i ∈ J
        · rw [h1 i hi, abs_of_nonneg (hz0 i)]
          exact Or.inr ⟨(hJ i).1 hi, squeeze_lt ((hJ i).1 hi)⟩
        · rw [← h3 i hi]
          exact Or.inl (abs_of_nonneg (hz0 i))
      · rw [h2 p fun i _ e => hp ⟨i, e.symm⟩]
        exact hz.2 p hp
    obtain ⟨v, hv⟩ := P.exists_mfderiv_eq H hz hy hz0 q.2
    have hF := P.apply_eq H (B.frame_eq j) J (x := y) (y := q.1) (u := v) (v := q.2) (fun i hi => by
      refine ⟨(P.apply_lt_iff H).1 ?_, hlt i hi⟩
      rw [h1 i hi]
      exact squeeze_lt ((hJ i).1 hi)) (fun p hp => h2 p hp) hv
    refine ⟨⟨y, v⟩, fun i hi => ?_, ?_⟩
    · refine (le_levelOff_iff ha (by linarith)).1 ?_
      rw [← hpos ⟨i, hi⟩]
      by_cases hi' : (⟨i, hi⟩ : Deeper k j) ∈ J
      · rw [h1 _ hi']
        exact half_le_squeeze (hz0 _)
      · rw [← h3 _ hi']
        linarith [not_lt.1 fun h => hi' ((hJ _).2 h)]
    · have e1 : extendZero r z = mapFirst (stretch C.a) (k - j) (C.profile β j y) := by
        funext p
        by_cases hp : p < r
        · obtain ⟨p, rfl⟩ : ∃ p' : Fin r, p = p' := ⟨⟨p, hp⟩, rfl⟩
          rw [extendZero, dif_pos hp, mapFirst]
          split_ifs with hpk
          · obtain ⟨i, rfl⟩ := hplace p hpk
            show z (place B.le j i) = stretch C.a (C.coords β r j y (place B.le j i))
            by_cases hi : i ∈ J
            · rw [h1 i hi, stretch_squeeze]
            · rw [← h3 i hi, stretch_of_le (not_lt.1 fun h => hi ((hJ i).2 h))]
          · exact hy.2 p (hnot p hpk)
        · have hk := B.le
          rw [extendZero, dif_neg hp, mapFirst, if_neg (by omega),
            B.profile_eq_zero_of_le (not_lt.1 hp)]
      refine Prod.ext (Prod.ext (Prod.ext e1 rfl) (Prod.ext ?_ rfl)) hF.symm
      exact congrArg (extendZero r) hv.symm
  · rintro ⟨w, hw, rfl⟩
    have h1 : ∀ i : Deeper k j, mapFirst (stretch C.a) (k - j) (C.profile β j w.1)
        (place B.le j i) = stretch C.a (C.coords β r j w.1 (place B.le j i)) := fun i =>
      if_pos (radialCoord_lt_sub i.2)
    have h2 : ∀ i : Deeper k j, C.a / 2 ≤ C.coords β r j w.1 (place B.le j i) := fun i => by
      rw [hpos]
      exact (le_levelOff_iff ha (by linarith)).2 (hw i.1 i.2)
    have h3 : ∀ i : Deeper k j, 0 ≤ mapFirst (stretch C.a) (k - j) (C.profile β j w.1)
        (place B.le j i) := fun i => by
      rw [h1]
      exact le_min (by linarith [h2 i]) (by linarith [h2 i])
    refine ⟨w, fun p => mapFirst (stretch C.a) (k - j) (C.profile β j w.1) p, ⟨fun i => ?_,
      fun p hp => ?_⟩, h3, ?_⟩
    · rw [abs_of_nonneg (h3 i), h1]
      rcases lt_or_ge (C.coords β r j w.1 (place B.le j i)) C.a with h | h
      · exact Or.inr ⟨min_lt_of_left_lt h, h⟩
      · exact Or.inl (stretch_of_le h)
    · exact if_neg fun hpk => hp ((hplace p hpk).imp fun _ => Eq.symm)
    · have e1 : mapFirst (stretch C.a) (k - j) (C.profile β j w.1) =
          extendZero r fun p => mapFirst (stretch C.a) (k - j) (C.profile β j w.1) p := by
        funext p
        have hk := B.le
        unfold extendZero
        split_ifs with hp
        · rfl
        · exact (if_neg (by omega)).trans (B.profile_eq_zero_of_le (not_lt.1 hp))
      exact Prod.ext (Prod.ext (Prod.ext e1 rfl) rfl) rfl

end ConeMaps.CollarSystem

end CobordismSingularities
