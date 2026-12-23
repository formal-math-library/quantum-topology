/-
Curls, bigons and triangles in cubes of circles given by permutations.
-/
import Canon.Lemmas.Khovanov.CableBound.CubeRank
import Canon.Lemmas.Khovanov.BigonMatching
import Canon.Lemmas.KhovanovR3.TriangleReduced

/-!
# The moves of Reidemeister on cubes given by permutations

The cancellations of a curl, of a bigon and of a triangle in a cube of circles, read on the ranks
of `KhovanovB.PermCube.rank`: a bigon and a triangle keep the rank in every bidegree, a curl
moves the bidegree by `(1, 3)` up or down.

## Main results

* `KhovanovB.PermCube.rank_eq_of_isBigon`
* `KhovanovB.PermCube.rank_eq_of_isCurl_false`, `KhovanovB.PermCube.rank_eq_of_isCurl_true`
* `KhovanovB.PermCube.rank_eq_of_isTrianglePair`
-/

namespace KhovanovB

open Function Equiv CubeCommutes ReidemeisterII CubeFace

namespace PermCube

variable {n m : ℕ} (C : PermCube n) (C' : PermCube m)

/-- The number of crossings of the large cube smoothed by `1` in a state of a face. -/
theorem height_ext {j : Fin n → Fin m} {ext : (Fin n → Bool) → Fin m → Bool}
    (hj : Injective j) (hext : ∀ s c, ext s (j c) = s c) (S : Finset (Fin m))
    (hS : ∀ c', c' ∈ S ↔ ∀ c, j c ≠ c') (s : Fin n → Bool) :
    height (ext s) = height s + ((S.filter fun c' => ext s c' = true).card : ℤ) := by
  unfold height
  rw [← Nat.cast_add]
  congr 1
  rw [← Finset.card_image_of_injective (Finset.univ.filter fun c => s c = true) hj,
    ← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro c' h1 h2
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h1
      exact (hS _).1 (Finset.mem_filter.1 h2).1 c rfl)]
  congr 1
  ext c'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, hS]
  by_cases h : ∃ c, j c = c'
  · obtain ⟨c, rfl⟩ := h
    refine ⟨fun hc => Or.inl ⟨c, by rwa [hext] at hc, rfl⟩, ?_⟩
    rintro (⟨c₁, h1, h2⟩ | ⟨-, h2⟩)
    · rw [hext, ← hj h2]; exact h1
    · exact h2
  · refine ⟨fun hc => Or.inr ⟨fun c hcc => h ⟨c, hcc⟩, hc⟩, ?_⟩
    rintro (⟨c, -, h2⟩ | ⟨-, h2⟩)
    · exact absurd ⟨c, h2⟩ h
    · exact h2

variable {C C'}

/-- The labels of a lift: those of the small generator and the spectator. -/
theorem sum_lift {j : Fin n → Fin m} {ext : (Fin n → Bool) → Fin m → Bool} {φ : C.Pt → C'.Pt}
    {O : Set C'.Pt} (hF : IsFace C.circ C.fst C.snd C'.circ C'.fst C'.snd j ext φ O) {ℓ : Bool}
    {x : C.Gen} {x' : C'.Gen} (h : Lift C.circ C'.circ ext φ O ℓ x x') :
    (∀ _ : O = ∅, ∑ a, weight (x'.2 a) = ∑ a, weight (x.2 a)) ∧
      (O.Nonempty → ∑ a, weight (x'.2 a) = ∑ a, weight (x.2 a) + weight ℓ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun hO => ?_, fun hO => ?_⟩
  · refine KhovanovR3.GenMatches.sum_label (φ := id) (φ' := φ) C.circ_surjective C'.circ_surjective
      ⟨⟨fun z => ⟨z, rfl⟩, fun z => ?_, fun y₁ y₂ => ?_⟩, h2⟩ weight
    · obtain ⟨y, hy⟩ := hF.cover x.1 z (by rw [hO]; exact Set.notMem_empty z)
      exact ⟨y, by rw [h1]; exact hy⟩
    · rw [h1]; exact (hF.iff x.1 y₁ y₂).symm
  · classical
    obtain ⟨w₀, hw₀⟩ := hO
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (C'.circ x'.1 w₀)), h3 w₀ hw₀, add_comm]
    congr 1
    symm
    refine Finset.sum_bij (fun a _ => C'.circ x'.1 (φ (surjInv (hF.surj x.1) a))) (fun a _ => ?_)
      (fun a _ b _ hab => ?_) (fun b hb => ?_) (fun a _ => ?_)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      rw [h1]
      exact fun h => hF.circ_ne x.1 hw₀ _ h.symm
    · rw [h1, hF.iff, surjInv_eq (hF.surj x.1), surjInv_eq (hF.surj x.1)] at hab
      exact hab
    · obtain ⟨z, rfl⟩ := C'.circ_surjective x'.1 b
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hb
      have hzO : z ∉ O := fun hz => hb (by rw [h1]; exact ((hF.spect x.1 w₀ hw₀ z).2 hz).symm)
      obtain ⟨y, hy⟩ := hF.cover x.1 z hzO
      refine ⟨C.circ x.1 y, Finset.mem_univ _, ?_⟩
      rw [h1, hy, hF.iff, surjInv_eq (hF.surj x.1)]
    · rw [h2, surjInv_eq (hF.surj x.1)]

/-- **A bigon keeps the rank.** -/
theorem rank_eq_of_isBigon {j : Fin n → Fin m} {ext : (Fin n → Bool) → Fin m → Bool}
    {φ : C.Pt → C'.Pt} {a b : Fin m} {W : Set C'.Pt} {A B : C'.Pt} (hm : m = n + 2)
    (hB : IsBigon C'.circ C'.fst C'.snd a b W A B)
    (hF : IsFace C.circ C.fst C.snd C'.circ C'.fst C'.snd j ext φ ∅)
    (hFa : ∀ s, ext s a = false) (hFb : ∀ s, ext s b = true)
    (hcases : ∀ c', c' = a ∨ c' = b ∨ ∃ c, j c = c') (hne : ∀ c, j c ≠ a ∧ j c ≠ b) (i k : ℤ) :
    C'.rank i k = C.rank i k := by
  classical
  obtain ⟨e, -, -, -, -, hlift, hd1, hd2, hoff, hW, hz1, hz2⟩ :=
    exists_matching_of_isBigon hB hF hFa hFb hcases (fun s c => C.mergeOrSplit)
      (fun s c => C'.mergeOrSplit) C.isCubeIncidence C'.isCubeIncidence mul₂_comm comul₂_comm
      isUnital (fun _ _ _ => rfl)
  rw [rank, MatrixRank.rank_eq_of_matching C'.mat C'.mat_mul_self C'.deg C'.raises e (fun _ => 1)
    (fun x y => ?_) C.mat (fun w w' => ?_), rank]
  · congr 1
    funext w
    have h1 : height (e (Sum.inr (Sum.inr w))).1 = height w.1 + 1 := by
      rw [(hlift w).1, height_ext hF.inj hF.ext_apply {a, b} (fun c' => ?_) w.1]
      · rw [Finset.filter_insert, Finset.filter_singleton, if_neg (by simp [hFa]),
          if_pos (hFb _), Finset.card_singleton]
        rfl
      · constructor
        · intro hc c
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact (hne c).1
          · rw [Finset.mem_singleton.1 hc]; exact (hne c).2
        · intro hc
          rcases hcases c' with rfl | rfl | ⟨c, rfl⟩
          · simp
          · simp
          · exact absurd rfl (hc c)
    have h2 := (sum_lift hF (hlift w)).1 rfl
    refine Prod.ext ?_ ?_ <;> simp only [deg, h1, h2, hm] <;> push_cast <;> ring
  · by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, Units.val_one]
      rcases x with T | T
      · exact hd1 T
      · exact hd2 T
    · rw [if_neg hxy]; exact hoff x y hxy
  · rw [hW w w', Finset.sum_eq_zero fun x _ => ?_, sub_zero]
    rcases x with T | T
    · rw [hz1 w T, zero_mul, zero_mul]
    · rw [hz2 T w', mul_zero]

/-- **A curl whose small circle appears with the smoothing `0`.** -/
theorem rank_eq_of_isCurl_false {j : Fin n → Fin m} {κ : Fin m}
    {ext : Bool → (Fin n → Bool) → Fin m → Bool} {φ : C.Pt → C'.Pt} {W : Set C'.Pt}
    {Z : C'.Pt} (hm : m = n + 1)
    (hC : IsCurl C.circ C.fst C.snd C'.circ C'.fst C'.snd j κ ext φ W Z false) (i k : ℤ) :
    C'.rank i k = C.rank (i + 1) (k + 3) := by
  classical
  obtain ⟨e, -, -, hlift, hd, hoff, hW, hz⟩ := IsCurl.exists_matching_false
    (fun s c => C'.mergeOrSplit) hC (fun s c => C.mergeOrSplit) C.isCubeIncidence C'.isCubeIncidence
      mul₂_comm comul₂_comm
      isUnital (fun _ _ _ => rfl)
  rw [rank, MatrixRank.rank_eq_of_matching C'.mat C'.mat_mul_self C'.deg C'.raises e (fun _ => 1)
    (fun x y => ?_) C.mat (fun w w' => ?_),
    MatrixRank.rank_eq_of_equiv C.mat _ C.mat C.deg (Equiv.refl _) (fun _ _ => rfl) (-1) (-3)
    (fun w => ?_), rank, sub_neg_eq_add, sub_neg_eq_add]
  · have hF := IsCurl.faceO (fun s c => C'.mergeOrSplit) hC
    have h1 : height (e (Sum.inr (Sum.inr w))).1 = height w.1 := by
      rw [(hlift w).1, height_ext hC.face.inj (hC.ext_j false) {κ} (fun c' => ?_) w.1]
      · rw [Finset.filter_singleton, if_neg (by simp [hC.ext_κ])]
        simp
      · constructor
        · intro hc c; rw [Finset.mem_singleton.1 hc]; exact hC.j_ne c
        · intro hc
          rcases hC.cases c' with rfl | ⟨c, rfl⟩
          · simp
          · exact absurd rfl (hc c)
    have h2 := (sum_lift hF (hlift w)).2 hC.nonempty
    simp only [show weight true = -1 from rfl] at h2
    refine Prod.ext ?_ ?_
    · simp only [deg, Equiv.refl_apply, h1, hm]
      push_cast
      ring
    · simp only [deg, Equiv.refl_apply, h1, hm]
      erw [h2]
      push_cast
      ring
  · by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl, Units.val_one]; exact hd x
    · rw [if_neg hxy]; exact hoff x y hxy
  · rw [hW w w', Finset.sum_eq_zero fun x _ => ?_, sub_zero]
    rw [hz x w', mul_zero]

/-- **A curl whose small circle appears with the smoothing `1`.** -/
theorem rank_eq_of_isCurl_true {j : Fin n → Fin m} {κ : Fin m}
    {ext : Bool → (Fin n → Bool) → Fin m → Bool} {φ : C.Pt → C'.Pt} {W : Set C'.Pt}
    {Z : C'.Pt} (hm : m = n + 1)
    (hC : IsCurl C.circ C.fst C.snd C'.circ C'.fst C'.snd j κ ext φ W Z true) (i k : ℤ) :
    C'.rank i k = C.rank (i - 1) (k - 3) := by
  classical
  obtain ⟨e, -, -, hlift, hd, hoff, hW, hz⟩ := IsCurl.exists_matching_true
    (fun s c => C'.mergeOrSplit) hC (fun s c => C.mergeOrSplit) C.isCubeIncidence C'.isCubeIncidence
      mul₂_comm comul₂_comm
      isUnital (fun _ _ _ => rfl)
  rw [rank, MatrixRank.rank_eq_of_matching C'.mat C'.mat_mul_self C'.deg C'.raises e (fun _ => 1)
    (fun x y => ?_) C.mat (fun w w' => ?_),
    MatrixRank.rank_eq_of_equiv C.mat _ C.mat C.deg (Equiv.refl _) (fun _ _ => rfl) 1 3
    (fun w => ?_), rank]
  · have hF := IsCurl.faceO (fun s c => C'.mergeOrSplit) hC
    have h1 : height (e (Sum.inr (Sum.inr w))).1 = height w.1 + 1 := by
      rw [(hlift w).1, height_ext hC.face.inj (hC.ext_j true) {κ} (fun c' => ?_) w.1]
      · rw [Finset.filter_singleton, if_pos (hC.ext_κ _ _), Finset.card_singleton]
        rfl
      · constructor
        · intro hc c; rw [Finset.mem_singleton.1 hc]; exact hC.j_ne c
        · intro hc
          rcases hC.cases c' with rfl | ⟨c, rfl⟩
          · simp
          · exact absurd rfl (hc c)
    have h2 := (sum_lift hF (hlift w)).2 hC.nonempty
    simp only [show weight false = 1 from rfl] at h2
    refine Prod.ext ?_ ?_
    · simp only [deg, Equiv.refl_apply, h1, hm]
      push_cast
      ring
    · simp only [deg, Equiv.refl_apply, h1, hm]
      erw [h2]
      push_cast
      ring
  · by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl, Units.val_one]; exact hd x
    · rw [if_neg hxy]; exact hoff x y hxy
  · rw [hW w w', Finset.sum_eq_zero fun x _ => ?_, sub_zero]
    rw [hz w x, zero_mul, zero_mul]

/-- **A triangle keeps the rank.** -/
theorem rank_eq_of_isTrianglePair {D D' : PermCube n} {Y : Type*} {k₁ k₂ k₃ : Fin n} {b₃ : Bool}
    {W : Set D.Pt} {W' : Set D'.Pt} {φ : Y → D.Pt} {φ' : Y → D'.Pt}
    (hP : KhovanovR3.IsTrianglePair D.circ D.fst D.snd D'.circ D'.fst D'.snd k₁ k₂ k₃ b₃ W W'
      φ φ') (i k : ℤ) :
    D.rank i k = D'.rank i k := by
  classical
  have hs1 : ∀ s c, ((CubeCommutes.edgeSign (n := n) s c : ℤ) : ZMod 2) = 1 := edgeSign_cast
  obtain ⟨e, e', β, u, hM, hM', hu, hgm, hst, hred, -⟩ :=
    hP.exists_matchings (Λ := ZMod 2) mul₂_comm comul₂_comm isUnital
      (sgn := CubeCommutes.edgeSign)
      (fun s c => by unfold CubeCommutes.edgeSign; rw [← mul_pow]; simp)
      (fun s c c' hne hc hc' => CubeCommutes.edgeSign_antisymm s hne hc hc')
      (inc := fun x y => D.mat x y) (inc' := fun x y => D'.mat x y)
      (by simpa only [hs1] using D.isCubeIncidence)
      (by simpa only [hs1] using D'.isCubeIncidence)
  have hu2 : ∀ w, (u w : ZMod 2) = 1 := fun w => by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (hu w) with h | h <;> rw [h] <;> decide
  rw [rank, rank, MatrixRank.rank_eq_of_matching D.mat D.mat_mul_self D.deg D.raises e (fun _ => 1)
    (fun x y => ?_) (Matrix.of fun w w' => KhovanovR3.redMatrix (fun x y => D.mat x y) e w.1 w'.1)
    (fun w w' => ?_),
    MatrixRank.rank_eq_of_matching D'.mat D'.mat_mul_self D'.deg D'.raises e' (fun _ => 1)
    (fun x y => ?_) (Matrix.of fun w w' => KhovanovR3.redMatrix (fun x y => D'.mat x y) e' w.1 w'.1)
    (fun w w' => ?_)]
  · symm
    rw [MatrixRank.rank_eq_of_equiv (Matrix.of fun w w' =>
        KhovanovR3.redMatrix (fun x y => D'.mat x y) e' w.1 w'.1) _
      (Matrix.of fun w w' => KhovanovR3.redMatrix (fun x y => D.mat x y) e w.1 w'.1)
      (fun w => D.deg (e (Sum.inr (Sum.inr w)))) β (fun w w' => ?_) 0 0 (fun w => ?_),
      sub_zero, sub_zero]
    · simp [hred, hu2]
    · rw [hM.rest, hM'.rest, add_zero, add_zero]
      have h1 : height (β w).1.1 = height w.1.1 := by
        rw [hst]
        split
        · rfl
        · unfold height
          congr 1
          refine Finset.card_bij' (fun c _ => Equiv.swap k₁ k₂ c) (fun c _ => Equiv.swap k₁ k₂ c)
            ?_ ?_ ?_ ?_ <;> simp
      have h2 := KhovanovR3.GenMatches.sum_label D.circ_surjective D'.circ_surjective (hgm w) weight
      exact Prod.ext (by simp only [deg, h1]) (by simp only [deg, h1, h2])
  · by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, Units.val_one]
      exact (hM'.inc_matched hP.tri' D'.isCubeIncidence isUnital x).trans (by cases x <;> rfl)
    · rw [if_neg hxy]; exact hM'.inc_offdiag hP.tri' D'.isCubeIncidence isUnital hxy
  · simp only [Matrix.of_apply, KhovanovR3.redMatrix, KhovanovR3.zig, hM'.rest]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hM'.inc_matched hP.tri' D'.isCubeIncidence isUnital x]
    cases x <;> simp [KhovanovR3.matchSign]
  · by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, Units.val_one]
      exact (hM.inc_matched hP.tri D.isCubeIncidence isUnital x).trans (by cases x <;> rfl)
    · rw [if_neg hxy]; exact hM.inc_offdiag hP.tri D.isCubeIncidence isUnital hxy
  · simp only [Matrix.of_apply, KhovanovR3.redMatrix, KhovanovR3.zig, hM.rest]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hM.inc_matched hP.tri D.isCubeIncidence isUnital x]
    cases x <;> simp [KhovanovR3.matchSign]

end PermCube

end KhovanovB
