import Canon.Lemmas.JonesRep.JointStep
import Canon.Lemmas.JonesRep.SeedTenJoint

/-!
# Five strands from the sector `3` on four strands

For `r = 10` the image of the braid group on four strands is not dense in all sectors of the
path model: only the sector `3` is dense. This file shows that this is enough on five strands:
if the sector `3` on four strands is dense, then all sectors on five strands are dense
(`JonesRep.jointDense_five`).

On five strands the sector `4` has blocks of `3` and at most `1` walks and is treated as in the
general induction step. The sector `2` has a block of `2` walks, on which nothing is known, and
a dense block of `3` walks; the two walks of the first block are absorbed one at a time by
`JonesRep.linked_of_col_isolated`. The sectors `2` and `4` are separated by a family that comes
from the sector `3` on four strands and is fixed by the last braid matrix in the sector `4`.

The sector `3` on four strands has three walks. It is dense as soon as the joint Lie algebra
contains the traceless skew-Hermitian matrices supported on the two walks that are not back at
the vertex `1` after two steps (`JonesRep.sectorDense_four_three_of_block`): the third walk is
absorbed by a conjugation with the second braid matrix.
-/

namespace JonesRep

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {r n s ℓ : ℕ}

/-! ### Five strands from the sector `3` on four strands -/

/-- The vertices of a walk in the first block of the decomposition by the last step. -/
theorem vertex_pathSuccEquiv_symm_inl_of_lt (h0 : 0 < s) (hr : s < r) (q : Path r n (s - 1))
    {j : ℕ} (hj : j < n + 1) :
    ((pathSuccEquiv r n s h0 hr).symm (Sum.inl q)).vertex j = q.vertex j :=
  vertex_snoc q ⟨s, hr⟩ _ hj

/-- The vertices of a walk in the second block of the decomposition by the last step. -/
theorem vertex_pathSuccEquiv_symm_inr_of_lt (h0 : 0 < s) (hr : s < r) (q : Path r n (s + 1))
    {j : ℕ} (hj : j < n + 1) :
    ((pathSuccEquiv r n s h0 hr).symm (Sum.inr q)).vertex j = q.vertex j :=
  vertex_snoc q ⟨s, hr⟩ _ hj

/-- On four strands all sectors other than `1` are dense as soon as the sector `3` is. -/
theorem sectorDense_four_of_ne_one (hr : 5 ≤ r) (h : SectorDense r 4 3) {ℓ : ℕ} (hℓ : ℓ ≠ 1) :
    SectorDense r 4 ℓ := by
  by_cases h3 : ℓ = 3
  · subst h3
    exact h
  · apply sectorDense_of_card_le_one
    rcases Nat.lt_or_ge ℓ 4 with h4 | h4
    · have : Fintype.card (Path r 4 ℓ) = 0 := by
        by_contra hne
        have := (card_path_ne_zero_iff (by omega) 4 ℓ).1 hne
        omega
      omega
    · exact card_path_le_one (by omega) h4

/-- The sector `2` on five strands, from the sector `3` on four strands: the two walks of the
first block are absorbed one by one. -/
theorem mem_sectorImage_five_two (hr : 5 ≤ r) (h : SectorDense r 4 3)
    {Z : Matrix (Path r 5 2) (Path r 5 2) ℂ} (hZ : Zᴴ = -Z) (hZt : Z.trace = 0) :
    Z ∈ sectorImage r 5 ⟨2, by omega⟩ := by
  have h2r : 2 < r := by omega
  have hL : LieClosed (sectorImage r 5 ⟨2, h2r⟩) := lieClosed_sectorImage _
  have hT : ∀ j ∈ highWalks r 3 2, ∀ k ∈ highWalks r 3 2, j ≠ k →
      Linked (sectorImage r 5 ⟨2, h2r⟩) j k :=
    fun j hj k hk hjk => linked_high (m := 3) (by omega) h2r h hj hk hjk
  have h3 : 3 ≤ (highWalks r 3 2).card := by
    rw [card_highWalks (by omega) h2r]
    exact three_le_card_path hr (n := 4) (ℓ := 3) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have key : ∀ P : Path r 5 2, P ∉ highWalks r 3 2 → ∀ l ∈ highWalks r 3 2,
      Linked (sectorImage r 5 ⟨2, h2r⟩) P l := by
    intro P hPT
    have hP4 : P.vertex 4 + 1 = 2 := notMem_highWalks.1 hPT
    have hPm : P.vertex 3 = 2 := by
      have h1 : P.vertex 3 + 1 = P.vertex 4 ∨ P.vertex 4 + 1 = P.vertex 3 :=
        P.vertex_step (by omega : 3 < 5)
      have h2 := P.vertex_ne_zero (by omega : 3 < 5 + 1)
      omega
    obtain ⟨Q, hPQ, hQv⟩ := exists_agree_vertex_eq (m := 3) P hPm (x := 3) (by omega) (by omega)
      (Or.inr rfl)
    have hQT : Q ∈ highWalks r 3 2 := mem_highWalks.2 hQv
    obtain ⟨Q₂, hQ₂T, hQ₂Q, -⟩ := exists_mem_ne_ne h3 Q Q
    have hPQne : P ≠ Q := fun e => hPT (e ▸ hQT)
    have hPQ₂ : P ≠ Q₂ := fun e => hPT (e ▸ hQ₂T)
    have hQm : Q.vertex 3 = 2 := by
      rw [← hPQ.vertex_eq (by omega : 3 ≠ 3 + 1)]
      exact hPm
    have hD := (hT Q hQT Q₂ hQ₂T (Ne.symm hQ₂Q)).suD_mem hL (Ne.symm hQ₂Q)
    have hW := conj_last_mem_sectorImage (m := 3) h2r hD
    have hWs := conjTranspose_of_mem_sectorImage hW
    have hne := conj_suD_last_apply_ne_zero_right (m := 3) (by omega : 2 ≤ r) (Ne.symm hQ₂Q)
      hPQne hPQ₂ hPQ hQm
    refine linked_of_col_isolated hL hT h3 hW hWs hPT hQT hne (fun a haT haP => ?_)
    refine conj_suD_last_apply_eq_zero (m := 3) (fun e => haT (e ▸ hQT))
      (fun e => haT (e ▸ hQ₂T)) (fun haQ => haP ?_)
    have ha4 : a.vertex 4 + 1 = 2 := notMem_highWalks.1 haT
    exact (Path.Agree.trans haQ hPQ.symm).eq (show a.vertex 4 = P.vertex 4 by omega)
  have all : ∀ j k, j ≠ k → Linked (sectorImage r 5 ⟨2, h2r⟩) j k := by
    intro j k hjk
    by_cases hj : j ∈ highWalks r 3 2 <;> by_cases hk : k ∈ highWalks r 3 2
    · exact hT j hj k hk hjk
    · exact (key k hk j hj).symm
    · exact key j hj k hk
    · obtain ⟨l, hl, -, -⟩ := exists_mem_ne_ne h3 j k
      exact (key j hj l hl).trans hL (fun e => hj (e ▸ hl)) (fun e => hk (e ▸ hl)) hjk
        (key k hk l hl).symm
  exact mem_of_linked hL (T := Finset.univ) (fun j _ k _ hjk => all j k hjk) hZ hZt
    (fun a b _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

/-- On five strands every sector is the image of the joint Lie algebra, if the sector `3` on
four strands is dense. -/
theorem exists_mem_jointSu_five (hr : 5 ≤ r) (h : SectorDense r 4 3) (s : Fin r)
    {Z : Matrix (Path r 5 s) (Path r 5 s) ℂ} (hZ : Zᴴ = -Z) (hZt : Z.trace = 0) :
    ∃ X ∈ jointSu r 5, X s = Z := by
  obtain ⟨s, hsr⟩ := s
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · subst h0
    refine ⟨0, (jointSu r 5).zero_mem, ?_⟩
    have : IsEmpty (Path r 5 0) :=
      ⟨fun p => p.vertex_ne_zero (Nat.lt_succ_self _) p.vertex_last⟩
    exact Subsingleton.elim _ _
  by_cases h2 : s = 2
  · subst h2
    exact mem_sectorImage_five_two hr h hZ hZt
  · refine mem_sectorImage_of_bridge (m := 3) (by omega) h0 hsr
      (sectorDense_four_of_ne_one hr h (by omega)) (sectorDense_four_of_ne_one hr h (by omega))
      (fun ha hb => ?_) hZ hZt
    have ha' := (card_path_ne_zero_iff (by omega) 4 (s - 1)).1 ha
    have hb' := (card_path_ne_zero_iff (by omega) 4 (s + 1)).1 hb
    have hs4 : s = 4 := by omega
    subst hs4
    have c3 : 3 ≤ Fintype.card (Path r 4 3) :=
      three_le_card_path hr le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨show 2 ≤ Fintype.card (Path r 4 3) by omega, ?_, Or.inr (Or.inl c3)⟩
    exact Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero
      ((card_path_ne_zero_iff (by omega) 3 4).2 (by omega)))

/-- On five strands, if the sector `3` on four strands is dense, some family of the joint Lie
algebra vanishes in the sector `4` and not in the sector `2`. -/
theorem exists_apply_four_eq_zero_of_five (hr : 5 ≤ r) (h : SectorDense r 4 3) :
    ∃ X ∈ jointSu r 5, X ⟨2, by omega⟩ ≠ 0 ∧ X ⟨4, by omega⟩ = 0 := by
  have h2r : 2 < r := by omega
  have h3r : 3 < r := by omega
  have h4r : 4 < r := by omega
  have c2 : 1 < Fintype.card (Path r 3 2) :=
    two_le_card_path hr le_rfl (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u₁⟩ : Nonempty (Path r 3 2) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨u₂, hu⟩ := Fintype.exists_ne_of_one_lt_card c2 u₁
  obtain ⟨w₁, hw₁⟩ : ∃ w : Path r 4 3, w = (pathSuccEquiv r 3 3 (by omega) h3r).symm (Sum.inl u₁) :=
    ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w : Path r 4 3, w = (pathSuccEquiv r 3 3 (by omega) h3r).symm (Sum.inl u₂) :=
    ⟨_, rfl⟩
  have hw : w₁ ≠ w₂ := by
    rw [hw₁, hw₂]
    intro e
    exact hu (Sum.inl.inj ((pathSuccEquiv r 3 3 (by omega) h3r).symm.injective e)).symm
  have hv₁ : w₁.vertex 3 = 2 := by
    rw [hw₁]
    exact vertex_pathSuccEquiv_symm_inl (by omega) h3r u₁
  have hv₂ : w₂.vertex 3 = 2 := by
    rw [hw₂]
    exact vertex_pathSuccEquiv_symm_inl (by omega) h3r u₂
  have hTmem : jointSucc (Pi.single (⟨3, h3r⟩ : Fin r) (suD w₁ w₂) : JointAlg r 4) ∈
      jointSu r 5 :=
    jointSucc_mem_jointSu (h h3r _ (suD_conjTranspose w₁ w₂) (suD_trace w₁ w₂))
  have hT2 : jointSucc (Pi.single (⟨3, h3r⟩ : Fin r) (suD w₁ w₂) : JointAlg r 4) ⟨2, h2r⟩ =
      suD ((pathSuccEquiv r 4 2 (by omega) h2r).symm (Sum.inr w₁))
        ((pathSuccEquiv r 4 2 (by omega) h2r).symm (Sum.inr w₂)) :=
    jointSucc_single_suD_succ (m := 3) (s := 2) (by omega) h3r w₁ w₂
  have hT4 : jointSucc (Pi.single (⟨3, h3r⟩ : Fin r) (suD w₁ w₂) : JointAlg r 4) ⟨4, h4r⟩ =
      suD ((pathSuccEquiv r 4 4 (by omega) h4r).symm (Sum.inl w₁))
        ((pathSuccEquiv r 4 4 (by omega) h4r).symm (Sum.inl w₂)) :=
    jointSucc_single_suD_pred (m := 3) (s := 4) (by omega) h4r w₁ w₂
  refine ⟨jointBraid r 5 ⟨3, by omega⟩ *
      jointSucc (Pi.single (⟨3, h3r⟩ : Fin r) (suD w₁ w₂) : JointAlg r 4) *
      star (jointBraid r 5 ⟨3, by omega⟩) -
      jointSucc (Pi.single (⟨3, h3r⟩ : Fin r) (suD w₁ w₂) : JointAlg r 4),
    (jointSu r 5).sub_mem (jointSu_conj _ hTmem) hTmem, ?_, ?_⟩
  · show braidMatrix r 5 2 ⟨3, by omega⟩ *
        jointSucc (Pi.single (⟨3, h3r⟩ : Fin r) (suD w₁ w₂) : JointAlg r 4) ⟨2, h2r⟩ *
        star (braidMatrix r 5 2 ⟨3, by omega⟩) -
      jointSucc (Pi.single (⟨3, h3r⟩ : Fin r) (suD w₁ w₂) : JointAlg r 4) ⟨2, h2r⟩ ≠ 0
    rw [hT2]
    refine conj_suD_sub_ne_zero_high (m := 3) (by omega) (by omega) h2r ?_
      (symm_inr_mem_highWalks (m := 3) (by omega) h2r w₁)
      (symm_inr_mem_highWalks (m := 3) (by omega) h2r w₂) ?_
    · intro e
      exact hw (Sum.inr.inj ((pathSuccEquiv r 4 2 (by omega) h2r).symm.injective e))
    · rw [vertex_pathSuccEquiv_symm_inr_of_lt (by omega) h2r w₁ (by omega : 3 < 4 + 1)]
      exact hv₁
  · show braidMatrix r 5 4 ⟨3, by omega⟩ *
        jointSucc (Pi.single (⟨3, h3r⟩ : Fin r) (suD w₁ w₂) : JointAlg r 4) ⟨4, h4r⟩ *
        star (braidMatrix r 5 4 ⟨3, by omega⟩) -
      jointSucc (Pi.single (⟨3, h3r⟩ : Fin r) (suD w₁ w₂) : JointAlg r 4) ⟨4, h4r⟩ = 0
    rw [hT4]
    refine sub_eq_zero.2 (conj_suD_last_eq_self (m := 3) ?_ ?_)
    · rw [vertex_pathSuccEquiv_symm_inl_of_lt (by omega) h4r w₁ (by omega : 3 < 4 + 1), hv₁]
      omega
    · rw [vertex_pathSuccEquiv_symm_inl_of_lt (by omega) h4r w₂ (by omega : 3 < 4 + 1), hv₂]
      omega

/-- **Five strands.** For `r ≥ 5`, if the sector `3` of the path model on four strands is
dense, then all sectors on five strands are dense. -/
theorem jointDense_five (hr : 5 ≤ r) (h : SectorDense r 4 3) : JointDense r 5 := by
  intro s Z hZ hZt
  refine (single_mem_of_separated (𝔥 := jointSu r 5)
    (fun X hX Y hY => jointSu_bracket hX hY) (fun X hX i => hX.2 i)
    (fun i Z hZ hZt => exists_mem_jointSu_five hr h i hZ hZt) Finset.univ
    (fun i hi => absurd (Finset.mem_univ i) hi) (fun i _ j _ hij => ?_) s Z hZ hZt).1
  by_cases c1 : Fintype.card (Path r 5 i) ≤ 1
  · exact Or.inr (Or.inr (Or.inl fun X hX => apply_eq_zero_of_card_le_one c1 hX))
  by_cases c2 : Fintype.card (Path r 5 j) ≤ 1
  · exact Or.inr (Or.inr (Or.inr fun X hX => apply_eq_zero_of_card_le_one c2 hX))
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have b1 := lt_of_two_le_card_path (by omega : 3 ≤ r) (not_le.1 c1)
  have b2 := lt_of_two_le_card_path (by omega : 3 ≤ r) (not_le.1 c2)
  simp only at b1 b2
  have hij' : i ≠ j := fun e => hij (Fin.ext e)
  obtain ⟨X, hX, hX2, hX4⟩ := exists_apply_four_eq_zero_of_five hr h
  rcases (by omega : (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨X, hX, hX2, hX4⟩
  · exact Or.inr (Or.inl ⟨X, hX, hX4, hX2⟩)


/-! ### The sector `3` on four strands from one of its blocks -/

/-- A walk starts at the vertex `1`. -/
theorem Path.vertex_zero (p : Path r n ℓ) : p.vertex 0 = 1 := by
  rw [p.vertex_eq (by omega)]
  exact p.2.1

/-- After one step a walk is at the vertex `2`. -/
theorem Path.vertex_one (hn : 1 ≤ n) (p : Path r n ℓ) : p.vertex 1 = 2 := by
  have h1 : p.vertex 0 + 1 = p.vertex 1 ∨ p.vertex 1 + 1 = p.vertex 0 :=
    p.vertex_step (by omega : 0 < n)
  have h2 := p.vertex_ne_zero (by omega : 1 < n + 1)
  have := p.vertex_zero
  omega

/-- The conjugate of a skew-Hermitian matrix by a braid matrix is skew-Hermitian. -/
theorem conjTranspose_conj_braidMatrix (i : Fin (n - 1))
    {Z : Matrix (Path r n ℓ) (Path r n ℓ) ℂ} (hZ : Zᴴ = -Z) :
    (braidMatrix r n ℓ i * Z * star (braidMatrix r n ℓ i))ᴴ =
      -(braidMatrix r n ℓ i * Z * star (braidMatrix r n ℓ i)) := by
  rw [conjTranspose_mul, conjTranspose_mul, hZ, star_eq_conjTranspose,
    conjTranspose_conjTranspose]
  simp [Matrix.mul_assoc]

/-- The matrices on a sector whose extension by zero lies in the joint Lie algebra are stable
under conjugation by the braid matrices. -/
theorem conj_mem_sectorLie {ℓ : Fin r} (i : Fin (n - 1))
    {Z : Matrix (Path r n ℓ) (Path r n ℓ) ℂ} (hZ : Z ∈ sectorLie r n ℓ) :
    braidMatrix r n ℓ i * Z * star (braidMatrix r n ℓ i) ∈ sectorLie r n ℓ := by
  have h := jointLie_conj i (mem_sectorLie.1 hZ)
  have e : jointBraid r n i * Pi.single ℓ Z * star (jointBraid r n i) =
      Pi.single ℓ (braidMatrix r n ℓ i * Z * star (braidMatrix r n ℓ i)) := by
    funext ℓ'
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      simp [jointBraid]
    · simp [Pi.single_eq_of_ne hℓ]
  rw [e] at h
  exact h

/-- **The sector `3` on four strands.** If the joint Lie algebra contains the traceless
skew-Hermitian matrices supported on the two walks to `3` that are not back at `1` after two
steps, then the sector `3` on four strands is dense. -/
theorem sectorDense_four_three_of_block (hr : 5 ≤ r)
    (hT : ∀ Z : Matrix (Path r 4 3) (Path r 4 3) ℂ, Zᴴ = -Z → Z.trace = 0 →
      (∀ x y, Z x y ≠ 0 → x.vertex 2 ≠ 1 ∧ y.vertex 2 ≠ 1) → Z ∈ sectorLie r 4 ⟨3, by omega⟩) :
    SectorDense r 4 3 := by
  have h3r : 3 < r := by omega
  have hL : LieClosed (sectorLie r 4 ⟨3, h3r⟩) := lieClosed_sectorLie _
  -- the three walks
  obtain ⟨w⟩ : Nonempty (Path r 1 2) := Fintype.card_pos_iff.1
    (Nat.pos_of_ne_zero ((card_path_ne_zero_iff (by omega) 1 2).2 (by omega)))
  obtain ⟨pa, hpa1, hpa2⟩ : ∃ P : Path r 3 2, P.vertex 1 = 2 ∧ P.vertex 2 + 1 = 2 :=
    exists_path_vertex_eq w (by omega)
  obtain ⟨pb, hab, hpb2⟩ : ∃ Q : Path r 3 2, pa.Agree Q ∧ Q.vertex 2 = 3 :=
    exists_agree_vertex_eq (m := 1) pa hpa1 (x := 3) (by omega) h3r (Or.inr rfl)
  obtain ⟨pc⟩ : Nonempty (Path r 3 4) := Fintype.card_pos_iff.1
    (Nat.pos_of_ne_zero ((card_path_ne_zero_iff (by omega) 3 4).2 (by omega)))
  obtain ⟨a, ha⟩ : ∃ a : Path r 4 3,
      a = (pathSuccEquiv r 3 3 (by omega) h3r).symm (Sum.inl pa) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Path r 4 3,
      b = (pathSuccEquiv r 3 3 (by omega) h3r).symm (Sum.inl pb) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Path r 4 3,
      c = (pathSuccEquiv r 3 3 (by omega) h3r).symm (Sum.inr pc) := ⟨_, rfl⟩
  have ha2 : a.vertex 2 = 1 := by
    rw [ha, vertex_pathSuccEquiv_symm_inl_of_lt (by omega) h3r pa (by omega : 2 < 3 + 1)]
    omega
  have hb2 : b.vertex 2 = 3 := by
    rw [hb, vertex_pathSuccEquiv_symm_inl_of_lt (by omega) h3r pb (by omega : 2 < 3 + 1)]
    exact hpb2
  have ha3 : a.vertex 3 = 2 := by
    rw [ha]
    exact vertex_pathSuccEquiv_symm_inl (by omega) h3r pa
  have hb3 : b.vertex 3 = 2 := by
    rw [hb]
    exact vertex_pathSuccEquiv_symm_inl (by omega) h3r pb
  have hc3 : c.vertex 3 = 4 := by
    rw [hc]
    exact vertex_pathSuccEquiv_symm_inr (by omega) h3r pc
  have hc2 : c.vertex 2 = 3 := by
    have h1 : c.vertex 2 + 1 = c.vertex 3 ∨ c.vertex 3 + 1 = c.vertex 2 :=
      c.vertex_step (by omega : 2 < 4)
    have h2 : c.vertex 1 + 1 = c.vertex 2 ∨ c.vertex 2 + 1 = c.vertex 1 :=
      c.vertex_step (by omega : 1 < 4)
    have h3 := c.vertex_one (by omega)
    omega
  have hab' : a ≠ b := fun h => by
    rw [h] at ha2
    omega
  have hac : a ≠ c := fun h => by
    rw [h] at ha2
    omega
  have hbc : b ≠ c := fun h => by
    rw [h] at hb3
    omega
  have henum : ∀ P : Path r 4 3, P = a ∨ P = b ∨ P = c := by
    intro P
    have h1 : P.vertex 2 + 1 = P.vertex 3 ∨ P.vertex 3 + 1 = P.vertex 2 :=
      P.vertex_step (by omega : 2 < 4)
    have h2 : P.vertex 1 + 1 = P.vertex 2 ∨ P.vertex 2 + 1 = P.vertex 1 :=
      P.vertex_step (by omega : 1 < 4)
    have h3 : P.vertex 3 + 1 = P.vertex 4 ∨ P.vertex 4 + 1 = P.vertex 3 :=
      P.vertex_step (by omega : 3 < 4)
    have h4 := P.vertex_one (by omega)
    have h5 := P.vertex_last
    have h6 := P.vertex_ne_zero (by omega : 3 < 4 + 1)
    rcases (by omega : (P.vertex 2 = 1 ∧ P.vertex 3 = 2) ∨ (P.vertex 2 = 3 ∧ P.vertex 3 = 2) ∨
      (P.vertex 2 = 3 ∧ P.vertex 3 = 4)) with h | h | h
    · exact Or.inl (path_four_ext (by omega) (by omega))
    · exact Or.inr (Or.inl (path_four_ext (by omega) (by omega)))
    · exact Or.inr (Or.inr (path_four_ext (by omega) (by omega)))
  -- the two walks other than `a` are linked
  have hlink : Linked (sectorLie r 4 ⟨3, h3r⟩) b c := by
    have supp : ∀ Z : Matrix (Path r 4 3) (Path r 4 3) ℂ,
        SuppOn (Finset.univ.filter fun P : Path r 4 3 => P.vertex 2 ≠ 1) Z →
        ∀ x y, Z x y ≠ 0 → x.vertex 2 ≠ 1 ∧ y.vertex 2 ≠ 1 := by
      intro Z hZ x y hxy
      simpa using suppOn_iff.1 hZ x y hxy
    have hbT : b ∈ Finset.univ.filter fun P : Path r 4 3 => P.vertex 2 ≠ 1 := by simp [hb2]
    have hcT : c ∈ Finset.univ.filter fun P : Path r 4 3 => P.vertex 2 ≠ 1 := by simp [hc2]
    exact ⟨hT _ (suA_conjTranspose b c) (suA_trace hbc) (supp _ (suppOn_suA hbT hcT)),
      hT _ (suS_conjTranspose b c) (suS_trace hbc) (supp _ (suppOn_suS hbT hcT))⟩
  -- a matrix of the Lie algebra with a nonzero entry at `a`, `b`
  have hD := hlink.suD_mem hL hbc
  have hW := conj_mem_sectorLie (⟨1, by omega⟩ : Fin (4 - 1)) hD
  have hWs := conjTranspose_conj_braidMatrix (r := r) (ℓ := 3) (⟨1, by omega⟩ : Fin (4 - 1))
    (suD_conjTranspose b c)
  have hpab : pa ≠ pb := fun h => by
    rw [h] at hpa2
    omega
  have e1 : braidMatrix r 4 3 ⟨1, by omega⟩ a c = 0 := by
    rw [ha, hc]
    exact braidMatrix_succ_apply (n := 3) (by omega) h3r ⟨1, by omega⟩ (Sum.inl pa) (Sum.inr pc)
  have e2 : braidMatrix r 4 3 ⟨1, by omega⟩ a b ≠ 0 := by
    rw [ha, hb]
    have := braidMatrix_succ_apply (n := 3) (by omega) h3r ⟨1, by omega⟩ (Sum.inl pa)
      (Sum.inl pb)
    rw [this]
    refine (braidMatrix_last_ne_zero_iff (m := 1) (s := 2) hpab).2 ⟨hab, ?_⟩
    rw [← hab.vertex_eq (by omega : 1 ≠ 1 + 1)]
    exact hpa1
  have hne : (braidMatrix r 4 3 ⟨1, by omega⟩ * suD b c *
      star (braidMatrix r 4 3 ⟨1, by omega⟩)) a b ≠ 0 := by
    rw [suD_eq_diagonal, Matrix.mul_apply]
    simp only [mul_diagonal]
    rw [Finset.sum_eq_single b]
    · rw [if_pos rfl, if_neg hbc, sub_zero]
      exact mul_ne_zero (mul_ne_zero e2 Complex.I_ne_zero)
        (star_braidMatrix_apply_self_ne_zero (by omega) _ b)
    · intro z _ hzb
      by_cases hzc : z = c
      · subst hzc
        rw [e1]
        ring
      · rw [if_neg hzb, if_neg hzc]
        ring
    · intro h
      exact absurd (Finset.mem_univ b) h
  obtain ⟨l1, l2⟩ := linked_of_row_isolated_pair hL hbc hab' hac hlink hW hWs
    (fun x hxa hxb hxc => by
      rcases henum x with h | h | h
      · exact absurd h hxa
      · exact absurd h hxb
      · exact absurd h hxc) (Or.inl hne)
  have all : ∀ j k, j ≠ k → Linked (sectorLie r 4 ⟨3, h3r⟩) j k := by
    intro j k hjk
    rcases henum j with rfl | rfl | rfl <;> rcases henum k with rfl | rfl | rfl
    · exact absurd rfl hjk
    · exact l1
    · exact l2
    · exact l1.symm
    · exact absurd rfl hjk
    · exact hlink
    · exact l2.symm
    · exact hlink.symm
    · exact absurd rfl hjk
  intro h X hX hXt
  exact single_mem_jointSu (mem_sectorLie.1 (mem_of_linked hL (T := Finset.univ)
    (fun j _ k _ hjk => all j k hjk) hX hXt
    (fun a b _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩))) hX hXt


end JonesRep
