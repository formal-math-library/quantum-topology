/-
A group over `O(m + 1)` is determined by the elements that fix the first coordinate vector.
-/
import Canon.Lemmas.FurtherNotions.Stabilization.TurnUniqueness
import Canon.Lemmas.SymmetryType.SpinCover.CoverPairs
import Canon.Lemmas.SymmetryType.SpinCover.MatrixPinGroup
import Canon.Lemmas.SymmetryType.Tower

/-!
# Groups over `O(m + 1)` with one stabilizer

Two compact groups over `O(m + 1)`, `m ≥ 3`, with lifted plane rotations and one group `K` of
elements that fix the first coordinate vector are isomorphic over `O(m + 1)` and under `K`
(`FurtherNotions.exists_extension`): the lifted rotations that fix this vector agree by uniqueness, and
the pairs of equal rotations and of equal elements of `K` are the graph of the isomorphism.
-/

open Matrix

namespace FurtherNotions

variable {m : ℕ} {K G : Type*} [Group K] [Group G]

/-- The group `K` over `O(m)` is the stabilizer of the first coordinate vector in the group `G` over
`O(m + 1)`. -/
structure IsStabilizer (π : G →* orthogonalGroup (Fin (m + 1)) ℝ)
    (ρ : K →* orthogonalGroup (Fin m) ℝ) (j : K →* G) : Prop where
  map_eq : ∀ x, π (j x) = orthogonalGroup.succEmbedding m (ρ x)
  existsUnique : ∀ g A, π g = orthogonalGroup.succEmbedding m A → ∃! x, j x = g ∧ ρ x = A

namespace IsStabilizer

variable {π : G →* orthogonalGroup (Fin (m + 1)) ℝ} {ρ : K →* orthogonalGroup (Fin m) ℝ}
  {j : K →* G} (h : IsStabilizer π ρ j)
include h

theorem injective : Function.Injective j := fun x y e => by
  have e' : ρ x = ρ y := orthogonalGroup.succEmbedding_injective m (by
    rw [← h.map_eq, ← h.map_eq, e])
  exact (h.existsUnique (j y) (ρ y) (h.map_eq y)).unique ⟨e, e'⟩ ⟨rfl, rfl⟩

/-- An element that fixes the first coordinate vector comes from `K`. -/
theorem exists_eq {g : G}
    (hg : (π g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ Pi.single 0 1 = Pi.single 0 1) :
    ∃ x, j x = g := by
  obtain ⟨A, hA⟩ := orthogonalGroup.mem_range_succEmbedding_iff.2
    (show (π g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) 0 0 = 1 by simpa using congrFun hg 0)
  obtain ⟨x, hx, -⟩ := h.existsUnique g A hA.symm
  exact ⟨x, hx.1⟩

end IsStabilizer

/-- A rotation of the last coordinates. -/
theorem succDiag_rotationIn (u v : Fin m → ℝ) (t : ℝ) :
    succDiag (rotationIn u v t) = rotationIn (Fin.cons 0 u) (Fin.cons 0 v) t := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [rotationIn, planeProjection, planeTangent, vecMulVec_apply, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm, one_apply]

theorem isOrthoPair_cons {u v : Fin m → ℝ} (h : IsOrthoPair u v) :
    IsOrthoPair (Fin.cons 0 u : Fin (m + 1) → ℝ) (Fin.cons 0 v) := by
  constructor <;> simp [dotProduct, Fin.sum_univ_succ]
  exacts [h.left, h.right, h.inner]

/-- The lifted rotations of the last coordinates. -/
theorem exists_turnSystem_stabilizer (S : TurnSystem (m + 1) G)
    {ρ : K →* orthogonalGroup (Fin m) ℝ} {j : K →* G} (hj : IsStabilizer S.π ρ j) :
    ∃ T : TurnSystem m K, T.π = ρ ∧ ∀ {u v}, IsOrthoPair u v → ∀ t,
      j (T.turn u v t) = S.turn (Fin.cons 0 u) (Fin.cons 0 v) t := by
  have hex : ∀ {u v : Fin m → ℝ}, IsOrthoPair u v → ∀ t, ∃ x,
      j x = S.turn (Fin.cons 0 u) (Fin.cons 0 v) t ∧
        (ρ x : Matrix (Fin m) (Fin m) ℝ) = rotationIn u v t := fun {u v} h t => by
    obtain ⟨x, hx, -⟩ := hj.existsUnique (S.turn (Fin.cons 0 u) (Fin.cons 0 v) t)
      ⟨rotationIn u v t, rotationIn_mem h t⟩
      (Subtype.ext ((S.coe_π_turn (isOrthoPair_cons h) t).trans (succDiag_rotationIn u v t).symm))
    exact ⟨x, hx.1, congrArg Subtype.val hx.2⟩
  have key : ∀ {u v : Fin m → ℝ}, IsOrthoPair u v → ∀ t,
      j (Function.invFun j (S.turn (Fin.cons 0 u) (Fin.cons 0 v) t)) =
        S.turn (Fin.cons 0 u) (Fin.cons 0 v) t := fun h t =>
    Function.invFun_eq ((hex h t).imp fun _ => And.left)
  have hcons : ∀ (g : K) (u : Fin m → ℝ), (S.π (j g) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ
      Fin.cons 0 u = Fin.cons 0 ((ρ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ u) := fun g u => by
    rw [hj.map_eq, orthogonalGroup.coe_succEmbedding, SymmetryType.succDiag_mulVec]
    simp
  refine ⟨⟨ρ, fun u v t => Function.invFun j (S.turn (Fin.cons 0 u) (Fin.cons 0 v) t),
    fun {u v} h s t => hj.injective ?_, fun {u v} h t => ?_, fun g {u v} h t => hj.injective ?_,
    fun {u v} h t => hj.injective ?_⟩, rfl, fun h t => key h t⟩
  · rw [map_mul, key h, key h, key h, S.turn_add (isOrthoPair_cons h)]
  · obtain ⟨x, hx, hρ⟩ := hex h t
    rwa [← hx, Function.leftInverse_invFun hj.injective]
  · rw [map_mul, map_mul, map_inv, key h, key (h.mulVec (ρ g).2),
      S.conj_turn _ (isOrthoPair_cons h), hcons, hcons]
  · have e : (Fin.cons 0 (-v) : Fin (m + 1) → ℝ) = -Fin.cons 0 v := by
      ext i; induction i using Fin.cases <;> simp
    rw [key h, key h.neg_right, e, S.turn_neg_right (isOrthoPair_cons h)]

/-- A product of lifted rotations that fixes the first coordinate vector is one of lifted rotations
that fix it. -/
theorem mem_turnGroup_one {P : Type*} [Group P] (F : TurnSystem (m + 1) P) (hm : 3 ≤ m + 1) {d : P}
    (hd : d ∈ F.turnGroup hm 0) (he : F.mat d *ᵥ Pi.single 0 1 = Pi.single 0 1) :
    d ∈ F.turnGroup hm 1 := by
  obtain ⟨w, hw, hw1, θ, s, hs, e⟩ := F.exists_turn_mul_of_mem hm (by omega) hd
  obtain rfl : d = F.turn (Pi.single 0 1) w θ * s := e
  have hew : IsOrthoPair (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) w :=
    ⟨by simp, hw1, by simpa using hw 0 Nat.one_pos⟩
  rw [F.mat_mul, ← mulVec_mulVec, F.mat_mulVec_single_of_mem hm hs 0 Nat.one_pos, TurnSystem.mat,
    F.coe_π_turn hew, rotationIn_mulVec_left hew] at he
  obtain ⟨i, hi⟩ := (Real.cos_eq_one_iff θ).1 (by
    have := congrArg (Pi.single (0 : Fin (m + 1)) (1 : ℝ) ⬝ᵥ ·) he
    simpa only [dotProduct_add, dotProduct_smul, hew.left, hew.inner, smul_eq_mul, mul_one,
      mul_zero, add_zero] using this)
  refine mul_mem ?_ hs
  rw [← hi, F.turn_int_mul hew, F.turn_two_pi hm hew]
  exact zpow_mem (F.fullTurn_mem_turnGroup hm 1) i

/-- A group over the group `G` that consists of the products of elements of `K` and lifted rotations
projects bijectively to `G`. -/
theorem bijective_projection {P : Type*} [Group P] (F : TurnSystem (m + 1) P) (hm : 2 ≤ m)
    {π : G →* orthogonalGroup (Fin (m + 1)) ℝ} {ρ : K →* orthogonalGroup (Fin m) ℝ} {j : K →* G}
    (hj : IsStabilizer π ρ j) {k : K →* P} {q : P →* G} (hq : ∀ p, π (q p) = F.π p)
    (hk : ∀ x, q (k x) = j x) (hF : ∀ {u v : Fin m → ℝ}, IsOrthoPair u v → ∀ t,
      F.turn (Fin.cons 0 u) (Fin.cons 0 v) t ∈ k.range) :
    Function.Bijective (q.comp (k.range ⊔ F.turnGroup (by omega) 0).subtype) := by
  have hm' : 3 ≤ m + 1 := by omega
  have hN : (F.turnGroup hm' 0).Normal := ⟨fun d hd g => F.conj_mem_turnGroup_zero hm' g hd⟩
  have hle : F.turnGroup hm' 1 ≤ k.range := by
    refine (Subgroup.closure_le _).2 (Set.union_subset ?_ ?_)
    · have h₀ : IsOrthoPair (Pi.single (⟨0, by omega⟩ : Fin m) (1 : ℝ))
          (Pi.single (⟨1, by omega⟩ : Fin m) 1) := isOrthoPair_single (by simp)
      rintro _ rfl
      rw [← F.turn_two_pi hm' (isOrthoPair_cons h₀)]
      exact hF h₀ _
    · rintro _ ⟨u, hu, v, hv, t, h, rfl⟩
      have hu' : Fin.cons 0 (Fin.tail u) = u := by
        conv_rhs => rw [← Fin.cons_self_tail u, hu 0 Nat.one_pos]
      have hv' : Fin.cons 0 (Fin.tail v) = v := by
        conv_rhs => rw [← Fin.cons_self_tail v, hv 0 Nat.one_pos]
      have h' : IsOrthoPair (Fin.tail u) (Fin.tail v) := by
        have := h
        rw [← hu', ← hv'] at this
        constructor
        · simpa [dotProduct, Fin.sum_univ_succ] using this.left
        · simpa [dotProduct, Fin.sum_univ_succ] using this.right
        · simpa [dotProduct, Fin.sum_univ_succ] using this.inner
      have := hF h' t
      rwa [hu', hv'] at this
  constructor
  · refine (injective_iff_map_eq_one _).2 fun ⟨l, hl⟩ h => Subtype.ext ?_
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hl
    obtain ⟨_, ⟨x, rfl⟩, d, hd, rfl⟩ := hl
    have hd' : q d = j x⁻¹ := by
      have : q (k x) * q d = 1 := (map_mul q _ _).symm.trans h
      rw [map_inv, ← hk]
      exact eq_inv_of_mul_eq_one_right this
    obtain ⟨y, rfl⟩ := hle (mem_turnGroup_one F hm' hd (by
      rw [TurnSystem.mat, ← hq, hd', hj.map_eq, orthogonalGroup.coe_succEmbedding,
        SymmetryType.succDiag_mulVec]
      ext i
      induction i using Fin.cases with
      | zero => simp
      | succ i =>
        have : Fin.tail (Pi.single 0 1 : Fin (m + 1) → ℝ) = 0 := by ext i; simp [Fin.tail]
        simp [this]))
    rw [hk] at hd'
    show k x * k y = 1
    rw [hj.injective hd', map_inv, mul_inv_cancel]
  · intro g
    have h₁ : (Pi.single 0 1 : Fin (m + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
    obtain ⟨w₀, hw₀⟩ := TurnSystem.exists_orthoPair hm' h₁
    obtain ⟨w, -, α, hw, e⟩ := exists_turn_eq ⊤ Submodule.mem_top Submodule.mem_top h₁
      ((dotProduct_mulVec_of_mem_orthogonalGroup (π g).2 _ _).trans h₁) ⟨w₀, Submodule.mem_top, hw₀⟩
    have e' : (π (q (F.turn (Pi.single 0 1) w α)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ
        Pi.single 0 1 = (π g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ Pi.single 0 1 := by
      rw [hq, F.coe_π_turn hw, rotationIn_mulVec_left hw, e]
    obtain ⟨x, hx⟩ := hj.exists_eq (g := (q (F.turn (Pi.single 0 1) w α))⁻¹ * g) (by
      rw [map_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← e', mulVec_mulVec, ← Submonoid.coe_mul,
        ← map_mul, inv_mul_cancel, map_one, OneMemClass.coe_one, one_mulVec])
    refine ⟨⟨F.turn (Pi.single 0 1) w α * k x, ?_⟩, ?_⟩
    · exact mul_mem (Subgroup.mem_sup_right (F.turn_mem_turnGroup_zero hm' hw α))
        (Subgroup.mem_sup_left ⟨x, rfl⟩)
    · show q (_ * _) = g
      rw [map_mul, hk, hx, mul_inv_cancel_left]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TopologicalSpace K]
  [CompactSpace K] {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

/-- Topological groups over `O(m + 1)`, `m ≥ 2`, with continuous lifts of the plane rotations are
isomorphic if the elements that fix the first coordinate vector are one compact group over `O(m)`
with the same lifts in both.  The isomorphism exchanges all the lifts. -/
theorem exists_extension_of_turn_mem (hm : 2 ≤ m) {S : TurnSystem (m + 1) G}
    {S' : TurnSystem (m + 1) G'}
    (hS : Continuous fun p : {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) //
      IsOrthoPair q.1 q.2} × ℝ => S.turn p.1.1.1 p.1.1.2 p.2)
    (hS' : Continuous fun p : {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) //
      IsOrthoPair q.1 q.2} × ℝ => S'.turn p.1.1.1 p.1.1.2 p.2)
    {ρ : K →* orthogonalGroup (Fin m) ℝ} {j : K →* G} {j' : K →* G'} (hj : IsStabilizer S.π ρ j)
    (hj' : IsStabilizer S'.π ρ j') (hjc : Continuous j) (hjc' : Continuous j')
    (hturn : ∀ {u v : Fin m → ℝ}, IsOrthoPair u v → ∀ t, ∃ x,
      j x = S.turn (Fin.cons 0 u) (Fin.cons 0 v) t ∧
        j' x = S'.turn (Fin.cons 0 u) (Fin.cons 0 v) t) :
    ∃ e : G ≃* G', Continuous e ∧ (∀ g, S'.π (e g) = S.π g) ∧ (∀ x, e (j x) = j' x) ∧
      ∀ {u v}, IsOrthoPair u v → ∀ t, e (S.turn u v t) = S'.turn u v t := by
  have hm' : 3 ≤ m + 1 := by omega
  let F := S.fibreSystem S'
  let k : K →* S.fibreProduct S' := (j.prod j').codRestrict _ fun x =>
    (hj.map_eq x).trans (hj'.map_eq x).symm
  let q : S.fibreProduct S' →* G := (MonoidHom.fst _ _).comp (S.fibreProduct S').subtype
  let q' : S.fibreProduct S' →* G' := (MonoidHom.snd _ _).comp (S.fibreProduct S').subtype
  have hFt : ∀ {u v : Fin (m + 1) → ℝ} (h : IsOrthoPair u v) (t : ℝ),
      F.turn u v t = ⟨(S.turn u v t, S'.turn u v t), S.π_turn_eq S' h t⟩ := fun h t => dif_pos h
  have hF : ∀ {u v : Fin m → ℝ}, IsOrthoPair u v → ∀ t,
      F.turn (Fin.cons 0 u) (Fin.cons 0 v) t ∈ k.range := fun {u v} h t => by
    obtain ⟨x, hx, hx'⟩ := hturn h t
    exact ⟨x, (Subtype.ext (Prod.ext hx hx')).trans (hFt (isOrthoPair_cons h) t).symm⟩
  have b := bijective_projection F hm hj (q := q) (k := k) (fun _ => rfl) (fun _ => rfl) hF
  have b' := bijective_projection F hm hj' (q := q') (k := k) (fun p => p.2.symm) (fun _ => rfl) hF
  have hL : CompactSpace (k.range ⊔ F.turnGroup hm' 0 : Subgroup (S.fibreProduct S')) := by
    have hN : (F.turnGroup hm' 0).Normal := ⟨fun d hd g => F.conj_mem_turnGroup_zero hm' g hd⟩
    refine isCompact_iff_compactSpace.1 ?_
    rw [Subgroup.mul_normal]
    refine IsCompact.mul ?_ (Subtype.isCompact_iff.2 (S.isCompact_coverGroup hm' hS hS'))
    rw [MonoidHom.coe_range]
    exact isCompact_range ((hjc.prodMk hjc').subtype_mk _)
  have he : ∀ l : (k.range ⊔ F.turnGroup hm' 0 : Subgroup (S.fibreProduct S')),
      ((MulEquiv.ofBijective _ b).symm.trans (MulEquiv.ofBijective _ b')) (q l) = q' l := fun l =>
    congrArg (MulEquiv.ofBijective _ b') ((MulEquiv.ofBijective _ b).symm_apply_apply l)
  refine ⟨(MulEquiv.ofBijective _ b).symm.trans (MulEquiv.ofBijective _ b'), ?_, fun g => ?_,
    fun x => he ⟨k x, Subgroup.mem_sup_left ⟨x, rfl⟩⟩, fun {u v} h t => ?_⟩
  · have c : Continuous (q.comp (k.range ⊔ F.turnGroup hm' 0).subtype) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have c' : Continuous (q'.comp (k.range ⊔ F.turnGroup hm' 0).subtype) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact c'.comp (Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (MulEquiv.ofBijective _ b).toEquiv) c)
  · obtain ⟨l, rfl⟩ := b.surjective g
    exact (congrArg S'.π (he l)).trans l.1.2.symm
  · rw [← show (F.turn u v t).1.1 = S.turn u v t from congrArg (fun p => p.1.1) (hFt h t),
      ← show (F.turn u v t).1.2 = S'.turn u v t from congrArg (fun p => p.1.2) (hFt h t)]
    exact he ⟨F.turn u v t, Subgroup.mem_sup_right (F.turn_mem_turnGroup_zero hm' h t)⟩

/-- **A group over `O(m + 1)` is determined by a stabilizer.**  Topological groups over `O(m + 1)`
with continuous lifts of the plane rotations are isomorphic if the elements that fix the first
coordinate vector are one compact group over `O(m)`, `m ≥ 3`. -/
theorem exists_extension (hm : 3 ≤ m) {S : TurnSystem (m + 1) G} {S' : TurnSystem (m + 1) G'}
    (hS : Continuous fun p : {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) //
      IsOrthoPair q.1 q.2} × ℝ => S.turn p.1.1.1 p.1.1.2 p.2)
    (hS' : Continuous fun p : {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) //
      IsOrthoPair q.1 q.2} × ℝ => S'.turn p.1.1.1 p.1.1.2 p.2)
    {ρ : K →* orthogonalGroup (Fin m) ℝ} {j : K →* G} {j' : K →* G'} (hj : IsStabilizer S.π ρ j)
    (hj' : IsStabilizer S'.π ρ j') (hjc : Continuous j) (hjc' : Continuous j') :
    ∃ e : G ≃* G', Continuous e ∧ (∀ g, S'.π (e g) = S.π g) ∧ ∀ x, e (j x) = j' x := by
  obtain ⟨T, hT, hTj⟩ := exists_turnSystem_stabilizer S hj
  obtain ⟨T', hT', hTj'⟩ := exists_turnSystem_stabilizer S' hj'
  obtain ⟨e, he, heπ, hej, -⟩ := exists_extension_of_turn_mem (by omega) hS hS' hj hj' hjc hjc'
    fun {u v} h t => ⟨T.turn u v t, hTj h t, by
      rw [turn_eq_of_π_eq (hT.trans hT'.symm) hm h]
      exact hTj' h t⟩
  exact ⟨e, he, heπ, hej⟩

end FurtherNotions
