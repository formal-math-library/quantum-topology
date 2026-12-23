/-
The malnormal core of an action with quasiconvex stabilisers.
-/
import Canon.Lemmas.GroupTheory.Quasiconvex.Height
import Canon.Lemmas.GroupTheory.Quasiconvex.Subgroups
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The malnormal core

Let a hyperbolic group act on a set with finitely many orbits and quasiconvex stabilisers, for
example on the cosets of finitely many quasiconvex subgroups. The sets of points with infinite
common stabiliser are bounded in size and the maximal ones fall into finitely many orbits. Their
stabilisers are quasiconvex, contain the common stabilisers with finite index and meet each other
in finite groups (Agol–Groves–Manning).
-/

namespace Subgroup

open SimpleGraph MulAction
open scoped Pointwise

variable {G Ω : Type*} [Group G] [MulAction G Ω] {S : Set G} {k : ℝ}

/-- The points of `F` have infinite common stabiliser, and those of no larger set have. -/
def IsMaximalIntersecting (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (F : Set Ω) : Prop :=
  (fixingSubgroup G F : Set G).Infinite ∧
    ∀ F', F ⊆ F' → (fixingSubgroup G F' : Set G).Infinite → F' = F

/-- The common stabiliser of a translated set is the conjugate one. -/
theorem mem_fixingSubgroup_smul_iff (g x : G) (F : Set Ω) :
    x ∈ fixingSubgroup G (g • F) ↔ g⁻¹ * x * g ∈ fixingSubgroup G F := by
  simp only [mem_fixingSubgroup_iff, Set.mem_smul_set, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mul_smul, inv_smul_eq_iff]

/-- The common stabiliser of a set preserves the set. -/
theorem fixingSubgroup_le_stabilizer_set (F : Set Ω) : fixingSubgroup G F ≤ stabilizer G F :=
  fun x hx => by
    rw [mem_stabilizer_iff]
    ext c
    constructor
    · rintro ⟨d, hd, rfl⟩
      simpa only [(mem_fixingSubgroup_iff G).1 hx d hd] using hd
    · exact fun hc => ⟨c, hc, (mem_fixingSubgroup_iff G).1 hx c hc⟩

/-- The common stabiliser of a set lies in the stabiliser of each of its points. -/
theorem fixingSubgroup_le_stabilizer_point {F : Set Ω} {ω : Ω} (h : ω ∈ F) :
    fixingSubgroup G F ≤ stabilizer G ω :=
  fun _ hx => (mem_fixingSubgroup_iff G).1 hx ω h

/-- Translation preserves maximality. -/
theorem IsMaximalIntersecting.smul {F : Set Ω} (hF : IsMaximalIntersecting G F) (g : G) :
    IsMaximalIntersecting G (g • F) := by
  have hinf : ∀ (g : G) (F : Set Ω), (fixingSubgroup G F : Set G).Infinite →
      (fixingSubgroup G (g • F) : Set G).Infinite := fun g F h => by
    refine (h.image (f := fun x => g * x * g⁻¹)
      fun a _ b _ e => mul_left_cancel (mul_right_cancel e)).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_fixingSubgroup_smul_iff g _ F).2 (by simpa [mul_assoc] using hx)
  refine ⟨hinf g F hF.1, fun F' hle hF' => ?_⟩
  rw [← hF.2 (g⁻¹ • F') (Set.smul_set_subset_iff_subset_inv_smul_set.1 hle) (hinf g⁻¹ F' hF'),
    smul_inv_smul]

/-- A subgroup with a finite subgroup of finite index is finite. -/
theorem finite_of_relIndex_ne_zero {J P : Subgroup G} (hidx : J.relIndex P ≠ 0)
    (hJ : (J : Set G).Finite) : (P : Set G).Finite := by
  have : Finite J := hJ.to_subtype
  have : (J.subgroupOf P).FiniteIndex := ⟨hidx⟩
  have : Finite (P ⧸ J.subgroupOf P) := finite_quotient_of_finiteIndex
  have : Finite (J.subgroupOf P) :=
    Finite.of_injective (fun x => (⟨x.1.1, mem_subgroupOf.1 x.2⟩ : J))
      fun x y h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  have : Finite P := Finite.of_equiv _
    (Subgroup.groupEquivQuotientProdSubgroup (s := J.subgroupOf P)).symm
  exact Set.toFinite _

/-- The common stabiliser of a finite set has finite index in the stabiliser of the set. -/
theorem relIndex_fixingSubgroup_ne_zero {F : Set Ω} (hF : F.Finite) :
    (fixingSubgroup G F).relIndex (stabilizer G F) ≠ 0 := by
  have : Finite F := hF.to_subtype
  let P := stabilizer G F
  have hmem : ∀ p : P, ∀ c ∈ F, (p : G) • c ∈ F := fun p c hc => by
    have := Set.smul_mem_smul_set (a := (p : G)) hc
    rwa [mem_stabilizer_iff.1 p.2] at this
  let f : P ⧸ (fixingSubgroup G F).subgroupOf P → F → F :=
    Quotient.lift (fun p c => ⟨(p : G) • c.1, hmem p c c.2⟩) fun p q h => by
      funext c
      have := (mem_fixingSubgroup_iff G).1
        (mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 h)) c c.2
      rw [Subgroup.coe_mul, InvMemClass.coe_inv, mul_smul, inv_smul_eq_iff] at this
      exact Subtype.ext this.symm
  have hf : Function.Injective f := by
    rintro ⟨p⟩ ⟨q⟩ h
    refine QuotientGroup.eq.2 (mem_subgroupOf.2 ((mem_fixingSubgroup_iff G).2 fun c hc => ?_))
    have := congrArg Subtype.val (congrFun h ⟨c, hc⟩)
    rw [Subgroup.coe_mul, InvMemClass.coe_inv, mul_smul, inv_smul_eq_iff]
    exact this.symm
  have : Finite (P ⧸ (fixingSubgroup G F).subgroupOf P) := Finite.of_injective f hf
  exact (finiteIndex_of_finite_quotient (H := (fixingSubgroup G F).subgroupOf P)).index_ne_zero

/-- An overgroup with finite index of a quasiconvex subgroup is quasiconvex. -/
theorem IsQuasiconvex.of_le_of_relIndex_ne_zero {H : Subgroup G} (hS : closure S = ⊤)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hH : H.IsQuasiconvex S) {K : Subgroup G}
    (hle : H ≤ K) (hidx : H.relIndex K ≠ 0) : K.IsQuasiconvex S := by
  classical
  obtain ⟨κ, hκ⟩ := hH.exists_walk_bound hS
  obtain ⟨R, hR⟩ := exists_near_of_relIndex_ne_zero hS hidx
  refine isQuasiconvex_of_walk_bound hk (14 * ⌊k⌋₊ + κ + R) fun a ha b hb => ?_
  obtain ⟨a', ha', haa⟩ := hR a ha
  obtain ⟨b', hb', hbb⟩ := hR b hb
  obtain ⟨p, hp⟩ := hk.1.exists_walk_length_eq_dist a b
  obtain ⟨q, hq⟩ := hk.1.exists_walk_length_eq_dist a' b'
  obtain ⟨l, hl⟩ := hk.1.exists_walk_length_eq_dist a a'
  obtain ⟨r, hr⟩ := hk.1.exists_walk_length_eq_dist b b'
  refine ⟨p, hp, fun v hv => ?_⟩
  obtain ⟨w, hw, hvw⟩ := hk.exists_near_quadrilateral p l q r hp hl hq hr hv
  rcases hw with hw | hw | hw
  · refine ⟨a, ha, ?_⟩
    have h1 := (dist_le (l.takeUntil w hw)).trans (l.length_takeUntil_le_length hw)
    have h2 := hk.1.dist_triangle (u := v) (v := w) (w := a)
    rw [(mulCayley S).dist_comm (u := w)] at h2
    omega
  · obtain ⟨x, hx, hwx⟩ := hκ a' ha' b' hb' q hq w hw
    have h2 := hk.1.dist_triangle (u := v) (v := w) (w := x)
    exact ⟨x, hle hx, by omega⟩
  · refine ⟨b, hb, ?_⟩
    have h1 := (dist_le (r.takeUntil w hw)).trans (r.length_takeUntil_le_length hw)
    have h2 := hk.1.dist_triangle (u := v) (v := w) (w := b)
    rw [(mulCayley S).dist_comm (u := w)] at h2
    omega

/-- Common stabilisers of finite sets of points are quasiconvex. -/
theorem fixingSubgroup_isQuasiconvex (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hqc : ∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S)
    {F : Set Ω} (hF : F.Finite) : (fixingSubgroup G F).IsQuasiconvex S := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    rw [fixingSubgroup_empty]
    exact isQuasiconvex_of_walk_bound hk 0 fun a _ b _ =>
      (hk.1.exists_walk_length_eq_dist a b).imp fun p hp => ⟨hp, fun v _ => ⟨v, trivial, by simp⟩⟩
  | @insert c F _ _ ih =>
    have : fixingSubgroup G (insert c F) = stabilizer G c ⊓ fixingSubgroup G F := by
      ext x
      simp only [mem_inf, mem_fixingSubgroup_iff, Set.forall_mem_insert, mem_stabilizer_iff]
    rw [this]
    exact (hqc c).inf hS hfin hk ih

variable [Finite (orbitRel.Quotient G Ω)]

/-- Sets of points with infinite common stabiliser have translates in one finite set. -/
theorem exists_finite_translate_subset (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hqc : ∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S) :
    ∃ B : Set Ω, B.Finite ∧ ∀ F : Set Ω, (fixingSubgroup G F : Set G).Infinite →
      F.Finite ∧ ∃ w : G, w • F ⊆ B := by
  classical
  choose κ hκ using fun o : orbitRel.Quotient G Ω => (hqc o.out).exists_walk_bound hS
  obtain ⟨M, hM⟩ := (Set.finite_range κ).bddAbove
  set B := Set.image2 (fun (g : G) (o : orbitRel.Quotient G Ω) => g • o.out)
    {g | (mulCayley S).dist 1 g ≤ 14 * ⌊k⌋₊ + M} Set.univ
  have hB : B.Finite :=
    (finite_setOf_dist_mulCayley_le hS hfin 1 _).image2 _ Set.finite_univ
  -- each point is `u c` applied to its representative
  have hu : ∀ c : Ω, ∃ u : G, u • (Quotient.mk'' c : orbitRel.Quotient G Ω).out = c := fun c => by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G Ω) c)
    exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩
  choose u hu using hu
  have key : ∀ F : Set Ω, F.Finite → (fixingSubgroup G F : Set G).Infinite →
      ∃ w : G, w • F ⊆ B := by
    intro F hFfin hF
    have : Finite F := hFfin.to_subtype
    obtain ⟨w, hw⟩ := exists_near_cosets_of_infinite hS hfin hk (fun c : F => u c)
      (fun c => stabilizer G (Quotient.mk'' c.1 : orbitRel.Quotient G Ω).out) (κ := M)
      (fun c b hb p hp v hv => by
        obtain ⟨x, hx, hd⟩ := hκ _ 1 (one_mem _) b hb p hp v hv
        exact ⟨x, hx, hd.trans (hM ⟨_, rfl⟩)⟩)
      (hF.mono fun x hx c => by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, hu, (mem_fixingSubgroup_iff G).1 hx c c.2,
          inv_smul_eq_iff, hu])
    refine ⟨w⁻¹, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨x, hx, hd⟩ := hw ⟨c, hc⟩
    refine ⟨w⁻¹ * (u c * x), ?_, Quotient.mk'' c, trivial, ?_⟩
    · rwa [Set.mem_ofPred_eq, ← dist_mulCayley_eq_dist_one hS]
    · simp only [mul_smul, mem_stabilizer_iff.1 hx, hu]
  refine ⟨B, hB, fun F hF => ?_⟩
  have hFfin : F.Finite := by
    by_contra hinf
    obtain ⟨T, hTF, hTfin, hT⟩ := Set.Infinite.exists_subset_ncard_eq hinf (B.ncard + 1)
    obtain ⟨w, hw⟩ := key T hTfin (hF.mono fun x hx => fixingSubgroup_antitone G Ω hTF hx)
    have := Set.ncard_le_ncard hw hB
    rw [← Set.image_smul, Set.ncard_image_of_injective _ (MulAction.injective w)] at this
    omega
  exact ⟨hFfin, key F hFfin hF⟩

/-- Sets of points with infinite common stabiliser are bounded in size. -/
theorem exists_ncard_bound (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hqc : ∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S) :
    ∃ N : ℕ, ∀ F : Set Ω, (fixingSubgroup G F : Set G).Infinite → F.Finite ∧ F.ncard ≤ N := by
  obtain ⟨B, hB, hBF⟩ := exists_finite_translate_subset hS hfin hk hqc
  refine ⟨B.ncard, fun F hF => ?_⟩
  obtain ⟨hFfin, w, hw⟩ := hBF F hF
  exact ⟨hFfin, (Set.ncard_image_of_injective F (MulAction.injective w)).symm.trans_le
    (Set.ncard_le_ncard hw hB)⟩

/-- A maximal set is finite. -/
theorem IsMaximalIntersecting.finite (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hqc : ∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S)
    {F : Set Ω} (hF : IsMaximalIntersecting G F) : F.Finite :=
  let ⟨_, hN⟩ := exists_ncard_bound hS hfin hk hqc
  (hN F hF.1).1

/-- Every set with infinite common stabiliser lies in a maximal one. -/
theorem exists_isMaximalIntersecting (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hqc : ∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S)
    {F : Set Ω} (hF : (fixingSubgroup G F : Set G).Infinite) :
    ∃ F', F ⊆ F' ∧ IsMaximalIntersecting G F' := by
  classical
  obtain ⟨N, hN⟩ := exists_ncard_bound hS hfin hk hqc
  let good : ℕ → Prop := fun n => ∃ F', F ⊆ F' ∧ (fixingSubgroup G F' : Set G).Infinite ∧
    F'.ncard = n
  obtain ⟨F', hle, hinf, hn⟩ : good (Nat.findGreatest good N) :=
    Nat.findGreatest_spec (P := good) (hN F hF).2 ⟨F, le_rfl, hF, rfl⟩
  refine ⟨F', hle, hinf, fun F'' hle' hinf' => ?_⟩
  refine (Set.eq_of_subset_of_ncard_le hle' ?_ (hN F'' hinf').1).symm
  rw [hn]
  exact Nat.le_findGreatest (P := good) (hN F'' hinf').2 ⟨F'', hle.trans hle', hinf', rfl⟩

/-- The maximal sets fall into finitely many orbits. -/
theorem exists_finite_maximalIntersecting_orbits (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hqc : ∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S) :
    ∃ 𝓕 : Set (Set Ω), 𝓕.Finite ∧ (∀ F ∈ 𝓕, IsMaximalIntersecting G F) ∧
      ∀ F, IsMaximalIntersecting G F → ∃ g : G, g • F ∈ 𝓕 := by
  obtain ⟨B, hB, hBF⟩ := exists_finite_translate_subset hS hfin hk hqc
  refine ⟨{F | F ⊆ B ∧ IsMaximalIntersecting G F}, hB.finite_subsets.subset fun F h => h.1,
    fun F h => h.2, fun F hF => ?_⟩
  obtain ⟨w, hw⟩ := (hBF F hF.1).2
  exact ⟨w, hw, hF.smul w⟩

omit [Finite (orbitRel.Quotient G Ω)] in
/-- If the stabiliser of a maximal set meets a common stabiliser in an infinite set, the latter
set lies in the maximal one. -/
theorem IsMaximalIntersecting.subset_of_infinite_inf {F F₀ : Set Ω}
    (hF : IsMaximalIntersecting G F) (hFfin : F.Finite)
    (hinf : ((stabilizer G F ⊓ fixingSubgroup G F₀ : Subgroup G) : Set G).Infinite) :
    F₀ ⊆ F := by
  have hJ : (fixingSubgroup G (F ∪ F₀) : Set G).Infinite := fun hf =>
    hinf <| finite_of_relIndex_ne_zero (by
      rw [fixingSubgroup_union]
      exact relIndex_inf_ne_zero
        (mt (relIndex_eq_zero_of_le_right inf_le_left) (relIndex_fixingSubgroup_ne_zero hFfin))
        (fun h => one_ne_zero ((relIndex_eq_one.2 inf_le_right).symm.trans h))) hf
  exact fun c hc => hF.2 _ Set.subset_union_left hJ ▸ Or.inr hc

omit [Finite (orbitRel.Quotient G Ω)] in
/-- A point lies in a maximal set when the stabiliser of the set meets its stabiliser in an
infinite set. -/
theorem IsMaximalIntersecting.mem_of_infinite_inf {F : Set Ω} {ω : Ω}
    (hF : IsMaximalIntersecting G F) (hFfin : F.Finite)
    (hinf : ((stabilizer G F ⊓ stabilizer G ω : Subgroup G) : Set G).Infinite) : ω ∈ F := by
  refine Set.singleton_subset_iff.1 (hF.subset_of_infinite_inf hFfin (hinf.mono ?_))
  rintro x ⟨hxF, hxω⟩
  refine ⟨hxF, (mem_fixingSubgroup_iff G).2 ?_⟩
  rintro _ rfl
  exact hxω

omit [Finite (orbitRel.Quotient G Ω)] in
/-- Stabilisers of different maximal sets have finite intersection: the core is almost
malnormal. -/
theorem IsMaximalIntersecting.finite_stabilizer_inf {F F' : Set Ω}
    (hF : IsMaximalIntersecting G F) (hF' : IsMaximalIntersecting G F') (hFfin : F.Finite)
    (hF'fin : F'.Finite) (hne : F ≠ F') :
    ((stabilizer G F ⊓ stabilizer G F' : Subgroup G) : Set G).Finite := by
  refine finite_of_relIndex_ne_zero (J := fixingSubgroup G (F ∪ F')) ?_ ?_
  · rw [fixingSubgroup_union]
    exact relIndex_inf_ne_zero
      (mt (relIndex_eq_zero_of_le_right inf_le_left) (relIndex_fixingSubgroup_ne_zero hFfin))
      (mt (relIndex_eq_zero_of_le_right inf_le_right) (relIndex_fixingSubgroup_ne_zero hF'fin))
  · by_contra hinf
    exact hne ((hF.2 _ Set.subset_union_left hinf).symm.trans
      (hF'.2 _ Set.subset_union_right hinf))

/-- The stabiliser of a maximal set is quasiconvex. -/
theorem IsMaximalIntersecting.isQuasiconvex_stabilizer (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hqc : ∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S)
    {F : Set Ω} (hF : IsMaximalIntersecting G F) : (stabilizer G F).IsQuasiconvex S :=
  (fixingSubgroup_isQuasiconvex hS hfin hk hqc (hF.finite hS hfin hk hqc)).of_le_of_relIndex_ne_zero
    hS hk (fixingSubgroup_le_stabilizer_set F)
    (relIndex_fixingSubgroup_ne_zero (hF.finite hS hfin hk hqc))

end Subgroup
