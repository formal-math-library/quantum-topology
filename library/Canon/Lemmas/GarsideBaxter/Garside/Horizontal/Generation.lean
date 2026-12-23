import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Decomposition
import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Simple horizontal roots

A horizontal root is simple when it is not a nonnegative combination of other horizontal roots.
There are finitely many simple ones, they generate all horizontal roots with nonnegative
coefficients, the Coxeter element permutes them, and they are obtuse.

* `GarsideBaxter.IsSimpleHorizontal`, `GarsideBaxter.exists_simples`.
* `GarsideBaxter.IsSimpleHorizontal.cartanForm_nonpos`: obtuseness.
-/

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (l : List B)

/-- A horizontal root that is no nonnegative combination of other horizontal roots. -/
def IsSimpleHorizontal (e : B → ℝ) : Prop :=
  IsHorizontalRoot M l e ∧ ∀ (S : Finset (B → ℝ)) (b : (B → ℝ) → ℝ),
    (∀ g ∈ S, IsHorizontalRoot M l g ∧ 0 ≤ b g) → e = ∑ g ∈ S, b g • g → e ∈ S

variable {M l} {e f α y : B → ℝ}

/-- Proportional positive roots are equal. -/
theorem eq_of_eq_smul_of_nonneg {g : B → ℝ} (he : IsRoot M e) (hep : 0 ≤ e) (hg : IsRoot M g)
    (hgp : 0 ≤ g) {a : ℝ} (h : g = a • e) : g = e := by
  rcases he.eq_or_eq_neg_of_smul hg h with h | h
  · exact h
  · exact absurd (neg_nonneg.1 (h ▸ hgp)) (he.not_nonpos hep)

omit [Fintype B] [DecidableEq B] in
/-- A member of the cone of a finite set is a nonnegative combination of it. -/
theorem exists_sum_eq_of_mem_hull {G : Finset (B → ℝ)} {v : B → ℝ}
    (h : v ∈ PointedCone.hull ℝ (G : Set (B → ℝ))) :
    ∃ b : (B → ℝ) → ℝ, (∀ g, 0 ≤ b g) ∧ v = ∑ g ∈ G, b g • g := by
  obtain ⟨c, hc, hc0, rfl⟩ := PointedCone.mem_hull_set.1 h
  exact ⟨c, hc0, Finsupp.sum_of_support_subset c (by simpa using hc) _ fun g _ => zero_smul ℝ g⟩

variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

/-- Distinct simple horizontal roots are obtuse. -/
theorem IsSimpleHorizontal.cartanForm_nonpos (he : IsSimpleHorizontal M l e)
    (hf : IsSimpleHorizontal M l f) (hne : e ≠ f) : cartanForm M e f ≤ 0 := by
  classical
  by_contra hpos
  push Not at hpos
  have hγ : IsRoot M (f - cartanForm M e f • e) := by
    have := hf.1.1.apply (reflectionOf M e)
    rwa [titsRepresentation_reflectionOf he.1.1, rootReflection_apply] at this
  rcases hγ.isHorizontalRoot_or_neg (l := l) (by simp [hf.1.2.2, he.1.2.2]) with hh | hh
  · have hmem' := hf.2 {f - cartanForm M e f • e, e}
      (fun g => if g = e then cartanForm M e f else 1) (fun g hg => ?_) ?_
    · rcases Finset.mem_insert.1 hmem' with h | h
      · exact he.1.1.ne_zero ((smul_eq_zero.1 (sub_eq_self.1 h.symm)).resolve_left hpos.ne')
      · exact hne (Finset.mem_singleton.1 h).symm
    · rcases Finset.mem_insert.1 hg with rfl | hg
      · exact ⟨hh, by split_ifs <;> linarith⟩
      · rw [Finset.mem_singleton.1 hg]
        exact ⟨he.1, by simp [hpos.le]⟩
    · have hd : f - cartanForm M e f • e ≠ e := fun h => hne
        (eq_of_eq_smul_of_nonneg he.1.1 he.1.2.1 hf.1.1 hf.1.2.1 (a := 1 + cartanForm M e f)
          (by rw [add_smul, one_smul]; exact eq_add_of_sub_eq h)).symm
      rw [Finset.sum_pair hd]
      simp [hd]
  · have hmem' := he.2 {f, -(f - cartanForm M e f • e)} (fun _ => (cartanForm M e f)⁻¹)
      (fun g hg => ⟨?_, (inv_pos.2 hpos).le⟩) ?_
    · rcases Finset.mem_insert.1 hmem' with h | h
      · exact hne h
      · refine hne ?_
        have h' : f = (cartanForm M e f - 1) • e := by
          rw [Finset.mem_singleton, neg_sub] at h
          rw [sub_smul, one_smul]
          linear_combination (norm := module) h
        exact (eq_of_eq_smul_of_nonneg he.1.1 he.1.2.1 hf.1.1 hf.1.2.1 h').symm
    · rcases Finset.mem_insert.1 hg with rfl | hg
      · exact hf.1
      · rw [Finset.mem_singleton.1 hg]
        exact hh
    · have hd : f ≠ -(f - cartanForm M e f • e) := fun h => hne
        (eq_of_eq_smul_of_nonneg he.1.1 he.1.2.1 hf.1.1 hf.1.2.1 (a := cartanForm M e f / 2)
          (by linear_combination (norm := module) (1 / 2 : ℝ) • h)).symm
      rw [Finset.sum_pair hd, ← smul_add, neg_sub, add_sub_cancel, inv_smul_smul₀ hpos.ne']

include hM hl hmem in
/-- The Coxeter element permutes the simple horizontal roots. -/
theorem IsSimpleHorizontal.apply_coxeter_pow (he : IsSimpleHorizontal M l e) (n : ℤ) :
    IsSimpleHorizontal M l (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) e) := by
  classical
  set c := M.toCoxeterSystem.wordProd l
  have hback : ∀ v, M.titsRepresentation (c ^ n) (M.titsRepresentation (c ^ (-n)) v) = v :=
    fun v => by rw [zpow_neg, Representation.self_inv_apply]
  refine ⟨he.1.apply_coxeter_pow hM hl hmem n, fun S b hS h => ?_⟩
  have hinj : Function.Injective (M.titsRepresentation (c ^ (-n))) :=
    Function.LeftInverse.injective hback
  have := he.2 (S.image (M.titsRepresentation (c ^ (-n))))
    (fun g => b (M.titsRepresentation (c ^ n) g))
    (by simp only [Finset.forall_mem_image, hback]
        exact fun g hg => ⟨(hS g hg).1.apply_coxeter_pow hM hl hmem _, (hS g hg).2⟩)
    (by rw [Finset.sum_image fun a _ a' _ h => hinj h]
        simp only [hback, ← map_smul, ← map_sum, ← h]
        rw [zpow_neg, Representation.inv_self_apply])
  obtain ⟨g, hg, hge⟩ := Finset.mem_image.1 this
  rwa [← hge, hback]

include hM hl hmem in
/-- The sum of a horizontal root over a period is a positive multiple of `δ`. -/
theorem IsHorizontalRoot.exists_sum_eq_smul (hα : IsHorizontalRoot M l α) :
    ∃ (p : ℕ) (t : ℝ), 0 < t ∧ ∑ k ∈ Finset.range p,
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ (k : ℤ)) α = t • nullVector M := by
  set c := M.toCoxeterSystem.wordProd l
  obtain ⟨p, hp, hfix⟩ := exists_pow_coxeter_eq_self hM hl hmem
  set v := ∑ k ∈ Finset.range p, M.titsRepresentation (c ^ (k : ℤ)) α with hv
  have hcv : M.titsRepresentation c v - v = 0 := by
    rw [hv, map_sum, ← Finset.sum_sub_distrib]
    simp only [← Module.End.mul_apply, ← map_mul, zpow_natCast, ← pow_succ']
    rw [Finset.sum_range_sub fun k => M.titsRepresentation (c ^ k) α, hfix α hα.2.2]
    simp
  obtain ⟨t, ht⟩ := (cartanForm_self_eq_zero_iff hM (x := v)).1 (by
    simpa [c, hcv] using eulerForm_coxeter_sub M hl hmem v v)
  obtain ⟨s, hs⟩ : ∃ s, 0 < α s := by
    by_contra h
    push Not at h
    exact hα.1.ne_zero (le_antisymm h hα.2.1)
  have hle : α s ≤ v s := by
    rw [hv, Finset.sum_apply]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun k : ℕ => M.titsRepresentation (c ^ (k : ℤ)) α s)
      (fun k _ => (hα.apply_coxeter_pow hM hl hmem (k : ℤ)).2.1 s) (Finset.mem_range.2 hp))
    simp
  refine ⟨p, t, ?_, ht⟩
  rw [ht, Pi.smul_apply, smul_eq_mul] at hle
  exact pos_of_mul_pos_left (hs.trans_le hle) (nullVector_pos hM s).le

include hM hl hmem in
/-- The horizontal roots with a zero coordinate in some rotation are finitely many. -/
theorem finite_setOf_isHorizontalRoot_zero :
    {g | IsHorizontalRoot M l g ∧ ∃ (n : ℤ) (s : B),
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) g s = 0}.Finite := by
  set c := M.toCoxeterSystem.wordProd l
  obtain ⟨p, κ, hp, -, ht⟩ := exists_transvection hM hl hmem
  refine (Set.finite_iUnion fun q : Fin p × B => ((finite_setOf_isRoot_supported hM
    (T := ({q.2}ᶜ : Set B)) ((Set.ne_univ_iff_exists_notMem _).2 ⟨q.2, by simp⟩)).image
      (M.titsRepresentation (c ^ (q.1 : ℤ))⁻¹))).subset ?_
  rintro g ⟨hg, n, s, hs⟩
  have hlt : (n % (p : ℤ)).toNat < p := by
    have := Int.emod_lt_of_pos n (Int.natCast_pos.2 hp)
    omega
  refine Set.mem_iUnion.2 ⟨(⟨_, hlt⟩, s), _, ⟨hg.1.apply _, fun r hr => ?_⟩,
    M.titsRepresentation.inv_self_apply _ g⟩
  rw [show r = s by simpa using hr]
  dsimp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))]
  rw [← Int.emod_add_mul_ediv n p, zpow_add, map_mul, Module.End.mul_apply, ht, hg.2.2] at hs
  simpa using hs

include hM hl hmem in
/-- **The simple horizontal roots** are finitely many, and every horizontal root is a nonnegative
combination of them. -/
theorem exists_simples : ∃ G : Finset (B → ℝ), (∀ e, e ∈ G ↔ IsSimpleHorizontal M l e) ∧
    ∀ α, IsHorizontalRoot M l α → ∃ b : (B → ℝ) → ℝ, (∀ g, 0 ≤ b g) ∧ α = ∑ g ∈ G, b g • g := by
  classical
  set c := M.toCoxeterSystem.wordProd l
  set Z := (finite_setOf_isHorizontalRoot_zero hM hl hmem).toFinset
  let Gen : Finset (B → ℝ) → Prop := fun G => G ⊆ Z ∧
    ∀ α, IsHorizontalRoot M l α → α ∈ PointedCone.hull ℝ (G : Set (B → ℝ))
  have hZ : Gen Z := by
    refine ⟨subset_rfl, fun α hα => ?_⟩
    obtain ⟨m, n, s, S, f, hm, -, hS, heq⟩ :=
      (hα.isPeriodicPos hM hl hmem).exists_eq_smul_add hM hl hmem
    have hmem' : ∀ g ∈ S, ∀ k : ℤ, M.titsRepresentation (c ^ k) g ∈ (Z : Set (B → ℝ)) := by
      intro g hg k
      refine (Set.Finite.mem_toFinset _).2
        ⟨(hS g hg).1.apply_coxeter_pow hM hl hmem k, n - k, s, ?_⟩
      rw [← Module.End.mul_apply, ← map_mul, ← zpow_add, sub_add_cancel]
      exact (hS g hg).2.2
    obtain ⟨g₀, hg₀⟩ : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have := hα.1.cartanForm_self
      rw [heq] at this
      simp at this
    obtain ⟨p, t, ht, hsum⟩ := (hS g₀ hg₀).1.exists_sum_eq_smul hM hl hmem
    rw [heq]
    refine add_mem ?_ (sum_mem fun g hg => PointedCone.smul_mem _ (hS g hg).2.1.le
      (PointedCone.subset_hull (by simpa using hmem' g hg 0)))
    rw [show nullVector M = t⁻¹ • ∑ k ∈ Finset.range p, M.titsRepresentation (c ^ (k : ℤ)) g₀ by
      rw [hsum, inv_smul_smul₀ ht.ne']]
    exact PointedCone.smul_mem _ hm (PointedCone.smul_mem _ (inv_nonneg.2 ht.le)
      (sum_mem fun k _ => PointedCone.subset_hull (hmem' g₀ hg₀ k)))
  obtain ⟨G, hG, hmin⟩ := Finset.exists_min_image (Z.powerset.filter Gen) Finset.card
    ⟨Z, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, hZ⟩⟩
  obtain ⟨-, hGZ, hgen⟩ := Finset.mem_filter.1 hG
  have hhor : ∀ g ∈ G, IsHorizontalRoot M l g := fun g hg =>
    ((Set.Finite.mem_toFinset _).1 (hGZ hg)).1
  refine ⟨G, fun e => ⟨fun he => ⟨hhor e he, fun S b hS h => ?_⟩, fun he => ?_⟩,
    fun α hα => exists_sum_eq_of_mem_hull (hgen α hα)⟩
  · by_contra heS
    -- express the members of `S` by `G` and collect the coefficient of `e`
    choose! a ha using fun g (hg : g ∈ S) => exists_sum_eq_of_mem_hull (hgen g (hS g hg).1)
    set C := ∑ g ∈ S, b g * a g e
    set rest := ∑ g ∈ S, b g • ∑ j ∈ G.erase e, a g j • j with hrest
    have hsplit : e = C • e + rest := by
      conv_lhs => rw [h]
      rw [hrest, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [mul_smul, ← smul_add, Finset.add_sum_erase _ (fun j => a g j • j) he, ← (ha g hg).2]
    rcases lt_or_ge C 1 with hC | hC
    · have hnot : e ∉ PointedCone.hull ℝ (↑(G.erase e) : Set (B → ℝ)) := fun hin => by
        refine (Finset.card_erase_lt_of_mem he).not_ge (hmin _ (Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hGZ),
            (Finset.erase_subset _ _).trans hGZ, fun α hα => ?_⟩))
        refine Submodule.span_le.2 (fun g hg => ?_) (hgen α hα)
        rcases eq_or_ne g e with rfl | hne
        · exact hin
        · exact PointedCone.subset_hull (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hg⟩))
      refine hnot ?_
      have heq : e = (1 - C)⁻¹ • rest := by
        rw [eq_inv_smul_iff₀ (sub_pos.2 hC).ne', sub_smul, one_smul]
        conv_lhs => arg 1; rw [hsplit]
        abel
      refine Set.mem_of_eq_of_mem heq ?_
      exact PointedCone.smul_mem _ (inv_nonneg.2 (sub_pos.2 hC).le) (sum_mem fun g hg =>
        PointedCone.smul_mem _ (hS g hg).2 (sum_mem fun j hj =>
          PointedCone.smul_mem _ ((ha g hg).1 j) (PointedCone.subset_hull hj)))
    · have hnn : ∀ g ∈ S, 0 ≤ b g • ∑ j ∈ G.erase e, a g j • j := fun g hg =>
        smul_nonneg (hS g hg).2 (Finset.sum_nonneg fun j hj =>
          smul_nonneg ((ha g hg).1 j) (hhor j (Finset.mem_of_mem_erase hj)).2.1)
      have hr0 : rest = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg hnn)
        rw [show rest = (1 - C) • e by
          rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' hsplit.symm]
        exact smul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hC) (hhor e he).2.1
      have hb : ∀ g ∈ S, b g = 0 := fun g hg => by
        rcases smul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hr0 g hg) with h0 | h0
        · exact h0
        refine absurd ?_ heS
        have hg' := (ha g hg).2
        rw [← Finset.add_sum_erase _ _ he, h0, add_zero] at hg'
        rwa [← eq_of_eq_smul_of_nonneg (hhor e he).1 (hhor e he).2.1 (hS g hg).1.1
          (hS g hg).1.2.1 hg']
      exact (hhor e he).1.ne_zero (h.trans (Finset.sum_eq_zero fun g hg => by
        rw [hb g hg, zero_smul]))
  · obtain ⟨b, hb, h⟩ := exists_sum_eq_of_mem_hull (hgen e he.1)
    exact he.2 G b (fun g hg => ⟨hhor g hg, hb g⟩) h

end GarsideBaxter
