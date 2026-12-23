/-
Filtered complexes of integer counts with coefficients in a ring.
-/
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Canon.FurtherNotions.KnotFloer.HatHomology

/-!
# Complexes of integer counts

The generators of a complex have degrees and levels, and its differential has integer coefficients,
lowers the degrees by one and does not raise the levels.  If the associated graded complex is
acyclic over a ring, so is the complex.  If the integral homology is free and not zero modulo two,
this happens over no ring but the trivial one.

## Main definitions

* `FurtherNotions.KnotFloer.countMap R c`: the linear map over `R` with the matrix `c`.

## Main results

* `FurtherNotions.KnotFloer.exists_countMap_eq`: the complex is acyclic if its graded complex is.
* `FurtherNotions.KnotFloer.subsingleton_of_free`: free homology is not killed by a ring.
* `FurtherNotions.KnotFloer.exists_nontrivial_piece`: some bigraded part is not zero.
-/

namespace FurtherNotions.KnotFloer

open Finsupp FarFloer

variable {G : Type*} (R : Type*) [CommRing R] (c : G → G → ℤ)

/-- The linear map with the matrix `c`. -/
noncomputable abbrev countMap : (G →₀ R) →ₗ[R] (G →₀ R) :=
  linearCombination R fun x => ∑ᶠ y, single y (c x y : R)

variable {R c}

/-- Its coefficients. -/
theorem countMap_apply [Fintype G] (v : G →₀ R) (y : G) :
    countMap R c v y = ∑ x, v x * (c x y : R) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, Finsupp.add_apply, hv, hw, add_mul, Finset.sum_add_distrib]
  | single x a =>
    rw [countMap, linearCombination_single, Finsupp.smul_apply, finsum_eq_sum_of_fintype,
      finsetSum_apply,
      Finset.sum_eq_single y (fun y' _ h => single_eq_of_ne h.symm) (by simp), single_eq_same,
      Finset.sum_eq_single x (fun x' _ h => by rw [single_eq_of_ne h, zero_mul]) (by simp),
      single_eq_same, smul_eq_mul]

variable [Finite G] {M A : G → ℤ}

open Classical in
/-- **A filtered complex whose associated graded complex is acyclic is acyclic.** -/
theorem exists_countMap_eq (hM : ∀ x y, c x y ≠ 0 → M x = M y + 1)
    (hA : ∀ x y, c x y ≠ 0 → A y ≤ A x) (hsq : ∀ v, countMap R c (countMap R c v) = 0)
    (h : ∀ m s, ∀ v ∈ supported R R {x | M x = m ∧ A x = s},
      countMap R (fun x y => if A x = A y then c x y else 0) v = 0 →
        ∃ b ∈ supported R R {x | M x = m + 1 ∧ A x = s},
          countMap R (fun x y => if A x = A y then c x y else 0) b = v)
    (v : G →₀ R) (hv : countMap R c v = 0) : ∃ b, countMap R c b = v := by
  have := Fintype.ofFinite G
  let key : G → ℤ ×ₗ ℤ := fun x => toLex (A x, M x)
  suffices H : ∀ (n : ℕ) (v : G →₀ R), countMap R c v = 0 →
      (Finset.univ.filter fun x => ∃ y ∈ v.support, key x ≤ key y).card ≤ n →
        ∃ b, countMap R c b = v from H _ v hv le_rfl
  intro n
  induction n with
  | zero =>
    intro v _ hn
    refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have : x ∈ Finset.univ.filter fun x => ∃ y ∈ v.support, key x ≤ key y := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, le_rfl⟩
    exact absurd (Finset.card_pos.2 ⟨x, this⟩) (by omega)
  | succ n ih =>
    intro v hv hn
    rcases v.support.eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, by rw [map_zero, support_eq_empty.1 h0]⟩
    obtain ⟨y₀, hy₀, hmax⟩ := v.support.exists_max_image key h0
    have hle : ∀ x, v x ≠ 0 → A x < A y₀ ∨ A x = A y₀ ∧ M x ≤ M y₀ := fun x hx =>
      Prod.Lex.toLex_le_toLex.1 (hmax x (mem_support_iff.2 hx))
    set t := v.filter fun x => M x = M y₀ ∧ A x = A y₀
    have ht : ∀ x, t x = if M x = M y₀ ∧ A x = A y₀ then v x else 0 := fun x => filter_apply _ _ _
    obtain ⟨b, hb, hbt⟩ := h (M y₀) (A y₀) t (fun x hx => by
      by_contra hn
      exact mem_support_iff.1 hx ((ht x).trans (if_neg hn))) (Finsupp.ext fun y => by
        rw [countMap_apply, Finsupp.zero_apply]
        by_cases hy : M y₀ = M y + 1 ∧ A y = A y₀
        · refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
            ((countMap_apply v y).symm.trans (DFunLike.congr_fun hv y))
          by_cases hc : c x y = 0
          · simp [hc]
          by_cases hx : v x = 0
          · simp [ht, hx]
          have h1 := hM x y hc
          have h2 := hA x y hc
          have h3 := hle x hx
          rw [ht, if_pos ⟨by omega, by omega⟩, if_pos (by omega)]
        · refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hc : c x y = 0
          · simp [hc]
          have h1 := hM x y hc
          rw [ht]
          split_ifs with h2 h3
          · exact absurd ⟨by omega, by omega⟩ hy
          all_goals simp)
    have hlt : ∀ x ∈ (v - countMap R c b).support, key x < key y₀ := fun x hx => by
      by_contra hn
      have hn' : A y₀ < A x ∨ A y₀ = A x ∧ M y₀ ≤ M x :=
        Prod.Lex.toLex_le_toLex.1 (not_lt.1 hn)
      refine mem_support_iff.1 hx ?_
      have h1 : v x = t x := by
        rw [ht]
        by_cases hvx : v x = 0
        · rw [hvx, ite_self]
        · have := hle x hvx
          rw [if_pos ⟨by omega, by omega⟩]
      rw [Finsupp.sub_apply, h1, ← hbt, countMap_apply, countMap_apply, sub_eq_zero]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : b z = 0
      · simp [hz]
      by_cases hc : c z x = 0
      · simp [hc]
      have h2 : M z = M y₀ + 1 ∧ A z = A y₀ := hb (mem_support_iff.2 hz)
      have h3 := hM z x hc
      have h4 := hA z x hc
      rw [if_pos (by omega)]
    have hcard : (Finset.univ.filter fun x => ∃ y ∈ (v - countMap R c b).support,
        key x ≤ key y).card ≤ n := by
      refine Nat.le_of_lt_succ ((Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
        ⟨y₀, ?_, ?_⟩)).trans_le hn)
      · intro x hx
        obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.1 hx).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y₀, hy₀, hxy.trans (hlt y hy).le⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y₀, hy₀, le_rfl⟩
      · intro hx
        obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.1 hx).2
        exact lt_irrefl _ (hxy.trans_lt (hlt y hy))
    obtain ⟨b', hb'⟩ := ih (v - countMap R c b) (by rw [map_sub, hv, hsq, sub_zero]) hcard
    exact ⟨b' + b, by rw [map_add, hb', sub_add_cancel]⟩

/-- The reduction of integral chains to a ring. -/
noncomputable abbrev castChain (R : Type*) [CommRing R] : (G →₀ ℤ) →+ (G →₀ R) :=
  mapRange.addMonoidHom (Int.castAddHom R)

omit [Finite G] in
/-- It sends generators to generators. -/
theorem castChain_single (x : G) : castChain R (single x 1) = single x 1 := by
  simp [castChain]

/-- It commutes with the linear map of a matrix. -/
theorem countMap_castChain (v : G →₀ ℤ) :
    countMap R c (castChain R v) = castChain R (countMap ℤ c v) := by
  have := Fintype.ofFinite G
  ext y
  rw [countMap_apply]
  simp [castChain, countMap_apply]

/-- **Free homology cannot be killed by a ring**: a complex of integer counts with free homology
that is acyclic over a nontrivial ring is acyclic. -/
theorem subsingleton_of_free (hsq : ∀ v, countMap ℤ c (countMap ℤ c v) = 0)
    (hf : Module.Free ℤ (CyclesModBoundaries (countMap ℤ c))) [Nontrivial R]
    (hR : ∀ v, countMap R c v = 0 → ∃ b, countMap R c b = v) :
    Subsingleton (CyclesModBoundaries (countMap ℤ c)) := by
  by_contra hn
  rw [not_subsingleton_iff_nontrivial] at hn
  let B := Module.Free.chooseBasis ℤ (CyclesModBoundaries (countMap ℤ c))
  obtain ⟨i⟩ := B.index_nonempty
  obtain ⟨⟨v, hv⟩, hvB⟩ := Submodule.Quotient.mk_surjective _ (B i)
  have : Module.Projective ℤ ↥(LinearMap.range (countMap ℤ c)) := Module.Projective.of_free
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (countMap ℤ c).rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict _)
  have hσ' : ∀ w, countMap ℤ c (σ w) = w := fun w =>
    congrArg Subtype.val (LinearMap.congr_fun hσ w)
  let π : (G →₀ ℤ) →ₗ[ℤ] ↥(LinearMap.ker (countMap ℤ c)) :=
    (LinearMap.id - σ ∘ₗ (countMap ℤ c).rangeRestrict).codRestrict _ fun w => by
      simp [hσ']
  let F : (G →₀ ℤ) →ₗ[ℤ] ℤ := B.coord i ∘ₗ Submodule.mkQ _ ∘ₗ π
  have hπ : ∀ u (hu : countMap ℤ c u = 0), π u = ⟨u, hu⟩ := fun u hu => Subtype.ext (by
    have h0 : (countMap ℤ c).rangeRestrict u = 0 := Subtype.ext hu
    show u - σ ((countMap ℤ c).rangeRestrict u) = u
    rw [h0, map_zero, sub_zero])
  have hF0 : ∀ w, F (countMap ℤ c w) = 0 := fun w => by
    show B.coord i (Submodule.Quotient.mk (π (countMap ℤ c w))) = 0
    rw [hπ _ (hsq w)]
    refine (congrArg (B.coord i) ((Submodule.Quotient.mk_eq_zero _).2 ?_)).trans (map_zero _)
    exact ⟨w, rfl⟩
  have hF1 : F v = 1 := by
    show B.coord i (Submodule.Quotient.mk (π v)) = 1
    rw [hπ v hv, hvB, Module.Basis.coord_apply, B.repr_self, single_eq_same]
  let F' : (G →₀ R) →ₗ[R] R := linearCombination R fun x => (F (single x 1) : R)
  have hF' : ∀ w, F' (castChain R w) = F w := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw, Int.cast_add]
    | single x a =>
      have e : F (single x a) = a * F (single x 1) := by
        rw [← smul_eq_mul, ← map_smul, smul_single_one]
      simp [castChain, F', e]
  obtain ⟨b, hb⟩ := hR (castChain R v)
    (by rw [countMap_castChain, LinearMap.mem_ker.1 hv, map_zero])
  have h0 : F' ∘ₗ countMap R c = 0 := lhom_ext' fun x => LinearMap.ext_ring (by
    show F' (countMap R c (single x 1)) = 0
    rw [← castChain_single, countMap_castChain, hF', hF0, Int.cast_zero])
  have h1 := hF' v
  rw [← hb, hF1, Int.cast_one] at h1
  exact zero_ne_one ((LinearMap.congr_fun h0 b).symm.trans h1)

/-- The square over a ring. -/
theorem countMap_countMap (hsq : ∀ v, countMap ℤ c (countMap ℤ c v) = 0) (v : G →₀ R) :
    countMap R c (countMap R c v) = 0 :=
  LinearMap.congr_fun (f := countMap R c ∘ₗ countMap R c) (g := 0)
    (lhom_ext' fun x => LinearMap.ext_ring (by
      show countMap R c (countMap R c (single x 1)) = 0
      rw [← castChain_single, countMap_castChain, countMap_castChain, hsq, map_zero])) v

omit [Finite G] in
/-- The square of the linear map of a matrix whose square is zero. -/
theorem countMap_countMap_int [Fintype G] (h : ∀ x z, ∑ y, c x y * c y z = 0) (v : G →₀ ℤ) :
    countMap ℤ c (countMap ℤ c v) = 0 := by
  ext z
  simp only [countMap_apply, Int.cast_id, Finset.sum_mul, Finsupp.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero]

open Classical in
/-- **Some bigraded part is not zero.** -/
theorem exists_nontrivial_piece (hM : ∀ x y, c x y ≠ 0 → M x = M y + 1)
    (hA : ∀ x y, c x y ≠ 0 → A y ≤ A x) (hsq : ∀ v, countMap ℤ c (countMap ℤ c v) = 0)
    (hf : Module.Free ℤ (CyclesModBoundaries (countMap ℤ c)))
    (h2 : ∃ v, countMap (ZMod 2) c v = 0 ∧ v ∉ LinearMap.range (countMap (ZMod 2) c))
    (R : Type*) [CommRing R] [Nontrivial R] : ∃ m s, Nontrivial (IsHatHomology.piece
      (countMap R (fun x y => if A x = A y then c x y else 0)) M A m s) := by
  by_contra! hn
  have hs := subsingleton_of_free (R := R) hsq hf (exists_countMap_eq hM hA (countMap_countMap hsq)
    fun m s v hv hdv => by
      have h := Submodule.comap_subtype_eq_top.1
        (Submodule.Quotient.subsingleton_iff.1 (hn m s))
      obtain ⟨b, hb, hbv⟩ := h ⟨hdv, hv⟩
      exact ⟨b, hb, hbv⟩)
  obtain ⟨v, hv, hv'⟩ := h2
  have := FarFloer.subsingleton_cyclesModBoundaries_modTwo c (fun x y => (c x y : ZMod 2))
    (fun _ _ => rfl) hsq hs
  have h0 := (Submodule.Quotient.mk_eq_zero _ (x := (⟨v, hv⟩ : ↥(LinearMap.ker
    (countMap (ZMod 2) c))))).1 (this.allEq _ 0)
  exact hv' h0

end FurtherNotions.KnotFloer
