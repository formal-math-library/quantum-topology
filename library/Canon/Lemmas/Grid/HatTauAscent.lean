/-
From a low cycle of the complex with all variables set to zero to a class of the hat complex.
-/
import Canon.Lemmas.Grid.ConstantTerms
import Canon.Lemmas.Grid.HatTauInvariant

/-!
# Climbing from `C̃(G)` to `Ĉ(G)`

Let `v` be a combination of grid states in the level `K` that is killed by the map counting the
empty rectangles without `O`.  It is a cycle modulo all the variables.  Removing the variables one
at a time, the differential of a lift is divided by the variable removed: the result is a cycle in
the level one higher, and its constant term is the image of that of the lift under the map
counting the rectangles with that `O` only.

* `Grid.Diagram.IsPartialCycle.hasHatCycle`: if all variables but `U_i` have been removed and a
  functional that kills the boundaries is non-zero on the constant term, the level reached has a
  class of `Ĉ(G)`.
* `Grid.Diagram.not_hasHatCycle_of_functional`: with a unique class, a functional that kills the
  boundaries and the low states bounds the levels with a class from below.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The chains that are combinations of multiples of the variables of the columns in `S`. -/
private noncomputable def varsSubmodule (S : Finset (Fin n)) :
    Submodule (MvPolynomial (Fin n) (ZMod 2))
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :=
  ⨆ i ∈ S, LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2))
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (MvPolynomial.X i))

private theorem differential_mem_vars (G : Diagram n) {S : Finset (Fin n)}
    {a : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} (ha : a ∈ varsSubmodule S) :
    G.differential (ZMod 2) (fun _ => 1) a ∈ varsSubmodule S := by
  refine (iSup₂_le fun i hi => ?_ : varsSubmodule S ≤
    (varsSubmodule S).comap (G.differential (ZMod 2) fun _ => 1)) ha
  rintro _ ⟨e, rfl⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ?_)
  exact ⟨G.differential (ZMod 2) (fun _ => 1) e, by simp⟩

private theorem coeffMap_eq_zero_of_mem_vars {S : Finset (Fin n)} {m : Fin n →₀ ℕ}
    (hm : ∀ i ∈ S, m i = 0) {a : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (ha : a ∈ varsSubmodule S) : coeffMap n m a = 0 := by
  unfold varsSubmodule at ha
  induction ha using Submodule.iSup_induction' with
  | mem i x hx =>
    by_cases hi : i ∈ S
    · rw [iSup_pos hi] at hx
      obtain ⟨e, rfl⟩ := hx
      exact coeffMap_X_smul_eq_zero (hm i hi) e
    · rw [iSup_neg hi, Submodule.mem_bot] at hx
      rw [hx, map_zero]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]

/-- A chain, with the monomials that involve a variable of a column in `S` left out. -/
private noncomputable def reduce (S : Finset (Fin n))
    (a : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
  Finsupp.onFinset a.support
    (fun x => ∑ m ∈ (a x).support with ∀ i ∈ S, m i = 0,
      MvPolynomial.monomial m (MvPolynomial.coeff m (a x)))
    fun x hx => by
      rw [Finsupp.mem_support_iff]
      intro h
      rw [h] at hx
      simp at hx

private theorem coeff_reduce (S : Finset (Fin n))
    (a : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (x : Equiv.Perm (Fin n))
    (m : Fin n →₀ ℕ) : MvPolynomial.coeff m (reduce S a x) =
      if ∀ i ∈ S, m i = 0 then MvPolynomial.coeff m (a x) else 0 := by
  classical
  unfold reduce
  rw [Finsupp.onFinset_apply, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter,
    MvPolynomial.mem_support_iff]
  split_ifs with h h' h' <;> simp_all

private theorem sub_reduce_mem (S : Finset (Fin n))
    (a : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    a - reduce S a ∈ varsSubmodule S := by
  classical
  rw [← Finsupp.sum_single (a - reduce S a)]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [← MvPolynomial.support_sum_monomial_coeff ((a - reduce S a) x), ← Finsupp.singleAddHom_apply,
    map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, Finsupp.sub_apply, MvPolynomial.coeff_sub, coeff_reduce] at hm
  split_ifs at hm with h
  · exact absurd (sub_self _) hm
  · push Not at h
    obtain ⟨i, hi, hmi⟩ := h
    obtain ⟨q, hq⟩ := (MvPolynomial.X_dvd_monomial
      (r := MvPolynomial.coeff m ((a - reduce S a) x))).2 (Or.inr hmi)
    refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ?_)
    exact ⟨Finsupp.single x q,
      (Finsupp.smul_single _ x q).trans (congrArg (Finsupp.single x) hq.symm)⟩

private theorem reduce_mem_level (G : Diagram n) (S : Finset (Fin n)) {s : G.Component → ℚ}
    {a : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (ha : a ∈ G.alexanderFiltration (ZMod 2) s) :
    reduce S a ∈ G.alexanderFiltration (ZMod 2) s := by
  rw [G.mem_alexanderFiltration_iff] at ha ⊢
  intro x m hm
  refine ha x m ?_
  rw [MvPolynomial.mem_support_iff, coeff_reduce] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm with h
  · exact hm
  · exact absurd rfl hm

/-- `v` is the constant term of a chain of the level `K` that is a cycle modulo the variables of
the columns in `S`. -/
def IsPartialCycle (G : Diagram n) (S : Finset (Fin n)) (K : ℤ)
    (v : Equiv.Perm (Fin n) →₀ ZMod 2) : Prop :=
  ∃ a ∈ G.alexanderFiltration (ZMod 2) (fun _ => (K : ℚ)),
    G.differential (ZMod 2) (fun _ => 1) a ∈ varsSubmodule S ∧ coeffMap n 0 a = v

/-- A combination of low states killed by the rectangles without `O` is a cycle modulo all the
variables. -/
theorem isPartialCycle_univ (G : Diagram n) {K : ℤ} {v : Equiv.Perm (Fin n) →₀ ZMod 2}
    (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | ∀ comp, G.alexander x comp ≤ (K : ℚ)})
    (h0 : G.rectCount ∅ v = 0) : G.IsPartialCycle Finset.univ K v := by
  refine ⟨constLift n v, G.constLift_mem_alexanderFiltration hv, ?_, coeffMap_zero_constLift v⟩
  set d := G.differential (ZMod 2) (fun _ => 1) (constLift n v)
  have hr : reduce Finset.univ d = 0 := by
    ext x m
    rw [coeff_reduce, Finsupp.zero_apply, MvPolynomial.coeff_zero]
    split_ifs with h
    · obtain rfl : m = 0 := Finsupp.ext fun i => h i (Finset.mem_univ i)
      rw [← coeffMap_apply, G.coeffMap_zero_differential, coeffMap_zero_constLift, h0,
        Finsupp.zero_apply]
    · rfl
  simpa [hr] using sub_reduce_mem Finset.univ d

/-- **Removing one variable**: the level rises by one and the constant term is moved by the map
counting the rectangles with the `O` of that column only. -/
theorem IsPartialCycle.erase {G : Diagram n} (hG : ∀ j j', G.comp j = G.comp j')
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) {K : ℤ} {v : Equiv.Perm (Fin n) →₀ ZMod 2}
    (h : G.IsPartialCycle S K v) :
    G.IsPartialCycle (S.erase i) (K + 1) (G.rectCount {i} v) := by
  classical
  obtain ⟨a₀, ha₀, hd₀, rfl⟩ := h
  set d := G.differential (ZMod 2) (fun _ => 1) with hddef
  set a := reduce S a₀ with hadef
  have ha : a ∈ G.alexanderFiltration (ZMod 2) (fun _ => (K : ℚ)) := G.reduce_mem_level S ha₀
  have hda : d a ∈ varsSubmodule S := by
    have h1 := sub_mem hd₀ (G.differential_mem_vars (sub_reduce_mem S a₀))
    rwa [← map_sub, sub_sub_cancel] at h1
  have hv : coeffMap n 0 a = coeffMap n 0 a₀ := by
    ext x
    rw [coeffMap_apply, coeffMap_apply, hadef, coeff_reduce, if_pos fun _ _ => Finsupp.zero_apply ..]
  set r := reduce (S.erase i) (d a) with hrdef
  have hsub : varsSubmodule (S.erase i) ≤ varsSubmodule S :=
    biSup_mono fun j hj => Finset.mem_of_mem_erase hj
  have hrS : r ∈ varsSubmodule S := by
    simpa using sub_mem hda (hsub (sub_reduce_mem (S.erase i) (d a)))
  let b : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
    r.mapRange (fun p => p.divMonomial (Finsupp.single i 1)) (by simp)
  have hb : ∀ x m, MvPolynomial.coeff m (b x) =
      MvPolynomial.coeff (Finsupp.single i 1 + m) (r x) := fun x m => by
    simp [b, MvPolynomial.coeff_divMonomial]
  have hXb : (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • b = r := by
    ext x m
    rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_X_mul']
    split_ifs with hm
    · rw [hb, add_tsub_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hm)))]
    · rw [Finsupp.notMem_support_iff] at hm
      by_cases hgood : ∀ j ∈ S.erase i, m j = 0
      · have h1 := DFunLike.congr_fun (coeffMap_eq_zero_of_mem_vars (m := m) (fun j hj =>
          if hji : j = i then hji ▸ hm else hgood j (Finset.mem_erase.2 ⟨hji, hj⟩)) hrS) x
        rw [coeffMap_apply, Finsupp.zero_apply] at h1
        exact h1.symm
      · rw [hrdef, coeff_reduce, if_neg hgood]
  refine ⟨b, ?_, ?_, ?_⟩
  · have h1 : r ∈ G.alexanderFiltration (ZMod 2) (fun _ => (K : ℚ)) :=
      G.reduce_mem_level _ (G.differential_mem_alexanderFiltration (ZMod 2) _ ha)
    rw [← hXb] at h1
    refine G.alexanderFiltration_mono (ZMod 2) (fun comp => ?_)
      (G.mem_alexanderFiltration_of_X_smul_mem (ZMod 2) i h1)
    obtain ⟨j, rfl⟩ := G.comp_surjective comp
    rw [Pi.add_apply, hG j i, Pi.single_eq_same]
    push_cast
    exact le_rfl
  · -- the differential of the quotient has only removed variables
    set e := reduce (S.erase i) (d b)
    have he : e = 0 := by
      ext x m
      rw [coeff_reduce, Finsupp.zero_apply, MvPolynomial.coeff_zero]
      split_ifs with hm
      · have h1 : d r ∈ varsSubmodule (S.erase i) := by
          have h2 := G.differential_mem_vars (sub_reduce_mem (S.erase i) (d a))
          rw [map_sub, hddef, show G.differential (ZMod 2) (fun _ => 1)
              (G.differential (ZMod 2) (fun _ => 1) a) = 0 from LinearMap.congr_fun
              (G.differential_comp_differential_of_two_eq_zero (ZMod 2) rfl fun _ => 1) a,
            zero_sub, Submodule.neg_mem_iff] at h2
          exact h2
        rw [← hXb, map_smul] at h1
        have h2 := DFunLike.congr_fun (coeffMap_eq_zero_of_mem_vars
          (m := Finsupp.single i 1 + m) (fun j hj => by
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), hm j hj,
              add_zero]) h1) x
        rw [coeffMap_apply, Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_X_mul,
          Finsupp.zero_apply] at h2
        exact h2
      · rfl
    simpa [e, he] using sub_reduce_mem (S.erase i) (d b)
  · ext x
    rw [coeffMap_apply, hb, add_zero, hrdef, coeff_reduce, if_pos fun j hj =>
      Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← coeffMap_apply, hddef, G.coeffMap_single_differential, hv]
    have h0 : coeffMap n (Finsupp.single i 1) a = 0 := by
      ext y
      rw [coeffMap_apply, hadef, coeff_reduce, if_neg, Finsupp.zero_apply]
      exact fun h => one_ne_zero ((Finsupp.single_eq_same (a := i) (b := 1)).symm.trans (h i hi))
    rw [h0, map_zero, zero_add]

private theorem exists_smul_eq_of_mem_vars {i : Fin n}
    {a : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (ha : a ∈ varsSubmodule {i}) :
    ∃ f, a = (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f := by
  have h : varsSubmodule ({i} : Finset (Fin n)) = LinearMap.range (LinearMap.lsmul
      (MvPolynomial (Fin n) (ZMod 2)) (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
      (MvPolynomial.X i)) := by simp [varsSubmodule]
  rw [h] at ha
  exact ha.imp fun _ hf => hf.symm

/-- A functional that kills the images of the states under the rectangles without `O` kills the
constant terms of the boundaries modulo a variable. -/
private theorem apply_coeffMap_eq_zero (G : Diagram n) {i : Fin n}
    {ε : (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hε : ∀ x, ε (G.rectCount ∅ (Finsupp.single x 1)) = 0)
    {z e g : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (he : z - G.differential (ZMod 2) (fun _ => 1) e =
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • g) :
    ε (coeffMap n 0 z) = 0 := by
  have h0 : ε.comp (G.rectCount ∅) = 0 := Finsupp.lhom_ext' fun x => LinearMap.ext_ring (hε x)
  have h1 := congrArg (coeffMap n 0) he
  rw [map_sub, G.coeffMap_zero_differential, coeffMap_X_smul_eq_zero (by simp) g,
    sub_eq_zero] at h1
  rw [h1]
  exact LinearMap.congr_fun h0 _

/-- **A class from an ascent**: a cycle modulo `U_i` whose constant term is not killed by a
functional that kills the boundaries gives a class of `Ĉ(G)`. -/
theorem IsPartialCycle.hasHatCycle {G : Diagram n} {i : Fin n} {K : ℤ}
    {v : Equiv.Perm (Fin n) →₀ ZMod 2} (h : G.IsPartialCycle {i} K v)
    (ε : (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hε : ∀ x, ε (G.rectCount ∅ (Finsupp.single x 1)) = 0) (hv : ε v ≠ 0) :
    G.HasHatCycle i K := by
  obtain ⟨a, ha, hd, rfl⟩ := h
  exact ⟨a, ha, exists_smul_eq_of_mem_vars hd,
    fun e g he => hv (G.apply_coeffMap_eq_zero hε he)⟩

/-- **A lower bound from a functional**: let the class of `Ĉ(G)` be unique, let the functional
kill the boundaries and the states of level at most `k`, and let it be non-zero on some class;
then no class has level `k`. -/
theorem not_hasHatCycle_of_functional {G : Diagram n} {i : Fin n}
    (hu : G.HasUniqueHatClass i) {k K : ℤ}
    {v : Equiv.Perm (Fin n) →₀ ZMod 2} (h : G.IsPartialCycle {i} K v)
    (ε : (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hε : ∀ x, ε (G.rectCount ∅ (Finsupp.single x 1)) = 0) (hv : ε v ≠ 0)
    (hk : ∀ x, (∀ comp, G.alexander x comp ≤ (k : ℚ)) → ε (Finsupp.single x 1) = 0) :
    ¬ G.HasHatCycle i k := by
  rintro ⟨c, hc, ⟨f, hf⟩, hne⟩
  obtain ⟨a, ha, hd, rfl⟩ := h
  obtain ⟨g, hg⟩ := exists_smul_eq_of_mem_vars hd
  obtain ⟨e, g', he⟩ := hu hf hg hne fun e g' he => hv (G.apply_coeffMap_eq_zero hε he)
  have h2 := G.apply_coeffMap_eq_zero hε he
  have hc0 : ε (coeffMap n 0 c) = 0 := by
    rw [← Finsupp.sum_single (coeffMap n 0 c), Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [← Finsupp.smul_single_one, map_smul, hk x (G.coeffMap_zero_mem_supported hc hx),
      smul_zero]
  rw [map_sub, map_sub, hc0, zero_sub, neg_eq_zero] at h2
  exact hv h2

end Diagram

end Grid
