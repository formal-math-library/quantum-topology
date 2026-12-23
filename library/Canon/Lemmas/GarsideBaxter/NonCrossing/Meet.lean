import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteShelling
import Canon.Lemmas.GarsideBaxter.NonCrossing.Lattice
import Canon.Lemmas.GarsideBaxter.NonCrossing.Carter

/-!
# Meets of non-crossing partitions

For a finite Coxeter group any two elements of the interval `[1, c]` below a Coxeter element have
a meet for the order in which `u` is a prefix of additive reflection length of `v`. The subspace
of an element is saturated, so the roots common to the subspaces of two elements have a
triangular basis, whose product is their meet.

* `GarsideBaxter.NonCrossing.rootProd_le`: a triangular product inside a subspace lies below.
* `GarsideBaxter.NonCrossing.exists_meet`: the meet.
-/

namespace GarsideBaxter.NonCrossing

open Matrix Module Submodule

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] {l : List B}

/-- The positive roots of a finite Coxeter group form a positive system. -/
theorem isPositiveSystem_roots [Finite M.Group] :
    IsPositiveSystem M.geometricCartanMatrix {α : B → ℝ | IsRoot M α ∧ 0 ≤ α} where
  posDef := posDef_geometricCartanMatrix M
  nonneg _ h := h.2
  norm b h := by simpa [cartanForm, Matrix.toBilin'_apply'] using h.1.cartanForm_self
  single_mem j := ⟨isRoot_single M j, Pi.single_nonneg.2 zero_le_one⟩
  refl_mem j b h hne := by
    have he : refl M.geometricCartanMatrix j b = M.titsRepresentation (M.simple j) b := by
      rw [titsRepresentation_simple, rootReflection_apply]
      simp [refl, cartanForm, Matrix.toBilin'_apply']
    rw [he]
    exact ⟨h.1.apply _, h.1.nonneg_simple_apply h.2 hne⟩

/-- The recursive Euler form on two basis vectors. -/
theorem wordForm_single_single (a b : B) : ∀ l : List B, l.Nodup → a ∈ l → b ∈ l →
    wordForm M.geometricCartanMatrix l (Pi.single a 1) (Pi.single b 1) = eulerMatrix M l a b
  | [], _, ha, _ => by simp at ha
  | s :: t, hl, ha, hb => by
    obtain ⟨hst, ht⟩ := List.nodup_cons.1 hl
    have hnot : ∀ {k : B} (w : B → ℝ), k ∉ t →
        wordForm M.geometricCartanMatrix t (Pi.single k 1) w = 0 := fun {k} w hk => by
      rw [wordForm_congr (x' := 0) (y' := w) t
        (fun j hj => by simp [show j ≠ k from fun e => hk (e ▸ hj)]) (fun _ _ => rfl),
        wordForm_zero_left]
    have hsum : ∀ {k : B}, k ∈ t → (t.map fun j => M.geometricCartanMatrix s j *
        (Pi.single k 1 : B → ℝ) j).sum = M.geometricCartanMatrix s k := fun {k} hk => by
      rw [sum_map_eq_sum ht fun j hj => by simp [show j ≠ k from fun e => hj (e ▸ hk)]]
      simp [Pi.single_apply]
    rw [wordForm]
    by_cases has : a = s
    · subst has
      rw [hnot _ hst, add_zero]
      by_cases hbs : b = a
      · subst hbs
        rw [List.sum_eq_zero]
        · simp [eulerMatrix]
        · simp +contextual [Pi.single_apply, show ∀ k ∈ t, k ≠ b from fun k hk e => hst (e ▸ hk)]
      · rw [hsum ((List.mem_cons.1 hb).resolve_left hbs)]
        simp [eulerMatrix, Ne.symm hbs, List.idxOf_cons_ne]
    · have hat := (List.mem_cons.1 ha).resolve_left has
      rw [Pi.single_eq_of_ne (Ne.symm has), zero_mul, zero_add]
      by_cases hbs : b = s
      · subst hbs
        rw [wordForm_congr (y' := 0) t (fun _ _ => rfl)
          (fun j hj => by simp [show j ≠ b from fun e => hst (e ▸ hj)]), wordForm_zero_right]
        simp [eulerMatrix, has]
      · rw [wordForm_single_single a b t ht hat ((List.mem_cons.1 hb).resolve_left hbs)]
        simp [eulerMatrix, List.idxOf_cons_ne, Ne.symm has, Ne.symm hbs]

/-- The recursive Euler form of the full word is the Euler form of the Coxeter element. -/
theorem wordForm_eq (hl : l.Nodup) (hmem : ∀ b, b ∈ l) (x y : B → ℝ) :
    wordForm M.geometricCartanMatrix l x y = eulerForm M l x y := by
  have h : wordBilin M.geometricCartanMatrix l = eulerForm M l :=
    (Pi.basisFun ℝ B).ext fun a => (Pi.basisFun ℝ B).ext fun b => by
      simp only [Pi.basisFun_apply, eulerForm_single]
      exact wordForm_single_single a b l hl (hmem a) (hmem b)
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The positive roots and their reflection translates, up to sign. -/
theorem roots_closed {a b : B → ℝ} (ha : IsRoot M a) (hb : IsRoot M b) :
    b - (a ⬝ᵥ M.geometricCartanMatrix *ᵥ b) • a ∈ {α : B → ℝ | IsRoot M α ∧ 0 ≤ α} ∨
      -(b - (a ⬝ᵥ M.geometricCartanMatrix *ᵥ b) • a) ∈ {α : B → ℝ | IsRoot M α ∧ 0 ≤ α} := by
  have hr : IsRoot M (b - (a ⬝ᵥ M.geometricCartanMatrix *ᵥ b) • a) := by
    have := hb.apply (reflectionOf M a)
    rw [titsRepresentation_reflectionOf ha, rootReflection_apply] at this
    simpa [cartanForm, Matrix.toBilin'_apply'] using this
  exact hr.nonneg_or_nonpos.imp (fun h => ⟨hr, h⟩) fun h => ⟨hr.neg, neg_nonneg.2 h⟩

variable [Finite M.Group] (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hl hmem in
/-- The subspace of an element of the interval is saturated. -/
theorem isSaturated_intervalSpace {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) :
    IsSaturated M.geometricCartanMatrix {α : B → ℝ | IsRoot M α ∧ 0 ≤ α} l
      (intervalSpace M u) := by
  obtain ⟨ts, ⟨hts, hinc⟩, -⟩ :=
    (hasLeastFirst_reflectionKey hl hmem).existsUnique_increasing hu
  have hspan := hts.intervalSpace_eq hl hmem finrank_ker_cartanForm_le_one hu
  have htri := hts.pairwise_positiveRoot hl hmem finrank_ker_cartanForm_le_one hu
  have hrange : intervalSpace M u = span ℝ (Set.range fun i => positiveRoot M (ts.get i)) := by
    rw [hspan, ← Set.range_list_get, ← Set.range_comp]
    rfl
  rw [hrange]
  refine isPositiveSystem_roots.isSaturated_span hl
    (fun i => ⟨(positiveRoot_spec (hts.isReflection _ (ts.get_mem i))).1,
      (positiveRoot_spec (hts.isReflection _ (ts.get_mem i))).2.1⟩)
    (fun i k hk => absurd (hmem k) hk) (fun i j hij => ?_)
    (fun a ha b hb => roots_closed ha.1 hb.1) fun b hb hbs => ?_
  · rw [wordForm_eq hl hmem]
    exact List.pairwise_iff_get.1 htri i j hij
  · obtain ⟨c, hc, hcb⟩ := exists_nonneg_sum_of_mem_intervalSpace hl hmem hu hts hinc hb.1 hb.2
      (hrange ▸ hbs)
    exact ⟨c, hc, by rw [Fintype.linearCombination_apply, hcb]⟩

include hl hmem in
/-- **Containment.** A triangular product of roots in the subspace of an element of the interval
lies below that element, and its subspace is the span of those roots. -/
theorem rootProd_le {v : M.Group}
    (hv : v ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a)
    (htri : as.Pairwise fun a b => eulerForm M l b a = 0)
    (hsub : ∀ a ∈ as, a ∈ intervalSpace M v) :
    reflectionLength M.toCoxeterSystem (rootProd M as) +
        reflectionLength M.toCoxeterSystem ((rootProd M as)⁻¹ * v) =
      reflectionLength M.toCoxeterSystem v ∧
    intervalSpace M (rootProd M as) = span ℝ {x | x ∈ as} := by
  have hker := finrank_ker_cartanForm_le_one (M := M)
  set u := rootProd M as
  set S := span ℝ {x | x ∈ as}
  set V := intervalSpace M v
  have hSV : S ≤ V := span_le.2 hsub
  let K : Submodule ℝ (B → ℝ) :=
    V ⊓ ⨅ a : {x // x ∈ as}, LinearMap.ker (eulerForm M l a.1)
  have hrange : LinearMap.range (M.titsRepresentation u - M.titsRepresentation v) ≤ K := by
    rintro _ ⟨y, rfl⟩
    have h1 := sub_titsRepresentation_mem_intervalSpace hl hmem hker hv y
    have h2 : y - M.titsRepresentation u y ∈ S := by
      rw [titsRepresentation_rootProd has]
      exact Triangular.sub_prod_mem_span as y
    refine ⟨?_, (mem_iInf _).2 fun a => LinearMap.mem_ker.2 ?_⟩
    · simpa using sub_mem h1 (hSV h2)
    · have h3 := eulerForm_sub_titsRepresentation hl hmem hker hv (hsub a.1 a.2) y
      have h4 := Triangular.apply_sub_prod (eulerForm_add_flip M hmem)
        (cartanForm_self_of_forall_isRoot has) htri (x := a.1) (subset_span a.2) y
      rw [← titsRepresentation_rootProd has] at h4
      simp only [LinearMap.sub_apply, map_sub] at h3 h4 ⊢
      linarith
  have hdisj : Disjoint S K := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxS, -, hxK⟩
    exact (mem_bot ℝ).2 (Triangular.eq_zero_of_forall_left (eulerForm_add_flip M hmem)
      (cartanForm_self_of_forall_isRoot has) htri hxS
      fun b hb => LinearMap.mem_ker.1 ((mem_iInf _).1 hxK ⟨b, hb⟩))
  have hdim : finrank ℝ S + finrank ℝ K ≤ finrank ℝ V := by
    have h := finrank_sup_add_finrank_inf_eq S K
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    exact h ▸ finrank_mono (sup_le hSV inf_le_left)
  rw [Triangular.finrank_span (eulerForm_add_flip M hmem) (cartanForm_self_of_forall_isRoot has)
    htri, finrank_intervalSpace hl hmem hker hv] at hdim
  have hw : reflectionLength M.toCoxeterSystem (u⁻¹ * v) ≤ finrank ℝ K := by
    rw [reflectionLength_eq_finrank M]
    have e : M.titsRepresentation (u⁻¹ * v) - 1 = -(M.titsRepresentation u⁻¹ ∘ₗ
        (M.titsRepresentation u - M.titsRepresentation v)) := by
      refine LinearMap.ext fun y => ?_
      simp
    rw [e, LinearMap.range_neg, LinearMap.range_comp]
    exact (finrank_map_le _ _).trans (finrank_mono hrange)
  have hle : reflectionLength M.toCoxeterSystem u ≤ as.length := reflectionLength_rootProd_le has
  have hge := reflectionLength_mul_le M.toCoxeterSystem u (u⁻¹ * v)
  rw [mul_inv_cancel_left] at hge
  have heq : reflectionLength M.toCoxeterSystem u +
      reflectionLength M.toCoxeterSystem (u⁻¹ * v) = reflectionLength M.toCoxeterSystem v := by
    omega
  exact ⟨heq, intervalSpace_eq_span hl hmem hker (mem_reflectionInterval_of_le heq hv) has rfl
    (by omega)⟩

include hl hmem in
/-- **Meets.** Two elements of the interval have a greatest common lower element. -/
theorem exists_meet {u v : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    (hv : v ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) :
    ∃ d, reflectionLength M.toCoxeterSystem d + reflectionLength M.toCoxeterSystem (d⁻¹ * u) =
        reflectionLength M.toCoxeterSystem u ∧
      reflectionLength M.toCoxeterSystem d + reflectionLength M.toCoxeterSystem (d⁻¹ * v) =
        reflectionLength M.toCoxeterSystem v ∧
      ∀ e, reflectionLength M.toCoxeterSystem e + reflectionLength M.toCoxeterSystem (e⁻¹ * u) =
          reflectionLength M.toCoxeterSystem u →
        reflectionLength M.toCoxeterSystem e + reflectionLength M.toCoxeterSystem (e⁻¹ * v) =
          reflectionLength M.toCoxeterSystem v →
        reflectionLength M.toCoxeterSystem e + reflectionLength M.toCoxeterSystem (e⁻¹ * d) =
          reflectionLength M.toCoxeterSystem d := by
  have hker := finrank_ker_cartanForm_le_one (M := M)
  have hsupp : ∀ x : B → ℝ, IsSupported l x := fun _ k hk => absurd (hmem k) hk
  obtain ⟨L, -, hLmem, hLp, hLspan⟩ := isPositiveSystem_roots.exists_triangular_spanning hl
    ((finite_setOf_isRoot M).subset fun a ha => ha.1)
    ((isSaturated_intervalSpace hl hmem hu).inf (isSaturated_intervalSpace hl hmem hv))
  have has : ∀ a ∈ L.reverse, IsRoot M a := fun a ha => (hLmem a (List.mem_reverse.1 ha)).1.1
  have htri : L.reverse.Pairwise fun a b => eulerForm M l b a = 0 := by
    rw [List.pairwise_reverse]
    exact hLp.imp fun h => by rwa [wordForm_eq hl hmem] at h
  obtain ⟨hdu, hd⟩ := rootProd_le hl hmem hu has htri
    fun a ha => (hLmem a (List.mem_reverse.1 ha)).2.1.1
  obtain ⟨hdv, -⟩ := rootProd_le hl hmem hv has htri
    fun a ha => (hLmem a (List.mem_reverse.1 ha)).2.1.2
  refine ⟨rootProd M L.reverse, hdu, hdv, fun e heu hev => ?_⟩
  have hei := mem_reflectionInterval_of_le heu hu
  obtain ⟨cs, hcs, hlc, hce⟩ := exists_minimal_rootList e
  obtain ⟨bs, hbs, hlb, hbq⟩ := exists_minimal_rootList (e⁻¹ * M.toCoxeterSystem.wordProd l)
  have htri' := (List.pairwise_append.1 (pairwise_append_of_mem hl hmem hker hei
    (fun a ha => (hcs a ha).1) (fun b hb => (hbs b hb).1) hce hbq hlc hlb).1).1
  refine hce ▸ (rootProd_le hl hmem (mem_reflectionInterval_of_le hdu hu)
    (fun a ha => (hcs a ha).1) htri' fun a ha => ?_).1
  have hae : a ∈ intervalSpace M e := by
    rw [intervalSpace_eq_span hl hmem hker hei (fun a ha => (hcs a ha).1) hce hlc]
    exact subset_span ha
  rw [hd, show {x | x ∈ L.reverse} = {x | x ∈ L} by simp]
  exact hLspan a (hcs a ha) ⟨intervalSpace_le heu hae, intervalSpace_le hev hae⟩ (hsupp a)

end GarsideBaxter.NonCrossing
