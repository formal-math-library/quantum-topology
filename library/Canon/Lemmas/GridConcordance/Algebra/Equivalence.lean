/-
Filtered chain homotopy equivalence is an equivalence relation.
-/
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.LinearAlgebra.BasisFiber
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Filtered chain homotopy equivalence

Filtered chain homotopy equivalence is reflexive, symmetric and transitive, and isomorphisms that
keep grading and levels give it; the same for filtered complexes and bijections of generators.

## Main results

* `GridConcordance.FilteredHomotopyEquivalent.refl`, `.symm`, `.trans`, `.of_linearEquiv`.
* `GridConcordance.FilteredHomotopyEquivalent.IsComplex.of_supported`,
  `GridConcordance.FilteredComplex.isComplex`: based complexes, and filtered complexes, obey the
  laws of a filtered chain complex.
* `GridConcordance.FilteredComplex.monotone_filtration`, `.exists_filtration_bounds`: the
  filtration increases and is bounded.
* `GridConcordance.FilteredComplex.Equivalent.refl`, `.symm`, `.trans`, `.of_generatorEquiv`.
-/

namespace GridConcordance

namespace FilteredHomotopyEquivalent

variable {R A B C ι : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Preorder ι] {gA : ℤ → Submodule R A} {lA : ι → Submodule R A}
  {dA : A →ₗ[R] A} {gB : ℤ → Submodule R B} {lB : ι → Submodule R B} {dB : B →ₗ[R] B}
  {gC : ℤ → Submodule R C} {lC : ι → Submodule R C} {dC : C →ₗ[R] C}

/-- In a filtered chain complex the module is the direct sum of its pieces. -/
theorem IsComplex.grade_isInternal (hA : IsComplex gA lA dA) :
    DirectSum.IsInternal gA :=
  hA.1

/-- In a filtered chain complex the levels increase. -/
theorem IsComplex.level_mono (hA : IsComplex gA lA dA) :
    Monotone lA :=
  hA.2.1

/-- In a filtered chain complex the large levels are the whole module. -/
theorem IsComplex.exists_level_eq_top (hA : IsComplex gA lA dA) :
    ∃ s₀, ∀ s, s₀ ≤ s → lA s = ⊤ :=
  hA.2.2.1

/-- In a filtered chain complex the levels are graded. -/
theorem IsComplex.level_le_iSup_inf_grade (hA : IsComplex gA lA dA) :
    ∀ s, lA s ≤ ⨆ e, lA s ⊓ gA e :=
  hA.2.2.2.1

/-- In a filtered chain complex the differential keeps the levels. -/
theorem IsComplex.d_mem_level (hA : IsComplex gA lA dA) :
    ∀ s, ∀ a ∈ lA s, dA a ∈ lA s :=
  hA.2.2.2.2.1

/-- In a filtered chain complex the differential lowers the degree by one. -/
theorem IsComplex.d_mem_grade (hA : IsComplex gA lA dA) :
    ∀ e, ∀ a ∈ gA e, dA a ∈ gA (e - 1) :=
  hA.2.2.2.2.2.1

/-- In a filtered chain complex the differential squares to zero. -/
theorem IsComplex.d_comp_d (hA : IsComplex gA lA dA) :
    dA ∘ₗ dA = 0 :=
  hA.2.2.2.2.2.2

/-- Filtered homotopy equivalence is reflexive. -/
theorem refl (hA : IsComplex gA lA dA) : FilteredHomotopyEquivalent gA lA dA gA lA dA :=
  ⟨hA, hA, LinearMap.id, LinearMap.id, 0, 0, fun _ _ h => h, fun _ _ h => h,
    fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, fun _ _ h => h, fun _ _ h => h,
    fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, rfl, rfl, by simp, by simp⟩

/-- Filtered homotopy equivalence is symmetric. -/
theorem symm (e : FilteredHomotopyEquivalent gA lA dA gB lB dB) :
    FilteredHomotopyEquivalent gB lB dB gA lA dA := by
  obtain ⟨hA, hB, f, g, h, h', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := e
  exact ⟨hB, hA, g, f, h', h, h2, h1, h4, h3, h6, h5, h8, h7, h10, h9, h12, h11⟩

/-- Filtered homotopy equivalence is transitive. -/
theorem trans (e : FilteredHomotopyEquivalent gA lA dA gB lB dB)
    (e' : FilteredHomotopyEquivalent gB lB dB gC lC dC) :
    FilteredHomotopyEquivalent gA lA dA gC lC dC := by
  obtain ⟨hA, -, f, g, h, h', f1, g1, u1, u1', f2, g2, u2, u2', fd, gd, r, r'⟩ := e
  obtain ⟨-, hC, p, q, k, k', p1, q1, v1, v1', p2, q2, v2, v2', pd, qd, s, s'⟩ := e'
  refine ⟨hA, hC, p ∘ₗ f, g ∘ₗ q, h + g ∘ₗ k ∘ₗ f, k' + p ∘ₗ h' ∘ₗ q,
    fun e a ha => p1 e _ (f1 e a ha), fun e c hc => g1 e _ (q1 e c hc),
    fun e a ha => add_mem (u1 e a ha) (g1 _ _ (v1 e _ (f1 e a ha))),
    fun e c hc => add_mem (v1' e c hc) (p1 _ _ (u1' e _ (q1 e c hc))),
    fun t a ha => p2 t _ (f2 t a ha), fun t c hc => g2 t _ (q2 t c hc),
    fun t a ha => add_mem (u2 t a ha) (g2 _ _ (v2 t _ (f2 t a ha))),
    fun t c hc => add_mem (v2' t c hc) (p2 _ _ (u2' t _ (q2 t c hc))), ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_assoc, fd, ← LinearMap.comp_assoc, pd, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, qd, ← LinearMap.comp_assoc, gd, LinearMap.comp_assoc]
  · refine LinearMap.ext fun a => ?_
    have hr := LinearMap.congr_fun r a
    have hs := congrArg g (LinearMap.congr_fun s (f a))
    have hfa := LinearMap.congr_fun fd a
    have hgk := LinearMap.congr_fun gd (k (f a))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, map_sub] at hr hs hfa hgk ⊢
    rw [← hfa, hgk] at hs
    calc _ = (dA (h a) + h (dA a)) + (dA (g (k (f a))) + g (k (f (dA a)))) := by abel
      _ = (g (f a) - a) + (g (q (p (f a))) - g (f a)) := by rw [hr, hs]
      _ = _ := by abel
  · refine LinearMap.ext fun c => ?_
    have hr := congrArg p (LinearMap.congr_fun r' (q c))
    have hs := LinearMap.congr_fun s' c
    have hqc := LinearMap.congr_fun qd c
    have hpk := LinearMap.congr_fun pd (h' (q c))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, map_sub] at hr hs hqc hpk ⊢
    rw [← hqc, hpk] at hr
    calc _ = (dC (k' c) + k' (dC c)) + (dC (p (h' (q c))) + p (h' (q (dC c)))) := by abel
      _ = (p (q c) - c) + (p (f (g (q c))) - p (q c)) := by rw [hr, hs]
      _ = _ := by abel

/-- A linear isomorphism that carries grading, levels and endomorphisms of a filtered chain
complex onto those of other data makes these a filtered chain complex. -/
theorem IsComplex.of_linearEquiv (hA : IsComplex gA lA dA) (e : A ≃ₗ[R] B)
    (hg : ∀ j, (gA j).map e.toLinearMap = gB j) (hl : ∀ t, (lA t).map e.toLinearMap = lB t)
    (hd : ∀ a, e (dA a) = dB (e a)) : IsComplex gB lB dB := by
  have hgB : gB = fun j => Submodule.orderIsoMapComap e (gA j) := funext fun j => (hg j).symm
  have hlB : lB = fun t => Submodule.orderIsoMapComap e (lA t) := funext fun t => (hl t).symm
  subst hgB hlB
  refine ⟨?_, fun s t h => (Submodule.orderIsoMapComap e).monotone (hA.level_mono h), ?_,
    fun s => ?_, ?_, ?_, LinearMap.ext fun b => ?_⟩
  · obtain ⟨hi, ht⟩ :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top gA).1 hA.grade_isInternal
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨hi.map_orderIso _, ?_⟩
    rw [← OrderIso.map_iSup, ht, OrderIso.map_top]
  · obtain ⟨s₀, hs₀⟩ := hA.exists_level_eq_top
    exact ⟨s₀, fun s hs => by simp only [hs₀ s hs, OrderIso.map_top]⟩
  · refine ((Submodule.orderIsoMapComap e).monotone (hA.level_le_iSup_inf_grade s)).trans
      (le_of_eq ?_)
    simp only [OrderIso.map_iSup, OrderIso.map_inf]
  · rintro s _ ⟨a, ha, rfl⟩
    exact ⟨dA a, hA.d_mem_level s a ha, hd a⟩
  · rintro j _ ⟨a, ha, rfl⟩
    exact ⟨dA a, hA.d_mem_grade j a ha, hd a⟩
  · obtain ⟨a, rfl⟩ := e.surjective b
    rw [LinearMap.comp_apply, ← hd, ← hd,
      show dA (dA a) = 0 from LinearMap.congr_fun hA.d_comp_d a, map_zero, LinearMap.zero_apply]

/-- Shifting the degrees of a filtered chain complex gives a filtered chain complex. -/
theorem IsComplex.shift (hA : IsComplex gA lA dA) (c : ℤ) :
    IsComplex (fun e => gA (e + c)) lA dA := by
  obtain ⟨hi, ht⟩ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top gA).1 hA.grade_isInternal
  refine ⟨(DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨hi.comp (add_left_injective c), ((Equiv.addRight c).iSup_comp (g := gA)).trans ht⟩,
    hA.level_mono, hA.exists_level_eq_top,
    fun s => (hA.level_le_iSup_inf_grade s).trans
      ((Equiv.addRight c).iSup_comp (g := fun e => lA s ⊓ gA e)).ge,
    hA.d_mem_level, fun e a ha => ?_, hA.d_comp_d⟩
  have h := hA.d_mem_grade (e + c) a ha
  rwa [add_sub_right_comm] at h

/-- A linear isomorphism of a filtered chain complex that commutes with the endomorphisms and
carries grading and levels into each other in both directions gives a filtered homotopy
equivalence. -/
theorem of_linearEquiv (hA : IsComplex gA lA dA) (e : A ≃ₗ[R] B)
    (hg : ∀ j, ∀ a ∈ gA j, e a ∈ gB j) (hg' : ∀ j, ∀ b ∈ gB j, e.symm b ∈ gA j)
    (hl : ∀ t, ∀ a ∈ lA t, e a ∈ lB t) (hl' : ∀ t, ∀ b ∈ lB t, e.symm b ∈ lA t)
    (hd : ∀ a, e (dA a) = dB (e a)) : FilteredHomotopyEquivalent gA lA dA gB lB dB := by
  have hB : IsComplex gB lB dB := hA.of_linearEquiv e
    (fun j => le_antisymm (Submodule.map_le_iff_le_comap.2 (hg j))
      fun b hb => ⟨e.symm b, hg' j b hb, e.apply_symm_apply b⟩)
    (fun t => le_antisymm (Submodule.map_le_iff_le_comap.2 (hl t))
      fun b hb => ⟨e.symm b, hl' t b hb, e.apply_symm_apply b⟩) hd
  refine ⟨hA, hB, e.toLinearMap, e.symm.toLinearMap, 0, 0, hg, hg', fun _ _ _ => zero_mem _,
    fun _ _ _ => zero_mem _, hl, hl', fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _,
    LinearMap.ext hd, LinearMap.ext fun b => e.injective ?_, ?_, ?_⟩
  · simp [hd]
  · simp
  · simp

/-- A module with a basis indexed by `α`, the basis vectors having degrees and levels bounded
above, and a differential of square zero that lowers the degree of every basis vector by one
without raising its level, obey the laws of a filtered chain complex. -/
theorem IsComplex.of_supported {α : Type*} {deg lev : α → ℤ}
    {d : (α →₀ R) →ₗ[R] (α →₀ R)}
    (hd : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, deg y = deg x - 1 ∧ lev y ≤ lev x)
    (hdd : ∀ x, d (d (Finsupp.single x 1)) = 0) (hbdd : ∃ b, ∀ x, lev x ≤ b) :
    IsComplex (fun e => Finsupp.supported R R {x | deg x = e})
      (fun m : ℤ => Finsupp.supported R R {x | lev x ≤ m}) d := by
  refine ⟨?_, fun s t h => Finsupp.supported_mono fun x hx => le_trans hx h, ?_,
    fun s => ?_, fun s => ?_, fun e => ?_,
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring (hdd x)⟩
  · have h := (Finsupp.basisSingleOne (R := R) (ι := α)).isInternal_span_image_fiber deg
    simp only [Finsupp.coe_basisSingleOne, ← Finsupp.supported_eq_span_single] at h
    exact h
  · obtain ⟨b, hb⟩ := hbdd
    exact ⟨b, fun s hs => eq_top_iff.2 fun v _ =>
      (Finsupp.mem_supported _ _).2 fun x _ => (hb x).trans hs⟩
  · beta_reduce
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mem_iSup_of_mem (deg x)
      ⟨Submodule.subset_span ⟨x, hx, rfl⟩, Finsupp.single_mem_supported R 1 rfl⟩
  · suffices Finsupp.supported R R {x | lev x ≤ s} ≤
        (Finsupp.supported R R {x | lev x ≤ s}).comap d from fun a ha => this ha
    refine (Finsupp.supported_eq_span_single (R := R) _).trans_le (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (Finsupp.mem_supported R _).2 fun y hy => (hd x y hy).2.trans hx
  · suffices Finsupp.supported R R {x | deg x = e} ≤
        (Finsupp.supported R R {x | deg x = e - 1}).comap d from fun a ha => this ha
    refine (Finsupp.supported_eq_span_single (R := R) _).trans_le (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (Finsupp.mem_supported R _).2 fun y hy =>
      ((hd x y hy).1.trans (congrArg (· - 1) hx) : deg y = e - 1)

end FilteredHomotopyEquivalent

namespace FilteredComplex

/-- The filtration increases. -/
theorem monotone_filtration (C : FilteredComplex) : Monotone C.filtration := fun _ _ h =>
  Finsupp.supported_mono fun _ hx => le_trans hx h

/-- The filtration is zero far below and everything far above. -/
theorem exists_filtration_bounds (C : FilteredComplex) :
    ∃ a b : ℤ, (∀ k ≤ a, C.filtration k = ⊥) ∧ ∀ k, b ≤ k → C.filtration k = ⊤ := by
  obtain ⟨a, ha⟩ := (Set.finite_range C.level).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range C.level).bddAbove
  refine ⟨a - 1, b, fun k hk => ?_, fun k hk => ?_⟩
  · have h : {x | C.level x ≤ k} = (∅ : Set C.Generator) :=
      Set.eq_empty_of_forall_notMem fun x (hx : C.level x ≤ k) => by
        have := ha ⟨x, rfl⟩
        omega
    rw [filtration, h, Finsupp.supported_empty]
  · have h : {x | C.level x ≤ k} = (Set.univ : Set C.Generator) :=
      Set.eq_univ_of_forall fun x => (hb ⟨x, rfl⟩).trans hk
    rw [filtration, h, Finsupp.supported_univ]

/-- The graded pieces, levels and differential of a filtered complex obey the laws of a filtered
chain complex. -/
theorem isComplex (C : FilteredComplex) :
    FilteredHomotopyEquivalent.IsComplex C.grading C.filtration C.d := by
  obtain ⟨b, hb⟩ := (Set.finite_range C.level).bddAbove
  exact FilteredHomotopyEquivalent.IsComplex.of_supported
    (fun x y hy => ⟨C.maslov_of_mem_support x y hy, C.level_le_of_mem_support x y hy⟩)
    (fun _ => LinearMap.congr_fun C.d_comp_d _) ⟨b, fun x => hb ⟨x, rfl⟩⟩

/-- A linear map between the spans of generators that raises the grading of every generator by `a`
raises that of every homogeneous element by `a`. -/
theorem mem_grading_of_forall (C C' : FilteredComplex) {a : ℤ}
    (f : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.Generator →₀ ZMod 2))
    (h : ∀ x, ∀ y ∈ (f (Finsupp.single x 1)).support, C'.maslov y = C.maslov x + a)
    (e : ℤ) (v : C.Generator →₀ ZMod 2) (hv : v ∈ C.grading e) : f v ∈ C'.grading (e + a) := by
  suffices (C.grading e).map f ≤ C'.grading (e + a) from this ⟨v, hv, rfl⟩
  rw [grading, grading, Finsupp.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Finsupp.mem_supported]
  intro y hy
  change C'.maslov y = e + a
  rw [h x y hy, show C.maslov x = e from hx]

/-- A linear map between the spans of generators that does not raise the level of any generator
carries every level into the same one. -/
theorem mem_filtration_of_forall (C C' : FilteredComplex)
    (f : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.Generator →₀ ZMod 2))
    (h : ∀ x, ∀ y ∈ (f (Finsupp.single x 1)).support, C'.level y ≤ C.level x)
    (m : ℤ) (v : C.Generator →₀ ZMod 2) (hv : v ∈ C.filtration m) : f v ∈ C'.filtration m := by
  suffices (C.filtration m).map f ≤ C'.filtration m from this ⟨v, hv, rfl⟩
  rw [filtration, filtration, Finsupp.supported_eq_span_single, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Finsupp.mem_supported]
  exact fun y hy => le_trans (h x y hy) hx

/-- A degree-preserving map of complexes moves a generator to generators of its grading. -/
theorem maslov_eq_of_mem_support {C C' : FilteredComplex} {a : ℤ}
    {f : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.Generator →₀ ZMod 2)}
    (h : ∀ e, ∀ v ∈ C.grading e, f v ∈ C'.grading (e + a)) {x : C.Generator} {y : C'.Generator}
    (hy : y ∈ (f (Finsupp.single x 1)).support) : C'.maslov y = C.maslov x + a :=
  (Finsupp.mem_supported _ _).1 (h _ _ (Finsupp.single_mem_supported _ _ rfl)) hy

/-- A level-preserving map of complexes moves a generator to generators of at most its level. -/
theorem level_le_of_map_mem {C C' : FilteredComplex}
    {f : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.Generator →₀ ZMod 2)}
    (h : ∀ m, ∀ v ∈ C.filtration m, f v ∈ C'.filtration m) {x : C.Generator} {y : C'.Generator}
    (hy : y ∈ (f (Finsupp.single x 1)).support) : C'.level y ≤ C.level x :=
  (Finsupp.mem_supported _ _).1
    (h (C.level x) _ (Finsupp.single_mem_supported _ _
      (show x ∈ {z | C.level z ≤ C.level x} from le_refl (C.level x)))) hy

namespace Equivalent

/-- Every complex is equivalent to itself. -/
theorem refl (C : FilteredComplex) : C.Equivalent C :=
  FilteredHomotopyEquivalent.refl C.isComplex

/-- Equivalence of complexes is symmetric. -/
theorem symm {C C' : FilteredComplex} (e : C.Equivalent C') : C'.Equivalent C :=
  FilteredHomotopyEquivalent.symm e

/-- Equivalence of complexes is transitive. -/
theorem trans {C C' C'' : FilteredComplex} (e : C.Equivalent C') (e' : C'.Equivalent C'') :
    C.Equivalent C'' :=
  FilteredHomotopyEquivalent.trans e e'

/-- A bijection of generators that keeps gradings and levels and carries one differential to the
other gives an equivalence. -/
theorem of_generatorEquiv {C C' : FilteredComplex} (σ : C.Generator ≃ C'.Generator)
    (hM : ∀ x, C'.maslov (σ x) = C.maslov x) (hA : ∀ x, C'.level (σ x) = C.level x)
    (hd : ∀ x, Finsupp.mapDomain σ (C.d (Finsupp.single x 1)) = C'.d (Finsupp.single (σ x) 1)) :
    C.Equivalent C' := by
  let e : (C.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] (C'.Generator →₀ ZMod 2) := Finsupp.domLCongr σ
  have hs : ∀ x, e (Finsupp.single x (1 : ZMod 2)) = Finsupp.single (σ x) 1 :=
    fun x => Finsupp.domLCongr_single σ x 1
  have hs' : ∀ y, e.symm (Finsupp.single y (1 : ZMod 2)) =
      Finsupp.single (σ.symm y) 1 := fun y => by
    rw [LinearEquiv.symm_apply_eq, hs, σ.apply_symm_apply]
  refine FilteredHomotopyEquivalent.of_linearEquiv C.isComplex e
    (fun j v hv => ?_) (fun j v hv => ?_)
    (mem_filtration_of_forall C C' e.toLinearMap fun x y hy => ?_)
    (mem_filtration_of_forall C' C e.symm.toLinearMap fun x y hy => ?_) fun v => ?_
  · refine add_zero j ▸ mem_grading_of_forall C C' e.toLinearMap
      (fun x y hy => ?_) j v hv
    rw [LinearEquiv.coe_coe, hs, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hy
    rw [hy, hM, add_zero]
  · refine add_zero j ▸ mem_grading_of_forall C' C e.symm.toLinearMap
      (fun x y hy => ?_) j v hv
    rw [LinearEquiv.coe_coe, hs', Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hy
    rw [hy, add_zero, ← hM, σ.apply_symm_apply]
  · rw [LinearEquiv.coe_coe, hs, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hy
    rw [hy, hA]
  · rw [LinearEquiv.coe_coe, hs', Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hy
    rw [hy, ← hA, σ.apply_symm_apply]
  · refine LinearMap.congr_fun (f := e.toLinearMap ∘ₗ C.d)
      (g := C'.d ∘ₗ e.toLinearMap) ?_ v
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simpa [e, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain] using hd x

end Equivalent

end FilteredComplex

end GridConcordance
