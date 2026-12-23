/-
Filtered homotopy equivalences of based complexes give one of their tensor products.
-/
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Tensor products of filtered homotopy equivalences

A based complex over the field with two elements is the space of finite combinations of any set of
generators, each with a grading and a level, with an endomorphism.  The tensor product of two such
complexes has the pairs of generators, with the sums of gradings and levels.  Filtered homotopy
equivalences of the factors give one of the tensor products, also when the sets of generators are
infinite, as those of the hat complexes of grid diagrams are.

## Main definitions

* `GridConcordance.tensorMap`: the tensor product of two maps on pairs of generators.
* `GridConcordance.tensorBoundary`: the differential of a tensor product.

## Main results

* `GridConcordance.tensorBoundary_eq_tensorD`: it is the differential of
  `GridConcordance.FilteredComplex.tensor`.
* `GridConcordance.filteredHomotopyEquivalent_tensor`: the congruence.
* `GridConcordance.filteredHomotopyEquivalent_tensor_complex`: the case with finite complexes on
  one side.
-/

open TensorProduct

namespace GridConcordance

variable {α β γ δ α' β' : Type*}

/-- The tensor product of two maps, on the pairs of generators. -/
noncomputable def tensorMap (f : (α →₀ ZMod 2) →ₗ[ZMod 2] (γ →₀ ZMod 2))
    (g : (β →₀ ZMod 2) →ₗ[ZMod 2] (δ →₀ ZMod 2)) :
    (α × β →₀ ZMod 2) →ₗ[ZMod 2] (γ × δ →₀ ZMod 2) :=
  (finsuppTensorFinsupp' (ZMod 2) γ δ).toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ
    (finsuppTensorFinsupp' (ZMod 2) α β).symm.toLinearMap

variable (f f' : (α →₀ ZMod 2) →ₗ[ZMod 2] (γ →₀ ZMod 2))
  (g g' : (β →₀ ZMod 2) →ₗ[ZMod 2] (δ →₀ ZMod 2))

/-- The coefficients of the tensor product of two maps are the products of the coefficients. -/
theorem tensorMap_single_apply (a : α) (b : β) (c : γ) (e : δ) :
    tensorMap f g (Finsupp.single (a, b) 1) (c, e) =
      f (Finsupp.single a 1) c * g (Finsupp.single b 1) e := by
  simp [tensorMap, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

/-- The tensor product of maps is additive in the first map. -/
theorem tensorMap_add_left : tensorMap (f + f') g = tensorMap f g + tensorMap f' g := by
  simp only [tensorMap, TensorProduct.map_add_left, LinearMap.add_comp, LinearMap.comp_add]

/-- The tensor product of maps is additive in the second map. -/
theorem tensorMap_add_right : tensorMap f (g + g') = tensorMap f g + tensorMap f g' := by
  simp only [tensorMap, TensorProduct.map_add_right, LinearMap.add_comp, LinearMap.comp_add]

/-- The composite of two tensor products of maps is that of the composites. -/
theorem tensorMap_comp (u : (γ →₀ ZMod 2) →ₗ[ZMod 2] (α' →₀ ZMod 2))
    (v : (δ →₀ ZMod 2) →ₗ[ZMod 2] (β' →₀ ZMod 2)) :
    tensorMap u v ∘ₗ tensorMap f g = tensorMap (u ∘ₗ f) (v ∘ₗ g) := by
  refine LinearMap.ext fun x => ?_
  simp [tensorMap, TensorProduct.map_comp]

/-- The tensor product of two identities is the identity. -/
theorem tensorMap_id :
    tensorMap (LinearMap.id : (α →₀ ZMod 2) →ₗ[ZMod 2] _)
      (LinearMap.id : (β →₀ ZMod 2) →ₗ[ZMod 2] _) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  simp [tensorMap]

/-- The tensor product of two maps that carry combinations of the generators with degrees in
given sets to such combinations, with shifts, does so for the sums of the degrees. -/
theorem tensorMap_mem_supported {da : α → ℤ} {db : β → ℤ} {dc : γ → ℤ} {de : δ → ℤ}
    {P : ℤ → ℤ → Prop} (s t : ℤ)
    (hP : ∀ a b c e : ℤ, P a b → P c e → P (a + c) (b + e))
    (hf : ∀ a, f (Finsupp.single a 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {c | P (dc c) (da a + s)})
    (hg : ∀ b, g (Finsupp.single b 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {e | P (de e) (db b + t)})
    (a : α) (b : β) :
    tensorMap f g (Finsupp.single (a, b) 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {q | P (dc q.1 + de q.2) (da a + db b + (s + t))} := by
  rw [Finsupp.mem_supported']
  rintro ⟨c, e⟩ hce
  rw [tensorMap_single_apply]
  by_contra h
  refine hce ?_
  have hc := (Finsupp.mem_supported' _ _).1 (hf a) c
  have he := (Finsupp.mem_supported' _ _).1 (hg b) e
  have h1 : P (dc c) (da a + s) := by_contra fun h1 => h (by rw [hc h1, zero_mul])
  have h2 : P (de e) (db b + t) := by_contra fun h2 => h (by rw [he h2, mul_zero])
  have := hP _ _ _ _ h1 h2
  rwa [show da a + s + (db b + t) = da a + db b + (s + t) by ring] at this

/-- A linear map carries the combinations of some generators into a submodule if it carries
every such generator into it. -/
theorem map_mem_of_forall_single {W : Submodule (ZMod 2) (γ →₀ ZMod 2)} {S : Set α}
    (h : ∀ a ∈ S, f (Finsupp.single a 1) ∈ W) {x : α →₀ ZMod 2}
    (hx : x ∈ Finsupp.supported (ZMod 2) (ZMod 2) S) : f x ∈ W := by
  rw [Finsupp.supported_eq_span_single] at hx
  refine (Submodule.span_le.2 ?_ : _ ≤ W.comap f) hx
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

/-- The span of the generators of one degree. -/
noncomputable abbrev degreePiece (deg : α → ℤ) (e : ℤ) : Submodule (ZMod 2) (α →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {a | deg a = e}

/-- The span of the generators of at most one level. -/
noncomputable abbrev levelPiece (lev : α → ℤ) (m : ℤ) : Submodule (ZMod 2) (α →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {a | lev a ≤ m}

/-- A tensor product of maps with given shifts of the degree has the sum of the shifts. -/
theorem tensorMap_mem_degreePiece {da : α → ℤ} {db : β → ℤ} {dc : γ → ℤ} {de : δ → ℤ} {s t : ℤ}
    (hf : ∀ e, ∀ x ∈ degreePiece da e, f x ∈ degreePiece dc (e + s))
    (hg : ∀ e, ∀ x ∈ degreePiece db e, g x ∈ degreePiece de (e + t)) (e : ℤ)
    (x : α × β →₀ ZMod 2) (hx : x ∈ degreePiece (fun p : α × β => da p.1 + db p.2) e) :
    tensorMap f g x ∈ degreePiece (fun q : γ × δ => dc q.1 + de q.2) (e + (s + t)) := by
  refine map_mem_of_forall_single _ (fun p hp => ?_) hx
  obtain ⟨a, b⟩ := p
  have h := tensorMap_mem_supported f g (P := fun a b => a = b) (dc := dc) (de := de) s t
    (fun a b c e h1 h2 => by rw [h1, h2])
    (fun a => hf _ _ (Finsupp.single_mem_supported _ _ rfl))
    (fun b => hg _ _ (Finsupp.single_mem_supported _ _ rfl)) a b
  rwa [show da a + db b = e from hp] at h

/-- A tensor product of maps that keep every level keeps every level. -/
theorem tensorMap_mem_levelPiece {la : α → ℤ} {lb : β → ℤ} {lc : γ → ℤ} {le : δ → ℤ}
    (hf : ∀ m, ∀ x ∈ levelPiece la m, f x ∈ levelPiece lc m)
    (hg : ∀ m, ∀ x ∈ levelPiece lb m, g x ∈ levelPiece le m) (m : ℤ)
    (x : α × β →₀ ZMod 2) (hx : x ∈ levelPiece (fun p : α × β => la p.1 + lb p.2) m) :
    tensorMap f g x ∈ levelPiece (fun q : γ × δ => lc q.1 + le q.2) m := by
  refine map_mem_of_forall_single _ (fun p hp => ?_) hx
  obtain ⟨a, b⟩ := p
  have h := tensorMap_mem_supported f g (P := fun a b => a ≤ b) (dc := lc) (de := le) 0 0
    (fun a b c e h1 h2 => add_le_add h1 h2)
    (fun a => by simpa using hf _ _ (Finsupp.single_mem_supported _ (1 : ZMod 2)
      (show la a ≤ la a from le_refl _)))
    (fun b => by simpa using hg _ _ (Finsupp.single_mem_supported _ (1 : ZMod 2)
      (show lb b ≤ lb b from le_refl _))) a b
  refine Finsupp.supported_mono (fun q hq => ?_) h
  simp only [Set.mem_ofPred_eq, add_zero] at hq hp ⊢
  omega

/-- The differential of the tensor product of two based complexes. -/
noncomputable def tensorBoundary (dA : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2))
    (dB : (β →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)) :
    (α × β →₀ ZMod 2) →ₗ[ZMod 2] (α × β →₀ ZMod 2) :=
  tensorMap dA LinearMap.id + tensorMap LinearMap.id dB

/-- The differential of the tensor product of two filtered complexes in this form. -/
theorem tensorBoundary_eq_tensorD (C C' : FilteredComplex) :
    tensorBoundary C.d C'.d = C.tensorD C' := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
  obtain ⟨a, b⟩ := p
  obtain ⟨c, e⟩ := q
  simp only [tensorBoundary, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    Finsupp.add_apply, tensorMap_single_apply, FilteredComplex.tensorD_single, LinearMap.id_apply,
    Finsupp.lmapDomain_apply]
  congr 1
  · rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [mul_one, Finsupp.mapDomain_apply (fun _ _ h => congrArg Prod.fst h)]
    · rw [mul_zero, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨z, hz⟩
      exact h (congrArg Prod.snd hz)
  · rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [one_mul, Finsupp.mapDomain_apply (fun _ _ h => congrArg Prod.snd h)]
    · rw [zero_mul, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨z, hz⟩
      exact h (congrArg Prod.fst hz)

/-- The homotopy of a composite of two tensor products of chain maps. -/
theorem tensorBoundary_homotopy {dA uA hA : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)}
    {dB uB hB : (β →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)} (hu : uB ∘ₗ dB = dB ∘ₗ uB)
    (ha : dA ∘ₗ hA + hA ∘ₗ dA = uA - LinearMap.id)
    (hb : dB ∘ₗ hB + hB ∘ₗ dB = uB - LinearMap.id) :
    tensorBoundary dA dB ∘ₗ (tensorMap hA uB + tensorMap LinearMap.id hB) +
        (tensorMap hA uB + tensorMap LinearMap.id hB) ∘ₗ tensorBoundary dA dB =
      tensorMap uA uB - LinearMap.id := by
  have ha' : dA ∘ₗ hA + hA ∘ₗ dA + LinearMap.id = uA := by
    rw [ha]; abel
  have hb' : dB ∘ₗ hB + hB ∘ₗ dB + LinearMap.id = uB := by
    rw [hb]; abel
  have h2 : ∀ u : (α × β →₀ ZMod 2) →ₗ[ZMod 2] (α × β →₀ ZMod 2), u + u = 0 :=
    fun u => LinearMap.ext fun x => ZModModule.add_self _
  have hl := tensorMap_add_left (dA ∘ₗ hA + hA ∘ₗ dA) LinearMap.id uB
  rw [ha'] at hl
  have hr := tensorMap_add_right (LinearMap.id : (α →₀ ZMod 2) →ₗ[ZMod 2] _)
    (dB ∘ₗ hB + hB ∘ₗ dB) LinearMap.id
  rw [hb'] at hr
  rw [hl, hr, tensorMap_add_left, tensorMap_add_right, tensorMap_id]
  simp only [tensorBoundary, LinearMap.add_comp, LinearMap.comp_add, tensorMap_comp,
    LinearMap.id_comp, LinearMap.comp_id, hu]
  conv_rhs =>
    rw [← add_zero (_ - LinearMap.id), ← h2 (tensorMap dA hB + tensorMap hA (dB ∘ₗ uB))]
  abel

/-- The tensor product of two based filtered chain complexes is a filtered chain complex. -/
theorem isComplex_tensorBoundary {dgA lA : α → ℤ} {dgB lB : β → ℤ}
    {dA : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)} {dB : (β →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)}
    (hA : FilteredHomotopyEquivalent.IsComplex (degreePiece dgA) (levelPiece lA) dA)
    (hB : FilteredHomotopyEquivalent.IsComplex (degreePiece dgB) (levelPiece lB) dB) :
    FilteredHomotopyEquivalent.IsComplex (degreePiece fun p : α × β => dgA p.1 + dgB p.2)
      (levelPiece fun p : α × β => lA p.1 + lB p.2) (tensorBoundary dA dB) := by
  refine FilteredHomotopyEquivalent.IsComplex.of_supported (fun p q hq => ?_) (fun p => ?_) ?_
  · have hdeg : tensorBoundary dA dB (Finsupp.single p 1) ∈
        degreePiece (fun q : α × β => dgA q.1 + dgB q.2) (dgA p.1 + dgB p.2 - 1) := by
      have hp : Finsupp.single p (1 : ZMod 2) ∈
          degreePiece (fun q : α × β => dgA q.1 + dgB q.2) (dgA p.1 + dgB p.2) :=
        Finsupp.single_mem_supported _ _ rfl
      refine add_mem ?_ ?_
      · simpa [sub_eq_add_neg] using tensorMap_mem_degreePiece dA LinearMap.id (s := -1) (t := 0)
          (fun e x hx => by simpa [sub_eq_add_neg] using hA.d_mem_grade e x hx)
          (fun e x hx => by simpa using hx) _ _ hp
      · simpa [sub_eq_add_neg] using tensorMap_mem_degreePiece LinearMap.id dB (s := 0) (t := -1)
          (fun e x hx => by simpa using hx)
          (fun e x hx => by simpa [sub_eq_add_neg] using hB.d_mem_grade e x hx) _ _ hp
    have hlev : tensorBoundary dA dB (Finsupp.single p 1) ∈
        levelPiece (fun q : α × β => lA q.1 + lB q.2) (lA p.1 + lB p.2) :=
      add_mem (tensorMap_mem_levelPiece dA _ hA.d_mem_level (fun _ _ h => h) _ _
          (Finsupp.single_mem_supported _ _ (le_refl (lA p.1 + lB p.2))))
        (tensorMap_mem_levelPiece _ dB (fun _ _ h => h) hB.d_mem_level _ _
          (Finsupp.single_mem_supported _ _ (le_refl (lA p.1 + lB p.2))))
    exact ⟨(Finsupp.mem_supported _ _).1 hdeg hq, (Finsupp.mem_supported _ _).1 hlev hq⟩
  · suffices h : tensorBoundary dA dB ∘ₗ tensorBoundary dA dB = 0 by
      have h' := LinearMap.congr_fun h (Finsupp.single p 1)
      rwa [LinearMap.comp_apply, LinearMap.zero_apply] at h'
    simp only [tensorBoundary, LinearMap.comp_add, LinearMap.add_comp, tensorMap_comp,
      LinearMap.comp_id, LinearMap.id_comp, hA.d_comp_d, hB.d_comp_d]
    have h1 : tensorMap (0 : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2))
        (LinearMap.id : (β →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)) = 0 := by
      simp [tensorMap]
    have h2 : tensorMap (LinearMap.id : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2))
        (0 : (β →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)) = 0 := by
      simp [tensorMap]
    rw [h1, h2, zero_add, add_zero]
    exact ZModModule.add_self (tensorMap dA dB)
  · obtain ⟨bA, hbA⟩ := hA.exists_level_eq_top
    obtain ⟨bB, hbB⟩ := hB.exists_level_eq_top
    refine ⟨bA + bB, fun p => add_le_add ?_ ?_⟩
    · have h : Finsupp.single p.1 (1 : ZMod 2) ∈ levelPiece lA bA := by
        rw [hbA bA le_rfl]; trivial
      exact (Finsupp.mem_supported _ _).1 h (by simp)
    · have h : Finsupp.single p.2 (1 : ZMod 2) ∈ levelPiece lB bB := by
        rw [hbB bB le_rfl]; trivial
      exact (Finsupp.mem_supported _ _).1 h (by simp)

/-- **Filtered homotopy equivalences of based complexes give one of their tensor products.** -/
theorem filteredHomotopyEquivalent_tensor {dgA lA : α → ℤ} {dgB lB : β → ℤ}
    {dgC lC : γ → ℤ} {dgE lE : δ → ℤ} {dA : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)}
    {dB : (β →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)}
    {dC : (γ →₀ ZMod 2) →ₗ[ZMod 2] (γ →₀ ZMod 2)}
    {dE : (δ →₀ ZMod 2) →ₗ[ZMod 2] (δ →₀ ZMod 2)}
    (hAC : FilteredHomotopyEquivalent (degreePiece dgA) (levelPiece lA) dA (degreePiece dgC)
      (levelPiece lC) dC)
    (hBE : FilteredHomotopyEquivalent (degreePiece dgB) (levelPiece lB) dB (degreePiece dgE)
      (levelPiece lE) dE) :
    FilteredHomotopyEquivalent (degreePiece fun p : α × β => dgA p.1 + dgB p.2)
      (levelPiece fun p : α × β => lA p.1 + lB p.2) (tensorBoundary dA dB)
      (degreePiece fun p : γ × δ => dgC p.1 + dgE p.2)
      (levelPiece fun p : γ × δ => lC p.1 + lE p.2) (tensorBoundary dC dE) := by
  obtain ⟨hA, hC, f, g, h, h', hf0, hg0, hh1, hh1', hfl, hgl, hhl, hhl', hfd, hgd, hgf, hfg⟩ := hAC
  obtain ⟨hB, hE, u, v, k, k', hu0, hv0, hk1, hk1', hul, hvl, hkl, hkl', hud, hvd, hvu, huv⟩ := hBE
  refine ⟨isComplex_tensorBoundary hA hB, isComplex_tensorBoundary hC hE, tensorMap f u, tensorMap g v, tensorMap h (v ∘ₗ u) + tensorMap LinearMap.id k,
    tensorMap h' (u ∘ₗ v) + tensorMap LinearMap.id k', fun e x hx => ?_, fun e x hx => ?_,
    fun e x hx => ?_, fun e x hx => ?_, tensorMap_mem_levelPiece f u hfl hul,
    tensorMap_mem_levelPiece g v hgl hvl, fun m x hx => ?_, fun m x hx => ?_, ?_, ?_, ?_, ?_⟩
  · simpa using tensorMap_mem_degreePiece f u (s := 0) (t := 0) (by simpa using hf0)
      (by simpa using hu0) e x hx
  · simpa using tensorMap_mem_degreePiece g v (s := 0) (t := 0) (by simpa using hg0)
      (by simpa using hv0) e x hx
  · refine add_mem ?_ ?_
    · simpa using tensorMap_mem_degreePiece h (v ∘ₗ u) hh1 (t := 0)
        (fun e x hx => by simpa using hv0 _ _ (hu0 _ _ hx)) e x hx
    · simpa using tensorMap_mem_degreePiece LinearMap.id k (s := 0)
        (fun e x hx => by simpa using hx) hk1 e x hx
  · refine add_mem ?_ ?_
    · simpa using tensorMap_mem_degreePiece h' (u ∘ₗ v) hh1' (t := 0)
        (fun e x hx => by simpa using hu0 _ _ (hv0 _ _ hx)) e x hx
    · simpa using tensorMap_mem_degreePiece LinearMap.id k' (s := 0)
        (fun e x hx => by simpa using hx) hk1' e x hx
  · exact add_mem
      (tensorMap_mem_levelPiece h (v ∘ₗ u) hhl (fun m x hx => hvl _ _ (hul _ _ hx)) m x hx)
      (tensorMap_mem_levelPiece _ k (fun m x hx => hx) hkl m x hx)
  · exact add_mem
      (tensorMap_mem_levelPiece h' (u ∘ₗ v) hhl' (fun m x hx => hul _ _ (hvl _ _ hx)) m x hx)
      (tensorMap_mem_levelPiece _ k' (fun m x hx => hx) hkl' m x hx)
  · simp only [tensorBoundary, LinearMap.comp_add, LinearMap.add_comp, tensorMap_comp,
      LinearMap.comp_id, LinearMap.id_comp, hfd, hud]
  · simp only [tensorBoundary, LinearMap.comp_add, LinearMap.add_comp, tensorMap_comp,
      LinearMap.comp_id, LinearMap.id_comp, hgd, hvd]
  · rw [tensorMap_comp]
    exact tensorBoundary_homotopy
      (by rw [LinearMap.comp_assoc, hud, ← LinearMap.comp_assoc, hvd, LinearMap.comp_assoc]) hgf hvu
  · rw [tensorMap_comp]
    exact tensorBoundary_homotopy
      (by rw [LinearMap.comp_assoc, hvd, ← LinearMap.comp_assoc, hud, LinearMap.comp_assoc]) hfg huv

/-- Based complexes equivalent to two finite filtered complexes have a tensor product equivalent
to theirs. -/
theorem filteredHomotopyEquivalent_tensor_complex {dgA lA : α → ℤ} {dgB lB : β → ℤ}
    {dA : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)} {dB : (β →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)}
    {C C' : FilteredComplex}
    (h : FilteredHomotopyEquivalent (degreePiece dgA) (levelPiece lA) dA C.grading C.filtration C.d)
    (h' : FilteredHomotopyEquivalent (degreePiece dgB) (levelPiece lB) dB C'.grading C'.filtration
      C'.d) :
    FilteredHomotopyEquivalent (degreePiece fun p : α × β => dgA p.1 + dgB p.2)
      (levelPiece fun p : α × β => lA p.1 + lB p.2) (tensorBoundary dA dB)
      (C.tensor C').grading (C.tensor C').filtration (C.tensor C').d := by
  have e := filteredHomotopyEquivalent_tensor (dgC := C.maslov) (lC := C.level)
    (dgE := C'.maslov) (lE := C'.level) h h'
  rwa [tensorBoundary_eq_tensorD] at e

end GridConcordance
