/-
Cancellation of tensor factors without differential among filtered complexes.
-/
import Canon.Lemmas.GridConcordance.Algebra.Cancellation
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Algebra.FilteredModel
import Canon.Lemmas.GridConcordance.Algebra.ReducedUnique
import Canon.Lemmas.GridConcordance.Algebra.TensorEquivalence

/-!
# Cancellation of a factor without differential

Every filtered complex is equivalent to a reduced one, whose differential strictly lowers the
level, and equivalent reduced complexes are isomorphic.  For a complex `V` without differential
the maps into `C ⊗ V` are the families of maps into shifted copies of `C`, so by counting maps
`V` can be cancelled from an equivalence `C ⊗ V ≃ C' ⊗ V` when the gradings of its generators
determine their levels.

## Main results

* `GridConcordance.FilteredComplex.Equivalent.of_tensor_zero_d`: the cancellation.
-/

namespace GridConcordance

namespace FilteredComplex

/-- The span of finitely many generators over the field with two elements, with grading, levels
and differential, as a finite levelled module. -/
noncomputable abbrev levelled (C : FilteredComplex) : FiniteLevelled (ZMod 2) where
  carrier := C.Generator →₀ ZMod 2
  finite := Finite.of_injective _ DFunLike.coe_injective
  grade := C.grading
  level := C.filtration
  d := C.d
  iSup_grade := by
    refine eq_top_iff.2 fun v _ => ?_
    rw [← Finsupp.sum_single v]
    refine sum_mem fun x _ => Submodule.mem_iSup_of_mem (C.maslov x) ?_
    exact Finsupp.single_mem_supported _ _ rfl
  exists_bound := by
    obtain ⟨N, hN⟩ := (Set.finite_range fun x => (C.maslov x).natAbs).bddAbove
    refine ⟨N, fun m hm => (Submodule.eq_bot_iff _).2 fun v hv => Finsupp.ext fun x => ?_⟩
    by_contra hx
    have h1 : C.maslov x = m := (Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hx)
    have h2 : (C.maslov x).natAbs ≤ N := hN ⟨x, rfl⟩
    rw [h1] at h2
    rw [Int.abs_eq_natAbs] at hm
    omega

/-- Equivalent reduced complexes have isomorphic levelled modules. -/
theorem isIso_levelled_of_equivalent {C C' : FilteredComplex}
    (hC : ∀ x, ∀ y ∈ (C.d (Finsupp.single x 1)).support, C.level y < C.level x)
    (hC' : ∀ x, ∀ y ∈ (C'.d (Finsupp.single x 1)).support, C'.level y < C'.level x)
    (e : C.Equivalent C') : FiniteLevelled.IsIso C.levelled C'.levelled := by
  have hlow : ∀ D : FilteredComplex,
      (∀ x, ∀ y ∈ (D.d (Finsupp.single x 1)).support, D.level y < D.level x) →
      ∀ m, ∀ v ∈ D.filtration m, D.d v ∈ D.filtration (m - 1) := fun D hD m v hv => by
    suffices (D.filtration m).map D.d ≤ D.filtration (m - 1) from this ⟨v, hv, rfl⟩
    rw [filtration, filtration, Finsupp.supported_eq_span_single, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    intro y hy
    have := hD x y hy
    change D.level y ≤ m - 1
    have hx' : D.level x ≤ m := hx
    omega
  obtain ⟨a, b, ha, hb⟩ := C.exists_filtration_bounds
  obtain ⟨a', b', ha', hb'⟩ := C'.exists_filtration_bounds
  obtain ⟨-, -, f, g, h, h', f1, g1, -, -, f2, g2, h2, h2', fd, gd, r, r'⟩ := e
  obtain ⟨g', hl, hr, hd, hgP, hgF⟩ := exists_inverse_of_homotopy_of_reduced C.monotone_filtration
    C'.monotone_filtration (ha a le_rfl) (hb b le_rfl) (ha' a' le_rfl) (hb' b' le_rfl) (hlow C hC) (hlow C' hC') fd.symm gd.symm f1
    g1 f2 g2 h2 h2'
    (fun x => by
      have hx := LinearMap.congr_fun r x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at hx
      rw [← hx]
      exact add_mem (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    (fun y => by
      have hy := LinearMap.congr_fun r' y
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at hy
      rw [← hy]
      exact add_mem (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  exact ⟨⟨f, fd, fun m => by rintro _ ⟨x, hx, rfl⟩; exact f1 m x hx,
      fun m => by rintro _ ⟨x, hx, rfl⟩; exact f2 m x hx⟩,
    ⟨g', hd.symm, fun m => by rintro _ ⟨x, hx, rfl⟩; exact hgP m x hx,
      fun m => by rintro _ ⟨x, hx, rfl⟩; exact hgF m x hx⟩, hl, hr⟩

/-- Isomorphic levelled modules come from equivalent complexes. -/
theorem equivalent_of_isIso_levelled {C C' : FilteredComplex}
    (h : FiniteLevelled.IsIso C.levelled C'.levelled) : C.Equivalent C' := by
  obtain ⟨⟨f, fd, f1, f2⟩, ⟨g, _, g1, g2⟩, hl, hr⟩ := h
  exact FilteredHomotopyEquivalent.of_linearEquiv C.isComplex (LinearEquiv.ofLinearMap f g hr hl)
    (fun m x hx => f1 m ⟨x, hx, rfl⟩) (fun m x hx => g1 m ⟨x, hx, rfl⟩)
    (fun m x hx => f2 m ⟨x, hx, rfl⟩) (fun m x hx => g2 m ⟨x, hx, rfl⟩)
    fun x => LinearMap.congr_fun fd x

/-- Restricting to a fixed generator of a second factor without differential is a chain map. -/
theorem lcomapDomain_comp_tensorD (C V : FilteredComplex) (hV : V.d = 0) (v : V.Generator)
    (hf : Function.Injective fun x : C.Generator => (x, v)) :
    Finsupp.lcomapDomain (R := ZMod 2) (M := ZMod 2) (fun x : C.Generator => (x, v)) hf ∘ₗ
        tensorD C V =
      C.d ∘ₗ Finsupp.lcomapDomain (R := ZMod 2) (fun x : C.Generator => (x, v)) hf := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun x => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [tensorD_single, hV, LinearMap.zero_apply, map_zero, add_zero, Finsupp.lmapDomain_apply]
  obtain ⟨z, u⟩ := p
  by_cases h : u = v
  · subst h
    refine (Finsupp.mapDomain_apply (f := fun x : C.Generator => (x, u)) hf _ x).trans ?_
    refine congrArg (fun w => C.d w x) (Finsupp.ext fun y => ?_)
    simp [Finsupp.lcomapDomain, Finsupp.single_apply]
  · have h1 : Finsupp.lcomapDomain (R := ZMod 2) (fun x : C.Generator => (x, v)) hf
        (Finsupp.single (z, u) (1 : ZMod 2)) = 0 :=
      Finsupp.ext fun y => by simp [Finsupp.lcomapDomain, h]
    rw [h1, map_zero]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ => h (congrArg Prod.snd hy)

/-- The number of maps into a tensor product with a complex without differential is the product
of the numbers of maps into the shifted copies of the first factor. -/
theorem card_hom_levelled_tensor (C V : FilteredComplex) (hV : V.d = 0) [Fintype V.Generator]
    (Z : FiniteLevelled (ZMod 2)) :
    Nat.card (FiniteLevelled.Hom Z (C.tensor V).levelled) = ∏ v : V.Generator,
      Nat.card (FiniteLevelled.Hom (Z.shift (-V.maslov v) (-V.level v)) C.levelled) := by
  have hinj : ∀ u : V.Generator, Function.Injective fun x : C.Generator => (x, u) :=
    fun _ _ _ h => congrArg Prod.fst h
  rw [← Nat.card_pi]
  refine Nat.card_congr
    { toFun := fun f v => ⟨Finsupp.lcomapDomain (R := ZMod 2) _ (hinj v) ∘ₗ f.1, ?_, ?_, ?_⟩
      invFun := fun g => ⟨(Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2)
          (C.Generator × V.Generator)).symm.toLinearMap ∘ₗ
        LinearMap.pi fun p => Finsupp.lapply p.1 ∘ₗ (g p.2).1, ?_, ?_, ?_⟩
      left_inv := fun f => Subtype.ext (LinearMap.ext fun z => Finsupp.ext fun p => rfl)
      right_inv := fun g => funext fun v => Subtype.ext (LinearMap.ext fun z =>
        Finsupp.ext fun x => rfl) }
  · refine LinearMap.ext fun z => Finsupp.ext fun x => ?_
    have h1 := DFunLike.congr_fun (LinearMap.congr_fun f.2.1 z) (x, v)
    exact h1.trans
      (DFunLike.congr_fun (LinearMap.congr_fun (lcomapDomain_comp_tensorD C V hV v (hinj v)) _) x)
  · rintro m _ ⟨z, hz, rfl⟩
    refine (Finsupp.mem_supported _ _).2 fun x hx => ?_
    have hp : C.maslov x + V.maslov v = m - -V.maslov v :=
      (Finsupp.mem_supported _ _).1 (f.2.2.1 (m - -V.maslov v) ⟨z, hz, rfl⟩)
        (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hx h0)
    change C.maslov x = m
    omega
  · rintro m _ ⟨z, hz, rfl⟩
    refine (Finsupp.mem_supported _ _).2 fun x hx => ?_
    have hp : C.level x + V.level v ≤ m - -V.level v :=
      (Finsupp.mem_supported _ _).1 (f.2.2.2 (m - -V.level v) ⟨z, hz, rfl⟩)
        (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hx h0)
    change C.level x ≤ m
    omega
  · refine LinearMap.ext fun z => Finsupp.ext fun p => ?_
    refine Eq.trans ?_ (DFunLike.congr_fun
      (LinearMap.congr_fun (lcomapDomain_comp_tensorD C V hV p.2 (hinj p.2)) _) p.1).symm
    refine (DFunLike.congr_fun (LinearMap.congr_fun (g p.2).2.1 z) p.1).trans ?_
    exact congrArg (fun w => C.d w p.1) (Finsupp.ext fun _ => rfl)
  · rintro m _ ⟨z, hz, rfl⟩
    refine (Finsupp.mem_supported _ _).2 fun p hp => ?_
    have hz' : z ∈ (Z.shift (-V.maslov p.2) (-V.level p.2)).grade (m - V.maslov p.2) := by
      change z ∈ Z.grade (m - V.maslov p.2 - -V.maslov p.2)
      rwa [show m - V.maslov p.2 - -V.maslov p.2 = m by ring]
    have := (Finsupp.mem_supported _ _).1 ((g p.2).2.2.1 _ ⟨z, hz', rfl⟩)
      (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hp h0)
    change C.maslov p.1 + V.maslov p.2 = m
    have h' : C.maslov p.1 = m - V.maslov p.2 := this
    omega
  · rintro m _ ⟨z, hz, rfl⟩
    refine (Finsupp.mem_supported _ _).2 fun p hp => ?_
    have hz' : z ∈ (Z.shift (-V.maslov p.2) (-V.level p.2)).level (m - V.level p.2) := by
      change z ∈ Z.level (m - V.level p.2 - -V.level p.2)
      rwa [show m - V.level p.2 - -V.level p.2 = m by ring]
    have := (Finsupp.mem_supported _ _).1 ((g p.2).2.2.2 _ ⟨z, hz', rfl⟩)
      (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hp h0)
    change C.level p.1 + V.level p.2 ≤ m
    have h' : C.level p.1 ≤ m - V.level p.2 := this
    omega

/-- **Cancellation.**  If `V` has no differential, has a generator, and its gradings determine
its levels, then `C ⊗ V ≃ C' ⊗ V` implies `C ≃ C'`. -/
theorem Equivalent.of_tensor_zero_d {C C' V : FilteredComplex} (hV : V.d = 0)
    [Nonempty V.Generator] (hdiag : ∀ u v, V.maslov u = V.maslov v → V.level u = V.level v)
    (e : (C.tensor V).Equivalent (C'.tensor V)) : C.Equivalent C' := by
  obtain ⟨R, hR, hRred⟩ := exists_reduced_equivalent C
  obtain ⟨R', hR', hR'red⟩ := exists_reduced_equivalent C'
  have htens : ∀ {A B : FilteredComplex}, A.Equivalent B → (A.tensor V).Equivalent (B.tensor V) :=
    fun {A B} h => by
      have h1 := filteredHomotopyEquivalent_tensor_complex h (Equivalent.refl V)
      rw [tensorBoundary_eq_tensorD] at h1
      exact h1
  have hred : ∀ A : FilteredComplex,
      (∀ x, ∀ y ∈ (A.d (Finsupp.single x 1)).support, A.level y < A.level x) →
      ∀ p, ∀ q ∈ ((A.tensor V).d (Finsupp.single p 1)).support,
        (A.tensor V).level q < (A.tensor V).level p := by
    intro A hA p q hq
    classical
    have hq' : q ∈
        (Finsupp.mapDomain (fun x => (x, p.2)) (A.d (Finsupp.single p.1 1))).support := by
      refine Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hq ?_
      refine (DFunLike.congr_fun (tensorD_single A V p) q).trans ?_
      rw [hV, LinearMap.zero_apply, map_zero, add_zero, Finsupp.lmapDomain_apply]
      exact h0
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq')
    exact add_lt_add_of_lt_of_le (hA _ _ hz) le_rfl
  have hiso := isIso_levelled_of_equivalent (hred R hRred) (hred R' hR'red)
    ((htens hR).symm.trans (e.trans (htens hR')))
  have := Fintype.ofFinite V.Generator
  refine hR.trans ((equivalent_of_isIso_levelled ?_).trans hR'.symm)
  refine FiniteLevelled.isIso_of_prod_card_hom_shift V.maslov V.level hdiag fun Z => ?_
  rw [← card_hom_levelled_tensor R V hV, ← card_hom_levelled_tensor R' V hV]
  exact hiso.card_hom_eq Z

end FilteredComplex

end GridConcordance
