/-
Pure tensors over vector spaces when the simple objects of one factor have scalar endomorphisms.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors
import Canon.Lemmas.TensorCat.Dual.DeligneSemisimple
import Canon.Lemmas.TensorCat.Shimizu.DeligneSimples
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Pure tensors over vector spaces with one split factor

The simple objects of a Deligne tensor product are pairs of simple objects as soon as the simple
objects of one factor have scalar endomorphisms; over fields that are not algebraically closed
this holds for instance for graded vector spaces. So over every perfect field the objects of
composites along vector spaces are sums of pure tensors when one factor is of this kind.

* `FusionFieldTheory.Dualizable.exists_simple_iso_of_scalar_endomorphisms`
* `FusionFieldTheory.Dualizable.exists_iso_biproduct_pureTensor_of_scalar_endomorphisms`
* `FusionFieldTheory.Dualizable.exists_eq_smul_id_vecG`: graded vector spaces are of this kind.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory CategoryTheory.Limits TensorCat TensorCat.FinBimodCat

universe w v u

variable {k : Type w} [Field k]

section Deligne

variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- The object of a pair of simple objects in a Deligne tensor product is simple when the
endomorphisms of the second are scalars. -/
theorem simple_obj_obj_of_scalar_endomorphisms {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    (S : M) (S' : N) [Simple S] [Simple S'] (hS' : ∀ x : S' ⟶ S', ∃ c : k, x = c • 𝟙 S') :
    Simple ((T.obj S).obj S') := by
  obtain ⟨a, ha⟩ := hT.abelian
  subst ha
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst ha
  obtain ⟨e, he⟩ := hT.exists_linearEquiv_hom S S S' S'
  have hSfin : Module.Finite k (S' ⟶ S') := IsLocallyFinite.finite_hom (k := k) S' S'
  have hne : 𝟙 ((T.obj S).obj S') ≠ 0 := by
    intro h
    have h1 : e (𝟙 S ⊗ₜ[k] 𝟙 S') = 0 := by
      rw [he, ← h, T.map_id, (T.obj S).map_id, Category.comp_id]
      rfl
    have h2 : (𝟙 S ⊗ₜ[k] 𝟙 S' : TensorProduct k (S ⟶ S) (S' ⟶ S')) = 0 :=
      e.injective (h1.trans (map_zero e).symm)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k (id_nonzero S)
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k (id_nonzero S')
    have h3 := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ φ ψ)) h2
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      map_zero, mul_eq_zero] at h3
    exact h3.elim hφ hψ
  refine simple_of_cosimple _ fun {Z} q _ => ⟨fun hq hq0 => ?_, fun hq => ?_⟩
  · exact hne (by rw [← cancel_mono q]; simp [hq0])
  -- a nonzero quotient is an isomorphism: the kernel is zero
  suffices kernel.ι q = 0 by
    have : Mono q := Preadditive.mono_of_kernel_zero this
    exact isIso_of_mono_of_epi q
  by_contra hk
  obtain ⟨m, n, π, hπ⟩ := hT.exists_epi (kernel q)
  set u := π ≫ kernel.ι q with hu
  have hu0 : u ≠ 0 := fun h => hk ((cancel_epi π).1 (by rw [← hu, h, comp_zero]))
  have : Module.Finite k (n ⟶ S') := IsLocallyFinite.finite_hom (k := k) n S'
  let b := Module.finBasis k (n ⟶ S')
  obtain ⟨Sc, hSc, -, -, hinj⟩ := hT.exists_coordinates b
  have hf : ∃ i, Sc m S u i ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hu0 (hinj m S (by rw [map_zero]; exact funext hall))
  have hsum : u = ∑ i, (T.map (Sc m S u i)).app n ≫ (T.obj S).map (b i) := by
    apply hinj m S
    funext j
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [hSc, b.repr_self, Finsupp.single_eq_same, one_smul]
    · intro i _ hij
      rw [hSc, b.repr_self, Finsupp.single_eq_of_ne hij.symm, zero_smul]
    · simp
  obtain ⟨i, hi⟩ := hf
  have hadd : (T.obj m).Additive := (hT.isRightExactBilinear.1 m).1
  have hpres : (T.obj m).PreservesEpimorphisms :=
    IsRightExactLinear.preservesEpimorphisms (hT.isRightExactBilinear.1 m)
  have hpres' : (T.flip.obj S').PreservesEpimorphisms :=
    IsRightExactLinear.preservesEpimorphisms (hT.isRightExactBilinear.2 S')
  -- jointly epimorphic second components
  have : HasFiniteBiproducts N := Abelian.hasFiniteBiproducts
  let β : n ⟶ ⨁ fun _ : Fin _ => S' := biproduct.lift fun i => b i
  have hβ : Epi β := Preadditive.epi_of_cancel_zero _ fun {W} h hh => by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rw [comp_zero]
    refine congrFun (eq_zero_of_sum_comp_eq_zero_of_linearIndependent hS' _ b.linearIndependent
      (fun i => biproduct.ι (fun _ => S') i ≫ h) ?_) i
    simp only [β] at hh
    rw [← hh, biproduct.lift_eq, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (Category.assoc _ _ _).symm
  have hkey : ∀ i, (T.map (Sc m S u i)).app S' ≫ q = 0 := by
    intro j
    let φ : (T.obj m).obj (⨁ fun _ => S') ⟶ Z :=
      ∑ i, (T.obj m).map (biproduct.π _ i) ≫ (T.map (Sc m S u i)).app S' ≫ q
    have hφ : (T.obj m).map β ≫ φ = 0 := by
      have h0 : u ≫ q = 0 := by rw [hu, Category.assoc, kernel.condition, comp_zero]
      rw [← h0, hsum, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (T.obj m).map_comp_assoc, biproduct.lift_π, NatTrans.naturality_assoc,
        Category.assoc]
    have hφ0 : φ = 0 := (cancel_epi ((T.obj m).map β)).1 (by rw [hφ, comp_zero])
    have := congrArg (fun t => (T.obj m).map (biproduct.ι (fun _ => S') j) ≫ t) hφ0
    simp only [φ, Preadditive.comp_sum, comp_zero] at this
    rw [Finset.sum_eq_single j] at this
    · rwa [← (T.obj m).map_comp_assoc, biproduct.ι_π_self, (T.obj m).map_id,
        Category.id_comp] at this
    · intro l _ hl
      rw [← (T.obj m).map_comp_assoc, biproduct.ι_π_ne _ hl.symm, (T.obj m).map_zero, zero_comp]
    · simp
  have : Epi (Sc m S u i) := epi_of_nonzero_to_simple hi
  have : Epi ((T.map (Sc m S u i)).app S') := (T.flip.obj S').map_epi _
  exact hq ((cancel_epi ((T.map (Sc m S u i)).app S')).1 (by rw [hkey, comp_zero]))

/-- If the simple objects of the second factor have scalar endomorphisms, every simple object of a
Deligne tensor product is the object of a pair of simple objects. -/
theorem exists_simple_iso_of_scalar_endomorphisms {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hN : ∀ S' : N, Simple S' → ∀ x : S' ⟶ S', ∃ c : k, x = c • 𝟙 S') (X : P) [Simple X] :
    ∃ (S : M) (S' : N), Simple S ∧ Simple S' ∧ Nonempty ((T.obj S).obj S' ≅ X) := by
  obtain ⟨a, ha⟩ := hT.abelian
  subst ha
  obtain ⟨m₀, n₀, π, hπ⟩ := hT.exists_epi X
  have hπ0 : π ≠ 0 := fun h => id_nonzero X (by rw [← cancel_epi π, h]; simp)
  -- a nonzero morphism from `T (m, n)` gives one from `T (S, n)` with `S` simple
  have h₁ : ∀ {m : M} {n : N}, HasFiniteLength m → ∀ f : (T.obj m).obj n ⟶ X, f ≠ 0 →
      ∃ (S : M), Simple S ∧ ∃ g : (T.obj S).obj n ⟶ X, g ≠ 0 := by
    intro m n hm
    induction hm with
    | zero Y hY =>
      intro f hf
      have : (T.flip.obj n).Additive := (hT.isRightExactBilinear.2 n).1
      exact absurd (((T.flip.obj n).map_isZero hY).eq_of_src f 0) hf
    | @step Y' Y Z i p w hi hp hY hZ ih =>
      intro f hf
      by_cases h : (T.map i).app n ≫ f = 0
      · obtain ⟨-, -, hcol⟩ := hT.isRightExactBilinear.2 n
        have : (T.flip.obj n).Additive := (hT.isRightExactBilinear.2 n).1
        have hcolim := CokernelCofork.mapIsColimit _ hp.some (T.flip.obj n)
        exact ⟨Z, hZ, hcolim.desc (CokernelCofork.ofπ f h), fun h0 => hf <|
          (hcolim.fac (CokernelCofork.ofπ f h) WalkingParallelPair.one).symm.trans
            ((congrArg (fun t => _ ≫ t) h0).trans comp_zero)⟩
      · exact ih _ h
  have h₂ : ∀ {m : M} {n : N}, HasFiniteLength n → ∀ f : (T.obj m).obj n ⟶ X, f ≠ 0 →
      ∃ (S' : N), Simple S' ∧ ∃ g : (T.obj m).obj S' ⟶ X, g ≠ 0 := by
    intro m n hn
    induction hn with
    | zero Y hY =>
      intro f hf
      have : (T.obj m).Additive := (hT.isRightExactBilinear.1 m).1
      exact absurd (((T.obj m).map_isZero hY).eq_of_src f 0) hf
    | @step Y' Y Z i p w hi hp hY hZ ih =>
      intro f hf
      by_cases h : (T.obj m).map i ≫ f = 0
      · obtain ⟨-, -, hcol⟩ := hT.isRightExactBilinear.1 m
        have : (T.obj m).Additive := (hT.isRightExactBilinear.1 m).1
        have hcolim := CokernelCofork.mapIsColimit _ hp.some (T.obj m)
        exact ⟨Z, hZ, hcolim.desc (CokernelCofork.ofπ f h), fun h0 => hf <|
          (hcolim.fac (CokernelCofork.ofπ f h) WalkingParallelPair.one).symm.trans
            ((congrArg (fun t => _ ≫ t) h0).trans comp_zero)⟩
      · exact ih _ h
  obtain ⟨S, hS, f, hf⟩ := h₁ (IsLocallyFinite.hasFiniteLength (k := k) m₀) π hπ0
  obtain ⟨S', hS', g, hg⟩ := h₂ (IsLocallyFinite.hasFiniteLength (k := k) n₀) f hf
  have := simple_obj_obj_of_scalar_endomorphisms hT S S' (hN S' hS')
  have := isIso_of_hom_simple hg
  exact ⟨S, S', hS, hS', ⟨asIso g⟩⟩

omit [Preadditive M] [Linear k M] [IsFiniteAbelian k M] in
/-- Over an algebraically closed field the endomorphisms of a simple object of a finite linear
abelian category are scalars. -/
theorem exists_eq_smul_id_of_isAlgClosed [IsAlgClosed k] (S : N) [Simple S] (x : S ⟶ S) :
    ∃ c : k, x = c • 𝟙 S := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst ha
  have : Module.Finite k (S ⟶ S) := IsLocallyFinite.finite_hom (k := k) S S
  exact (endomorphism_simple_eq_smul_id k x).imp fun c h => h.symm

end Deligne

variable {A B : FinTensorCat.{w, w, w + 1} k}

/-- Over a perfect field, if the simple objects of the second factor have scalar endomorphisms,
every object of a composite along vector spaces of semisimple bimodule categories is a finite sum
of pure tensors. -/
theorem exists_iso_biproduct_pureTensor_of_scalar_endomorphisms [PerfectField k]
    {M : FinBimodCat k A (FinTensorCat.vect k)}
    {N : FinBimodCat k (FinTensorCat.vect k) B} {P : FinBimodCat k A B} (c : Composite M N P)
    [IsSemisimple M.carrier] [IsSemisimple N.carrier] [HasFiniteBiproducts P.carrier]
    (hN : ∀ S : N.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (p : P.carrier) :
    ∃ (I : Type) (_ : Finite I) (m : I → M.carrier) (n : I → N.carrier),
      Nonempty (p ≅ ⨁ fun i => pureTensor c (m i) (n i)) := by
  have hT : IsDeligneTensorProduct k c.functor.functor := c.isDeligneTensorProduct_vect
  have : IsSemisimple P.carrier := hT.isSemisimple
  obtain ⟨t, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k p
  choose m n _ _ φ using fun i =>
    have := hS i
    exists_simple_iso_of_scalar_endomorphisms hT hN (S i)
  exact ⟨Fin t, inferInstance, m, n, ⟨e ≪≫ biproduct.uniqueUpToIso S hb ≪≫
    biproduct.mapIso fun i => (φ i).some.symm⟩⟩

/-- The endomorphisms of a simple graded vector space are scalars, over every field. -/
theorem exists_eq_smul_id_vecG {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)
    (S : VecG k ω) (_ : Simple S) (x : S ⟶ S) : ∃ c : k, x = c • 𝟙 S := by
  obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple S
  have h : Module.finrank k (S ⟶ S) = 1 :=
    ((Linear.homCongr k (asIso (VecG.incl S i)).symm (asIso (VecG.incl S i)).symm).finrank_eq).trans
      ((VecG.singleEndEquiv (S.deg i)).finrank_eq.trans (Module.finrank_self k))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 S) (id_nonzero S)).1 h x
  exact ⟨c, hc.symm⟩

end FusionFieldTheory.Dualizable
