import Canon.Lemmas.CategoryTheory.IdempotentColimit
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.FoundationalLemmas.StableSpectra.IdempotentSplitting
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.Stable.CornerUnique
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A stable infinity-category that is not idempotent complete

In a long exact sequence of three families of vector spaces of finite total dimension the sum of the
three dimensions is even.  So the complexes of vector spaces whose total homology has finite even
dimension form a stable infinity-category.  A line is a retract of a plane, and its dimension is
odd, so this infinity-category is not idempotent complete.

## Main results

* `FurtherTheorems.PerfectStacks.isStableCategory_evenComplexes`
* `FurtherTheorems.PerfectStacks.not_isIdempotentComplete_evenComplexes`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Module Opposite InfinityCat
  InfinityCat.DerivedHo FurtherTheory.DerivedInfinityCategory FoundationalLemmas

noncomputable section

namespace FurtherTheorems.PerfectStacks

section Retracts

/-- Two retracts of an object with the same idempotent are isomorphic. -/
theorem nonempty_iso_of_retract {D : Type u} [Category.{v} D] {X Y Z : D} (r : Retract X Y)
    (s : Retract Z Y) (h : r.r ≫ r.i = s.r ≫ s.i) : Nonempty (X ≅ Z) :=
  ⟨r.i ≫ s.r, s.i ≫ r.r, by rw [Category.assoc, ← reassoc_of% h, r.retract_assoc, r.retract],
    by rw [Category.assoc, reassoc_of% h, s.retract_assoc, s.retract]⟩

/-- **Retracts from a category.**  Let a category map to an infinity-category.  An idempotent
complete full subcategory that contains the value at an object contains the value at each retract of
it, up to isomorphism. -/
theorem exists_mem_of_retract {J : Type u} [Category.{v} J] {C : SSet.{max u v}} [Quasicategory C]
    (F : nerve J ⟶ C) {P : Set (C _⦋0⦌)}
    (hP : SSet.IsIdempotentComplete (InfinityCat.fullSubcomplex C P : SSet.{max u v})) {K L : J}
    (r : Retract K L) (hL : F.app (op ⦋0⦌) (nerveEquiv.symm L) ∈ P) :
    ∃ x ∈ P, Nonempty (hoObj x ≅ hoObj (F.app (op ⦋0⦌) (nerveEquiv.symm K))) := by
  let E := InfinityCat.fullSubcomplex C P
  let G : SingleObj (ULift.{max u v} (ZMod 2)) ⥤ J :=
    SingleObj.functor (idempotentHom.{max u v} (r.r ≫ r.i) (by simp))
  let q : idemShape.{max u v} ⟶ nerve J :=
    { app := fun d => ↾fun x =>
        (show Fin (d.unop.len + 1) ⥤ SingleObj (ULift.{max u v} (ZMod 2)) from x) ⋙ G
      naturality := fun _ _ _ => rfl }
  have hv (x : idemShape.{max u v} _⦋0⦌) : q.app _ x = nerveEquiv.symm L := nerveEquiv.injective rfl
  have hq : Subcomplex.range (q ≫ F) ≤ E := range_le_fullSubcomplex _ fun x => by
    change F.app _ (q.app _ x) ∈ P
    rwa [hv]
  obtain ⟨c, hc⟩ := hP (Subcomplex.lift (q ≫ F) hq)
  obtain ⟨s, hs⟩ := StableSpectra.exists_retract_comp_eq_idempotent (isColimitCocone_of_sset hc)
  revert s
  rw [ι₀_coconeCylinder]
  intro s hs
  have he : q.app (op ⦋1⦌) StableSpectra.idemEdge.edge = (nerve.edgeMk (r.r ≫ r.i)).edge :=
    ComposableArrows.ext₁ rfl rfl ((idempotentHom_zero.{max u v} (r.r ≫ r.i) (by simp)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  let Φ := (hoFunctor.map E.ι).toFunctor
  refine ⟨(coconeApex c).1, (vertex_mem_fullSubcomplex_iff _).1 (coconeApex c).2,
    nonempty_iso_of_retract (s.map Φ) (r.map (nerveHoFunctor F)) ?_⟩
  refine (Φ.map_comp _ _).symm.trans ((congrArg Φ.map hs).trans ?_)
  refine Eq.trans ?_ ((nerveHoFunctor F).map_comp r.r r.i)
  exact congrArg (fun e : Edge (F.app (op ⦋0⦌) (nerveEquiv.symm L))
      (F.app (op ⦋0⦌) (nerveEquiv.symm L)) => Truncated.HomotopyCategory.homMk e.toTruncated)
    (Edge.ext (congrArg (F.app (op ⦋1⦌)) he) :
      (StableSpectra.idemEdge.map (Subcomplex.lift (q ≫ F) hq)).map E.ι =
        (nerve.edgeMk (r.r ≫ r.i)).map F)

end Retracts

section Parity

variable {k : Type*} [Field k]

variable (k) in
/-- A vector space of finite even dimension. -/
abbrev IsEvenDimensional (V : Type*) [AddCommGroup V] [Module k V] : Prop :=
  FiniteDimensional k V ∧ Even (finrank k V)

/-- In a triangle of vector spaces that is exact at each place the third space has finite even
dimension if the other two have. -/
theorem IsEvenDimensional.of_exact {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {f : U →ₗ[k] V} {g : V →ₗ[k] W} {h : W →ₗ[k] U}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hhf : Function.Exact h f)
    (hU : IsEvenDimensional k U) (hV : IsEvenDimensional k V) : IsEvenDimensional k W := by
  obtain ⟨_, m, hm⟩ := hU
  obtain ⟨_, n, hn⟩ := hV
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.1 hhf] at h₁
  rw [LinearMap.exact_iff.1 hfg] at h₂
  have : FiniteDimensional k (LinearMap.ker h) := LinearMap.exact_iff.1 hgh ▸ inferInstance
  have : FiniteDimensional k (W ⧸ LinearMap.ker h) := Module.Finite.equiv h.quotKerEquivRange.symm
  have : FiniteDimensional k W := Module.Finite.of_submodule_quotient (LinearMap.ker h)
  have h₃ := h.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.1 hgh] at h₃
  exact ⟨this, Nat.even_iff.2 (by omega)⟩

/-- A long exact sequence of vector spaces is an exact triangle of their products. -/
theorem exists_exact_pi {U V W : ℤ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (f : ∀ i, U i →ₗ[k] V i) (g : ∀ i, V i →ₗ[k] W i) (δ : ∀ i j, i + 1 = j → (W i →ₗ[k] U j))
    (h₁ : ∀ i j h, Function.Exact (δ i j h) (f j)) (h₂ : ∀ i, Function.Exact (f i) (g i))
    (h₃ : ∀ i j h, Function.Exact (g i) (δ i j h)) :
    ∃ (F : (∀ i, U i) →ₗ[k] ∀ i, V i) (G : (∀ i, V i) →ₗ[k] ∀ i, W i)
      (H : (∀ i, W i) →ₗ[k] ∀ i, U i),
      Function.Exact F G ∧ Function.Exact G H ∧ Function.Exact H F := by
  refine ⟨LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i,
    LinearMap.pi fun i => g i ∘ₗ LinearMap.proj i,
    LinearMap.pi fun i => δ (i - 1) i (by omega) ∘ₗ LinearMap.proj (i - 1),
    fun y => ⟨fun h => ?_, ?_⟩, fun z => ⟨fun h => ?_, ?_⟩, fun x => ⟨fun h => ?_, ?_⟩⟩
  · choose x hx using fun i => (h₂ i (y i)).1 (congrFun h i)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun i => (h₂ i _).2 ⟨x i, rfl⟩
  · have (i j : ℤ) (hij : i + 1 = j) : δ i j hij (z i) = 0 := by
      obtain rfl : i = j - 1 := by omega
      exact congrFun h j
    choose x hx using fun i => (h₃ i _ rfl (z i)).1 (this i _ rfl)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun i => (h₃ (i - 1) i (by omega) _).2 ⟨x (i - 1), rfl⟩
  · choose z hz using fun i => (h₁ i _ rfl (x (i + 1))).1 (congrFun h (i + 1))
    have (i j : ℤ) (h : i + 1 = j) : δ i j h (z i) = x j := by
      subst h
      exact hz i
    exact ⟨z, funext fun j => this (j - 1) j (by omega)⟩
  · rintro ⟨z, rfl⟩
    exact funext fun i => (h₁ (i - 1) i (by omega) _).2 ⟨z (i - 1), rfl⟩

end Parity

variable {k : Type u} [Field k]

/-- Isomorphic homology has the same total dimension. -/
theorem IsEvenDimensional.of_homology_iso {K L : CochainComplex (ModuleCat.{u} k) ℤ}
    (h : ∀ i, Nonempty (K.homology i ≅ L.homology i))
    (hK : IsEvenDimensional k (∀ i, K.homology i)) : IsEvenDimensional k (∀ i, L.homology i) := by
  let e : (∀ i, K.homology i) ≃ₗ[k] ∀ i, L.homology i :=
    LinearEquiv.piCongrRight fun i => (h i).some.toLinearEquiv
  have := hK.1
  exact ⟨Module.Finite.equiv e, e.finrank_eq ▸ hK.2⟩

attribute [local instance] HasDerivedCategory.standard

/-- The total homology of a mapping cone is the third term of an exact triangle. -/
theorem exists_exact_mappingCone {K L : CochainComplex (ModuleCat.{u} k) ℤ} (φ : K ⟶ L) :
    ∃ (f : (∀ i, K.homology i) →ₗ[k] ∀ i, L.homology i)
      (g : (∀ i, L.homology i) →ₗ[k] ∀ i, (CochainComplex.mappingCone φ).homology i)
      (h : (∀ i, (CochainComplex.mappingCone φ).homology i) →ₗ[k] ∀ i, K.homology i),
      Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f :=
  have hT := DerivedCategory.mappingCone_triangle_distinguished φ
  exists_exact_pi _ _ _
    (fun i j h => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (CochainComplex.homologyMap_exact₁_of_distTriang _ hT i j h))
    (fun i => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (CochainComplex.homologyMap_exact₂_of_distTriang _ hT i))
    (fun i j h => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (CochainComplex.homologyMap_exact₃_of_distTriang _ hT i j h))

variable (k) in
/-- The complexes of vector spaces whose total homology has finite even dimension. -/
def evenComplexes : Set ((derivedInfinityCategory (ModuleCat.{u} k)) _⦋0⦌) :=
  {x | IsEvenDimensional k (∀ i, (complexOf x).homology i)}

/-- Being an even complex is invariant under isomorphism. -/
theorem mem_evenComplexes_of_iso {x y : (derivedInfinityCategory (ModuleCat.{u} k)) _⦋0⦌}
    (h : Nonempty (hoObj x ≅ hoObj y)) (hx : x ∈ evenComplexes k) : y ∈ evenComplexes k :=
  hx.of_homology_iso fun i => ⟨homologyReindexIso _ i (-i) rfl ≪≫
    (nonempty_homology_iso h (-i)).some ≪≫ (homologyReindexIso _ i (-i) rfl).symm⟩

/-- **Even complexes form a stable infinity-category.** -/
theorem isStableCategory_evenComplexes :
    IsStableCategory (InfinityCat.fullSubcomplex (derivedInfinityCategory (ModuleCat.{u} k))
      (evenComplexes k) : SSet.{u + 1}) := by
  have hD := isStableCategory_derivedInfinityCategory (ModuleCat.{u} k)
  have := hD.quasicategory
  have key : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ derivedInfinityCategory (ModuleCat.{u} k),
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ evenComplexes k →
      (z.app _ (unitSquareVertex 0 0) ∈ evenComplexes k ↔
        z.app _ (unitSquareVertex 1 1) ∈ evenComplexes k) := fun z hz hpo hy => by
    let g := (unitSquareEdge 0 0 1 0).map z
    obtain ⟨φ, hφ⟩ := exists_eq_chainEdge g
    obtain ⟨z', htop, hz', hpo', hi⟩ := hasConeCofibres_derived _ g φ hφ
    have e := nonempty_iso_corner_of_isPushoutSquare hz hz' htop hpo hpo'
    obtain ⟨f₁, f₂, f₃, h₁, h₂, h₃⟩ := exists_exact_mappingCone φ
    constructor
    · intro hx
      refine mem_evenComplexes_of_iso (e.map Iso.symm) ?_
      exact (IsEvenDimensional.of_exact h₁ h₂ h₃ hx hy).of_homology_iso fun i => (hi i).map Iso.symm
    · intro hw
      exact IsEvenDimensional.of_exact h₂ h₃ h₁ hy
        ((mem_evenComplexes_of_iso e hw).of_homology_iso hi)
  obtain ⟨o, ho⟩ := hD.exists_zero
  refine isStableCategory_fullSubcomplex hD ⟨o, ?_, ho⟩ (fun e => mem_evenComplexes_of_iso ⟨e⟩)
    (fun z hz hpo hx hy => (key z hz hpo hy).1 hx)
    fun z hz hpb hy hw => (key z hz ((hD.pullback_iff_pushout _ _ hz).1 hpb) hy).2 hw
  have (i : ℤ) : Subsingleton ((complexOf o).homology i) :=
    ModuleCat.subsingleton_of_isZero ((exactAt_of_isZeroVertex ho i).isZero_homology)
  exact ⟨inferInstance, by rw [finrank_zero_of_subsingleton]; exact Even.zero⟩

/-- A fibrant complex with a quasi-isomorphism from a vector space has this vector space as its
total homology. -/
theorem nonempty_totalHomology_equiv (V : ModuleCat.{u} k) {N : ChainComplex (ModuleCat.{u} k) ℤ}
    (φ : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj V ⟶ N) [QuasiIso φ] :
    Nonempty ((∀ i, (EnrichedDGCategory.reindexUp _ N).homology i) ≃ₗ[k] V) := by
  have e (i : ℤ) : (EnrichedDGCategory.reindexUp _ N).homology i ≅
      ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj V).homology (-i) :=
    homologyReindexIso _ i (-i) rfl ≪≫ (isoOfQuasiIsoAt φ (-i)).symm
  let e₀ : ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj V).homology (-0) ≅ V :=
    HomologicalComplex.singleObjHomologySelfIso _ _ V
  have h (i : ℤ) (hi : i ≠ 0) : Subsingleton ((EnrichedDGCategory.reindexUp _ N).homology i) :=
    ModuleCat.subsingleton_of_isZero
      ((HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℤ) 0 V (-i)
        (by omega)).of_iso (e i))
  refine ⟨(LinearEquiv.ofBijective (LinearMap.proj 0) ⟨fun x y hxy => funext fun i => ?_, ?_⟩).trans
    (e 0 ≪≫ e₀).toLinearEquiv⟩
  · by_cases hi : i = 0
    · subst hi
      exact hxy
    · exact (h i hi).elim _ _
  · exact LinearMap.proj_surjective 0

variable (k) in
/-- **Even complexes do not form an idempotent complete infinity-category.**  A line is a retract of
a plane. -/
theorem not_isIdempotentComplete_evenComplexes :
    ¬ SSet.IsIdempotentComplete (InfinityCat.fullSubcomplex
      (derivedInfinityCategory (ModuleCat.{u} k)) (evenComplexes k) : SSet.{u + 1}) := by
  intro h
  have := (isStableCategory_derivedInfinityCategory (ModuleCat.{u} k)).quasicategory
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u} (ModuleCat.{u} k)
  let S := HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.down ℤ) 0 ⋙ R
  have hS (V : ModuleCat.{u} k) : Nonempty
      ((∀ i, (EnrichedDGCategory.reindexUp _ (S.obj V).obj).homology i) ≃ₗ[k] V) := by
    have := (hη ((HomologicalComplex.single _ _ 0).obj V)).2
    exact nonempty_totalHomology_equiv V (η.app ((HomologicalComplex.single _ _ 0).obj V))
  let r : Retract (ModuleCat.of k k) (ModuleCat.of k (k × k)) :=
    ⟨ModuleCat.ofHom (LinearMap.inl k k k), ModuleCat.ofHom (LinearMap.fst k k k), rfl⟩
  obtain ⟨x, hx, e⟩ := exists_mem_of_retract (derivedOfFibrant (ModuleCat.{u} k)) h (r.map S) (by
    obtain ⟨e⟩ := hS (ModuleCat.of k (k × k))
    have he : finrank k (∀ i, (EnrichedDGCategory.reindexUp _
        (S.obj (ModuleCat.of k (k × k))).obj).homology i) = 2 :=
      e.finrank_eq.trans ((finrank_prod (R := k) (M := k) (M' := k)).trans (by rw [finrank_self]))
    exact ⟨Module.Finite.equiv (M := k × k) e.symm, he ▸ even_two⟩)
  obtain ⟨-, hl⟩ := mem_evenComplexes_of_iso e hx
  obtain ⟨e⟩ := hS (ModuleCat.of k k)
  have he : finrank k (∀ i, (EnrichedDGCategory.reindexUp _
      (S.obj (ModuleCat.of k k)).obj).homology i) = 1 := e.finrank_eq.trans (finrank_self k)
  exact Nat.not_even_one (he ▸ hl)

end FurtherTheorems.PerfectStacks
