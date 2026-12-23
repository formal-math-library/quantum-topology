/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.LanglandsStatement.Satake.CellDimension
import Canon.Lemmas.LanglandsStatement.Satake.CellNilpotent
import Canon.Lemmas.LanglandsStatement.Satake.CellUpperBound
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInvariant
import Canon.Lemmas.LanglandsStatement.Semipurity.AutomorphismTransport
import Canon.Lemmas.SatakeCategory.IntermediateExtensionIso
import Canon.Lemmas.SatakeCategory.NilpotentFieldsSimple
import Canon.Lemmas.SatakeCategory.SimpleSupport

/-!
# Simple constituents of Satake modules are intersection cohomology modules

The support of a simple module living on finitely many Schubert varieties is the closure of its
part in one cell, so it has a closed point there, which a translation by a jet moves to `t^ν`.
Near `t^ν` the fields of the cell group are tangent to the cell, as many as its dimension and
nilpotent on `IC_ν`; if they are nilpotent on the translated module, as they are for subquotients
of objects of the Satake category, the module is `IC_ν`.

## Main results

* `DerivedGeometry.isSimpleDModule_transportModules`: translations keep simple modules.
* `MatrixRealisation.exists_isIntersectionCohomology_of_isSimpleDModule`: the criterion.
* `MatrixRealisation.exists_isIntersectionCohomology_of_mono`: simple submodules.
* `MatrixRealisation.exists_isIntersectionCohomology_of_subquotient`: simple subquotients.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  Opposite Topology TopologicalSpace

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))}

/-- Translations keep simple modules. -/
theorem isSimpleDModule_transportModules (e : X ≅ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsSimpleDModule M) :
    IsSimpleDModule ((transportModules e).obj M) := by
  obtain ⟨hq, hs⟩ := hM
  have hq' := Semipurity.isQuasicoherentDModule_transportModules e M hq
  refine ⟨hq', ⟨fun {A} f _ => ⟨fun hi h => ?_, fun hne => ?_⟩⟩⟩
  · have h0 : 𝟙 ((transportModules e).obj M) = 0 := by
      have h' := congrArg (fun g => g.hom) ((IsIso.inv_hom_id f).symm.trans
        ((congrArg (inv f ≫ ·) h).trans comp_zero))
      exact h'
    have h1 : 𝟙 M = 0 := (transportModules e).map_injective (by
      rw [Functor.map_zero, CategoryTheory.Functor.map_id]; exact h0)
    exact Simple.not_isZero (⟨M, hq⟩ : DModule X)
      ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ h1))
  · let G := transportModules e
    let B : DModule X := ⟨(transportModules e.symm).obj A.obj,
      Semipurity.isQuasicoherentDModule_transportModules e.symm _ A.property⟩
    let i : G.obj B.obj ≅ A.obj := (transportEquivalence e).counitIso.app A.obj
    obtain ⟨g, hg⟩ := G.map_surjective (i.hom ≫ f.hom)
    have : Mono f.hom := inferInstanceAs (Mono ((isQuasicoherentDModule Y).ι.map f))
    have : Mono (G.map g) := by rw [hg]; infer_instance
    have : Mono g := G.mono_of_mono_map this
    let g' : B ⟶ (⟨M, hq⟩ : DModule X) := ObjectProperty.homMk g
    have : Mono g'.hom := inferInstanceAs (Mono g)
    have : Mono g' := (isQuasicoherentDModule X).ι.mono_of_mono_map this
    have hne' : g' ≠ 0 := fun h => hne (ObjectProperty.hom_ext _ (by
      rw [← cancel_epi i.hom, ← hg, show g = 0 from congrArg (fun q => q.hom) h, G.map_zero]
      exact comp_zero.symm))
    have : IsIso g' := isIso_of_mono_of_nonzero hne'
    have : IsIso g := inferInstanceAs (IsIso ((isQuasicoherentDModule X).ι.map g'))
    have : IsIso (i.hom ≫ f.hom) := by rw [← hg]; infer_instance
    have : IsIso f.hom := IsIso.of_isIso_comp_left i.hom f.hom
    have : IsIso ((isQuasicoherentDModule Y).ι.map f) := this
    exact isIso_of_fully_faithful (isQuasicoherentDModule Y).ι f

end DerivedGeometry

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG

/-- A translation by a jet takes the closure of a cell into itself. -/
theorem jetTranslation_mem_closure_schubertCell {ν : X →+ ℤ} (hν : P.IsDominant ν)
    (h : ArcGroup k H k) {x : (ρ.latticeAmbient N k).left}
    (hx : x ∈ closure (ρ.schubertCell P N ν)) :
    (ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom.left x ∈
      closure (ρ.schubertCell P N ν) := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  rw [← JacobsonSpace.closure_inter_closedPoints_eq_closure
    (ρ.isLocallyClosed_schubertCell P ν)] at hx ⊢
  refine map_mem_closure
    (ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom.left.continuous hx ?_
  intro z hz
  refine ⟨(ρ.jetTranslation_mem_schubertCell_iff hG P hν h hz.2).2 hz.1, ?_⟩
  have : IsIso (ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (ρ.jetTranslation N _).hom))
  rw [mem_closedPoints_iff, ← Set.image_singleton
    (f := (ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom.left)]
  exact (ρ.jetTranslation N _).hom.left.homeomorph.isClosedMap _ (mem_closedPoints_iff.1 hz.2)

omit hG [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A simple module on finitely many Schubert varieties is supported in them. -/
theorem support_subset_of_isZeroOn
    {T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    {S : Finset (X →+ ℤ)}
    (hS : ∀ V : (ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient N k).left) (⋃ l ∈ S, ρ.schubertVariety P N l) →
        IsZeroOn T V)
    {x : (ρ.latticeAmbient N k).left}
    (hx : ∀ U : (ρ.latticeAmbient N k).left.Opens, x ∈ U → ¬ IsZero (T.over U)) :
    x ∈ ⋃ l ∈ S, ρ.schubertVariety P N l := by
  by_contra h
  have hcl : IsClosed (⋃ l ∈ S, ρ.schubertVariety P N l) :=
    (Set.toFinite (S : Set (X →+ ℤ))).isClosed_biUnion fun m _ => isClosed_closure
  exact hx ⟨_, hcl.isOpen_compl⟩ h
    ((SheafOfModules.isZero_over_iff T).2 (hS _ disjoint_compl_left))

/-- The support of a simple module on finitely many Schubert varieties has a closed point in a
cell, in whose closure it lies. -/
theorem exists_mem_support_schubertPoints
    {T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hT : IsSimpleDModule T)
    (hsupp : ∃ S : Finset (X →+ ℤ), ∀ V : (ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient N k).left) (⋃ l ∈ S, ρ.schubertVariety P N l) →
        IsZeroOn T V) :
    ∃ (ν : X →+ ℤ) (y : (ρ.latticeAmbient N k).left),
      P.IsDominant ν ∧ y ∈ ρ.schubertPoints P N ν ∧
      (∀ U : (ρ.latticeAmbient N k).left.Opens, y ∈ U → ¬ IsZero (T.over U)) ∧
      ∀ x, (∀ U : (ρ.latticeAmbient N k).left.Opens, x ∈ U → ¬ IsZero (T.over U)) →
        x ∈ closure (ρ.schubertCell P N ν) := by
  classical
  obtain ⟨hq, hs⟩ := hT
  obtain ⟨S, hS⟩ := hsupp
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have := ρ.isProper_latticeAmbient N k
  have : QuasiSeparatedSpace (ρ.latticeAmbient N k).left :=
    quasiSeparatedSpace_of_quasiSeparated (ρ.latticeAmbient N k).hom
  let s := {x : (ρ.latticeAmbient N k).left |
    ∀ U : (ρ.latticeAmbient N k).left.Opens, x ∈ U → ¬ IsZero (T.over U)}
  have hirr : IsIrreducible s := isIrreducible_support_of_isSimple (⟨T, hq⟩ : DModule _)
  have hcl : IsClosed s := isClosed_support T
  obtain ⟨t, ht, hcov⟩ := ρ.exists_finset_schubertVariety_subset hG P (N := N)
  obtain ⟨C, hC, hsC⟩ := isIrreducible_iff_sUnion_isClosed.1 hirr
    (t.image fun ν => closure (ρ.schubertCell P N ν ∩ s))
    (fun C hC => by
      obtain ⟨ν, -, rfl⟩ := Finset.mem_image.1 hC
      exact isClosed_closure)
    (fun x hx => by
      obtain ⟨m, -, hxm⟩ := Set.mem_iUnion₂.1 (ρ.support_subset_of_isZeroOn P hS hx)
      obtain ⟨ν, hν, hxν⟩ := Set.mem_iUnion₂.1 (hcov m hxm)
      exact Set.mem_sUnion.2
        ⟨_, Finset.mem_image_of_mem _ hν, subset_closure ⟨hxν, hx⟩⟩)
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hC
  have hne : (ρ.schubertCell P N ν ∩ s).Nonempty :=
    closure_nonempty_iff.1 (hirr.nonempty.mono hsC)
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hne
    ((ρ.isLocallyClosed_schubertCell P ν).inter hcl.isLocallyClosed)
  exact ⟨ν, y, ht ν hν, (ρ.schubertCell_inter_closedPoints hG P (ht ν hν)).subset ⟨hy.1, hyc⟩,
    hy.2, fun x hx => closure_mono Set.inter_subset_left (hsC hx)⟩

omit hG [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A translated module vanishes outside the closure of a cell that the translation keeps and the
support lies in. -/
theorem isZeroOn_transport_of_support
    (e : ρ.latticeAmbient N k ≅ ρ.latticeAmbient N k)
    {T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z)
    (he : ∀ x ∈ Z, e.hom.left x ∈ Z)
    (hT : ∀ x, (∀ U : (ρ.latticeAmbient N k).left.Opens, x ∈ U → ¬ IsZero (T.over U)) → x ∈ Z) :
    IsZeroOn ((transportModules e).obj T) ⟨Zᶜ, hZ.isOpen_compl⟩ := fun V hV => by
  refine (SheafOfModules.isZero_over_iff T).1
    (isZero_over_of_locally (V := e.hom.left ⁻¹ᵁ V) fun x hx => ?_) _ le_rfl
  by_contra! h
  exact hV hx (he x (hT x h))

omit hG [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A translated module does not vanish near the image of a point of the support. -/
theorem not_isZeroOn_transport_of_support
    (e : ρ.latticeAmbient N k ≅ ρ.latticeAmbient N k)
    {T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    {y : (ρ.latticeAmbient N k).left}
    (hy : ∀ U : (ρ.latticeAmbient N k).left.Opens, y ∈ U → ¬ IsZero (T.over U))
    (W : (ρ.latticeAmbient N k).left.Opens) (hW : e.hom.left y ∈ W) :
    ¬ IsZeroOn ((transportModules e).obj T) W := fun h =>
  hy (e.hom.left ⁻¹ᵁ W) hW ((SheafOfModules.isZero_over_iff T).2 fun V hV => by
    have heq : e.hom.left ⁻¹ᵁ (e.inv.left ⁻¹ᵁ V) = V := inv_preimage_hom_preimage e.symm V
    rw [← heq]
    refine h (e.inv.left ⁻¹ᵁ V) fun z hz => ?_
    have := hV hz
    change e.hom.left (e.inv.left z) ∈ W at this
    rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, e.inv_hom_id] at this)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The point of a translation is a translate of each point of its orbit. -/
theorem exists_jetTranslation_eq_loopClosedPoint {ν : X →+ ℤ}
    {y : (ρ.latticeAmbient N k).left} (hy : y ∈ ρ.schubertPoints P N ν) :
    ρ.IsBounded N (P.loopPoint ν) ∧ ∃ h : ArcGroup k H k,
      (ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom.left y =
        ρ.loopClosedPoint N (P.loopPoint ν) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨hb, φ, hφ⟩ := ρ.exists_jetTranslation_of_mem_schubertPoints N P hy
  obtain ⟨g, rfl⟩ := ArcGroup.exists_jetPoint_eq φ
  refine ⟨hb, g⁻¹, ?_⟩
  rw [← hφ, ρ.jetTranslation_loopClosedPoint N g fun j => ((ρ.isBounded_iff N).1 hb j).1,
    ρ.jetTranslation_loopClosedPoint N g⁻¹ fun j =>
      ((ρ.isBounded_iff N).1 (ρ.isBounded_toLoopGroup_mul hb g) j).1,
    ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

omit hG [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Keeping the primes of a set keeps the functions vanishing on it. -/
theorem notMem_basicOpen_of_primeIdealOf {U : (ρ.latticeAmbient N k).left.Opens}
    (hU : IsAffineOpen U) {C : Set (ρ.latticeAmbient N k).left}
    {f g : Γ((ρ.latticeAmbient N k).left, U)}
    (h : (∀ x (hx : x ∈ U), x ∈ C → f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) →
      ∀ x (hx : x ∈ U), x ∈ C → g ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
    (hf : ∀ x ∈ C, x ∉ (ρ.latticeAmbient N k).left.basicOpen f) :
    ∀ x ∈ C, x ∉ (ρ.latticeAmbient N k).left.basicOpen g := fun x hx hxg =>
  have hxU := (ρ.latticeAmbient N k).left.basicOpen_le _ hxg
  (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x, hxU⟩ g).1 hxg
    (h (fun z hz hzC => by_contra fun hzf =>
      hf z hzC ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨z, hz⟩ f).2 hzf)) x hxU hx)

/-- At `t^ν` a simple module living on the closure of the cell with nilpotent cell fields is
`IC_ν`. -/
theorem nonempty_iso_intersectionCohomology_of_support {ν : X →+ ℤ} (hν : P.IsDominant ν)
    {L T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hL : ρ.IsIntersectionCohomology P N ν L) (hT : IsSimpleDModule T)
    (hT0 : IsZeroOn T ⟨(closure (ρ.schubertCell P N ν))ᶜ, isClosed_closure.isOpen_compl⟩)
    (hne : ∀ W : (ρ.latticeAmbient N k).left.Opens,
      ρ.loopClosedPoint N (P.loopPoint ν) ∈ W → ¬ IsZeroOn T W)
    (hnil : ∀ U : (ρ.latticeAmbient N k).left.Opens, IsAffineOpen U →
      ∀ E : vectorFields (ρ.latticeAmbient N k) U,
        (∀ M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
          isQuasicoherentDModule (ρ.latticeAmbient N k) M →
          IsInvariantAlong (ρ.ambientAction N)
            (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M →
          ∀ m : sectionsModule (ρ.latticeAmbient N k) M U, ∃ i : ℕ, E.1 ^ i • m = 0) →
        ∀ m : sectionsModule (ρ.latticeAmbient N k) T U, ∃ i : ℕ, E.1 ^ i • m = 0) :
    Nonempty (T ≅ L) := by
  have : Algebra.Smooth k H := hG.1
  have := ρ.smooth_latticeAmbient N k
  let F := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨d, v, hd, hbr, ⟨f, hf⟩, htan, hn⟩ := exists_nilpotent_cellFields F ν N hG hν hL.1
  have hpt : ρ.loopClosedPoint N (P.loopPoint ν) ∈ ρ.schubertPoints P N ν :=
    ⟨_, ⟨hL.1, 1, by simp⟩, rfl⟩
  have hx₀ := ((ρ.schubertCell_inter_closedPoints hG P hν).superset hpt).1
  refine nonempty_iso_of_nilpotentFields (ρ.isLocallyClosed_schubertCell P ν)
    (ρ.isIrreducible_schubertCell hG P hν hL.1) hL.2 (isAffineOpen_cellOpen F ν N) v hbr f hx₀ hf
    (fun a g hg => ρ.notMem_basicOpen_of_primeIdealOf (isAffineOpen_cellOpen F ν N)
      (htan _ (ρ.preimage_ambientAction_schubertCell hG P hν) a g) hg)
    ?_ hT hT0 hne (fun a => hn L hL.2.1.1.1
      (IsIntersectionCohomology.isInvariantAlong hG P ρ hν hL) a)
    fun a => hnil _ (isAffineOpen_cellOpen F ν N) (v a) fun M hM hi => hn M hM hi a
  refine (IsEmbedding.inclusion (closure_minimal (fun x hx => hx.1) isClosed_closure :
    closure (ρ.schubertCell P N ν) ⊆ ρ.schubertVariety P N ν)).isInducing.topologicalKrullDim_le.trans
    (ρ.topologicalKrullDim_schubertVariety_le hG P hν ⟨_, hpt⟩ hd)

/-- **A simple module on finitely many Schubert varieties on whose translates the fields nilpotent
on all equivariant modules are nilpotent is an intersection cohomology module.** -/
theorem exists_isIntersectionCohomology_of_isSimpleDModule
    {T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hT : IsSimpleDModule T)
    (hsupp : ∃ S : Finset (X →+ ℤ), ∀ V : (ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient N k).left) (⋃ l ∈ S, ρ.schubertVariety P N l) →
        IsZeroOn T V)
    (hnil : ∀ (φ : JetAlgebra k H (2 * N) →ₐ[k] k) (U : (ρ.latticeAmbient N k).left.Opens),
      IsAffineOpen U → ∀ E : vectorFields (ρ.latticeAmbient N k) U,
        (∀ M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
          isQuasicoherentDModule (ρ.latticeAmbient N k) M →
          IsInvariantAlong (ρ.ambientAction N)
            (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M →
          ∀ m : sectionsModule (ρ.latticeAmbient N k) M U, ∃ i : ℕ, E.1 ^ i • m = 0) →
        ∀ m : sectionsModule (ρ.latticeAmbient N k)
          ((transportModules (ρ.jetTranslation N φ)).obj T) U, ∃ i : ℕ, E.1 ^ i • m = 0) :
    ∃ ν, P.IsDominant ν ∧ ρ.IsIntersectionCohomology P N ν T := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨ν, y, hν, hy, hys, hsub⟩ := ρ.exists_mem_support_schubertPoints hG P hT hsupp
  obtain ⟨hb, h, hh⟩ := ρ.exists_jetTranslation_eq_loopClosedPoint hG P hy
  obtain ⟨L, hL⟩ := ρ.exists_isIntersectionCohomology hG P hν hb
  let φ := ArcGroup.jetPoint h (2 * N)
  let e := ρ.jetTranslation N φ
  obtain ⟨i⟩ := ρ.nonempty_iso_intersectionCohomology_of_support hG P hν hL
    (isSimpleDModule_transportModules e hT)
    (ρ.isZeroOn_transport_of_support e isClosed_closure
      (fun _ hx => ρ.jetTranslation_mem_closure_schubertCell hG P hν h hx) hsub)
    (fun W hW => ρ.not_isZeroOn_transport_of_support e hys W (hh.symm ▸ hW))
    (hnil φ)
  obtain ⟨j⟩ := ρ.nonempty_iso_transport_jetTranslation N φ
    (IsIntersectionCohomology.isInvariantAlong hG P ρ hν hL) hL.2.1.1.1
  exact ⟨ν, hν, hb, hL.2.of_iso ((transportModules e).preimageIso (i ≪≫ j)).symm⟩

/-- **A simple submodule of an object at a level is an intersection cohomology module.** -/
theorem exists_isIntersectionCohomology_of_mono
    {M T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))} (t : T ⟶ M)
    [Mono t] (hM : ρ.IsSatakeModule P N M) (hT : IsSimpleDModule T) :
    ∃ ν, P.IsDominant ν ∧ ρ.IsIntersectionCohomology P N ν T := by
  have : Algebra.Smooth k H := hG.1
  refine ρ.exists_isIntersectionCohomology_of_isSimpleDModule hG P hT ?_ fun φ U _ E hE m => ?_
  · obtain ⟨S, hS⟩ := hM.2.1
    refine ⟨S, fun V hV W hW => ?_⟩
    have : Subsingleton (M.val.obj (op W)) := hS V hV W hW
    exact (app_injective_of_mono t W).subsingleton
  · let e := ρ.jetTranslation N φ
    obtain ⟨j⟩ := ρ.nonempty_iso_transport_jetTranslation N φ hM.2.2 hM.1.1.1
    let s := (transportModules e).map t ≫ j.inv
    have : Mono s := inferInstanceAs (Mono ((transportModules e).map t ≫ j.inv))
    obtain ⟨i, hi⟩ := hE M hM.1.1.1 hM.2.2 (s.val.app (op U) m)
    refine ⟨i, app_injective_of_mono s U ?_⟩
    exact ((s.val.app (op U)).hom.map_smul (E.1 ^ i) m).trans (hi.trans (map_zero _).symm)

/-- **A simple subquotient of an object at a level is an intersection cohomology module.** -/
theorem exists_isIntersectionCohomology_of_subquotient
    {M E T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))} (π : M ⟶ E)
    [Epi π] (hE : isQuasicoherentDModule (ρ.latticeAmbient N k) E) (t : T ⟶ E) [Mono t]
    (hM : ρ.IsSatakeModule P N M) (hT : IsSimpleDModule T) :
    ∃ ν, P.IsDominant ν ∧ ρ.IsIntersectionCohomology P N ν T := by
  have : Algebra.Smooth k H := hG.1
  refine ρ.exists_isIntersectionCohomology_of_isSimpleDModule hG P hT ?_ fun φ U hU D hD m => ?_
  · obtain ⟨S, hS⟩ := hM.2.1
    refine ⟨S, fun V hV => isZeroOn_of_subsingleton fun U _ _ hUV => ?_⟩
    have : Subsingleton (M.val.obj (op U.1)) := hS V hV U.1 hUV
    have : Subsingleton (E.val.obj (op U.1)) :=
      (app_surjective_of_epi U.2 π hM.1.1.1 hE).subsingleton
    exact (app_injective_of_mono t U.1).subsingleton
  · let e := ρ.jetTranslation N φ
    have hMe := Semipurity.isQuasicoherentDModule_transportModules e M hM.1.1.1
    have hEe := Semipurity.isQuasicoherentDModule_transportModules e E hE
    obtain ⟨j⟩ := ρ.nonempty_iso_transport_jetTranslation N φ hM.2.2 hM.1.1.1
    let s := (transportModules e).map t
    let p := (transportModules e).map π
    obtain ⟨a, ha⟩ := app_surjective_of_epi hU p hMe hEe (s.val.app (op U) m)
    obtain ⟨i, hi⟩ := hD _ hM.1.1.1 hM.2.2 (j.inv.val.app (op U) a)
    refine ⟨i, app_injective_of_mono s U ?_⟩
    have hz : D.1 ^ i • (show sectionsModule (ρ.latticeAmbient N k)
        ((transportModules e).obj M) U from a) = 0 := by
      refine app_injective_of_mono j.inv U ?_
      exact ((j.inv.val.app (op U)).hom.map_smul (D.1 ^ i) a).trans
        (hi.trans (map_zero _).symm)
    refine ((s.val.app (op U)).hom.map_smul (D.1 ^ i) m).trans ?_
    refine (congrArg ((show differentialOperatorsOn (ρ.latticeAmbient N k) U from D.1 ^ i) • ·)
      (show (show sectionsModule (ρ.latticeAmbient N k) _ U from s.val.app (op U) m) =
        p.val.app (op U) a from ha.symm)).trans ?_
    exact ((p.val.app (op U)).hom.map_smul (D.1 ^ i) a).symm.trans
      ((congrArg (p.val.app (op U)) hz).trans ((map_zero _).trans (map_zero _).symm))

end LanglandsStatement.MatrixRealisation

end
