/-
The weight functors are exact on Satake modules.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.LanglandsSatake.CriticalWeight
import Canon.Lemmas.LanglandsSatake.Semisimple.CompactDeRhamExact
import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.LanglandsSatake.Weight.ComponentCount

/-!
# The weight functors are exact on Satake modules

The compactly supported cohomology of a Satake module on a semi-infinite cell lives in one degree,
so a short exact sequence of Satake modules gives one of weight spaces, and these are finite
dimensional by dévissage. The weight `l` does not occur in `IC_m` unless `S_l` meets `Gr^{≤m}`,
and occurs when `t^l` lies in `Gr^m`, for then the boundary of `Gr^{≤m}` does not meet `S_l`.

## Main results

* `LanglandsSatake.injective_weightFunctor`, `LanglandsSatake.exact_weightFunctor`,
  `LanglandsSatake.surjective_weightFunctor`: exactness.
* `LanglandsSatake.finite_weightFunctor`, `LanglandsSatake.finrank_weightFunctor_add`.
* `LanglandsSatake.subsingleton_weightFunctor_intersectionCohomology`,
  `LanglandsSatake.finrank_weightFunctor_intersectionCohomology`: the weights of `IC_m`.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement Semipurity TopologicalSpace Topology DerivedCategory

namespace LanglandsSatake

open MatrixRealisation

/-- A linear map into the middle of an exact pair with finite ends has finite middle. -/
theorem finite_of_exact {k : Type*} [Field k] {U V W : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Module.Finite k U]
    [Module.Finite k W] {f : U →ₗ[k] V} {g : V →ₗ[k] W} (h : Function.Exact f g) :
    Module.Finite k V := by
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq, h.linearMap_ker_eq]
  exact LinearMap.range_eq_map f ▸ (Module.Finite.fg_top).map f


section Supports

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {R : Sheaf (Opens.grothendieckTopology X.left) RingCat.{u}}
  [HasExt.{u} (SheafOfModules.{u} R)] [Linear k (SheafOfModules.{u} R)]

/-- Extensions with supports are finite dimensional when those of an open piece and of the rest
are. -/
theorem finite_ext_of_open_closed {M N : SheafOfModules.{u} R} {Z O Y Y' : Set X.left}
    (hZ : IsLocallyClosed Z) (hO : IsOpen O) (hY : IsLocallyClosed Y) (hY' : IsLocallyClosed Y')
    (hYeq : O ∩ Z = Y) (hY'eq : Z \ O = Y') {b : ℕ}
    [Module.Finite k (Ext.{u} ((extendByZero hY).obj M) N b)]
    [Module.Finite k (Ext.{u} ((extendByZero hY').obj M) N b)] :
    Module.Finite k (Ext.{u} ((extendByZero hZ).obj M) N b) := by
  subst hYeq hY'eq
  obtain ⟨f, g, -, -, hex⟩ := exists_exact_extPrecomp (k := k) hZ hO hY hY' M N b
  exact finite_of_exact hex

end Supports

section Critical

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {C S Y : Set X.left}

/-- In the critical degree finiteness on the open stratum passes to the whole, when the rest
vanishes up to that degree. -/
theorem finite_ext_of_vanishBelow (hC : IsClosed C) (hMC : IsZeroOn M ⟨Cᶜ, hC.isOpen_compl⟩)
    {n₀ : ℕ} (hn₀ : C ⊆ dimensionLocus X n₀) (hS : IsLocallyClosed S) (hYC : Y ⊆ C)
    (hCY : IsClosed (C \ Y)) {q : ℕ}
    (hrest : VanishBelow.{u} M (structureModule X) (q + 1) (S ∩ (C \ Y)))
    (hSY : IsLocallyClosed (S ∩ Y))
    (hfin : Module.Finite k (Ext.{u} ((extendByZero hSY).obj M) (structureModule X) q)) :
    Module.Finite k (Ext.{u} ((extendByZero hS).obj M) (structureModuleOfDim X n₀) q) := by
  have hA : IsLocallyClosed (Cᶜ ∩ S) := hC.isOpen_compl.isLocallyClosed.inter hS
  have hSC : IsLocallyClosed (S ∩ C) := hS.inter hC.isLocallyClosed
  have hR : IsLocallyClosed (S ∩ (C \ Y)) := hS.inter hCY.isLocallyClosed
  have := vanishBelow_of_isZeroOn (N := structureModuleOfDim X n₀) (b := q + 1) hMC
    Set.inter_subset_left hA q q.lt_succ_self
  have := hrest hR q q.lt_succ_self
  have : Module.Finite k (Ext.{u} ((extendByZero hSC).obj M) (structureModule X) q) := by
    refine finite_ext_of_open_closed (k := k) hSC hCY.isOpen_compl hSY hR ?_ ?_
    · exact Set.ext fun y => ⟨fun h => ⟨h.2.1, by_contra fun hy => h.1 ⟨h.2.2, hy⟩⟩,
        fun h => ⟨fun h' => h'.2 h.2, h.1, hYC h.2⟩⟩
    · rw [Set.sdiff_compl, Set.inter_assoc, Set.inter_eq_right.2 Set.sdiff_subset]
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_structureModuleOfDim (M := M) hSC
    (Set.inter_subset_right.trans hn₀) q
  have := Module.Finite.equiv e.symm
  exact finite_ext_of_open_closed (k := k) hS hC.isOpen_compl hA hSC rfl Set.sdiff_compl

end Critical

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

/-- Compactly supported cohomology of a zero module vanishes. -/
theorem subsingleton_compactDeRham_of_isZero {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom] {Z : Set X.left}
    (hZ : IsLocallyClosed Z) (j : ℤ) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsZero M) : Subsingleton ((compactDeRham X hZ j).obj M) :=
  have : ∀ n, Subsingleton (SupportDual.equivariant (k := k) (structureModuleOfDim X n) M hZ n j) :=
    fun _ => subsingleton_equivariant hZ j fun _ _ => subsingleton_of_forall_eq 0 fun x => by
      rw [← Ext.mk₀_id_comp x, ((extendByZero hZ).map_isZero hM).eq_of_src (𝟙 _) 0, Ext.mk₀_zero,
        Ext.zero_comp]
  inferInstanceAs (Subsingleton (∀ n,
    SupportDual.equivariant (k := k) (structureModuleOfDim X n) M hZ n j))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) (N : ℕ) (l : X →+ ℤ)
  {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))}
  (hS : S.ShortExact)

omit [ConnectedSpace (PrimeSpectrum H)] in
include hS in
/-- Compactly supported cohomology on a semi-infinite cell is exact in the middle. -/
theorem exact_weightFunctor :
    Function.Exact ((ρ.weightFunctor P N l).map S.f).hom ((ρ.weightFunctor P N l).map S.g).hom := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  exact exact_compactDeRham _ (holonomicComplexes_shift_structureModuleOfDim _)
    (hasNatDuality_structureModuleOfDim _) _ _ hS

include hG hS in
/-- The weight functor keeps injections into Satake modules with Satake quotient. -/
theorem injective_weightFunctor (h₃ : ρ.IsSatakeModule P N S.X₃) :
    Function.Injective ((ρ.weightFunctor P N l).map S.f).hom := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  exact injective_compactDeRham _ (holonomicComplexes_shift_structureModuleOfDim _)
    (hasNatDuality_structureModuleOfDim _) _ _ hS
    (subsingleton_compactDeRham_semiInfiniteCell hG P ρ h₃ l (by omega))

include hG hS in
/-- The weight functor keeps surjections with Satake kernel. -/
theorem surjective_weightFunctor (h₁ : ρ.IsSatakeModule P N S.X₁) :
    Function.Surjective ((ρ.weightFunctor P N l).map S.g).hom := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  exact surjective_compactDeRham _ (holonomicComplexes_shift_structureModuleOfDim _)
    (hasNatDuality_structureModuleOfDim _) _ _ hS
    (subsingleton_compactDeRham_semiInfiniteCell hG P ρ h₁ l (by omega))

include hG in
/-- Off the translations in the closure of `Gr^m` the weight spaces of `IC_m` vanish. -/
theorem subsingleton_weightFunctor_intersectionCohomology {m : X →+ ℤ} (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A)
    (hl : P.grassmannianPoint l ∉ closure (P.arcOrbit m)) :
    Subsingleton ((ρ.weightFunctor P N l).obj A) := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hA.1
  have hC : IsClosed (ρ.schubertVariety P N m) := isClosed_closure
  have hS := ρ.isLocallyClosed_semiInfiniteCell P N l
  refine subsingleton_compactDeRham_of_ext hS _ fun n q _ => ?_
  have hempty : ρ.semiInfiniteCell P N l ∩ ρ.schubertVariety P N m = ∅ := by
    refine Set.not_nonempty_iff_eq_empty.1 fun h => ?_
    obtain ⟨x, hx⟩ := nonempty_inter_closedPoints h (hS.inter hC.isLocallyClosed)
    obtain ⟨f, -, hr⟩ := exists_isEmbedding_semiInfiniteOrbit_inter hG P ρ hne l
    obtain ⟨y, -⟩ := hr.superset hx
    exact hl ((P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1.1 ⟨y.1, y.2⟩)
  have hMC : IsZeroOn A ⟨(ρ.schubertVariety P N m)ᶜ, hC.isOpen_compl⟩ := fun W hW =>
    hA.2.2.1 W (hW.trans fun x hx h => hx (closure_schubertCell hG P ρ hm ▸ h))
  refine vanishBelow_of_inter_of_isZeroOn (b := q + 1) hC hMC ?_ _ q (lt_add_one q)
  rw [Set.inter_assoc, hempty, Set.inter_empty]
  exact vanishBelow_empty (M := A)

include hG in
/-- A Schubert variety lies in the part of one dimension of the ambient. -/
theorem exists_schubertVariety_subset_dimensionLocus {m : X →+ ℤ} (hm : P.IsDominant m)
    (hirr : IsIrreducible (ρ.schubertCell P N m)) :
    ∃ n₀, ρ.schubertVariety P N m ⊆ dimensionLocus (ρ.latticeAmbient N k) n₀ := by
  obtain ⟨x, hx⟩ := hirr.nonempty
  obtain ⟨n₀, hxn⟩ := Opens.mem_iSup.1
    ((iSup_dimensionLocus (ρ.latticeAmbient N k)).ge (Opens.mem_top x))
  exact ⟨n₀, (closure_schubertCell hG P ρ hm).ge.trans <| closure_minimal
    (hirr.isConnected.isPreconnected.subset_isClopen
      ⟨isClosed_dimensionLocus n₀, (dimensionLocus _ n₀).isOpen⟩ ⟨x, hx, hxn⟩)
    (isClosed_dimensionLocus n₀)⟩

include hG in
/-- The weight spaces of intersection cohomology are finite dimensional. -/
theorem finite_weightFunctor_intersectionCohomology {m : X →+ ℤ} (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A) :
    Module.Finite k ((ρ.weightFunctor P N l).obj A) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hA.1
  obtain ⟨n₀, hn₀⟩ := exists_schubertVariety_subset_dimensionLocus hG P ρ N hm
    (isIrreducible_schubertCell hG P ρ hm hA.1)
  have hS := ρ.isLocallyClosed_semiInfiniteCell P N l
  have hC : IsClosed (ρ.schubertVariety P N m) := isClosed_closure
  have hMC : IsZeroOn A ⟨(ρ.schubertVariety P N m)ᶜ, hC.isOpen_compl⟩ := fun W hW =>
    hA.2.2.1 W (hW.trans fun x hx h => hx (closure_schubertCell hG P ρ hm ▸ h))
  rcases lt_or_ge ((n₀ : ℤ) - l P.twoRho) 0 with hlt | hge
  · have : Subsingleton ((ρ.weightFunctor P N l).obj A) :=
      subsingleton_compactDeRham_of_ext hS _ fun n q hnq => by
        refine vanishBelow_of_inter_of_isZeroOn (b := q + 1) hC hMC ?_ _ q (lt_add_one q)
        rw [show (dimensionLocus (ρ.latticeAmbient N k) n : Set (ρ.latticeAmbient N k).left) ∩
            ρ.semiInfiniteCell P N l ∩ ρ.schubertVariety P N m = ∅ from
          Set.eq_empty_of_forall_notMem fun y hy =>
            (show n ≠ n₀ by omega) (dimensionLocus_unique hy.1.1 (hn₀ hy.2))]
        exact vanishBelow_empty (M := A)
    infer_instance
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hge
  have hCY : IsClosed (ρ.schubertVariety P N m \ ρ.schubertCell P N m) := by
    simp only [MatrixRealisation.schubertCell, Set.sdiff_sdiff_right_self]
    exact hC.inter isClosed_closure
  have hSY := hS.inter (ρ.isLocallyClosed_schubertCell (N := N) P m)
  have hfin := (finite_and_finrank_ext_eq_card_irreducibleComponents hG P ρ hm hA l
    (Set.sdiff_subset.trans hn₀) hq.symm hSY).1
  have := finite_ext_of_vanishBelow hC hMC hn₀ hS Set.sdiff_subset hCY
    (vanishBelow_boundary_of_strata hG P ρ hm hne hn₀ hS fun ν hν hle hne Y hY hsub =>
      vanishBelow_boundary_stratum hG P ρ hm hA hν hle hne hq.symm hY hsub) hSY hfin
  obtain ⟨e⟩ := nonempty_linearEquiv_compactDeRham_dual hS _
    (holonomicComplexes_shift_structureModuleOfDim _) (hasNatDuality_structureModuleOfDim _)
    hq.symm fun n p hn _ => subsingleton_ext_structureModuleOfDim_of_ne hC hMC hn₀ hS hn p
  exact Module.Finite.equiv e.symm

include hG in
/-- **Weight spaces of Satake modules are finite dimensional.** -/
theorem finite_weightFunctor
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A) : Module.Finite k ((ρ.weightFunctor P N l).obj A) := by
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  refine hA.1.devissage (p := fun E => Module.Finite k ((ρ.weightFunctor P N l).obj E))
    (fun E hE => ?_) (fun S hS h₁ h₃ => ?_) fun E T π t hπ ht hE hT hTs => ?_
  · have : Subsingleton ((ρ.weightFunctor P N l).obj E) :=
      subsingleton_compactDeRham_of_isZero (ρ.isLocallyClosed_semiInfiniteCell P N l) _ hE
    infer_instance
  · have : Module.Finite k ((ρ.weightFunctor P N l).obj S.X₁) := h₁
    have : Module.Finite k ((ρ.weightFunctor P N l).obj S.X₃) := h₃
    exact finite_of_exact (exact_weightFunctor P ρ N l hS)
  · obtain ⟨ν, hν, hIC⟩ := exists_isIntersectionCohomology_of_subquotient hG P ρ π hE.1.1 t hA hTs
    exact finite_weightFunctor_intersectionCohomology hG P ρ N l hν hIC

include hG hS in
/-- Dimensions of weight spaces add in short exact sequences. -/
theorem finrank_weightFunctor_add (h₁ : ρ.IsSatakeModule P N S.X₁)
    (h₃ : ρ.IsSatakeModule P N S.X₃) :
    Module.finrank k ((ρ.weightFunctor P N l).obj S.X₂) =
      Module.finrank k ((ρ.weightFunctor P N l).obj S.X₁) +
        Module.finrank k ((ρ.weightFunctor P N l).obj S.X₃) := by
  have := finite_weightFunctor hG P ρ N l h₁
  have := finite_weightFunctor hG P ρ N l h₃
  have hx := exact_weightFunctor P ρ N l hS
  have := finite_of_exact hx
  rw [← ((ρ.weightFunctor P N l).map S.g).hom.finrank_range_add_finrank_ker, hx.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (injective_weightFunctor hG P ρ N l hS h₃),
    LinearMap.range_eq_top.2 (surjective_weightFunctor hG P ρ N l hS h₁), finrank_top, add_comm]

include hG in
/-- **The weight of a translation in the open orbit**: if `t^l` lies in `Gr^m` then `F_l(IC_m)` has
the number of components of `S_l ∩ Gr^{≤m}` as dimension, so it is not zero. -/
theorem finrank_weightFunctor_intersectionCohomology {m : X →+ ℤ} (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A) (hl : P.grassmannianPoint l ∈ P.arcOrbit m) :
    Module.finrank k ((ρ.weightFunctor P N l).obj A) =
        Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
      0 < Module.finrank k ((ρ.weightFunctor P N l).obj A) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hA.1
  obtain ⟨n₀, hn₀⟩ := exists_schubertVariety_subset_dimensionLocus hG P ρ N hm
    (isIrreducible_schubertCell hG P ρ hm hA.1)
  obtain ⟨e, he, hcomp⟩ :=
    (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).2 (subset_closure hl)
  have hSY := (ρ.isLocallyClosed_semiInfiniteCell P N l).inter
    (ρ.isLocallyClosed_schubertCell (N := N) P m)
  obtain ⟨d, hd, hdge⟩ := exists_le_topologicalKrullDim_schubertCell hG P ρ hne hm
  have hdim := topologicalKrullDim_schubertVariety_le hG P ρ hm hne hd
  have hdn := (exists_hasDeltaChart_codimension hA.2 (ρ.isLocallyClosed_schubertCell P m)
    (isIrreducible_schubertCell hG P ρ hm hA.1) (Set.sdiff_subset.trans hn₀)
    ((IsEmbedding.inclusion Set.sdiff_subset).isInducing.topologicalKrullDim_le.trans hdim) hdge
    (isIrreducible_schubertCell hG P ρ hm hA.1).nonempty.some_mem).1
  obtain ⟨y, hy⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1.2 (subset_closure hl)
  let C := irreducibleComponent (⟨y, hy⟩ : ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)))
  have hCmem : C ∈ irreducibleComponents _ := irreducibleComponent_mem_irreducibleComponents _
  obtain ⟨f, hf, hr⟩ := exists_isEmbedding_semiInfiniteOrbit_inter hG P ρ hne l
  have hed : (e : WithBot ℕ∞) ≤ d := by
    rw [← hcomp C hCmem, pointsDimension, (IsHomeomorph.topologicalKrullDim_eq _
      (IsEmbedding.subtypeVal.homeomorphImage C).isHomeomorph).symm]
    exact (IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le).trans
      ((hf.isInducing.codRestrict fun z => (hr.le ⟨z, rfl⟩).1.2).topologicalKrullDim_le.trans hdim)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = n₀ - l P.twoRho := by
    rw [AddMonoidHom.add_apply] at he
    have : e ≤ d := by exact_mod_cast hed
    exact ⟨((n₀ : ℤ) - l P.twoRho).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hcard := (finite_and_finrank_ext_eq_card_irreducibleComponents hG P ρ hm hA l
    (Set.sdiff_subset.trans hn₀) hq hSY).2
  have heq := (finrank_weightFunctor_eq_finrank_ext hG P ρ _
    (holonomicComplexes_shift_structureModuleOfDim _) (hasNatDuality_structureModuleOfDim _) hm hA l
    hn₀ hq (fun ν hν hle hνm Y hY hsub => ?_) hSY).trans hcard
  · refine ⟨heq, heq ▸ ?_⟩
    have := finite_irreducibleComponents_semiInfiniteOrbit_inter hG P ρ hne l
    have : Nonempty (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
      ⟨⟨C, hCmem⟩⟩
    exact Nat.card_pos
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · exact vanishBelow_empty (M := A)
  have hmem := ρ.grassmannianPoint_mem_of_stratum_nonempty hG P hν
    (hYne.mono fun x hx => (hsub hx).2)
  rw [P.closure_arcOrbit_eq hG hν] at hmem
  obtain ⟨ν', ⟨hν', hν'le⟩, hmem'⟩ := Set.mem_iUnion₂.1 hmem
  obtain rfl := (P.existsUnique_mem_arcOrbit hG (P.grassmannianPoint l)).unique
    ⟨hν', hmem'⟩ ⟨hm, hl⟩
  exact absurd ((P.dominanceOrder hG).le_antisymm _ _ hle hν'le) hνm


end LanglandsSatake

end
