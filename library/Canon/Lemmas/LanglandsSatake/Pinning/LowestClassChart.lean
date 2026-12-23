import Canon.Lemmas.ClassicalLanglands.Convolution.Assembly.SchubertInput
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedClasses
import Canon.Lemmas.LanglandsSatake.Semisimple.SupportPairing
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeCategory.DualGroup.ClosureWeights

/-!
# The classes of lowest weight live near the lowest translation

Let `y` be the antidominant translation in the orbit of a dominant `μ`. The closure of `S_y`
meets the Schubert variety of `μ` in the point `t^y` alone, so a class of `IC_μ` seen by
restriction to that closure, as one of weight `y` is, is seen on every open neighbourhood of `t^y`.

## Main results

* `LanglandsSatake.eq_zero_of_comp_eq_zero_of_stalks`: a class into a module living in an open
  that vanishes on the open vanishes.
* `LanglandsSatake.lowest_translation`: the lowest translation, its degree and its orbit.
* `LanglandsSatake.semiInfiniteClosure_inter_schubertVariety_subset`: the one point.
* `LanglandsSatake.exists_restriction_ne_zero_of_closure`: the detection.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation SheafOfModules

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Stalks

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- **Locality of classes.** If `G` has zero stalks on `V`, a class from `F` to `G` is zero as
soon as it is zero on a submodule with all the stalks of `F` outside `V`. -/
theorem eq_zero_of_comp_eq_zero_of_stalks {U V : Opens T} (hcov : ∀ x, x ∈ U ∨ x ∈ V)
    {F' F G : SheafOfModules.{u} R} (f : F' ⟶ F) [Mono f]
    (hf : ∀ x ∈ U, Epi ((stalkAb R x).map f))
    (hG : ∀ x ∈ V, IsZero ((stalkAb R x).obj G)) {q : ℕ} (z : Ext F G q)
    (hz : (Ext.mk₀ f).comp z (zero_add q) = 0) : z = 0 := by
  have := SheafOfModules.isGrothendieckAbelian R
  have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  obtain ⟨ζ, hζ⟩ := Ext.contravariant_sequence_exact₂ hS G z hz
  let Q := cokernel f
  -- the cokernel lives in `V`
  have hQ : ∀ x ∈ U, IsZero ((stalkAb R x).obj Q) := fun x hx => by
    have := hf x hx
    have : Epi ((stalkAb R x).map (cokernel.π f)) := inferInstance
    refine IsZero.of_epi_eq_zero ((stalkAb R x).map (cokernel.π f))
      ((cancel_epi ((stalkAb R x).map f)).1 ?_)
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]
  have : Epi (sectionsSupportedInι Q V) := Preadditive.epi_of_cancel_zero _ fun g hg =>
    hom_ext_stalkAb fun x => by
      by_cases hx : x ∈ V
      · have := isIso_stalkAb_sectionsSupportedInι Q hx
        refine (cancel_epi ((stalkAb R x).map (sectionsSupportedInι Q V))).1 ?_
        rw [← Functor.map_comp, ← Functor.map_comp, hg, comp_zero]
      · exact (hQ x ((hcov x).resolve_right hx)).eq_of_src _ _
  have : IsIso (sectionsSupportedInι Q V) := isIso_of_mono_of_epi _
  have hι : sectionsSupportedInι G V = 0 := hom_ext_stalkAb fun x => by
    by_cases hx : x ∈ V
    · exact (hG x hx).eq_of_tgt _ _
    · exact (isZero_stalkAb_sectionsSupportedIn G hx).eq_of_src _ _
  let η : sectionsSupportedInFunctor (R := R) V ⟶ 𝟭 (SheafOfModules.{u} R) :=
    { app := fun M => sectionsSupportedInι M V
      naturality := fun _ _ g => sectionsSupportedInMap_ι g V }
  have hn := ExtExternal.mapExactFunctor_naturality η ζ
  rw [mapExactFunctor_id_of_enoughInjectives,
    show η.app G = 0 from hι, Ext.mk₀_zero, Ext.comp_zero] at hn
  have hζ0 : ζ = 0 := by
    rw [← Ext.mk₀_id_comp ζ, ← IsIso.inv_hom_id (sectionsSupportedInι Q V),
      ← Ext.mk₀_comp_mk₀_assoc]
    exact (congrArg (fun w => (Ext.mk₀ (inv (sectionsSupportedInι Q V))).comp w (zero_add q))
      hn.symm).trans (Ext.comp_zero _ _ _ _ _)
  exact hζ.symm.trans (hζ0 ▸ Ext.comp_zero _ _ _ _ _)

end Stalks

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {μ y : X →+ ℤ}
include hG

/-- The antidominant translation of an orbit is its lowest one: `⟨2ρ, y⟩ = -⟨2ρ, μ⟩`, and the
semi-infinite orbits below `S_y` miss the closure of the orbit, `S_y` meeting it in `t^y`. -/
theorem lowest_translation (hμ : P.IsDominant μ) (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) :
    y P.twoRho = -μ P.twoRho ∧ ∀ m, P.DominanceLE m y → ∀ x ∈ P.semiInfiniteOrbit m,
      x ∈ closure (P.arcOrbit μ) → x = P.grassmannianPoint y := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, ν, htor, -, hsurj, _, hev, -, -, -, -, hpos, hgen, hν⟩ :=
    P.exists_latticeModel hG
  have hclosure : ∀ m, P.IsDominant m → closure (P.arcOrbit m) =
      ⋃ n ∈ {n | P.IsDominant n ∧ P.DominanceLE n m}, P.arcOrbit n :=
    fun _ hm => P.closure_arcOrbit_eq hG hm
  have hdim := fun l m hm => P.semiInfiniteOrbit_inter_closure_arcOrbit hG l (m := m) hm
  obtain ⟨w, O, hw⟩ := P.exists_orbitOrder hG hclosure (fun l m hm h => (hdim l m hm).1.1 h)
    fun l σ hl hσ hlow => by
      obtain ⟨Y, e, U, -, hYp, -⟩ :=
        HopfAlgebra.BorelTorus.exists_schubertVariety_arcOrbit hev htor hsurj hpos V hgen hν hl
      have : IsProper Y.hom := hYp.isProper
      have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
      exact P.subsingleton_lowest hG hl hσ hlow e fun ν => hdim ν l hl
  have hmem : ∀ m : X →+ ℤ, P.grassmannianPoint m ∈ P.semiInfiniteOrbit m := fun m => by
    obtain ⟨R, hR⟩ := P.exists_radicalLoops
    exact ⟨1, (hR 1).1 R.one_mem, by simp [HopfAlgebra.BorelTorus.grassmannianPoint]⟩
  -- `y` is the lowest translation `w μ`
  obtain ⟨μ', hμ', hyμ', habove⟩ := P.exists_dominant_above hG hclosure hy
  obtain rfl : μ' = μ := (P.existsUnique_mem_arcOrbit hG _).unique ⟨hμ', hyμ'⟩ ⟨hμ, hyμ⟩
  have h1 : y - w μ' ∈ AddSubmonoid.closure P.positiveCoroots :=
    O.lowest μ' hμ y ⟨_, hyμ, hmem y⟩
  have h2 : -(y - w μ') ∈ AddSubmonoid.closure P.positiveCoroots := by
    rw [neg_sub]
    exact habove (w μ') (subset_closure (O.point_mem μ' hμ))
  obtain rfl : y = w μ' := sub_eq_zero.1 (O.eq_zero _ h1 h2)
  refine ⟨hw μ', fun m hm x hxm hx => ?_⟩
  -- only `m = w μ` meets the closure, and only in the orbit of `μ`
  obtain ⟨n, ⟨hn, hnμ⟩, hxn⟩ : ∃ n, (P.IsDominant n ∧ P.DominanceLE n μ') ∧ x ∈ P.arcOrbit n := by
    rw [hclosure μ' hμ] at hx
    simpa using hx
  have h3 : m - w n ∈ AddSubmonoid.closure P.positiveCoroots := O.lowest n hn m ⟨x, hxn, hxm⟩
  have h4 : w n - w μ' ∈ AddSubmonoid.closure P.positiveCoroots :=
    (O.sub_mem_iff n hn μ' hμ).2 hnμ
  obtain rfl : m = w μ' := by
    refine sub_eq_zero.1 (O.eq_zero _ ?_ ?_)
    · rw [← sub_add_sub_cancel m (w n) (w μ')]
      exact add_mem h3 h4
    · rw [neg_sub]
      exact hm
  obtain rfl : n = μ' := O.injective (sub_eq_zero.1 (O.eq_zero _ h4 (by rwa [neg_sub])))
  exact O.subsingleton n hn ⟨hxn, hxm⟩ ⟨O.point_mem n hn, hmem _⟩

/-- **The closure of `S_y` meets the Schubert variety in the point `t^y`.** -/
theorem semiInfiniteClosure_inter_schubertVariety_subset (hμ : P.IsDominant μ)
    (hy : P.IsDominant (-y)) (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) :
    ρ.semiInfiniteClosure P N y ∩ ρ.schubertVariety P N μ ⊆
      {ρ.loopClosedPoint N (P.loopPoint y)} := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have hS : IsClosed (ρ.semiInfiniteClosure P N y ∩ ρ.schubertVariety P N μ) :=
    (ρ.isClosed_semiInfiniteClosure P N y).inter isClosed_closure
  rw [← closure_inter_closedPoints hS]
  refine closure_minimal ?_ (ρ.isClosed_loopClosedPoint _)
  rintro z ⟨⟨hzy, hzμ⟩, hzc⟩
  obtain ⟨g, ⟨hg, hgy⟩, rfl⟩ :=
    (ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_closure).subset ⟨hzy, hzc⟩
  obtain ⟨g', ⟨hg', hgμ⟩, he⟩ :=
    (ρ.closure_levelPoints_inter_closedPoints_eq hG P (isClosed_closure (s := P.arcOrbit μ))).subset
      ⟨ρ.schubertVariety_subset_closure_levelPoints P μ hzμ, hzc⟩
  rw [(ρ.loopClosedPoint_eq_iff_class hG P hg' hg).1 he] at hgμ
  rw [P.closure_semiInfiniteOrbit_eq hG] at hgy
  obtain ⟨m, hm, hgm⟩ := Set.mem_iUnion₂.1 hgy
  have hcl := (lowest_translation hG P hμ hy hyμ).2 m hm _ hgm hgμ
  exact (ρ.loopClosedPoint_eq_iff_class hG P hg (ρ.isBounded_of_class_eq hG P hcl hg)).2 hcl

/-- **Classes of the lowest weight are detected near `t^y`.** A class of degree `⟨2ρ, y⟩` of
`IC_μ` not zero on the closure of `S_y` has on the part of dimension `n` at `t^y` a non-zero restriction to every open
neighbourhood `W` of `t^y`; its degree there is `n + ⟨2ρ, y⟩ = n - ⟨2ρ, μ⟩`. -/
theorem exists_restriction_ne_zero_of_closure
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hμ : P.IsDominant μ) (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) (hA : ρ.IsIntersectionCohomology P N μ A)
    {v : (pointPushforward (ρ.latticeAmbient N k) (y P.twoRho)).obj A}
    (hv : ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N y)
      (y P.twoRho)).app A).hom v ≠ 0) {W : (ρ.latticeAmbient N k).left.Opens}
    (hW : ρ.loopClosedPoint N (P.loopPoint y) ∈ W) {n : ℕ}
    (hn : ρ.loopClosedPoint N (P.loopPoint y) ∈ dimensionLocus (ρ.latticeAmbient N k) n) :
    ∃ m : { m : ℕ // (m : ℤ) = (n : ℤ) + y P.twoRho },
      (Ext.mk₀ (sectionsSupportedInOfLE (structureModule (ρ.latticeAmbient N k))
        (inf_le_left : dimensionLocus (ρ.latticeAmbient N k) n ⊓ W ≤
          dimensionLocus (ρ.latticeAmbient N k) n))).comp (v n m) (zero_add m.1) ≠ 0 := by
  classical
  have hC : IsClosed (ρ.schubertVariety P N μ) := isClosed_closure
  have hMC : IsZeroOn A ⟨(ρ.schubertVariety P N μ)ᶜ, hC.isOpen_compl⟩ := fun V hV =>
    hA.2.2.1 V (hV.trans (fun x hx h => hx (ρ.closure_schubertCell hG P hμ ▸ h)))
  have hZ : IsClosed (ρ.semiInfiniteClosure P N y) := ρ.isClosed_semiInfiniteClosure P N y
  -- some component of the restriction to the closure of `S_y` is non-zero
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, SupportDual.ofExt (k := k)
      (structureModuleOfDim (ρ.latticeAmbient N k) n') A hZ n' (y P.twoRho) (v n') ≠ 0 := by
    by_contra! h
    exact hv (funext fun n' => Subtype.ext (h n'))
  obtain ⟨l, i, hli, ψ, hψ⟩ : ∃ (l : { l : ℕ // (l : ℤ) = (n' : ℤ) + y P.twoRho }) (i : ℕ)
      (hli : l.1 + i = 2 * n') (ψ : Ext ((extendByZero hZ.isLocallyClosed).obj A)
        (structureModuleOfDim (ρ.latticeAmbient N k) n') i),
      (v n' l).comp ((Ext.mk₀ (restrictToClosed A hZ)).comp ψ (zero_add i)) hli ≠ 0 := by
    by_contra! h
    exact hn' (ofExt_eq_zero_of_forall hZ _ h)
  let z := (v n' l).comp (Ext.mk₀ (restrictToClosed A hZ)) (add_zero l.1)
  have hz : z ≠ 0 := fun h0 => hψ <| by
    rw [← Ext.comp_assoc_of_second_deg_zero, show (v n' l).comp (Ext.mk₀ (restrictToClosed A hZ))
      (add_zero l.1) = 0 from h0, Ext.zero_comp]
  -- `z` is seen on `W` in the part of dimension `n`
  let U := W ⊓ dimensionLocus (ρ.latticeAmbient N k) n
  let O := structureModule (ρ.latticeAmbient N k)
  let f := sectionsSupportedInOfLE O
    (inf_le_left : dimensionLocus (ρ.latticeAmbient N k) n' ⊓ U ≤
      dimensionLocus (ρ.latticeAmbient N k) n')
  have hS := semiInfiniteClosure_inter_schubertVariety_subset hG P ρ (N := N) hμ hy hyμ
  have hfz : (Ext.mk₀ f).comp z (zero_add l.1) ≠ 0 := fun h0 => hz <| by
    refine eq_zero_of_comp_eq_zero_of_stalks (U := U) (V := ⟨_, (hZ.inter hC).isOpen_compl⟩)
      (fun x => (em (x ∈ ρ.semiInfiniteClosure P N y ∩ ρ.schubertVariety P N μ)).imp
        (fun h => show x ∈ U by rw [Set.mem_singleton_iff.1 (hS h)]; exact ⟨hW, hn⟩) id) f (fun x hx => ?_)
      (fun x hx => ?_) z h0
    · by_cases hxn : x ∈ dimensionLocus (ρ.latticeAmbient N k) n'
      · have := isIso_stalkAb_sectionsSupportedInι O hxn
        have := isIso_stalkAb_sectionsSupportedInι O
          (show x ∈ dimensionLocus (ρ.latticeAmbient N k) n' ⊓ U from ⟨hxn, hx⟩)
        have : IsIso ((stalkAb _ x).map f ≫
            (stalkAb _ x).map (sectionsSupportedInι O (dimensionLocus (ρ.latticeAmbient N k) n'))) := by
          rw [← Functor.map_comp, sectionsSupportedInOfLE_ι]
          infer_instance
        have := IsIso.of_isIso_comp_right ((stalkAb _ x).map f)
          ((stalkAb _ x).map (sectionsSupportedInι O (dimensionLocus (ρ.latticeAmbient N k) n')))
        infer_instance
      · exact ⟨fun _ _ _ => (isZero_stalkAb_sectionsSupportedIn O hxn).eq_of_src _ _⟩
    · by_cases hxZ : x ∈ ρ.semiInfiniteClosure P N y
      · exact (Semipurity.isZero_stalkAb_of_isZeroOn hMC
          (show x ∈ (ρ.schubertVariety P N μ)ᶜ from fun h => hx ⟨hxZ, h⟩)).of_iso
            (stalkExtendByZeroIso hZ.isLocallyClosed A hxZ)
      · exact isZero_stalkAb_extendByZero hZ.isLocallyClosed A hxZ
  obtain rfl : n' = n := by
    by_contra hne
    refine hfz ?_
    have h0 : f = 0 := (isZero_sectionsSupportedIn O
      (eq_bot_iff.2 fun x (hx : x ∈ dimensionLocus (ρ.latticeAmbient N k) n' ∧ x ∈ U) =>
        absurd (dimensionLocus_unique hx.1 hx.2.2) hne)).eq_of_src _ _
    rw [h0, Ext.mk₀_zero, Ext.zero_comp]
  refine ⟨l, fun h0 => hfz ?_⟩
  have hle : dimensionLocus (ρ.latticeAmbient N k) n' ⊓ U ≤
      dimensionLocus (ρ.latticeAmbient N k) n' ⊓ W := inf_le_inf_left _ inf_le_left
  have hf : f = sectionsSupportedInOfLE O hle ≫ sectionsSupportedInOfLE O inf_le_left := by
    rw [← cancel_mono (sectionsSupportedInι O (dimensionLocus (ρ.latticeAmbient N k) n')),
      Category.assoc, sectionsSupportedInOfLE_ι, sectionsSupportedInOfLE_ι,
      sectionsSupportedInOfLE_ι]
  rw [hf, ← Ext.mk₀_comp_mk₀_assoc, ← Ext.comp_assoc_of_third_deg_zero, h0, Ext.zero_comp,
    Ext.comp_zero]

end LanglandsSatake

end
