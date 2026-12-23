/-
Cohomology of the odd cochains of a double cover over contractible open sets.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddSections

/-!
# Odd cochains over contractible open sets

Over a contractible open set a double cover with a section has odd cohomology in degree zero only,
and there the cocycles are the locally constant functions which change their sign under the exchange
of the sheets.

## Main results

* `FurtherTheory.LagrangianFloer.quasiIso_of_cycles`: quasi-isomorphisms from one module.
* `FurtherTheory.LagrangianFloer.isZero_homology_oddCochainPresheaf`: positive degrees.
* `FurtherTheory.LagrangianFloer.isLocallyConstant_of_d_eq_zero`: cocycles of degree zero.
-/

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial Topology

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology FarTopology.SkeinFloer

variable {k : Type} [Field k]

/-- A map from a complex in degree zero is a quasi-isomorphism if it identifies its module with the
cycles and the target is exact in the other degrees. -/
theorem quasiIso_of_cycles {K D : CochainComplex (ModuleCat.{0} k) ℤ} (f : K ⟶ D)
    (hK : ∀ i ≠ 0, IsZero (K.X i)) (hD : ∀ i < 0, IsZero (D.X i))
    (h₀ : Function.Injective (f.f 0)) (h₁ : ∀ w, D.d 0 1 w = 0 → ∃ z, f.f 0 z = w)
    (h₂ : ∀ n : ℕ, IsZero (D.homology ((n + 1 : ℕ) : ℤ))) : QuasiIso f := by
  refine ⟨fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_forall_cycle]
    refine ⟨fun w hw => ?_, fun z y _ hy => ⟨0, (map_zero _).trans ?_⟩⟩
    · obtain ⟨z, rfl⟩ := h₁ w hw
      refine ⟨z, 0, ?_, (map_zero _).trans (sub_self _).symm⟩
      exact (ModuleCat.subsingleton_of_isZero (hK 1 one_ne_zero)).elim _ _
    · have hy0 : y = 0 := (ModuleCat.subsingleton_of_isZero (hD (-1) (by simp))).elim _ _
      refine h₀ ((map_zero _).trans ?_)
      exact (map_zero _).symm.trans ((congrArg _ hy0).symm.trans hy)
  · have hz : IsZero (K.homology i) := ShortComplex.isZero_homology_of_isZero_X₂ _ (hK i hi)
    have hz' : IsZero (D.homology i) := by
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact ShortComplex.isZero_homology_of_isZero_X₂ _ (hD i hi)
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n + 1 : ℕ) := ⟨(i - 1).toNat, by omega⟩
        exact h₂ n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ⟨0, hz.eq_of_src _ _, hz'.eq_of_src _ _⟩

/-- The point of a simplex of dimension zero. -/
theorem toMap_vertexAt {X : Type} [TopologicalSpace X] (x : X) (t : stdSimplex ℝ (Fin (0 + 1))) :
    SingularSimplex.toMap (SingularSimplex.vertexAt x) t = x := by
  rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
  rfl

variable {Y : TopCat.{0}} [T2Space Y] {r : Over Y} {σ : r ⟶ r} (h : IsCover r σ) (V : Opens Y)
  (s : TopCat.of V ⟶ spaceOver r V) (hs : ∀ v, r.hom (s v).1 = v.1)
include h hs

/-- The odd cochains over a contractible open set over which the cover has a section have no
cohomology in positive degrees. -/
theorem isZero_homology_oddCochainPresheaf [ContractibleSpace V] (n : ℕ) :
    IsZero ((((valueAt k V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (oddCochainPresheaf k r σ)).homology ((n + 1 : ℕ) : ℤ)) := by
  have hι : IsOddPartInclusion (mapOver σ V)
    (((valueAt k V).mapHomologicalComplex (ComplexShape.up ℤ)).map (oddCochainPresheafι k r σ)) :=
      fun i => oddCochainPresheafι_app i V
  have := subsingleton_singularCohomology_of_contractibleSpace k V k (n := n + 1) (by omega)
  have := (sheetEquiv (isSheet_of_section h s hs) hι (n + 1)).symm.injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- **An odd cocycle of degree zero** over a connected open set over which the cover has a section
is a locally constant function which changes its sign under the exchange of the sheets. -/
theorem isLocallyConstant_of_d_eq_zero [PathConnectedSpace V]
    (w : ((oddCochainPresheaf k r σ).X 0).obj (op V))
    (hw : ((oddCochainPresheaf k r σ).d 0 1).app (op V) w = 0) :
    (∀ e, cochainOf (n := 0) V w (SingularSimplex.vertexAt (X := spaceOver r V) (mapOver σ V e)) =
      -cochainOf (n := 0) V w (SingularSimplex.vertexAt (X := spaceOver r V) e)) ∧
    IsLocallyConstant fun e : spaceOver r V =>
      cochainOf (n := 0) V w (SingularSimplex.vertexAt (X := spaceOver r V) e) := by
  let c : singularCochain (spaceOver r V) k 0 := cochainOf (n := 0) V w
  have hc : c ∈ singularCocyclesB k (spaceOver r V) k 0 := by
    refine mem_singularCocycles_iff.2 ((cochainFunctorXEquiv_d k 0 _).symm.trans ?_)
    refine (congrArg (cochainFunctorXEquiv k (spaceOver r V) 1) ?_).trans (map_zero _)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((oddCochainPresheafι k r σ).comm 0 1) (op V)) w).trans ?_
    exact (congrArg _ hw).trans (map_zero (((oddCochainPresheafι k r σ).f 1).app (op V)).hom)
  let φ : spaceOver r V → k := fun e => c (SingularSimplex.vertexAt (X := spaceOver r V) e)
  have hφσ : ∀ e, φ (mapOver σ V e) = -φ e := fun e => by
    refine Eq.trans (congrArg c (simplex_ext fun t => ?_)) (congrFun
      (mem_range_cochainOf_iff.1 ⟨w, rfl⟩) (SingularSimplex.vertexAt (X := spaceOver r V) e))
    refine (toMap_vertexAt _ t).trans (Eq.trans ?_ (DFunLike.congr_fun
      (toMap_singularSimplexMap 0 (mapOver σ V).hom _) t).symm)
    exact congrArg (mapOver σ V) (toMap_vertexAt (X := spaceOver r V) e t).symm
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  have hφs : ∀ v, φ (s v) = φ (s v₀) := fun v =>
    mem_singularCocycles_zero_iff.1 hc _ _ ((PathConnectedSpace.joined v v₀).map s.hom.continuous)
  refine ⟨hφσ, (IsLocallyConstant.iff_eventually_eq φ).2 fun e => ?_⟩
  have hp := h.isDoubleCovering.1.isLocalHomeomorph.isLocallyInjective
  let g : spaceOver r V → r.left := fun e => (s (projOver r V e)).1
  have hg : Continuous g := by fun_prop
  rcases (isSheet_of_section h s hs).cover e with he | he
  · have ho := hp.isOpen_eqLocus hg continuous_subtype_val (funext fun e => hs _)
    have hφ : ∀ e, g e = e.1 → φ e = φ (s v₀) := fun e he =>
      (congrArg φ (Subtype.ext he.symm)).trans (hφs (projOver r V e))
    have he : g e = e.1 := (congrArg Subtype.val he).symm
    exact Filter.mem_of_superset (ho.mem_nhds he) fun e' he' => (hφ e' he').trans (hφ e he).symm
  · have ho := hp.isOpen_eqLocus (σ.left.hom.continuous.comp hg) continuous_subtype_val
      (funext fun e => (IsCover.hom_apply _).trans (hs _))
    have hφ : ∀ e, σ.left (g e) = e.1 → φ e = -φ (s v₀) := fun e he =>
      (congrArg φ (Subtype.ext he.symm)).trans
        ((hφσ (s (projOver r V e))).trans (congrArg _ (hφs (projOver r V e))))
    have he : σ.left (g e) = e.1 := (congrArg Subtype.val he).symm
    exact Filter.mem_of_superset (ho.mem_nhds he) fun e' he' => (hφ e' he').trans (hφ e he).symm

omit hs s V in
/-- **Resolutions by odd cochains.**  On a locally contractible space a map from a presheaf to the
odd cochains which identifies it with the cocycles of degree zero over connected open sets is a
quasi-isomorphism after sheafification. -/
theorem quasiIso_sheafify_of_cocycles {P : Y.Presheaf (ModuleCat.{0} k)}
    (f : (CochainComplex.singleFunctor _ 0).obj P ⟶ oddCochainPresheaf k r σ)
    (hY : ∀ (x : Y) (V : Opens Y), x ∈ V → ∃ W : Opens Y, W ≤ V ∧ x ∈ W ∧ ContractibleSpace W)
    (hi : ∀ V : Opens Y, Function.Injective ((f.f 0).app (op V)))
    (hs : ∀ (V : Opens Y) (w : ((oddCochainPresheaf k r σ).X 0).obj (op V)),
      (∀ e, cochainOf (n := 0) V w (SingularSimplex.vertexAt (X := spaceOver r V) (mapOver σ V e)) =
        -cochainOf (n := 0) V w (SingularSimplex.vertexAt (X := spaceOver r V) e)) →
      (IsLocallyConstant fun e : spaceOver r V =>
        cochainOf (n := 0) V w (SingularSimplex.vertexAt (X := spaceOver r V) e)) →
      ∃ z, (f.f 0).app (op V) z = w) :
    QuasiIso (((sheafify k Y).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  refine quasiIso_sheafify_map f fun x V hx => ?_
  obtain ⟨W₀, hW₀, hxW₀, s, hs₀⟩ := exists_sheet (𝟙 Y) h h (𝟙 r) rfl x V hx
  obtain ⟨W, hW, hxW, hWc⟩ := hY x W₀ hxW₀
  have hmem : ∀ v : W, r.hom (s ⟨v.1, hW v.2⟩).1 ∈ W := fun v => (hs₀ _).symm ▸ v.2
  let t : TopCat.of W ⟶ spaceOver r W :=
    TopCat.ofHom ⟨fun v => ⟨(s ⟨v.1, hW v.2⟩).1, hmem v⟩, by fun_prop⟩
  refine ⟨W, hW.trans hW₀, hxW, quasiIso_of_cycles _ (fun i hi => (valueAt k W).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi))
    (fun i hi => (valueAt k W).map_isZero (isZero_oddCochainPresheaf_X k r σ hi)) (hi W)
    (fun w hw => ?_) (isZero_homology_oddCochainPresheaf h W t fun v => hs₀ _)⟩
  obtain ⟨h₁, h₂⟩ := isLocallyConstant_of_d_eq_zero h W t (fun v => hs₀ _) w hw
  exact hs W w h₁ h₂

end FurtherTheory.LagrangianFloer

end
