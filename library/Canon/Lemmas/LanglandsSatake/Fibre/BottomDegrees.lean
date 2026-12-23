import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.LanglandsSatake.Fibre.BottomClasses
import Canon.Lemmas.LanglandsSatake.Fibre.ClassDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.LevelGrading
import Canon.Lemmas.LanglandsSatake.Fibre.PointCorepresentability

/-!
# The degrees of the bottom classes

A class of degree `e` of the pushforward to the point lives, in `Ext` degree `n`, on the part of
dimension `n - e`: it is fixed by the component of degree `e`.  An isomorphism carries these parts
to each other, so the classes on the bottom windows of cohomology of degree `e` have degree `e`.

## Main results

* `LanglandsSatake.classesEquiv_mem_degreeClasses`: at a level.
* `LanglandsSatake.bottomClasses_mem_degreeClasses`: on the bottom windows.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.StableSystemCat
  TopologicalSpace AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

/-- A value in one piece of an independent family is that of an element of the same piece. -/
theorem exists_mem_of_map_mem {R V W ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (p : ι → Submodule R V) {q : ι → Submodule R W}
    (hp : ⨆ i, p i = ⊤) (hq : iSupIndep q) (hf : ∀ i, ∀ z ∈ p i, f z ∈ q i) {e : ι} {y : V}
    (hy : f y ∈ q e) : ∃ a ∈ p e, f a = f y := by
  obtain ⟨a, ha, c, hc, rfl⟩ : ∃ a ∈ p e, ∃ c ∈ ⨆ (i) (_ : i ≠ e), p i, a + c = y :=
    Submodule.mem_sup.1 (by rw [← iSup_split_single p e, hp]; exact Submodule.mem_top)
  have hc' : f c ∈ ⨆ (i) (_ : i ≠ e), q i :=
    (iSup₂_le (a := (⨆ (i) (_ : i ≠ e), q i).comap f) fun i hi z hz =>
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (hf i z hz))) hc
  refine ⟨a, ha, ?_⟩
  rw [map_add, Submodule.disjoint_def.1 (hq e) (f c)
    (by simpa [map_add] using sub_mem hy (hf e a ha)) hc', add_zero]

section Clopen

variable {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) {W : Opens T}

/-- The projection of a clopen part is the identity on the sections supported in it. -/
theorem clopenProjection_app_sectionsSupportedIn (hW : IsClosed (W : Set T))
    (M : SheafOfModules.{u} R) :
    (clopenProjection R hW).app (sectionsSupportedIn M W) = 𝟙 _ := by
  let ι := extendFromClopenSection R hW M
  let r := (extendFromOpenUnit W R).app M
  have hρι : ι ≫ r = 𝟙 _ := extendFromClopenSection_unit R hW M
  have : IsSplitMono ι := IsSplitMono.mk' ⟨r, hρι⟩
  have hπ : (clopenProjection R hW).app ((extendFromOpen W R).obj M) = 𝟙 _ := by
    rw [← cancel_mono ι]
    refine Eq.trans ((clopenProjection R hW).naturality ι).symm ?_
    change ι ≫ r ≫ ι = _
    rw [← Category.assoc, hρι]
    rfl
  let θ := extendFromOpenSupportedIso hW M
  refine (cancel_epi θ.hom).1 (((clopenProjection R hW).naturality θ.hom).trans ?_)
  rw [hπ]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Clopen

section Level

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [QuasiCompact X.hom]

omit [CharZero k] [QuasiCompact X.hom] in
/-- The projection of a part of one dimension is the identity on the functions of that part. -/
theorem clopenProjection_app_structureModuleOfDim (n : ℕ) :
    (clopenProjection (differentialOperatorSheaf X) (isClosed_dimensionLocus' X n)).app
      (structureModuleOfDim X n) = 𝟙 _ :=
  clopenProjection_app_sectionsSupportedIn _ (isClosed_dimensionLocus' X n) (structureModule X)

variable (M : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] [QuasiCompact X.hom] in
/-- A class out of the functions of the part of dimension `n`, in the degree `n + e`, is of degree
`e` as a class out of all functions. -/
theorem retraction_comp_mem_degreeClasses {n p : ℕ} {e : ℤ} (hp : (n : ℤ) + e = p)
    (z : Ext (structureModuleOfDim X n) M p) :
    ((Ext.mk₀ (structureModuleRetraction X n)).comp z (zero_add p)).comp
        (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
          (isClosed_degreeLocus e p)).app M)) (add_zero p) =
      (Ext.mk₀ (structureModuleRetraction X n)).comp z (zero_add p) := by
  have hD : z.comp (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
      (isClosed_dimensionLocus' X n)).app M)) (add_zero p) = z := by
    rw [← mk₀_clopenProjection_comp (isClosed_dimensionLocus' X n) z,
      clopenProjection_app_structureModuleOfDim]
    exact Ext.mk₀_id_comp z
  rw [Ext.comp_assoc_of_third_deg_zero]
  refine congrArg (fun t => (Ext.mk₀ (structureModuleRetraction X n)).comp t (zero_add p)) ?_
  conv_lhs => rw [← hD]
  rw [comp_clopenProjection_comp, clopenProjection_congr (W' := dimensionLocus X n)
    (inf_eq_left.2 fun x hx => (mem_degreeLocus_iff hx).2 hp) _ (isClosed_dimensionLocus' X n)]
  exact hD

omit [CharZero k] [QuasiCompact X.hom] in
/-- The components of a family supported in one degree. -/
theorem lof_mem_degreeClasses {p : ℕ} {e : ℤ} {c : Ext (structureModule X) M p}
    (hc : c.comp (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
      (isClosed_degreeLocus e p)).app M)) (add_zero p) = c) :
    (fun q => DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) q
      (DirectSum.lof k ℕ (fun p => Ext (structureModule X) M p) p c)) ∈
        degreeClasses e (structureModule X) M := by
  refine mem_degreeClasses_iff.2 (funext fun q => ?_)
  rw [degreeProjection_apply]
  by_cases hq : p = q
  · subst hq
    rw [DirectSum.component.lof_self]
    exact hc
  · rw [DirectSum.component.of, dif_neg hq, Ext.zero_comp]

/-- An element of degree `e` and one dimension has degree `e`. -/
theorem classesEquiv_ofPart_mem_degreeClasses (n : ℕ) (e : ℤ)
    (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    (LinearMap.pi (fun q => DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) q) ∘ₗ
      (classesEquiv X M).toLinearMap) (ofPart X M n e x) ∈
        degreeClasses e (structureModule X) M := by
  rcases lt_or_ge ((n : ℤ) + e) 0 with hlt | hle
  · rw [show x = 0 from funext fun q => absurd q.2 (by omega), map_zero, map_zero]
    exact zero_mem _
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hle
    let π : (⨁ p, Ext (structureModule X) M p) →ₗ[k] ∀ q, Ext (structureModule X) M q :=
      LinearMap.pi fun q => DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) q
    have h : π (classesEquiv X M (ofPart X M n e x)) = π (DirectSum.lof k ℕ
        (fun p => Ext (structureModule X) M p) p ((Ext.mk₀ (structureModuleRetraction X n)).comp
          (x ⟨p, hp.symm⟩) (zero_add p))) :=
      congrArg π (classesEquiv_ofPart X M hp.symm x)
    change π (classesEquiv X M (ofPart X M n e x)) ∈ _
    refine (congrArg (fun t => t ∈ degreeClasses e (structureModule X) M) h).mpr ?_
    exact lof_mem_degreeClasses X M (retraction_comp_mem_degreeClasses X M hp _)

/-- **The classes of degree `e` of a level have degree `e`.** -/
theorem classesEquiv_mem_degreeClasses {e : ℤ} {z : (totalPointPushforward X).obj M}
    (hz : z ∈ (totalPointPushforwardGrading X).part M e) :
    (fun n => DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) n
        (classesEquiv X M z)) ∈ degreeClasses e (structureModule X) M := by
  obtain ⟨(w : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)), hw⟩ := hz
  let L : (totalPointPushforward X).obj M →ₗ[k] ∀ n, Ext (structureModule X) M n :=
    LinearMap.pi (fun q => DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) q) ∘ₗ
      (classesEquiv X M).toLinearMap
  have hz : z = DirectSum.lof k ℤ
      (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e w := hw.symm
  change L z ∈ degreeClasses e _ M
  rw [hz, ← sum_ofPart X M e w, map_sum]
  exact Submodule.sum_mem _ fun n _ => classesEquiv_ofPart_mem_degreeClasses X M n e (w n)

end Level

section Transport

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] (g : X ⟶ Y) [IsIso g] [PreservesFiniteLimits (modulePullback g)]
  [PreservesFiniteColimits (modulePullback g)]
  {A M : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- Inverse image along an isomorphism keeps degrees. -/
theorem gradedMap_modulePullback_mem_degreeClasses {e : ℤ} {x : ∀ n, Ext A M n}
    (hx : x ∈ degreeClasses e A M) :
    gradedMap (modulePullback g) x ∈
      degreeClasses e ((modulePullback g).obj A) ((modulePullback g).obj M) := by
  refine mem_degreeClasses_iff.2 (funext fun n => ?_)
  have hW : IsClosed ((g.left ⁻¹ᵁ degreeLocus Y e n : X.left.Opens) : Set X.left) :=
    (isClosed_degreeLocus e n).preimage g.left.continuous
  have key : g.left ⁻¹ᵁ degreeLocus Y e n = degreeLocus X e n := by
    ext x
    obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := Y) (g.left x)
    exact (show x ∈ g.left ⁻¹ᵁ degreeLocus Y e n ↔ (m : ℤ) + e = n from
      mem_degreeLocus_iff hm).trans (mem_degreeLocus_iff (mem_dimensionLocus_of_isIso g hm)).symm
  have h := congrArg (fun t => t.mapExactFunctor (modulePullback g))
    (congrFun (mem_degreeClasses_iff.1 hx) n)
  dsimp only [degreeProjection_apply] at h
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    sheafTensorOnSheaves_map_clopenProjection (transferBimodule g) (isClosed_degreeLocus e n) hW,
    clopenProjection_congr key hW (isClosed_degreeLocus e n)] at h
  exact h

end Transport

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {b : ℕ}
  {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))

omit [IsAlgClosed k] in
/-- The classes on a bottom window of a class of degree `e` have degree `e`. -/
theorem windowClasses_mem_degreeClasses
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (hM : supportedModules ρ b M) {e : ℤ}
    {z : (totalPointPushforward (ρ.latticeAmbient b k)).obj M}
    (hz : z ∈ (totalPointPushforwardGrading (ρ.latticeAmbient b k)).part M e) :
    windowClasses ρ θ κ M hM z ∈ degreeClasses e Z ((graphLift ρ 0 b).obj M) := by
  have := (exact_modulePullback_graphLattice_zero ρ b).1
  have := (exact_modulePullback_graphLattice_zero ρ b).2.1
  have := (exact_modulePullback_graphLattice_zero ρ b).2.2
  have := isIso_graphLattice_zero ρ b
  have h : windowClasses ρ θ κ M hM z = gradedPre κ (gradedPost (gradedMap
      (modulePullback (graphLattice ρ 0 b)) fun n => DirectSum.component k ℕ
        (fun p => Ext (structureModule (ρ.latticeAmbient b k)) M p) n
          (classesEquiv (ρ.latticeAmbient b k) M z)) ((θ b).hom.app ⟨M, hM⟩)) := rfl
  have hx := mem_degreeClasses_iff.1 (gradedMap_modulePullback_mem_degreeClasses
    (graphLattice ρ 0 b) (classesEquiv_mem_degreeClasses _ M hz))
  rw [mem_degreeClasses_iff, h, degreeProjection_gradedPre]
  exact congrArg (gradedPre κ) ((degreeProjection_gradedPost (e := e) _ _).trans
    (congrArg (gradedPost · ((θ b).hom.app ⟨M, hM⟩)) hx))

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

set_option maxHeartbeats 800000 in
-- the two types of germs are compared by unfolding
/-- **The bottom classes of cohomology of degree `e` have degree `e`.** -/
theorem bottomClasses_mem_degreeClasses (A : ρ.SatakeCategory P) {e : ℤ}
    {x : (ρ.cohomology P γ).obj A} (hx : x ∈ (ρ.cohomologyGrading P γ).part A e) :
    bottomClasses ρ θ κ γ hγ A x ∈
      degreeClasses e Z ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b)) := by
  by_cases h : StableSystem.start A.obj ≤ b ∧ supportedModules ρ b (StableSystem.obj A.obj b)
  swap
  · rw [bottomClasses, dif_neg h]
    exact zero_mem _
  obtain ⟨y, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A h.1).2 x
  obtain ⟨a, ha, hay⟩ := exists_mem_of_map_mem (cohomologyLevel γ A h.1)
    ((totalPointPushforwardGrading (ρ.latticeAmbient b k)).part
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) b))
    ((totalPointPushforwardGrading (ρ.latticeAmbient b k)).iSup_eq_top _)
    ((ρ.cohomologyGrading P γ).independent A)
    (fun i z hz => cohomologyLevel_mem_cohomologyGrading ρ γ A h.1 i hz) hx
  have hb := bottomClasses_cohomologyLevel ρ θ κ γ hγ A h.1 h.2 a
  have hw := windowClasses_mem_degreeClasses ρ θ κ (StableSystem.obj A.obj b) h.2 ha
  refine (congrArg (fun t => bottomClasses ρ θ κ γ hγ A t ∈
    degreeClasses e Z ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b))) hay).mp ?_
  exact (congrArg (fun t => t ∈
    degreeClasses e Z ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b))) hb).mpr hw

end LanglandsSatake

end
