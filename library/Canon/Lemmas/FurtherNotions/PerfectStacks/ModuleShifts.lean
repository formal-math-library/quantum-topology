import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.DGModule.TruncationCone
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesStable
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts

/-!
# Shifts of modules

The shift of a semifree module by one is its suspension in the infinity-category of modules, being
the quotient of the acyclic cone of the identity.  So the shifts of modules are the shifts of the
infinity-category.

See more: Lurie, *Higher algebra*, Section 7.1.1.

## Main results

* `FurtherNotions.PerfectModules.nonempty_iso_of_quasiIsomorphisms`: quasi-isomorphic modules.
* `FurtherNotions.PerfectModules.isZero_hoObj_moduleObject`: acyclic modules.
* `FurtherNotions.PerfectModules.isShift_shift`: shifts.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat Limits Simplicial
open DerivedGeometry DerivedGeometry.SemifreeModule
open DerivedGeometry.DGModule (quasiIsomorphisms)
open CoherentNerve (strictSquare)
open FurtherTheory.StrictSpans

attribute [local instance 2000] Preorder.smallCategory

namespace FurtherNotions.PerfectModules

variable {k : Type u} [CommRing k]

section Chain

variable {A : DGAlgCat.{u} k} {M N : SemifreeModule A}

/-- The shift of the source is the quotient of a cone by the cells of the target. -/
theorem exists_isCellQuotient_coneIncl (f : M.toDGModule ⟶ N.toDGModule) :
    ∃ q : (cone f).toDGModule ⟶ (M.shift 1).toDGModule,
      IsCellQuotient (L := N) (K := cone f) (P := M.shift 1)
        (mapBasis (M := N) (M' := cone f) Sum.inl (fun _ => rfl) fun _ => rfl) q
        (Sum.inl : N.basis → N.basis ⊕ M.basis) (Sum.inr : M.basis → N.basis ⊕ M.basis) := by
  have hn : IsNullHomotopy f (0 : N.toDGModule ⟶ (M.shift 1).toDGModule)
      fun i => ((M.shift 1).gen i).val := by
    refine ⟨fun i => (M.shift 1).gen_mem i, fun i => ?_⟩
    have h : (M.shift 1).differential i =
        -((M.differential i).mapRange (Twist.twist A) (map_zero _)) := by
      ext j
      simp [shift, shiftDifferential, suspend, Twist.twistPow]
    have h' : Finsupp.linearCombination A.carrier (fun i => ((M.shift 1).gen i).val)
        ((M.differential i).mapRange (Twist.twist A) (map_zero _)) =
          (M.differential i).mapRange (Twist.twist A) (map_zero _) := by
      refine (Finsupp.linearCombination_apply A.carrier _).trans ?_
      refine Eq.trans ?_ (Finsupp.sum_single _)
      exact Finsupp.sum_congr fun j _ => (Finsupp.smul_single _ j _).trans
        (congrArg (Finsupp.single j) (mul_one _))
    exact (congrArg₂ (· + ·) (((M.shift 1).d_gen i).trans h) h').trans (neg_add_cancel _)
  refine ⟨coneLift f 0 _ hn, ?_⟩
  exact
    { injective := Sum.inl_injective
      injective_section := Sum.inr_injective
      range_section := Set.isCompl_range_inl_range_inr.compl_eq.symm
      degree := fun _ => rfl
      degree_section := fun _ => rfl
      map_gen := mapBasis_gen (M := N) (M' := cone f) Sum.inl (fun _ => rfl) fun _ => rfl
      proj_incl := fun l => (cone f).lift_gen _ _ _ (Sum.inl l : N.basis ⊕ M.basis)
      proj_gen := fun p => (cone f).lift_gen _ _ _ (Sum.inr p : N.basis ⊕ M.basis) }

/-- A relabelling of the generators is a quasi-isomorphism. -/
theorem quasiIsomorphisms_mapBasis (σ : M.basis ≃ N.basis) (hdeg : ∀ i, N.degree (σ i) = M.degree i)
    (hδ : ∀ i, N.differential (σ i) = Finsupp.mapDomain σ (M.differential i)) :
    quasiIsomorphisms A (mapBasis σ hdeg hδ) := by
  have h : ∀ y : N.basis →₀ A.carrier, (mapBasis σ hdeg hδ).toLinearMap
      (Finsupp.mapDomain σ.symm y) = y := fun y => by
    rw [mapBasis_apply, ← Finsupp.mapDomain_comp, σ.self_comp_symm, Finsupp.mapDomain_id]
  refine DGModule.quasiIsomorphisms_of_bijective ⟨fun x y hxy => ?_, fun y => ⟨_, h y⟩⟩
    fun n y hy => ⟨_, fun i => ?_, h y⟩
  · exact Finsupp.mapDomain_injective σ.injective ((mapBasis_apply σ hdeg hδ x).symm.trans
      (hxy.trans (mapBasis_apply σ hdeg hδ y)))
  · have := hy (σ i)
    rw [hdeg] at this
    exact (Finsupp.mapDomain_equiv_apply (f := σ.symm) (x := (y : N.basis →₀ A.carrier))
      (a := i)).symm ▸ this

/-- A shift followed by a shift. -/
theorem exists_quasiIsomorphism_shift_shift (M : SemifreeModule A) {a b c : ℤ} (h : a + b = c) :
    ∃ f : ((M.shift a).shift b).toDGModule ⟶ (M.shift c).toDGModule, quasiIsomorphisms A f := by
  subst h
  refine ⟨_, quasiIsomorphisms_mapBasis (M := (M.shift a).shift b) (N := M.shift (a + b))
    (Equiv.refl M.basis) (fun i => (add_assoc _ _ _).symm) fun i => ?_⟩
  refine Eq.trans ?_ Finsupp.mapDomain_id.symm
  ext j
  show ((a + b).negOnePow : ℤ) • Twist.twistPow A (a + b) (M.differential i j) =
    (b.negOnePow : ℤ) • Twist.twistPow A b
      ((a.negOnePow : ℤ) • Twist.twistPow A a (M.differential i j))
  rw [map_zsmul, Twist.twistPow_twistPow, smul_smul, add_comm a b, Int.negOnePow_add, Units.val_mul]

/-- A module is its shift by zero. -/
theorem exists_quasiIsomorphism_shift_zero (M : SemifreeModule A) :
    ∃ f : M.toDGModule ⟶ (M.shift 0).toDGModule, quasiIsomorphisms A f := by
  refine ⟨_, quasiIsomorphisms_mapBasis (M := M) (N := M.shift 0)
    (Equiv.refl M.basis) (fun i => add_zero _) fun i => ?_⟩
  refine Eq.trans ?_ Finsupp.mapDomain_id.symm
  ext j
  show ((0 : ℤ).negOnePow : ℤ) • Twist.twistPow A 0 (M.differential i j) = M.differential i j
  simp [Twist.twistPow]

end Chain

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Quasi-isomorphic modules are equivalent. -/
theorem nonempty_iso_of_quasiIsomorphisms {P Q : SemifreeModule R.1.obj}
    {f : P.toDGModule ⟶ Q.toDGModule} (hf : quasiIsomorphisms R.1.obj f) :
    Nonempty (hoObj (moduleObject R P) ≅ hoObj (moduleObject R Q)) := by
  have := quasicategory_moduleCategory R
  have h := InfinityCat.isInvertibleEdge_of_edge_eq
    (show ((SSet.Edge.mk' _).map (toModuleCategory R)).edge = _ from toModuleCategory_edge f)
    (InfinityCat.IsInvertibleEdge.map (FurtherTheory.SheafColimits.invertsEdge_moduleHom
      (M := (P : (semifreeModules R).Obj)) (N := Q) hf) (toModuleCategory R))
  obtain ⟨I⟩ := h.nonempty_invStruct
  exact ⟨@asIso _ _ _ _ _ (isIso_homMk_of_invStruct I)⟩

/-- An acyclic module is equivalent to one without generators. -/
theorem nonempty_iso_of_homologyVanishes (Z : SemifreeModule R.1.obj) [IsEmpty Z.basis]
    {M : SemifreeModule R.1.obj} (hM : ∀ n, M.toDGModule.HomologyVanishes n) :
    Nonempty (hoObj (moduleObject R Z) ≅ hoObj (moduleObject R M)) :=
  nonempty_iso_of_quasiIsomorphisms (f := 0) fun n =>
    ⟨fun y hy => ⟨0, zero_mem _, by
      rw [map_zero, zero_sub]
      exact neg_mem (hM n hy)⟩, fun x _ _ => by
      obtain rfl : x = 0 := Finsupp.ext fun i => isEmptyElim (α := Z.basis) i
      exact zero_mem _⟩

/-- An acyclic module is a zero object of the homotopy category. -/
theorem isZero_hoObj_moduleObject {M : SemifreeModule R.1.obj}
    (hM : ∀ n, M.toDGModule.HomologyVanishes n) : IsZero (hoObj (moduleObject R M)) := by
  obtain ⟨Z₀, hZ₀⟩ := exists_isEmpty_basis R
  let Z : SemifreeModule R.1.obj := Z₀
  have : IsEmpty Z.basis := hZ₀
  obtain ⟨e⟩ := nonempty_iso_of_homologyVanishes Z hM
  refine IsZero.of_iso ⟨fun Y => ?_, fun Y => ?_⟩ e.symm
  · obtain ⟨Q, rfl⟩ := exists_hoObj_moduleObject_eq Y
    refine ⟨⟨⟨moduleClass 0⟩, fun f => ?_⟩⟩
    obtain ⟨g, rfl⟩ := exists_moduleClass_eq f
    exact congrArg moduleClass (Z.hom_ext fun i => isEmptyElim i)
  · obtain ⟨Q, rfl⟩ := exists_hoObj_moduleObject_eq Y
    refine ⟨⟨⟨moduleClass 0⟩, fun f => ?_⟩⟩
    obtain ⟨g, rfl⟩ := exists_moduleClass_eq f
    exact congrArg moduleClass (Q.hom_ext fun _ => Finsupp.ext fun i : Z.basis => isEmptyElim i)

variable [Algebra ℚ k]

/-- **The shift by one is the suspension.** -/
theorem isSuspension_shift (M : SemifreeModule R.1.obj) :
    InfinityCat.IsSuspension (moduleCategory R) (moduleObject R M)
      (moduleObject R (M.shift 1)) := by
  have hst := isStableCategory_moduleCategory R
  have := hst.quasicategory
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨Z, hZ⟩ := exists_isEmpty_basis R
  obtain ⟨q, hq⟩ := exists_isCellQuotient_coneIncl (𝟙 M.toDGModule)
  let L : (semifreeModules R).Obj := M
  let K : (semifreeModules R).Obj := cone (𝟙 M.toDGModule)
  let P : (semifreeModules R).Obj := M.shift 1
  let w := strictSquare (nullSquare (L := L) (K := K) (P := P) Z hq.incl_comp_proj) ≫
    (moduleNerveIso R).hom
  have hv : ∀ (a b : Fin 2) (N : SemifreeModule R.1.obj), (nullSquare (L := L) (K := K) (P := P) Z
      hq.incl_comp_proj).obj (a, b) = N → w.app _ (unitSquareVertex a b) = moduleObject R N := by
    rintro a b N rfl
    exact (congrArg ((toModuleCategory R).app (op ⦋0⦌)) (CoherentNerve.eq_vertexOf_obj _)).trans
      (toModuleCategory_vertexOf _)
  have h₀ : IsZeroVertex (moduleCategory R) (w.app _ (unitSquareVertex 0 1)) :=
    isZeroVertex_app_iso (moduleNerveIso R) (isZeroVertex_of_isEmpty Z _ rfl)
  have hw := isSuspension_of_square w h₀
    (by
      rw [hv 1 0 _ rfl]
      rw [hv 0 1 _ rfl] at h₀
      have : IsEmpty (basis (Z : SemifreeModule R.1.obj)) := hZ
      obtain ⟨e⟩ := nonempty_iso_of_homologyVanishes (R := R) Z
        fun n => homologyVanishes_cone_of_bijOn (𝟙 M.toDGModule) (quasiIsomorphisms_id _ n).1
          (quasiIsomorphisms_id _ (n - 1)).2
      exact isZeroVertex_of_iso e h₀)
    ((isPushoutSquare_comp_iso_iff _ _).2
      (isPushoutSquare_nullSquare (L := L) (K := K) (P := P) Z hq))
  rwa [hv 0 0 _ rfl, hv 1 1 _ rfl] at hw

/-- **The shifts of modules are those of the infinity-category.** -/
theorem isShift_shift (M : SemifreeModule R.1.obj) (n : ℤ) :
    IsShift (moduleCategory R) n (moduleObject R M) (moduleObject R (M.shift n)) := by
  have hst := isStableCategory_moduleCategory R
  have h₁ : ∀ a b : ℤ, a + 1 = b →
      IsShift (moduleCategory R) 1 (moduleObject R (M.shift a)) (moduleObject R (M.shift b)) :=
    fun a b h => by
      obtain ⟨f, hf⟩ := exists_quasiIsomorphism_shift_shift M h
      obtain ⟨e⟩ := nonempty_iso_of_quasiIsomorphisms hf
      exact ⟨_, isSuspension_shift _, ⟨e⟩⟩
  induction n using Int.induction_on with
  | zero =>
    obtain ⟨f, hf⟩ := exists_quasiIsomorphism_shift_zero M
    exact nonempty_iso_of_quasiIsomorphisms hf
  | succ n ih => exact SatakeTheory.DerivedFoundations.isShift_add hst ih (h₁ _ _ rfl)
  | pred n ih =>
    exact SatakeTheory.DerivedFoundations.isShift_add hst ih ((h₁ _ _ (by ring)).neg hst)

end FurtherNotions.PerfectModules
