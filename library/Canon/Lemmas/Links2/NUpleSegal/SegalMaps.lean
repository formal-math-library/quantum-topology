import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Canon.Lemmas.HigherFusion.Condensation.SourcePushout
import Canon.Lemmas.SSet.Anodyne
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance

/-!
# Segal maps of n-uple simplicial spaces

The levelwise discrete n-uple simplicial space represented by a multi-index corepresents the level
at that multi-index. The Segal map in a direction is the map from the union of the first `a` and
the last `b` edges to the multi-index whose entry in that direction is `a + b`. A diagram of Kan
complexes satisfies the Segal condition exactly when the Segal maps induce weak homotopy
equivalences of its derived mapping spaces.

## Main results

* `Published2.NUpleSegal.kanComplex_of_injectiveFibrations`: injectively fibrant diagrams have Kan
  levels.
* `Published2.NUpleSegal.isSegalSpace_slice_iff`: the Segal condition in one direction.
-/

universe u

open CategoryTheory HigherCat Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace Published2.NUpleSegal

section Levels

variable {D : Type} [SmallCategory D] {Z : D ⥤ SSet.{u}}

/-- The map from the copower of the diagram corepresented by `d` with a simplicial set `K` to `Z`
given by a map from `K` to the value of `Z` at `d`. -/
def ofValue {d : D} {K : SSet.{u}} (t : K ⟶ Z.obj d) :
    (corepresented.{u} d ⋙ discrete) ⊗ (Functor.const D).obj K ⟶ Z where
  app e := discreteDesc fun p => t ≫ Z.map p.down
  naturality e e' f := by
    ext m ⟨p, x⟩
    exact congrArg (fun s => (t ≫ s).app m x) (Z.map_comp p.down f)

/-- A map on the copower of a corepresented diagram is given by its restriction to the identity. -/
theorem lift_const_comp_ofValue {d : D} {K : SSet.{u}} (t : K ⟶ Z.obj d) :
    lift (SSet.const (ULift.up (𝟙 d))) (𝟙 K) ≫ (ofValue t).app d = t := by
  refine (lift_const_discreteDesc (fun p => t ≫ Z.map p.down) (ULift.up (𝟙 d))).trans ?_
  exact (congrArg (t ≫ ·) (Z.map_id d)).trans (Category.comp_id t)

open SSet.modelCategoryQuillen in
/-- An injectively fibrant diagram of simplicial sets has Kan complexes as values. -/
theorem kanComplex_of_injectiveFibrations
    (h : SimplicialPresheaf.injectiveFibrations D (terminal.from Z)) (d : D) :
    SSet.KanComplex (Z.obj d) := by
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  let ι := (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  let j := (corepresented.{u} d ⋙ discrete) ◁ (Functor.const D).map ι
  have hj : (SimplicialPresheaf.injectiveCofibrations D ⊓
      SimplicialPresheaf.injectiveWeakEquivalences D) j := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · refine (NatTrans.mono_iff_mono_app _).2 fun q => (mono_iff_injective _).2 ?_
      intro x y (hx : (x.1, ι.app q x.2) = (y.1, ι.app q y.2))
      exact Prod.ext (Prod.mk.inj hx).1 (Subtype.ext (Prod.mk.inj hx).2)
    · exact (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2
        (((SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).1
          (SSet.KanHomotopy.weakEquivalences_horn_ι i)).tensor_left _)
  have := h _ hj
  have sq : CommSq (ofValue t) j (terminal.from Z) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let s : ∀ K : SSet.{u}, K ⟶ (corepresented.{u} d ⋙ discrete).obj d ⊗ K :=
    fun K => lift (SSet.const (ULift.up (𝟙 d))) (𝟙 K)
  have hs : ι ≫ s _ = s _ ≫ j.app d :=
    SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun x => rfl
  have e : s _ ≫ (j ≫ sq.lift).app d = s _ ≫ (ofValue t).app d :=
    congrArg (fun φ => s _ ≫ NatTrans.app φ d) sq.fac_left
  refine ⟨⟨{ l := s _ ≫ sq.lift.app d
             fac_left := ?_
             fac_right := terminal.hom_ext _ _ }⟩⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sq.lift.app d) hs).trans
    ((Category.assoc _ _ _).trans (e.trans (lift_const_comp_ofValue t))))

end Levels

section SegalMap

variable {n : ℕ}

/-- The levelwise discrete n-uple simplicial space represented by a multi-index. -/
def representable (n : ℕ) : (Fin n → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} n where
  obj k := corepresented.{u} (op k) ⋙ discrete
  map f := Functor.whiskerRight (corepresented.map f.op) discrete
  map_id k := by rw [op_id, corepresented.map_id, Functor.whiskerRight_id']
  map_comp f g := by rw [op_comp, corepresented.map_comp, Functor.whiskerRight_comp]

variable (i : Fin n) (k : Fin n → SimplexCategory) (a b : ℕ)

/-- The source of the Segal map: the representables of the first `a` and of the last `b` edges in
the direction `i`, glued along the representable of their common vertex. -/
noncomputable abbrev segalSource : NUpleSimplicialSpace.{u} n :=
  pushout
    ((representable n).map ((sliceFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a))))
    ((representable n).map ((sliceFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0)))

/-- The Segal map in the direction `i`, the other entries being those of `k`. -/
noncomputable def segalMap :
    segalSource.{u} i k a b ⟶ (representable n).obj ((sliceFunctor i k).obj ⦋a + b⦌) :=
  pushout.desc
    ((representable n).map ((sliceFunctor i k).map
      (SimplexCategory.subinterval (n := a + b) 0 a (by omega))))
    ((representable n).map ((sliceFunctor i k).map
      (SimplexCategory.subinterval (n := a + b) a b le_rfl)))
    (by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun f => (representable n).map ((sliceFunctor i k).map f))
        (const_last_subinterval_eq a b _ _))

/-- The inclusion of a vertex in a direction is a levelwise monomorphism of representables. -/
theorem mono_representable_map_app (θ : ⦋0⦌ ⟶ ⦋a⦌) (d : (Fin n → SimplexCategory)ᵒᵖ) :
    Mono (((representable.{u} n).map ((sliceFunctor i k).map θ)).app d) := by
  have h : θ ≫ SimplexCategory.const ⦋a⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  have e : ((representable.{u} n).map ((sliceFunctor i k).map θ)).app d ≫
      ((representable.{u} n).map
        ((sliceFunctor i k).map (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0))).app d = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, h,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact mono_of_mono_fac e

/-- A diagram of Kan complexes is a Segal space in the direction `i`, at the multi-index `k`,
exactly when the Segal maps in this direction induce weak homotopy equivalences of its derived
mapping spaces. -/
theorem isSegalSpace_slice_iff {X : NUpleSimplicialSpace.{u} n}
    (hX : ∀ d, SSet.KanComplex (X.obj d)) :
    IsSegalSpace (X.slice i k) ↔
      ∀ a b, IsWeakEquivalence (coherentNat.precomp (segalMap i k a b) X) := by
  let u := cobar.unit X
  have hu : ∀ d, IsWeakEquivalence (u.app d) := cobar.isWeakEquivalence_unit_app X
  let R := representable.{u} n
  let S := sliceFunctor i k
  have key : ∀ a b, IsHomotopyPullback
      ((X.slice i k).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op)
      ((X.slice i k).map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op)
      ((X.slice i k).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
      ((X.slice i k).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op) ↔
        IsWeakEquivalence (coherentNat.precomp (segalMap i k a b) X) := by
    intro a b
    have := fun d => mono_representable_map_app.{u} i k a
      (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)) d
    -- the square of derived mapping spaces out of the pushout
    have h₂ := HigherFusion.coherentNat.isHomotopyPullback_precomp (IsPushout.of_hasPushout
      (R.map (S.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a))))
      (R.map (S.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0)))) hX
    let s := segalMap.{u} i k a b
    have hl : coherentNat.precomp s X ≫ coherentNat.precomp (pushout.inl _ _) X =
        (cobar X).map (S.map (SimplexCategory.subinterval (n := a + b) 0 a (by omega))).op := by
      rw [← coherentNat.precomp_comp]
      exact congrArg (fun f => coherentNat.precomp f X) (pushout.inl_desc _ _ _)
    have hr : coherentNat.precomp s X ≫ coherentNat.precomp (pushout.inr _ _) X =
        (cobar X).map (S.map (SimplexCategory.subinterval (n := a + b) a b le_rfl)).op := by
      rw [← coherentNat.precomp_comp]
      exact congrArg (fun f => coherentNat.precomp f X) (pushout.inr_desc _ _ _)
    have w := congrArg (fun f => X.map (S.map f).op)
      (const_last_subinterval_eq a b (by omega) le_rfl)
    have w' := congrArg (fun f => (cobar X).map (S.map f).op)
      (const_last_subinterval_eq a b (by omega) le_rfl)
    simp only [Functor.map_comp, op_comp] at w w'
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (hu _) (hu _) (hu _) (hu _)
      (u.naturality _) (u.naturality _) (u.naturality _) (u.naturality _) w w').trans
        ⟨fun h => ?_, fun h => ?_⟩
    · exact h.isWeakEquivalence_of_map h₂ (isWeakEquivalence_id _) (isWeakEquivalence_id _)
        (isWeakEquivalence_id _) ((Category.comp_id _).trans hl.symm)
        ((Category.comp_id _).trans hr.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (isHomotopyPullback_iff_of_isWeakEquivalence h (isWeakEquivalence_id _)
        (isWeakEquivalence_id _) (isWeakEquivalence_id _) ((Category.comp_id _).trans hl.symm)
        ((Category.comp_id _).trans hr.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) w' h₂.w).2 h₂
  exact ⟨fun h a b => (key a b).1 (h.2 a b),
    fun h => ⟨fun _ => hX _, fun a b => (key a b).2 (h a b)⟩⟩

end SegalMap

end Published2.NUpleSegal
