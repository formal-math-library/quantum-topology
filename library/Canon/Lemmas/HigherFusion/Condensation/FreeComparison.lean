import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherFusion.Condensation.FullSubArrows
import Canon.Lemmas.HigherFusion.Condensation.FullSubComplete
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# Comparison of free models

A map `η : R ⟶ R'` of complete n-fold Segal spaces along which restriction of functors is an
equivalence into every complete n-fold Segal space is an equivalence at every level: a coherent
inverse gives a homotopy inverse at each level. Hence the full subobjects of two free models of
one presentation on corresponding objects have equivalent spaces of functors, so the walking
strings of bimodules do not depend on the choice of free models.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_app_of_precomp`.
* `HigherFusion.Condensation.isWeakEquivalence_fullSubMap`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {D : Type} [SmallCategory D] {F F' G G' : D ⥤ SSet.{u}}

/-- Pairings with points of one path component are homotopic. -/
theorem homotopyClass_lift_const_congr {X Y Z : SSet.{u}} (f : X ⟶ Z) {x y : Y _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    HomotopyClass.mk (lift (SSet.const x) f) = HomotopyClass.mk (lift (SSet.const y) f) := by
  have key : ∀ a b : Y _⦋0⦌, Nonempty (SSet.Edge a b) →
      HomotopyClass.mk (lift (SSet.const a) f) = HomotopyClass.mk (lift (SSet.const b) f) :=
    fun a b hab => by
      obtain ⟨e⟩ := hab
      exact HomotopyClass.mk_eq_of_homotopy
        { h := lift (snd X Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (fst X Δ[1] ≫ f)
          h₀ := by
            rw [comp_lift, SSet.ι₀_snd_assoc, SSet.const_comp, SSet.ι₀_fst_assoc]
            refine congrArg (fun p => lift (SSet.const p) f) ?_
            change Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = a
            rw [← SimplexCategory.δ_one_eq_const]
            exact e.src_eq
          h₁ := by
            rw [comp_lift, SSet.ι₁_snd_assoc, SSet.const_comp, SSet.ι₁_fst_assoc]
            refine congrArg (fun p => lift (SSet.const p) f) ?_
            change Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = b
            rw [← SimplexCategory.δ_zero_eq_const]
            exact e.tgt_eq
          rel := by
            ext _ ⟨⟨_, hx⟩, _⟩ <;> simp at hx }
  exact ((SSet.π₀.mk_eq_mk_iff ..).1 h).rec key (fun _ => rfl) (fun _ _ _ e => e.symm)
    (fun _ _ _ _ _ e e' => e.trans e')

/-- The map at `d` of a coherent transformation. -/
def component (φ : coherentNat F G _⦋0⦌) (d : D) : F.obj d ⟶ G.obj d :=
  lift (𝟙 _) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫ φ.1 0 (ComposableArrows.mk₀ d)

/-- The map at `d` is the evaluation along the identity. -/
theorem component_eq (φ : coherentNat F G _⦋0⦌) (d : D) :
    component φ d = lift (SSet.const φ) (𝟙 _) ≫ coherentNat.evalAlong d (𝟙 (F.obj d)) := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_
  change (φ.1 0 (ComposableArrows.mk₀ d)).app L _ = (φ.1 0 (ComposableArrows.mk₀ d)).app L _
  refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change x = (F.obj d).map (𝟙 L.unop).op x
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  all_goals exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- Transformations in one component have homotopic maps at every object. -/
theorem homotopyClass_component_congr {φ ψ : coherentNat F G _⦋0⦌}
    (h : SSet.π₀.mk φ = SSet.π₀.mk ψ) (d : D) :
    HomotopyClass.mk (component φ d) = HomotopyClass.mk (component ψ d) := by
  rw [component_eq, component_eq]
  exact HomotopyClass.mk_comp_congr_left (homotopyClass_lift_const_congr _ h) _

/-- The map at `d` of a strict transformation. -/
theorem component_ofNatTrans (α : F ⟶ G) (d : D) :
    component (coherentNat.ofNatTrans α) d = α.app d := by
  simp only [component, coherentNat.ofNatTrans, CoherentFamily.ofNatTrans]
  erw [lift_fst_assoc]
  change 𝟙 (F.obj d) ≫ F.map (𝟙 d) ≫ α.app d = α.app d
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

/-- The map at `d` of a restricted transformation. -/
theorem component_precomp (η : F' ⟶ F) (φ : coherentNat F G _⦋0⦌) (d : D) :
    component ((coherentNat.precomp η G).app (op ⦋0⦌) φ) d = η.app d ≫ component φ d := by
  ext L x
  rfl

/-- The map at `d` of a transformation followed by a map of targets. -/
theorem component_postcomp (β : G ⟶ G') (φ : coherentNat F G _⦋0⦌) (d : D) :
    component ((coherentNat.postcomp F β).app (op ⦋0⦌) φ) d = component φ d ≫ β.app d := by
  ext L x
  rfl

variable {n : ℕ} {R R' : NUpleSimplicialSpace.{u} n}

/-- A map along which functors into every complete n-fold Segal space restrict by equivalences,
between such spaces, is an equivalence at every level. -/
theorem isWeakEquivalence_app_of_precomp (η : R ⟶ R') (hR : IsCompleteNFoldSegal R)
    (hR' : IsCompleteNFoldSegal R')
    (h : ∀ C : NUpleSimplicialSpace.{u} n, IsCompleteNFoldSegal C →
      IsWeakEquivalence (coherentNat.precomp η C)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (η.app K) := by
  obtain ⟨c, hc⟩ := (h R hR).bijective_mapπ₀.2 (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 R)))
  obtain ⟨ψ, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have hψ : SSet.π₀.mk ((coherentNat.postcomp R' η).app (op ⦋0⦌) ψ) =
      SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 R')) := by
    refine (h R' hR').bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans, Category.comp_id]
    have h₁ := congrArg (fun t => t.app (op ⦋0⦌) ψ) (coherentNat.precomp_postcomp η η)
    have h₂ := congrArg (SSet.mapπ₀ (coherentNat.postcomp R η)) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans, Category.id_comp] at h₂
    exact (congrArg SSet.π₀.mk h₁.symm).trans h₂
  refine isWeakEquivalence_of_homotopyInverse _ (component ψ K) ?_ ?_
  · rw [← component_precomp, ← NatTrans.id_app R K, ← component_ofNatTrans (𝟙 R) K]
    exact homotopyClass_component_congr hc K
  · rw [← component_postcomp, ← NatTrans.id_app R' K, ← component_ofNatTrans (𝟙 R') K]
    exact homotopyClass_component_congr hψ K

/-- An equivalence at every level restricts to one of the full subobjects on corresponding
components. -/
theorem isWeakEquivalence_fullSubMap (g : R ⟶ R') (hg : ∀ K, IsWeakEquivalence (g.app K))
    {S : Set (SSet.π₀ (R.obj (op (zeroIndex n))))} {T : Set (SSet.π₀ (R'.obj (op (zeroIndex n))))}
    (h : ∀ x : R.Obj, SSet.π₀.mk x ∈ S → SSet.π₀.mk (objMap g x) ∈ T)
    (h' : ∀ x : R.Obj, SSet.π₀.mk (objMap g x) ∈ T → SSet.π₀.mk x ∈ S)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((fullSubMap g h).app K) := by
  refine isWeakEquivalence_of_isComponentwiseMono (isComponentwiseMono_fullSubι R S K)
    (isComponentwiseMono_fullSubι R' T K) rfl (hg K) fun b hb => ?_
  obtain ⟨y, hy⟩ := hb
  refine ⟨⟨b, fun v => mem_componentsSubcomplex_zero.2 (h' _ ?_)⟩, rfl⟩
  have hv := mem_componentsSubcomplex_zero.1 (y.2 v)
  have nat := congrArg (fun t => t.app (op ⦋0⦌) b) (g.naturality v.op)
  refine (congrArg (fun z => SSet.π₀.mk z ∈ T) ?_).mp hv
  exact (congrArg ((R'.map v.op).app (op ⦋0⦌)) hy).trans nat.symm

end HigherFusion.Condensation
