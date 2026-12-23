/-
The values of the field theory of a gluing family as symplectic varieties.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SymplecticClass
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Interface
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.ThreeHoles
import Canon.Lemmas.StatementNotions.SymplecticSubvariety.SliceForm

/-!
# The values of a gluing family as symplectic varieties

If the members of a gluing family for the disc and for the sphere with three holes are symplectic
varieties in some sense, closed under composition, then so are all values of its field theory.

## Main results

* `GarsideBaxter.MooreTachikawa.GluingFamily.exists_algEquiv_value`: the value of a connected
  surface.
* `GarsideBaxter.MooreTachikawa.GluingFamily.forall_value`: all values are symplectic varieties.
* `HamiltonianAlgebra.IsSliceBundle.smooth`: the bundle of a slice is smooth.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory BordismB
open HamiltonianAlgebra (isomorphic_iff IsSymplecticClass IsReducedFieldTheory)

/-- The variety of a Kostant slice is smooth. -/
theorem HamiltonianAlgebra.IsSliceBundle.smooth {G : ComplexAlgebraicGroup}
    {S : Set (Module.Dual ℂ G.LieAlg)} {U : HamiltonianAlgebra fun _ : Unit ↦ G}
    (hU : IsSliceBundle S U) : Algebra.Smooth ℂ U.carrier := by
  obtain ⟨hS, h⟩ := StatementNotions.isSliceBundle_iff.1 hU
  obtain ⟨A, rfl⟩ := StatementNotions.exists_affineSubspace_eq hS
  obtain ⟨X, -, rfl⟩ := h.exists_symplecticSubvariety (StatementNotions.exists_prod_eq A)
  exact X.smooth_functions

namespace GarsideBaxter.MooreTachikawa.GluingFamily

variable {G : ComplexAlgebraicGroup} {F : GluingFamily G}
  {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
    fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}

/-- The values of the identities of diffeomorphic manifolds are isomorphic. -/
theorem exists_algEquiv_id
    (hZ : ∀ {M N : ClosedOrientedManifold 1} (V : BordismB M N), F.IsBordismValue V (Z (Hom.mk V)))
    {M N : ClosedOrientedManifold 1} (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) :
    ∃ e : (Z (𝟙 M)).carrier ≃ₐ[ℂ] (Z (𝟙 N)).carrier, ∀ a b,
      e ((Z (𝟙 M)).poisson.bracket a b) = (Z (𝟙 N)).poisson.bracket (e a) (e b) := by
  have b (L : ClosedOrientedManifold 1) : Function.Bijective (cylinder L).compIn :=
    bijective_compIn_ofDiffeo (Diffeomorph.refl (𝓡 1) L.carrier ∞)
      (Manifold.Orientation.Preserves.id _)
  have hout (L : ClosedOrientedManifold 1) (x : L.carrier) :
      (cylinder L).compOut (ConnectedComponents.mk x) =
        (cylinder L).compIn (ConnectedComponents.mk x) :=
    compOut_ofDiffeo (Diffeomorph.refl (𝓡 1) L.carrier ∞) (Manifold.Orientation.Preserves.id _) x
  have hg (L : ClosedOrientedManifold 1) (c) : genus (cylinder L) c = 0 :=
    genus_ofDiffeo (Diffeomorph.refl (𝓡 1) L.carrier ∞) (Manifold.Orientation.Preserves.id _) c
  let τ := (_root_.Equiv.ofBijective _ (b M)).symm.trans
    ((componentsCongr φ).trans (_root_.Equiv.ofBijective _ (b N)))
  have hτ (c) : τ ((cylinder M).compIn c) = (cylinder N).compIn (componentsCongr φ c) :=
    congrArg (fun c ↦ (cylinder N).compIn (componentsCongr φ c))
      ((_root_.Equiv.ofBijective _ (b M)).symm_apply_apply c)
  have h := IsSurfaceValue.reindex (hZ (cylinder N))
    ((componentsCongr φ).sumCongr (componentsCongr φ)) τ
    (v' := Sum.elim (cylinder M).compIn (cylinder M).compOut) (g' := genus (cylinder M))
    (fun a ↦ by
      rcases a with c | c
      · exact (hτ c).symm
      · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        exact (hout N (φ x)).trans ((hτ _).symm.trans (congrArg τ (hout M x).symm)))
    fun c ↦ (hg M c).trans (hg N _).symm
  obtain ⟨e, he, -⟩ := isomorphic_iff.1 (IsSurfaceValue.isomorphic (hZ (cylinder M)) h)
  exact ⟨e, he⟩

/-- The value of a connected surface is isomorphic to the member of the family. -/
theorem exists_algEquiv_value
    (hZ : ∀ {M N : ClosedOrientedManifold 1} (V : BordismB M N), F.IsBordismValue V (Z (Hom.mk V)))
    {M N : ClosedOrientedManifold 1} {V : BordismB M N} [Unique (ConnectedComponents V.carrier)]
    {g : ℕ} (hg : genus V default = g) {α : Type} [Finite α]
    (σ : α ≃ ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) :
    ∃ e : (F.value α g).carrier ≃ₐ[ℂ] (Z (Hom.mk V)).carrier, ∀ a b,
      e ((F.value α g).poisson.bracket a b) = (Z (Hom.mk V)).poisson.bracket (e a) (e b) := by
  obtain ⟨e, he, -⟩ := isomorphic_iff.1
    (IsSurfaceValue.isomorphic (isBordismValue_of_unique (F := F) hg σ) (hZ V))
  exact ⟨e, he⟩

/-- The value of the cylinder over the circle is smooth. -/
theorem smooth_value_circle {dual : Prop} (hZ : IsReducedFieldTheory Z dual) :
    Algebra.Smooth ℂ (Z (𝟙 circle)).carrier := by
  obtain ⟨e, he⟩ := HamiltonianAlgebra.isCotangentValue_iff.1 hZ.1.1
  exact (StatementNotions.smooth_and_isNondegenerateAt he).1

/-- An algebra with only the constants is smooth. -/
theorem smooth_of_bijective_algebraMap {A : Type} [CommRing A] [Algebra ℂ A]
    (h : Function.Bijective (algebraMap ℂ A)) : Algebra.Smooth ℂ A :=
  .of_equiv (A := ℂ) (AlgEquiv.ofBijective (Algebra.ofId ℂ A) h)

/-- The values of the theory of a gluing family are symplectic varieties in every sense in which the
members for the disc and for the sphere with three holes are. -/
theorem forall_value {P : ∀ {A : Type} [CommRing A] [Algebra ℂ A], PoissonAlgebra ℂ A → Prop}
    (hP : IsSymplecticClass G P)
    {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G) True}
    {dual : Prop} (hZ : IsReducedFieldTheory (fun {_ _} f ↦ (Z f).underlying) dual)
    (hval : ∀ {M N : ClosedOrientedManifold 1} (V : BordismB M N),
      F.IsBordismValue V (Z (Hom.mk V)).underlying)
    (hcap : P (F.value Unit 0).poisson) (hpants : P (F.value (Fin 3) 0).poisson)
    {M N : ClosedOrientedManifold 1} (f : M ⟶ N) : P (Z f).poisson := by
  have key {M N : ClosedOrientedManifold 1} {V : BordismB M N} (hV : ConnectedSpace V.carrier)
      (hg : ∀ c, genus V c = 0) {α : Type} [Finite α] (h : P (F.value α 0).poisson)
      (σ : α ≃ ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) :
      P (Z (Hom.mk V)).poisson := by
    let _ : Unique (ConnectedComponents V.carrier) := Classical.choice (nonempty_unique _)
    obtain ⟨e, he⟩ := exists_algEquiv_value (Z := fun {_ _} f ↦ (Z f).underlying) hval
      (hg default) σ
    exact hP.of_algEquiv e he h
  let σ : Fin 3 ≃ ConnectedComponents (circle.sum circle).carrier ⊕
      ConnectedComponents circle.carrier :=
    (finSumFinEquiv (m := 2) (n := 1)).symm.trans
      ((((finSumFinEquiv (m := 1) (n := 1)).symm.trans
        (finOneEquiv.sumCongr finOneEquiv)).trans twoCircles).sumCongr
          (finOneEquiv.trans circleComponent))
  refine hP.forall_value hZ (fun N ↦ ?_)
    (key connectedSpace_disc genus_disc hcap discBoundary)
    (key connectedSpace_cap (fun c ↦ (genus_reverse disc c).trans (genus_disc c)) hcap capEnd)
    (key connectedSpace_pants genus_pants hpants σ)
    (key connectedSpace_copants (fun c ↦ (genus_reverse pants c).trans (genus_pants c)) hpants
      (σ.trans (Equiv.sumComm _ _))) f
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  refine ClosedOrientedManifold.induction_on_circles (P := fun N ↦ P (Z (𝟙 N)).poisson) circle
    (fun M N φ _ h ↦ ?_) ?_ (fun N h ↦ ?_) N
  · obtain ⟨e, he⟩ := exists_algEquiv_id (Z := fun {_ _} f ↦ (Z f).underlying) hval φ
    exact hP.of_algEquiv e he h
  · exact hP.of_smooth (smooth_of_bijective_algebraMap hZ.1.2.1) ((Z _).isSymplectic trivial)
  · obtain ⟨-, e, he, -⟩ := hZ.1.2.2.1 (𝟙 circle) (𝟙 N)
    have := hP.of_algEquiv e he (hP.tensorProduct
      (hP.of_smooth (smooth_value_circle hZ) ((Z _).isSymplectic trivial)) h)
    have h' : Hom.tensor (𝟙 circle) (𝟙 N) = 𝟙 (circle.sum N) := Hom.id_tensor_id _ _
    rwa [h'] at this

end GarsideBaxter.MooreTachikawa.GluingFamily
