import Canon.Lemmas.DerivedGeometry.SimplicialModules.Members
import Canon.Lemmas.FurtherTheory.FreeSheafProduct
import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.InfinityCat.CoCartesianTargets
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial

/-!
# Free sheaves: members of a tuple, and sets in bijection

A tuple of free sheaves restricts to each of its members, and free sheaves on sets in bijection
are equivalent.

## Main results

* `FurtherTheory.QCModule.exists_isCoCartesianEdge_member`
* `FurtherTheory.QCModule.vertexIso_freeSheaf`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open DerivedGeometry DerivedGeometry.Koszul DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace FurtherTheory.QCModule

variable {k : Type u} [CommRing k] {n : ℕ} (ι : Fin n → Type u) (i : Fin n)

/-- The projection of a tuple of free modules to a member. -/
def restrict (A : CommAlgCat.{u} k) :
    (freeModuleTuples ι).obj A ⟶ (freeModuleTuples fun _ : Fin 1 => ι i).obj A where
  algHom := 𝟙 _
  indexHom := FinPtd.rho.{u} n i
  maps j := MultilinearMap.proj (fun a : Fin n => (freeModule A (ι a)).toDGModule) i _
    (DerivedGeometry.fibre_rho n i j)

/-- The projection of a tuple of free modules to a member is natural in the algebra. -/
theorem restrict_naturality {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (freeModuleTuples ι).map φ ≫ restrict ι i B =
      restrict ι i A ≫ (freeModuleTuples fun _ : Fin 1 => ι i).map φ := by
  refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl)
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) • coefficientMap φ (ι i) (x i).val =
    (Int.negOnePow (crossing _ _ _) : ℤ) • coefficientMap φ (ι i) (x i).val
  rw [crossing_eq_zero, crossing_eq_zero]
  · rintro a - b - ⟨-, l, l', -, -, h⟩
    exact absurd (Subsingleton.elim (α := Fin 1) l' l ▸ h) (lt_irrefl _)
  · rintro a ha b hb ⟨hab, -⟩
    have key : ∀ c : Fin n, c ∈ fibre ((𝟙 (FinPtd.of.{u} n) : FinPtd.of.{u} n ⟶ _) ≫
        FinPtd.rho.{u} n i : FinPtd.of.{u} n ⟶ FinPtd.of 1) j → c = i := fun c hc => by
      rw [Category.id_comp] at hc
      exact Finset.mem_singleton.1 (DerivedGeometry.fibre_rho n i j ▸ hc)
    exact absurd ((key a ha).trans (key b hb).symm ▸ hab) (lt_irrefl _)

variable (k) in
/-- The projection to a member, naturally in the simplicial algebra. -/
def restrictHom : freeTuples (k := k) ι ⟶ freeTuples fun _ : Fin 1 => ι i where
  app B := ObjectProperty.homMk
    { app := fun m => restrict ι i (B.obj m)
      naturality := fun _ _ f => restrict_naturality ι i (B.map f) }
  naturality _ _ φ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m =>
    restrict_naturality ι i (φ.app m)))

/-- The projection to a member is strongly coCartesian. -/
theorem isStronglyCocartesian_restrictHom (B : SimplicialObject (CommAlgCat.{u} k)) :
    (base k).IsStronglyCocartesian ((base k).map ((restrictHom k ι i).app B))
      ((restrictHom k ι i).app B) :=
  isStronglyCocartesian_of_levelwise _ fun m =>
    ModuleTuple.isLevelLift_projHom (X := (freeModuleTuples ι).obj (B.obj m)) i
      fun a => ⟨freeModule (B.obj m) (ι a), rfl⟩

/-- A strongly coCartesian natural map of free tuples gives a coCartesian edge of free sheaves. -/
theorem exists_isCoCartesianEdge_freeSheaves {m : ℕ} {ι : Fin n → Type u} {κ : Fin m → Type u}
    (τ : freeTuples (k := k) ι ⟶ freeTuples κ) (f : FinPtd.of.{u + 1} n ⟶ FinPtd.of m)
    (hA : Functor.whiskerRight τ (toSimplicialAlgebra k) = 𝟙 _)
    (hf : ∀ B, ((τ.app B).hom.app (op ⦋0⦌)).indexHom = f)
    (hτ : ∀ B, (base k).IsStronglyCocartesian ((base k).map (τ.app B)) (τ.app B))
    (Y : Prestack k) :
    ∃ e : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋1⦌,
      (Prestack.qcProj Y).app _ e = (nerve.edgeMk f).edge ∧
      (Prestack.QCTensor Y : SSet.{u + 1}).δ 1 e = SSet.yonedaEquiv (freeSheaves ι Y) ∧
      (Prestack.QCTensor Y : SSet.{u + 1}).δ 0 e = SSet.yonedaEquiv (freeSheaves κ Y) ∧
      IsCoCartesianEdge (Prestack.qcProj Y) e := by
  have : IsIso (nerveBase k) := RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have hq := isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)
  obtain ⟨e, he, he₁, he₀, hev⟩ := exists_edge_freeSheaves τ f hA hf Y
  refine ⟨e, he, he₁, he₀, (hq.isCoCartesianEdge_familiesProj_iff e).2 fun y => ?_⟩
  obtain ⟨B, hB⟩ := nerveEquiv.symm.surjective
    ((Prestack.simplicialPointsOf.algebra Y).app _ y)
  have hval := hev y B hB.symm
  refine (congrArg (IsCoCartesianEdge _)
    (Eq.trans ?_ ((coCartesianSectionsEval_app_one y e).symm.trans hval))).mpr
    (isCoCartesianEdge_unit_app _ (hτ B))
  rfl

/-- **A tuple of free sheaves restricts to each of its members.** -/
theorem exists_isCoCartesianEdge_member (Y : Prestack k) :
    ∃ e : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋1⦌,
      (Prestack.qcProj Y).app _ e = (nerve.edgeMk (FinPtd.rho.{u + 1} n i)).edge ∧
      (Prestack.QCTensor Y : SSet.{u + 1}).δ 1 e = SSet.yonedaEquiv (freeSheaves ι Y) ∧
      (Prestack.QCTensor Y : SSet.{u + 1}).δ 0 e = (freeSheaf (ι i) Y).1 ∧
      IsCoCartesianEdge (Prestack.qcProj Y) e :=
  exists_isCoCartesianEdge_freeSheaves (restrictHom k ι i) _ rfl (fun _ => rfl)
    (isStronglyCocartesian_restrictHom ι i) Y

section Relabel

variable {σ τ : Type u} (e : σ ≃ τ)

/-- A bijection of sets gives a map of the free modules on them. -/
def relabel (A : CommAlgCat.{u} k) :
    (freeModuleTuples fun _ : Fin 1 => σ).obj A ⟶ (freeModuleTuples fun _ : Fin 1 => τ).obj A where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps j := MultilinearMap.ofSemilinear (𝟙 (CommDGAlgCat.ofAlgebra k A) :
      CommDGAlgCat.ofAlgebra k A ⟶ _).hom (fun _ : Fin 1 => (freeModule A σ).toDGModule) j
    (ModuleTuple.fibre_id j) (freeModule A τ).toDGModule
    (Finsupp.domCongr (M := A) e).toAddMonoidHom (fun hx i => hx (e.symm i))
    (fun _ _ => Finsupp.ext fun _ => rfl)
    (fun x => (congrArg (Finsupp.domCongr (M := A) e) (freeModule_d A x)).trans
      ((map_zero _).trans (freeModule_d A _).symm))

/-- Relabelling is natural in the algebra. -/
theorem relabel_naturality {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (freeModuleTuples fun _ : Fin 1 => σ).map φ ≫ relabel e B =
      relabel e A ≫ (freeModuleTuples fun _ : Fin 1 => τ).map φ := by
  refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) rfl fun j x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) •
      Finsupp.domCongr (M := B) e (coefficientMap φ σ (x j).val) =
    (Int.negOnePow (crossing _ _ _) : ℤ) •
      coefficientMap φ τ (Finsupp.domCongr (M := A) e (x j).val)
  refine congrArg₂ (fun (c : ℤ) (v : τ →₀ B) => c • v) rfl (Finsupp.ext fun _ => rfl)

variable (k) in
/-- Relabelling, naturally in the simplicial algebra. -/
def relabelHom : freeTuples (k := k) (fun _ : Fin 1 => σ) ⟶ freeTuples fun _ : Fin 1 => τ where
  app B := ObjectProperty.homMk
    { app := fun m => relabel e (B.obj m)
      naturality := fun _ _ f => relabel_naturality e (B.map f) }
  naturality _ _ φ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m =>
    relabel_naturality e (φ.app m)))

/-- Relabelling is strongly coCartesian. -/
theorem isStronglyCocartesian_relabelHom (B : SimplicialObject (CommAlgCat.{u} k)) :
    (base k).IsStronglyCocartesian ((base k).map ((relabelHom k e).app B))
      ((relabelHom k e).app B) :=
  isStronglyCocartesian_of_levelwise _ fun m => ModuleTuple.isLevelLift_of_generators
    (fun _ : Fin 1 => freeModule (B.obj m) σ) (fun _ : Fin 1 => freeModule (B.obj m) τ) _
    (fun j =>
      { toFun := fun b _ => e.symm b
        invFun := fun g => e (g ⟨j, mem_fibre.2 rfl⟩)
        left_inv := fun b => e.apply_symm_apply b
        right_inv := fun g => funext fun a => by
          obtain ⟨a, ha⟩ := a
          obtain rfl : a = j := Option.some_injective _ (mem_fibre.1 ha)
          exact e.symm_apply_apply _ })
    fun j b => by
      refine DGModule.Homog.ext ?_ ?_
      · change ∑ a ∈ fibre (fun a : Fin 1 => some a) j, DGModule.Homog.degree
          (genTuple (M := fun _ : Fin 1 => freeModule (B.obj m) σ) _ a) = (0 : ℤ)
        exact Finset.sum_eq_zero fun a ha => congrArg DGModule.Homog.degree
          (genTuple_of_mem (k := k) (M := fun _ : Fin 1 => freeModule (B.obj m) σ) _ ha)
      · refine (congrArg (fun g => Finsupp.domCongr (M := B.obj m) e g.val) (genTuple_of_mem
          (M := fun _ : Fin 1 => freeModule (B.obj m) σ) _ (a := j) (mem_fibre.2 rfl))).trans ?_
        refine (Finsupp.equivMapDomain_single e _ _).trans ?_
        exact congrArg (Finsupp.single · _) (e.apply_symm_apply b)

end Relabel

/-- **Free sheaves on sets in bijection are equivalent.** -/
theorem vertexIso_freeSheaf {σ τ : Type u} (e : σ ≃ τ) (Y : Prestack k) :
    (Prestack.QC Y : SSet.{u + 1}).VertexIso (freeSheaf σ Y) (freeSheaf τ Y) := by
  have hq := (Prestack.isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k)
    Y).isCoCartesianFibration
  obtain ⟨a, ha, ha₁, ha₀, hac⟩ := exists_isCoCartesianEdge_freeSheaves (relabelHom k e) (𝟙 _) rfl
    (fun _ => rfl) (isStronglyCocartesian_relabelHom e) Y
  refine hq.nonempty_iso_of_isCoCartesianEdge (e := (Prestack.QCTensor Y : SSet.{u + 1}).σ 0
    (freeSheaf σ Y).1) (isCoCartesianEdge_σ_zero' hq.1 _) hac
    (ha.trans ?_) (ha₁.trans (δ_comp_σ_succ_apply (i := 0) _).symm)
    (δ_comp_σ_self_apply (i := 0) _) ha₀
  refine (congrArg Edge.edge (nerve.edgeMk_id _)).trans (Eq.trans ?_
    (σ_naturality_apply (Prestack.qcProj Y) 0 _).symm)
  exact congrArg (NFin.{u + 1}.σ 0) ((vertex_mem_fibre_iff _ _ _).1 (freeSheaf σ Y).2).symm

end FurtherTheory.QCModule

end
