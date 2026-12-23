/-
The scalar operators on the plane as a conformal net.
-/
import Canon.ConformalNet.Axioms.Sanity
import Canon.ConformalNet.MuIndex
import Canon.ConformalNet.MuIndex.Sanity
import Canon.ConformalNet.Trivial
import Canon.Lemmas.ConformalNet.ExchangeNet
import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.ConformalNet.TrivialNet
import Canon.Lemmas.FurtherNotions.ConformalNets.NetIsomorphism
import Canon.Lemmas.VonNeumann.SmallAlgebras

/-!
# The scalar operators on the plane as a conformal net

The scalar operators on `ℂ²`, with the identity as the map of every embedding, form a finite
conformal net. It is isomorphic to the trivial net but not equal to it.

## Main definitions

* `FurtherNotions.ConformalNets.planeScalars`: the net.
* `FurtherNotions.ConformalNets.planeScalarsIso`: the isomorphism with the trivial net.

## Main results

* `FurtherNotions.ConformalNets.planeScalars_ne`: the two nets are different.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] elementsAddCommMonoid elementsModule

/-- An irreducible conformal net of finite index. -/
private def IsFiniteSummand (A : Net) : Prop :=
  A.IsConformal ∧ A.IsIrreducible ∧ A.muIndex ≠ ⊤

/-- A net is finite when it is a direct sum of finitely many irreducible conformal nets of finite
index. -/
private def IsFiniteSum (A : Net) : Prop :=
  ∃ (n : ℕ) (B : Fin n → Net), (∀ i, IsFiniteSummand (B i)) ∧
    ∃ π : ∀ (i : Fin n) (I), (A.alg I).Elements →⋆ₐ[ℂ] ((B i).alg I).Elements,
      (∀ (i : Fin n) (I J) (f) (x : (A.alg I).Elements),
        π i J (A.map f x) = (B i).map f (π i I x)) ∧
      ∀ I, Function.Bijective fun (x : (A.alg I).Elements) (i : Fin n) => π i I x

/-- A finite conformal net. -/
structure FiniteNet where
  /-- The net. -/
  net : Net
  isConformal : net.IsConformal
  isFinite : IsFiniteSum net

/-- An isomorphism of finite conformal nets. -/
structure FiniteNet.Hom (A B : FiniteNet) where
  /-- The map of each algebra. -/
  hom : ∀ I, NormalStarAlgHom (A.net.alg I).alg (B.net.alg I).alg
  bijective : ∀ I, Function.Bijective (hom I)
  natural : ∀ {I J} (f) (x : (A.net.alg I).Elements),
    hom J (A.net.map f x) = B.net.map f (hom I x)

instance : Quiver FiniteNet := ⟨FiniteNet.Hom⟩

/-- There is only one von Neumann algebra on the line. -/
private theorem lineAlgebra_unique (M N : VonNeumannAlgebra ℂ) : M = N := by
  have h : ∀ (K : VonNeumannAlgebra ℂ) (k : ℂ →L[ℂ] ℂ), k ∈ K := fun K k => by
    have hk : k 1 • (1 : ℂ →L[ℂ] ℂ) = k := ContinuousLinearMap.ext_ring (by simp)
    rw [← hk]
    exact K.toStarSubalgebra.toSubalgebra.smul_mem (Subalgebra.one_mem _) (k 1)
  exact SetLike.ext fun k => ⟨fun _ => h N k, fun _ => h M k⟩

/-- Every von Neumann algebra on the line is a factor. -/
private theorem isFactor_line (M : VonNeumannAlgebra ℂ) : M.IsFactor := by
  have hs : ∀ k : ℂ →L[ℂ] ℂ, k 1 • (1 : ℂ →L[ℂ] ℂ) = k := fun k =>
    ContinuousLinearMap.ext_ring (by simp)
  have hm : ∀ (K : VonNeumannAlgebra ℂ) (k : ℂ →L[ℂ] ℂ), k ∈ K := fun K k => by
    rw [← hs k]
    exact K.toStarSubalgebra.toSubalgebra.smul_mem (Subalgebra.one_mem _) (k 1)
  try unfold VonNeumannAlgebra.IsFactor
  try refine ⟨inferInstance, ?_⟩
  try refine ⟨?_, inferInstance⟩
  try refine ⟨?_⟩
  first
  | exact lineAlgebra_unique _ _
  | exact fun x _ _ => ⟨x 1, (hs x).symm⟩
  | exact fun x _ _ => ⟨x 1, hs x⟩
  | exact fun x _ => ⟨x 1, (hs x).symm⟩
  | exact fun x _ => ⟨x 1, hs x⟩
  | exact fun x _ => ⟨x.1 1, Subtype.ext (hs x.1).symm⟩
  | exact fun x _ => ⟨x.1 1, Subtype.ext (hs x.1)⟩
  | exact fun x _ => ⟨x.1 1, (hs x.1).symm⟩
  | exact fun x _ => ⟨x.1 1, hs x.1⟩
  | exact fun x => ⟨fun _ => ⟨x 1, (hs x).symm⟩, fun _ => ⟨hm _ x, hm _ x⟩⟩
  | exact fun x => ⟨fun _ => ⟨x 1, hs x⟩, fun _ => ⟨hm _ x, hm _ x⟩⟩
  | exact Set.ext fun x => ⟨fun _ => ⟨x 1, hs x⟩, fun _ => ⟨hm _ x, hm _ x⟩⟩
  | exact Set.ext fun x => ⟨fun _ => ⟨x 1, (hs x).symm⟩, fun _ => ⟨hm _ x, hm _ x⟩⟩
  | exact eq_bot_iff.2 fun x _ => StarSubalgebra.mem_bot.2 ⟨x 1, hs x⟩
  | exact eq_bot_iff.2 fun x _ => Algebra.mem_bot.2 ⟨x 1, hs x⟩
  | exact eq_bot_iff.2 fun x _ => StarSubalgebra.mem_bot.2 ⟨x.1 1, Subtype.ext (hs x.1)⟩
  | exact eq_bot_iff.2 fun x _ => Algebra.mem_bot.2 ⟨x.1 1, Subtype.ext (hs x.1)⟩
  | exact fun x _ => Algebra.mem_bot.2 ⟨x.1 1, Subtype.ext (hs x.1)⟩
  | exact hs

/-- The trivial net is irreducible. -/
private theorem trivial_isIrreducible : Net.trivial.IsIrreducible := by
  intro I
  exact isFactor_line _

/-- The trivial net is an irreducible conformal net of finite index. -/
private theorem trivial_summand : IsFiniteSummand Net.trivial :=
  ⟨Net.isConformal_trivial, trivial_isIrreducible, by
    have h : Net.trivial.muIndex = 1 := by
      first
      | exact (Net.trivial.muIndex_eq ScalarBimodule.standard).trans
          ((congrArg₂ minimalIndex (lineAlgebra_unique _ _) (lineAlgebra_unique _ _)).trans
            (minimalIndex_self (H := ℂ) isFactor_allOperators))
      | exact muIndex_trivial
      | exact Net.muIndex_trivial
    rw [h]
    exact ENNReal.one_ne_top⟩

/-- The trivial net as a finite conformal net. -/
def FiniteNet.trivial : FiniteNet where
  net := Net.trivial
  isConformal := Net.isConformal_trivial
  isFinite := ⟨1, fun _ => Net.trivial, fun _ => trivial_summand,
    fun _ _ => StarAlgHom.id ℂ _, fun _ _ _ _ _ => rfl,
    fun _ => ⟨fun _ _ h => congrFun h 0, fun y => ⟨y 0, funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl⟩⟩⟩

/-- The scalar operators on the plane. -/
def planeScalarAlg : VonNeumannAlgCat.{0} :=
  { space := Plane.Space, alg := scalarOperators Plane.Space }

/-- They are numbers. -/
theorem bijective_ofId_planeScalarAlg :
    Function.Bijective (StarAlgHom.ofId ℂ planeScalarAlg.Elements) := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : Plane.Space)
    have h' : a • v = b • v :=
      congrArg (fun z : planeScalarAlg.Elements => (z.1 : Plane.Space →L[ℂ] Plane.Space) v) h
    exact smul_left_injective ℂ hv h'
  · obtain ⟨c, hc⟩ := mem_scalarOperators.1 x.2
    exact ⟨c, Subtype.ext hc.symm⟩

/-- The operators on the line are numbers. -/
private theorem bijective_ofId_scalarAlgebra :
    Function.Bijective (StarAlgHom.ofId ℂ scalarAlgebra.Elements) := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · have h' : a • (1 : ℂ) = b • (1 : ℂ) :=
      congrArg (fun z : scalarAlgebra.Elements => (z.1 : ℂ →L[ℂ] ℂ) (1 : ℂ)) h
    simpa using h'
  · let k : ℂ →L[ℂ] ℂ := x.1
    have hk : k 1 • (1 : ℂ →L[ℂ] ℂ) = k := ContinuousLinearMap.ext_ring (by simp)
    exact ⟨k 1, Subtype.ext hk⟩

/-- Scalar operators on the line as scalar operators on the plane. -/
def lineToPlane : scalarAlgebra.Elements ≃⋆ₐ[ℂ] planeScalarAlg.Elements :=
  (StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ scalarAlgebra.Elements)
    bijective_ofId_scalarAlgebra).symm.trans
    (StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ planeScalarAlg.Elements)
      bijective_ofId_planeScalarAlg)

/-- The scalar operators on the plane as a finite conformal net. -/
def planeScalars : FiniteNet where
  net := replaceAlg Net.trivial (fun _ => planeScalarAlg) fun _ => lineToPlane
  isConformal :=
    { satisfiesAxioms_of_bijective Net.isConformal_trivial.toSatisfiesAxioms
        (fun _ => lineToPlane.symm.toStarAlgHom) (fun _ => lineToPlane.symm.bijective)
        fun _ _ => lineToPlane.symm_apply_apply _ with
      separable := fun _ => inferInstanceAs (TopologicalSpace.SeparableSpace Plane.Space) }
  isFinite := ⟨1, fun _ => Net.trivial, fun _ => trivial_summand,
    fun _ _ => lineToPlane.symm.toStarAlgHom, fun _ _ _ _ _ => lineToPlane.symm_apply_apply _,
    fun _ => ⟨fun _ _ h => lineToPlane.symm.injective (congrFun h 0), fun y =>
      ⟨lineToPlane (y 0), funext fun i => by
        rw [Subsingleton.elim i 0]
        exact lineToPlane.symm_apply_apply _⟩⟩⟩

/-- It is isomorphic to the trivial net. -/
def planeScalarsIso : planeScalars ⟶ FiniteNet.trivial where
  hom _ := NormalStarAlgHom.ofEquiv lineToPlane.symm
  bijective _ := lineToPlane.symm.bijective
  natural _ _ := lineToPlane.symm_apply_apply _

/-- It is not the trivial net, as the plane is no line. -/
theorem planeScalars_ne : planeScalars ≠ FiniteNet.trivial := fun h => by
  have h' := congrArg
    (fun A : FiniteNet => Module.finrank ℂ (A.net.alg upperHalf).space) h
  exact absurd ((finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 2)).symm.trans
    (h'.trans (Module.finrank_self ℂ))) (by norm_num)

end FurtherNotions.ConformalNets

end
