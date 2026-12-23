/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.TrivialBundle
import Canon.Lemmas.KTheory.SmoothMaps.Bundles
import Canon.Lemmas.KTheory.SpinorSum
import Canon.Lemmas.KTheory.ThomClass.FibreCoordinates

/-!
# Sums of `K`-oriented vector bundles

The exterior product of the Thom classes of two equivariant vector bundles over the same space,
restricted to the Whitney sum, is a Thom class.

## Main definitions

* `KTheory.KOrientedBundle.sum`: the sum of two `K`-oriented bundles.

## Main results

* `KTheory.EquivariantVectorBundle.IsThomClass.sum`: the product of two Thom classes.
-/

noncomputable section

open Bundle Module Set Topology FurtherNotions.TwistedDegree

namespace KTheory

open CompactOperatorBundle

/-- Equal maps of twistings pull classes back in the same way. -/
theorem IsBundleMap.k0Map_congr {G K X Y H P Q : Type*} [Group G] [TopologicalSpace G] [Group K]
    [TopologicalSpace K] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    [TopologicalSpace Q] [MulAction K Q] {τ : CompactOperatorBundle G X H P}
    {σ : CompactOperatorBundle K Y H Q} {φ ψ : K →ₜ* G} {f : Y → Along φ X} {F : Q → Along φ P}
    {f' : Y → Along ψ X} {F' : Q → Along ψ P} (hF : IsBundleMap σ (τ.along φ) f F)
    (hf : IsProperMap f) (hF' : IsBundleMap σ (τ.along ψ) f' F') (hf' : IsProperMap f')
    (hφ : φ = ψ) (h : ∀ y, (f y).out = (f' y).out) (h' : ∀ q, (F q).out = (F' q).out) (x) :
    hF.k0Map hf x = hF'.k0Map hf' x := by
  subst hφ
  obtain rfl : f = f' := funext h
  obtain rfl : F = F' := funext h'
  rfl

namespace EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E E' : EquivariantVectorBundle G X)

/-- A fibre of the Whitney sum is the product of the fibres. -/
def sumFibre (x : X) : (E.sum E').Fibre x ≃L[ℝ] E.Fibre x × E'.Fibre x where
  toLinearEquiv := .refl ℝ (E.Fibre x × E'.Fibre x)
  continuous_toFun := by
    have h : Continuous fun v => (E.sumComponents E').1 (TotalSpace.mk x v) :=
      (E.sumComponents E').1.continuous.comp continuous_induced_dom
    have h1 : Continuous fun v : (E.sum E').Fibre x => (Prod.fst v : E.Fibre x) :=
      continuous_induced_rng.2 h.fst
    have h2 : Continuous fun v : (E.sum E').Fibre x => (Prod.snd v : E'.Fibre x) :=
      continuous_induced_rng.2 h.snd
    exact h1.prodMk h2
  continuous_invFun := by
    have h : Continuous fun v : E.Fibre x × E'.Fibre x =>
        ((⟨x, v.1⟩, ⟨x, v.2⟩) : E.Total × E'.Total) :=
      (continuous_induced_dom.comp continuous_fst).prodMk
        (continuous_induced_dom.comp continuous_snd)
    exact continuous_induced_rng.2 ((E.isEmbedding_sumComponents E').continuous_iff.2 h)

/-- The stabiliser of a point acts on both factors. -/
theorem sumFibre_smul {x : X} (g : MulAction.stabilizer G x) (v : (E.sum E').Fibre x) :
    E.sumFibre E' x (g • v) = g • E.sumFibre E' x v := by
  have h : (E.sumComponents E').1 ⟨x, g • v⟩ = (g : G) • (E.sumComponents E').1 ⟨x, v⟩ :=
    (congrArg (E.sumComponents E').1 ((E.sum E').mk_smul g v)).trans
      ((E.sumComponents E').2 (g : G) ⟨x, v⟩)
  refine Prod.ext (TotalSpace.mk_injective (F := ℝ) x ?_)
    (TotalSpace.mk_injective (F := ℝ) x ?_)
  · exact (congrArg Prod.fst h).trans (E.mk_smul g (E.sumFibre E' x v).1).symm
  · exact (congrArg Prod.snd h).trans (E'.mk_smul g (E.sumFibre E' x v).2).symm

/-- A fibre of a vector bundle is locally compact. -/
theorem locallyCompactSpace_fibre (x : X) : LocallyCompactSpace (E.Fibre x) :=
  let ⟨_, ⟨e⟩⟩ := E.exists_fibreCoordinates x
  e.toHomeomorph.isClosedEmbedding.locallyCompactSpace

/-- A fibre of a vector bundle is a Hausdorff space. -/
theorem t2Space_fibre (x : X) : T2Space (E.Fibre x) :=
  let ⟨_, ⟨e⟩⟩ := E.exists_fibreCoordinates x
  e.toHomeomorph.isEmbedding.t2Space

/-- The isomorphism as an equivariant map. -/
def sumFibreMap (x : X) : EquivariantMap (MulAction.stabilizer G x) ((E.sum E').Fibre x)
    (E.Fibre x × E'.Fibre x) :=
  ⟨⟨E.sumFibre E' x, (E.sumFibre E' x).continuous⟩, E.sumFibre_smul E'⟩

/-- The inclusion of the product of two fibres in the product of the total spaces. -/
def pairMap (x : X) (v : E.Fibre x × E'.Fibre x) :
    Along (stabilizerHom (G := G) x) (E.Total × E'.Total) :=
  Along.mk _ (⟨x, v.1⟩, ⟨x, v.2⟩)

variable [T2Space X]

/-- It is proper. -/
theorem isProperMap_pairMap (x : X) : IsProperMap (E.pairMap E' x) :=
  (E.isProperMap_fibreMap x).prodMap (E'.isProperMap_fibreMap x)

/-- It is a map of the trivial twistings. -/
theorem isBundleMap_pairMap (x : X) :
    IsBundleMap (trivialTwisting (MulAction.stabilizer G x) (E.Fibre x × E'.Fibre x) ℂ)
      ((trivialTwisting G (E.Total × E'.Total) ℂ).along (stabilizerHom x)) (E.pairMap E' x)
      fun p => Along.mk _ ((E.pairMap E' x p.1).out, p.2) where
  continuous_map := ((E.isProperMap_pairMap E' x).continuous.comp continuous_fst).prodMk
    continuous_snd
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g p := Prod.ext (Prod.ext (E.mk_smul g p.1.1) (E'.mk_smul g p.1.2)) rfl

variable [CompactSpace G]

/-- The product of two classes on the total spaces, as a class on the Whitney sum. -/
def sumClass (u : E.totalK) (u' : E'.totalK) : (E.sum E').totalK :=
  (isBundleMap_trivial (E.sumComponents E')).twistedMap
    (E.isClosedEmbedding_sumComponents E').isProperMap
    ((trivialPairing G E.Total E'.Total).exteriorProduct IsHomeomorph.id u u')

/-- The restriction of the product to a fibre. -/
theorem k0Map_sumClass (u : E.totalK) (u' : E'.totalK) (x : X) :
    ((E.sum E').isBundleMap_fibreMap x).k0Map ((E.sum E').isProperMap_fibreMap x)
        (E.sumClass E' u u').1 =
      (isBundleMap_trivial (E.sumFibreMap E' x)).k0Map (E.sumFibre E' x).toHomeomorph.isProperMap
        ((E.isBundleMap_pairMap E' x).k0Map (E.isProperMap_pairMap E' x)
          ((trivialPairing G E.Total E'.Total).exteriorProduct IsHomeomorph.id u u').1) := by
  have h1 := k0Map_k0Map (isBundleMap_trivial (E.sumComponents E'))
    (E.isClosedEmbedding_sumComponents E').isProperMap ((E.sum E').isBundleMap_fibreMap x)
    ((E.sum E').isProperMap_fibreMap x)
    ((trivialPairing G E.Total E'.Total).exteriorProduct IsHomeomorph.id u u').1
  have h2 := k0Map_k0Map (E.isBundleMap_pairMap E' x) (E.isProperMap_pairMap E' x)
    (isBundleMap_trivial (E.sumFibreMap E' x)) (E.sumFibre E' x).toHomeomorph.isProperMap
    ((trivialPairing G E.Total E'.Total).exteriorProduct IsHomeomorph.id u u').1
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact IsBundleMap.k0Map_congr _ _ _ _ rfl (fun _ => rfl) (fun _ => rfl) _

variable {E E'}

/-- **The product of two Thom classes** is a Thom class of the Whitney sum. -/
theorem IsThomClass.sum {u : E.totalK} {u' : E'.totalK} (hu : E.IsThomClass u)
    (hu' : E'.IsThomClass u') : (E.sum E').IsThomClass (E.sumClass E' u u') := by
  intro x
  obtain ⟨q, S, hS⟩ := hu x
  obtain ⟨q', S', hS'⟩ := hu' x
  have := E.locallyCompactSpace_fibre x
  have := E'.locallyCompactSpace_fibre x
  have := E.t2Space_fibre x
  have := E'.t2Space_fibre x
  refine ⟨_, (S.prod S').transport (.id _) (E.sumFibre E' x) (E.sumFibre_smul E'), Subtype.ext ?_⟩
  have h1 := (Pairing.exteriorProduct_eq_iff (trivialPairing G E.Total E'.Total)
    IsHomeomorph.id u u' _).1 rfl
  have h2 := h1.k0Map (μ' := trivialPairing (MulAction.stabilizer G x) (E.Fibre x) (E'.Fibre x))
    IsHomeomorph.id (E.isBundleMap_fibreMap x) (E.isProperMap_fibreMap x)
    (E'.isBundleMap_fibreMap x) (E'.isProperMap_fibreMap x) (E.isBundleMap_pairMap E' x)
    (E.isProperMap_pairMap E' x) rfl rfl fun _ _ => rfl
  have h3 : (E.isBundleMap_fibreMap x).k0Map (E.isProperMap_fibreMap x) u.1 = S.thomClass :=
    congrArg Subtype.val hS
  have h4 : (E'.isBundleMap_fibreMap x).k0Map (E'.isProperMap_fibreMap x) u'.1 = S'.thomClass :=
    congrArg Subtype.val hS'
  have h5 := (S.isProduct_thomClass S').unique
    ((congrFun (congr (congrArg (trivialPairing (MulAction.stabilizer G x) (E.Fibre x)
      (E'.Fibre x)).IsProduct h3) h4) _).mp h2)
  have h6 := (S.prod S').k0Map_thomClass (.id _) (E.sumFibre E' x) (E.sumFibre_smul E')
    (isBundleMap_trivial (E.sumFibreMap E' x)) (E.sumFibre E' x).toHomeomorph.isProperMap
    fun _ => rfl
  refine Eq.trans ?_ ((congrArg _ h5.symm).trans h6)
  exact E.k0Map_sumClass E' u u' x

end EquivariantVectorBundle

/-- **The sum of two `K`-oriented bundles**, with the product of the Thom classes. -/
def KOrientedBundle.sum {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] (N N' : KOrientedBundle G X) : KOrientedBundle G X where
  toEquivariantVectorBundle := N.toEquivariantVectorBundle.sum N'.toEquivariantVectorBundle
  thomClass := N.sumClass N'.toEquivariantVectorBundle N.thomClass N'.thomClass
  isThomClass := N.isThomClass.sum N'.isThomClass

end KTheory
