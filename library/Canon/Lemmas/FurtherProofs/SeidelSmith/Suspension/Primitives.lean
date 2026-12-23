/-
Confined pairs from forms with primitives on the manifold.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.ConfinedPair
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ImageTangents
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamingSum

/-!
# Confined pairs from primitives

In a confined pair the primitives of the form on the two submanifolds are functions of the ambient
vector space.  Functions on the manifold do as well, since they can be added to the coordinates.

## Main results

* `SeidelSmith.isClosedEmbedding_prodMk`, `SeidelSmith.derivAt_prodMk`: further coordinates.
* `SeidelSmith.exists_isConfinedPair_of_primitives`: the pair.
-/

open Set Metric HeegaardFloer Function FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

section Coordinates

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
  [ChartedSpace F X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {e : X → W} {f : X → V}

omit [NormedSpace ℝ W] [NormedSpace ℝ V] in
/-- A closed embedding with further coordinates is a closed embedding. -/
theorem isClosedEmbedding_prodMk (he : Topology.IsClosedEmbedding e) (hf : Continuous f) :
    Topology.IsClosedEmbedding fun x => (e x, f x) := by
  have h := he.continuous.prodMk hf
  exact .of_continuous_injective_isClosedMap h
    (fun x y hxy => he.injective (congrArg Prod.fst hxy))
    (isProperMap_of_comp_of_t2 (g := Prod.fst) h continuous_fst he.isProperMap).isClosedMap

/-- The derivative of a map with further coordinates. -/
theorem derivAt_prodMk {x : X} (he : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, W) e x)
    (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, V) f x) (v : TangentSpace 𝓘(ℝ, F) x) :
    derivAt (fun x => (e x, f x)) x v = (derivAt e x v, derivAt f x v) := by
  have h : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, W × V) (fun x => (e x, f x)) x
      ((derivAt e x : F →L[ℝ] W).prod (derivAt f x)) :=
    ⟨he.continuousAt.prodMk hf.continuousAt, he.hasMFDerivAt.2.prodMk hf.hasMFDerivAt.2⟩
  rw [derivAt, h.mfderiv]
  rfl

end Coordinates

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : X → W} {θ θ' : W → W →L[ℝ] ℝ} {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- A form on the first factor of a product with a vector space. -/
def formOnFst (θ : W → W →L[ℝ] ℝ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (y : W × V) : W × V →L[ℝ] ℝ :=
  (θ y.1).comp (ContinuousLinearMap.fst ℝ W V)

/-- The exterior derivative of a form on the first factor. -/
theorem curl_formOnFst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hθ : ContDiff ℝ 1 θ)
    (y v w : W × V) : curl (formOnFst θ V) y v w = curl θ y.1 v.1 w.1 := by
  have h : HasFDerivAt (formOnFst θ V) _ y :=
    (((hθ.differentiable one_ne_zero y.1).hasFDerivAt.comp y hasFDerivAt_fst).clm_comp
      (hasFDerivAt_const (ContinuousLinearMap.fst ℝ W V) y))
  rw [curl, h.fderiv]
  simp [curl]

/-- **Primitives on the manifold.**  Two exact submanifolds with a tame path are a confined pair
when their primitives are functions on the manifold, and when the exterior derivative of `θ'` is
non-negative on complex lines and that of `θ` is positive where it vanishes. -/
theorem exists_isConfinedPair_of_primitives (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hfin : (Tα ∩ Tβ).Finite)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) (hemb : Topology.IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x))
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ') {kα lα kβ lβ : X → ℝ}
    (hkα : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ kα) (hlα : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ lα)
    (hkβ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ kβ) (hlβ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ lβ)
    (h₁ : ∀ x ∈ Tα, ∀ v ∈ tangentVectors (d := d) Tα x,
      θ (e x) (derivAt e x v) = derivAt kα x v ∧ θ' (e x) (derivAt e x v) = derivAt lα x v)
    (h₂ : ∀ x ∈ Tβ, ∀ v ∈ tangentVectors (d := d) Tβ x,
      θ (e x) (derivAt e x v) = derivAt kβ x v ∧ θ' (e x) (derivAt e x v) = derivAt lβ x v)
    (hK : IsCompact K)
    (hnonneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      0 ≤ taming e θ' (J s x) a)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x, a ≠ 0 →
      taming e θ' (J s x) a = 0 → 0 < taming e θ (J s x) a)
    (hdisc : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ u : C(closedBall (0 : ℂ) 1, X),
      IsWhitneyDisk Tα Tβ x y u → IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u → ∀ z, u z ∈ K) :
    ∃ (e' : X → W × ((ℝ × ℝ) × (ℝ × ℝ)))
      (θ₀ : W × ((ℝ × ℝ) × (ℝ × ℝ)) → W × ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ)
      (gα gβ : W × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ), IsConfinedPair Tα Tβ J e' θ₀ gα gβ K := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨C, hC⟩ := exists_taming_add_pos he (hθ.of_le h1) (hθ'.of_le h1) hJ.1 hK hnonneg hpos
  set f : X → (ℝ × ℝ) × (ℝ × ℝ) := fun x => ((kα x, lα x), (kβ x, lβ x)) with hf
  have hfs : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞ f :=
    (hkα.prodMk_space hlα).prodMk_space (hkβ.prodMk_space hlβ)
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X → V},
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ g → ∀ x, MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) g x :=
    fun hg x => (hg x).mdifferentiableAt (by simp)
  have hder : ∀ x (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), derivAt (fun x => (e x, f x)) x v =
      (derivAt e x v, ((derivAt kα x v, derivAt lα x v), (derivAt kβ x v, derivAt lβ x v))) :=
    fun x v => by
      rw [derivAt_prodMk ((he x).mdifferentiableAt (by simp)) (hd hfs x), hf,
        derivAt_prodMk (hd (hkα.prodMk_space hlα) x) (hd (hkβ.prodMk_space hlβ) x),
        derivAt_prodMk (hd hkα x) (hd hlα x), derivAt_prodMk (hd hkβ x) (hd hlβ x)]
  have hinj' : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W × ((ℝ × ℝ) × (ℝ × ℝ)))
      (fun x => (e x, f x)) x) := fun x v w hvw => hinj x <| by
    have h := (hder x v).symm.trans (hvw.trans (hder x w))
    exact congrArg Prod.fst h
  have hemb' := isClosedEmbedding_prodMk hemb hfs.continuous
  have hes := he.prodMk_space hfs
  have hθC : ContDiff ℝ ∞ fun y => θ y + C • θ' y := hθ.add (hθ'.const_smul C)
  let g : (ℝ × ℝ →L[ℝ] ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ + C • ContinuousLinearMap.snd ℝ ℝ ℝ
  let gα : W × ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ := g.comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ W _))
  let gβ : W × ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ := g.comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ W _))
  refine ⟨fun x => (e x, f x), formOnFst (fun y => θ y + C • θ' y) _, gα, gβ,
    { straight := hT
      tamedPath := hJ
      isClosed_fst := hα
      isClosed_snd := hβ
      finite_inter := hfin
      contMDiff := hes
      isClosedEmbedding := hemb'
      injective_mfderiv := hinj'
      contDiff_form := (hθC.comp contDiff_fst).clm_comp contDiff_const
      contDiff_fst := gα.contDiff
      contDiff_snd := gβ.contDiff
      isPrimitiveOn_fst := ?_
      isPrimitiveOn_snd := ?_
      isCompact := hK
      taming_pos := fun s hs x hx a ha => ?_
      mem_of_disc := hdisc }⟩
  · rintro _ ⟨x, hx, rfl⟩ w hw
    obtain ⟨v, hv, hvw⟩ := exists_mem_tangentVectors hT.flattened_fst hes hemb'.isEmbedding hx
      (hinj' x) hw
    rw [gα.fderiv, hvw.symm.trans (hder x v)]
    show θ (e x) (derivAt e x v) + C * θ' (e x) (derivAt e x v) =
      derivAt kα x v + C * derivAt lα x v
    rw [(h₁ x hx v hv).1, (h₁ x hx v hv).2]
  · rintro _ ⟨x, hx, rfl⟩ w hw
    obtain ⟨v, hv, hvw⟩ := exists_mem_tangentVectors hT.flattened_snd hes hemb'.isEmbedding hx
      (hinj' x) hw
    rw [gβ.fderiv, hvw.symm.trans (hder x v)]
    show θ (e x) (derivAt e x v) + C * θ' (e x) (derivAt e x v) =
      derivAt kβ x v + C * derivAt lβ x v
    rw [(h₂ x hx v hv).1, (h₂ x hx v hv).2]
  · rw [taming, curl_formOnFst (hθC.of_le h1), hder, hder]
    exact hC s hs x hx a ha

end SeidelSmith
