/-
The linear maps which the skeins of a bordism induce on the vector spaces of its ends.
-/
import Canon.Bridge.Proofs.Export.TQFT.SkeinVectorMap
import Canon.Lemmas.Bordism.GluingRegroup
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing
import Canon.WRT.TQFT.Proofs

/-!
# The skeins of a bordism act on the vector spaces of its ends

At a root of unity of order `2p`, `p ≥ 3`, the vector spaces `V_p` carry the topological quantum
field theory of Blanchet, Habegger, Masbaum and Vogel.  A framed link in an extended bordism `W`
from `S` to `S'` gives a linear map from `V_p(S)` to `V_p(S')`.  This map satisfies the Kauffman
bracket relations, so it depends linearly on the class of the link in the skein module of `W`.

## Main definitions

* `FurtherNotions.QuantumAction.theory`: the field theory on the spaces `V_p`.
* `FurtherNotions.QuantumAction.skeinMap W`: the linear map from the skein module of `W` to the linear
  maps from `V_p(S)` to `V_p(S')`.

## Main results

* `FurtherNotions.QuantumAction.skeinMap_mk`: its value on the class of a framed link.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)

/-- The topological quantum field theory of Blanchet, Habegger, Masbaum and Vogel on the vector
spaces `V_p` of extended surfaces. -/
def theory : ExtendedLinkTQFT (StateSpace p A) :=
  (exists_tqft_proved p hp A hA).2.2.1.choose

variable {S S' S'' E : ExtendedSurface}

/-- The map of a bordism with a framed link sends the vector of a 3-manifold to the vector of the
glued 3-manifold. -/
theorem theory_linkMap_mk [IsEmpty E.surface.carrier] {M : ExtendedBordismB E S}
    {W : ExtendedBordismB S S'} {X : ExtendedBordismB E S'}
    {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier} (h : M.IsGluing W X j₁ j₂)
    {K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {L : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier}
    {J : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hJ : (J : Set X.toBordismB.carrier) =
      j₁ '' (K : Set M.toBordismB.carrier) ∪ j₂ '' (L : Set W.toBordismB.carrier)) :
    (theory hp hA).linkMap W L (StateSpace.mk p A M K) = StateSpace.mk p A X J :=
  (exists_tqft_proved p hp A hA).2.2.1.choose_spec.1 S S' W L E M K X J j₁ j₂ h hJ

/-- The vector of a closed 3-manifold with a framed link is the value of its invariant. -/
theorem theory_unit_mk [IsEmpty E.surface.carrier] {X : ExtendedBordismB E ExtendedSurface.empty}
    {J : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ} (hz : IsExtendedValue p A X J z) :
    (theory hp hA).unit (StateSpace.mk p A X J) = z :=
  (exists_tqft_proved p hp A hA).2.2.1.choose_spec.2.2 E X J z hz

/-- Every vector of `V_p(S)` is a combination of the vectors of 3-manifolds with framed links. -/
theorem stateSpace_induction {P : StateSpace p A S → Prop} (v : StateSpace p A S) (zero : P 0)
    (add : ∀ v w, P v → P w → P (v + w)) (smul : ∀ (a : ℂ) v, P v → P (a • v))
    (mk : ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
      (K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier), P (StateSpace.mk p A M K)) : P v := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (stateKernel p A S) v
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add f g hf hg => exact add _ _ hf hg
  | single F a =>
    have h : Finsupp.single F a = a • Finsupp.single F (1 : ℂ) := by simp
    rw [h, map_smul]
    have := F.1.2
    exact smul a _ (mk F.1.1 F.2.1 F.2.2)

/-- For one vector of the incoming end, the vector to which a bordism with a framed link sends it
depends linearly on the class of the link. -/
theorem exists_linkMap_apply_eq (W : ExtendedBordismB S S') (v : StateSpace p A S) :
    ∃ f : SkeinModule W.toBordismB.orientation ℂ A →ₗ[ℂ] StateSpace p A S',
      ∀ L : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier,
        (theory hp hA).linkMap W L v = f (SkeinModule.mk W.toBordismB.orientation ℂ A L) := by
  induction v using stateSpace_induction with
  | zero => exact ⟨0, fun L => map_zero _⟩
  | add v w hv hw =>
    obtain ⟨f, hf⟩ := hv
    obtain ⟨g, hg⟩ := hw
    exact ⟨f + g, fun L => by rw [map_add, hf, hg]; rfl⟩
  | smul a v hv =>
    obtain ⟨f, hf⟩ := hv
    exact ⟨a • f, fun L => by rw [map_smul, hf]; rfl⟩
  | mk E M K =>
    obtain ⟨X, j₁, j₂, h⟩ := ExtendedBordismB.exists_extendedGluing M W
    obtain ⟨q, hq⟩ := Export.exists_skeinModule_toStateSpace hp
      (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) X
    have hK : ((K.map j₁ : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
        Set X.toBordismB.carrier) = j₁ '' (K : Set M.toBordismB.carrier) :=
      FramedLink.coe_map h.1.contMDiff_left h.1.injective_left h.1.preserves_left K
    have hd : Disjoint (range j₂) ((K.map j₁ : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
        Set X.toBordismB.carrier) := by
      obtain ⟨n, b, -, hb, hi⟩ := M.toBordismB.exists_bands_interior K
      rw [hK, hb, disjoint_left]
      rintro _ ⟨w, rfl⟩ ⟨_, ⟨i, s, t, ht, rfl⟩, hmw⟩
      obtain ⟨y, hy, -⟩ := (h.1.eq_iff _ _).1 hmw
      exact (ExtendedBordismB.notMem_seam M.toBordismB (hi i (s, t))).2
        ((BordismB.IsGluing.mem_outSeam_iff _ _).2 ⟨y, hy⟩)
    refine ⟨q.comp (SkeinModule.unionRight W.toBordismB.orientation X.toBordismB.orientation ℂ A j₂
      (K.map j₁)), fun L => ?_⟩
    rw [LinearMap.comp_apply, SkeinModule.unionRight_mk h.1.contMDiff_right h.1.injective_right
      h.1.preserves_right hd, hq]
    refine theory_linkMap_mk hp hA h ?_
    rw [FramedLink.coe_map_union h.1.contMDiff_right h.1.injective_right h.1.preserves_right L hd,
      hK, union_comm]

/-- The linear map from the skein module of an extended bordism `W` from `S` to `S'` to the linear
maps from `V_p(S)` to `V_p(S')`: the class of a framed link goes to the map of `W` with this
link. -/
def skeinMap (W : ExtendedBordismB S S') : SkeinModule W.toBordismB.orientation ℂ A →ₗ[ℂ]
    (StateSpace p A S →ₗ[ℂ] StateSpace p A S') :=
  SkeinModule.lift W.toBordismB.orientation ℂ A ((theory hp hA).linkMap W)
    (fun L L' h => LinearMap.ext fun v => by
      obtain ⟨f, hf⟩ := exists_linkMap_apply_eq hp hA W v
      rw [hf, hf, SkeinModule.mk_eq_of_isotopic _ _ _ h])
    (fun Lp L0 Li h => LinearMap.ext fun v => by
      obtain ⟨f, hf⟩ := exists_linkMap_apply_eq hp hA W v
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hf, hf, hf,
        SkeinModule.mk_skeinTriple _ _ _ h, map_add, map_smul, map_smul])
    (fun L L' h => LinearMap.ext fun v => by
      obtain ⟨f, hf⟩ := exists_linkMap_apply_eq hp hA W v
      rw [LinearMap.neg_apply, LinearMap.smul_apply, hf, hf,
        SkeinModule.mk_trivialUnion _ _ _ h, map_neg, map_smul])

/-- The linear map of a bordism sends the class of a framed link to the map of the bordism with
this link. -/
theorem skeinMap_mk (W : ExtendedBordismB S S')
    (L : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    skeinMap hp hA W (SkeinModule.mk W.toBordismB.orientation ℂ A L) =
      (theory hp hA).linkMap W L :=
  SkeinModule.lift_mk ..

end FurtherNotions.QuantumAction
