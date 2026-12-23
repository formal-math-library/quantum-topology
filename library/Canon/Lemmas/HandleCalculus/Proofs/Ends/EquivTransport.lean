/-
Nodes and their crossings carried along equivalences of bordisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Arc
import Canon.Lemmas.HandleCalculus.Proofs.Ends.InteriorTransport

/-!
# Nodes carried along equivalences of bordisms

The crossings of a cut and the orbits to it are carried along by a diffeomorphism.  So an
equivalence of bordisms carries a node of a collared height, with its gradient and flow, to a node
of the image height, and a path read in the level of the node to one read in the image level.

## Main results

* `HandleCalculus.Cerf.crossPoint_map`: the crossing of an image;
* `HandleCalculus.Ends.orbitPath_map`: the orbit to the image level;
* `BordismB.exists_node_of_collars`: the image node in the interior of an equivalent bordism.
-/

noncomputable section

open Set Filter Function Topology Canon Canon.FlowHandle HandleCalculus HandleCalculus.Cerf
open scoped Manifold ContDiff

namespace HandleCalculus

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {φ : ℝ → M → M} {h : M → ℝ} {ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M'} {x : M}

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- The image of a crossed point is crossed. -/
theorem mem_crossed_map_iff :
    ψ x ∈ IsFlowCut.crossed (fun t y => ψ (φ t (ψ.symm y))) (h ∘ ψ.symm) ↔
      x ∈ IsFlowCut.crossed φ h := by
  simp [IsFlowCut.crossed]

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- The crossing time of an image. -/
theorem crossTime_map :
    IsFlowCut.crossTime (fun t y => ψ (φ t (ψ.symm y))) (h ∘ ψ.symm) (ψ x) =
      IsFlowCut.crossTime φ h x := by
  simp [IsFlowCut.crossTime]

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- The crossing of an image is the image of the crossing. -/
theorem Cerf.crossPoint_map :
    crossPoint (fun t y => ψ (φ t (ψ.symm y))) (h ∘ ψ.symm) (ψ x) = ψ (crossPoint φ h x) := by
  simp [crossPoint, crossTime_map]

/-- The orbit from an image to the image level is the image of the orbit. -/
theorem Ends.orbitPath_map {X : M → EuclideanSpace ℝ (Fin 4)}
    {X' : M' → EuclideanSpace ℝ (Fin 4)} (hφ : IsFlowOf φ X)
    (hφ' : IsFlowOf (fun t y => ψ (φ t (ψ.symm y))) X') (s : unitInterval) :
    Ends.orbitPath hφ' (h ∘ ψ.symm) (ψ x) s = ψ (Ends.orbitPath hφ h x s) := by
  change ψ (φ (-((s : ℝ) * IsFlowCut.crossTime (fun t y => ψ (φ t (ψ.symm y)))
    (h ∘ ψ.symm) (ψ x))) (ψ.symm (ψ x))) = ψ (φ (-((s : ℝ) * IsFlowCut.crossTime φ h x)) x)
  rw [crossTime_map, ψ.symm_apply_apply]

end HandleCalculus

namespace BordismB

variable {M N : ClosedOrientedManifold 3} [Nonempty M.carrier] [Nonempty N.carrier]
  {W W' : BordismB M N} {φ : W.carrier ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier} {ε : ℝ}
  {U U' : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] [TopologicalSpace U'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U']
  [IsManifold (𝓡 4) ∞ U'] {ι : U → W.carrier} {ι' : U' → W'.carrier}
  {E : Ends 4 U} {E' : Ends 4 U'}

/-- **The image node.**  An equivalence of bordisms carries a node of a collared height to a node
of the image height in any model of the interior. -/
theorem exists_node_of_collars (hι : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ ι)
    (he : IsOpenEmbedding ι) (hr : range ι = (𝓡∂ 4).interior W.carrier)
    (hι' : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ ι') (he' : IsOpenEmbedding ι')
    (hr' : range ι' = (𝓡∂ 4).interior W'.carrier) (hε : 0 < ε)
    (hin : ∀ p, p.1.1 0 < ε → φ (W.inCollar p) = W'.inCollar p)
    (hout : ∀ p, p.1.1 0 < ε → φ (W.outCollar p) = W'.outCollar p)
    (hE : IsCollarField W ι E.field)
    (hT : ∀ (f : W.carrier → ℝ) (δ : ℝ) (A B : Set W.carrier),
      IsAdaptedMorseFunction (𝓡∂ 4) f A B → IsCollaredHeight W f δ →
        E.IsMorse fun u => endCoord (f (ι u)))
    (hE' : IsCollarField W' ι' E'.field)
    (hT' : ∀ (f : W'.carrier → ℝ) (δ : ℝ) (A B : Set W'.carrier),
      IsAdaptedMorseFunction (𝓡∂ 4) f A B → IsCollaredHeight W' f δ →
        E'.IsMorse fun u => endCoord (f (ι' u)))
    {f : W.carrier → ℝ} {A B : Set W.carrier} (hf : IsAdaptedMorseFunction (𝓡∂ 4) f A B)
    {X : U → EuclideanSpace ℝ (Fin 4)} {θ : ℝ → U → U} {Nd : Node U}
    (hX : E.IsGradient (fun u => endCoord (f (ι u))) X) (hN : IsFieldNode X θ Nd)
    (hs : E.IsStdCut Nd.cut) :
    ∃ Φ : U ≃ₘ⟮𝓡 4, 𝓡 4⟯ U', (∀ u, ι' (Φ u) = φ (ι u)) ∧
      E'.IsGradient (fun y => endCoord (f (φ.symm (ι' y)))) (Canon.fieldImage Φ X) ∧
      IsFieldNode (Canon.fieldImage Φ X) (fun t y => Φ (θ t (Φ.symm y))) (Nd.map Φ) ∧
      E'.IsStdCut (Nd.map Φ).cut := by
  obtain ⟨Φ, hΦ⟩ := exists_interior_diffeomorph φ hι he hr hι' he' hr'
  have hA := agree_map_of_collars hι he hr hι' hΦ hε hin hout hE hT hE' hT'
  have heq : (fun u => endCoord (f (ι u))) ∘ Φ.symm =
      fun y => endCoord (f (φ.symm (ι' y))) := funext fun y => by
    simp only [comp_apply]
    conv_rhs => rw [← Φ.apply_symm_apply y, hΦ, φ.symm_apply_apply]
  exact ⟨Φ, hΦ, heq ▸ hA.isGradient (hX.map (isMorseFunction_endCoord_comp hι hf).1),
    hN.map Φ, hA.isStdCut hs.image⟩

end BordismB

end
