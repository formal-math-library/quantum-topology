/-
Manifolds which become one after sums with even simply connected manifolds are stably diffeomorphic.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.PartOne
import Canon.Lemmas.Bordism.SumSignature
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Main
import Canon.Lemmas.Manifold.SignatureDiffeomorph

/-!
# Sums with even simply connected manifolds

Let `M` and `N` be connected closed four-manifolds with the same Euler characteristic and signature.
If a stabilisation of `M` is a sum of `N` and of a simply connected manifold with an even form, then
`M` and `N` are stably diffeomorphic: the second summand has the invariants of a sum of copies of
`S² × S²`.

## Main results

* `HandleCalculus.Gompf.isStablyDiffeomorphic_of_isInteriorSum`.
-/

open AlgebraicTopology Manifold Metric
open BordismB (IsInteriorSum IsSphereProductSum)
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N X S V V' M₁ : ClosedFour} {k m : ℕ}

/-- The summands of an interior sum of closed manifolds may be exchanged. -/
theorem isInteriorSum_swap (h : IsInteriorSum M S V) : IsInteriorSum S M V :=
  let ⟨_, _, _, _, _, hd⟩ := h.exists_sumData
  (sumData_swap hd).isInteriorSum

/-- Stabilisations of connected manifolds are unique. -/
theorem stabilisation_unique [ConnectedSpace M.carrier] (h : BordismB.IsStabilisation k M V)
    (h' : BordismB.IsStabilisation k M V') : V.Equiv V' := by
  induction k generalizing V V' with
  | zero => exact (BordismB.Equiv.symm h).trans h'
  | succ k ih =>
    obtain ⟨U, hU, S, ψ, hψ, hs⟩ := h
    obtain ⟨U', hU', hs'⟩ := h'
    have := hU'.connectedSpace
    have := connectedSpace_of_sphereProduct ψ
    obtain ⟨_, _, _, _, hd⟩ := hs'.exists_sumData_model ψ hψ
    exact interiorSum_unique (hs.of_equiv_left (ih hU hU')) hd.isInteriorSum

/-- A stabilisation of a sum is the sum with a stabilisation. -/
theorem exists_isStabilisation_of_isInteriorSum [ConnectedSpace S.carrier] [ConnectedSpace M.carrier]
    (h : IsInteriorSum M S V) (hV : BordismB.IsStabilisation m V V') :
    ∃ S', BordismB.IsStabilisation m S S' ∧ IsInteriorSum M S' V' := by
  induction m generalizing V' with
  | zero => exact ⟨S, BordismB.Equiv.refl S, h.of_equiv_right hV⟩
  | succ m ih =>
    obtain ⟨U, hU, T, ψ, hψ, hT⟩ := hV
    obtain ⟨S₁, hS₁, h₁⟩ := ih hU
    have := hS₁.connectedSpace
    have := connectedSpace_of_sphereProduct ψ
    obtain ⟨S', hS', h'⟩ := interiorSum_comm h₁ hT
    exact ⟨S', ⟨S₁, hS₁, T, ψ, hψ, hS'⟩, h'⟩

/-- Stabilising changes all signatures by the same number. -/
theorem exists_signature_stabilisation (k : ℕ) : ∃ t : ℤ, ∀ {W V : ClosedFour},
    BordismB.IsStabilisation k W V → ∀ s s', IsSignature 1 W.orientation s →
      IsSignature 1 V.orientation s' → s' = s + t := by
  obtain ⟨t₀, ht₀, -⟩ := existsUnique_isSignature (k := 1) (by simp)
    ((sphereOrientation 2).prod (sphereOrientation 2))
  refine ⟨k * t₀, fun {W V} h => ?_⟩
  induction k generalizing V with
  | zero =>
    intro s s' hs hs'
    obtain ⟨φ, hφ, -⟩ := h
    simpa using hs'.eq_of_compactSpace (hs.map_diffeomorph φ hφ rfl)
  | succ k ih =>
    intro s s' hs hs'
    obtain ⟨U, hU, T, ψ, hψ, hT⟩ := h
    obtain ⟨u, hu, -⟩ := existsUnique_isSignature (k := 1) (by simp) U.orientation
    rw [hT.isSignature_eq_add hu (ht₀.map_diffeomorph ψ.symm hψ.diffeomorph_symm (by simp)) hs',
      ih hU s u hs hu]
    push_cast
    ring

/-- The form of a copy of `S² × S²` is even. -/
theorem hasEvenForm_of_sphereProduct {T : ClosedFour}
    (ψ : T.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hψ : T.orientation.Preserves ((sphereOrientation 2).prod (sphereOrientation 2)) ψ) :
    SimplyConnectedSpace T.carrier ∧ HasEvenForm T := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := SimplyConnectedSpace.prod
  have hT : SimplyConnectedSpace T.carrier := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have := simplyConnectedSpace_sphereFour
  obtain ⟨V, hV⟩ := BordismB.exists_isSphereProductSum_sphere
  obtain ⟨_, _, _, _, hd⟩ := hV.exists_sumData_model ψ hψ
  have hev : HasEvenForm (BordismB.sphere 3) := fun Q _ x => by
    have := subsingleton_homology_sphereFour
    rw [Subsingleton.elim x 0]
    simp
  exact ⟨hT, not_not.1 fun h => not_hasEvenForm_of_sum hd.isInteriorSum (Or.inr h)
    (hev.sphereProductSum hV)⟩

/-- **Sums with even simply connected manifolds.**  If a stabilisation of `M` is the sum of `N` and
of a simply connected manifold with an even form, then `M` and `N` are stably diffeomorphic. -/
theorem isStablyDiffeomorphic_of_isInteriorSum [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    [SimplyConnectedSpace X.carrier] (hM : BordismB.IsStabilisation k M M₁)
    (hX : IsInteriorSum X N M₁) (hev : HasEvenForm X)
    (hχ : eulerCharacteristic M.carrier = eulerCharacteristic N.carrier)
    (hσ : ∀ s, IsSignature 1 M.orientation s ↔ IsSignature 1 N.orientation s) :
    M.IsStablyDiffeomorphic N := by
  have hsig : ∀ W : ClosedFour, ∃! s : ℤ, IsSignature 1 W.orientation s := fun W =>
    existsUnique_isSignature (k := 1) (by simp) W.orientation
  -- one more copy of `S² × S²`
  have := hM.connectedSpace
  obtain ⟨x, hx⟩ := exists_isInteriorPoint M₁
  obtain ⟨M₂, hM₂, -⟩ := exists_stabilisation hx 1
  obtain ⟨X₂, hX₂, hXN⟩ := exists_isStabilisation_of_isInteriorSum (isInteriorSum_swap hX) hM₂
  have := simplyConnectedSpace_stabilisation hX₂
  have hev₂ : HasEvenForm X₂ := (hasEvenForm_stabilisation_iff hX₂).2 hev
  have hMk := stabilisation_add hM hM₂
  -- a sum of copies of `S² × S²` with the same invariants
  obtain ⟨y, hy⟩ := exists_isInteriorPoint N
  obtain ⟨N₁, T, ψ, hψ, hT⟩ := BordismB.exists_isSphereProductSum N hy
  obtain ⟨_, hevT⟩ := hasEvenForm_of_sphereProduct ψ hψ
  have := hT.connectedSpace
  obtain ⟨z, hz⟩ := exists_isInteriorPoint N₁
  obtain ⟨N₂, hN₂, -⟩ := exists_stabilisation hz k
  obtain ⟨Y, hY, hYN⟩ := exists_isStabilisation_of_isInteriorSum (isInteriorSum_swap hT) hN₂
  have := simplyConnectedSpace_stabilisation hY
  have hevY : HasEvenForm Y := (hasEvenForm_stabilisation_iff hY).2 hevT
  have hNk : BordismB.IsStabilisation (k + 1) N N₂ := by
    rw [add_comm]
    exact stabilisation_add ⟨N, BordismB.Equiv.refl N, T, ψ, hψ, hT⟩ hN₂
  have hXY : X₂.IsStablyDiffeomorphic Y := by
    refine isStablyDiffeomorphic_of_eulerChar_eq_of_signature_eq isPlanesStable_of_simplyConnected
      isPlanesStable_of_simplyConnected ?_ (fun t => ?_) (iff_of_true hev₂ hevY)
      fun _ _ _ _ _ h => h.isStablyDiffeomorphic
    · linarith [hXN.eulerCharacteristic_add_two, hYN.eulerCharacteristic_add_two,
        hMk.eulerCharacteristic_eq, hNk.eulerCharacteristic_eq]
    · obtain ⟨d, hd⟩ := exists_signature_stabilisation (k + 1)
      obtain ⟨a, ha, -⟩ := hsig M
      obtain ⟨b, hb, hb'⟩ := hsig X₂
      obtain ⟨c, hc, hc'⟩ := hsig Y
      obtain ⟨p, hp, -⟩ := hsig M₂
      obtain ⟨q, hq, -⟩ := hsig N₂
      have h1 := hd hMk a p ha hp
      have h2 := hd hNk a q ((hσ a).1 ha) hq
      have h3 := hXN.isSignature_eq_add hb ((hσ a).1 ha) hp
      have h4 := hYN.isSignature_eq_add hc ((hσ a).1 ha) hq
      obtain rfl : b = c := by linarith
      exact ⟨fun h => hb' t h ▸ hc, fun h => hc' t h ▸ hb⟩
  -- both sums with `N`, stabilised
  obtain ⟨n, X₃, Y₃, hX₃, hY₃, e⟩ := hXY
  have := hMk.connectedSpace
  have := hNk.connectedSpace
  obtain ⟨u, hu⟩ := exists_isInteriorPoint M₂
  obtain ⟨v, hv⟩ := exists_isInteriorPoint N₂
  obtain ⟨M₃, hM₃, -⟩ := exists_stabilisation hu n
  obtain ⟨N₃, hN₃, -⟩ := exists_stabilisation hv n
  obtain ⟨X₄, hX₄, hXM⟩ := exists_isStabilisation_of_isInteriorSum hXN hM₃
  obtain ⟨Y₄, hY₄, hYM⟩ := exists_isStabilisation_of_isInteriorSum hYN hN₃
  have := hY₄.connectedSpace
  exact ⟨k + 1 + n, M₃, N₃, stabilisation_add hMk hM₃, stabilisation_add hNk hN₃,
    interiorSum_unique (hXM.of_equiv_left ((stabilisation_unique hX₄ hX₃).trans
      (e.trans (stabilisation_unique hY₃ hY₄)))) hYM⟩

end HandleCalculus.Gompf
