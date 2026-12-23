/-
Surgeries on circles in four-dimensional bordisms.
-/
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.Bordism.StableInvariance.Sum

/-!
# Surgeries on circles

A bordism is surgered on a circle by exchanging a tube `ℝ³ × S¹` about the circle with a tube
`S² × ℝ²` about a sphere, the complements of the two cores being identified so that the ends are
fixed and the meridians are swapped.

## Main definitions

* `BordismB.HandleCalculus.IsCircleSurgery W W₁`: `W₁` is `W` surgered on a circle.
* `BordismB.HandleCalculus.IsSurgeries r W V`: `V` is `W` after `r` surgeries on circles.

## Main results

* `BordismB.HandleCalculus.IsCircleSurgery.connectedSpace`: surgery on a circle keeps connectedness.
* `BordismB.HandleCalculus.IsSurgeries.trans`: surgeries in succession.
* `BordismB.HandleCalculus.IsSurgeries.bendIn`: bending the source commutes with surgeries.
-/

open Set Function Metric Manifold.CircleSurgery
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {A B : ClosedOrientedManifold 3} {W W₁ W₂ : BordismB A B}

/-- `W₁` is obtained from `W` by surgery on a circle: there are tubes about a circle in `W` and
about a sphere in `W₁` and a diffeomorphism of the complements of their cores which is the
identity on the ends and sends `(a, θ)` to `(a / ‖a‖, ‖a‖ θ)`. -/
def HandleCalculus.IsCircleSurgery (W W₁ : BordismB A B) : Prop :=
  ∃ (FT : EuclideanSpace ℝ (Fin 3) × Circle → W.carrier) (FP : sphere (0 : EuclideanSpace ℝ
      (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → W₁.carrier) (h : W.carrier → W₁.carrier),
    (IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ FT ∧ Injective FT ∧
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
        W.orientation FT) ∧
    (IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ FP ∧ Injective FP ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
        W₁.orientation FP) ∧
    (∀ w, w ∉ FT '' {p | p.1 = 0} → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h w ∧
      W.orientation.PreservesAt W₁.orientation h w) ∧
    InjOn h (FT '' {p | p.1 = 0})ᶜ ∧
    h '' (FT '' {p | p.1 = 0})ᶜ = (FP '' {q | q.2 = 0})ᶜ ∧
    (∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle, h (FT (a, θ)) =
      FP (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ)) ∧
    (∀ x, h (W.inEnd x) = W₁.inEnd x) ∧ ∀ y, h (W.outEnd y) = W₁.outEnd y

/-- A surgered bordism may be replaced by an equivalent one. -/
theorem HandleCalculus.IsCircleSurgery.of_equiv_right (h : HandleCalculus.IsCircleSurgery W W₁) (e
    : W₁.Equiv W₂) :
    HandleCalculus.IsCircleSurgery W W₂ := by
  obtain ⟨φ, hφ, hin, hout⟩ := exists_boundary_fix e
  obtain ⟨FT, FP, g, hT, ⟨hPd, hPi, hPo⟩, hg, hgi, him, htube, hgin, hgout⟩ := h
  refine ⟨FT, φ ∘ FP, φ ∘ g, hT, ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (hPd q)
      (φ.isLocalDiffeomorph _), φ.injective.comp hPi, fun q =>
        Manifold.Orientation.PreservesAt.comp (hφ _) (hPo q)
          (φ.contMDiff.mdifferentiableAt (by simp))
          ((hPd q).contMDiffAt.mdifferentiableAt (by simp))⟩, fun w hw => ?_,
    φ.injective.comp_injOn hgi, ?_, fun a ha θ => congrArg φ (htube a ha θ),
    fun x => (congrArg φ (hgin x)).trans (hin x), fun y => (congrArg φ (hgout y)).trans (hout y)⟩
  · exact ⟨IsLocalDiffeomorphAt.comp _ _ (hg w hw).1 (φ.isLocalDiffeomorph _),
      Manifold.Orientation.PreservesAt.comp (hφ _) (hg w hw).2
        (φ.contMDiff.mdifferentiableAt (by simp))
        ((hg w hw).1.contMDiffAt.mdifferentiableAt (by simp))⟩
  · rw [image_comp, him, image_comp φ FP, image_compl_eq (f := ⇑φ) φ.bijective]

/-- A bordism surgered on a circle may be replaced by an equivalent one. -/
theorem HandleCalculus.IsCircleSurgery.of_equiv_left (h : HandleCalculus.IsCircleSurgery W W₁) (e :
    W.Equiv W₂) :
    HandleCalculus.IsCircleSurgery W₂ W₁ := by
  obtain ⟨φ, hφ, hin, hout⟩ := exists_boundary_fix e
  obtain ⟨FT, FP, g, ⟨hTd, hTi, hTo⟩, hP, hg, hgi, him, htube, hgin, hgout⟩ := h
  have hcore : ∀ w, w ∉ (φ ∘ FT) '' {p | p.1 = 0} → φ.symm w ∉ FT '' {p | p.1 = 0} := by
    rintro w hw ⟨p, hp, he⟩
    exact hw ⟨p, hp, by simp [he]⟩
  refine ⟨φ ∘ FT, FP, g ∘ φ.symm, ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (hTd p)
      (φ.isLocalDiffeomorph _), φ.injective.comp hTi, fun p =>
        Manifold.Orientation.PreservesAt.comp (hφ _) (hTo p)
          (φ.contMDiff.mdifferentiableAt (by simp))
          ((hTd p).contMDiffAt.mdifferentiableAt (by simp))⟩, hP, fun w hw => ?_,
    fun x hx y hy hxy => φ.symm.injective (hgi (hcore x hx) (hcore y hy) hxy), ?_,
    fun a ha θ => ?_, fun x => ?_, fun y => ?_⟩
  · exact ⟨IsLocalDiffeomorphAt.comp _ _ (φ.symm.isLocalDiffeomorph w) (hg _ (hcore w hw)).1,
      Manifold.Orientation.PreservesAt.comp (hg _ (hcore w hw)).2 (hφ.diffeomorph_symm w)
        ((hg _ (hcore w hw)).1.contMDiffAt.mdifferentiableAt (by simp))
        (φ.symm.contMDiff.mdifferentiableAt (by simp))⟩
  · have h1 : φ.symm '' ((φ ∘ FT) '' {p | p.1 = 0})ᶜ = (FT '' {p | p.1 = 0})ᶜ := by
      rw [image_compl_eq (f := ⇑φ.symm) φ.symm.bijective, ← image_comp]
      exact congrArg compl (image_congr fun p _ => φ.symm_apply_apply (FT p))
    rw [image_comp, h1, him]
  · simpa using htube a ha θ
  · show g (φ.symm (W₂.inEnd x)) = _
    rw [← hin x, φ.symm_apply_apply, hgin]
  · show g (φ.symm (W₂.outEnd y)) = _
    rw [← hout y, φ.symm_apply_apply, hgout]

/-- Surgery on a circle keeps connectedness. -/
theorem HandleCalculus.IsCircleSurgery.connectedSpace [ConnectedSpace W.carrier] (h :
    HandleCalculus.IsCircleSurgery W W₁) :
    ConnectedSpace W₁.carrier := by
  obtain ⟨FT, FP, g, ⟨hTd, -, -⟩, ⟨hPd, -, -⟩, hg, -, him, htube, -, -⟩ := h
  set C : Set W.carrier := FT '' {p | p.1 = 0}
  let s₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hC : IsOpen Cᶜ := by
    have : {p : EuclideanSpace ℝ (Fin 3) × Circle | p.1 = 0} =
        ({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ univ := by
      ext p; simp
    simp only [C, this]
    exact ((isCompact_singleton.prod isCompact_univ).image
      hTd.contMDiff.continuous).isClosed.isOpen_compl
  have hgc : ContinuousOn g Cᶜ := fun w hw => (hg w hw).1.contMDiffAt.continuousAt.continuousWithinAt
  have hFP : IsPreconnected (range FP) := by
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.connectedSpace (isConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)) 0
        zero_le_one)
    exact isPreconnected_range hPd.contMDiff.continuous
  have key : ∀ O : Set W₁.carrier, IsClopen O → range FP ⊆ O → O = univ := by
    intro O hO hPO
    have hTO : ∀ w ∈ range FT, w ∉ C → g w ∈ O := by
      rintro _ ⟨⟨a, θ⟩, rfl⟩ hw
      rw [htube a (fun ha => hw ⟨(a, θ), ha, rfl⟩) θ]
      exact hPO (mem_range_self _)
    have hcl : IsClopen (Cᶜ ∩ g ⁻¹' O ∪ range FT) := by
      refine ⟨⟨?_⟩, (hgc.isOpen_inter_preimage hC hO.2).union hTd.isOpen_range⟩
      convert hgc.isOpen_inter_preimage hC hO.1.isOpen_compl using 1
      ext w
      simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_preimage, not_and]
      exact ⟨fun ⟨h1, h2⟩ => have hw : w ∉ C := fun hw => h2 (image_subset_range _ _ hw)
          ⟨hw, h1 hw⟩, fun ⟨h1, h2⟩ => ⟨fun _ => h2, fun h3 => h2 (hTO w h3 h1)⟩⟩
    rcases isClopen_iff.1 hcl with h0 | h1
    · exact absurd h0 (nonempty_iff_ne_empty.1 ⟨FT (0, 1), Or.inr (mem_range_self _)⟩)
    · refine eq_univ_of_forall fun y => ?_
      by_cases hy : y ∈ FP '' {q | q.2 = 0}
      · exact hPO (image_subset_range _ _ hy)
      obtain ⟨w, hw, rfl⟩ := him.symm.subset hy
      rcases h1.symm.subset (mem_univ w) with h2 | h2
      exacts [h2.2, hTO w h2 hw]
  have : Nonempty W₁.carrier := ⟨FP (s₀, 0)⟩
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun O hO => ?_,
           toNonempty := inferInstance }
  by_cases hs : FP (s₀, 0) ∈ O
  · exact Or.inr (key O hO (hFP.subset_isClopen hO ⟨_, mem_range_self _, hs⟩))
  · exact Or.inl (compl_univ_iff.1
      (key Oᶜ hO.compl (hFP.subset_isClopen hO.compl ⟨_, mem_range_self _, hs⟩)))

/-- `V` is obtained from `W` by `r` surgeries on circles, up to equivalence. -/
def HandleCalculus.IsSurgeries : ℕ → BordismB A B → BordismB A B → Prop
  | 0, W, V => W.Equiv V
  | r + 1, W, V => ∃ X, HandleCalculus.IsCircleSurgery W X ∧ HandleCalculus.IsSurgeries r X V

/-- One surgery. -/
theorem HandleCalculus.IsCircleSurgery.isSurgeries (h : HandleCalculus.IsCircleSurgery W W₁) :
    HandleCalculus.IsSurgeries 1 W W₁ :=
  ⟨W₁, h, Equiv.refl W₁⟩

/-- The bordism to be surgered may be replaced by an equivalent one. -/
theorem HandleCalculus.IsSurgeries.of_equiv_left :
    ∀ {r : ℕ} {W W' V : BordismB A B}, HandleCalculus.IsSurgeries r W V → W.Equiv W' →
        HandleCalculus.IsSurgeries r W' V
  | 0, _, _, _, h, e => Equiv.trans (Equiv.symm e) h
  | _ + 1, _, _, _, ⟨X, hX, h⟩, e => ⟨X, hX.of_equiv_left e, h⟩

/-- Surgeries in succession. -/
theorem HandleCalculus.IsSurgeries.trans : ∀ {r s : ℕ} {U V W : BordismB A B},
    HandleCalculus.IsSurgeries r U V → HandleCalculus.IsSurgeries s V W →
        HandleCalculus.IsSurgeries (r + s) U W
  | 0, s, _, _, _, h, h' => by
    rw [Nat.zero_add]
    exact h'.of_equiv_left (Equiv.symm h)
  | r + 1, s, _, _, _, ⟨X, hX, h⟩, h' => by
    rw [Nat.add_right_comm]
    exact ⟨X, hX, h.trans h'⟩

/-- Surgeries keep connectedness. -/
theorem HandleCalculus.IsSurgeries.connectedSpace :
    ∀ {r : ℕ} {W V : BordismB A B} [ConnectedSpace W.carrier],
      HandleCalculus.IsSurgeries r W V → ConnectedSpace V.carrier
  | 0, W, V, _, h => by
    obtain ⟨φ, -, -, -⟩ := exists_boundary_fix (show W.Equiv V from h)
    exact φ.toHomeomorph.surjective.connectedSpace φ.toHomeomorph.continuous
  | _ + 1, _, _, _, ⟨_, hX, h⟩ =>
    have := hX.connectedSpace
    h.connectedSpace

/-- Bending the source commutes with surgery on a circle. -/
theorem HandleCalculus.IsCircleSurgery.bendIn (h : HandleCalculus.IsCircleSurgery W W₁) :
    HandleCalculus.IsCircleSurgery W.bendIn W₁.bendIn := by
  obtain ⟨FT, FP, g, hT, hP, hg, hgi, him, htube, hin, hout⟩ := h
  refine ⟨FT, FP, g, hT, hP, hg, hgi, him, htube, fun x => isEmptyElim x, ?_⟩
  rintro (b | a)
  · exact hout b
  · exact hin a

/-- Bending the source commutes with surgeries. -/
theorem HandleCalculus.IsSurgeries.bendIn :
    ∀ {r : ℕ} {W V : BordismB A B}, HandleCalculus.IsSurgeries r W V → HandleCalculus.IsSurgeries r
        W.bendIn V.bendIn
  | 0, _, _, h => Equiv.bendIn h
  | _ + 1, _, _, ⟨X, hX, h⟩ => ⟨X.bendIn, hX.bendIn, h.bendIn⟩

end BordismB
