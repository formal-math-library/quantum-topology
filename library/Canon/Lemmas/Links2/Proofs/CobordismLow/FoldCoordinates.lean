import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.FoldPoint
import Canon.Published2.PlaneMap.FoldCoordinates

/-!
# Fold coordinates of families of maps to the plane

The proofs have fold coordinates `(X, Y)` for families of maps `(T₀, T₁)` of the plane to itself:
the maps take the form `(X, m(X) ± Y²)`. The official fold coordinates of one map have the two
functions and the two coordinates in the other order. The coordinates of the proofs are smooth
families of official ones.

## Main results

* `Published2.Links.CobordismLow.isFoldCoordinates_iff`: families whose members meet the fold line.
* `Published2.Links.CobordismLow.isFoldCoordinates_iff_const`: constant families, that is, one map.
-/

open Set Canon.Bordism
open scoped Manifold ContDiff Topology
open _root_.CobordismLow.DimensionTwo (IsFoldCoordinates)

noncomputable section

namespace Published2.Links.CobordismLow

variable {P : Type} [TopologicalSpace P] {T₀ T₁ : (ℝ × ℝ) × P → ℝ}
  {Ψ : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P)} {ε : ℤˣ} {m : ℝ × P → ℝ} {L : Set (ℝ × P)}

/-- The coordinates `(Y, X)` of the plane that a family of coordinates `(X, Y)` gives at the
parameter `p`. -/
def memberCoordinates (Ψ : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P))
    (hΨ : ∀ q ∈ Ψ.source, (Ψ q).2 = q.2) (p : P) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  have h₁ {e : ℝ × ℝ} (he : (e, p) ∈ Ψ.source) : ((Ψ (e, p)).1, p) = Ψ (e, p) :=
    Prod.ext rfl (hΨ _ he).symm
  have h₂ {y : ℝ × ℝ} (hy : (y, p) ∈ Ψ.target) : ((Ψ.symm (y, p)).1, p) = Ψ.symm (y, p) :=
    Prod.ext rfl ((congrArg Prod.snd (Ψ.right_inv hy)).symm.trans (hΨ _ (Ψ.map_target hy)))
  { toFun := fun e ↦ (Ψ (e, p)).1.swap
    invFun := fun y ↦ (Ψ.symm (y.swap, p)).1
    source := {e | (e, p) ∈ Ψ.source}
    target := {y | (y.swap, p) ∈ Ψ.target}
    map_source' := fun e he ↦ by simpa [h₁ he] using Ψ.map_source he
    map_target' := fun y hy ↦ by simpa [h₂ hy] using Ψ.map_target hy
    left_inv' := fun e he ↦ by simp [h₁ he, Ψ.left_inv he]
    right_inv' := fun y hy ↦ by simp [h₂ hy, Ψ.right_inv hy]
    open_source := Ψ.open_source.preimage (by fun_prop)
    open_target := Ψ.open_target.preimage (by fun_prop)
    continuousOn_toFun := (continuous_swap.comp continuous_fst).comp_continuousOn
      (Ψ.continuousOn.comp (by fun_prop) fun _ h ↦ h)
    continuousOn_invFun := continuous_fst.comp_continuousOn
      (Ψ.continuousOn_symm.comp (by fun_prop) fun _ h ↦ h) }

/-- Exchanging the coordinates of the plane is smooth. -/
theorem contDiff_swap : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
  contDiff_snd.prodMk contDiff_fst

/-- Fold coordinates of a family give official fold coordinates of each member of the family, at
all its points on the fold line. -/
theorem isFoldCoordinates_memberCoordinates (h : IsFoldCoordinates T₀ T₁ Ψ (ε : ℤ) m L) {x : ℝ × ℝ}
    {p : P} (hx : (x, p) ∈ Ψ.source) (h0 : (Ψ (x, p)).1.2 = 0) :
    PlaneMap.IsFoldCoordinates 𝓘(ℝ, ℝ × ℝ) (fun e ↦ (T₁ (e, p), T₀ (e, p))) x ε
      (fun t ↦ m (t, p)) (memberCoordinates Ψ h.snd_apply p) where
  isLocalDiffeomorphOn z :=
    ⟨{ (memberCoordinates Ψ h.snd_apply p).toPartialEquiv with
      open_source := (memberCoordinates Ψ h.snd_apply p).open_source
      open_target := (memberCoordinates Ψ h.snd_apply p).open_target
      contMDiffOn_toFun := ContDiffOn.contMDiffOn fun e he ↦
        (contDiff_swap.contDiffAt.comp e (h.smooth.1 _ he)).contDiffWithinAt
      contMDiffOn_invFun := ContDiffOn.contMDiffOn fun y hy ↦
        (ContDiffAt.comp (g := fun e ↦ (Ψ.symm (e, p)).1) y (h.smooth_symm.1 (y.swap, p) hy)
          contDiff_swap.contDiffAt).contDiffWithinAt }, z.2, fun _ _ ↦ rfl⟩
  mem_source := hx
  fst_eq_zero := h0
  contDiffOn := by
    rintro _ ⟨y, hy, rfl⟩
    have hq := (memberCoordinates Ψ h.snd_apply p).map_target hy
    have hT := (h.fst_apply _ hq).symm.trans
      (congrArg Prod.snd ((memberCoordinates Ψ h.snd_apply p).right_inv hy))
    exact (h.smooth_value.1 _ (hT ▸ h.mapsTo _ hq)).contDiffWithinAt
  eq_normalForm := fun e he ↦ by
    have h1 := h.fst_apply _ he
    exact Prod.ext ((h.eq _ he).trans (by rw [← h1, add_comm]; rfl)) h1.symm

/-- Let `Ψ` be a family of coordinates of the plane and `m` a family of functions, both smooth and
depending continuously on the parameter, such that each member of `Ψ` meets the line `Y = 0`. Then
`Ψ` are fold coordinates in the sense of the proofs exactly when each member is so officially, at
all its points on this line. -/
theorem isFoldCoordinates_iff (hΨ : ∀ q ∈ Ψ.source, (Ψ q).2 = q.2)
    (hs : IsSmoothAlongFibres (fun q ↦ (Ψ q).1) Ψ.source)
    (hs' : IsSmoothAlongFibres (fun y ↦ (Ψ.symm y).1) Ψ.target) (hL : IsOpen L)
    (hT : ∀ q ∈ Ψ.source, (T₀ q, q.2) ∈ L) (hm : IsSmoothAlongFibres m L)
    (h0 : ∀ q ∈ Ψ.source, ∃ x, (x, q.2) ∈ Ψ.source ∧ (Ψ (x, q.2)).1.2 = 0) :
    IsFoldCoordinates T₀ T₁ Ψ (ε : ℤ) m L ↔ ∀ x p, (x, p) ∈ Ψ.source → (Ψ (x, p)).1.2 = 0 →
      PlaneMap.IsFoldCoordinates 𝓘(ℝ, ℝ × ℝ) (fun e ↦ (T₁ (e, p), T₀ (e, p))) x ε
        (fun t ↦ m (t, p)) (memberCoordinates Ψ hΨ p) := by
  refine ⟨fun h x p ↦ isFoldCoordinates_memberCoordinates h, fun h ↦ ?_⟩
  have key (q) (hq : q ∈ Ψ.source) : (T₁ q, T₀ q) =
      (((ε : ℤ) : ℝ) * (Ψ q).1.2 ^ 2 + m ((Ψ q).1.1, q.2), (Ψ q).1.1) := by
    obtain ⟨x, hx, hx0⟩ := h0 q hq
    exact (h x q.2 hx hx0).eq_normalForm q.1 hq
  have h1 (q) (hq : q ∈ Ψ.source) : (Ψ q).1.1 = T₀ q := (congrArg Prod.snd (key q hq)).symm
  refine ⟨hΨ, h1, hs, hs', hL, hT, hm, fun q hq ↦ ?_⟩
  rw [← h1 q hq, add_comm]
  exact congrArg Prod.fst (key q hq)

/-- A smooth function on an open set as a constant family. -/
theorem isSmoothAlongFibres_fst {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) : IsSmoothAlongFibres (fun q : E × P ↦ g q.1) (U ×ˢ univ) := by
  refine ⟨fun q hq ↦ hg.contDiffAt (hU.mem_nhds hq.1), fun i q hq ↦ ?_⟩
  have h := ((hg.contDiffAt (hU.mem_nhds hq.1)).iteratedFDeriv_right (m := 0) (i := i)
    ((zero_add _).trans_le (mod_cast le_top))).continuousAt
  exact (h.comp continuousAt_fst).continuousWithinAt

/-- Coordinates `κ` of the plane are official fold coordinates of the map `f` at the point `x`
exactly when `x` lies on the fold line and the constant family of the coordinates `κ`, in the other
order, are fold coordinates for the constant family of `f` in the sense of the proofs. -/
theorem isFoldCoordinates_iff_const [Nonempty P] {f : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ} {γ : ℝ → ℝ}
    {κ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} :
    PlaneMap.IsFoldCoordinates 𝓘(ℝ, ℝ × ℝ) f x ε γ κ ↔ x ∈ κ.source ∧ (κ x).1 = 0 ∧
      IsFoldCoordinates (fun q ↦ (f q.1).2) (fun q ↦ (f q.1).1)
        ((κ.trans (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph).prod (.refl P)) (ε : ℤ)
        (fun y ↦ γ y.1) ((Prod.snd '' κ.target) ×ˢ univ) := by
  constructor
  · intro h
    have hsrc (q : (ℝ × ℝ) × P) (hq : q ∈ ((κ.trans (Homeomorph.prodComm ℝ
        ℝ).toOpenPartialHomeomorph).prod (.refl P)).source) : q.1 ∈ κ.source := by simpa using hq
    have hopen : IsOpen (Prod.snd '' κ.target) := isOpenMap_snd _ κ.open_target
    have hκ : ContDiffOn ℝ ∞ κ κ.source :=
      contMDiffOn_iff_contDiffOn.1 h.isLocalDiffeomorphOn.contMDiffOn
    have hκ' : ContDiffOn ℝ ∞ κ.symm κ.target := fun y hy ↦ by
      have hs := κ.map_target hy
      have hc := hκ.contDiffAt (κ.open_source.mem_nhds hs)
      let D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
        (h.isLocalDiffeomorphOn ⟨κ.symm y, hs⟩).mfderivToContinuousLinearEquiv (by simp)
      have hD : (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ κ (κ.symm y) := mfderiv_eq_fderiv
      exact (κ.contDiffAt_symm hy (hD ▸ (hc.differentiableAt (by simp)).hasFDerivAt)
        hc).contDiffWithinAt
    refine ⟨h.mem_source, h.fst_eq_zero, fun _ _ ↦ rfl, fun q hq ↦ ?_, ?_, ?_,
      hopen.prod isOpen_univ, fun q hq ↦ ?_, isSmoothAlongFibres_fst hopen h.contDiffOn,
      fun q hq ↦ ?_⟩
    · exact (congrArg Prod.snd (h.eq_normalForm _ (hsrc q hq))).symm
    · exact (isSmoothAlongFibres_fst κ.open_source (contDiff_swap.comp_contDiffOn hκ)).mono
        fun q hq ↦ ⟨hsrc q hq, trivial⟩
    · refine (isSmoothAlongFibres_fst (κ.open_target.preimage continuous_swap)
        (hκ'.comp contDiff_swap.contDiffOn fun _ h ↦ h)).mono fun y hy ↦ ⟨?_, trivial⟩
      simpa using hy
    · exact ⟨⟨_, κ.map_source (hsrc q hq),
        (congrArg Prod.snd (h.eq_normalForm _ (hsrc q hq))).symm⟩, trivial⟩
    · rw [h.eq_normalForm _ (hsrc q hq)]
      exact add_comm _ _
  · rintro ⟨hx, h0, h⟩
    obtain ⟨p⟩ := ‹Nonempty P›
    have h' := isFoldCoordinates_memberCoordinates h (x := x) (p := p) (by simpa using hx) h0
    have e : memberCoordinates _ h.snd_apply p = κ :=
      OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
        (Set.ext fun _ ↦ by simp [memberCoordinates])
    rwa [e] at h'

end Published2.Links.CobordismLow
