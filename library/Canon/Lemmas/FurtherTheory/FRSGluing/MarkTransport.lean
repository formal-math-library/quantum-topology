/-
Marked points carried through maps of decorated surfaces.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutMarks
import Canon.Lemmas.FurtherTheory.FRSGluing.OrientedMaps

/-!
# Marked points carried through maps

Marked points given up to positive multiples of their framings can be carried through maps that keep
marked points, and they are seen in a disjoint union.  The framings at the poles of a hemisphere
are those of the half-turned hemisphere.

## Main results

* `FurtherTheory.FRSGluing.HasMark.map`, `FurtherTheory.FRSGluing.hasMark_inl_iff`.
* `FurtherTheory.FRSGluing.poleVec_comp_halfTurn`.
-/

open BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheory.FRSGluing

variable {C : Type u} {Γ Γ' S H : DecoratedSurface C} {x : Γ.surface.carrier} {b : Bool}
  {v : EuclideanSpace ℝ (Fin 2)} {U : C}

/-- A map that keeps marked points carries them to marked points. -/
theorem HasMark.map {g : Γ.surface.carrier → Γ'.surface.carrier}
    (hg : ∀ m ∈ Γ.marks, HasMark Γ' (g m.pt) m.positive (mfderiv (𝓡 2) (𝓡 2) g m.pt m.vec) m.colour)
    (h : HasMark Γ x b v U) : HasMark Γ' (g x) b (mfderiv (𝓡 2) (𝓡 2) g x v) U := by
  obtain ⟨m, hm, rfl, rfl, rfl, c, hc, hv⟩ := h
  obtain ⟨m', hm', e1, e2, e3, c', hc', hv'⟩ := hg m hm
  refine ⟨m', hm', e1, e2, e3, c' * c, mul_pos hc' hc, hv'.trans ?_⟩
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) g m.pt
  show c' • A m.vec = (c' * c) • A v
  rw [mul_smul, ← map_smul, hv]

/-- The marked points of the left summand of a disjoint union. -/
theorem hasMark_inl_iff {x : S.surface.carrier} :
    HasMark (S.sum H) (Sum.inl x) b v U ↔ HasMark S x b v U := by
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩, e, e2, e3, h⟩
    · exact ⟨m, hm, Sum.inl_injective e, e2, e3, h⟩
    · exact absurd (show (Sum.inr m.pt : S.surface.carrier ⊕ H.surface.carrier) = Sum.inl x from e)
        (by simp)
  · rintro ⟨m, hm, e, e2, e3, h⟩
    exact ⟨m.inl, Or.inl ⟨m, hm, rfl⟩, congrArg Sum.inl e, e2, e3, h⟩

/-- The marked points of the right summand of a disjoint union. -/
theorem hasMark_inr_iff {x : H.surface.carrier} :
    HasMark (S.sum H) (Sum.inr x) b v U ↔ HasMark H x b v U := by
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩, e, e2, e3, h⟩
    · exact absurd (show (Sum.inl m.pt : S.surface.carrier ⊕ H.surface.carrier) = Sum.inr x from e)
        (by simp)
    · exact ⟨m, hm, Sum.inr_injective e, e2, e3, h⟩
  · rintro ⟨m, hm, e, e2, e3, h⟩
    exact ⟨m.inr, Or.inr ⟨m, hm, rfl⟩, congrArg Sum.inr e, e2, e3, h⟩

section Pole

variable {M N : ClosedOrientedManifold 2}

/-- The image of `(0, 1, 0)` at a pole of the round sphere. -/
def poleVec (g : S2 → M.carrier) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (g ∘ ofSpace) (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ))

theorem sqLength_pole (b : Bool) : sqLength (pole b) = 1 := by
  cases b <;> simp [sqLength, pole]

theorem halfTurn_pole (b : Bool) : halfTurn (ofSpace (pole b)) = ofSpace (pole !b) := by
  rw [halfTurn, spacePoint_ofSpace_of_sqLength (sqLength_pole b)]
  cases b <;> simp [pole]

/-- The coordinates of a radial projection. -/
theorem spacePoint_ofSpace_eq_smul {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    spacePoint (ofSpace p) = (Real.sqrt (sqLength p))⁻¹ • p :=
  toE3_injective (by
    rw [DefectTQFT.RoundSheets.toE3_spacePoint, val_ofSpace hp, map_smul])

/-- The half-turn commutes with the radial projection. -/
theorem halfTurn_ofSpace {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    halfTurn (ofSpace p) = ofSpace (-p.1, p.2.1, -p.2.2) := by
  have hp' : 0 < sqLength (-p.1, p.2.1, -p.2.2) := by simpa [sqLength] using hp
  rw [← DefectTQFT.RoundSheets.ofSpace_smul (inv_pos.2 (Real.sqrt_pos.2 hp)) hp', halfTurn,
    spacePoint_ofSpace_eq_smul hp]
  simp

theorem contMDiffAt_ofSpace_pole (b : Bool) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ ofSpace (pole b) :=
  contMDiffAt_ofSpace (by rw [sqLength_pole]; exact one_pos)

theorem poleVec_congr {g g' : S2 → M.carrier} {b : Bool} (h : g =ᶠ[𝓝 (ofSpace (pole b))] g') :
    poleVec (M := M) g b = poleVec (M := M) g' b := by
  have h' : g ∘ ofSpace =ᶠ[𝓝 (pole b)] g' ∘ ofSpace :=
    (contMDiffAt_ofSpace_pole b).continuousAt.eventually h
  unfold poleVec
  rw [h'.mfderiv_eq]
  rfl

/-- The framing at a pole is carried by maps. -/
theorem mfderiv_poleVec {g : S2 → M.carrier} {h : M.carrier → N.carrier} {b : Bool}
    (hh : MDifferentiableAt (𝓡 2) (𝓡 2) h (g (ofSpace (pole b))))
    (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g (ofSpace (pole b))) :
    mfderiv (𝓡 2) (𝓡 2) h (g (ofSpace (pole b))) (poleVec (M := M) g b) =
      poleVec (M := N) (h ∘ g) b := by
  have ho := (contMDiffAt_ofSpace_pole b).mdifferentiableAt (by simp)
  have := mfderiv_comp (g := h) (f := g ∘ ofSpace) (pole b) hh (hg.comp (pole b) ho)
  exact (congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
    A ((0 : ℝ), (1 : ℝ), (0 : ℝ))) this).symm

/-- The framing at a pole is seen in a disjoint union. -/
theorem poleVec_inl (g : S2 → M.carrier) (b : Bool) :
    poleVec (M := M.sum N) (fun u => Sum.inl (g u)) b = poleVec (M := M) g b :=
  congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    (mfderiv_inl_comp (M' := N.carrier) (g ∘ ofSpace) (pole b))

/-- The framing at a pole is seen in a disjoint union. -/
theorem poleVec_inr (g : S2 → N.carrier) (b : Bool) :
    poleVec (M := M.sum N) (fun u => Sum.inr (g u)) b = poleVec (M := N) g b :=
  congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    (mfderiv_inr_comp (M := M.carrier) (g ∘ ofSpace) (pole b))

/-- The half-turn of the sphere exchanges the poles with their framings. -/
theorem poleVec_comp_halfTurn {g : S2 → M.carrier} {b : Bool}
    (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g (ofSpace (pole !b))) :
    poleVec (M := M) (g ∘ halfTurn) b = poleVec (M := M) g !b := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hL : ∀ p : ℝ × ℝ × ℝ, L p = (-p.1, p.2.1, -p.2.2) := fun p => rfl
  have hLp : L (pole b) = pole !b := by
    rw [hL]
    cases b <;> simp [pole]
  have hev : (g ∘ halfTurn) ∘ ofSpace =ᶠ[𝓝 (pole b)] (g ∘ ofSpace) ∘ L := by
    have hc : Continuous sqLength := by unfold sqLength; fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 0 < sqLength (pole b) by
      rw [sqLength_pole]; exact one_pos))] with p hp
    exact congrArg g (halfTurn_ofSpace hp)
  have ho := (contMDiffAt_ofSpace_pole !b).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (g := g ∘ ofSpace) (f := L) (pole b)
    (by rw [hLp]; exact hg.comp _ ho) L.mdifferentiableAt
  unfold poleVec
  rw [hev.mfderiv_eq]
  have h2 : ∀ q, q = pole !b → (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (g ∘ ofSpace) q :
      (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) L (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (g ∘ ofSpace) (pole !b) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    rintro _ rfl
    have h3 : L ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
      rw [hL]
      simp
    rw [L.mfderiv_eq]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (g ∘ ofSpace) (pole !b) :
      (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) h3
  exact (congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
    A ((0 : ℝ), (1 : ℝ), (0 : ℝ))) h1).trans (h2 _ hLp)

end Pole

/-- A marked point at a pole, with its framing, in the left summand of a disjoint union. -/
theorem hasMark_inl_pole_iff {g : S2 → S.surface.carrier} {s : Bool} :
    HasMark (S.sum H) (Sum.inl (g (ofSpace (pole b)))) s
      (poleVec (M := (S.sum H).surface) (fun u => Sum.inl (g u)) b) U ↔
        HasMark S (g (ofSpace (pole b))) s (poleVec (M := S.surface) g b) U := by
  rw [← poleVec_inl (N := H.surface)]
  exact hasMark_inl_iff

/-- A marked point at a pole, with its framing, in the right summand of a disjoint union. -/
theorem hasMark_inr_pole_iff {g : S2 → H.surface.carrier} {s : Bool} :
    HasMark (S.sum H) (Sum.inr (g (ofSpace (pole b)))) s
      (poleVec (M := (S.sum H).surface) (fun u => Sum.inr (g u)) b) U ↔
        HasMark H (g (ofSpace (pole b))) s (poleVec (M := H.surface) g b) U := by
  rw [← poleVec_inr (M := S.surface)]
  exact hasMark_inr_iff

end FurtherTheory.FRSGluing

end
