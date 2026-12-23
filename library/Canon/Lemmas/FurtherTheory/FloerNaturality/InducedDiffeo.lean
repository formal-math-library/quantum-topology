/-
Diffeomorphisms of symmetric products that are induced by diffeomorphisms of the surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.LocalEquivalence
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedFamily

/-!
# Diffeomorphisms induced off a neighbourhood of the diagonal

A diffeomorphism of Riemann surfaces that is not holomorphic induces a homeomorphism of the
symmetric products which is smooth only where the points are distinct.  Diffeomorphisms of the
symmetric products that agree with it off a closed subset of `V` compose, and they all carry a path
of endomorphisms that differs from a reference path only off `V` in the same way.

## Main definition

* `FurtherTheory.FloerNaturality.IsInducedOff h Φ V`: off a closed subset of `V`, `Φ` is induced
  by `h`.

## Main results

* `FurtherTheory.FloerNaturality.IsInducedOff.sub_transport_eq`: uniqueness of carried differences.
* `FurtherTheory.FloerNaturality.transport_deformPath`: deformed paths are carried to deformed ones.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport
  HeegaardFloer.NearlySymmetricTransport FloerAnalysis FloerAnalysis.SymFamily

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  [TopologicalSpace S''] [ChartedSpace ℂ S''] [RiemannSurface S''] [Nonempty S''] {d : ℕ}

/-- Off a closed subset of `V` the diffeomorphism `Φ` of the symmetric products is induced by the
diffeomorphism `h` of the surfaces. -/
def IsInducedOff (h : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d) (V : Set (SymmetricProductSpace S d)) : Prop :=
  ∃ W, IsClosed W ∧ W ⊆ V ∧ EqOn Φ (symmetricHomeomorph h) Wᶜ

variable {h : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'} {h' : S' ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S''}
  {Φ Ψ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace S' d}
  {Φ' : SymmetricProductSpace S' d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace S'' d}
  {V : Set (SymmetricProductSpace S d)}

namespace IsInducedOff

/-- Such a diffeomorphism has the same image of `V`. -/
theorem image_eq (H : IsInducedOff h Φ V) : Φ '' V = symmetricHomeomorph h '' V := by
  obtain ⟨W, -, hWV, hW⟩ := H
  exact image_eq_image_of_eqOn_compl Φ.bijective (Homeomorph.bijective _) hWV hW

/-- Such diffeomorphisms compose. -/
theorem trans (H : IsInducedOff h Φ V)
    (H' : IsInducedOff h' Φ' (symmetricHomeomorph h '' V)) :
    IsInducedOff (h.trans h') (Φ.trans Φ') V := by
  rw [← H.image_eq] at H'
  obtain ⟨W, hW, hWV, hΦ⟩ := H
  obtain ⟨W', hW', hWV', hΦ'⟩ := H'
  refine ⟨W ∪ Φ ⁻¹' W', hW.union (hW'.preimage Φ.continuous),
    union_subset hWV fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hWV' hx
    exact Φ.injective hyx ▸ hy
  · rw [mem_compl_iff, mem_union, not_or] at hx
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    refine (hΦ' hx.2).trans ?_
    rw [hΦ hx.1]
    refine (congrArg (symmetricHomeomorph h') (symmetricMap_mk h p)).trans ?_
    exact (symmetricMap_mk h' _).trans (symmetricMap_mk (h.trans h') p).symm

/-- Any two of them agree off a closed subset of `V`. -/
theorem exists_eqOn (H : IsInducedOff h Φ V) (H' : IsInducedOff h Ψ V) :
    ∃ W, IsClosed W ∧ W ⊆ V ∧ EqOn Φ Ψ Wᶜ := by
  obtain ⟨W, hW, hWV, hΦ⟩ := H
  obtain ⟨W', hW', hWV', hΨ⟩ := H'
  refine ⟨W ∪ W', hW.union hW', union_subset hWV hWV', fun x hx => ?_⟩
  rw [mem_compl_iff, mem_union, not_or] at hx
  exact (hΦ hx.1).trans (hΨ hx.2).symm

end IsInducedOff

/-- The identifications of a trivialised family are induced by the maps of the surfaces. -/
theorem _root_.FloerAnalysis.IsTrivialisedFamily.isInducedOff {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {T : P → Type*} [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)]
    [∀ a, RiemannSurface (T a)] [∀ a, Nonempty (T a)]
    {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
    {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (T a) d}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
    {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
    {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace S d)}
    (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (hWV : W ⊆ V) {a : P} (ha : a ∈ U) :
    IsInducedOff (h a) (Φ a) V := by
  refine ⟨W, hF.isClosed_support, hWV, fun x hx => ?_⟩
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact (hF.apply_of_notMem a ha p hx).trans (symmetricMap_mk (h a) p).symm

section Transport

/-- The derivative of a diffeomorphism of symmetric products, an invertible endomorphism of the
model space. -/
def derivUnit (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace S' d) (y : SymmetricProductSpace S' d) :
    ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ where
  val := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (Φ.symm y)
  inv := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ.symm y
  val_inv := ContinuousLinearMap.ext fun v => mfderiv_mfderiv_symm Φ y v
  inv_val := ContinuousLinearMap.ext fun _ => mfderiv_injective Φ (Φ.symm y)
    (mfderiv_mfderiv_symm Φ y _)

/-- The carried path is conjugate to the path. -/
theorem endAt_transport
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (s : ℝ)
    (y : SymmetricProductSpace S' d) :
    endAt (transport Φ J) s y = derivUnit Φ y * endAt J s (Φ.symm y) * ↑(derivUnit Φ y)⁻¹ :=
  rfl

/-- Only one path is carried to. -/
theorem eq_of_intertwines
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {K K' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hK : Intertwines Φ J K) (hK' : Intertwines Φ J K') : K = K' := by
  funext s y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := mfderiv_surjective Φ x v
  exact (hK s x v).symm.trans (hK' s x v)

/-- A pulled back path is carried to the path. -/
theorem transport_pullbackPath
    (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :
    transport Φ (pullbackPath Φ J') = J' :=
  eq_of_intertwines (intertwines_transport Φ _) (intertwines_pullbackPath Φ J')

/-- The identity carries every path to itself. -/
theorem transport_refl (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    transport (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) ∞) J = J := by
  refine eq_of_intertwines (intertwines_transport _ J) fun s x v => ?_
  show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id x _ =
    J s x (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id x v)
  rw [mfderiv_id]
  rfl

/-- A path is carried by a composite in two steps. -/
theorem transport_trans (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    transport (Φ.trans Φ') J = transport Φ' (transport Φ J) := by
  refine eq_of_intertwines (intertwines_transport _ _) fun s x v => ?_
  have h : ∀ u, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ.trans Φ') x u =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ' (Φ x)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x u) :=
    ContinuousLinearMap.ext_iff.1 (mfderiv_comp x (Φ'.mdifferentiable (by simp) _)
      (Φ.mdifferentiable (by simp) _))
  rw [h, h, intertwines_transport Φ J s x v]
  exact intertwines_transport Φ' (transport Φ J) s (Φ x) _

/-- **A deformed path is carried to the deformed one.** -/
theorem transport_deformPath
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    (J₀ I₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) {P : Type*}
    (I : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (a : P) :
    transport Φ (deformPath J₀ I₀ I a) =
      deformPath (transport Φ J₀) (transport Φ I₀) (fun a => transport Φ (I a)) a :=
  funext fun s => funext fun y => (deformStructure_conj (derivUnit Φ y) (endAt J₀ s (Φ.symm y))
    (endAt I₀ s (Φ.symm y)) (endAt (I a) s (Φ.symm y))).symm

variable {J I : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The difference of two paths that agree on `V` is carried in one way.** -/
theorem IsInducedOff.sub_transport_eq (H : IsInducedOff h Φ V) (H' : IsInducedOff h Ψ V)
    (hJI : ∀ s, ∀ x ∈ V, J s x = I s x) (s : ℝ) (y : SymmetricProductSpace S' d) :
    endAt (transport Φ J) s y - endAt (transport Φ I) s y =
      endAt (transport Ψ J) s y - endAt (transport Ψ I) s y := by
  obtain ⟨W, hW, hWV, hΦΨ⟩ := H.exists_eqOn H'
  have hzero : ∀ Θ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d, Θ.symm y ∈ W →
        endAt (transport Θ J) s y - endAt (transport Θ I) s y = 0 := fun Θ hy => by
    rw [endAt_transport, endAt_transport, sub_eq_zero]
    exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => ↑(derivUnit Θ y) * L *
      ↑(derivUnit Θ y)⁻¹) (hJI s _ (hWV hy))
  by_cases hy : Φ.symm y ∈ W
  · have hy' : Ψ.symm y ∈ W := by
      by_contra hn
      have h1 : Φ (Ψ.symm y) = y := (hΦΨ hn).trans (Ψ.apply_symm_apply y)
      exact hn ((Φ.toEquiv.symm_apply_eq.2 h1.symm : Φ.symm y = Ψ.symm y) ▸ hy)
    rw [hzero Φ hy, hzero Ψ hy']
  · have hev : ∀ᶠ y' in 𝓝 y, Φ.symm y' ∉ W :=
      Φ.symm.continuous.continuousAt.eventually (hW.isOpen_compl.mem_nhds hy)
    have hsymm : ∀ y', Φ.symm y' ∉ W → Ψ.symm y' = Φ.symm y' := fun y' hy' =>
      Ψ.toEquiv.symm_apply_eq.2 ((Φ.apply_symm_apply y').symm.trans (hΦΨ hy'))
    have hunit : derivUnit Φ y = derivUnit Ψ y := inv_injective (Units.ext
      (Filter.EventuallyEq.mfderiv_eq (hev.mono fun y' hy' => (hsymm y' hy').symm)))
    rw [endAt_transport, endAt_transport, endAt_transport, endAt_transport, hunit, hsymm y hy]

end Transport

end FurtherTheory.FloerNaturality
