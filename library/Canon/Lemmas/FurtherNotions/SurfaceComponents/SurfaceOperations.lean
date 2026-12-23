/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SurfaceComponents.SurfaceValues
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Components

/-!
# Pull-back and push-forward in the theory of the Verlinde ring

A two-dimensional theory sends a surface to the product of the operations of its components.  If the
operations of connected surfaces have the values of a level, then they are given by pull-back and
push-forward along flat connections, for surfaces with several components as well.

## Main results

* `FurtherNotions.SurfaceComponents.exists_orientations_of_tubes`: **orientations** for which the theory
  is given by pull-back and push-forward, from tubes of connected surfaces.
-/

noncomputable section

open BordismB CategoryTheory KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle
  QuantumGroup FurtherProofs.PushPull
open scoped TensorProduct

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {N : ℕ} {X : CartanDatum (Fin N)} {l : ℕ}

/-- The operations of connected surfaces in the theory `R` have **the values of the level**, when
the value on the circle is identified with the Verlinde ring by `ψ`. -/
def HasLevelValues (R : TQFT 1 (ModuleCat.{0} ℤ)) (ψ : Verlinde.ring X l ≃+ R.obj circle) : Prop :=
  ∀ (A : Type) [AddCommGroup A] (Φ : Verlinde.ring X l ≃+ A) (g b p m : ℕ)
    (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle (m + 1))),
    Surface.IsOfType W.carrier g b 0 → ∀ v : ⨂[ℤ]^p A,
      HasSurfaceValues Φ g v (R.operationOn (Φ.symm.trans ψ).toIntLinearEquiv W v)

/-- An additive map that is known from the values of the operations of the components of a surface
**is the operation of the surface**. -/
theorem HasLevelValues.lift_operationOn {R : TQFT 1 (ModuleCat.{0} ℤ)}
    {ψ : Verlinde.ring X l ≃+ R.obj circle} (hR : HasLevelValues R ψ) {A B B' : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup B'] {Φ : Verlinde.ring X l ≃+ A}
    {p q : ℕ} {S : SurfaceType p q} {W : BordismB (BraidRep.tensorPow circle p)
      (BraidRep.tensorPow circle q)} (hW : S.IsTypeOf W)
    (f : MultilinearMap ℤ (fun _ : Fin p => A) B) (f' : MultilinearMap ℤ (fun _ : Fin q => A) B')
    (F : B →+ B')
    (hF : ∀ v w, (∀ i, HasSurfaceValues Φ (S.genus i)
        (PiTensorProduct.tprod ℤ fun j => v (S.inCircle ⟨i, j⟩)) (w i)) →
      F (PiTensorProduct.lift f (PiTensorProduct.tprod ℤ v)) =
        PiTensorProduct.lift f' (S.join ℤ _ w)) (v : ⨂[ℤ]^p A) :
    PiTensorProduct.lift f' (R.operationOn (Φ.symm.trans ψ).toIntLinearEquiv W v) =
      F (PiTensorProduct.lift f v) := by
  obtain ⟨V, hV⟩ := S.exists_isComponents
  refine DFunLike.congr_fun (PiTensorProduct.ext
    (φ₁ := PiTensorProduct.lift f' ∘ₗ R.operationOn (Φ.symm.trans ψ).toIntLinearEquiv W)
    (φ₂ := F.toIntLinearMap ∘ₗ PiTensorProduct.lift f) (MultilinearMap.ext fun a => ?_)) v
  exact (congrArg _ (hW.operationOn_eq_join hV R _ a)).trans
    (hF a _ fun i => hR _ _ _ _ _ _ (V i) (hV i) _).symm

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {d : ℕ}
variable [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [SecondCountableTopology G]

-- The search for unused instances takes minutes.
set_option linter.unusedSectionVars false in
/-- **Orientations of the restrictions to the outgoing circles** for all surfaces, from tubes of
connected surfaces: they serve all levels, twistings and theories, and all identifications of the
twistings. -/
theorem exists_orientations_of_tubes (hG : ∀ k, HasThomProducts (Fin k → G))
    {D : ComponentTubes G d} (hD : ∀ g a b y k, (((D g a b).map.1 (y, 0)).1 k).1 =
      (SurfaceConnection.outMap G g a b).1 y.1 k) :
    ∃ O : ∀ {p q : ℕ} (S : SurfaceType p q), KOrientation (S.outMap G) (d * p) (d * q),
    ∀ {N : ℕ} {X : CartanDatum (Fin N)} {l : ℕ} (τ : Twisting G (Conjugation G)),
      (∀ (K P Q : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
        (τ' : CompactOperatorBundle G (Conjugation G) K P)
        (κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q), ¬ FiniteDimensional ℂ K →
        Nonempty (Pairing τ.bundle κ τ' EquivariantMap.fst) → ∀ T : PowerSystem τ' d,
          HasTubeValues X l D T) →
      (∀ k, Function.Bijective (PiTensorProduct.lift (τ.powerProduct d k))) ∧
      (∀ {p q : ℕ} (S : SurfaceType p q), Nonempty ((O S).Identification (S.inMap G)
        (τ.power p).bundle (τ.power q).bundle)) ∧
      ∀ (R : TQFT 1 (ModuleCat.{0} ℤ)) (ψ : Verlinde.ring X l ≃+ R.obj circle), HasLevelValues R ψ →
        ∃ χ : τ.bundle.TwistedKDegree d ≃ₗ[ℤ] R.obj circle,
          ∀ {p q : ℕ} (S : SurfaceType p q)
            (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)),
            S.IsTypeOf W → ∀ θ v,
              PiTensorProduct.lift (τ.powerProduct d q) (R.operationOn χ W v) =
                (O S).pushPull (S.inMap G) θ (PiTensorProduct.lift (τ.powerProduct d p) v) := by
  have h := fun (p q : ℕ) (S : SurfaceType p q) => exists_surfaceTube hG hD S
  choose C hC hI using h
  refine ⟨fun {p q} S => (C p q S).orientation (hC p q S), fun {N X l} τ hτ => ?_⟩
  have h := exists_ringEquiv_forall τ hτ hC hI
  obtain ⟨hb, hid, Φ, hΦ⟩ := h
  refine ⟨hb, fun {p q} S => hid p q S, fun R ψ hR =>
    ⟨(Φ.symm.trans ψ).toIntLinearEquiv, fun {p q} S W hW θ v => ?_⟩⟩
  dsimp only at θ ⊢
  have h := hR.lift_operationOn (A := τ.bundle.TwistedKDegree d) (Φ := Φ) hW (τ.powerProduct d p)
    (τ.powerProduct d q) (((C p q S).orientation (hC p q S)).pushPull (S.inMap G) θ)
    (fun v w hw => by
      have h := hΦ p q S θ v w hw
      refine Eq.trans (congrArg _ ?_) h
      rfl) v
  refine h.trans (congrArg _ ?_)
  rfl

end FurtherNotions.SurfaceComponents
