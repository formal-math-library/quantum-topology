/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.AbsorbingFamily
import Canon.Lemmas.FurtherNotions.SurfaceComponents.Orientation
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.ProductSpinors
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Values

/-!
# Values of pull-back and push-forward for surfaces with several components

If the images of classes along the tubes of connected surfaces are known from their values at the
weights of a level, then pull-back followed by push-forward along the flat connections of a surface
with several components is the product of the operations of its components.

## Main definitions

* `FurtherNotions.SurfaceComponents.HasSurfaceValues`: the values of the operation of a surface.

## Main results

* `FurtherNotions.SurfaceComponents.exists_ringEquiv`: **pull-back and push-forward** for a family of
  surfaces and of identifications.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle QuantumGroup
  FurtherProofs.PushPull Topology
open scoped TensorProduct

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {N : ℕ} {X : CartanDatum (Fin N)} {l : ℕ}

/-- The tensor `w` has the **values of the operation of a connected surface** of genus `g` at `v`,
for an identification of the Verlinde ring with `A`. -/
def HasSurfaceValues {A : Type*} [AddCommGroup A] (Φ : Verlinde.ring X l ≃+ A) (g : ℕ) {p m : ℕ}
    (v : ⨂[ℤ]^p A) (w : ⨂[ℤ]^(m + 1) A) : Prop :=
  ∀ σ, tensorValue (fun x => (ringValue X l x).comp Φ.symm.toAddMonoidHom) σ w =
    surfaceValue X l g (fun x => tensorValue
      (fun x => (ringValue X l x).comp Φ.symm.toAddMonoidHom) (fun _ => x) v) σ

/-- The values after an isomorphism of the factors. -/
theorem HasSurfaceValues.map {A A' : Type*} [AddCommGroup A] [AddCommGroup A']
    {Φ : Verlinde.ring X l ≃+ A'} (s : A ≃+ A') {g p m : ℕ} {v : ⨂[ℤ]^p A} {w : ⨂[ℤ]^(m + 1) A}
    (h : HasSurfaceValues (Φ.trans s.symm) g v w) :
    HasSurfaceValues Φ g (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) v)
      (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) w) := by
  have hval : ∀ {k : ℕ} (σ : Fin k → Point X l) (t : ⨂[ℤ]^k A),
      tensorValue (fun x => (ringValue X l x).comp Φ.symm.toAddMonoidHom) σ
        (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) t) =
      tensorValue (fun x => (ringValue X l x).comp (Φ.trans s.symm).symm.toAddMonoidHom) σ t :=
    fun σ t => KTheory.tensorValue_map _ s σ t
  exact fun σ => (hval σ w).trans ((h σ).trans
    (congrArg (fun f => surfaceValue X l g f σ) (funext fun x => (hval _ v).symm)))

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {d : ℕ}

/-- Classes of the power system `T` have images along the tubes of connected surfaces, which **have
the values** of the operations of the surfaces, for an identification with the Verlinde ring. -/
def HasTubeValues (X : CartanDatum (Fin N)) (l : ℕ) (D : ComponentTubes G d) {K P : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
    (T : PowerSystem τ d) : Prop :=
  ∃ (Φ : Verlinde.ring X l ≃+ τ.TwistedKDegree d)
    (Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree d)) ≃+ T.CirclesK k),
    (∀ k x, T.IsPowerClass k x (Ψ k (PiTensorProduct.tprod ℤ x))) ∧
    (∀ (g p m : ℕ) (v : ⨂[ℤ]^p (τ.TwistedKDegree d)), ∃ w, (D g p m).IsImage
      (pulledTwisting (SurfaceConnection.inMap G g p m) T) (T.twisting (m + 1))
        (pulledClass (SurfaceConnection.inMap G g p m) T (Ψ p v).val) (Ψ (m + 1) w).val) ∧
    ∀ (g p m : ℕ) (v : ⨂[ℤ]^p (τ.TwistedKDegree d)) (w : ⨂[ℤ]^(m + 1) (τ.TwistedKDegree d)),
      HasSurfaceValues Φ g v w →
        (D g p m).IsImage (pulledTwisting (SurfaceConnection.inMap G g p m) T) (T.twisting (m + 1))
          (pulledClass (SurfaceConnection.inMap G g p m) T (Ψ p v).val) (Ψ (m + 1) w).val

/-- **Products of images** along the tubes of components, after an isomorphism of the factors. -/
theorem IsProductTube.isImage {D : ComponentTubes G d} {p q : ℕ} {S : SurfaceType p q}
    {C : SurfaceTube G d S} (hC : IsProductTube D C) {K P : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    {M : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤)
    {τ : CompactOperatorBundle G (Conjugation G) K P} {T : PowerSystem τ d}
    {Φ : Verlinde.ring X l ≃+ τ.TwistedKDegree d}
    {Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree d)) ≃+ T.CirclesK k}
    (hΨ : ∀ k x, T.IsPowerClass k x (Ψ k (PiTensorProduct.tprod ℤ x)))
    (hT : ∀ (g p m : ℕ) (v : ⨂[ℤ]^p (τ.TwistedKDegree d)) (w : ⨂[ℤ]^(m + 1) (τ.TwistedKDegree d)),
      HasSurfaceValues Φ g v w →
        (D g p m).IsImage (pulledTwisting (SurfaceConnection.inMap G g p m) T) (T.twisting (m + 1))
          (pulledClass (SurfaceConnection.inMap G g p m) T (Ψ p v).val) (Ψ (m + 1) w).val)
    {A : Type} [AddCommGroup A] (s : A ≃+ τ.TwistedKDegree d) (v : Fin p → A)
    (w : ∀ k, ⨂[ℤ]^(S.outgoing k + 1) A)
    (hw : ∀ k, HasSurfaceValues (Φ.trans s.symm) (S.genus k)
      (PiTensorProduct.tprod ℤ fun j => v (S.inCircle ⟨k, j⟩)) (w k)) :
    C.IsImage (pulledTwisting (S.inMap G) T) (T.twisting q)
      (pulledClass (S.inMap G) T (Ψ p (PiTensorProduct.map
        (fun _ => s.toIntLinearEquiv.toLinearMap) (PiTensorProduct.tprod ℤ v))).val)
      (Ψ q (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) (S.join ℤ A w))).val := by
  rw [PiTensorProduct.map_tprod, SurfaceType.map_join]
  refine hC hM hd T Ψ hΨ (fun j => s (v j)) _ fun k => hT _ _ _ _ _ ?_
  have h := (hw k).map s
  rwa [PiTensorProduct.map_tprod] at h

/-- **Products of images exist**, after an isomorphism of the factors. -/
theorem IsProductTube.exists_isImage {D : ComponentTubes G d} {p q : ℕ} {S : SurfaceType p q}
    {C : SurfaceTube G d S} (hC : IsProductTube D C) {K P : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    {M : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤)
    {τ : CompactOperatorBundle G (Conjugation G) K P} {T : PowerSystem τ d}
    {Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree d)) ≃+ T.CirclesK k}
    (hΨ : ∀ k x, T.IsPowerClass k x (Ψ k (PiTensorProduct.tprod ℤ x)))
    (hex : ∀ (g p m : ℕ) (v : ⨂[ℤ]^p (τ.TwistedKDegree d)), ∃ w, (D g p m).IsImage
      (pulledTwisting (SurfaceConnection.inMap G g p m) T) (T.twisting (m + 1))
        (pulledClass (SurfaceConnection.inMap G g p m) T (Ψ p v).val) (Ψ (m + 1) w).val)
    {A : Type} [AddCommGroup A] (s : A ≃+ τ.TwistedKDegree d) (v : Fin p → A) :
    ∃ w, C.IsImage (pulledTwisting (S.inMap G) T) (T.twisting q)
      (pulledClass (S.inMap G) T (Ψ p (PiTensorProduct.map
        (fun _ => s.toIntLinearEquiv.toLinearMap) (PiTensorProduct.tprod ℤ v))).val)
      (Ψ q (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) w)).val := by
  choose w hw using fun k => hex (S.genus k) _ (S.outgoing k)
    (PiTensorProduct.tprod ℤ fun j => s (v (S.inCircle ⟨k, j⟩)))
  refine ⟨(PiTensorProduct.congr fun _ => s.toIntLinearEquiv).symm (S.join ℤ _ w), ?_⟩
  rw [PiTensorProduct.map_tprod]
  have h : PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap)
      ((PiTensorProduct.congr fun _ => s.toIntLinearEquiv).symm (S.join ℤ _ w)) = S.join ℤ _ w :=
    (PiTensorProduct.congr fun _ => s.toIntLinearEquiv).apply_symm_apply _
  rw [h]
  exact hC hM hd T Ψ hΨ (fun j => s (v j)) w hw

variable [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [SecondCountableTopology G]

-- The search for unused instances takes minutes.
set_option linter.unusedSectionVars false in
/-- **Pull-back followed by push-forward** for a family of surfaces, each with a family of
identifications of the twistings. -/
theorem exists_ringEquiv (τ : Twisting G (Conjugation G)) {D : ComponentTubes G d}
    (hD : ∀ (K P Q : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
      (τ' : CompactOperatorBundle G (Conjugation G) K P)
      (κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q), ¬ FiniteDimensional ℂ K →
      Nonempty (Pairing τ.bundle κ τ' EquivariantMap.fst) → ∀ T : PowerSystem τ' d,
        HasTubeValues X l D T) {I : Type} {J : I → Type} {p q : I → ℕ}
    {S : ∀ i, SurfaceType (p i) (q i)} {C : ∀ i, SurfaceTube G d (S i)}
    (hC : ∀ i y k, (((C i).map.1 (y, 0)).1 k).1 = ((S i).outMap G).1 y.1 k)
    (hI : ∀ i, IsProductTube D (C i))
    (θ : ∀ i, J i → MoritaEquivalence ((((τ.power (p i)).bundle.along ((S i).inHom G)).pullback
      ((S i).inMap G)).pullback (((C i).orientation (hC i)).normal.toBase (d * p i)))
      ((τ.power (q i)).bundle.pullback ((C i).orientation (hC i)).tubeToBase)) :
    (∀ k, Function.Bijective (PiTensorProduct.lift (τ.powerProduct d k))) ∧
    (∀ i, Nonempty (((C i).orientation (hC i)).Identification ((S i).inMap G)
      (τ.power (p i)).bundle (τ.power (q i)).bundle)) ∧
    (∀ i (v : Fin (p i) → τ.bundle.TwistedKDegree d), ∃ w, ∀ j,
      ((C i).orientation (hC i)).pushPull ((S i).inMap G) (θ i j)
        (PiTensorProduct.lift (τ.powerProduct d (p i)) (PiTensorProduct.tprod ℤ v)) = w) ∧
    ∃ Φ : Verlinde.ring X l ≃+ τ.bundle.TwistedKDegree d, ∀ i j (v : Fin (p i) → _) w,
      (∀ k, HasSurfaceValues Φ ((S i).genus k)
        (PiTensorProduct.tprod ℤ fun j => v ((S i).inCircle ⟨k, j⟩)) (w k)) →
      ((C i).orientation (hC i)).pushPull ((S i).inMap G) (θ i j)
        (PiTensorProduct.lift (τ.powerProduct d (p i)) (PiTensorProduct.tprod ℤ v)) =
      PiTensorProduct.lift (τ.powerProduct d (q i)) ((S i).join ℤ _ w) := by
  have : ∀ k : ℕ, SimplyConnectedSpace (Fin k → G) := fun _ =>
    QuantisationTheory.SurfaceCorrespondence.simplyConnectedSpace_pi
  have h₀ := MoritaEquivalence.exists_absorbing (fun a : Σ i, J i => θ a.1 a.2) τ.Fibre
  obtain ⟨K, iK, jK, cK, nK, hK, ⟨M, hM, hd⟩, hS, hF, M', hM', hd'⟩ := h₀
  have h₁ := (trivialTwisting G (WithTrivialAction G PUnit.{1})
    K).existsUnique_isSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
  obtain ⟨c, hc, -⟩ := h₁
  have h₂ := exists_pairing_of_tensor τ.bundle (trivialTwisting G (WithTrivialAction G PUnit.{1}) K)
    hM hd EquivariantMap.fst (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨P', iP, aP, τ', ⟨ν⟩⟩ := h₂
  have h₃ := nonempty_powerSystem τ' hK d
  obtain ⟨T⟩ := h₃
  have h₄ := hD K P' _ τ' _ hK ⟨ν⟩ T
  obtain ⟨Φ, Ψ, hΨ, hex, hT⟩ := h₄
  have h₅ := ν.exists_suspensionEquiv hc d
  obtain ⟨s, hs⟩ := h₅
  have hr := fun g : G => smul_trivialTwisting (X := WithTrivialAction G PUnit.{1}) (H := K) g
    (default, Frame.one)
  have himage := fun i => IsProductTube.exists_isImage (hI i) hM' hd' hΨ hex s
  refine ⟨fun k => ?_, fun i => ?_, fun i v => ?_, Φ.trans s.symm, fun i j v w hw => ?_⟩
  · have h₆ := τ.exists_powerMultiplication ν hr hc hM' hd' T s hs (Ψ k) (hΨ k)
    obtain ⟨R, iR, aR, σ, r, u, ρ, E, -, -, -, -, hb, -⟩ := h₆
    exact hb
  · obtain ⟨w, hw⟩ := himage i 0
    exact SurfaceTube.nonempty_identification (hC i) τ ν hr hc T hM' hd' hw
  · obtain ⟨w, hw⟩ := himage i v
    exact ⟨_, fun j => SurfaceTube.pushPull_eq (hC i) τ ν hr hc T s hs Ψ hΨ (θ i j) (hS ⟨i, j⟩) hM'
      hd' (hF ⟨i, j⟩) _ _ hw⟩
  · exact SurfaceTube.pushPull_eq (hC i) τ ν hr hc T s hs Ψ hΨ (θ i j) (hS ⟨i, j⟩) hM' hd'
      (hF ⟨i, j⟩) _ _ (IsProductTube.isImage (hI i) hM' hd' hΨ hT s v w hw)

-- The search for unused instances takes minutes.
set_option linter.unusedSectionVars false in
/-- **Pull-back followed by push-forward** for all surfaces, whichever identifications of the
twistings are used. -/
theorem exists_ringEquiv_forall (τ : Twisting G (Conjugation G)) {D : ComponentTubes G d}
    (hD : ∀ (K P Q : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
      (τ' : CompactOperatorBundle G (Conjugation G) K P)
      (κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q), ¬ FiniteDimensional ℂ K →
      Nonempty (Pairing τ.bundle κ τ' EquivariantMap.fst) → ∀ T : PowerSystem τ' d,
        HasTubeValues X l D T) {C : ∀ (p q : ℕ) (S : SurfaceType p q), SurfaceTube G d S}
    (hC : ∀ p q S y k, (((C p q S).map.1 (y, 0)).1 k).1 = (S.outMap G).1 y.1 k)
    (hI : ∀ p q S, IsProductTube D (C p q S)) :
    (∀ k, Function.Bijective (PiTensorProduct.lift (τ.powerProduct d k))) ∧
    (∀ p q S, Nonempty (((C p q S).orientation (hC p q S)).Identification (S.inMap G)
      (τ.power p).bundle (τ.power q).bundle)) ∧
    ∃ Φ : Verlinde.ring X l ≃+ τ.bundle.TwistedKDegree d, ∀ p q S θ v w,
      (∀ k, HasSurfaceValues Φ (S.genus k)
        (PiTensorProduct.tprod ℤ fun j => v (S.inCircle ⟨k, j⟩)) (w k)) →
      ((C p q S).orientation (hC p q S)).pushPull (S.inMap G) θ
        (PiTensorProduct.lift (τ.powerProduct d p) (PiTensorProduct.tprod ℤ v)) =
      PiTensorProduct.lift (τ.powerProduct d q) (S.join ℤ _ w) := by
  have hc : ∀ {P : ∀ p q, SurfaceType p q → Prop},
      (∀ i : Σ p q, SurfaceType p q, P i.1 i.2.1 i.2.2) → ∀ p q S, P p q S :=
    fun h p q S => h ⟨p, q, S⟩
  have hid : ∀ p q S, Nonempty (((C p q S).orientation (hC p q S)).Identification (S.inMap G)
      (τ.power p).bundle (τ.power q).bundle) := fun p q S => by
    have h := exists_ringEquiv (I := Unit) (J := fun _ => PEmpty) (S := fun _ => S)
      (C := fun _ => C p q S) τ hD (fun _ => hC p q S) (fun _ => hI p q S) fun _ => PEmpty.rec
    exact h.2.1 ()
  have θ₀ := fun p q S => (hid p q S).some
  have h := exists_ringEquiv (I := Σ p q, SurfaceType p q) (J := fun _ => Unit)
    (S := fun i => i.2.2) (C := fun i => C i.1 i.2.1 i.2.2) τ hD (fun i => hC i.1 i.2.1 i.2.2)
    (fun i => hI i.1 i.2.1 i.2.2) fun i _ => θ₀ i.1 i.2.1 i.2.2
  obtain ⟨hb, -, -, Φ, hΦ⟩ := h
  have hΦ' := hc (P := fun p q S => Unit → ∀ v w, (∀ k, HasSurfaceValues Φ (S.genus k)
        (PiTensorProduct.tprod ℤ fun j => v (S.inCircle ⟨k, j⟩)) (w k)) →
      ((C p q S).orientation (hC p q S)).pushPull (S.inMap G) (θ₀ p q S)
        (PiTensorProduct.lift (τ.powerProduct d p) (PiTensorProduct.tprod ℤ v)) =
      PiTensorProduct.lift (τ.powerProduct d q) (S.join ℤ _ w)) hΦ
  refine ⟨hb, hid, Φ, fun p q S θ v w hw => ?_⟩
  have h := exists_ringEquiv (I := Unit) (J := fun _ => Bool) (S := fun _ => S)
    (C := fun _ => C p q S) τ hD (fun _ => hC p q S) (fun _ => hI p q S)
    fun _ i => Bool.rec θ (θ₀ p q S) i
  obtain ⟨-, -, hθ, -⟩ := h
  obtain ⟨y, hy⟩ := hθ () v
  have h₁ := hy false
  have h₂ := hy true
  have h₃ := hΦ' p q S () v w hw
  dsimp only at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.symm.trans h₃)

end FurtherNotions.SurfaceComponents
