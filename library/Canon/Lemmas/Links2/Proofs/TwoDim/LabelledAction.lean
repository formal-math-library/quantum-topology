import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelClassification
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelMorphisms
import Canon.Other.Proofs.Lemmas.TQFT.Surface.MorseExistence

/-!
# Actions of bordisms on labelled tensors

The proofs define the operator of a Morse function on a surface by cutting the surface into slabs.
Suppose that every bordism acts on the labelled tensors of a commutative Frobenius algebra, in a way
that respects composites, diffeomorphisms and disjoint unions, and that the pairs of pants and the
discs act as the structure maps. Then the operator of any Morse function on a bordism is the action
of the bordism.

## Main results

* `Published2.Links.TwoDim.IsLabelledAction.eq_of_isMorseOperator`: the operator of a Morse function
  is the action of the bordism.
* `Published2.Links.TwoDim.exists_isMorseOperator`: every bordism has a Morse function with an
  operator.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct MonObj ComonObj
open Canon (Bord)
open Canon.TQFT

noncomputable section

universe u w

namespace Published2.Links.TwoDim

section Values

variable {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]

/-- A cast of a product of tensors is the product of the casts. -/
theorem cast_mulEquiv {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (h : m + n = m' + n')
    (x : ⨂[k]^m V) (y : ⨂[k]^n V) :
    TensorPower.cast k V h (TensorPower.mulEquiv (x ⊗ₜ y)) =
      TensorPower.mulEquiv (TensorPower.cast k V hm x ⊗ₜ TensorPower.cast k V hn y) := by
  subst hm hn
  simp

variable {M : Type w} [TopologicalSpace M] [Finite (ConnectedComponents M)]

/-- The reading of a labelled tensor on a connected space. -/
theorem cast_apply_of_connected [ConnectedSpace M] (a : labelledTensor k V M) (φ : Labelling M)
    (h : componentCount M = 1) :
    TensorPower.cast k V h (a.1 φ) = (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm
      (labelledTensor.connectedEquiv k V M a) := by
  have : Subsingleton (ConnectedComponents M) := inferInstance
  have : φ = Classical.arbitrary (Labelling M) := Equiv.ext fun i => Subsingleton.elim _ _
  rw [LinearEquiv.eq_symm_apply, this]
  rfl

variable {N P : Type w} [TopologicalSpace N] [Finite (ConnectedComponents N)] [TopologicalSpace P]
  [Finite (ConnectedComponents P)]

/-- The juxtaposition of two tensors on connected spaces, read as a tensor of two factors. -/
theorem cast_sumEquiv [ConnectedSpace M] [ConnectedSpace N] (x : labelledTensor k V M)
    (y : labelledTensor k V N) (φ : Labelling M) (ψ : Labelling N)
    (h : componentCount (M ⊕ N) = 2) :
    TensorPower.cast k V h ((labelledTensor.sumEquiv k V M N (x ⊗ₜ y)).1 (Labelling.append φ ψ)) =
      tensorPowerTwo V (labelledTensor.connectedEquiv k V M x ⊗ₜ
        labelledTensor.connectedEquiv k V N y) := by
  have hM : componentCount M = 1 := Nat.card_unique
  have hN : componentCount N = 1 := Nat.card_unique
  rw [labelledTensor.sumEquiv_tmul_apply, TensorPower.cast_cast, cast_mulEquiv hM hN,
    cast_apply_of_connected, cast_apply_of_connected]
  rfl

end Values

section Pieces

variable {k : Type u} [CommRing k] {C : Canon.CommFrobeniusAlgebra k}
  {M N P : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)] [Finite (ConnectedComponents P)]

/-- An operator which multiplies the factors of two connected spaces, read as an operator of tensor
powers. -/
theorem apply_eq_mulPower [ConnectedSpace M] [ConnectedSpace N] [ConnectedSpace P]
    {U : labelledTensor k C.obj.X (M ⊕ N) →ₗ[k] labelledTensor k C.obj.X P}
    (hU : ∀ x y, labelledTensor.connectedEquiv k C.obj.X P
      (U (labelledTensor.sumEquiv k C.obj.X M N (x ⊗ₜ y))) =
        μ[C.obj.X].hom (labelledTensor.connectedEquiv k C.obj.X M x ⊗ₜ
          labelledTensor.connectedEquiv k C.obj.X N y))
    (φ : Labelling M) (ψ : Labelling N) (χ : Labelling P) (hp : componentCount (M ⊕ N) = 2)
    (hq : componentCount P = 1) (v : labelledTensor k C.obj.X (M ⊕ N)) :
    (U v).1 χ = TensorPower.cast k C.obj.X hq.symm
      (mulPower C (TensorPower.cast k C.obj.X hp (v.1 (Labelling.append φ ψ)))) := by
  obtain ⟨w, rfl⟩ := (labelledTensor.sumEquiv k C.obj.X M N).surjective v
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w w' hw hw' => simp only [map_add, Submodule.coe_add, Pi.add_apply, hw, hw']
  | tmul x y =>
    rw [cast_sumEquiv, mulPower, LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← hU, ← cast_apply_of_connected _ χ hq, TensorPower.cast_cast]
    simp

/-- An operator which comultiplies the factor of a connected space, read as an operator of tensor
powers. -/
theorem apply_eq_comulPower [ConnectedSpace M] [ConnectedSpace N] [ConnectedSpace P]
    {U : labelledTensor k C.obj.X P →ₗ[k] labelledTensor k C.obj.X (M ⊕ N)}
    (hU : ∀ x, U x = labelledTensor.sumEquiv k C.obj.X M N (TensorProduct.map
      (labelledTensor.connectedEquiv k C.obj.X M).symm.toLinearMap
      (labelledTensor.connectedEquiv k C.obj.X N).symm.toLinearMap
        (Δ[C.obj.X].hom (labelledTensor.connectedEquiv k C.obj.X P x))))
    (φ : Labelling M) (ψ : Labelling N) (χ : Labelling P) (hp : componentCount P = 1)
    (hq : componentCount (M ⊕ N) = 2) (v : labelledTensor k C.obj.X P) :
    (U v).1 (Labelling.append φ ψ) = TensorPower.cast k C.obj.X hq.symm
      (comulPower C (TensorPower.cast k C.obj.X hp (v.1 χ))) := by
  rw [cast_apply_of_connected, comulPower, LinearMap.comp_apply, LinearMap.comp_apply, hU]
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have key : ∀ w : C.obj.X ⊗[k] C.obj.X, (labelledTensor.sumEquiv k C.obj.X M N (TensorProduct.map
      (labelledTensor.connectedEquiv k C.obj.X M).symm.toLinearMap
      (labelledTensor.connectedEquiv k C.obj.X N).symm.toLinearMap w)).1 (Labelling.append φ ψ) =
        TensorPower.cast k C.obj.X hq.symm (tensorPowerTwo C.obj.X w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, Submodule.coe_add, Pi.add_apply, hw, hw']
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      have h := cast_sumEquiv ((labelledTensor.connectedEquiv k C.obj.X M).symm x)
        ((labelledTensor.connectedEquiv k C.obj.X N).symm y) φ ψ hq
      simp only [LinearEquiv.apply_symm_apply] at h
      rw [← h, TensorPower.cast_cast]
      simp
  exact key _

/-- The unit of a connected space, read as an operator of tensor powers. -/
theorem apply_eq_unitPower [IsEmpty M] [ConnectedSpace P]
    {U : labelledTensor k C.obj.X M →ₗ[k] labelledTensor k C.obj.X P}
    (hU : ∀ x, labelledTensor.connectedEquiv k C.obj.X P (U x) =
      η[C.obj.X].hom (labelledTensor.emptyEquiv k C.obj.X M x))
    (φ : Labelling M) (χ : Labelling P) (hp : componentCount M = 0)
    (hq : componentCount P = 1) (v : labelledTensor k C.obj.X M) :
    (U v).1 χ = TensorPower.cast k C.obj.X hq.symm
      (unitPower C (TensorPower.cast k C.obj.X hp (v.1 φ))) := by
  have : IsEmpty (Fin (componentCount M)) := hp ▸ Fin.isEmpty
  rw [unitPower, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe]
  rw [labelledTensor.isEmptyEquiv_cast, ← labelledTensor.emptyEquiv_eq, ← hU,
    ← cast_apply_of_connected _ χ hq, TensorPower.cast_cast]
  simp

/-- The counit of a connected space, read as an operator of tensor powers. -/
theorem apply_eq_counitPower [IsEmpty M] [ConnectedSpace P]
    {U : labelledTensor k C.obj.X P →ₗ[k] labelledTensor k C.obj.X M}
    (hU : ∀ x, labelledTensor.emptyEquiv k C.obj.X M (U x) =
      ε[C.obj.X].hom (labelledTensor.connectedEquiv k C.obj.X P x))
    (φ : Labelling M) (χ : Labelling P) (hp : componentCount P = 1)
    (hq : componentCount M = 0) (v : labelledTensor k C.obj.X P) :
    (U v).1 φ = TensorPower.cast k C.obj.X hq.symm
      (counitPower C (TensorPower.cast k C.obj.X hp (v.1 χ))) := by
  have : IsEmpty (Fin (componentCount M)) := hq ▸ Fin.isEmpty
  rw [cast_apply_of_connected, counitPower, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [← hU, labelledTensor.emptyEquiv_eq _ φ]
  apply (PiTensorProduct.isEmptyEquiv (Fin (componentCount M))).injective
  rw [labelledTensor.isEmptyEquiv_cast, LinearEquiv.apply_symm_apply]

end Pieces

section Action

variable {k : Type u} [CommRing k]

/-- Linear maps `op φ` between the labelled tensors of `C`, one for each morphism `φ` of the bordism
category: they compose, they transport tensors along diffeomorphisms, they do not touch the factors
of a further manifold, and they are the structure maps of `C` on the pairs of pants and on the
discs. -/
structure IsLabelledAction (C : Canon.CommFrobeniusAlgebra k)
    (op : ∀ A B : Bord 1, (A ⟶ B) → (labelledTensor k C.obj.X A.manifold.carrier →ₗ[k]
      labelledTensor k C.obj.X B.manifold.carrier)) : Prop where
  map_comp {A B D : Bord 1} (φ : A ⟶ B) (ψ : B ⟶ D) : op A D (φ ≫ ψ) = op B D ψ ∘ₗ op A B φ
  map_ofDiffeomorph {A B : Bord 1} (σ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ B.manifold.carrier)
    (hσ : Canon.IsOrientationPreserving A.manifold.orientation B.manifold.orientation σ) :
    op A B (Bord.ofDiffeomorph σ hσ) = labelledTensor.mapHomeomorph σ.toHomeomorph
  map_whiskerLeft (R : Bord 1) {A B : Bord 1} (φ : A ⟶ B)
    (x : labelledTensor k C.obj.X R.manifold.carrier)
    (a : labelledTensor k C.obj.X A.manifold.carrier) :
    op (R ⊗ A) (R ⊗ B) (R ◁ φ)
        (labelledTensor.sumEquiv k C.obj.X R.manifold.carrier A.manifold.carrier (x ⊗ₜ a)) =
      labelledTensor.sumEquiv k C.obj.X R.manifold.carrier B.manifold.carrier (x ⊗ₜ op A B φ a)
  map_pantsMul (x y : labelledTensor k C.obj.X Circle) :
    labelledTensor.connectedEquiv k C.obj.X Circle (op (Bord.circle ⊗ Bord.circle) Bord.circle
      pantsMulHom (labelledTensor.sumEquiv k C.obj.X Circle Circle (x ⊗ₜ y))) =
        μ[C.obj.X].hom (labelledTensor.connectedEquiv k C.obj.X Circle x ⊗ₜ
          labelledTensor.connectedEquiv k C.obj.X Circle y)
  map_pantsComul (x : labelledTensor k C.obj.X Circle) :
    op Bord.circle (Bord.circle ⊗ Bord.circle) pantsComulHom x =
      labelledTensor.sumEquiv k C.obj.X Circle Circle (TensorProduct.map
        (labelledTensor.connectedEquiv k C.obj.X Circle).symm.toLinearMap
        (labelledTensor.connectedEquiv k C.obj.X Circle).symm.toLinearMap
          (Δ[C.obj.X].hom (labelledTensor.connectedEquiv k C.obj.X Circle x)))
  map_discFrom (x : labelledTensor k C.obj.X (Canon.ClosedOrientedManifold.empty 1).carrier) :
    labelledTensor.connectedEquiv k C.obj.X Circle (op (𝟙_ (Bord 1)) Bord.circle discFromHom x) =
      η[C.obj.X].hom (labelledTensor.emptyEquiv k C.obj.X
        (Canon.ClosedOrientedManifold.empty 1).carrier x)
  map_discTo (x : labelledTensor k C.obj.X Circle) :
    labelledTensor.emptyEquiv k C.obj.X (Canon.ClosedOrientedManifold.empty 1).carrier
      (op Bord.circle (𝟙_ (Bord 1)) discToHom x) =
        ε[C.obj.X].hom (labelledTensor.connectedEquiv k C.obj.X Circle x)

namespace IsLabelledAction

variable {C : Canon.CommFrobeniusAlgebra k}
  {op : ∀ A B : Bord 1, (A ⟶ B) → (labelledTensor k C.obj.X A.manifold.carrier →ₗ[k]
    labelledTensor k C.obj.X B.manifold.carrier)} (h : IsLabelledAction C op)

include h

/-- A bordism which is, up to diffeomorphisms of its ends, a connected bordism beside cylinders acts
by the piece of the connected bordism. -/
theorem actsByPiece {X Y R M₁ N₁ : Bord 1} {p q : ℕ} (W : Canon.Bordism X.manifold Y.manifold)
    (K : Canon.Bordism M₁.manifold N₁.manifold)
    [ConnectedSpace K.carrier] {σ₀ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (R ⊗ M₁).manifold.carrier}
    {hσ₀} {σ₁ : (R ⊗ N₁).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier} {hσ₁}
    (he : Bord.homMk W =
      Bord.ofDiffeomorph σ₀ hσ₀ ≫ (R ◁ Bord.homMk K) ≫ Bord.ofDiffeomorph σ₁ hσ₁)
    (hp : componentCount M₁.manifold.carrier = p) (hq : componentCount N₁.manifold.carrier = q)
    (hpq : p + q ≠ 0) (o : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X)
    (φ₁ : Labelling M₁.manifold.carrier) (ψ₁ : Labelling N₁.manifold.carrier)
    (hU₁ : ∀ v, (op M₁ N₁ (Bord.homMk K) v).1 ψ₁ =
      TensorPower.cast k C.obj.X hq.symm (o (TensorPower.cast k C.obj.X hp (v.1 φ₁)))) :
    ActsByPiece C (continuous_inEnd W) (continuous_outEnd W)
      (componentCount R.manifold.carrier) p q o (op X Y (Bord.homMk W)) := by
  have key := actsByPiece_of_homMk_eq C W K he hp hq hpq o φ₁ ψ₁ hU₁
  convert key using 1
  rw [he, h.map_comp, h.map_comp, h.map_ofDiffeomorph, h.map_ofDiffeomorph, LinearMap.comp_assoc]
  congr 2
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (labelledTensor.sumEquiv k C.obj.X R.manifold.carrier
    M₁.manifold.carrier).surjective v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul x y => exact h.map_whiskerLeft R (Bord.homMk K) x y

/-- On a bordism with at most one critical point the map is the piece operator. -/
theorem isPieceOperator {A B : Bord 1} (V : Canon.Bordism A.manifold B.manifold)
    {g : V.carrier → ℝ} (hg : IsStandardMorse V g)
    (hs : {z | Canon.IsCriticalPoint (Canon.collarModel 1) g z}.Subsingleton) :
    IsPieceOperator C (continuous_inEnd V) (continuous_outEnd V) (op A B (Bord.homMk V)) := by
  rcases hs.eq_empty_or_singleton with he | ⟨z, he⟩
  · obtain ⟨σ, hσ, e⟩ :=
      exists_ofDiffeomorph_of_noCriticalPoint hg fun z hz ↦ (he ▸ hz : z ∈ (∅ : Set V.carrier))
    refine ⟨componentCount A.manifold.carrier, .inl ?_⟩
    have := actsByPiece_of_homMk_eq_ofDiffeomorph C V e
    rwa [← h.map_ofDiffeomorph σ hσ, ← e] at this
  obtain ⟨M, N, K, hK, r, σ₀, hσ₀, σ₁, hσ₁, e⟩ := isModelHom_of_oneCriticalPoint hg he
  have : ConnectedSpace pantsMul.carrier := Canon.Manifold.PantsDomain.connectedSpace_surface
  have : ConnectedSpace pantsComul.carrier := Canon.Manifold.PantsDomain.connectedSpace_surface
  have : ConnectedSpace discTo.carrier := Canon.UnknotTube.connectedSpace_collaredDisc
  have : ConnectedSpace discFrom.carrier := Canon.UnknotTube.connectedSpace_collaredDisc
  have l : Labelling Circle := Classical.arbitrary _
  have l₀ : Labelling (Canon.ClosedOrientedManifold.empty 1).carrier := Classical.arbitrary _
  have h₀ := componentCount_empty
  have h₁ := componentCount_circle
  have h₂ := componentCount_circle_disjointUnion_circle
  cases hK
  · exact ⟨_, .inr (.inr (.inr (.inl (h.actsByPiece V pantsMul e h₂ h₁ (by omega) (mulPower C)
      (Labelling.append l l) l (apply_eq_mulPower h.map_pantsMul l l l h₂ h₁)))))⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (h.actsByPiece V pantsComul e h₁ h₂ (by omega) (comulPower C) l
      (Labelling.append l l) (apply_eq_comulPower h.map_pantsComul l l l h₁ h₂)))))⟩
  · exact ⟨_, .inr (.inr (.inl (h.actsByPiece V discTo e h₁ h₀ (by omega) (counitPower C) l l₀
      (apply_eq_counitPower h.map_discTo l₀ l h₁ h₀))))⟩
  · exact ⟨_, .inr (.inl (h.actsByPiece V discFrom e h₀ h₁ (by omega) (unitPower C) l₀ l
      (apply_eq_unitPower h.map_discFrom l₀ l h₀ h₁)))⟩

/-- The operator of a Morse function on a bordism is the map of the bordism. -/
theorem eq_of_isMorseOperator {X Y : Canon.ClosedOrientedManifold 1} {W : Canon.Bordism X Y}
    {f : W.carrier → ℝ}
    {U : labelledTensor k C.obj.X X.carrier →ₗ[k] labelledTensor k C.obj.X Y.carrier}
    (hU : IsMorseOperator C W f U) : U = op ⟨X⟩ ⟨Y⟩ (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W) :=
  hU.eq_of_functorial (fun {A B} φ => op A B φ) (fun φ ψ => h.map_comp φ ψ)
    (fun V _ hg hs _ hU => (h.isPieceOperator V hg hs).unique C hU)
    (hasElementaryOperators isModelHom_of_oneCriticalPoint C)

end IsLabelledAction

/-- Every bordism has an adapted Morse function with an operator. -/
theorem exists_isMorseOperator (C : Canon.CommFrobeniusAlgebra k)
    {X Y : Canon.ClosedOrientedManifold 1} (W : Canon.Bordism X Y) :
    ∃ f U, IsMorseOperator C W f U := by
  obtain ⟨f, hf, -⟩ := W.exists_isAdaptedMorseFunction_eq_collar
  exact ⟨f, Canon.TQFT.exists_isMorseOperator
    (hasElementaryOperators isModelHom_of_oneCriticalPoint C) hf⟩

end Action

end Published2.Links.TwoDim
