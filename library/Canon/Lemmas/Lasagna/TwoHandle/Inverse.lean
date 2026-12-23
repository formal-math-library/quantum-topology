/-
The map from the skein lasagna module of a 2-handlebody to the cabled homology.
-/
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.TwoHandle.StandardPush
import Canon.Lemmas.Lasagna.TwoHandle.ValueClass
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The map to the cabled homology

If every filling is isotopic to a standard one and isotopic standard fillings have equal values,
then the value of a standard position is linear in the labels and respects isotopy and
evaluation, so it is a linear map on the skein lasagna module.

## Main results

* `Lasagna.HandleChart.exists_skeinModule_value`: the linear map.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {T : Knot.Tube L}

/-- Renaming the balls of a filling reparametrises nothing. -/
theorem Filling.isCarriedTo_reindex {ι ι' : Type} [Finite ι] [Finite ι'] {Ls : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (e : ι' ≃ ι) :
    IsCarriedTo (Diffeomorph.refl (𝓡∂ 4) W ∞) e
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      (F.reindex e).ball (fun i => Ls (e i)) (F.reindex e).surface F.ball Ls F.surface := by
  refine ⟨?_, ?_, ?_, fun i => ?_, fun i p => rfl,
    fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => ?_⟩ <;>
    simp [Filling.reindex, OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]

/-- The labels under the identity of the sphere. -/
theorem Theory.of_transport_refl (A : Theory.{v} R N) {K : SphereLink}
    (h : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞))
    (hK : K.IsMappedTo (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K)
    (d : ℤ × ℤ) (x : A.space K d) :
    DirectSum.of (fun p => A.space K p) d x =
      DirectSum.of (fun p => A.space K p) d (A.transport _ h K K hK d x) :=
  congrArg _ (A.transport_refl' h K hK d x).symm

namespace HandleChart

variable {H : HandleChart o g η T} {A : Theory.{v} R N}

/-- The numbering of a finite linear order in its order is strictly monotone. -/
theorem strictMono_monoEquivOfFin (α : Type) [Fintype α] [LinearOrder α] :
    StrictMono (monoEquivOfFin α rfl).toEquiv :=
  (monoEquivOfFin α rfl).strictMono

/-- A standard position of a filling gives one of the filling with its balls renamed, with the
same values. -/
theorem exists_isStandard_reindex (h : IsHandleMaps o T g η) {ι ι' : Type} [Fintype ι] [Fintype ι']
    [LinearOrder ι] [LinearOrder ι'] (e : ι' ≃ ι) (he : StrictMono e) {Ls : ι → SphereLink} {F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ} {D : Diagram Ls (cable T k)}
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hψ : F.IsIsotopyTo ψ G) (hD : H.IsStandard r D G) :
    ∃ (φ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
      (G' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun i => Ls (e i))
      (D' : Diagram (fun i => Ls (e i)) (cable T k)),
      (F.reindex e).IsIsotopyTo φ G' ∧ H.IsStandard r D' G' ∧
        ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (Ls i) (d i)),
          cabledValue A D' (fun i => d (e i)) (fun i => v (e i)) = cabledValue A D d v := by
  obtain ⟨φ, G', D', hφ, hD', hC, -⟩ := hD.exists_of_isCarriedTo h
    (ψ := fun _ => Diffeomorph.refl (𝓡∂ 4) W ∞) contMDiff_snd (fun _ => rfl) (fun _ _ _ => rfl)
    (F.isCarriedTo_reindex e) hψ
  exact ⟨φ, G', D', hφ, hD', fun d v => ((cabledValue_natural D' D _ e _ hC
    (Manifold.Orientation.preserves_diffeomorph_refl _) (image_id _) (fun _ => rfl)
    (fun i => d (e i)) d (fun i => v (e i)) v fun i => A.of_transport_refl _ _ _ _).trans
      (by rw [koszulSign_of_strictMono he, Units.val_one, one_smul])).symm⟩

variable (H A)

/-- **The value of a standard position as a map on the skein lasagna module.** -/
theorem exists_skeinModule_value (h : IsHandleMaps o T g η)
    (hex : ∀ (ι : Type) [Fintype ι] (Ls : ι → SphereLink)
      (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls),
      ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : ℝ) (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
        (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (D : Diagram Ls (cable T k)),
        F.IsIsotopyTo ψ G ∧ H.IsStandard r D G)
    (huniq : ∀ (n : ℕ) (Ls : Fin n → SphereLink)
      (G G' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
      (k k' : (Fin m → ℕ) × (Fin m → ℕ)) (r r' : ℝ) (D : Diagram Ls (cable T k))
      (D' : Diagram Ls (cable T k')) (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W),
      G.IsIsotopyTo ψ G' → H.IsStandard r D G → H.IsStandard r' D' G' →
        ∀ (d : Fin n → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)),
          cabledValue A D d v = cabledValue A D' d v) :
    ∃ Ψ : SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W) →ₗ[R]
        ⨁ α : Fin m → ℤ, CabledHomology A T α,
      ∀ (n : ℕ) (Ls : Fin n → SphereLink)
        (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (k : (Fin m → ℕ) × (Fin m → ℕ))
        (r : ℝ) (D : Diagram Ls (cable T k)) (d : Fin n → ℤ × ℤ)
        (v : ∀ j, A.space (Ls j) (d j)),
        H.IsStandard r D G → Ψ (SkeinModule.mk ⟨n, Ls, G, d, v⟩) = cabledValue A D d v := by
  classical
  choose k r ψ G D hψ hD using hex
  let val : LabelledFilling A o (OrientedFramedLink.empty (𝓡∂ 4) W) →
      ⨁ α : Fin m → ℤ, CabledHomology A T α := fun X =>
    cabledValue A (D _ X.link X.filling) X.labelDegree X.label
  have hval : ∀ n Ls (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) d
      (v : ∀ j, A.space (Ls j) (d j)) k' r' φ G' (D' : Diagram Ls (cable T k')),
      F.IsIsotopyTo φ G' → H.IsStandard r' D' G' →
        val ⟨n, Ls, F, d, v⟩ = cabledValue A D' d v :=
    fun n Ls F d v k' r' φ G' D' hφ hD' =>
      huniq n Ls _ _ _ _ _ _ _ _ _ ((hψ _ Ls F).symm.trans hφ) (hD _ Ls F) hD' d v
  have hbody : ∀ x ∈ skeinRelations A o (OrientedFramedLink.empty (𝓡∂ 4) W),
      Finsupp.linearCombination R val x = 0 := by
    intro x hx
    refine LinearMap.mem_ker.1 ((Submodule.span_le.2 ?_) hx)
    rintro y ((hy | hy) | hy)
    · obtain ⟨n, Ls, F, d, v, i, a, b, p, q, rfl⟩ := hy
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
        Finsupp.linearCombination_single, one_smul]
      rw [sub_eq_zero]
      exact cabledValue_update (D _ Ls F) d v i a b p q
    · obtain ⟨⟨n, Ls, F, d, v⟩, ⟨n', Ls', F', d', v'⟩, φ, e, c, hφ, hφ0, hφb, hG, hlab, rfl⟩ := hy
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul,
        Finsupp.linearCombination_single, one_smul]
      rw [sub_eq_zero]
      obtain ⟨φ', G', D', hφ', hD', hC, -⟩ :=
        (hD _ Ls' F').exists_of_isCarriedTo h hφ hφ0 hφb hG
        (hψ _ Ls' F')
      rw [hval n Ls F d v _ _ _ _ D' hφ' hD']
      show _ = _ • cabledValue A (D _ Ls' F') d' v'
      rw [cabledValue_natural D' (D _ Ls' F') _ e c hC
        (Manifold.Orientation.preserves_diffeomorph_refl _) (image_id _) (fun _ => rfl) d d' v v'
        hlab, smul_smul, koszulSign_mul_self, one_smul]
    · obtain ⟨n₁, n₂, L₁, L₂, K, D₁, F₂, F, d₁, d₂, v₁, v₂, hins, rfl⟩ := hy
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        one_smul]
      rw [sub_eq_zero]
      obtain ⟨G', hG', -⟩ := F.exists_isIsotopyTo (hψ _ _ F₂).1 (hψ _ _ F₂).2.1 (hψ _ _ F₂).2.2.1
      obtain ⟨D', hD', hins'⟩ := (hD _ _ F₂).exists_insertion h hins (hψ _ _ F₂) hG'
      let _ := sumOrder (Fin n₁) (Fin n₂)
      let _ := optionOrder (Fin n₂)
      obtain ⟨φ₁, G₁, D₁', hφ₁, hD₁, he₁⟩ :=
        exists_isStandard_reindex (A := A) h (monoEquivOfFin _ rfl).toEquiv
          (strictMono_monoEquivOfFin _) hG' hD'
      obtain ⟨φ₂, G₂, D₂', hφ₂, hD₂, he₂⟩ :=
        exists_isStandard_reindex (A := A) h (monoEquivOfFin _ rfl).toEquiv
          (strictMono_monoEquivOfFin _) (hψ _ _ F₂) (hD _ _ F₂)
      have key : ∀ (w₁ : ∀ i, A.space (Sum.elim L₁ L₂ i) (Sum.elim d₁ d₂ i))
          (w₂ : ∀ i : Option (Fin n₂), A.space (i.elim K L₂)
            (i.elim (D₁.surface.degree N d₁) d₂)),
          cabledValue A D' (Sum.elim d₁ d₂) w₁ = cabledValue A (D _ _ F₂)
              (fun i : Option (Fin n₂) => i.elim (D₁.surface.degree N d₁) d₂) w₂ →
            val (LabelledFilling.ofFilling F (Sum.elim d₁ d₂) w₁) =
              val (LabelledFilling.ofFilling F₂
                (fun i : Option (Fin n₂) => i.elim (D₁.surface.degree N d₁) d₂) w₂) :=
        fun w₁ w₂ hw => (hval _ _ _ _ _ _ _ _ _ D₁' hφ₁ hD₁).trans ((he₁ _ w₁).trans (hw.trans
          ((he₂ _ w₂).symm.trans (hval _ _ _ _ _ _ _ _ _ D₂' hφ₂ hD₂).symm)))
      refine key _ _ (Eq.trans ?_ ((cabledValue_comp D₁ _ D' hins' d₁ d₂ v₁ v₂).trans ?_))
      · congr 1
        funext i
        cases i <;> rfl
      · congr 1
        funext i
        cases i <;> rfl
  refine ⟨(skeinRelations A o _).liftQ (Finsupp.linearCombination R val) hbody,
    fun n Ls G' k' r' D' d v hG' => ?_⟩
  show Finsupp.linearCombination R val (Finsupp.single _ 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  exact hval n Ls G' d v k' r' _ G' D' (G'.isIsotopyTo_refl) hG'

end HandleChart

end Lasagna

end
