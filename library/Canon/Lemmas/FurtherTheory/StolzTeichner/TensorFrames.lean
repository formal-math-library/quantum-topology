import Canon.Lemmas.FurtherTheory.StolzTeichner.Frames

/-!
# Frames of tensor products

The products of two global frames are a frame of the tensor product.

## Main results

* `FurtherTheory.ModuleSheaf.Bilinear.IsTensor.isFrame`
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.ModuleSheaf

variable {S : CSManifold.{u}} {V V' W : ModuleSheaf S} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem freeHom_basisSection [DecidableEq ι] (v : ι → V.sections ⊤)
    (hv : ∀ i, V.parity ⊤ (v i) = v i) (i : ι) : (freeHom v hv).app ⊤ (basisSection i) = v i := by
  refine (freeHom_apply v hv _).trans ((Fintype.sum_eq_single i fun j hj => ?_).trans ?_)
  · change (Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) j • _ = _
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · change (Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) i • _ = _
    rw [Pi.single_eq_same, one_smul, V.restrict_refl]

/-- A free even generator is a frame. -/
theorem IsFreeOn.isFrame {e : V.sections ⊤} (he : V.IsFreeOn e) (hp : V.parity ⊤ e = e) :
    V.IsFrame fun _ : Fin 1 => e := by
  refine ⟨fun _ => hp, fun U h => ?_⟩
  let := S.functionsTopology U
  refine (congrArg IsHomeomorph (funext fun a => ?_)).mp
    ((he U).comp (Homeomorph.funUnique (Fin 1) _).isHomeomorph)
  simp [Fintype.linearCombination_apply]

/-- A global frame identifies the family with a free one. -/
theorem IsFrame.exists_inverse {e : ι → V.sections ⊤} (he : V.IsFrame e) :
    ∃ K : Hom (.id S) V (freeFamily S ι), K.comp (freeHom e he.1) = .id _ ∧
      (freeHom e he.1).comp K = .id V := by
  classical
  let K : Hom (.id S) V (freeFamily S ι) := .ofLinear (fun U => he.lift basisSection le_top)
    (fun U => he.continuous_lift _ _) (fun h x => he.lift_restrict _ h le_top x)
    fun U x => he.lift_parity parity_basisSection le_top x
  have hK : ∀ i, K.app ⊤ (e i) = basisSection i := fun i => by
    have := he.lift_apply (W := freeFamily S ι) basisSection (le_refl ⊤) i
    rwa [V.restrict_refl, (freeFamily S ι).restrict_refl] at this
  refine ⟨K, hom_free_ext fun i =>
    (congrArg (K.app ⊤) (freeHom_basisSection e he.1 i)).trans (hK i), Hom.ext_app fun U x => ?_⟩
  refine DFunLike.congr_fun (he.hom_ext (l := ((freeHom e he.1).comp K).linearMap U)
    (l' := LinearMap.id) le_top fun i => ?_) x
  refine (((freeHom e he.1).comp K).app_restrict le_top (e i)).trans (congrArg _ ?_)
  exact (congrArg ((freeHom e he.1).app ⊤) (hK i)).trans (freeHom_basisSection e he.1 i)

/-- The products of two global frames are a frame of the tensor product. -/
theorem Bilinear.IsTensor.isFrame {m : Bilinear V V' W} (hm : m.IsTensor) {e : ι → V.sections ⊤}
    {e' : κ → V'.sections ⊤} (he : V.IsFrame e) (he' : V'.IsFrame e') :
    W.IsFrame fun p : ι × κ => m.app ⊤ (e p.1) (e' p.2) := by
  classical
  obtain ⟨K, hK, hK'⟩ := he.exists_inverse
  obtain ⟨K', h, h'⟩ := he'.exists_inverse
  obtain ⟨L, hL, -⟩ := hm _ (outer.precomp K K')
  obtain ⟨L', hL', -⟩ := isTensor_outer W (m.precomp (freeHom e he.1) (freeHom e' he'.1))
  have app {V₁ V₂ : ModuleSheaf S} {A B : Hom (.id S) V₁ V₂} (h : A = B) U x :
      A.app U x = B.app U x :=
    congrArg (fun A : Hom (.id S) V₁ V₂ => A.app U x) h
  have e₁ : L'.comp L = .id W := (hm W m).unique (fun U x y =>
    (congrArg (L'.app U) (hL U x y)).trans ((hL' U _ _).trans
      (congrArg₂ (m.app U · ·) (app hK' U x) (app h' U y)))) fun _ _ _ => rfl
  have e₂ : L.comp L' = .id _ := (isTensor_outer _ outer).unique (fun U x y =>
    (congrArg (L.app U) (hL' U x y)).trans ((hL U _ _).trans
      (congrArg₂ (outer.app U · ·) (app hK U x) (app h U y)))) fun _ _ _ => rfl
  refine ⟨fun p => (m.app_parity ⊤ _ _).trans (congrArg₂ (m.app ⊤ · ·) (he.1 _) (he'.1 _)),
    fun U hU => ?_⟩
  let := S.functionsTopology U
  have e₃ : ⇑(Fintype.linearCombination (S.functions U) fun p : ι × κ =>
      W.restrict hU (m.app ⊤ (e p.1) (e' p.2))) = L'.app U := funext fun a => by
    refine (Fintype.linearCombination_apply _ _ _).trans
      ((Finset.sum_congr rfl fun p _ => ?_).trans (hom_free_apply L' a).symm)
    rw [← outer_basisSection, hL']
    exact congrArg (fun x => a p • W.restrict le_top x) (congrArg₂ (m.app ⊤ · ·)
      (freeHom_basisSection e he.1 _) (freeHom_basisSection e' he'.1 _)).symm
  rw [e₃]
  exact (Homeomorph.mk ⟨L'.app U, L.app U, app e₂ U, app e₁ U⟩ (L'.continuous U)
    (L.continuous U)).isHomeomorph

end FurtherTheory.ModuleSheaf

end
