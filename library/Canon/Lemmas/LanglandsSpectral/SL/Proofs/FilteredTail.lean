import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalCriterion
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.SmallSubcomplexes
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.FilteredContractible

/-!
# Tails of filtered quasicategories

A left fibration with a contraction over a `κ`-filtered quasicategory `K`, as the objects under a
vertex, is `κ`-filtered: the cone of a diagram in it with the contraction has a cocone in `K`,
whose lift contracts the diagram to a constant one (Lurie, *Higher topos theory*,
Lemma 5.3.1.20).  It is cofinal in `K`: a finite diagram of pairs of an object of it and an arrow
out of an object of `K` is contracted by a cocone on the two cones glued along their bases.

## Main results

* `LanglandsSpectral.isCardinalFiltered_of_contraction`: filteredness.
* `LanglandsSpectral.isCofinal_of_contraction`: cofinality.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {F K X N : SSet.{u}} {κ : Cardinal.{w}}

/-- The image of a cylinder on fewer than `κ` cells, with a further vertex, has fewer than `κ`
cells. -/
theorem hasCardinalLT_range_cylinder (hκ : κ.IsRegular) (f : N ⊗ Δ[1] ⟶ X) (m : X _⦋0⦌)
    (hN : HasCardinalLT (Σ n, N.nonDegenerate n) κ) :
    HasCardinalLT (Σ n, ((Subcomplex.range f ⊔ Subcomplex.ofSimplex m : X.Subcomplex) :
      SSet.{u}).nonDegenerate n) κ := by
  let L : (Σ n, N.nonDegenerate n) ⊕ PUnit.{1} → X.Subcomplex := Sum.elim
    (fun s => Subcomplex.range ((SSet.yonedaEquiv.symm s.2.1) ▷ Δ[1] ≫ f))
    fun _ => Subcomplex.ofSimplex m
  have hL : Subcomplex.range f ⊔ Subcomplex.ofSimplex m = ⨆ i, L i := by
    refine le_antisymm (sup_le ?_ (le_iSup L (Sum.inr ⟨⟩))) (iSup_le ?_)
    · rintro ⟨⟨n⟩⟩ _ ⟨⟨x, t⟩, rfl⟩
      obtain ⟨d, φ, -, y, rfl⟩ := N.exists_nonDegenerate (n := n) x
      refine le_iSup L (Sum.inl ⟨d, y⟩) _ ⟨(stdSimplex.objEquiv.symm φ, t), ?_⟩
      rfl
    · rintro (s | s)
      · exact le_sup_of_le_left (by rintro d _ ⟨z, rfl⟩; exact ⟨_, rfl⟩)
      · exact le_sup_right
  rw [hL]
  refine hasCardinalLT_nonDegenerate_iSup hκ ?_ L ?_
  · exact (hasCardinalLT_sum_iff _ _ _ hκ.aleph0_le).2
      ⟨hN, hasCardinalLT_of_finite _ κ hκ.aleph0_le⟩
  · rintro (s | s)
    · exact hasCardinalLT_nonDegenerate_range _ (hasCardinalLT_nonDegenerate_of_finite hκ)
    · exact hasCardinalLT_nonDegenerate_ofSimplex hκ m

/-- **A left fibration with a contraction over a filtered quasicategory is filtered.** -/
theorem isCardinalFiltered_of_contraction {φ : F ⟶ K} (hφ : leftFibrations φ) {m₀ : F _⦋0⦌}
    (c : F ⊗ Δ[1] ⟶ F) (hc₀ : ι₀ ≫ c = SSet.const m₀) (hc₁ : ι₁ ≫ c = 𝟙 F)
    (hκ : κ.IsRegular) (hK : SSet.IsCardinalFiltered.{w} κ K) :
    SSet.IsCardinalFiltered.{w} κ F := by
  have : Quasicategory K := hK.1
  have := hφ.innerFibration
  have : Quasicategory F := quasicategory_of_innerFibration φ
  refine ⟨inferInstance, fun A p hA => ?_⟩
  let R : F.Subcomplex := Subcomplex.range (p ▷ Δ[1] ≫ c) ⊔ Subcomplex.ofSimplex m₀
  have hR : HasCardinalLT (Σ n, (R : SSet.{u}).nonDegenerate n) κ :=
    hasCardinalLT_range_cylinder hκ _ _ hA
  obtain ⟨cq⟩ := hK.2 (R : SSet.{u}) (R.ι ≫ φ) hR
  let G := coconeCylinder cq
  let d := coconeApex cq
  have hG₁ : ι₁ ≫ G = SSet.const d := ι₁_coconeCylinder cq
  obtain ⟨Φ, hΦ, hΦ₀⟩ := hφ.exists_homotopy_lift₀ G R.ι (ι₀_coconeCylinder cq).symm
  let m' : (R : SSet.{u}) _⦋0⦌ := ⟨m₀, Or.inr (Subcomplex.mem_ofSimplex_obj m₀)⟩
  let j : A ⊗ Δ[1] ⟶ (R : SSet.{u}) := Subcomplex.lift (p ▷ Δ[1] ≫ c) le_sup_left
  let top : A ⟶ (R : SSet.{u}) := ι₁ ≫ j
  have htop : top ≫ R.ι = p := by
    simp only [top, j, Category.assoc, Subcomplex.lift_ι]
    rw [ι₁_comp_assoc, hc₁, Category.comp_id]
  have hj₀ : ι₀ ≫ j = SSet.const m' := by
    rw [← cancel_mono R.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, hc₀, comp_const,
      const_comp]
    rfl
  let m := (ι₁ ≫ Φ).app _ m'
  let B : A ⊗ Δ[1] ⟶ F := j ≫ ι₁ ≫ Φ
  have hB₀ : ι₀ ≫ B = SSet.const m := by rw [← Category.assoc, hj₀, const_comp]
  have hA₀ : ι₀ ≫ top ▷ Δ[1] ≫ Φ = p := by rw [ι₀_comp_assoc, hΦ₀, htop]
  have hA₁ : ι₁ ≫ top ▷ Δ[1] ≫ Φ = ι₁ ≫ B := by
    rw [ι₁_comp_assoc]
    exact Category.assoc _ _ _
  have hBφ : B ≫ φ = SSet.const d := by
    simp only [B, Category.assoc]
    rw [hΦ, hG₁, comp_const]
  have hB : InfinityCat.IsInvertibleTransformation B := fun k => by
    have h : K.IsInvertibleEdge (φ.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      B))) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hBφ,
        ← comp_const (fst A (Δ[1] : SSet.{u})) d, component_fst_comp, SSet.const_app_vertex]
      exact ⟨(Edge.InvStruct.invStructId d).ofEq rfl⟩
    obtain ⟨I⟩ := hφ.isInvertibleEdge_of_map h
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  have := MapEdge.isIso_cls B hB₀ rfl hB
  obtain ⟨G', hG'₀, hG'₁, -⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls (top ▷ Δ[1] ≫ Φ) hA₀ hA₁ ≫ inv (MapEdge.cls B hB₀ rfl))
  obtain ⟨q, -⟩ := exists_coconeCylinder_eq G' m hG'₀ hG'₁
  exact ⟨q⟩

/-- **A left fibration with a contraction over a filtered quasicategory is cofinal.** -/
theorem isCofinal_of_contraction {φ : F ⟶ K} (hφ : leftFibrations φ) {m₀ : F _⦋0⦌}
    (c : F ⊗ Δ[1] ⟶ F) (hc₀ : ι₀ ≫ c = SSet.const m₀) (hc₁ : ι₁ ≫ c = 𝟙 F)
    (hκ : Cardinal.aleph0 ≤ κ) (hK : SSet.IsCardinalFiltered.{w} κ K) : SSet.IsCofinal φ := by
  have : Quasicategory K := hK.1
  refine KanExtensions.isCofinal_of_isContractible_underSlices _ fun d =>
    isContractible_of_finite_eqvGen_homotopy fun T _ t => ?_
  obtain ⟨b', c', -, hc'₀, hc'₁, -⟩ := KanExtensions.exists_contraction_sliceUnderVertex d
  let π := InfinityFoundations.sliceUnderVertexForget d
  let cone := pushout (ι₀ : T ⟶ T ⊗ Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from T)
  have : cone.Finite :=
    finite_of_isColimit (colimit.isColimit
      (span (ι₀ : T ⟶ T ⊗ Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from T))) <| by
      rintro (_ | _ | _) <;> dsimp <;> infer_instance
  let body : T ⊗ Δ[1] ⟶ cone := pushout.inl _ _
  let top : T ⟶ cone := ι₁ ≫ body
  let glued := pushout top top
  have : glued.Finite :=
    finite_of_isColimit (colimit.isColimit (span top top)) <| by
      rintro (_ | _ | _) <;> dsimp <;> infer_instance
  let ψ₁ : cone ⟶ F := pushout.desc ((t ≫ pullback.fst φ π) ▷ Δ[1] ≫ c) (SSet.const m₀)
    (by rw [ι₀_comp_assoc, hc₀, comp_const, comp_const])
  let ψ₂ : cone ⟶ sliceUnderVertex d := pushout.desc ((t ≫ pullback.snd φ π) ▷ Δ[1] ≫ c') b'
    (by
      rw [ι₀_comp_assoc, hc'₀, ← Category.assoc]
      exact congrArg (· ≫ b') (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hψ₁ : top ≫ ψ₁ = t ≫ pullback.fst φ π := by
    simp only [top, body, ψ₁, Category.assoc, pushout.inl_desc]
    rw [ι₁_comp_assoc, hc₁, Category.comp_id]
  have hψ₂ : top ≫ ψ₂ = t ≫ pullback.snd φ π := by
    simp only [top, body, ψ₂, Category.assoc, pushout.inl_desc]
    rw [ι₁_comp_assoc, hc'₁, Category.comp_id]
  let ψ : glued ⟶ K := pushout.desc (ψ₁ ≫ φ) (ψ₂ ≫ π)
    (by rw [reassoc_of% hψ₁, reassoc_of% hψ₂, pullback.condition])
  obtain ⟨v, G, hG₀, hG₁⟩ := hK.exists_homotopy_const hκ glued ψ
  obtain ⟨Φ₁, hΦ₁, hΦ₁₀⟩ := hφ.exists_homotopy_lift₀ (pushout.inl top top ▷ Δ[1] ≫ G) ψ₁
    (by rw [ι₀_comp_assoc, hG₀, pushout.inl_desc])
  obtain ⟨Φ₂, hΦ₂₀, hΦ₂⟩ := KanExtensions.exists_lift_sliceUnderVertex d ψ₂
    (pushout.inr top top ▷ Δ[1] ≫ G) (by rw [ι₀_comp_assoc, hG₀, pushout.inr_desc])
  let A : T ⊗ Δ[1] ⟶ pullback φ π := pullback.lift (top ▷ Δ[1] ≫ Φ₁) (top ▷ Δ[1] ≫ Φ₂) (by
    rw [Category.assoc, hΦ₁, Category.assoc, hΦ₂, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, pushout.condition])
  have hend₁ : (ι₁ ≫ Φ₁) ≫ φ = SSet.const v := by
    rw [Category.assoc, hΦ₁, ι₁_comp_assoc, hG₁, comp_const]
  have hend₂ : (ι₁ ≫ Φ₂) ≫ π = SSet.const v := by
    rw [Category.assoc, hΦ₂, ι₁_comp_assoc, hG₁, comp_const]
  let fin : cone ⟶ pullback φ π := pullback.lift (ι₁ ≫ Φ₁) (ι₁ ≫ Φ₂) (hend₁.trans hend₂.symm)
  let apex : Δ[0] ⟶ pullback φ π := pushout.inr _ _ ≫ fin
  have hA₀ : ι₀ ≫ A = t := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, hΦ₁₀, hψ₁]
    · rw [Category.assoc, pullback.lift_snd, ι₀_comp_assoc, hΦ₂₀, hψ₂]
  have hA₁ : ι₁ ≫ A = ι₁ ≫ body ≫ fin := by
    refine pullback.hom_ext ?_ ?_
    · simp only [A, fin, top, Category.assoc, pullback.lift_fst]
      rw [ι₁_comp_assoc, Category.assoc]
    · simp only [A, fin, top, Category.assoc, pullback.lift_snd]
      rw [ι₁_comp_assoc, Category.assoc]
  have hB₀ : ι₀ ≫ body ≫ fin = SSet.const (SSet.yonedaEquiv apex) := by
    rw [reassoc_of% (pushout.condition (f := (ι₀ : T ⟶ T ⊗ Δ[1]))
        (g := SSet.stdSimplex.isTerminalObj₀.from T)),
      ← Equiv.symm_apply_apply SSet.yonedaEquiv (pushout.inr _ _ ≫ fin),
      SSet.yonedaEquiv_symm_zero, comp_const]
  have hm : ∀ (f g : T ⟶ pullback φ π) (H : T ⊗ Δ[1] ⟶ pullback φ π), ι₀ ≫ H = f →
      ι₁ ≫ H = g → Nonempty (Homotopy f g) := fun f g H h₀ h₁ =>
    ⟨RelativeMorphism.Homotopy.mk H h₀ h₁ (by ext k ⟨⟨x, hx⟩, _⟩ <;> exact False.elim hx)⟩
  exact ⟨SSet.yonedaEquiv apex, .trans _ _ _ (.rel _ _ (hm _ _ A hA₀ hA₁))
    (.symm _ _ (.rel _ _ (hm _ _ (body ≫ fin) hB₀ rfl)))⟩

end LanglandsSpectral
