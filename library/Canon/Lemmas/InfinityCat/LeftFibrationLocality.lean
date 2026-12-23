import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# A calculus of locality for left fibrations

Locality along maps over the base composes and cancels, and holds along homotopy equivalences
over the base.  For a monomorphism it is the same as restriction being a trivial fibration, and
as stable extension of coCartesian sections.

## Main results

* `SSet.IsLocalAlong.comp`, `SSet.IsLocalAlong.of_comp_left`, `SSet.IsLocalAlong.of_comp_right`.
* `SSet.isLocalAlong_of_homotopyInverse`.
* `SSet.restricts_iff_isLocalAlong`, `SSet.isLocalAlong_iff_isStablyExtendable`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat

noncomputable section

namespace SSet

namespace leftFibrations

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A left fibration lifts edges from their sources. -/
theorem exists_lift_edge (hp : leftFibrations p) (x : X _⦋0⦌) (f : S _⦋1⦌)
    (hf : S.δ 1 f = p.app _ x) : ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f := by
  have := hp _ (.intro (n := 0) 0 (by decide))
  have sq : CommSq ((Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ SSet.const x)
      (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι p (yonedaEquiv.symm f) :=
    ⟨horn.hom_ext' fun j hj => by
      obtain rfl : j = 1 := by fin_cases j <;> simp_all
      rw [horn.ι_ι_assoc, Category.assoc, const_comp, comp_const, comp_const]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hf]⟩
  refine ⟨yonedaEquiv sq.lift, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 2) 1 (by decide), Category.assoc,
      sq.fac_left, comp_const, comp_const, yonedaEquiv_const]
  · rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- Every edge of a left fibration is coCartesian. -/
theorem isCoCartesianEdge (hp : leftFibrations p) (e : X _⦋1⦌) : IsCoCartesianEdge p e := by
  intro n σ₀ τ w _
  have := hp _ (.intro (n := n + 1) 0 Fin.last_pos)
  have sq : CommSq σ₀ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι p τ := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A left fibration is a coCartesian fibration. -/
theorem isCoCartesianFibration (hp : leftFibrations p) : IsCoCartesianFibration p :=
  ⟨hp.innerFibration, fun x f hf =>
    (hp.exists_lift_edge x f hf).imp fun e he => ⟨he.1, he.2, hp.isCoCartesianEdge e⟩⟩

end leftFibrations

variable {B : SSet.{u}} {W : Over B}

section calculus

variable {T T' T'' : Over B}

/-- Restriction is functorial. -/
theorem precomp_comp (g : T ⟶ T') (g' : T' ⟶ T'') (W : Over B) :
    mapOver.precomp (g ≫ g').left (Over.w (g ≫ g')) W.hom =
      mapOver.precomp g'.left (Over.w g') W.hom ≫ mapOver.precomp g.left (Over.w g) W.hom := by
  ext n h
  exact Subtype.ext (by
    change ((g.left ≫ g'.left) ▷ _) ≫ h.1 = (g.left ▷ _) ≫ (g'.left ▷ _) ≫ h.1
    rw [comp_whiskerRight, Category.assoc])

/-- Restriction along an identity is the identity. -/
theorem precomp_id (T W : Over B) :
    mapOver.precomp (𝟙 T : T ⟶ T).left (Over.w (𝟙 T)) W.hom = 𝟙 _ := by
  ext n h
  exact Subtype.ext (by
    change ((𝟙 T.left) ▷ _) ≫ h.1 = h.1
    rw [id_whiskerRight, Category.id_comp])

/-- Locality composes. -/
theorem IsLocalAlong.comp {g : T ⟶ T'} {g' : T' ⟶ T''} (h : IsLocalAlong g W)
    (h' : IsLocalAlong g' W) : IsLocalAlong (g ≫ g') W := by
  rw [isLocalAlong_iff_isEquivalence_precomp] at h h' ⊢
  exact precomp_comp g g' W ▸ h'.comp h

/-- Locality cancels on the left. -/
theorem IsLocalAlong.of_comp_left {g : T ⟶ T'} {g' : T' ⟶ T''} (h : IsLocalAlong g W)
    (h' : IsLocalAlong (g ≫ g') W) : IsLocalAlong g' W := by
  rw [isLocalAlong_iff_isEquivalence_precomp] at h h' ⊢
  rw [precomp_comp] at h'
  exact h.of_comp_right h'

/-- Locality cancels on the right. -/
theorem IsLocalAlong.of_comp_right {g : T ⟶ T'} {g' : T' ⟶ T''} (h' : IsLocalAlong g' W)
    (h : IsLocalAlong (g ≫ g') W) : IsLocalAlong g W := by
  rw [isLocalAlong_iff_isEquivalence_precomp] at h h' ⊢
  rw [precomp_comp] at h
  exact h'.of_comp_left h

/-- Maps joined by a homotopy over the base restrict by naturally equivalent maps. -/
theorem areNaturallyEquivalent_precomp (hW : leftFibrations W.hom) {f g : T ⟶ T'}
    (H : T.left ⊗ Δ[1] ⟶ T'.left) (h₀ : ι₀ ≫ H = f.left) (h₁ : ι₁ ≫ H = g.left)
    (hH : H ≫ T'.hom = fst _ _ ≫ T.hom) :
    AreNaturallyEquivalent (mapOver.precomp f.left (Over.w f) W.hom)
      (mapOver.precomp g.left (Over.w g) W.hom) := by
  have := hW.kanComplex_mapOver T.hom
  let N := mapOver T'.hom W.hom
  let c : T.left ⊗ (N ⊗ Δ[1]) ⟶ (T.left ⊗ Δ[1]) ⊗ N :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)
  have hc₀ : (T.left ◁ (ι₀ : N ⟶ N ⊗ Δ[1])) ≫ c = (ι₀ : T.left ⟶ _) ▷ N := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [c]
    · simp [c]
  have hc₁ : (T.left ◁ (ι₁ : N ⟶ N ⊗ Δ[1])) ≫ c = (ι₁ : T.left ⟶ _) ▷ N := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [c]
    · simp [c]
  let Ψ : T.left ⊗ (N ⊗ Δ[1]) ⟶ W.left := c ≫ (H ▷ N) ≫ mapOver.ev T'.hom W.hom
  have hΨ : Ψ ≫ W.hom = fst _ _ ≫ T.hom := by
    change (c ≫ (H ▷ N) ≫ mapOver.ev _ _) ≫ W.hom = _
    rw [Category.assoc, Category.assoc, mapOver.ev_comp, whiskerRight_fst_assoc, hH,
      lift_fst_assoc, lift_fst_assoc]
  refine ⟨mapOver.curry T.hom W.hom Ψ hΨ, ?_, ?_, fun _ => isInvertibleEdge_of_kanComplex _⟩
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      mapOver.whiskerLeft_precomp_ev]
    change _ ≫ c ≫ (H ▷ N) ≫ mapOver.ev _ _ = _
    rw [reassoc_of% hc₀, ← comp_whiskerRight_assoc, h₀]
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      mapOver.whiskerLeft_precomp_ev]
    change _ ≫ c ≫ (H ▷ N) ≫ mapOver.ev _ _ = _
    rw [reassoc_of% hc₁, ← comp_whiskerRight_assoc, h₁]

/-- A left fibration is local along a map with a homotopy inverse over the base. -/
theorem isLocalAlong_of_homotopyInverse (hW : leftFibrations W.hom) (f : T ⟶ T') (g : T' ⟶ T)
    (H : T.left ⊗ Δ[1] ⟶ T.left) (h₀ : ι₀ ≫ H = 𝟙 _) (h₁ : ι₁ ≫ H = f.left ≫ g.left)
    (hH : H ≫ T.hom = fst _ _ ≫ T.hom)
    (K : T'.left ⊗ Δ[1] ⟶ T'.left) (k₀ : ι₀ ≫ K = 𝟙 _) (k₁ : ι₁ ≫ K = g.left ≫ f.left)
    (hK : K ≫ T'.hom = fst _ _ ≫ T'.hom) : IsLocalAlong f W := by
  have := hW.kanComplex_mapOver T.hom
  have := hW.kanComplex_mapOver T'.hom
  rw [isLocalAlong_iff_isEquivalence_precomp]
  refine ⟨inferInstance, inferInstance, mapOver.precomp g.left (Over.w g) W.hom, ?_, ?_⟩
  · have e := areNaturallyEquivalent_precomp hW (f := 𝟙 T') (g := g ≫ f) K k₀ k₁ hK
    rwa [precomp_id, precomp_comp] at e
  · have e := (areNaturallyEquivalent_precomp hW (f := 𝟙 T) (g := f ≫ g) H h₀ h₁ hH).symm
    rwa [precomp_id, precomp_comp] at e

/-- A left fibration is local along an isomorphism. -/
theorem isLocalAlong_of_isIso (hW : leftFibrations W.hom) (f : T ⟶ T') [IsIso f] :
    IsLocalAlong f W :=
  isLocalAlong_of_homotopyInverse hW f (inv f) (fst _ _) (ι₀_fst _)
    (by rw [ι₁_fst, ← Over.comp_left, IsIso.hom_inv_id]; rfl) rfl
    (fst _ _) (ι₀_fst _)
    (by rw [ι₁_fst, ← Over.comp_left, IsIso.inv_hom_id]; rfl) rfl

/-- For a monomorphism, locality is restriction being a trivial fibration. -/
theorem restricts_iff_isLocalAlong (hW : leftFibrations W.hom) (g : T ⟶ T') [Mono g.left] :
    LeftLocalization.Restricts g W ↔ IsLocalAlong g W := by
  refine ⟨isLocalAlong_of_restricts hW, fun h => ?_⟩
  rw [isLocalAlong_iff_isEquivalence_precomp] at h
  have hl := hW.leftFibrations_precomp g.left (Over.w g)
  have := hl.innerFibration
  refine LeftLocalization.restricts_of_boundary fun n => ⟨fun {a τ} sq => ?_⟩
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_lift_boundary
    (fun x e he _ => hl.exists_lift_edge x e he) a τ sq.w
  exact ⟨⟨⟨σ, hσ, hσ'⟩⟩⟩

end calculus

/-- Locality along a simplicial subset is stable extension of coCartesian sections from it. -/
theorem isLocalAlong_iff_isStablyExtendable {Y : SSet.{u}} (v : Y ⟶ B) (A : Y.Subcomplex)
    (hW : leftFibrations W.hom) :
    IsLocalAlong (Over.homMk A.ι rfl : Over.mk (A.ι ≫ v) ⟶ Over.mk v) W ↔
      IsStablyExtendable W.hom A (Set.univ : Set (Y _⦋1⦌)) v := by
  have hm : Mono (Over.homMk A.ι rfl : Over.mk (A.ι ≫ v) ⟶ Over.mk v).left :=
    inferInstanceAs (Mono A.ι)
  rw [← restricts_iff_isLocalAlong hW]
  constructor
  · intro h P P' f hf _
    obtain ⟨w, hw, hwu, hwv⟩ := LeftLocalization.exists_extension
      (h _ (MorphismProperty.monomorphisms.infer_property P'.ι))
      (Subcomplex.unionProd.ι₁ A P' ≫ f) (Subcomplex.unionProd.ι₂ A P' ≫ f)
      (by rw [Category.assoc, hf, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]; rfl)
      (by rw [Category.assoc, hf, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc]; rfl)
      (by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ f) (Subcomplex.unionProd.isPushout A P').w)
    refine ⟨w, ?_, hw, fun e _ => hW.isCoCartesianEdge _⟩
    apply (Subcomplex.unionProd.isPushout A P').hom_ext
    · rw [Subcomplex.unionProd.ι₁_ι_assoc]; exact hwu
    · rw [Subcomplex.unionProd.ι₂_ι_assoc]; exact hwv
  · intro h
    refine LeftLocalization.restricts_of_boundary fun n =>
      LeftLocalization.hasLiftingProperty_restr _ _ _ fun u v' hu hv huv => ?_
    let U : (Y ⊗ Δ[n] : SSet.{u}).Subcomplex := A.unionProd ∂Δ[n]
    let a : (U : SSet.{u}) ⟶ W.left :=
      (Subcomplex.unionProd.isPushout A ∂Δ[n]).desc u v' huv
    have ha₁ : Subcomplex.unionProd.ι₁ A ∂Δ[n] ≫ a = u := IsPushout.inl_desc _ _ _ _
    have ha₂ : Subcomplex.unionProd.ι₂ A ∂Δ[n] ≫ a = v' := IsPushout.inr_desc _ _ _ _
    have ha : a ≫ W.hom = U.ι ≫ fst _ _ ≫ v := by
      apply (Subcomplex.unionProd.isPushout A ∂Δ[n]).hom_ext
      · rw [reassoc_of% ha₁, hu, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]; rfl
      · rw [reassoc_of% ha₂, hv, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc]; rfl
    obtain ⟨F, hF, hFp, -⟩ := h Δ[n] ∂Δ[n] a ha fun e _ => hW.isCoCartesianEdge _
    exact ⟨F, hFp, by rw [← ha₁, ← hF, Subcomplex.unionProd.ι₁_ι_assoc]; rfl,
      by rw [← ha₂, ← hF, Subcomplex.unionProd.ι₂_ι_assoc]; rfl⟩

end SSet
