import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.ModuleUnit.PromotedLiftsFibre

/-!
# A section of the lifts of pairs

The map of a coCartesian edge forgetting the promoted point to its pair is a trivial fibration:
on fibres it is an equivalence, and an invertible edge of pairs lifts from any edge over its
source.  So it has a section: every pair of an object of `q` over itself and of the module is the
pair of such an edge, coherently.

## Main results

* `InfinityCat.promotedLifts.rlp_toDomain`
* `InfinityCat.promotedLifts.exists_section`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

namespace promotedLifts

/-- The two sides of a square through a point of the diagonal agree there. -/
theorem app_diagonal {X : SSet.{u}} (W : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (lift (𝟙 _) (SSet.const v) ≫ W).app _ v = (lift (SSet.const v) (𝟙 _) ≫ W).app _ v :=
  congrArg (fun z => W.app (op ⦋0⦌) z)
    (Prod.ext (const_app_zero (X := (Δ[1] : SSet.{u})) v v).symm (const_app_zero v v))

variable (h : IsCommutativeModule q s r)
include h

/-- A family of coCartesian edges over a path of pairs, from an edge over its start, when the two
sides of the path in the algebra and in the module are invertible. -/
theorem exists_square_over_path (b : Δ[1] ⟶ selfDomain q s r) (x : (promotedLifts s) _⦋0⦌)
    (hx : b.app _ (stdSimplex.obj₀Equiv.symm 0) = (toDomain h).app _ x)
    (hw : (algebraOverMarked q Unit).IsInvertibleEdge
      (SSet.yonedaEquiv (b ≫ ι₀ ≫ pairHomotopy q s r)))
    (hm : M.IsInvertibleEdge (SSet.yonedaEquiv (b ≫ selfDomain.sndVar q s r))) :
    ∃ H : Δ[1] ⊗ Δ[1] ⟶ M, H ≫ h.toAlgebraOver = b ▷ Δ[1] ≫ pairHomotopy q s r ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H =
        lift (SSet.const x) (𝟙 _) ≫ homotopy s ∧
      ι₁ ≫ H = b ≫ selfDomain.sndVar q s r ∧
      ∀ k : (Δ[1] : SSet.{u}) _⦋0⦌,
        IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) := by
  obtain ⟨-, hWq, hφi, hlift⟩ := h.isIsofibration
  have := hWq
  have := hφi
  have hs := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let α : Δ[1] ⟶ M := lift (SSet.const x) (𝟙 _) ≫ homotopy s
  let W : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ algebraOverMarked q Unit :=
    b ▷ Δ[1] ≫ pairHomotopy q s r
  have hα : α ≫ h.toAlgebraOver = lift (SSet.const (v 0)) (𝟙 _) ≫ W := by
    rw [Category.assoc, ← toDomain_pairHomotopy h, lift_whiskerRight_assoc, const_comp,
      lift_whiskerRight_assoc, const_comp, hx]
  have hW₀ : lift (𝟙 _) (SSet.const (v 0)) ≫ W = b ≫ ι₀ ≫ pairHomotopy q s r :=
    ι₀_comp_assoc b _
  let w := SSet.yonedaEquiv (b ≫ ι₀ ≫ pairHomotopy q s r)
  obtain ⟨I⟩ := hw
  have hsrc : (algebraOverMarked q Unit).δ 1 w = h.toAlgebraOver.app _ (α.app _ (v 0)) := by
    rw [δ_one_yonedaEquiv, ← hW₀]
    exact (app_diagonal W (v 0)).trans
      (congrArg (fun φ : Δ[1] ⟶ algebraOverMarked q Unit => φ.app _ (v 0)) hα).symm
  obtain ⟨y, f, ⟨J⟩, hf⟩ := hlift (α.app _ (v 0)) ((algebraOverMarked q Unit).δ 0 w)
    (Edge.mk w hsrc rfl) ⟨I.ofEq rfl⟩
  let ε' : Δ[1] ⟶ M := SSet.yonedaEquiv.symm f.edge
  have hf' : h.toAlgebraOver.app _ f.edge = w := hf
  have hε' : ε' ≫ h.toAlgebraOver = lift (𝟙 _) (SSet.const (v 0)) ≫ W := by
    rw [hW₀, yonedaEquiv_symm_comp, hf']
    exact SSet.yonedaEquiv.symm_apply_apply _
  have hε'inv : M.IsInvertibleEdge (SSet.yonedaEquiv ε') := by
    rw [Equiv.apply_symm_apply]
    exact ⟨J.ofEq rfl⟩
  let ε : Δ[1] ⟶ M := b ≫ selfDomain.sndVar q s r
  have hε₀ : ε.app _ (v 0) = α.app _ (v 1) := by
    have e₁ : (selfDomain.sndVar q s r).app _ ((toDomain h).app _ x) =
        (ι₁ ≫ homotopy s).app _ x := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, toDomain_sndVar h]
    have e₂ : (ι₁ ≫ homotopy s).app _ x = α.app _ (v 1) := by
      simp only [α, NatTrans.comp_app, ConcreteCategory.comp_apply]
      refine congrArg (fun z => (homotopy s).app (op ⦋0⦌) z) (Prod.ext ?_ ?_)
      · exact (const_app_zero (X := (Δ[1] : SSet.{u})) x (v 1)).symm
      · exact const_app_zero (X := promotedLifts s) (v 1) x
    simp only [ε, NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hx]
    exact e₁.trans e₂
  obtain ⟨H, hHφ, hH₀, hHε', hHε⟩ := exists_lift_arrow_square (q := h.toAlgebraOver) α W ε' ε hα
    (by rw [yonedaEquiv_symm_app_zero, f.src_eq]) hε₀ hε'
    (by
      change (b ≫ selfDomain.sndVar q s r) ≫ _ = ι₁ ≫ b ▷ Δ[1] ≫ _
      rw [ι₁_comp_assoc, ι₁_pairHomotopy h, Category.assoc])
    hε'inv
  refine ⟨H, hHφ, hH₀, hHε, fun k => ?_⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  have hinv : ∀ g : Δ[1] ⟶ M, M.IsInvertibleEdge (SSet.yonedaEquiv g) →
      IsCoCartesianEdge s (SSet.yonedaEquiv g) := fun g hg => by
    obtain ⟨K⟩ := hg
    exact isCoCartesianEdge_of_isInvertibleEdge hs (Edge.mk' (SSet.yonedaEquiv g)) ⟨K.ofEq rfl⟩
  have h₀ : IsCoCartesianEdge s (SSet.yonedaEquiv α) :=
    TransformationArrows.isCoCartesianEdge_homotopy s _ x
  fin_cases j
  · exact hH₀ ▸ h₀
  · exact isCoCartesianEdge_square hs H (hH₀ ▸ h₀) (hHε' ▸ hinv _ hε'inv) (hHε ▸ hinv _ hm)

/-- A path of pairs with invertible sides lifts from any edge over its start. -/
theorem exists_path_lift (b : Δ[1] ⟶ selfDomain q s r) (x : (promotedLifts s) _⦋0⦌)
    (hx : b.app _ (stdSimplex.obj₀Equiv.symm 0) = (toDomain h).app _ x)
    (hw : (algebraOverMarked q Unit).IsInvertibleEdge
      (SSet.yonedaEquiv (b ≫ ι₀ ≫ pairHomotopy q s r)))
    (hm : M.IsInvertibleEdge (SSet.yonedaEquiv (b ≫ selfDomain.sndVar q s r))) :
    ∃ L : Δ[1] ⟶ promotedLifts s, L ≫ toDomain h = b ∧
      L.app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
  obtain ⟨H, hHφ, hH₀, hHε, hco⟩ := exists_square_over_path h b x hx hw hm
  obtain ⟨L, hL, hLb, hLd⟩ := exists_lift_of_homotopy h b H hHφ hHε hco
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨L, hLd, ?_⟩
  have key : (SSet.const (L.app _ v₀) : Δ[0] ⟶ promotedLifts s) = SSet.const x := by
    refine TransformationArrows.hom_ext ?_ ?_
    · rw [← const_comp, comp_whiskerRight_assoc, hL,
        show (SSet.const x : Δ[0] ⟶ _) ▷ Δ[1] = snd _ _ ≫ lift (SSet.const x) (𝟙 _) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
        show (SSet.const v₀ : Δ[0] ⟶ Δ[1]) ▷ Δ[1] = snd _ _ ≫ lift (SSet.const v₀) (𝟙 _) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), Category.assoc,
        Category.assoc, hH₀]
    · rw [const_comp, const_comp]
      refine congrArg SSet.const ?_
      refine (congrArg (fun φ : Δ[1] ⟶ NMarked.{u} (Fin 2) => φ.app _ v₀) hLb).trans ?_
      refine (congrArg ((selfDomain.toBase q s r).app _) hx).trans ?_
      exact congrArg (fun φ : promotedLifts s ⟶ NMarked.{u} (Fin 2) => φ.app _ x)
        (toDomain_toBase h)
  have := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ promotedLifts s =>
    φ.app _ (stdSimplex.obj₀Equiv.symm 0)) key
  simpa only [const_app_zero] using this

/-- An invertible edge of pairs lifts from any edge over its source. -/
theorem exists_lift_invertible (c : (NMarked.{u} (Fin 2)) _⦋0⦌)
    (x : (fibre (toBase s) c : SSet.{u}) _⦋0⦌)
    (e : (fibre (selfDomain.toBase q s r) c : SSet.{u}) _⦋1⦌)
    (he : (fibre (selfDomain.toBase q s r) c : SSet.{u}).δ 1 e = (fibreToDomain h c).app _ x)
    (hei : (fibre (selfDomain.toBase q s r) c : SSet.{u}).IsInvertibleEdge e) :
    ∃ e' : (fibre (toBase s) c : SSet.{u}) _⦋1⦌,
      (fibre (toBase s) c : SSet.{u}).δ 1 e' = x ∧ (fibreToDomain h c).app _ e' = e := by
  let ι := (fibre (selfDomain.toBase q s r) c).ι
  let b : Δ[1] ⟶ selfDomain q s r := SSet.yonedaEquiv.symm e ≫ ι
  have hb : ∀ {Y : SSet.{u}} (f : selfDomain q s r ⟶ Y),
      Y.IsInvertibleEdge (SSet.yonedaEquiv (b ≫ f)) := fun f => by
    rw [show b ≫ f = SSet.yonedaEquiv.symm e ≫ ι ≫ f from Category.assoc _ _ _,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact LocalizationExistence.isInvertibleEdge_app _ hei
  obtain ⟨L, hL, hL₀⟩ := exists_path_lift h b x.1
    (congrArg Subtype.val ((yonedaEquiv_symm_app_zero e).trans he)) (hb _) (hb _)
  have hLc : L ≫ toBase s = SSet.const c := by
    rw [← toDomain_toBase h, reassoc_of% hL]
    change (SSet.yonedaEquiv.symm e ≫ ι) ≫ _ = _
    rw [Category.assoc, fibre_ι_comp, comp_const]
  refine ⟨SSet.yonedaEquiv (Subcomplex.lift L (range_le_fibre (toBase s) c L hLc)), ?_, ?_⟩
  · rw [δ_one_yonedaEquiv]
    exact Subtype.ext hL₀
  · refine Subtype.ext ?_
    change (toDomain h).app _ (SSet.yonedaEquiv L) = e.1
    rw [← SSet.yonedaEquiv_comp, hL]
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg (ι.app _) (Equiv.apply_symm_apply _ _))

/-- The map of an edge to its pair is a trivial fibration. -/
theorem rlp_toDomain : (MorphismProperty.monomorphisms SSet.{u}).rlp (toDomain h) := by
  have := innerFibration_toDomain h
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  refine rlp_monomorphisms_of_fibrewise (toDomain_toBase h)
    (TransformationArrows.isCoCartesianFibration_toBase h.isCoCartesianFibration)
    (selfDomain.isCoCartesianFibration h) (fun e => isCoCartesianEdge_toDomain h e) fun c => ?_
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective c
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  refine ⟨fun {a τ} sq => ?_⟩
  have : InnerFibration (fibreToDomain h (NMarked.pt.{u} (ι := Fin 2) m.card)) := by
    refine ⟨?_⟩
    rintro _ _ _ ⟨i, h0, hn⟩
    refine ⟨fun {u v} sq' => ?_⟩
    obtain ⟨ψ, hψ, hψd⟩ := exists_inner_horn_lift (toDomain h) h0 hn
      (u ≫ (fibre (toBase s) _).ι) (v ≫ (fibre (selfDomain.toBase q s r) _).ι)
      ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
        (sq'.w_assoc _)))
    have hb : ψ ≫ toBase s = SSet.const (NMarked.pt.{u} (ι := Fin 2) m.card) := by
      rw [← toDomain_toBase h, reassoc_of% hψd, fibre_ι_comp, comp_const]
    refine ⟨⟨⟨Subcomplex.lift ψ (range_le_fibre _ _ _ hb), ?_, ?_⟩⟩⟩
    · rw [← cancel_mono (fibre (toBase s) _).ι, Category.assoc, Subcomplex.lift_ι, hψ]
    · rw [← cancel_mono (fibre (selfDomain.toBase q s r) _).ι, Category.assoc, ← hψd]
      refine (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
      rw [← Category.assoc, Subcomplex.lift_ι]
  obtain ⟨σ, hσ, hστ⟩ := (isEquivalence_fibreToDomain h m.card).exists_lift_boundary
    (fun x e he hei => exists_lift_invertible h _ x e he hei) a τ sq.w
  exact ⟨⟨⟨σ, hσ, hστ⟩⟩⟩

/-- Every family of pairs is the family of pairs of a family of edges. -/
theorem exists_section :
    ∃ σ : selfDomain q s r ⟶ promotedLifts s, σ ≫ toDomain h = 𝟙 _ := by
  obtain ⟨σ, -, hσ⟩ := exists_lift_of_rlp_mono (rlp_toDomain h)
    (⊥ : (selfDomain q s r).Subcomplex).ι (SSet.Subcomplex.isInitialBot.to _) (𝟙 _)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨σ, hσ⟩

end promotedLifts

end InfinityCat
