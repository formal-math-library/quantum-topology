import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.TensorPairingExistence.CompositeTransport

/-!
# CoCartesian arrows of a module are determined by their images and their ends

Let `(s, r)` be a module over a symmetric monoidal infinity-category `q` and `g` a family of
edges of marked pointed sets that send no point to the marked one.  A family of `s`-coCartesian
arrows over `g` extends along a monomorphism as soon as the families of its images in `q` and
of its ends do, and an edge of starts is coCartesian if the image of it and the edge of ends are
(Lurie, *Higher algebra*, Definition 4.5.1.3: the Segal condition of a module).

## Main results

* `InfinityCat.IsCommutativeModule.exists_arrows`
* `InfinityCat.IsCommutativeModule.isCoCartesianEdge_start`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  MorphismProperty
open MonoidalClosed

namespace InfinityCat

variable {V M B W : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The edge of a family of edges at a vertex, between the ends of the family. -/
theorem ihomEdge_δ {X : SSet.{u}} (g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (w : W _⦋0⦌) :
    X.δ 1 (ihomEdge (g.app _ w)) = (g ≫ arrowEnd X 0).app _ w ∧
      X.δ 0 (ihomEdge (g.app _ w)) = (g ≫ arrowEnd X 1).app _ w := by
  have key : ∀ j : Fin 2, (lift (𝟙 Δ[1]) (SSet.const w) ≫ uncurry g).app _
      (stdSimplex.obj₀Equiv.symm j) = (g ≫ arrowEnd X j).app _ w := fun j => by
    rw [← lift_const_uncurry g j, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    exact congrArg ((uncurry g).app _) (Prod.ext
      (const_app_zero (Y := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm j) w).symm
      (const_app_zero (Y := W) w (stdSimplex.obj₀Equiv.symm j)))
  exact ⟨by rw [ihomEdge_app, δ_one_yonedaEquiv, key 0],
    by rw [ihomEdge_app, δ_zero_yonedaEquiv, key 1]⟩

/-- A family of edges constant at a vertex is the constant family of its edge. -/
theorem uncurry_const {K X : SSet.{u}} (z : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    uncurry (SSet.const z : K ⟶ _) = fst _ _ ≫ SSet.yonedaEquiv.symm (ihomEdge z) := by
  rw [ihomEdge, Equiv.symm_apply_apply, uncurry_eq, ← Category.assoc (fst (Δ[1] : SSet.{u}) K)]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

section generic

variable {L : M ⟶ B} {p : B ⟶ NMarked.{u} Unit}

/-- Transport along an edge that sends no point to the marked one is compatible with the
equivalences of the fibres to products. -/
theorem exists_segal_comparison (hM : IsCoCartesianFibration (L ≫ p))
    (hseg : ∀ n : ℕ, ∃ F : (fibre (L ≫ p) (NMarked.pt n) : SSet.{u}) ⟶
      fibre (L ≫ p) (NMarked.pt 0),
        IsAssociatedFunctor (L ≫ p) (NMarked.forgetEdge Unit n) F ∧
          IsEquivalence (lift (fibreMap (p := L ≫ p) (q := p) L rfl (NMarked.pt n)) F))
    {K : SSet.{u}} {a b : (NMarked.{u} Unit) _⦋0⦌} (φ : Edge a b)
    (hφ : ∀ (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n),
      φ.edge = (nerve.edgeMk f).edge → ∀ i, f i ≠ MarkedPos.marked ())
    {h : K ⊗ Δ[1] ⟶ M} (hh : IsCoCartesianTransformation (L ≫ p) φ.edge h)
    {x : K ⟶ fibre (L ≫ p) a} {y : K ⟶ fibre (L ≫ p) b}
    (h₀ : ι₀ ≫ h = x ≫ (fibre (L ≫ p) a).ι) (h₁ : ι₁ ≫ h = y ≫ (fibre (L ≫ p) b).ι) :
    ∃ (F₀ : (fibre (L ≫ p) a : SSet.{u}) ⟶ fibre (L ≫ p) (NMarked.pt 0))
      (F₁ : (fibre (L ≫ p) b : SSet.{u}) ⟶ fibre (L ≫ p) (NMarked.pt 0)),
        IsEquivalence (lift (fibreMap (p := L ≫ p) (q := p) L rfl a) F₀) ∧
        IsEquivalence (lift (fibreMap (p := L ≫ p) (q := p) L rfl b) F₁) ∧
          AreNaturallyEquivalent (x ≫ F₀) (y ≫ F₁) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = NMarked.pt m :=
    ⟨(nerveEquiv a).card, (nerveEquiv.symm_apply_apply a).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = NMarked.pt n :=
    ⟨(nerveEquiv b).card, (nerveEquiv.symm_apply_apply b).symm⟩
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective φ
  have := hM.1
  obtain ⟨c⟩ : Nonempty (Edge.CompStruct (nerve.edgeMk f) (NMarked.forgetEdge Unit n)
      (NMarked.forgetEdge Unit m)) := (nerve.nonempty_compStruct_iff _ _ _).2 (funext fun i => by
    have hi := hφ m n f rfl i
    rw [MarkedFin.comp_apply]
    rcases hfi : f i with _ | ⟨⟩ | j
    · rfl
    · exact absurd hfi hi
    · rfl)
  obtain ⟨F₀, ⟨η₀, hη₀, hη₀₀, hη₀₁⟩, hE₀⟩ := hseg m
  obtain ⟨F₁, ⟨η₁, hη₁, hη₁₀, hη₁₁⟩, hE₁⟩ := hseg n
  refine ⟨F₀, F₁, hE₀, hE₁, @AreNaturallyEquivalent.symm _ _
    (quasicategory_fibre (L ≫ p) (NMarked.pt 0)) _ _
    (hM.areNaturallyEquivalent_transport_composite c hh
      (h₂ := y ▷ Δ[1] ≫ η₁) (h₃ := x ▷ Δ[1] ≫ η₀) ?_ ?_ ?_ ?_ ?_ ?_)⟩
  · refine ⟨(Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hη₁.1).trans (whiskerRight_snd_assoc _ _ _)), fun k => ?_⟩
    rw [lift_whiskerRight_assoc, const_comp]
    exact hη₁.2 _
  · refine ⟨(Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hη₀.1).trans (whiskerRight_snd_assoc _ _ _)), fun k => ?_⟩
    rw [lift_whiskerRight_assoc, const_comp]
    exact hη₀.2 _
  · rw [h₁, ι₀_comp_assoc, hη₁₀]
  · rw [h₀, ι₀_comp_assoc, hη₀₀]
  · exact (ι₁_comp_assoc _ _).trans ((congrArg (y ≫ ·) hη₁₁).trans (Category.assoc _ _ _).symm)
  · exact (ι₁_comp_assoc _ _).trans ((congrArg (x ≫ ·) hη₀₁).trans (Category.assoc _ _ _).symm)

/-- Over edges that send no point to the marked one the comparison has the lifting property. -/
theorem rlp_toEndLifts_of_segal [Quasicategory W] {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj
      (NMarked.{u} Unit)} (hL : IsIsofibration L) (hp : IsCoCartesianFibration p)
    (hM : IsCoCartesianFibration (L ≫ p))
    (hc : ∀ e : M _⦋1⦌, IsCoCartesianEdge (L ≫ p) e → IsCoCartesianEdge p (L.app _ e))
    (hseg : ∀ n : ℕ, ∃ F : (fibre (L ≫ p) (NMarked.pt n) : SSet.{u}) ⟶
      fibre (L ≫ p) (NMarked.pt 0),
        IsAssociatedFunctor (L ≫ p) (NMarked.forgetEdge Unit n) F ∧
          IsEquivalence (lift (fibreMap (p := L ≫ p) (q := p) L rfl (NMarked.pt n)) F))
    (hg : ∀ (w : W _⦋0⦌) (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n),
      ihomEdge (g.app _ w) = (nerve.edgeMk f).edge → ∀ i, f i ≠ MarkedPos.marked ()) :
    (monomorphisms SSet.{u}).rlp (coCartesianArrowsOver.toEndLifts L p g hc) := by
  refine coCartesianArrowsOver.rlp_toEndLifts hL hp hM hc fun w => ?_
  have := hM.1
  let K : SSet.{u} := fibre (coCartesianArrowsOver.proj (L ≫ p) g) w
  let k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M :=
    (fibre (coCartesianArrowsOver.proj (L ≫ p) g) w).ι ≫ coCartesianArrowsOver.arrow (L ≫ p) g
  let h : K ⊗ Δ[1] ⟶ M := lift (snd _ _) (fst _ _) ≫ uncurry k
  have hend : ∀ j : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ h =
      k ≫ arrowEnd M j := fun j => by
    rw [comp_lift_assoc, lift_snd, lift_fst, lift_const_uncurry]
  obtain ⟨F₀, F₁, hE₀, hE₁, hF⟩ := exists_segal_comparison hM hseg
    (Edge.mk (ihomEdge (g.app _ w)) (ihomEdge_δ g w).1 (ihomEdge_δ g w).2) (hg w) (h := h)
    (x := fibreMapOver (g ≫ arrowEnd (NMarked.{u} Unit) 0) (coCartesianArrowsOver.start (L ≫ p) g)
      coCartesianArrowsOver.start_comp w)
    (y := fibreMapOver (g ≫ arrowEnd (NMarked.{u} Unit) 1) (coCartesianArrowsOver.finish (L ≫ p) g)
      coCartesianArrowsOver.finish_comp w)
    ⟨by
      have e : k ≫ (ihom (Δ[1] : SSet.{u})).map (L ≫ p) = SSet.const (g.app _ w) := by
        rw [Category.assoc, coCartesianArrowsOver.arrow_map, ← Category.assoc, fibre_ι_comp,
          const_comp]
      rw [Category.assoc, ← uncurry_natural_right, e, uncurry_const, lift_fst_assoc]
      rfl,
    fun z => by
      rw [comp_lift_assoc, lift_snd, lift_fst, ← ihomEdge_app]
      exact coCartesianArrowsOver.isCoCartesianEdge_arrow
        ((fibre (coCartesianArrowsOver.proj (L ≫ p) g) w).ι.app _ z)⟩
    (by
      rw [show (ι₀ : K ⟶ K ⊗ Δ[1]) = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hend]
      simp only [fibreMapOver, Subcomplex.lift_ι, k, Category.assoc])
    (by
      rw [show (ι₁ : K ⟶ K ⊗ Δ[1]) = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hend]
      simp only [fibreMapOver, Subcomplex.lift_ι, k, Category.assoc])
  exact ⟨_, inferInstance, F₀, F₁, hE₀, hE₁, hF⟩

end generic

/-- Over edges that send no point to the marked one the coCartesian arrows of a module are
trivially fibred over their images in the fibre product of the bases and their ends. -/
theorem IsCommutativeModule.rlp_toEndLifts [Quasicategory W] (h : IsCommutativeModule q s r)
    {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    (hg : ∀ (w : W _⦋0⦌) (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n),
      ihomEdge (g.app _ w) = (nerve.edgeMk f).edge → ∀ i, f i ≠ MarkedPos.marked ()) :
    ∃ hc : ∀ e : M _⦋1⦌,
      IsCoCartesianEdge ((pullback.lift r s h.comp_eq : M ⟶ pullback q NMarked.collapse) ≫
        pullback.snd q NMarked.collapse) e →
      IsCoCartesianEdge (pullback.snd q NMarked.collapse)
        ((pullback.lift r s h.comp_eq : M ⟶ pullback q NMarked.collapse).app _ e),
    (monomorphisms SSet.{u}).rlp (coCartesianArrowsOver.toEndLifts
      (pullback.lift r s h.comp_eq : M ⟶ pullback q NMarked.collapse)
      (pullback.snd q NMarked.collapse) g hc) := by
  let L : M ⟶ pullback q NMarked.collapse := pullback.lift r s h.comp_eq
  let π := pullback.snd q (NMarked.collapse.{u} (ι := Unit))
  have hs : L ≫ π = s := pullback.lift_snd _ _ _
  have sq := IsPullback.of_hasPullback q (NMarked.collapse.{u} (ι := Unit))
  have hM : IsCoCartesianFibration (L ≫ π) := hs.symm ▸ h.isCoCartesianFibration
  have hc : ∀ e : M _⦋1⦌, IsCoCartesianEdge (L ≫ π) e →
      IsCoCartesianEdge π (L.app _ e) := fun e he => by
    refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [← NatTrans.comp_app_apply, pullback.lift_fst]
    exact h.isCoCartesianEdge_map e (hs ▸ he)
  refine ⟨hc, rlp_toEndLifts_of_segal h.isIsofibration
    (h.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback sq) hM hc ?_ hg⟩
  have key : ∀ (s' : M ⟶ NMarked.{u} Unit), s' = s → ∀ h' : r ≫ q = s' ≫ NMarked.collapse,
      ∀ n : ℕ, ∃ F : (fibre s' (NMarked.pt n) : SSet.{u}) ⟶ fibre s' (NMarked.pt 0),
        IsAssociatedFunctor s' (NMarked.forgetEdge Unit n) F ∧
          IsEquivalence (lift (fibreMapOver NMarked.collapse r h' (NMarked.pt n)) F) := by
    rintro _ rfl h'
    exact h.segal
  intro n
  obtain ⟨F, hF, hE⟩ := key (L ≫ π) hs (by rw [hs, h.comp_eq]) n
  refine ⟨F, hF, ?_⟩
  let i := fibreIsoOfIsPullback sq (NMarked.pt.{u} (ι := Unit) n)
  have he : lift (fibreMapOver NMarked.collapse r (by rw [hs, h.comp_eq]) (NMarked.pt n)) F ≫
      (i.symm ⊗ᵢ Iso.refl _).hom =
      lift (fibreMap (p := L ≫ π) (q := π) L rfl (NMarked.pt n)) F := by
    have : fibreMap (p := L ≫ π) (q := π) L rfl (NMarked.pt n) ≫ i.hom =
        fibreMapOver NMarked.collapse r (by rw [hs, h.comp_eq]) (NMarked.pt n) := by
      rw [← cancel_mono (fibre q (NMarked.collapse.app _ (NMarked.pt n))).ι]
      simp only [i, fibreMap, fibreMapOver, Category.assoc, Subcomplex.lift_ι,
        fibreIsoOfIsPullback_hom_ι]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))
    rw [← this]
    simp
  rw [← he]
  simpa using hE.iso_comp_iso (Iso.refl _) (i.symm ⊗ᵢ Iso.refl _)

/-- A family of arrows of a module with given image in `q` and given ends, as a family of pairs
of an image in the fibre product of the bases and an end. -/
theorem IsCommutativeModule.exists_endLifts (h : IsCommutativeModule q s r)
    {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)} {K : SSet.{u}} (τ : K ⟶ W)
    (y : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V) (m : K ⟶ M)
    (hy : y ≫ (ihom (Δ[1] : SSet.{u})).map q =
      τ ≫ g ≫ (ihom (Δ[1] : SSet.{u})).map NMarked.collapse)
    (hyc : ∀ x : K _⦋0⦌, IsCoCartesianEdge q (ihomEdge (y.app _ x)))
    (hm : m ≫ s = τ ≫ g ≫ arrowEnd (NMarked.{u} Unit) 1) (hmr : m ≫ r = y ≫ arrowEnd V 1) :
    ∃ ξ : K ⟶ coCartesianArrowsOver (pullback.snd q NMarked.collapse) g,
      ξ ≫ coCartesianArrowsOver.proj _ g = τ ∧
      ξ ≫ coCartesianArrowsOver.arrow _ g ≫
        (ihom (Δ[1] : SSet.{u})).map (pullback.fst q NMarked.collapse) = y ∧
      m ≫ pullback.lift r s h.comp_eq = ξ ≫ coCartesianArrowsOver.finish _ g := by
  let b : Δ[1] ⊗ K ⟶ pullback q NMarked.collapse := pullback.lift (uncurry y) (uncurry (τ ≫ g))
    (by rw [← uncurry_natural_right, ← uncurry_natural_right, hy, Category.assoc])
  obtain ⟨ξ, hξ, hξb⟩ := coCartesianArrowsOver.exists_lift
    (p := pullback.snd q NMarked.collapse) (g := g) τ b (pullback.lift_snd _ _ _) fun x => by
      refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q NMarked.collapse) ?_
      rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst, ← ihomEdge_app]
      exact hyc x
  refine ⟨ξ, hξ, ?_, ?_⟩
  · rw [← Category.assoc, hξb, ← curry_natural_right, pullback.lift_fst, curry_uncurry]
  · have hfin : ξ ≫ coCartesianArrowsOver.finish _ g =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ b := by
      rw [← curry_arrowEnd]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hξb)
    rw [hfin]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, lift_const_uncurry,
        hmr]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, lift_const_uncurry,
        hm, Category.assoc]

/-- A family of arrows of a module is the family of arrows over `g` with the same pair of image
and end. -/
theorem IsCommutativeModule.exists_over (h : IsCommutativeModule q s r)
    {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)} {K : SSet.{u}} (τ : K ⟶ W)
    (σ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M) (hσs : σ ≫ (ihom (Δ[1] : SSet.{u})).map s = τ ≫ g)
    (hσc : ∀ x : K _⦋0⦌, IsCoCartesianEdge s (ihomEdge (σ.app _ x)))
    (ξ : K ⟶ coCartesianArrowsOver (pullback.snd q NMarked.collapse) g)
    (hξ : ξ ≫ coCartesianArrowsOver.proj _ g = τ)
    (hξr : ξ ≫ coCartesianArrowsOver.arrow _ g ≫
      (ihom (Δ[1] : SSet.{u})).map (pullback.fst q NMarked.collapse) =
        σ ≫ (ihom (Δ[1] : SSet.{u})).map r) (hc) :
    ∃ σ₀ : K ⟶ coCartesianArrowsOver
        (pullback.lift r s h.comp_eq ≫ pullback.snd q NMarked.collapse) g,
      σ₀ ≫ coCartesianArrowsOver.proj _ g = τ ∧ σ₀ ≫ coCartesianArrowsOver.arrow _ g = σ ∧
        σ₀ ≫ coCartesianArrowsOver.map (pullback.lift r s h.comp_eq)
          (pullback.snd q NMarked.collapse) g hc = ξ := by
  have hs : (pullback.lift r s h.comp_eq : M ⟶ pullback q NMarked.collapse) ≫
      pullback.snd q NMarked.collapse = s := pullback.lift_snd _ _ _
  obtain ⟨σ₀, h₀, h₁⟩ := coCartesianArrowsOver.exists_lift
    (p := (pullback.lift r s h.comp_eq : M ⟶ pullback q NMarked.collapse) ≫
      pullback.snd q NMarked.collapse) (g := g) τ (uncurry σ)
    (by rw [hs, ← uncurry_natural_right, hσs])
    (fun x => by rw [hs, ← ihomEdge_app]; exact hσc x)
  rw [curry_uncurry] at h₁
  refine ⟨σ₀, h₀, h₁, pullback.hom_ext ((cancel_mono (coCartesianArrows _).ι).1 ?_) ?_⟩
  · simp only [Category.assoc]
    change σ₀ ≫ coCartesianArrowsOver.map _ _ g hc ≫ coCartesianArrowsOver.arrow _ g =
      ξ ≫ coCartesianArrowsOver.arrow _ g
    rw [coCartesianArrowsOver.map_arrow, ← Category.assoc, h₁]
    refine uncurry_injective (pullback.hom_ext ?_ ?_)
    · rw [← uncurry_natural_right, ← uncurry_natural_right, Category.assoc,
        ← (ihom (Δ[1] : SSet.{u})).map_comp, pullback.lift_fst, Category.assoc, hξr]
    · rw [← uncurry_natural_right, ← uncurry_natural_right, Category.assoc,
        ← (ihom (Δ[1] : SSet.{u})).map_comp, pullback.lift_snd, hσs, Category.assoc,
        coCartesianArrowsOver.arrow_map, ← Category.assoc, hξ]
  · rw [Category.assoc]
    exact (congrArg (σ₀ ≫ ·) (coCartesianArrowsOver.map_proj _ _ g hc)).trans (h₀.trans hξ.symm)

/-- **Extension.**  A family of coCartesian arrows of a module over edges that send no point to
the marked one extends along a monomorphism as soon as its images in `q` and its ends do. -/
theorem IsCommutativeModule.exists_arrows [Quasicategory W] (h : IsCommutativeModule q s r)
    {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    (hg : ∀ (w : W _⦋0⦌) (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n),
      ihomEdge (g.app _ w) = (nerve.edgeMk f).edge → ∀ i, f i ≠ MarkedPos.marked ())
    {A K : SSet.{u}} (i : A ⟶ K) [Mono i] (τ : K ⟶ W)
    (y : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V) (m : K ⟶ M)
    (σ : A ⟶ (ihom (Δ[1] : SSet.{u})).obj M)
    (hy : y ≫ (ihom (Δ[1] : SSet.{u})).map q =
      τ ≫ g ≫ (ihom (Δ[1] : SSet.{u})).map NMarked.collapse)
    (hyc : ∀ x : K _⦋0⦌, IsCoCartesianEdge q (ihomEdge (y.app _ x)))
    (hm : m ≫ s = τ ≫ g ≫ arrowEnd (NMarked.{u} Unit) 1) (hmr : m ≫ r = y ≫ arrowEnd V 1)
    (hσs : σ ≫ (ihom (Δ[1] : SSet.{u})).map s = i ≫ τ ≫ g)
    (hσr : σ ≫ (ihom (Δ[1] : SSet.{u})).map r = i ≫ y)
    (hσm : σ ≫ arrowEnd M 1 = i ≫ m)
    (hσc : ∀ x : A _⦋0⦌, IsCoCartesianEdge s (ihomEdge (σ.app _ x))) :
    ∃ σ' : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M, i ≫ σ' = σ ∧
      σ' ≫ (ihom (Δ[1] : SSet.{u})).map s = τ ≫ g ∧
      σ' ≫ (ihom (Δ[1] : SSet.{u})).map r = y ∧ σ' ≫ arrowEnd M 1 = m ∧
      ∀ x : K _⦋0⦌, IsCoCartesianEdge s (ihomEdge (σ'.app _ x)) := by
  obtain ⟨hc, hΘ⟩ := h.rlp_toEndLifts hg
  let L : M ⟶ pullback q NMarked.collapse := pullback.lift r s h.comp_eq
  let π := pullback.snd q (NMarked.collapse.{u} (ι := Unit))
  have hs : L ≫ π = s := pullback.lift_snd _ _ _
  obtain ⟨ξ, hξ, hξy, hmξ⟩ := h.exists_endLifts τ y m hy hyc hm hmr
  obtain ⟨σ₀, hσ₀, hσ₀a, hσ₀ξ⟩ := h.exists_over (i ≫ τ) σ
    (hσs.trans (Category.assoc _ _ _).symm) hσc (i ≫ ξ) (by rw [Category.assoc, hξ])
    (by rw [Category.assoc, hξy, hσr]) hc
  let z : K ⟶ coCartesianArrowsOver.endLifts L π g := pullback.lift ξ m hmξ.symm
  obtain ⟨l, hl₁, hl₂⟩ := exists_lift_of_rlp_mono hΘ i σ₀ z (by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, coCartesianArrowsOver.toEndLifts, pullback.lift_fst,
        pullback.lift_fst, hσ₀ξ]
    · rw [Category.assoc, Category.assoc, coCartesianArrowsOver.toEndLifts]
      refine ((congrArg (σ₀ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_).trans
        (congrArg (i ≫ ·) (pullback.lift_snd _ _ _).symm)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσ₀a).trans hσm))
  have hlmap : l ≫ coCartesianArrowsOver.map L π g hc = ξ := by
    exact (congrArg (l ≫ ·) (pullback.lift_fst _ _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) hl₂).trans (pullback.lift_fst _ _ _)))
  have hlm : l ≫ coCartesianArrowsOver.finish (L ≫ π) g = m := by
    exact (congrArg (l ≫ ·) (pullback.lift_snd _ _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.snd _ _) hl₂).trans (pullback.lift_snd _ _ _)))
  refine ⟨l ≫ coCartesianArrowsOver.arrow (L ≫ π) g, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · rw [← Category.assoc, hl₁]
    exact hσ₀a
  · refine (congrArg (fun t => _ ≫ (ihom (Δ[1] : SSet.{u})).map t) hs.symm).trans ?_
    rw [Category.assoc, coCartesianArrowsOver.arrow_map, ← Category.assoc,
      ← coCartesianArrowsOver.map_proj L π g hc, ← Category.assoc, hlmap, hξ]
  · refine (congrArg (fun t => _ ≫ (ihom (Δ[1] : SSet.{u})).map t)
      (show r = L ≫ pullback.fst q NMarked.collapse from (pullback.lift_fst _ _ _).symm)).trans ?_
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).trans
      ((congrArg (l ≫ ·) (coCartesianArrowsOver.map_arrow L π g hc).symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ coCartesianArrowsOver.arrow π g) hlmap))))).trans
      ((Category.assoc _ _ _).trans hξy))
  · rw [Category.assoc]
    exact hlm
  · exact (congrArg (fun t => IsCoCartesianEdge t _) hs).mp
      (coCartesianArrowsOver.isCoCartesianEdge_arrow (l.app _ x))

/-- An edge of coCartesian arrows of a module with coCartesian edge of ends and whose image in `q`
has a coCartesian edge of starts has a coCartesian edge of starts. -/
theorem IsCommutativeModule.isCoCartesianEdge_start [Quasicategory W]
    (h : IsCommutativeModule q s r) {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    (hg : ∀ (w : W _⦋0⦌) (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n),
      ihomEdge (g.app _ w) = (nerve.edgeMk f).edge → ∀ i, f i ≠ MarkedPos.marked ())
    (τ : Δ[1] ⟶ W) (σ : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj M)
    (hσs : σ ≫ (ihom (Δ[1] : SSet.{u})).map s = τ ≫ g)
    (hσc : ∀ x, IsCoCartesianEdge s (ihomEdge (σ.app _ x)))
    (hσ₀ : IsCoCartesianEdge q (SSet.yonedaEquiv (σ ≫ arrowEnd M 0 ≫ r)))
    (hσ₁ : IsCoCartesianEdge s (SSet.yonedaEquiv (σ ≫ arrowEnd M 1))) :
    IsCoCartesianEdge s (SSet.yonedaEquiv (σ ≫ arrowEnd M 0)) := by
  obtain ⟨hc, hΘ⟩ := h.rlp_toEndLifts hg
  let L : M ⟶ pullback q NMarked.collapse := pullback.lift r s h.comp_eq
  let π := pullback.snd q (NMarked.collapse.{u} (ι := Unit))
  have hs : L ≫ π = s := pullback.lift_snd _ _ _
  have sq := IsPullback.of_hasPullback q (NMarked.collapse.{u} (ι := Unit))
  have hπ : IsCoCartesianFibration π :=
    h.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback sq
  have hM : IsCoCartesianFibration (L ≫ π) := hs.symm ▸ h.isCoCartesianFibration
  obtain ⟨ξ, hξ, hξy, -⟩ := h.exists_endLifts τ (σ ≫ (ihom (Δ[1] : SSet.{u})).map r)
    (σ ≫ arrowEnd M 1)
    (by rw [Category.assoc, ← Functor.map_comp, h.comp_eq, Functor.map_comp, reassoc_of% hσs])
    (fun x => by
      rw [NatTrans.comp_app_apply, ihomEdge_ihomMap]
      exact h.isCoCartesianEdge_map _ (hσc x))
    (by rw [Category.assoc, ← map_arrowEnd, reassoc_of% hσs])
    (by rw [Category.assoc, Category.assoc, ← map_arrowEnd])
  obtain ⟨σ₀, -, hσ₀a, hσ₀ξ⟩ := h.exists_over τ σ hσs hσc ξ hξ hξy hc
  let e := SSet.yonedaEquiv σ₀
  have hstart : (coCartesianArrowsOver.start (L ≫ π) g).app _ e =
      SSet.yonedaEquiv (σ ≫ arrowEnd M 0) := by
    rw [← SSet.yonedaEquiv_comp]
    exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) hσ₀a))
  have hT : IsCoCartesianEdge (coCartesianArrowsOver.endLifts.proj L π g)
      ((coCartesianArrowsOver.toEndLifts L π g hc).app _ e) := by
    refine coCartesianArrowsOver.isCoCartesianEdge_endLifts hπ (IsCoCartesianEdge.of_isPullback sq
      ?_) ?_
    · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      simp only [Category.assoc, coCartesianArrowsOver.toEndLifts, pullback.lift_fst_assoc,
        coCartesianArrowsOver.map_start_assoc]
      rw [pullback.lift_fst, ← Category.assoc _ (arrowEnd M 0), ← Category.assoc]
      exact (congrArg (fun w => IsCoCartesianEdge q (SSet.yonedaEquiv (w ≫ r)))
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ arrowEnd M 0) hσ₀a))).mpr
        (by rw [Category.assoc]; exact hσ₀)
    · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      simp only [Category.assoc, coCartesianArrowsOver.toEndLifts, pullback.lift_snd]
      refine (congrArg (fun w => IsCoCartesianEdge L (SSet.yonedaEquiv w))
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ arrowEnd M 1) hσ₀a))).mpr ?_
      exact ((isCoCartesianEdge_comp_iff_of_preserves h.isIsofibration hc _).1
        ((congrArg (fun t => IsCoCartesianEdge t _) hs).mpr hσ₁)).1
  have he := (isCoCartesianEdge_comp_iff_of_rlp hΘ _ e).2 hT
  have : Quasicategory (NMarked.{u} Unit) :=
    inferInstanceAs (Quasicategory (nerve (MarkedFin.{u} Unit)))
  rw [coCartesianArrowsOver.toEndLifts_proj, coCartesianArrowsOver.isCoCartesianEdge_proj_iff hM,
    hstart] at he
  exact (congrArg (fun t => IsCoCartesianEdge t _) hs).mp he

end InfinityCat
