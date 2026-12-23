import Canon.Lemmas.InfinityCat.ModuleCategory.AssociatedFibre
import Canon.Lemmas.InfinityCat.ModuleCategory.OfModule
import Canon.Lemmas.InfinityCat.TransportTensor

/-!
# The values of the left-tensored infinity-category of a module

A map associated to a coCartesian fibration over a cylinder has its fibres and its functors.  So the
left-tensored infinity-category of a module `M` over `A` has, over `[n]`, the infinity-categories of
the families `(A, …, A, M)` and `(A, …, A)`, and its action is that of the module.

## Main results

* `InfinityCat.IsAssociatedMap.exists_transport`
* `InfinityCat.IsModuleCategory.exists_values`
* `InfinityCat.IsModuleCategory.exists_action`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

open coCartesianArrowsOver

variable {K E X Y : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]} {q : Y ⟶ K} {r : X ⟶ Y}

/-- **A map associated to `P` is `P`, fibre by fibre**: its fibres are those of `P` over the ends of
the cylinder, and the functors of the edges are those of `P`. -/
theorem IsAssociatedMap.exists_transport [Quasicategory K] (hP : IsCoCartesianFibration P)
    (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration (r ≫ q))
    (h : IsAssociatedMap P q r) :
    ∃ (a : ∀ k, (fibre P ((cylinderArrows K ≫ arrowEnd _ 0).app _ k) : SSet.{u}) ⟶
        fibre (r ≫ q) k)
      (b : ∀ k, (fibre P ((cylinderArrows K ≫ arrowEnd _ 1).app _ k) : SSet.{u}) ⟶ fibre q k),
      (∀ k, IsEquivalence (a k)) ∧ (∀ k, IsEquivalence (b k)) ∧
      (∀ k F, IsAssociatedFunctor P (edgeAt (cylinderArrows K) k) F →
        AreNaturallyEquivalent (a k ≫ fibreMap r rfl k) (F ≫ b k)) ∧
      (∀ {s t} (e : Edge s t) F G,
        IsAssociatedFunctor P (e.map (cylinderArrows K ≫ arrowEnd _ 0)) F →
          IsAssociatedFunctor (r ≫ q) e G → AreNaturallyEquivalent (F ≫ a t) (a s ≫ G)) ∧
      ∀ {s t} (e : Edge s t) F G,
        IsAssociatedFunctor P (e.map (cylinderArrows K ≫ arrowEnd _ 1)) F →
          IsAssociatedFunctor q e G → AreNaturallyEquivalent (F ≫ b t) (b s ≫ G) := by
  obtain ⟨m, t, hm, ht, hmt⟩ := h
  have := quasicategory_cylinder K
  have hA := isCoCartesianFibration_proj (g := cylinderArrows K) hP
  have hL := isCoCartesianFibration_lastPart hP
  have := hA.1
  have := hL.1
  have := hq.1
  have := hr.1
  have := hP.1
  have hcomp : ∀ {A B C : SSet.{u}} {a : A ⟶ K} {b : B ⟶ K} {c : C ⟶ K} (f : A ⟶ B) (g : B ⟶ C)
      (hf : f ≫ b = a) (hg : g ≫ c = b) (hfg : (f ≫ g) ≫ c = a) (k : K _⦋0⦌),
      fibreMap f hf k ≫ fibreMap g hg k = fibreMap (f ≫ g) hfg k := fun f g hf hg hfg k => by
    rw [← cancel_mono (fibre _ k).ι, Category.assoc, Straightening.fibreMap_ι,
      Straightening.fibreMap_ι_assoc, Straightening.fibreMap_ι]
  let Φ := fibreIsoOfIsPullback (isPullback_lastPart P)
  have hΦ : ∀ k, fibreMap (transportArrows.target P) (transportArrows.target_proj P) k ≫
      (Φ k).hom = finishAt P (cylinderArrows K) k := fun k => by
    rw [← cancel_mono (fibre P _).ι, Category.assoc, fibreIsoOfIsPullback_hom_ι, fibreMap,
      Subcomplex.lift_ι_assoc, Category.assoc, transportArrows.target_ι]
    exact (Subcomplex.lift_ι _ _).symm
  have hstart := isEquivalence_startFibre (f := cylinderArrows K) hP
  have hinv : ∀ k, ∃ s : (fibre P ((cylinderArrows K ≫ arrowEnd _ 0).app _ k) : SSet.{u}) ⟶
      fibre (transportArrows.proj P) k, IsEquivalence s ∧
        AreNaturallyEquivalent (startAt P (cylinderArrows K) k ≫ s) (𝟙 _) ∧
          AreNaturallyEquivalent (s ≫ startAt P (cylinderArrows K) k) (𝟙 _) := fun k => by
    obtain ⟨hX, hY, s, hs₁, hs₂⟩ := id (hstart k)
    exact ⟨s, ⟨hY, hX, _, hs₂.symm, hs₁.symm⟩, hs₁.symm, hs₂⟩
  choose s hs hs₁ hs₂ using hinv
  have hqf : ∀ k, Quasicategory (fibre q k : SSet.{u}) := fun k => quasicategory_fibre q k
  have hrf : ∀ k, Quasicategory (fibre (r ≫ q) k : SSet.{u}) := fun k => quasicategory_fibre _ k
  have hAf : ∀ k, Quasicategory (fibre (transportArrows.proj P) k : SSet.{u}) :=
    fun k => quasicategory_fibre _ k
  refine ⟨fun k => s k ≫ fibreMap m hm.1 k, fun k => (Φ k).inv ≫ fibreMap t ht.1 k,
    fun k => (hs k).comp (hm.isEquivalence_fibreMap k), fun k => ?_, fun k G hG => ?_,
    fun {i j} e F G hF hG => ?_, fun {i j} e F G hF hG => ?_⟩
  · have : Quasicategory (fibre P ((cylinderArrows K ≫ arrowEnd _ 1).app _ k) : SSet.{u}) :=
      quasicategory_fibre P _
    have : IsIso (Φ k).inv := (Φ k).symm.isIso_hom
    exact (isEquivalence_of_isIso (Φ k).inv).comp (ht.isEquivalence_fibreMap k)
  · have h₁ := hmt.fibreMap (p := transportArrows.proj P) (hF := by rw [Category.assoc, hm.1])
      (hG := by rw [Category.assoc, ht.1, transportArrows.target_proj]) k
    rw [← hcomp m r hm.1 rfl, ← hcomp _ t (transportArrows.target_proj P) ht.1] at h₁
    have h₂ := (areNaturallyEquivalent_start_comp hP k hG).symm.comp_right
      ((Φ k).inv ≫ fibreMap t ht.1 k)
    rw [← hΦ] at h₂
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at h₂
    have h₃ := (hs₂ k).comp_right (G ≫ (Φ k).inv ≫ fibreMap t ht.1 k)
    have h₄ := (h₁.trans h₂).comp_left (s k)
    simp only [Category.assoc, Category.id_comp] at h₃ h₄ ⊢
    exact h₄.trans h₃
  · obtain ⟨A, hA'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hA e
    have h₁ := ((areNaturallyEquivalent_comp_start hP hA' hF).comp_left (s i)).comp_right (s j)
    have h₂ := (hs₁ j).comp_left (s i ≫ A)
    have h₃ := (hs₂ i).comp_right (F ≫ s j)
    simp only [Category.assoc, Category.comp_id, Category.id_comp] at h₁ h₂ h₃ ⊢
    have h₄ := ((h₃.symm.trans h₁).trans h₂).comp_right (fibreMap m hm.1 j)
    have h₅ := (hA'.areNaturallyEquivalent_comp_fibreMap hr m hm.1
      (CatTransfer.exists_inverse_preserving hA hr hm).2.1 hG).comp_left (s i)
    simp only [Category.assoc] at h₄ h₅
    exact h₄.trans h₅
  · have h₁ := ((hF.of_isPullback (isPullback_lastPart P) e).areNaturallyEquivalent_comp_fibreMap
      hq t ht.1 (CatTransfer.exists_inverse_preserving hL hq ht).2.1 hG).comp_left (Φ i).inv
    simp only [Φ, Category.assoc, Iso.inv_hom_id_assoc] at h₁ ⊢
    exact h₁

/-- **The values of a map associated to a diagram**: the fibres are the values of the diagram at the
ends of the cylinder, and the functors of the edges are those of the diagram. -/
theorem IsAssociatedMap.exists_named_values [Quasicategory K]
    {D : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
    (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration (r ≫ q))
    (h : IsAssociatedMap (catElements.proj D) q r) {x y : K _⦋0⦌ → CatInfty.{u} _⦋0⦌}
    (hx : ∀ k, D.app _ ⟨(cylinderArrows K ≫ arrowEnd _ 0).app _ k⟩ = x k)
    (hy : ∀ k, D.app _ ⟨(cylinderArrows K ≫ arrowEnd _ 1).app _ k⟩ = y k) :
    ∃ (a : ∀ k, (CatInfty.obj (x k)).obj ⟶ fibre (r ≫ q) k)
      (b : ∀ k, (CatInfty.obj (y k)).obj ⟶ fibre q k),
      (∀ k, IsEquivalence (a k)) ∧ (∀ k, IsEquivalence (b k)) ∧
      (∀ k (f : Edge (x k) (y k)), D.app _ ⟨(edgeAt (cylinderArrows K) k).edge⟩ = f.edge →
        AreNaturallyEquivalent (a k ≫ fibreMap r rfl k) ((CatInfty.functor f).hom ≫ b k)) ∧
      (∀ {s t} (e : Edge s t) (f : Edge (x s) (x t)) G,
        D.app _ ⟨(cylinderArrows K ≫ arrowEnd _ 0).app _ e.edge⟩ = f.edge →
          IsAssociatedFunctor (r ≫ q) e G →
            AreNaturallyEquivalent ((CatInfty.functor f).hom ≫ a t) (a s ≫ G)) ∧
      ∀ {s t} (e : Edge s t) (f : Edge (y s) (y t)) G,
        D.app _ ⟨(cylinderArrows K ≫ arrowEnd _ 1).app _ e.edge⟩ = f.edge →
          IsAssociatedFunctor q e G →
            AreNaturallyEquivalent ((CatInfty.functor f).hom ≫ b t) (b s ≫ G) := by
  have hP := isCoCartesianFibration_catElementsProj D
  obtain ⟨β, hβ, hc⟩ := exists_fibre_equivalence D
  obtain ⟨a, b, ha, hb, h₁, h₂, h₃⟩ := h.exists_transport hP hq hr
  obtain rfl := funext hx
  obtain rfl := funext hy
  have : ∀ k, Quasicategory (fibre q k : SSet.{u}) := fun k => (hb k).2.1
  have : ∀ k, Quasicategory (fibre (r ≫ q) k : SSet.{u}) := fun k => (ha k).2.1
  refine ⟨fun k => β _ ≫ a k, fun k => β _ ≫ b k, fun k => (hβ _).comp (ha k),
    fun k => (hβ _).comp (hb k), fun k f hf => ?_, fun {s t} e f G hf hG => ?_,
    fun {s t} e f G hf hG => ?_⟩
  · obtain rfl : (Ulift.edgeUp (edgeAt (cylinderArrows K) k)).map D = f := Edge.ext hf
    obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
      (edgeAt (cylinderArrows K) k)
    have e₁ := (h₁ k F hF).comp_left (β _)
    have e₂ := (hc _ F hF).comp_right (b k)
    simp only [Category.assoc] at e₁ e₂ ⊢
    exact e₁.trans e₂
  · obtain rfl : (Ulift.edgeUp (e.map (cylinderArrows K ≫ arrowEnd _ 0))).map D = f := Edge.ext hf
    obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
      (e.map (cylinderArrows K ≫ arrowEnd _ 0))
    have e₁ := (h₂ e F G hF hG).comp_left (β _)
    have e₂ := (hc _ F hF).comp_right (a t)
    simp only [Category.assoc] at e₁ e₂ ⊢
    exact e₂.symm.trans e₁
  · obtain rfl : (Ulift.edgeUp (e.map (cylinderArrows K ≫ arrowEnd _ 1))).map D = f := Edge.ext hf
    obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
      (e.map (cylinderArrows K ≫ arrowEnd _ 1))
    have e₁ := (h₃ e F G hF hG).comp_left (β _)
    have e₂ := (hc _ F hF).comp_right (b t)
    simp only [Category.assoc] at e₁ e₂ ⊢
    exact e₂.symm.trans e₁

/-- Functors of two variables that give `D` and `D'` correspond along equivalences. -/
theorem areNaturallyEquivalent_action_iff {W W' A A' M M' : SSet.{u}} {w : W ⟶ W'} {α : A ⟶ A'}
    {μ : M ⟶ M'} {R : W ⟶ A} {R' : W' ⟶ A'} {F D : W ⟶ M} {F' D' : W' ⟶ M'}
    (hw : IsEquivalence w) [Quasicategory A'] [Quasicategory M']
    (hR : AreNaturallyEquivalent (w ≫ R') (R ≫ α)) (hF : AreNaturallyEquivalent (F ≫ μ) (w ≫ F'))
    (hD : AreNaturallyEquivalent (D ≫ μ) (w ≫ D')) (T : A' ⊗ M' ⟶ M') :
    AreNaturallyEquivalent D' (lift R' F' ≫ T) ↔
      AreNaturallyEquivalent (D ≫ μ) (lift R F ≫ (α ⊗ₘ μ) ≫ T) := by
  have e := (hR.prod_lift hF.symm).comp_right T
  rw [← comp_lift, Category.assoc] at e
  rw [lift_map_assoc]
  exact ⟨fun h => (hD.trans (h.comp_left w)).trans e,
    fun h => hw.cancel_left ((hD.symm.trans h).trans e.symm)⟩

section Module

variable {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})

/-- The infinity-category under an object of the base change. -/
abbrev categoryUnder (x : (pullback q (NDelta.cut.{u + 1} 1)) _⦋0⦌) : SSet.{u} :=
  (CatInfty.obj (FurtherTheory.opValue.app _ ((pullback.fst _ _ ≫ U).app _ x))).obj

/-- The functor under an edge of the base change. -/
abbrev functorUnder {x y : (pullback q (NDelta.cut.{u + 1} 1)) _⦋0⦌} (e : Edge x y) :
    categoryUnder q U x ⟶ categoryUnder q U y :=
  (CatInfty.functor ((e.map (pullback.fst _ _ ≫ U)).map FurtherTheory.opValue)).hom

variable {q U} {N : NDelta.{u + 1} 1 ⟶
    (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1})}
  {T M : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T}

/-- **The left-tensored infinity-category of a module has its values**: over `[n]` lie the
infinity-categories of the families `(A, …, A, M)` and `(A, …, A)` of the module, with the functors
of their edges. -/
theorem IsModuleCategory.exists_values (h : IsModuleCategory (moduleDiagram q U N) p r) :
    ∃ (a : ∀ n, categoryUnder q U ((N ≫ selfTensored.source _).app _ (NDelta.pt fun _ => n)) ⟶
        fibre (r ≫ p) (NDelta.pt fun _ => n))
      (b : ∀ n, categoryUnder q U ((N ≫ selfTensored.toOperad _).app _ (NDelta.pt fun _ => n)) ⟶
        fibre p (NDelta.pt fun _ => n)),
      (∀ n, IsEquivalence (a n)) ∧ (∀ n, IsEquivalence (b n)) ∧
      (∀ n, AreNaturallyEquivalent (a n ≫ fibreMap r rfl _)
        (functorUnder q U (edgeAt (N ≫ Subcomplex.ι _) (NDelta.pt fun _ => n)) ≫ b n)) ∧
      (∀ {m n : SimplexCategory} (φ : m ⟶ n) G, IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf φ) G →
        AreNaturallyEquivalent
          (functorUnder q U ((NDelta.edgeOf φ).map (N ≫ selfTensored.source _)) ≫ a m) (a n ≫ G)) ∧
      ∀ {m n : SimplexCategory} (φ : m ⟶ n) G, IsAssociatedFunctor p (NDelta.edgeOf φ) G →
        AreNaturallyEquivalent
          (functorUnder q U ((NDelta.edgeOf φ).map (N ≫ selfTensored.toOperad _)) ≫ b m)
            (b n ≫ G) := by
  have := quasicategory_nDelta_one.{u}
  let up : (NDelta.{u} 1) _⦋0⦌ → (NDelta.{u + 1} 1) _⦋0⦌ := fun k =>
    nerveEquiv.symm ((DeltaN.changeUniverse 1).obj (nerveEquiv k))
  have hup : ∀ k, (liftedNerveMap (DeltaN.changeUniverse 1)).app _ ⟨k⟩ = up k := fun k =>
    ComposableArrows.ext₀ rfl
  obtain ⟨a, b, ha, hb, h₁, h₂, h₃⟩ := h.2.exists_named_values
    h.1.isDeltaMonoidal.isCoCartesianFibration h.1.isCoCartesianFibration
    (fun k => moduleDiagram_arrowEnd q U N 0 (hup k))
    (fun k => moduleDiagram_arrowEnd q U N 1 (hup k))
  exact ⟨fun n => a (NDelta.pt fun _ => n), fun n => b (NDelta.pt fun _ => n), fun n => ha _,
    fun n => hb _, fun n => h₁ (NDelta.pt fun _ => n) _ (moduleDiagram_edgeAt q U N fun _ => n),
    fun φ G hG => h₂ (NDelta.edgeOf φ) _ G (moduleDiagram_arrowEnd q U N 0
      (liftedNerveMap_edgeMk _)) hG,
    fun φ G hG => h₃ (NDelta.edgeOf φ) _ G (moduleDiagram_arrowEnd q U N 1
      (liftedNerveMap_edgeMk _)) hG⟩

/-- **The action is that of the module**: the action functors are those that turn the pair of the
projections of the family `(A, M)` to `A` and `M` into the action `A ⊗ M ⟶ M` of the module. -/
theorem IsModuleCategory.exists_action (h : IsModuleCategory (moduleDiagram q U N) p r) :
    ∃ (α : categoryUnder q U ((N ≫ selfTensored.toOperad _).app _ (NDelta.corolla 1)) ⟶
        deltaUnderlying 1 p)
      (μ : categoryUnder q U (leftModuleUnderlying _ N) ⟶ tensoredUnderlying p r),
      IsEquivalence α ∧ IsEquivalence μ ∧ ∀ T, IsActionFunctor p r T ↔ AreNaturallyEquivalent
        (functorUnder q U ((NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).map
          (N ≫ selfTensored.source _)) ≫ μ)
        (lift (functorUnder q U (edgeAt (N ≫ Subcomplex.ι _) (NDelta.corolla 1)))
          (functorUnder q U ((NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).map
            (N ≫ selfTensored.source _))) ≫ (α ⊗ₘ μ) ≫ T) := by
  obtain ⟨a, b, ha, hb, h₁, h₂, -⟩ := h.exists_values
  have hr := h.1.isCoCartesianFibration
  have := fun n => (ha n).2.1
  have := fun n => (hb n).2.1
  have key := fun F D hF hD => areNaturallyEquivalent_action_iff (ha ⦋1⦌) (h₁ ⦋1⦌)
    (h₂ (SimplexCategory.δ (0 : Fin 2)) F hF) (h₂ (SimplexCategory.δ (1 : Fin 2)) D hD)
  refine ⟨b ⦋1⦌, a ⦋0⦌, hb _, ha _, fun T => ⟨fun ⟨F, D, hF, hD, hT⟩ => (key F D hF hD T).1 hT,
    fun hT => ?_⟩⟩
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hr
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2)))
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hr
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2)))
  exact ⟨F, D, hF, hD, (key F D hF hD T).2 hT⟩

end Module

end InfinityCat
