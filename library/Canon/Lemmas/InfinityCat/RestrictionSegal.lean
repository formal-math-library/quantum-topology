import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Fibres
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianLiftImage
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.EvaluationAdjoint
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Segal conditions for families of fibrations

Let `M` be the base change of a coCartesian fibration `w` to `D × J` and `A` the base change to
`D`.  A transformation of the maps to the base of `w` gives a map `r : M ⟶ A` over `D`.  If over
each vertex of `J` the fibre of `w` decomposes into a product, then so does the fibre of `M` over a
vertex of `D`.

## Main results

* `InfinityCat.isCoCartesianEdge_app_of_restriction`: the map keeps coCartesian edges.
* `InfinityCat.exists_segal_of_restriction`: the Segal condition.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- The fibres of a projection are products. -/
def fibreSndIso (A : SSet.{u}) {B J : SSet.{u}} (j : B ⟶ J) (k : J _⦋0⦌) :
    (fibre (snd A B ≫ j) k : SSet.{u}) ≅ A ⊗ (fibre j k : SSet.{u}) where
  hom := lift ((fibre _ k).ι ≫ fst _ _) (fibreMap (snd A B) rfl k)
  inv := Subcomplex.lift (A ◁ (fibre j k).ι) (range_le_fibre _ _ _ (by
    rw [whiskerLeft_snd_assoc, fibre_ι_comp, comp_const]))
  hom_inv_id := by
    rw [← cancel_mono (fibre _ k).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      lift_whiskerLeft]
    refine CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) ((lift_snd _ _).trans ?_)
    exact Subcomplex.lift_ι _ _
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Subcomplex.lift_ι_assoc, whiskerLeft_fst, Category.id_comp]
    · rw [← cancel_mono (fibre j k).ι, Category.assoc, Category.assoc, lift_snd_assoc,
        Category.id_comp]
      refine (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
      rw [Subcomplex.lift_ι_assoc, whiskerLeft_snd]

/-- Fibrewise equivalences do not depend on how the fibration of the source is written. -/
theorem isEquivalence_fibreMap_rfl {X Y J : SSet.{u}} {F : X ⟶ Y} {q : Y ⟶ J} {s : X ⟶ J}
    (hs : F ≫ q = s) {k : J _⦋0⦌} (h : IsEquivalence (fibreMap F hs k)) :
    IsEquivalence (fibreMap F (rfl : F ≫ q = F ≫ q) k) := by
  subst hs
  exact h

/-- In a coCartesian fibration over a product the fibre over the source of an edge of the first
factor has a transformation over the edge, constant in the second factor, to a map to the fibre over
the target. -/
theorem exists_fibre_transport_along {X S T : SSet.{u}} {q₁ : X ⟶ S} {q₂ : X ⟶ T}
    (hq : IsCoCartesianFibration (lift q₁ q₂)) {s t : S _⦋0⦌} (f : SSet.Edge s t) :
    ∃ (G : (fibre q₁ s : SSet.{u}) ⊗ Δ[1] ⟶ X) (F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t),
      G ≫ lift q₁ q₂ = lift (snd _ _ ≫ yonedaEquiv.symm f.edge) (fst _ _ ≫ (fibre q₁ s).ι ≫ q₂) ∧
      ι₀ ≫ G = (fibre q₁ s).ι ∧ ι₁ ≫ G = F ≫ (fibre q₁ t).ι ∧
      ∀ x, IsCoCartesianEdge (lift q₁ q₂) (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G)) := by
  let H : (fibre q₁ s : SSet.{u}) ⊗ Δ[1] ⟶ S ⊗ T :=
    lift (snd _ _ ≫ yonedaEquiv.symm f.edge) (fst _ _ ≫ (fibre q₁ s).ι ≫ q₂)
  have hH : ι₀ ≫ H = (fibre q₁ s).ι ≫ lift q₁ q₂ := by
    rw [comp_lift, comp_lift, ι₀_snd_yonedaEquiv_symm, f.src_eq, ι₀_fst_assoc]
    exact congrArg (fun a => lift a _) (fibre_ι_comp q₁ s).symm
  obtain ⟨G, hG, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy _ H hH
  have hG₁ : G ≫ q₁ = snd _ _ ≫ yonedaEquiv.symm f.edge :=
    (congrArg (G ≫ ·) (lift_fst q₁ q₂).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst S T) hG).trans (lift_fst _ _)))
  exact ⟨G, Subcomplex.lift (ι₁ ≫ G) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hG₁, ι₁_snd_yonedaEquiv_symm, f.tgt_eq])), hG, hG₀,
    (Subcomplex.lift_ι _ _).symm, hGc⟩

variable {W V D J M A : SSet.{u}} [Quasicategory D] [Quasicategory J] [Quasicategory V]
  {w : W ⟶ V} {g : D ⊗ J ⟶ V} {a : D ⟶ V} {t : M ⟶ W} {s : A ⟶ W} {p : A ⟶ D} {r : M ⟶ A}
  {j : M ⟶ J} {C : (D ⊗ J) ⊗ Δ[1] ⟶ V} {ρ : M ⊗ Δ[1] ⟶ W}

/-- A product of infinity-categories is one. -/
theorem quasicategory_prod (D J : SSet.{u}) [Quasicategory D] [Quasicategory J] :
    Quasicategory (D ⊗ J) :=
  have := innerFibration_fst D J
  quasicategory_of_innerFibration (fst D J)

/-- The edges that are coCartesian over `D` are so over `D × J`. -/
theorem isCoCartesianEdge_lift (hP : IsCoCartesianFibration (lift (r ≫ p) j)) {e : M _⦋1⦌}
    (he : IsCoCartesianEdge (r ≫ p) e) : IsCoCartesianEdge (lift (r ≫ p) j) e := by
  have := quasicategory_prod D J
  have hf := isCoCartesianFibration_fst_of_quasicategory D J
  have hc := hP.1
  have hf' := hf.1
  have e₁ : lift (r ≫ p) j ≫ fst D J = r ≫ p := lift_fst _ _
  obtain ⟨f, hf₁, hf₂, hf₃⟩ := hf.2 ((lift (r ≫ p) j).app _ (M.δ 1 e)) ((r ≫ p).app _ e)
    (δ_naturality_apply (r ≫ p) 1 e).symm
  obtain ⟨e₀, h₁, h₂, h₃⟩ := hP.2 (M.δ 1 e) f hf₁
  have h₀ : IsCoCartesianEdge (lift (r ≫ p) j ≫ fst D J) e₀ := h₃.comp_of_app (h₂.symm ▸ hf₃)
  have : InnerFibration (lift (r ≫ p) j ≫ fst D J) := ⟨innerFibrations.comp_mem _ _ hc.mem hf'.mem⟩
  refine IsCoCartesianEdge.of_comp (q := fst D J) hc (e₁.symm ▸ he) ?_
  refine isCoCartesianEdge_app_of_lift (r := lift (r ≫ p) j ≫ fst D J) (lift (r ≫ p) j)
    (e₁.symm ▸ he) h₀ (h₂.symm ▸ hf₃) h₁.symm ?_
  exact (congrArg ((fst D J).app _) h₂).trans hf₂

variable (hw : IsCoCartesianFibration w) (hM : IsPullback t (lift (r ≫ p) j) w g)
  (hA : IsPullback s p w a) (hρ₀ : ι₀ ≫ ρ = t) (hρ₁ : ι₁ ≫ ρ = r ≫ s)
  (hρc : ∀ x, IsCoCartesianEdge w (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ρ)))

include hw hM hA hρ₀ hρ₁ hρc

omit [Quasicategory D] [Quasicategory J] in
/-- The restriction keeps coCartesian edges over `D × J`. -/
theorem isCoCartesianEdge_app_of_restriction' {e : M _⦋1⦌}
    (he : IsCoCartesianEdge (lift (r ≫ p) j) e) : IsCoCartesianEdge p (r.app _ e) := by
  refine .of_isPullback hA ?_
  have h := isCoCartesianEdge_app_end hw.1 ρ e (hρ₀.symm ▸
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback hw hM e).2 he) hρc
  rw [hρ₁] at h
  exact h

/-- **The restriction keeps coCartesian edges.** -/
theorem isCoCartesianEdge_app_of_restriction {e : M _⦋1⦌} (he : IsCoCartesianEdge (r ≫ p) e) :
    IsCoCartesianEdge p (r.app _ e) :=
  isCoCartesianEdge_app_of_restriction' hw hM hA hρ₀ hρ₁ hρc
    (isCoCartesianEdge_lift (hw.of_isPullback hM) he)

omit [Quasicategory D] [Quasicategory V] hw hM hA hρ₀ hρ₁ hρc in
/-- A transport along an edge of `D` that is constant in `J` is associated to the edge. -/
theorem isAssociatedFunctor_of_transport {d d₀ : D _⦋0⦌} {f : SSet.Edge d d₀}
    {G : (fibre (r ≫ p) d : SSet.{u}) ⊗ Δ[1] ⟶ M}
    {F : (fibre (r ≫ p) d : SSet.{u}) ⟶ fibre (r ≫ p) d₀}
    (hG : G ≫ lift (r ≫ p) j =
      lift (snd _ _ ≫ yonedaEquiv.symm f.edge) (fst _ _ ≫ (fibre (r ≫ p) d).ι ≫ j))
    (hG₀ : ι₀ ≫ G = (fibre (r ≫ p) d).ι) (hG₁ : ι₁ ≫ G = F ≫ (fibre (r ≫ p) d₀).ι)
    (hGc : ∀ x, IsCoCartesianEdge (lift (r ≫ p) j)
      (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G))) : IsAssociatedFunctor (r ≫ p) f F := by
  refine ⟨G, ⟨?_, fun x => ?_⟩, hG₀, hG₁⟩
  · have := congrArg (· ≫ fst D J) hG
    simpa only [Category.assoc, lift_fst] using this
  · have e₁ : lift (r ≫ p) j ≫ fst D J = r ≫ p := lift_fst _ _
    have e₃ : yonedaEquiv ((lift (SSet.const x) (𝟙 Δ[1]) ≫ G) ≫ lift (r ≫ p) j ≫ snd D J) =
        J.σ 0 (((fibre (r ≫ p) d).ι ≫ j).app _ x) := by
      rw [← yonedaEquiv_const_one, Category.assoc, reassoc_of% hG, lift_snd, lift_fst_assoc,
        const_comp]
    refine (congrArg (fun q => IsCoCartesianEdge q _) e₁).mp ((hGc x).comp_of_app
      (isCoCartesianEdge_fst_of_invertible ?_))
    have e₂ : ((lift (r ≫ p) j).app _ (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G))).2 =
        J.σ 0 (((fibre (r ≫ p) d).ι ≫ j).app _ x) := (yonedaEquiv_comp _ _).symm.trans e₃
    rw [e₂]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

omit [Quasicategory D] [Quasicategory J] [Quasicategory V] hw hM hA hρ₀ hρ₁ hρc in
/-- A transformation with coCartesian components gives associated functors of fibres. -/
theorem isAssociatedFunctor_of_cylinder {K : SSet.{u}} {x y : V _⦋0⦌} {α : SSet.Edge x y}
    {T : (fibre w x : SSet.{u}) ⟶ fibre w y} (b : (fibre w x : SSet.{u}) ⟶ K) {h : K ⊗ Δ[1] ⟶ W}
    (hc : ∀ k, IsCoCartesianEdge w (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    (hα : b ▷ Δ[1] ≫ h ≫ w = snd _ _ ≫ yonedaEquiv.symm α.edge)
    (h₀ : b ≫ ι₀ ≫ h = (fibre w x).ι) (h₁ : b ≫ ι₁ ≫ h = T ≫ (fibre w y).ι) :
    IsAssociatedFunctor w α T := by
  refine ⟨b ▷ Δ[1] ≫ h, ⟨(Category.assoc _ _ _).trans hα, fun x => ?_⟩, ?_, ?_⟩
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · rw [ι₀_comp_assoc, h₀]
  · rw [ι₁_comp_assoc, h₁]

omit [Quasicategory D] [Quasicategory J] [Quasicategory V] hw hM hA hρ₀ hρ₁ hρc in
/-- A whiskered map that is constant is given by an edge. -/
theorem whiskerRight_comp_of_const {K L Z : SSet.{u}} {b : K ⟶ L} {P : L ⟶ Z} {z : Z _⦋0⦌}
    (hb : b ≫ P = SSet.const z) (c : Z ⊗ Δ[1] ⟶ V) : b ▷ Δ[1] ≫ P ▷ Δ[1] ≫ c =
      snd _ _ ≫ yonedaEquiv.symm (yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ c)) := by
  rw [← MonoidalCategory.comp_whiskerRight_assoc, hb, Equiv.symm_apply_apply, ← Category.assoc]
  refine congrArg (· ≫ c) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

omit [Quasicategory D] [Quasicategory J] [Quasicategory V] hw hM hA hρ₀ hρ₁ hρc in
/-- An edge of a product that is constant in the second factor. -/
theorem yonedaEquiv_symm_prod {d d₀ : D _⦋0⦌} (f : SSet.Edge d d₀) (k : J _⦋0⦌) :
    SSet.yonedaEquiv.symm ((f.edge, J.σ 0 k) : (D ⊗ J : SSet.{u}) _⦋1⦌) =
      lift (SSet.yonedaEquiv.symm f.edge) (SSet.const k) :=
  (Equiv.symm_apply_eq _).2 (Prod.ext (SSet.yonedaEquiv.apply_symm_apply f.edge).symm
    (yonedaEquiv_const_one k).symm)

omit [Quasicategory D] [Quasicategory J] [Quasicategory V] hw hM hA hρ₀ hρ₁ hρc in
/-- A map to a product is an equivalence over a vertex if the functors of fibres are. -/
theorem isEquivalence_fibreMap_lift {N A B J X Y Z : SSet.{u}} {R : N ⟶ A} {F : N ⟶ B} {j : B ⟶ J}
    {s : N ⟶ J} {hj : F ≫ j = s} {hs : lift R F ≫ snd A B ≫ j = s} {k : J _⦋0⦌}
    (x : (fibre s k : SSet.{u}) ≅ X) (y : A ≅ Y) (z : (fibre j k : SSet.{u}) ≅ Z)
    (h : IsEquivalence (lift (x.inv ≫ (fibre s k).ι ≫ R ≫ y.hom)
      (x.inv ≫ fibreMap F hj k ≫ z.hom))) : IsEquivalence (fibreMap (lift R F) hs k) := by
  have e := h.iso_comp_iso x (fibreSndIso A j k ≪≫ (y ⊗ᵢ z)).symm
  refine (congrArg IsEquivalence ?_).mp e
  rw [Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
  have e₁ : fibreMap (lift R F) hs k ≫ (fibre (snd A B ≫ j) k).ι = (fibre s k).ι ≫ lift R F :=
    Subcomplex.lift_ι _ _
  have e₂ : fibreMap (lift R F) hs k ≫ fibreMap (snd A B) rfl k = fibreMap F hj k := by
    rw [← cancel_mono (fibre j k).ι, Category.assoc]
    refine (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    rw [reassoc_of% e₁, lift_snd]
    exact (Subcomplex.lift_ι _ _).symm
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [fibreSndIso, reassoc_of% e₁]
  · simp [fibreSndIso, reassoc_of% e₂]

/-- **The Segal condition for a restriction**, from that of the fibres over the vertices of `J`. -/
theorem exists_segal_of_restriction (hρ : ρ ≫ w = lift (r ≫ p) j ▷ Δ[1] ≫ C)
    (hC₀ : ι₀ ≫ C = g) (hC₁ : ι₁ ≫ C = fst _ _ ≫ a) {d d₀ : D _⦋0⦌} (f : SSet.Edge d d₀)
    (h : ∀ (k : J _⦋0⦌) {x y₀ y₁ : V _⦋0⦌} (α : SSet.Edge x y₀) (β : SSet.Edge x y₁),
      α.edge = yonedaEquiv (lift (SSet.const ((d, k) : (D ⊗ J : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ C) →
      β.edge = g.app _ ((f.edge, J.σ 0 k) : (D ⊗ J : SSet.{u}) _⦋1⦌) →
      ∀ (T₀ : (fibre w x : SSet.{u}) ⟶ fibre w y₀) (T₁ : (fibre w x : SSet.{u}) ⟶ fibre w y₁),
        IsAssociatedFunctor w α T₀ → IsAssociatedFunctor w β T₁ → IsEquivalence (lift T₀ T₁)) :
    ∃ F : (fibre (r ≫ p) d : SSet.{u}) ⟶ fibre (r ≫ p) d₀, IsAssociatedFunctor (r ≫ p) f F ∧
      IsEquivalence (lift (fibreMap r rfl d) F) := by
  have := quasicategory_prod D J
  have hP := hw.of_isPullback hM
  have hp := hw.of_isPullback hA
  have := hp.1
  obtain ⟨G, F, hG, hG₀, hG₁, hGc⟩ := exists_fibre_transport_along hP f
  refine ⟨F, isAssociatedFunctor_of_transport hG hG₀ hG₁ hGc, ?_⟩
  have hj : F ≫ (fibre (r ≫ p) d₀).ι ≫ j = (fibre (r ≫ p) d).ι ≫ j := by
    have := congrArg (fun z => ι₁ ≫ z ≫ snd D J) hG
    simp only [Category.assoc, lift_snd, ι₁_fst_assoc] at this
    rw [← this, ← Category.assoc, ← hG₁, Category.assoc]
  have sq (d : D _⦋0⦌) := isPullback_fibre_lift (r ≫ p) j d
  have hJ (d : D _⦋0⦌) := hP.of_isPullback (sq d)
  have hF' : lift (fibreMap r rfl d) F ≫ snd _ _ ≫ (fibre (r ≫ p) d₀).ι ≫ j =
      (fibre (r ≫ p) d).ι ≫ j := by rw [lift_snd_assoc, hj]
  have hq : IsCoCartesianFibration
      (snd (fibre p d : SSet.{u}) (fibre (r ≫ p) d₀ : SSet.{u}) ≫ (fibre (r ≫ p) d₀).ι ≫ j) :=
    (isCoCartesianFibration_snd _ _).comp (hJ d₀)
  refine isEquivalence_of_fibrewise hq (hF'.symm ▸ hJ d) (fun e he => ?_) fun k =>
    isEquivalence_fibreMap_rfl hF' ?_
  · rw [hF'] at he
    have h₁ : IsCoCartesianEdge (lift (r ≫ p) j) ((fibre (r ≫ p) d).ι.app _ e) :=
      (Straightening.isCoCartesianEdge_app_iff_of_isPullback hP (sq d) e).2 he
    have h₂ := isCoCartesianEdge_app_end hP.1 G e (hG₀.symm ▸ h₁) hGc
    rw [hG₁] at h₂
    have h₃ := isCoCartesianEdge_app_of_restriction' hw hM hA hρ₀ hρ₁ hρc h₁
    exact IsCoCartesianEdge.comp_of_app (p := snd _ _) (isCoCartesianEdge_snd_of_invertible
      ((isInvertibleEdge_iff_edge (Edge.mk' _)).1 (Straightening.isInvertibleEdge_fibre hp _ h₃)))
      (.of_isPullback (sq d₀) h₂)
  · have sqX (d : D _⦋0⦌) := (sq d).paste_horiz hM
    let z (d : D _⦋0⦌) : (D ⊗ J : SSet.{u}) _⦋0⦌ := (d, k)
    have hx (d : D _⦋0⦌) : g.app _ (z d) = (lift (SSet.const d) (𝟙 J) ≫ g).app _ k :=
      congrArg (g.app (op ⦋0⦌)) (Prod.ext (InfinityCat.const_app_vertex d k).symm rfl)
    let α' := MapEdge.component C hC₀ hC₁ (z d)
    have hb : ((fibreIsoOfIsPullback (sqX d) k).inv ≫ (fibre _ k).ι) ≫ (fibre (r ≫ p) d).ι ≫ t =
        (fibre w _).ι := by
      rw [Category.assoc]
      exact fibreIsoOfIsPullback_inv_ι (sqX d) k
    have hbj : ((fibreIsoOfIsPullback (sqX d) k).inv ≫ (fibre _ k).ι) ≫ (fibre (r ≫ p) d).ι ≫ j =
        SSet.const k := by
      rw [Category.assoc, fibre_ι_comp, comp_const]
    refine isEquivalence_fibreMap_lift (hj := hj) (fibreIsoOfIsPullback (sqX d) k)
      (fibreIsoOfIsPullback hA d) (fibreIsoOfIsPullback (sqX d₀) k)
      (h k (y₀ := a.app _ d) (Edge.mk α'.edge (α'.src_eq.trans (hx d)) α'.tgt_eq)
        (Edge.mk (g.app _ ((f.edge, J.σ 0 k) : (D ⊗ J : SSet.{u}) _⦋1⦌))
          ((δ_naturality_apply g 1 _).symm.trans ((congrArg (g.app (op ⦋0⦌))
            (Prod.ext f.src_eq (δ_comp_σ_succ_apply (i := 0) k))).trans (hx d)))
          ((δ_naturality_apply g 0 _).symm.trans ((congrArg (g.app (op ⦋0⦌))
            (Prod.ext f.tgt_eq (δ_comp_σ_self_apply (i := 0) k))).trans (hx d₀))))
        rfl rfl _ _ ?_ ?_)
    · refine isAssociatedFunctor_of_cylinder
        (((fibreIsoOfIsPullback (sqX d) k).inv ≫ (fibre _ k).ι) ≫ (fibre (r ≫ p) d).ι) hρc ?_ ?_ ?_
      · rw [hρ]
        refine whiskerRight_comp_of_const (z := z d) ?_ C
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, Category.assoc, lift_fst, fibre_ι_comp, comp_const]
          exact (const_comp (z d) (fst D J)).symm
        · rw [Category.assoc, Category.assoc, lift_snd, hbj]
          exact (const_comp (z d) (snd D J)).symm
      · rw [hρ₀, Category.assoc, hb]
      · rw [hρ₁]
        simp only [Category.assoc, fibreIsoOfIsPullback_hom_ι]
        rw [reassoc_of% Straightening.fibreMap_ι r rfl d]
    · refine isAssociatedFunctor_of_cylinder
        ((fibreIsoOfIsPullback (sqX d) k).inv ≫ (fibre _ k).ι) (h := G ≫ t) (fun x => ?_) ?_ ?_ ?_
      · rw [← Category.assoc, yonedaEquiv_comp]
        exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hw hM _).2 (hGc _)
      · rw [Category.assoc, hM.w, reassoc_of% hG, ← Category.assoc, comp_lift,
          whiskerRight_snd_assoc, whiskerRight_fst_assoc, hbj]
        refine Eq.trans ?_ (congrArg (snd _ _ ≫ ·) ((congrArg (· ≫ g)
          (yonedaEquiv_symm_prod f k)).symm.trans (SSet.yonedaEquiv_symm_comp _ _)))
        rw [← Category.assoc, comp_lift, comp_const, comp_const]
      · rw [reassoc_of% hG₀, hb]
      · rw [reassoc_of% hG₁]
        simp only [Category.assoc, fibreIsoOfIsPullback_hom_ι]
        rw [reassoc_of% Straightening.fibreMap_ι F hj k]

end InfinityCat
