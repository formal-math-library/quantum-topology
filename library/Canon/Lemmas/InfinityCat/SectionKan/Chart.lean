import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.SectionKan.EndpointEquivalence

/-!
# A chart for the sections over a base change that is a product

Let `r : M ⟶ A` preserve coCartesian edges over `N(D)`, let `α` be a section of `A ⟶ N(D)` and
let `j : T ⟶ N(D)` have a homotopy to the constant map at `o` along which the base change of `M`
becomes a product.  Then there is a family of sections over `α` on `T`, indexed by the fibre of
`M` over `α o` and equal to it at a vertex over `o`, all of whose edges are coCartesian over the
base change along `α`: for the maps that keep the last vertex this is the chart of the free
modules (compare Lurie, *Higher algebra*, Remark 4.2.2.19 and Corollary 4.2.4.8).

## Main results

* `InfinityCat.SectionKan.exists_chart`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.SectionKan

variable {D : Type u} [Category.{0} D] {A M T : SSet.{u}} {p : A ⟶ nerve D} {r : M ⟶ A}
  {j : T ⟶ nerve D}

/-- An invertible transformation of maps into a fibre is one of the maps followed by its
inclusion. -/
theorem areNaturallyEquivalent_lift_fibre {S X K : SSet.{u}} {q : X ⟶ S} [InnerFibration q]
    {s : S _⦋0⦌} {f g : K ⟶ (fibre q s : SSet.{u})} (h : K ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ h = f ≫ (fibre q s).ι) (h₁ : ι₁ ≫ h = g ≫ (fibre q s).ι)
    (hq : h ≫ q = SSet.const s) (hh : IsInvertibleTransformation h) :
    AreNaturallyEquivalent f g := by
  let h' : K ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift h (range_le_fibre q s h hq)
  have hι : h' ≫ (fibre q s).ι = h := Subcomplex.lift_ι _ _
  refine ⟨h', ?_, ?_, fun k => ?_⟩
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, hι, h₀]
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, hι, h₁]
  · obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := q) (s := s) (hh k) (by
      change q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hq, comp_const]
      exact SSet.yonedaEquiv_const_one s)
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (Subtype.ext (he.trans ?_)) hei
    change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) =
      ((fibre q s).ι).app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h'))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hι]

/-- **The chart.**  A family of sections over `α` on `T`, the inclusion at the vertex `t₀`,
whose edges are coCartesian over the base change along `α`. -/
theorem exists_chart [Quasicategory T] (hr : IsIsofibration r) (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration (r ≫ p))
    (hpres : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    {o : (nerve D) _⦋0⦌} (H : T ⊗ Δ[1] ⟶ nerve D) (H₀ : ι₀ ≫ H = j)
    (H₁ : ι₁ ≫ H = SSet.const o)
    (hseg : ∀ t : T _⦋0⦌, ∃ (f : Edge (j.app _ t) o)
      (F : (fibre (r ≫ p) (j.app _ t) : SSet.{u}) ⟶ fibre (r ≫ p) o),
      f.edge = SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ H) ∧
        IsAssociatedFunctor (r ≫ p) f F ∧
        IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl (j.app _ t)) F))
    (α : nerve D ⟶ A) (hα : α ≫ p = 𝟙 _) (t₀ : T _⦋0⦌) (ht₀ : j.app _ t₀ = o)
    (hH : SSet.yonedaEquiv (lift (SSet.const t₀) (𝟙 Δ[1]) ≫ H) = (nerve D).σ 0 o) :
    ∃ G : T ⊗ (fibre r (α.app _ o) : SSet.{u}) ⟶ pullback r (j ≫ α),
      G ≫ pullback.snd r (j ≫ α) = fst _ _ ∧
      lift (SSet.const t₀) (𝟙 _) ≫ G ≫ pullback.fst r (j ≫ α) = (fibre r (α.app _ o)).ι ∧
      (∀ (e : T _⦋1⦌) (x : (fibre r (α.app _ o) : SSet.{u}) _⦋0⦌),
        IsCoCartesianEdge (pullback.snd r (j ≫ α))
          (G.app _ (e, (fibre r (α.app _ o) : SSet.{u}).σ 0 x))) ∧
      ∀ (e : T _⦋1⦌) (x : (fibre r (α.app _ o) : SSet.{u}) _⦋0⦌),
        IsCoCartesianEdge p ((j ≫ α).app _ e) → IsCoCartesianEdge (r ≫ p)
          ((G ≫ pullback.fst r (j ≫ α)).app _ (e, (fibre r (α.app _ o) : SSet.{u}).σ 0 x)) := by
  let q : M ⟶ nerve D := r ≫ p
  let N : SSet.{u} := fibre q o
  let C : SSet.{u} := fibre r (α.app _ o)
  have := hq.1
  have := hp.1
  have hri : InnerFibration r := hr.2.2.1
  have : Quasicategory N := quasicategory_fibre q o
  have sqM := IsPullback.of_hasPullback q j
  have sqA := IsPullback.of_hasPullback p j
  obtain ⟨Ψ, g, hgq, hg₀, hg₁, hgc, hinv, hΦ⟩ :=
    exists_isEquivalence_endpoint hp hq hpres H H₀ H₁ hseg
  let rT : pullback q j ⟶ pullback p j := baseChangeMap p r j
  have hrT : rT ≫ pullback.snd p j = pullback.snd q j :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hrT' : rT ≫ pullback.fst p j = pullback.fst q j ≫ r := pullback.lift_fst _ _ _
  have sqr : IsPullback (pullback.fst q j) rT r (pullback.fst p j) :=
    IsPullback.of_bot (by rw [hrT]; exact sqM) hrT'.symm sqA
  have : InnerFibration (pullback.snd p j) := Straightening.innerFibration_of_isPullback sqA hp.1
  have : Quasicategory (pullback p j : SSet.{u}) := quasicategory_of_innerFibration
    (pullback.snd p j)
  have hrTiso : IsIsofibration rT := hr.of_isPullback sqr
  have : InnerFibration rT := hrTiso.2.2.1
  have : Quasicategory (pullback q j : SSet.{u}) := hrTiso.1
  let a : T ⟶ pullback p j :=
    pullback.lift (j ≫ α) (𝟙 T) (by rw [Category.assoc, hα, Category.comp_id, Category.id_comp])
  -- the vertices over `α o` at `t₀`
  let incl : C ⟶ pullback q j := pullback.lift (fibre r (α.app _ o)).ι (SSet.const t₀) (by
    rw [← Category.assoc, fibre_ι_comp, const_comp, const_comp, ht₀]
    exact congrArg SSet.const (congrArg (fun φ : nerve D ⟶ nerve D => φ.app _ o) hα))
  have hincl : incl ≫ rT = SSet.const (a.app _ t₀) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hrT', pullback.lift_fst_assoc, fibre_ι_comp, const_comp]
      refine congrArg SSet.const ?_
      rw [← NatTrans.comp_app_apply, pullback.lift_fst, NatTrans.comp_app_apply, ht₀]
    · rw [Category.assoc, hrT, pullback.lift_snd, const_comp]
      refine congrArg SSet.const ?_
      rw [← NatTrans.comp_app_apply, pullback.lift_snd]
      rfl
  have hH₀ : lift (SSet.const t₀) (𝟙 _) ≫ H = SSet.const o :=
    SSet.yonedaEquiv.injective (hH.trans (SSet.yonedaEquiv_const_one o).symm)
  let c : C ⟶ N := Subcomplex.lift (fibre r (α.app _ o)).ι (range_le_fibre q o _ (by
    rw [← Category.assoc, fibre_ι_comp, const_comp]
    exact congrArg SSet.const (congrArg (fun φ : nerve D ⟶ nerve D => φ.app _ o) hα)))
  have hc : AreNaturallyEquivalent c (incl ≫ Ψ) := by
    refine areNaturallyEquivalent_lift_fibre ((incl ▷ Δ[1]) ≫ g) ?_ ?_ ?_ fun k => ?_
    · rw [ι₀_comp_assoc, hg₀, pullback.lift_fst, Subcomplex.lift_ι]
    · rw [ι₁_comp_assoc, hg₁, Category.assoc]
    · rw [Category.assoc, hgq, ← comp_whiskerRight_assoc, pullback.lift_snd,
        show (SSet.const t₀ : C ⟶ T) ▷ Δ[1] = snd C Δ[1] ≫ lift (SSet.const t₀) (𝟙 _) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp),
        Category.assoc, hH₀, comp_const]
    · obtain ⟨I⟩ := (hgc (incl.app _ k)).invStruct_of_degenerate (s := o) (by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hgq, lift_whiskerRight_assoc, const_comp]
        change SSet.yonedaEquiv (lift (SSet.const ((incl ≫ pullback.snd q j).app _ k)) _ ≫ H) = _
        rw [pullback.lift_snd, show (SSet.const t₀ : C ⟶ T).app _ k = t₀ from const_app_zero t₀ k]
        exact hH)
      refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_
        ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
      rw [lift_whiskerRight_assoc, const_comp]
  -- the chart on the fibre, corrected at `t₀`
  obtain ⟨G₀, hG₀, hG₀Ψ⟩ := hΦ.exists_map_over hrTiso a
  let G₁ : T ⊗ C ⟶ pullback q j := T ◁ c ≫ G₀
  have hG₁ : G₁ ≫ rT = fst _ _ ≫ a := by
    rw [Category.assoc, hG₀, whiskerLeft_fst_assoc]
  have hG₁Ψ : AreNaturallyEquivalent (G₁ ≫ Ψ) (snd T C ≫ c) := by
    have := hG₀Ψ.comp_left (T ◁ c)
    simpa [G₁] using this
  let at₀ : C ⟶ T ⊗ C := lift (SSet.const t₀) (𝟙 C)
  have hat₀ : AreNaturallyEquivalent ((at₀ ≫ G₁) ≫ Ψ) (incl ≫ Ψ) := by
    have h := (hG₁Ψ.comp_left at₀)
    rw [lift_snd_assoc, Category.id_comp, ← Category.assoc] at h
    exact h.trans hc
  obtain ⟨θ, θ₀, θ₁, θr, hθ⟩ := hΦ.exists_vertical_homotopy (at₀ ≫ G₁) incl (by
    rw [Category.assoc, hG₁, lift_fst_assoc, const_comp, hincl]) hat₀
  have θr' : θ ≫ rT = SSet.const (a.app _ t₀) := by
    rw [θr, Category.assoc at₀, hG₁, lift_fst_assoc, const_comp, comp_const]
  have : Mono at₀ := mono_of_mono_fac (lift_snd (SSet.const t₀) (𝟙 C))
  obtain ⟨l, hlr, hlat, hl₀, hlc⟩ := exists_coCartesian_lift_homotopy_of_mono (p := rT) at₀ G₁
    (snd _ _ ≫ fst _ _ ≫ a) ((β_ _ _).hom ≫ θ) (by rw [lift_snd_assoc, Category.id_comp, hG₁])
    (by rw [Category.assoc, θr', comp_const, whiskerLeft_snd_assoc, lift_fst_assoc, const_comp,
      comp_const])
    (by
      rw [← Category.assoc, show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫
        (β_ _ _).hom = ι₀ by ext d x <;> rfl, θ₀])
    (fun k => by
      refine isCoCartesianEdge_of_invStruct rT ?_
      obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hθ k)
      refine ⟨I.ofEq (congrArg SSet.yonedaEquiv ?_)⟩
      rw [← Category.assoc]
      exact congrArg (· ≫ θ) (by ext d x <;> rfl))
    (fun k _ => ⟨(pullback q j).σ 0 (G₁.app _ k), δ_comp_σ_succ_apply (i := (0 : Fin 1)) _,
      isCoCartesianEdge_of_invStruct rT
        ⟨(Edge.InvStruct.invStructId (G₁.app _ k)).ofEq rfl⟩, by
        rw [σ_naturality_apply, ← NatTrans.comp_app_apply, hG₁, ← SSet.yonedaEquiv_const_one]
        refine congrArg SSet.yonedaEquiv ?_
        rw [lift_snd_assoc, const_comp]⟩)
  let L : (T ⊗ C) ⊗ Δ[1] ⟶ pullback q j := (β_ _ _).hom ≫ l
  have hL₀ : ι₀ ≫ L = G₁ := by
    rw [← hl₀, ← Category.assoc]
    exact congrArg (· ≫ l) (by ext d x <;> rfl)
  let G₂ : T ⊗ C ⟶ pullback q j := ι₁ ≫ L
  have hLr : L ≫ rT = fst _ _ ≫ fst _ _ ≫ a := by
    rw [Category.assoc, hlr, ← Category.assoc, braiding_hom_snd]
  have hG₂ : G₂ ≫ rT = fst _ _ ≫ a := by rw [Category.assoc, hLr, ι₁_fst_assoc]
  have hG₂at : at₀ ≫ G₂ = incl := by
    rw [← θ₁, show θ = (β_ C Δ[1]).hom ≫ (β_ Δ[1] C).hom ≫ θ by simp, ← hlat]
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ l) (by ext d x <;> rfl)).trans (Category.assoc _ _ _)))
  have hLi : IsInvertibleTransformation L := fun k => by
    have hk := hlc k
    obtain ⟨I⟩ := hk.invStruct_of_degenerate (s := a.app _ ((fst T C).app _ k)) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hlr, lift_snd_assoc, const_comp]
      exact SSet.yonedaEquiv_const_one _)
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ l) (by ext d x <;> rfl)
  have hG₂Ψ : AreNaturallyEquivalent (G₂ ≫ Ψ) (snd T C ≫ c) :=
    (AreNaturallyEquivalent.comp_right
      (⟨L, hL₀, rfl, hLi⟩ : AreNaturallyEquivalent G₁ G₂) Ψ).symm.trans hG₁Ψ
  -- all its edges are inverted by `Ψ`
  have hedge : ∀ (e : T _⦋1⦌) (x : C _⦋0⦌),
      IsCoCartesianEdge rT (G₂.app _ (e, C.σ 0 x)) := fun e x => by
    refine isCoCartesianEdge_of_isEquivalence_lift hΦ ?_
    have : Quasicategory C := quasicategory_fibre r _
    have : Quasicategory (T ⊗ C : SSet.{u}) := quasicategory_tensorObj T C
    let E : Edge (X := (T ⊗ C : SSet.{u})) (T.δ 1 e, x) (T.δ 0 e, x) :=
      Edge.mk (e, C.σ 0 x) (Prod.ext rfl (δ_comp_σ_succ_apply (i := (0 : Fin 1)) x))
        (Prod.ext rfl (δ_comp_σ_self_apply (i := (0 : Fin 1)) x))
    exact (isInvertibleEdge_iff_edge _).1
      ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent hG₂Ψ E).2
        (isInvertibleEdge_of_edge_eq (f := Edge.id (c.app _ x)) (σ_naturality_apply c 0 x).symm
          (isInvertibleEdge_id _)))
  -- into the base change along `α`
  let κ : pullback r (j ≫ α) ⟶ pullback q j := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
    (by rw [← Category.assoc, pullback.condition, Category.assoc, Category.assoc, hα,
      Category.comp_id])
  have hκ : IsPullback κ (pullback.snd r (j ≫ α)) rT a := by
    refine IsPullback.of_right ?_ (pullback.hom_ext ?_ ?_) sqr
    · rw [pullback.lift_fst, pullback.lift_fst]
      exact IsPullback.of_hasPullback r (j ≫ α)
    · rw [Category.assoc, hrT', pullback.lift_fst_assoc, pullback.condition, Category.assoc,
        pullback.lift_fst]
    · rw [Category.assoc, hrT, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        Category.comp_id]
  let G : T ⊗ C ⟶ pullback r (j ≫ α) := hκ.lift G₂ (fst _ _) hG₂
  have hGκ : G ≫ κ = G₂ := hκ.lift_fst _ _ _
  have hGs : G ≫ pullback.snd r (j ≫ α) = fst _ _ := hκ.lift_snd _ _ _
  have hGf : G ≫ pullback.fst r (j ≫ α) = G₂ ≫ pullback.fst q j := by
    rw [← hGκ, Category.assoc, pullback.lift_fst]
  refine ⟨G, hGs, ?_, fun e x => ?_, fun e x he => ?_⟩
  · rw [hGf, reassoc_of% hG₂at, pullback.lift_fst]
  · refine IsCoCartesianEdge.of_isPullback hκ ?_
    change IsCoCartesianEdge rT ((G ≫ κ).app _ (e, C.σ 0 x))
    rw [hGκ]
    exact hedge e x
  · rw [hGf]
    refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sqM _).2 ?_
    rw [← hrT]
    refine (hedge e x).comp_of_app (IsCoCartesianEdge.of_isPullback sqA ?_)
    change IsCoCartesianEdge p (((G₂ ≫ rT) ≫ pullback.fst p j).app _ (e, C.σ 0 x))
    rw [hG₂, Category.assoc, pullback.lift_fst]
    exact he

end InfinityCat.SectionKan
