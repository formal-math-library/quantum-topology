import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianIntoFinal
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CommutativeModules.EmptyFamily
import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianFibration
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Edges of a module along which no object acts

Let `(s, r)` be a module over a symmetric monoidal infinity-category `q`.  Along a map of sets with
a marked point that sends no point to the marked one, no object of `q` acts on the module.  So the
coCartesian edges of the module over such maps are also Cartesian over the algebra, and every edge
of the algebra over such a map has a Cartesian lift with given end.

## Main results

* `FurtherNotions.isCartesianEdge_toAlgebraOver`
* `FurtherNotions.exists_isCartesianEdge_toAlgebraOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open MonoidalClosed (curry uncurry)
open InfinityCat.LeftModulesCartesian (lastPinch lastPinch_zero lastPinch_one pinch_edge_cases
  lift_collapse_lastPinch endIncl_zero_lastPinch
  range_lastPinch_le range_endIncl_one_lastPinch_le)

namespace FurtherNotions

/-- An edge of sets with a marked point along which no point goes to the marked one. -/
def IsUnmarkedEdge (e : (InfinityCat.NMarked.{u} Unit) _⦋1⦌) : Prop :=
  ∀ i : Fin (ComposableArrows.left (C := InfinityCat.MarkedFin.{u} Unit) e).card,
    ComposableArrows.hom (C := InfinityCat.MarkedFin.{u} Unit) e i ≠ MarkedPos.marked ()

/-- Along a degenerate edge no point goes to the marked one. -/
theorem isUnmarkedEdge_σ (x : (InfinityCat.NMarked.{u} Unit) _⦋0⦌) :
    IsUnmarkedEdge ((InfinityCat.NMarked.{u} Unit).σ 0 x) := by
  intro i hi
  have h : ComposableArrows.hom (C := InfinityCat.MarkedFin.{u} Unit)
      ((InfinityCat.NMarked.{u} Unit).σ 0 x) = 𝟙 _ := CategoryTheory.Functor.map_id x _
  rw [h] at hi
  exact nomatch (Option.some.inj hi : (Sum.inr i : Unit ⊕ _) = Sum.inl ())

/-- Along a composite no point goes to the marked one if none does along the two edges. -/
theorem isUnmarkedEdge_long (t : (InfinityCat.NMarked.{u} Unit) _⦋2⦌)
    (h₂ : IsUnmarkedEdge ((InfinityCat.NMarked.{u} Unit).δ 2 t))
    (h₀ : IsUnmarkedEdge ((InfinityCat.NMarked.{u} Unit).δ 0 t)) :
    IsUnmarkedEdge ((InfinityCat.NMarked.{u} Unit).δ 1 t) := by
  intro i hi
  let f := ComposableArrows.hom (C := InfinityCat.MarkedFin.{u} Unit)
    ((InfinityCat.NMarked.{u} Unit).δ 2 t)
  let g := ComposableArrows.hom (C := InfinityCat.MarkedFin.{u} Unit)
    ((InfinityCat.NMarked.{u} Unit).δ 0 t)
  have h : ComposableArrows.hom (C := InfinityCat.MarkedFin.{u} Unit)
      ((InfinityCat.NMarked.{u} Unit).δ 1 t) = f ≫ g := CategoryTheory.Functor.map_comp t _ _
  rw [h] at hi
  change (f i).bind g = _ at hi
  rcases hf : f i with _ | _ | j
  · rw [hf] at hi
    exact nomatch hi
  · exact h₂ i hf
  · rw [hf] at hi
    exact h₀ j hi

/-- Two Cartesian edges with the same end and the same image differ by an invertible edge. -/
theorem IsCartesianEdge.exists_invertible {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : InnerFibration p) {e f : X _⦋1⦌} (he : SSet.IsCartesianEdge p e)
    (hf : SSet.IsCartesianEdge p f) (h : X.δ 0 f = X.δ 0 e) (hpf : p.app _ f = p.app _ e) :
    ∃ σ : X _⦋2⦌, X.δ 0 σ = e ∧ X.δ 1 σ = f ∧ IsInvertibleEdge (Edge.mk' (X.δ 2 σ)) := by
  obtain ⟨σ, h₀, h₁, hσ⟩ := IsCartesianEdge.exists_two_simplex he f h (S.σ 0 (p.app _ e))
    (δ_comp_σ_self_apply (0 : Fin 2) _) ((δ_comp_σ_succ_apply (0 : Fin 2) _).trans hpf.symm)
  exact ⟨σ, h₀, h₁, IsCartesianEdge.isInvertibleEdge_of_degenerate hp _
    (IsCartesianEdge.first_of_triangle hp σ (h₀ ▸ he) (h₁ ▸ hf)) (s := S.δ 1 (p.app _ e)) (by
      change p.app _ (X.δ 2 σ) = _
      rw [δ_naturality_apply, hσ]
      exact δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _)⟩

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ InfinityCat.NMarked.{u} Unit} {r : M ⟶ V}

/-- **CoCartesian edges along which nothing acts are Cartesian over the algebra.** -/
theorem isCartesianEdge_toAlgebraOver (h : IsCommutativeModule q s r) {e : M _⦋1⦌}
    (he : IsCoCartesianEdge s e) (hu : IsUnmarkedEdge (s.app _ e)) :
    SSet.IsCartesianEdge h.toAlgebraOver e := by
  intro n σ τ hσe sq
  have : Quasicategory (InfinityCat.NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (Δ[n + 2] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex _
  let Hn : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, Fin.last (n + 2)]
  let R : Δ[1] ⊗ Δ[n + 2] ⟶ (Δ[n + 2] : SSet.{u}) := mapOfPair (lastPinch n)
  let R' : Δ[1] ⊗ (Hn : SSet.{u}) ⟶ (Hn : SSet.{u}) :=
    Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ Hn.ι ≫ R) range_lastPinch_le
  let R₁ : Δ[n + 2] ⟶ (Hn : SSet.{u}) :=
    Subcomplex.lift (endIncl 1 Δ[n + 2] ≫ R) range_endIncl_one_lastPinch_le
  have hR' : R' ≫ Hn.ι = (Δ[1] : SSet.{u}) ◁ Hn.ι ≫ R := Subcomplex.lift_ι _ _
  have hR₁ : R₁ ≫ Hn.ι = endIncl 1 _ ≫ R := Subcomplex.lift_ι _ _
  have hR'₀ : endIncl 0 _ ≫ R' = 𝟙 (Hn : SSet.{u}) := by
    rw [← cancel_mono Hn.ι, Category.assoc, hR', ← endIncl_naturality_assoc]
    exact ((congrArg (Hn.ι ≫ ·) endIncl_zero_lastPinch).trans (Category.comp_id _)).trans
      (Category.id_comp _).symm
  have hR'₁ : endIncl 1 _ ≫ R' = Hn.ι ≫ R₁ := by
    rw [← cancel_mono Hn.ι, Category.assoc, hR', ← endIncl_naturality_assoc, Category.assoc, hR₁]
  -- the arrows of the pinch are the last edge and degenerate ones
  have hv : ∀ x : (Δ[n + 2] : SSet.{u}) _⦋0⦌, x ∈ Hn.obj (op ⦋0⦌) := fun x => by
    rw [show Hn = Λ[n + 2, Fin.last (n + 2)] from rfl, horn_obj_eq_univ _ 0]
    exact Set.mem_univ _
  have key : ∀ x : (Hn : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ R' ≫ σ)) ∧
        IsUnmarkedEdge (s.app _ (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ R' ≫ σ))) := by
    intro x
    let i : Fin (n + 3) := stdSimplex.asOrderHom x.1 0
    let l : (Hn : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ R')
    have hl₀ : l.1 0 = i := lastPinch_zero _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    change IsCoCartesianEdge s (σ.app _ l) ∧ IsUnmarkedEdge (s.app _ (σ.app _ l))
    have hdeg : l.1 1 = i → l = (Hn : SSet.{u}).σ 0 x := fun hl₁ =>
      Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by
        fin_cases j
        · exact hl₀
        · exact hl₁)
    by_cases hi : l.1 1 = i
    · rw [hdeg hi, σ_naturality_apply, σ_naturality_apply]
      exact ⟨isCoCartesianEdge_σ_zero' h.isCoCartesianFibration.1 _, isUnmarkedEdge_σ _⟩
    · have hl₁ : l.1 1 = lastPinch n (1, i) := rfl
      have hi' : i = (Fin.last (n + 1)).castSucc := by
        have hle : (Fin.last (n + 1)).castSucc ≤ i := by
          by_contra hle
          exact hi (hl₁.trans (if_neg fun h => hle h.2))
        refine (pinch_edge_cases hle).resolve_right fun h => hi ?_
        rw [hl₁, lastPinch_one hle, h]
      have : σ.app _ l = e := by
        rw [← hσe]
        refine congrArg (σ.app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_))
        fin_cases j
        · exact hl₀.trans hi'
        · exact hl₁.trans (lastPinch_one hi'.ge)
      rw [this]
      exact ⟨he, hu⟩
  have hrow : ∀ x : (Hn : SSet.{u}) _⦋0⦌, lift (𝟙 Δ[1]) (SSet.const x.1) ≫ R ≫ τ =
      lift (𝟙 Δ[1]) (SSet.const x) ≫ R' ≫ σ ≫ h.toAlgebraOver := fun x => by
    rw [sq.w, reassoc_of% hR', lift_whiskerLeft_assoc, const_comp]
    rfl
  have hedge : ∀ {Y : SSet.{u}} (G : Δ[n + 2] ⟶ Y) (x : (Δ[n + 2] : SSet.{u}) _⦋0⦌),
      ihomEdge ((curry (R ≫ G)).app _ x) =
        SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ R ≫ G) := fun G x => by
    rw [ihomEdge_app, MonoidalClosed.uncurry_curry]
  have hs : ∀ x : (Hn : SSet.{u}) _⦋0⦌,
      lift (𝟙 Δ[1]) (SSet.const x.1) ≫ R ≫ τ ≫ pullback.snd _ _ =
        (lift (𝟙 Δ[1]) (SSet.const x) ≫ R' ≫ σ) ≫ s := fun x => by
    rw [reassoc_of% hrow x, h.toAlgebraOver_snd, Category.assoc, Category.assoc]
  have hr : ∀ x : (Hn : SSet.{u}) _⦋0⦌,
      lift (𝟙 Δ[1]) (SSet.const x.1) ≫ R ≫ τ ≫ pullback.fst _ _ =
        (lift (𝟙 Δ[1]) (SSet.const x) ≫ R' ≫ σ) ≫ r := fun x => by
    rw [reassoc_of% hrow x, pullback.lift_fst, Category.assoc, Category.assoc]
  have hσs : σ ≫ s = Hn.ι ≫ τ ≫ pullback.snd _ _ := by
    rw [← reassoc_of% sq.w, h.toAlgebraOver_snd]
  have hσr : σ ≫ r = Hn.ι ≫ τ ≫ pullback.fst _ _ := by
    rw [← reassoc_of% sq.w, pullback.lift_fst]
  obtain ⟨ψ, hψ, hψs, hψr, -, -⟩ := h.exists_arrows
    (g := curry (R ≫ τ ≫ pullback.snd q InfinityCat.NMarked.collapse)) (fun w m n f hf => by
      have h₁ := (key ⟨w, hv w⟩).2
      rw [← SSet.yonedaEquiv_comp] at h₁
      exact (congrArg IsUnmarkedEdge (hf.symm.trans ((hedge _ w).trans
        (congrArg SSet.yonedaEquiv (hs ⟨w, hv w⟩))))).mpr h₁)
    Hn.ι (𝟙 _) (curry (R ≫ τ ≫ pullback.fst q InfinityCat.NMarked.collapse)) (R₁ ≫ σ)
    (curry (R' ≫ σ)) (by
      rw [Category.id_comp, ← MonoidalClosed.curry_natural_right,
        ← MonoidalClosed.curry_natural_right]
      simp only [Category.assoc, pullback.condition]) (fun x => by
      have h₁ := h.isCoCartesianEdge_map _ (key ⟨x, hv x⟩).1
      rw [← SSet.yonedaEquiv_comp] at h₁
      exact (congrArg (IsCoCartesianEdge q) ((hedge _ x).trans
        (congrArg SSet.yonedaEquiv (hr ⟨x, hv x⟩)))).mpr h₁) (by
      rw [Category.id_comp, curry_arrowEnd, Category.assoc, hσs, reassoc_of% hR₁]) (by
      rw [curry_arrowEnd, Category.assoc, hσr, reassoc_of% hR₁]) (by
      rw [Category.id_comp, ← MonoidalClosed.curry_natural_right,
        ← MonoidalClosed.curry_natural_left, Category.assoc, hσs, reassoc_of% hR']) (by
      rw [← MonoidalClosed.curry_natural_right,
        ← MonoidalClosed.curry_natural_left, Category.assoc, hσr, reassoc_of% hR']) (by
      rw [curry_arrowEnd, reassoc_of% hR'₁]) (fun x => by
      rw [ihomEdge_app, MonoidalClosed.uncurry_curry]
      exact (key x).1)
  refine ⟨⟨⟨ψ ≫ arrowEnd M 0, ?_, ?_⟩⟩⟩
  · rw [reassoc_of% hψ, curry_arrowEnd, reassoc_of% hR'₀]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, ← map_arrowEnd, reassoc_of% hψr,
        curry_arrowEnd]
      exact (congrArg (· ≫ τ ≫ _) endIncl_zero_lastPinch).trans (Category.id_comp _)
    · rw [Category.assoc, Category.assoc, h.toAlgebraOver_snd, ← map_arrowEnd, reassoc_of% hψs,
        curry_arrowEnd]
      exact (congrArg (· ≫ τ ≫ _) endIncl_zero_lastPinch).trans (Category.id_comp _)

/-- CoCartesian edges of the algebra along which nothing acts have coCartesian lifts with given
end. -/
theorem exists_isCoCartesianEdge_end (h : IsCommutativeModule q s r) (y : M _⦋0⦌)
    (ε : (algebraOverMarked q Unit) _⦋1⦌)
    (hy : (algebraOverMarked q Unit).δ 0 ε = h.toAlgebraOver.app _ y)
    (hu : IsUnmarkedEdge ((pullback.snd q InfinityCat.NMarked.collapse).app _ ε))
    (hε : IsCoCartesianEdge q ((pullback.fst q InfinityCat.NMarked.collapse).app _ ε)) :
    ∃ e : M _⦋1⦌, M.δ 0 e = y ∧ h.toAlgebraOver.app _ e = ε ∧ IsCoCartesianEdge s e := by
  have : Quasicategory (Δ[0] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex _
  let E : Δ[1] ⊗ Δ[0] ⟶ algebraOverMarked q Unit := fst _ _ ≫ SSet.yonedaEquiv.symm ε
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hE : ∀ {Y : SSet.{u}} (φ : algebraOverMarked q Unit ⟶ Y) (x : (Δ[0] : SSet.{u}) _⦋0⦌),
      ihomEdge ((curry (E ≫ φ)).app _ x) = φ.app _ ε := fun φ x => by
    rw [ihomEdge_app, MonoidalClosed.uncurry_curry, Category.assoc, lift_fst_assoc,
      Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hE₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[0]) ≫ E =
      SSet.yonedaEquiv.symm y ≫ h.toAlgebraOver := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp _ h.toAlgebraOver, Equiv.apply_symm_apply, ← hy, lift_fst_assoc]
    exact yonedaEquiv_symm_app_one ε
  obtain ⟨ψ, -, hψs, hψr, hψm, hψc⟩ := h.exists_arrows
    (g := curry (E ≫ pullback.snd q InfinityCat.NMarked.collapse)) (fun w m n f hf => by
      exact (congrArg IsUnmarkedEdge (hf.symm.trans (hE _ w))).mpr hu)
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (𝟙 _)
    (curry (E ≫ pullback.fst q InfinityCat.NMarked.collapse)) (SSet.yonedaEquiv.symm y)
    (Subcomplex.isInitialBot.to _) (by
      rw [Category.id_comp, ← MonoidalClosed.curry_natural_right,
        ← MonoidalClosed.curry_natural_right]
      simp only [Category.assoc, pullback.condition]) (fun x => by
      rw [hE]
      exact hε) (by
      rw [Category.id_comp, curry_arrowEnd, reassoc_of% hE₁, h.toAlgebraOver_snd]) (by
      rw [curry_arrowEnd, reassoc_of% hE₁, pullback.lift_fst])
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) (fun x => x.2.elim)
  refine ⟨ihomEdge (ψ.app _ o), ?_, ?_, hψc o⟩
  · rw [(ihomEdge_δ ψ o).2, hψm]
    exact (congrArg ((SSet.yonedaEquiv.symm y).app _) (stdSimplex.obj₀Equiv.injective
      (Subsingleton.elim (α := Fin 1) _ _))).trans (SSet.yonedaEquiv.apply_symm_apply y)
  · refine app_ext_of_isPullback (IsPullback.of_hasPullback q InfinityCat.NMarked.collapse) ?_ ?_
    · rw [← NatTrans.comp_app_apply, pullback.lift_fst, ← ihomEdge_ihomMap, ← hE _ o, ← hψr]
      rfl
    · rw [← NatTrans.comp_app_apply, h.toAlgebraOver_snd, ← ihomEdge_ihomMap, ← hE _ o,
        ← Category.id_comp (curry (E ≫ _)), ← hψs]
      rfl

/-- **Edges of the algebra along which nothing acts have Cartesian lifts with given end.** -/
theorem exists_isCartesianEdge_toAlgebraOver (h : IsCommutativeModule q s r) (y : M _⦋0⦌)
    (ε : (algebraOverMarked q Unit) _⦋1⦌)
    (hy : (algebraOverMarked q Unit).δ 0 ε = h.toAlgebraOver.app _ y)
    (hu : IsUnmarkedEdge ((pullback.snd q InfinityCat.NMarked.collapse).app _ ε)) :
    ∃ e : M _⦋1⦌, M.δ 0 e = y ∧ h.toAlgebraOver.app _ e = ε ∧
      SSet.IsCartesianEdge h.toAlgebraOver e := by
  have : Quasicategory (algebraOverMarked q Unit) := h.isIsofibration.2.1
  let n := (nerveEquiv (s.app _ y)).card
  have hn : s.app _ y = InfinityCat.NMarked.pt n := (nerveEquiv.symm_apply_apply _).symm
  obtain ⟨f, hf₁, hfs, hf⟩ := h.isCoCartesianFibration.2 y
    (InfinityCat.NMarked.forgetEdge Unit n).edge
    ((InfinityCat.NMarked.forgetEdge Unit n).src_eq.trans hn.symm)
  have hfu : IsUnmarkedEdge (s.app _ f) := by
    rw [hfs]
    exact fun i hi => nomatch hi
  have hfc := isCartesianEdge_toAlgebraOver h hf hfu
  let b := h.toAlgebraOver.app _ f
  obtain ⟨c, ⟨t⟩⟩ := exists_compStruct (Edge.mk ε rfl hy)
    (Edge.mk b ((δ_naturality_apply _ 1 f).symm.trans (congrArg _ hf₁))
      (δ_naturality_apply _ 0 f).symm)
  have hcu : IsUnmarkedEdge ((pullback.snd q InfinityCat.NMarked.collapse).app _ c.edge) := by
    rw [← t.d₁, δ_naturality_apply]
    refine isUnmarkedEdge_long _ ?_ ?_
    · rw [← δ_naturality_apply, t.d₂]
      exact hu
    · rw [← δ_naturality_apply, t.d₀]
      refine (congrArg IsUnmarkedEdge ?_).mpr hfu
      exact congrArg (fun φ : M ⟶ _ => φ.app _ f) h.toAlgebraOver_snd
  obtain ⟨k, hk₀, hkc, hk⟩ := exists_isCoCartesianEdge_end h (M.δ 0 f) c.edge c.tgt_eq hcu
    (h.isSymmetricMonoidal.isCoCartesianFibration.isCoCartesianEdge_of_isFinalOver fun x hx =>
      h.isFinalOver_algebra_zero x (hx.trans (by
        have e₁ : s.app _ (M.δ 0 f) = InfinityCat.NMarked.pt 0 :=
          (δ_naturality_apply s 0 f).trans ((congrArg _ hfs).trans
            (InfinityCat.NMarked.forgetEdge Unit n).tgt_eq)
        rw [← δ_naturality_apply, c.tgt_eq, ← NatTrans.comp_app_apply, pullback.lift_fst]
        exact (congrArg (fun φ : M ⟶ _ => φ.app _ (M.δ 0 f)) h.comp_eq).trans
          ((congrArg (InfinityCat.NMarked.collapse.app _) e₁).trans (ComposableArrows.ext₀ rfl)))))
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex hfc k hk₀ t.simplex t.d₀
    (t.d₁.trans hkc.symm)
  have hkc' := isCartesianEdge_toAlgebraOver h hk ((congrArg IsUnmarkedEdge
    ((congrArg (fun φ : M ⟶ _ => φ.app _ k) h.toAlgebraOver_snd).symm.trans
      (congrArg ((pullback.snd q InfinityCat.NMarked.collapse).app _) hkc))).mpr hcu)
  refine ⟨M.δ 2 σ, ?_, ?_, IsCartesianEdge.first_of_triangle h.isIsofibration.2.2.1 σ
    (hσ₀ ▸ hfc) (hσ₁ ▸ hkc')⟩
  · rw [← hf₁, ← hσ₀]
    exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ
  · rw [δ_naturality_apply, hσ]
    exact t.d₂

/-- Cartesian edges along which nothing acts are coCartesian if their image in the algebra is. -/
theorem isCoCartesianEdge_of_isCartesianEdge (h : IsCommutativeModule q s r) {e : M _⦋1⦌}
    (he : SSet.IsCartesianEdge h.toAlgebraOver e) (hu : IsUnmarkedEdge (s.app _ e))
    (hr : IsCoCartesianEdge q (r.app _ e)) : IsCoCartesianEdge s e := by
  have : Quasicategory (algebraOverMarked q Unit) := h.isIsofibration.2.1
  have : Quasicategory M := h.isIsofibration.1
  have : Quasicategory (InfinityCat.NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hs : (pullback.snd q InfinityCat.NMarked.collapse).app _ (h.toAlgebraOver.app _ e) =
      s.app _ e := congrArg (fun φ : M ⟶ _ => φ.app _ e) h.toAlgebraOver_snd
  have hfst : (pullback.fst q InfinityCat.NMarked.collapse).app _ (h.toAlgebraOver.app _ e) =
      r.app _ e := congrArg (fun φ : M ⟶ _ => φ.app _ e) (pullback.lift_fst _ _ _)
  obtain ⟨f, hf₀, hfe, hf⟩ := exists_isCoCartesianEdge_end h (M.δ 0 e) (h.toAlgebraOver.app _ e)
    (δ_naturality_apply _ 0 e).symm (hs ▸ hu) (hfst ▸ hr)
  have hfu : s.app _ f = s.app _ e := by
    rw [← hs, ← hfe]
    exact (congrArg (fun φ : M ⟶ _ => φ.app _ f) h.toAlgebraOver_snd).symm
  obtain ⟨σ, h₀, h₁, h₂⟩ := IsCartesianEdge.exists_invertible h.isIsofibration.2.2.1
    (isCartesianEdge_toAlgebraOver h hf (hfu ▸ hu)) he hf₀.symm hfe.symm
  rw [← h₁]
  exact IsCoCartesianEdge.long_of_triangle h.isCoCartesianFibration.1 σ
    (isCoCartesianEdge_of_isInvertibleEdge h.isCoCartesianFibration.1 (Edge.mk' (M.δ 2 σ))
      ((isInvertibleEdge_iff_edge _).1 h₂))
    (h₀.symm ▸ hf)

end FurtherNotions
