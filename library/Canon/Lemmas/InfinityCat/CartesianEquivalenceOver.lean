import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# Cartesian edges under equivalences over the base and base change

A map over the base with a left inverse up to natural equivalence over it reflects Cartesian
edges, so equivalences over the base of coCartesian fibrations keep them in both directions.
Equivalences over a base pull back along any map.  A Cartesian edge of a base change is Cartesian
in the total space as soon as some Cartesian edge there has its image and its target.

## Main results

* `InfinityCat.CatTransfer.isCartesianEdge_of_app`,
  `InfinityCat.CatTransfer.isCartesianEdge_app_iff`.
* `InfinityCat.IsEquivalenceOver.exists_baseChange`.
* `InfinityCat.IsCartesianEdge.app_of_isPullback`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet (yonedaEquiv)

namespace InfinityCat

namespace CatTransfer

open Straightening (IsVerticalHomotopy)

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- A map over the base with a left inverse up to natural equivalence over it reflects
Cartesian edges. -/
theorem isCartesianEdge_of_app (hq : IsCoCartesianFibration q) {e : X ⟶ Y} (he : e ≫ q = p)
    {g : Y ⟶ X} (hg : g ≫ p = q) (hge : AreNaturallyEquivalentOver q (g ≫ e) (𝟙 Y))
    {v : Y _⦋1⦌} (hv : SSet.IsCartesianEdge p (g.app _ v)) : SSet.IsCartesianEdge q v := by
  intro n σ₀ τ hd sq
  obtain ⟨⟨l⟩⟩ := hv n (σ₀ ≫ g) τ (congrArg (g.app _) hd) ⟨by rw [Category.assoc, hg, sq.w]⟩
  obtain ⟨h, hh, h₀, h₁⟩ := (areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 hge
  have hσeq : (l.l ≫ e) ≫ q = τ := by rw [Category.assoc, he, l.fac_right]
  obtain ⟨G, hG, hGi, hG₀⟩ := IsVerticalHomotopy.extend_zero hq Λ[n + 2, Fin.last (n + 2)].ι
    (l.l ≫ e) (σ₀ ▷ Δ[1] ≫ h) (by
      have := hh.whiskerRight σ₀
      rwa [show σ₀ ≫ (g ≫ e) ≫ q = Λ[n + 2, Fin.last (n + 2)].ι ≫ (l.l ≫ e) ≫ q from by
        rw [hσeq, ← sq.w, Category.assoc, he, hg]] at this)
    (by rw [ι₀_comp_assoc, h₀, ← Category.assoc, ← Category.assoc, l.fac_left])
  refine ⟨⟨⟨ι₁ ≫ G, ?_, by rw [hG.ι₁_comp, hσeq]⟩⟩⟩
  rw [← ι₁_comp_assoc, hGi, ι₁_comp_assoc, h₁, Category.comp_id]

/-- **Equivalences over the base keep and reflect Cartesian edges.** -/
theorem isCartesianEdge_app_iff [Quasicategory S] (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) {e : X ⟶ Y} (h : IsEquivalenceOver p q e) (a : X _⦋1⦌) :
    SSet.IsCartesianEdge q (e.app _ a) ↔ SSet.IsCartesianEdge p a := by
  obtain ⟨he, g, hg, hX, hY⟩ := h
  refine ⟨fun ha => isCartesianEdge_of_app hp hg he (areNaturallyEquivalentOver_symm hp hX) ha,
    fun ha => isCartesianEdge_of_app hq he hg hY ?_⟩
  have := hp.1
  exact IsCartesianEdge.of_areNaturallyEquivalent hp.1 hX.areNaturallyEquivalent
    (e := a) ha

end CatTransfer

variable {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {f : T ⟶ S}

/-- A natural equivalence over the base pulls back to one over the new base. -/
theorem AreNaturallyEquivalentOver.baseChangeOver {A A' Y' : SSet.{u}} {iY : Y' ⟶ Y}
    {q' : Y' ⟶ T} (hY : IsPullback iY q' q f) (hq : IsCoCartesianFibration q) {F G : A ⟶ Y}
    (h : AreNaturallyEquivalentOver q F G) {i : A' ⟶ A} {F' G' : A' ⟶ Y'}
    (hF : F' ≫ iY = i ≫ F) (hG : G' ≫ iY = i ≫ G) (hFG : G' ≫ q' = F' ≫ q') :
    AreNaturallyEquivalentOver q' F' G' := by
  have := hq.1
  have hq' := hq.of_isPullback hY
  have := hq'.1
  obtain ⟨H, h₀, h₁, hH, hinv⟩ := h.exists_invertibleTransformation
  have w : (i ▷ Δ[1] ≫ H) ≫ q = (fst _ _ ≫ F' ≫ q') ≫ f := by
    rw [Category.assoc, hH, whiskerRight_fst_assoc, ← reassoc_of% hF, hY.w, Category.assoc,
      Category.assoc]
  refine areNaturallyEquivalentOver_of_transformation (hY.lift _ _ w) (hY.hom_ext ?_ ?_)
    (hY.hom_ext ?_ ?_) (hY.lift_snd _ _ w) fun a => ?_
  · rw [Category.assoc, hY.lift_fst, ι₀_comp_assoc, h₀, hF]
  · rw [Category.assoc, hY.lift_snd, ι₀_fst_assoc]
  · rw [Category.assoc, hY.lift_fst, ι₁_comp_assoc, h₁, hG]
  · rw [Category.assoc, hY.lift_snd, ι₁_fst_assoc, hFG]
  · have hc : iY.app _ (yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ hY.lift _ _ w)) =
        yonedaEquiv (lift (SSet.const (i.app _ a)) (𝟙 Δ[1]) ≫ H) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hY.lift_fst, lift_whiskerRight_assoc, const_comp]
    obtain ⟨I⟩ := (IsCoCartesianEdge.of_isPullback hY
        (e := yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ hY.lift _ _ w))
        (by rw [hc]
            exact Straightening.isCoCartesianEdge_of_vertical_invertible hq
              (Edge.mk' _) (hinv (i.app _ a))
              (app_component_eq hH (i.app _ a)))).invStruct_of_degenerate
        (s := (F' ≫ q').app _ a) (by
          rw [← SSet.yonedaEquiv_comp, Category.assoc, hY.lift_snd]
          exact component_fst_comp (F' ≫ q') a)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **Equivalences over a base pull back to equivalences over the new base.** -/
theorem IsEquivalenceOver.exists_baseChange {e : X ⟶ Y} (he : IsEquivalenceOver p q e)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {X' Y' : SSet.{u}}
    {iX : X' ⟶ X} {p' : X' ⟶ T} (hX : IsPullback iX p' p f) {iY : Y' ⟶ Y} {q' : Y' ⟶ T}
    (hY : IsPullback iY q' q f) :
    ∃ e' : X' ⟶ Y', e' ≫ iY = iX ≫ e ∧ IsEquivalenceOver p' q' e' := by
  obtain ⟨he₀, g, hg, hXX, hYY⟩ := he
  let e' : X' ⟶ Y' := hY.lift (iX ≫ e) p' (by rw [Category.assoc, he₀, hX.w])
  let g' : Y' ⟶ X' := hX.lift (iY ≫ g) q' (by rw [Category.assoc, hg, hY.w])
  refine ⟨e', hY.lift_fst _ _ _, hY.lift_snd _ _ _, g', hX.lift_snd _ _ _, ?_, ?_⟩
  · refine hXX.baseChangeOver hX hp (i := iX) ?_ ?_ ?_
    · rw [Category.id_comp, Category.comp_id]
    · rw [Category.assoc, hX.lift_fst, hY.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, hX.lift_snd, hY.lift_snd, Category.id_comp]
  · refine hYY.baseChangeOver hY hq (i := iY) ?_ ?_ ?_
    · rw [Category.assoc, hY.lift_fst, hX.lift_fst_assoc, Category.assoc]
    · rw [Category.id_comp, Category.comp_id]
    · rw [Category.assoc, hY.lift_snd, hX.lift_snd, Category.id_comp]

/-- **A Cartesian edge of a base change is Cartesian in the total space** when a Cartesian edge
there has its image and its target. -/
theorem IsCartesianEdge.app_of_isPullback [Quasicategory S] [Quasicategory T] {X' : SSet.{u}}
    {t : X' ⟶ X} {p' : X' ⟶ T} (sq : IsPullback t p' p f) (hp : InnerFibration p) {a : X' _⦋1⦌}
    (ha : SSet.IsCartesianEdge p' a) {b : X _⦋1⦌} (hb : SSet.IsCartesianEdge p b)
    (hpb : p.app _ b = f.app _ (p'.app _ a)) (htb : X.δ 0 b = t.app _ (X'.δ 0 a)) :
    SSet.IsCartesianEdge p (t.app _ a) := by
  have := hp
  have : InnerFibration p' := Straightening.innerFibration_of_isPullback sq hp
  obtain ⟨c, hc, hcp⟩ := exists_app_of_isPullback sq b (p'.app _ a) hpb
  have hc' : SSet.IsCartesianEdge p' c := IsCartesianEdge.of_isPullback sq (hc.symm ▸ hb)
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex hc' a
    (app_ext_of_isPullback sq
      (((δ_naturality_apply t 0 a).trans ((δ_naturality_apply t 0 a).symm.trans
        htb.symm)).trans ((congrArg _ hc.symm).trans (δ_naturality_apply t 0 c).symm))
      ((δ_naturality_apply p' 0 a).trans
        ((congrArg _ hcp.symm).trans (δ_naturality_apply p' 0 c).symm)))
    (T.σ 0 (p'.app _ a)) ((δ_comp_σ_self_apply 0 _).trans hcp.symm)
    (δ_comp_σ_succ_apply 0 _)
  let θ : Edge (X'.δ 1 (X'.δ 2 σ)) (X'.δ 0 (X'.δ 2 σ)) := Edge.mk' _
  have hθp : p'.app _ θ.edge = T.σ 0 (T.δ 1 (p'.app _ a)) := by
    change p'.app _ (X'.δ 2 σ) = _
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _
  have hθ : SSet.IsCartesianEdge p' θ.edge :=
    IsCartesianEdge.first_of_triangle inferInstance σ (hσ₀.symm ▸ hc') (hσ₁.symm ▸ ha)
  have hi : InfinityCat.IsInvertibleEdge θ :=
    IsCartesianEdge.isInvertibleEdge_of_degenerate inferInstance θ hθ hθp
  have key := IsCartesianEdge.long_of_triangle hp (t.app _ σ)
    (by rw [← δ_naturality_apply, hσ₀, hc]; exact hb)
    (by rw [← δ_naturality_apply]
        exact isCartesianEdge_of_isInvertibleEdge hp (θ.map t) (hi.map t))
  rwa [← δ_naturality_apply, hσ₁] at key

end InfinityCat
