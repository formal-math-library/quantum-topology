import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.FoundationalLemmas.UnderlyingRetraction
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory
import Canon.Lemmas.InfinityCat.LocalizationEnlarge
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Tensor weak equivalences in the underlying category

For a map `p : O ⟶ N(Fin∗)` with fibre `C` over `⟨1⟩` and a class `W` of edges of `C`, the class
`W^⊗` restricts on `C` to edges that every map inverting `W` inverts, and contains `W`. So a map out
of `C` is a localization at `W` exactly when it is one at the restriction of `W^⊗`.

## Main results

* `isLocalizationAt_of_inverts`: change of the class of a localization.
* `isTensorWeakEquivalence_underlyingι`: `W` is contained in `W^⊗`.
* `isInvertibleEdge_of_isTensorWeakEquivalence_underlyingι`: on the fibre, a map that inverts `W`
  inverts `W^⊗`.
* `isLocalizationAt_underlying`: a localization of the fibre at the restriction of `W^⊗` is one at
  `W`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SSet

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

/-- A localization at `T` is one at `S`, if it inverts `S` and every map that inverts `S` inverts
`T`. -/
theorem isLocalizationAt_of_inverts {A B : SSet.{u}} {S T : A _⦋1⦌ → Prop} {i : A ⟶ B}
    (hi : IsLocalizationAt T i) (hS : ∀ e, S e → B.IsInvertibleEdge (i.app _ e))
    (h : ∀ E : SSet.{u}, E.Quasicategory → ∀ g : A ⟶ E,
      (∀ e, S e → E.IsInvertibleEdge (g.app _ e)) → ∀ e, T e → E.IsInvertibleEdge (g.app _ e)) :
    IsLocalizationAt S i := by
  refine ⟨hS, fun E hE => ?_⟩
  obtain ⟨hfull, hfaith, hess⟩ := hi.2 E hE
  have hU := InfinityCat.isLocalizationAt_of_le hi (T := fun e => S e ∨ T e) (fun _ => Or.inr)
    (fun e he => he.elim (hS e) (hi.1 e))
  exact ⟨hfull, hfaith, fun G => ⟨fun hG e he => ((hU.2 E hE).2.2 G).1 hG e (Or.inl he),
    fun hG => (hess G).2 (h E hE _ hG)⟩⟩

/-- In a triangle of a quasicategory, the long side is invertible when the short sides are, and
the first side is when the other two are. -/
theorem isInvertibleEdge_of_triangle {E : SSet.{u}} [Quasicategory E] (τ : E _⦋2⦌)
    (h₀ : E.IsInvertibleEdge (E.δ 0 τ)) :
    E.IsInvertibleEdge (E.δ 2 τ) ↔ E.IsInvertibleEdge (E.δ 1 τ) := by
  let a : Edge (E.δ 1 (E.δ 2 τ)) (E.δ 0 (E.δ 2 τ)) := Edge.mk' _
  let b : Edge (E.δ 0 (E.δ 2 τ)) (E.δ 0 (E.δ 0 τ)) := Edge.mk (E.δ 0 τ)
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) τ).symm rfl
  let l : Edge (E.δ 1 (E.δ 2 τ)) (E.δ 0 (E.δ 0 τ)) := Edge.mk (E.δ 1 τ)
    (δ_comp_δ_self_apply (i := (1 : Fin 2)) τ) (δ_comp_δ_self_apply (i := (0 : Fin 2)) τ).symm
  have h := Truncated.HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := a) (e₁₂ := b) (e₀₂ := l) τ rfl rfl rfl).toTruncated
  have hb := (SSet.isInvertibleEdge_iff_isIso_homMk b).1 h₀
  refine (SSet.isInvertibleEdge_iff_isIso_homMk a).trans (Iff.trans ?_
    (SSet.isInvertibleEdge_iff_isIso_homMk l).symm)
  rw [← h]
  exact ⟨fun _ => inferInstance,
    fun _ => IsIso.of_isIso_comp_right _ (Truncated.HomotopyCategory.homMk b.toTruncated)⟩

variable {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})

/-- The inclusion of the fibre over `⟨1⟩` is a monomorphism. -/
theorem mono_underlyingι : Mono (underlyingι p) := ⟨fun _ _ h => underlying_hom_ext h⟩

attribute [local instance] mono_underlyingι

/-- A simplex of `O` all of whose image is degenerate at `⟨1⟩` comes from the fibre. -/
theorem exists_underlyingι_app_eq {n : ℕ} (s : O _⦋n⦌)
    (hs : p.app _ s = finPointedNerve.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (finStarVertex 1)) :
    ∃ t, (underlyingι p).app _ t = s := by
  let l : Δ[n] ⟶ underlyingCategory p := pullback.lift (SSet.yonedaEquiv.symm s)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hs, SSet.yonedaEquiv_comp]
      exact congrArg (fun f => finPointedNerve.map f (finStarVertex 1)) (Subsingleton.elim _ _))
  refine ⟨SSet.yonedaEquiv l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The image in `N(Fin∗)` of a simplex of the fibre is degenerate at `⟨1⟩`. -/
theorem app_underlyingι {n : ℕ} (t : (underlyingCategory p) _⦋n⦌) :
    p.app _ ((underlyingι p).app _ t) =
      finPointedNerve.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (finStarVertex 1) :=
  congrArg (fun φ : underlyingCategory p ⟶ finPointedNerve => φ.app _ t)
    (pullback.condition (f := p) (g := SSet.const (X := Δ[0]) (finStarVertex.{u} 1)))

/-- The projection `ρ¹ : ⟨1⟩ ⟶ ⟨1⟩` is the identity. -/
theorem proj_one_zero : FinPointed.proj 1 0 = 𝟙 (FinPointed.of 1) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
  rcases x with _ | i
  · rfl
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    rfl

/-- The identity edge of `⟨1⟩` is the degenerate edge. -/
theorem finStarEdge_id_one :
    finStarEdge.{u} (𝟙 (FinPointed.of 1)) =
      finPointedNerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (finStarVertex 1) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- The two notions of coCartesian edge agree. -/
theorem isCocartesianEdge_iff {X S : SSet.{u}} (q : X ⟶ S) (e : X _⦋1⦌) :
    IsCocartesianEdge q e ↔ InfinityCat.IsCoCartesianEdge q e := by
  constructor
  · intro h n σ₀ τ hτ hσ₀
    obtain ⟨⟨l⟩⟩ := h n σ₀ τ hσ₀ ⟨hτ⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  · intro h n σ τ hσ sq
    obtain ⟨l, h₁, h₂⟩ := h n σ τ sq.w hσ
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩

variable {p} [Quasicategory finPointedNerve.{u}]

/-- The edges of `W` lie in `W^⊗`. -/
theorem isTensorWeakEquivalence_underlyingι (hp : innerFibrations p)
    {W : (underlyingCategory p) _⦋1⦌ → Prop} {w : (underlyingCategory p) _⦋1⦌} (hw : W w) :
    IsTensorWeakEquivalence p W ((underlyingι p).app _ w) := by
  set e := (underlyingι p).app _ w
  have hd : ∀ x : (underlyingCategory p) _⦋0⦌,
      IsCocartesianEdge p (O.σ 0 ((underlyingι p).app _ x)) ∧
        p.app _ (O.σ 0 ((underlyingι p).app _ x)) = finStarEdge (FinPointed.proj 1 0) := by
    refine fun x => ⟨(isCocartesianEdge_iff p _).2
      (InfinityCat.isCoCartesianEdge_σ ⟨hp⟩ _), ?_⟩
    rw [proj_one_zero, finStarEdge_id_one, ← σ_naturality_apply (underlyingι p) 0 x]
    exact app_underlyingι p _
  refine ⟨1, ?_, fun i => ?_⟩
  · rw [finStarEdge_id_one]
    exact app_underlyingι p w
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨h₁, h₁'⟩ := hd ((underlyingCategory p).δ 1 w)
    obtain ⟨h₂, h₂'⟩ := hd ((underlyingCategory p).δ 0 w)
    rw [δ_naturality_apply (underlyingι p) 1 w] at h₁ h₁'
    rw [δ_naturality_apply (underlyingι p) 0 w] at h₂ h₂'
    exact ⟨_, _, w, O.σ 1 e, O.σ 0 e, h₁, h₂, h₁', h₂', hw,
      δ_comp_σ_succ_apply 1 e, δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e,
      δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) e,
      δ_comp_σ_self_apply 0 e,
      (δ_comp_σ_self_apply 1 e).trans (δ_comp_σ_succ_apply 0 e).symm⟩

omit [Quasicategory finPointedNerve.{u}] in
/-- A coCartesian edge of the fibre over `⟨1⟩` is invertible in the fibre. -/
theorem isInvertibleEdge_of_isCocartesianEdge_underlyingι (hp : innerFibrations p)
    [Quasicategory (underlyingCategory p)] {c : (underlyingCategory p) _⦋1⦌}
    (hc : IsCocartesianEdge p ((underlyingι p).app _ c)) :
    (underlyingCategory p).IsInvertibleEdge c := by
  have hpb : IsPullback (underlyingι p) (pullback.snd _ _) p
      (SSet.const (X := Δ[0]) (finStarVertex.{u} 1)) := IsPullback.of_hasPullback _ _
  have : InfinityCat.IsCoCartesianEdge (pullback.snd p
      (SSet.const (X := Δ[0]) (finStarVertex.{u} 1))) c := by
    intro n σ₀ τ h h₀
    obtain ⟨σ, h₁, h₂⟩ := (isCocartesianEdge_iff p _).1 hc n (σ₀ ≫ underlyingι p)
      (τ ≫ SSet.const (finStarVertex.{u} 1))
      (by rw [Category.assoc, hpb.w, ← Category.assoc, h, Category.assoc])
      (by rw [NatTrans.comp_app, types_comp_apply, h₀])
    refine ⟨hpb.lift σ τ h₂, hpb.hom_ext ?_ ?_, hpb.lift_snd _ _ _⟩
    · rw [Category.assoc, hpb.lift_fst, h₁]
    · rw [Category.assoc, hpb.lift_snd]
      exact h.symm
  have : Quasicategory (Δ[0] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex 0
  refine InfinityCat.IsCoCartesianEdge.isInvertibleEdge_of_base ?_ (Edge.mk' c) ‹_› ?_
  · exact ⟨MorphismProperty.of_isPullback hpb hp⟩
  · rw [show (pullback.snd p (SSet.const (X := Δ[0]) (finStarVertex.{u} 1))).app _
        (Edge.mk' c).edge = (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0) from
        stdSimplex.objEquiv.injective (Subsingleton.elim _ _)]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

omit [Quasicategory finPointedNerve.{u}] in
/-- A map out of the fibre that inverts `W` inverts every edge of the fibre in `W^⊗`. -/
theorem isInvertibleEdge_of_isTensorWeakEquivalence_underlyingι (hp : innerFibrations p)
    [Quasicategory (underlyingCategory p)] {W : (underlyingCategory p) _⦋1⦌ → Prop}
    {E : SSet.{u}} [Quasicategory E] (g : underlyingCategory p ⟶ E)
    (hg : ∀ w, W w → E.IsInvertibleEdge (g.app _ w)) {e : (underlyingCategory p) _⦋1⦌}
    (he : IsTensorWeakEquivalence p W ((underlyingι p).app _ e)) :
    E.IsInvertibleEdge (g.app _ e) := by
  obtain ⟨n, hn, hall⟩ := he
  rw [app_underlyingι] at hn
  obtain rfl : 1 = n := congrArg (fun z : finPointedNerve.{u} _⦋1⦌ => (z.down.obj 0 : ℕ)) hn
  obtain ⟨c, c', w, σ, σ', hc, hc', hcp, hcp', hw, h₂, h₀, h₂', h₀', h₁⟩ := hall 0
  rw [proj_one_zero, finStarEdge_id_one] at hcp hcp'
  obtain ⟨d, rfl⟩ := exists_underlyingι_app_eq p c hcp
  obtain ⟨d', rfl⟩ := exists_underlyingι_app_eq p c' hcp'
  have hdeg : ∀ (τ : finPointedNerve.{u} _⦋2⦌),
      finPointedNerve.δ 2 τ =
        finPointedNerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (finStarVertex 1) →
      finPointedNerve.δ 0 τ =
        finPointedNerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (finStarVertex 1) →
      τ = finPointedNerve.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op (finStarVertex 1) := by
    intro τ e₂ e₀
    have a := congrArg (fun z : finPointedNerve.{u} _⦋1⦌ => z.down) e₂
    have b := congrArg (fun z : finPointedNerve.{u} _⦋1⦌ => z.down) e₀
    refine ULift.ext _ _ (ComposableArrows.ext₂ (congrArg (fun F => F.obj 0) a)
      (congrArg (fun F => F.obj 1) a) (congrArg (fun F => F.obj 1) b) ?_ ?_)
    · exact Functor.congr_hom a (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    · exact Functor.congr_hom b (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  obtain ⟨s, rfl⟩ := exists_underlyingι_app_eq p σ (hdeg _
    (by rw [← δ_naturality_apply, h₂, app_underlyingι])
    (by rw [← δ_naturality_apply, h₀, app_underlyingι]))
  obtain ⟨s', rfl⟩ := exists_underlyingι_app_eq p σ' (hdeg _
    (by rw [← δ_naturality_apply, h₂', app_underlyingι])
    (by rw [← δ_naturality_apply, h₀', app_underlyingι]))
  rw [← δ_naturality_apply] at h₂ h₀ h₂' h₀'
  rw [← δ_naturality_apply, ← δ_naturality_apply] at h₁
  have hι : Function.Injective ((underlyingι p).app (op ⦋1⦌)) :=
    fun _ _ => underlyingι_app_injective
  have e₁ := hι h₁
  have hd := isInvertibleEdge_of_isCocartesianEdge_underlyingι hp hc
  have hd' := isInvertibleEdge_of_isCocartesianEdge_underlyingι hp hc'
  rw [← hι h₂]
  rw [← hι h₀] at hd'
  rw [← hι h₂'] at hd
  replace hw := hg w hw
  rw [← hι h₀'] at hw
  have hg' : ∀ (τ : (underlyingCategory p) _⦋2⦌) (j : Fin 3),
      g.app _ ((underlyingCategory p).δ j τ) = E.δ j (g.app _ τ) :=
    fun τ j => δ_naturality_apply g j τ
  replace hd := InfinityCat.LocalizationExistence.isInvertibleEdge_app g hd
  replace hd' := InfinityCat.LocalizationExistence.isInvertibleEdge_app g hd'
  rw [hg'] at hd hd' hw ⊢
  have e₁' : E.δ 1 (g.app _ s) = E.δ 1 (g.app _ s') := by rw [← hg', ← hg', e₁]
  exact (isInvertibleEdge_of_triangle _ hd').2 (e₁' ▸ (isInvertibleEdge_of_triangle _ hw).1 hd)

/-- A localization of the fibre at the edges of `W^⊗` is a localization at `W`. -/
theorem isLocalizationAt_underlying (hp : innerFibrations p)
    [Quasicategory (underlyingCategory p)] {W : (underlyingCategory p) _⦋1⦌ → Prop}
    {B : SSet.{u}} {i : underlyingCategory p ⟶ B}
    (hi : IsLocalizationAt (fun e => IsTensorWeakEquivalence p W ((underlyingι p).app _ e)) i) :
    IsLocalizationAt W i :=
  isLocalizationAt_of_inverts hi
    (fun _ he => hi.1 _ (isTensorWeakEquivalence_underlyingι hp he))
    fun _ _ g hg _ he => isInvertibleEdge_of_isTensorWeakEquivalence_underlyingι hp g hg he

end FoundationalLemmas.LocalizationFibre
