import Canon.Bridge.Proofs.InfinityCat.EssentiallySmallFull
import Canon.Lemmas.InfinityCat.CosieveNerve
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialTriples
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutArrows
import Canon.Lemmas.LanglandsSpectral.SL.AtlasAccessible
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GeneratorLocality

/-!
# Small local parts of arrows out of compact points

Let `τ : T ⟶ A` and `n : N ⟶ T` be such that `τ` and `n ≫ τ` are discrete left fibrations with
small fibres which take small filtered colimit cocones to colimits.  For a point `x` of `T` over a
compact object the arrows out of `x` with a point of `N` over their ends do the same, so left
fibrations are local along those over the generators; these form a small simplicial set.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.5.

## Main definitions

* `LanglandsSpectral.KeepsFilteredColimits`: small filtered colimit cocones go to colimits.

## Main results

* `LanglandsSpectral.keepsFilteredColimits_of_isPullback_outArrows`
* `LanglandsSpectral.small_obj_pullback_fullSubcomplex`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.ArrowRetraction SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {A T N E : SSet.{u}} {κ κ' : Cardinal.{w}}

/-- A left fibration `p : E ⟶ A` takes small `κ`-filtered colimits to colimits when it takes every
colimit cocone of `A` on a small `κ`-filtered diagram to a colimit of spaces. -/
def KeepsFilteredColimits (κ : Cardinal.{w}) (p : E ⟶ A) : Prop :=
  ∀ {K : SSet.{u}} [∀ d, Small.{w} (K.obj d)], SSet.IsCardinalFiltered.{w} κ K →
    ∀ {h : K ⊗ Δ[1] ⟶ A} {x : A _⦋0⦌}, InfinityCat.IsColimitCocone h x →
      HigherCat.IsWeakEquivalence (pullback.fst
        (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀)

/-- Colimits of more highly filtered diagrams are kept as well. -/
theorem KeepsFilteredColimits.of_le {p : E ⟶ A} (hp : KeepsFilteredColimits κ p) (h : κ ≤ κ') :
    KeepsFilteredColimits κ' p :=
  fun hK => hp ⟨hK.1, fun B q hB => hK.2 B q (hB.trans_le (Cardinal.lift_le.2 h))⟩

/-- **The arrows out of a compact point with a point of `N` over their ends keep filtered
colimits**: these arrows do, being corepresented by a compact object. -/
theorem keepsFilteredColimits_of_isPullback_outArrows [Quasicategory T] [Quasicategory A]
    (hκ : κ.IsRegular) {τ : T ⟶ A} (hτ : leftFibrations τ) {n : N ⟶ T}
    (hn : leftFibrations n) (hTg : KeepsFilteredColimits κ τ)
    (hNg : KeepsFilteredColimits κ (n ≫ τ)) {x : T _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} κ (τ.app _ x)) {α : E ⟶ arrowPairs (SSet.const x : Δ[0] ⟶ T)}
    {β : E ⟶ N} (sq : IsPullback α β (outArrows (SSet.const x : Δ[0] ⟶ T)).hom n) :
    KeepsFilteredColimits κ (β ≫ n ≫ τ) := fun {K} _ hK {h} {a} hh => by
  have : Quasicategory K := hK.1
  let O := outArrows (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T)
  have hO : leftFibrations O.hom := MarkedPair.leftFibrations_outArrows x
  have := hO.innerFibration
  have : Quasicategory O.left := quasicategory_of_innerFibration O.hom
  have : Quasicategory (arrowPairs (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T)) := this
  let v := (constPair (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T)).app _ (stdSimplex.obj₀Equiv.symm 0)
  have hinit : IsStronglyInitial v := by
    refine isStronglyInitial_of_leftAnodyne ?_
    convert leftAnodyne_constPair (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T) using 1
    exact SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  have hv : (O.hom ≫ τ).app _ v = τ.app _ x := congrArg (τ.app _) <|
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (constPair_hom (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T)) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)).trans (SSet.const_app_vertex _ _)
  exact isWeakEquivalence_start_of_isPullback (p₁ := O.hom ≫ τ) (p₂ := n ≫ τ) (p₃ := τ) sq rfl
    rfl rfl hO (hn.comp hτ) hτ hh.1
    (fun B _ s => hK.exists_homotopy_const hκ.aleph0_le B s)
    (isWeakEquivalence_start_of_isCardinalCompact hK hh (hO.comp hτ) hinit (by rwa [hv]))
    (hNg hK hh) (hTg hK hh)

/-- A discrete left fibration over a base with few simplices on prescribed vertices has few
simplices on prescribed vertices. -/
theorem hasSmallSimplices_of_discrete (hA : HasSmallSimplices.{w} A) {q : E ⟶ A}
    (hq : IsDiscreteLeftFibration q) : HasSmallSimplices.{w} E := by
  rintro ⟨⟨m⟩⟩ v
  have := hA (op ⦋m⦌) fun i => q.app _ (v i)
  refine small_of_injective (β := {σ : A.obj (op ⦋m⦌) //
      ∀ i, A.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op σ = q.app _ (v i)})
    (f := fun σ => ⟨q.app _ σ.1, fun i => by rw [← NatTrans.naturality_apply, σ.2 i]⟩)
    fun σ σ' h => Subtype.ext (hq.eq_of_app_eq (congrArg Subtype.val h)
      ((σ.2 0).trans (σ'.2 0).symm))

/-- A simplicial set with few simplices on prescribed vertices and few vertices is small. -/
theorem small_obj_of_hasSmallSimplices (hE : HasSmallSimplices.{w} E) [Small.{w} (E _⦋0⦌)]
    (d : SimplexCategoryᵒᵖ) : Small.{w} (E.obj d) := by
  have : ∀ v : Fin (d.unop.len + 1) → E _⦋0⦌, Small.{w} {σ : E.obj d //
      ∀ i, E.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ = v i} := fun v => hE d v
  exact small_of_injective (β := Σ v : Fin (d.unop.len + 1) → E _⦋0⦌, {σ : E.obj d //
      ∀ i, E.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ = v i})
    (f := fun σ => ⟨_, σ, fun _ => rfl⟩) fun σ σ' h => congrArg
      (fun z : Σ v : Fin (d.unop.len + 1) → E _⦋0⦌, {σ : E.obj d //
        ∀ i, E.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ = v i} => z.2.1) h

/-- **The small local part**: the arrows out of a point with a point of `N` over their ends which
lie over a small set of objects form a small simplicial set. -/
theorem small_obj_pullback_fullSubcomplex (hA : HasSmallSimplices.{w} A) {τ : T ⟶ A}
    (hτ : IsDiscreteLeftFibration τ) {n : N ⟶ T} (hn : IsDiscreteLeftFibration (n ≫ τ))
    (P : Set (A _⦋0⦌)) [Small.{w} P]
    (hNs : ∀ a ∈ P, Small.{w} {z : N _⦋0⦌ // (n ≫ τ).app _ z = a}) (x : T _⦋0⦌)
    {α : E ⟶ arrowPairs (SSet.const x : Δ[0] ⟶ T)} {β : E ⟶ N}
    (sq : IsPullback α β (outArrows (SSet.const x : Δ[0] ⟶ T)).hom n) {p : E ⟶ A}
    (hp : β ≫ n ≫ τ = p) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((pullback (InfinityCat.fullSubcomplex A P).ι p).obj d) := by
  have hT := hasSmallSimplices_of_discrete hA hτ
  have hN := hasSmallSimplices_of_discrete hA hn
  let O := arrowPairs (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T)
  have : ∀ m, Small.{w} ((Δ[1] : SSet.{u}).obj m) := fun m => by
    obtain ⟨⟨m⟩⟩ := m; exact Countable.toSmall _
  let o : O ⟶ (ihom Δ[1]).obj T := pullback.snd _ _
  have : Mono (SSet.const x : (Δ[0] : SSet.{u}) ⟶ T) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono o := pullback.snd_of_mono
  have ho : ∀ m, Function.Injective (o.app m) := fun m => (mono_iff_injective _).1 inferInstance
  have hO : HasSmallSimplices.{w} O := (hT.ihom Δ[1]).of_injective o ho
  -- a simplex of `E` is given by its two projections
  have hαβ : ∀ m (e e' : E.obj m), α.app m e = α.app m e' → β.app m e = β.app m e' → e = e' := by
    rintro ⟨⟨m⟩⟩ e e' h₁ h₂
    refine SSet.yonedaEquiv.symm.injective (sq.hom_ext ?_ ?_)
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]
  have hE : HasSmallSimplices.{w} E := fun m v => by
    have := hO m fun i => α.app _ (v i)
    have := hN m fun i => β.app _ (v i)
    exact small_of_injective (β := {σ : O.obj m //
        ∀ i, O.map (SimplexCategory.const ⦋0⦌ m.unop i).op σ = α.app _ (v i)} × {σ : N.obj m //
        ∀ i, N.map (SimplexCategory.const ⦋0⦌ m.unop i).op σ = β.app _ (v i)})
      (f := fun σ => (⟨α.app _ σ.1, fun i => by rw [← NatTrans.naturality_apply, σ.2 i]⟩,
        ⟨β.app _ σ.1, fun i => by rw [← NatTrans.naturality_apply, σ.2 i]⟩))
      fun σ σ' h => Subtype.ext (hαβ _ _ _ (congrArg (fun z => z.1.1) h)
        (congrArg (fun z => z.2.1) h))
  let j := pullback.snd (InfinityCat.fullSubcomplex A P).ι p
  have hj : ∀ m, Function.Injective (j.app m) := fun m => (mono_iff_injective _).1 inferInstance
  have hK := hE.of_injective j hj
  -- there are few vertices
  have : Small.{w} {z : N _⦋0⦌ // (n ≫ τ).app _ z ∈ P} := by
    have : ∀ a : P, Small.{w} {z : N _⦋0⦌ // (n ≫ τ).app _ z = a.1} := fun a => hNs a.1 a.2
    exact small_of_injective (β := Σ a : P, {z : N _⦋0⦌ // (n ≫ τ).app _ z = a.1})
      (f := fun z => ⟨⟨_, z.2⟩, z.1, rfl⟩) fun z z' h => Subtype.ext
        (congrArg (fun w : Σ a : P, {z : N _⦋0⦌ // (n ≫ τ).app _ z = a.1} => w.2.1) h)
  let V := fun z : N _⦋0⦌ => fun i : Fin 2 => if i = 0 then x else n.app _ z
  have : ∀ z, Small.{w} {σ : T _⦋1⦌ //
      ∀ i, T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op σ = V z i} := fun z => hT (op ⦋1⦌) (V z)
  let c : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let edge : O _⦋0⦌ → T _⦋1⦌ := fun f =>
    SSet.yonedaEquiv (c ≫ toHomotopy (SSet.const (o.app _ f)))
  have hedge : Function.Injective edge := fun f f' h => by
    have h' := congrArg (snd (Δ[0] : SSet.{u}) Δ[1] ≫ ·) (SSet.yonedaEquiv.injective h)
    have hc : snd (Δ[0] : SSet.{u}) Δ[1] ≫ c = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
    simp only [reassoc_of% hc] at h'
    refine ho _ ?_
    simpa only [SSet.const_app_vertex] using congrArg
      (fun g => g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (toHomotopy_injective h')
  have hsrc : ∀ f : O _⦋0⦌, vertexOf (edge f) 0 = x := fun f => by
    let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    rw [vertexOf_yonedaEquiv]
    refine Eq.trans (b := (SSet.const (o.app _ f) ≫ source T).app _ pt) ?_ ?_
    · rw [comp_source]
      exact congrArg (fun z => (toHomotopy (SSet.const (o.app _ f))).app _ (z, _))
        (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    · rw [NatTrans.comp_app_apply, SSet.const_app_vertex]
      exact (congrArg (fun g => g.app (op ⦋0⦌) f)
        (pullback.condition (f := (SSet.const x : Δ[0] ⟶ T)) (g := source T))).symm.trans
          (SSet.const_app_vertex _ _)
  have htgt : ∀ f : O _⦋0⦌, vertexOf (edge f) 1 =
      (outArrows (SSet.const x : Δ[0] ⟶ T)).hom.app _ f := fun f => by
    let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    rw [vertexOf_yonedaEquiv]
    refine Eq.trans (b := (SSet.const (o.app _ f) ≫ target T).app _ pt) ?_ ?_
    · rw [comp_target]
      exact congrArg (fun z => (toHomotopy (SSet.const (o.app _ f))).app _ (z, _))
        (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    · rw [NatTrans.comp_app_apply, SSet.const_app_vertex]
      rfl
  have : Small.{w} {e : E _⦋0⦌ // p.app _ e ∈ P} := by
    have hb : ∀ e, (outArrows (SSet.const x : Δ[0] ⟶ T)).hom.app _ (α.app (op ⦋0⦌) e) =
        n.app _ (β.app _ e) := fun e => congrArg (fun g => g.app (op ⦋0⦌) e) sq.w
    refine small_of_injective (β := Σ z : {z : N _⦋0⦌ // (n ≫ τ).app _ z ∈ P}, {σ : T _⦋1⦌ //
        ∀ i, T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op σ = V z.1 i})
      (f := fun e => ⟨⟨β.app _ e.1, by have := e.2; subst hp; exact this⟩,
        edge (α.app _ e.1), fun i => ?_⟩) fun e e' h => Subtype.ext ?_
    · fin_cases i
      · exact hsrc _
      · exact (htgt _).trans (hb _)
    · refine hαβ _ _ _ (hedge ?_) (congrArg (fun z : Σ z : {z : N _⦋0⦌ // (n ≫ τ).app _ z ∈ P},
        {σ : T _⦋1⦌ // ∀ i, T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op σ = V z.1 i} => z.1.1) h)
      exact congrArg (fun z : Σ z : {z : N _⦋0⦌ // (n ≫ τ).app _ z ∈ P}, {σ : T _⦋1⦌ //
        ∀ i, T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op σ = V z.1 i} => z.2.1) h
  have : Small.{w} ((pullback (InfinityCat.fullSubcomplex A P).ι p) _⦋0⦌) :=
    small_of_injective (β := {e : E _⦋0⦌ // p.app _ e ∈ P})
      (f := fun e => ⟨j.app _ e, by
        have h := congrArg (fun g => g.app (op ⦋0⦌) e)
          (pullback.condition (f := (InfinityCat.fullSubcomplex A P).ι) (g := p))
        exact (show _ = p.app _ (j.app _ e) from h) ▸
          (vertex_mem_fullSubcomplex_iff _).1 ((pullback.fst _ p).app _ e).2⟩)
      fun e e' h => hj _ (congrArg Subtype.val h)
  exact small_obj_of_hasSmallSimplices hK d

end LanglandsSpectral

end
