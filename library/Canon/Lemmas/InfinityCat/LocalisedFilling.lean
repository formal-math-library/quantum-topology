import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.LocallyCoCartesian
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.RestrictedCoCartesian
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# CoCartesian edges followed by initial edges of a fibre

Let `p : X ⟶ S` be an inner fibration, `P` a set of objects of `X` and `c` a coCartesian edge
followed by an edge `g` in the fibre over its target which is initial among the edges from its
source to objects in `P`.  Then a composite of the two, between objects in `P`, fills the horns
over its image for the restriction of `p` to `P`.  The proof reads this over the triangle
`0 → 1 → 2` whose last edge is collapsed, where both edges are coCartesian for the objects that
lie in `P` at the vertex `2`, so that their composite is coCartesian.

See more: Lurie, *Higher topos theory*, Proposition 2.4.1.7.

## Main results

* `InfinityCat.fillsHornsOverEdge_fullSubcomplex_ι_comp`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

open SSet.stdSimplex (asOrderHom)

variable {X S : SSet.{u}} {p : X ⟶ S} {P : Set (X _⦋0⦌)}

/-- A composite of a coCartesian edge and a fibrewise initial edge, between objects in `P`, fills
the horns over its image relative to `P`. -/
theorem fillsHornsOverEdge_fullSubcomplex_ι_comp (hp : InnerFibration p) (t : X _⦋2⦌)
    (e : (fullSubcomplex X P : SSet.{u}) _⦋1⦌) (he : X.δ 1 t = e.1) (f : S _⦋1⦌)
    (ht : p.app _ t = S.σ 1 f) (hc : IsCoCartesianEdge p (X.δ 2 t))
    (hg : ∀ (n : ℕ) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X), σ₀ ≫ p = SSet.const (S.δ 0 f) →
      σ₀.app _ (hornInitialEdge n) = X.δ 0 t →
      (∀ v : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌, v.1 ≠ stdSimplex.obj₀Equiv.symm 0 →
        σ₀.app _ v ∈ P) →
      ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = SSet.const (S.δ 0 f)) :
    FillsHornsOverEdge ((fullSubcomplex X P).ι ≫ p) e := by
  have : Quasicategory (Δ[2] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex 2
  let a : Δ[2] ⟶ S := SSet.yonedaEquiv.symm (S.σ 1 f)
  have ha : a = stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm f := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let t' : Δ[2] ⟶ pullback p a := pullback.lift (SSet.yonedaEquiv.symm t) (𝟙 _)
    (by rw [yonedaEquiv_symm_comp, ht, Category.id_comp])
  let Q : Set ((pullback p a) _⦋0⦌) := {v | (pullback.snd p a).app _ v =
    stdSimplex.obj₀Equiv.symm 2 → (pullback.fst p a).app _ v ∈ P}
  let j := (fullSubcomplex (pullback p a) Q).ι
  have hinner : InnerFibration (j ≫ pullback.snd p a) :=
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι Q).mem
      (Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback p a) hp).mem⟩
  have hmemE : ∀ y : (Δ[2] : SSet.{u}) _⦋0⦌, t'.app _ y ∈ Q := fun y (hy : _ = _) => by
    have hs : t' ≫ pullback.snd p a = 𝟙 _ := pullback.lift_snd _ _ _
    have hs' : (pullback.snd p a).app _ (t'.app _ y) = y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) y
    have hy' : y = stdSimplex.obj₀Equiv.symm 2 := hs'.symm.trans hy
    have hf : t' ≫ pullback.fst p a = SSet.yonedaEquiv.symm t := pullback.lift_fst _ _ _
    rw [show (pullback.fst p a).app _ (t'.app _ y) = (SSet.yonedaEquiv.symm t).app _ y from
      ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) y, hy']
    have hm : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (X.δ 1 t) ∈ P :=
      he ▸ e.2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    change X.map _ (X.map (SimplexCategory.δ 1).op t) ∈ P at hm
    rw [← Functor.map_comp_apply, ← op_comp] at hm
    exact hm
  let T : Δ[2] ⟶ (fullSubcomplex (pullback p a) Q : SSet.{u}) :=
    Subcomplex.lift t' (range_le_fullSubcomplex t' hmemE)
  let tt := SSet.yonedaEquiv T
  have hδ : ∀ k : Fin 3, (fullSubcomplex (pullback p a) Q : SSet.{u}).δ k tt =
      SSet.yonedaEquiv (stdSimplex.δ k ≫ T) := fun k => (stdSimplex.yonedaEquiv_δ_comp T k).symm
  have hfst : ∀ k : Fin 3,
      (pullback.fst p a).app _ ((fullSubcomplex (pullback p a) Q : SSet.{u}).δ k tt).1 = X.δ k t :=
    fun k => by
      rw [hδ, show ((SSet.yonedaEquiv (stdSimplex.δ k ≫ T)).1 : (pullback p a) _⦋1⦌) =
        SSet.yonedaEquiv (stdSimplex.δ k ≫ t') from rfl, ← SSet.yonedaEquiv_comp, Category.assoc,
        pullback.lift_fst, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have hsnd : ∀ k : Fin 3,
      (pullback.snd p a).app _ ((fullSubcomplex (pullback p a) Q : SSet.{u}).δ k tt).1 =
        SSet.yonedaEquiv (stdSimplex.δ k) := fun k => by
      rw [hδ, show ((SSet.yonedaEquiv (stdSimplex.δ k ≫ T)).1 : (pullback p a) _⦋1⦌) =
        SSet.yonedaEquiv (stdSimplex.δ k ≫ t') from rfl, ← SSet.yonedaEquiv_comp, Category.assoc,
        pullback.lift_snd, Category.comp_id]
  have hc' : IsCoCartesianEdge (j ≫ pullback.snd p a)
      ((fullSubcomplex (pullback p a) Q : SSet.{u}).δ 2 tt) :=
    isCoCartesianEdge_fullSubcomplex_ι_comp _ Q _
      (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback p a) ((hfst 2).symm ▸ hc))
  have hg' : IsCoCartesianEdge (j ≫ pullback.snd p a)
      ((fullSubcomplex (pullback p a) Q : SSet.{u}).δ 0 tt) := by
    intro n σ₀ τ hσ₀ hd
    have hτe : τ.app _ (hornInitialEdge.{u} n).1 = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3)) := by
      rw [← hsnd 0, ← hd]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (hornInitialEdge n)).symm
    let φ := SSet.yonedaEquiv τ
    have hv1 : asOrderHom φ 1 = 2 := by
      have h := congrArg (fun z => asOrderHom z 1) hτe
      rw [← SSet.yonedaEquiv.symm_apply_apply τ] at h
      exact h
    have htail : ∀ k : Fin (n + 3), k ≠ 0 → asOrderHom φ k = 2 := fun k hk =>
      le_antisymm (Fin.le_last _) (hv1 ▸ (asOrderHom φ).monotone (Fin.one_le_of_ne_zero hk))
    have hv0 : asOrderHom φ 0 = 1 := by
      have h := congrArg (fun z => asOrderHom z 0) hτe
      rw [← SSet.yonedaEquiv.symm_apply_apply τ] at h
      exact h
    have hτ : τ ≫ a = SSet.const (S.δ 0 f) := by
      have h₁ : τ ≫ stdSimplex.σ 1 = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        apply SSet.yonedaEquiv.injective
        refine asOrderHom_injective fun k => ?_
        change (1 : Fin 2).predAbove (asOrderHom φ k) = 1
        by_cases hk : k = 0
        · rw [hk, hv0]; rfl
        · rw [htail k hk]; rfl
      rw [ha, ← Category.assoc, h₁, const_comp]
      refine congrArg SSet.const ?_
      change S.map _ f = S.map _ f
      refine congrArg (fun φ => S.map φ f) (congrArg Quiver.Hom.op ?_)
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl))
    obtain ⟨σ, hσ, hσp⟩ := hg n (σ₀ ≫ j ≫ pullback.fst p a)
      (by rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hσ₀, hτ, comp_const])
      ((congrArg (fun z => (pullback.fst p a).app _ z.1) hd).trans (hfst 0))
      fun v hv => by
        refine (vertex_mem_fullSubcomplex_iff _).1 (σ₀.app _ v).2 ?_
        change _ = stdSimplex.obj₀Equiv.symm 2
        rw [show (pullback.snd p a).app _ (σ₀.app _ v).1 = τ.app _ v.1 from
          ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) v]
        refine asOrderHom_injective fun l => ?_
        rw [← SSet.yonedaEquiv.symm_apply_apply τ]
        obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
        refine htail _ fun h0 => hv (asOrderHom_injective fun l => ?_)
        obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact h0
    have hlift : Λ[n + 2, 0].ι ≫ pullback.lift σ τ (hσp.trans hτ.symm) = σ₀ ≫ j := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hσ, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, hσ₀]
    refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex (pullback.lift σ τ (hσp.trans hτ.symm))
      fun v => ?_), ?_, by rw [← Category.assoc, Subcomplex.lift_ι, pullback.lift_snd]⟩
    · rw [show (pullback.lift σ τ (hσp.trans hτ.symm)).app _ v =
        (σ₀.app _ ⟨v, by rw [horn_obj_zero]; trivial⟩).1 from
        ConcreteCategory.congr_hom (NatTrans.congr_app hlift _) ⟨v, _⟩]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ₀.app _ _).2
    · rw [← cancel_mono j, Category.assoc, Subcomplex.lift_ι, hlift]
  have hlong := IsCoCartesianEdge.long_of_triangle hinner tt hc' hg'
  intro n σ₀ hσ₀ hd
  let τ : Δ[n + 2] ⟶ Δ[2] := SSet.stdSimplex.map (collapseFirst n) ≫ stdSimplex.δ 1
  have hpf : ((fullSubcomplex X P).ι ≫ p).app _ e = f := by
    change p.app _ e.1 = f
    rw [← he]
    refine (δ_naturality_apply p 1 t).trans ?_
    rw [ht]
    exact δ_comp_σ_self_apply (i := 1) f
  have hτ : τ ≫ a = SSet.stdSimplex.map (collapseFirst n) ≫
      SSet.yonedaEquiv.symm (((fullSubcomplex X P).ι ≫ p).app _ e) := by
    rw [hpf, Category.assoc, δ_comp_yonedaEquiv_symm]
    exact congrArg (fun z => SSet.stdSimplex.map (collapseFirst n) ≫ SSet.yonedaEquiv.symm z)
      (δ_comp_σ_self_apply (i := 1) f)
  have w : (σ₀ ≫ (fullSubcomplex X P).ι) ≫ p = (Λ[n + 2, 0].ι ≫ τ) ≫ a := by
    rw [Category.assoc, hσ₀, Category.assoc, hτ]
  let σ₁ : (Λ[n + 2, 0] : SSet.{u}) ⟶ (fullSubcomplex (pullback p a) Q : SSet.{u}) :=
    Subcomplex.lift (pullback.lift _ _ w) (range_le_fullSubcomplex _ fun v _ => by
      rw [show (pullback.fst p a).app _ ((pullback.lift _ _ w).app _ v) = (σ₀.app _ v).1 from
        ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ w) _) v]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ₀.app _ v).2)
  obtain ⟨σ, hσ, hσp⟩ := hlong n σ₁ τ
    (by rw [← Category.assoc, Subcomplex.lift_ι, pullback.lift_snd]) (by
      refine Subtype.ext (app_ext_of_isPullback (IsPullback.of_hasPullback p a) ?_ ?_)
      · rw [hfst 1, he, ← hd]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ w) _) _
      · rw [hsnd 1]
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ w) _)
          (hornInitialEdge n)).trans ?_
        exact CoCartesianCancel.edge_ext rfl rfl)
  have hσ' : Λ[n + 2, 0].ι ≫ σ ≫ j ≫ pullback.fst p a = σ₀ ≫ (fullSubcomplex X P).ι := by
    rw [reassoc_of% hσ, ← Category.assoc, Subcomplex.lift_ι, pullback.lift_fst]
  refine ⟨Subcomplex.lift (σ ≫ j ≫ pullback.fst p a) (range_le_fullSubcomplex _ fun v => ?_),
    ?_, ?_⟩
  · rw [show (σ ≫ j ≫ pullback.fst p a).app _ v =
      (σ₀.app _ ⟨v, by rw [horn_obj_zero]; trivial⟩).1 from
      ConcreteCategory.congr_hom (NatTrans.congr_app hσ' _) ⟨v, _⟩]
    exact (vertex_mem_fullSubcomplex_iff _).1 (σ₀.app _ _).2
  · rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι, hσ']
  · rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, Category.assoc, pullback.condition,
      reassoc_of% hσp, hτ]

end InfinityCat
