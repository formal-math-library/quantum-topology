import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# The functor associated to an edge is unique

For a coCartesian fibration over an arbitrary simplicial set, two coCartesian transformations over
an edge with the same start have naturally equivalent ends in the fibre over the target of the
edge.  Hence the functor associated to an edge is unique, and a transformation that starts at a
map `β` into the fibre over the source ends at `β` followed by any associated functor.

The two transformations are the two ends of a homotopy, which transport relative to
`K ⊗ ∂Δ[1] ⟶ K ⊗ Δ[1]` extends over the edge; its last face is the wanted natural equivalence.

## Main results

* `InfinityCat.Straightening.isInvertibleEdge_fibre`
* `InfinityCat.Straightening.areNaturallyEquivalent_of_transformations`
* `InfinityCat.Straightening.natEquiv_comp_of_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Straightening

variable {X S K : SSet.{u}} {p : X ⟶ S}

/-- An edge of a fibre that is coCartesian in the total space is invertible in the fibre. -/
theorem isInvertibleEdge_fibre (hp : IsCoCartesianFibration p) {s : S _⦋0⦌}
    (e : (fibre p s : SSet.{u}) _⦋1⦌) (he : IsCoCartesianEdge p e.1) :
    IsInvertibleEdge (Edge.mk' e) := by
  have := hp.1
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk' e) he
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- A map of `K ⊗ ∂Δ[1] ⊗ Δ[1]` from its restrictions to the two ends. -/
def endsMap {T : SSet.{u}} (G G' : K ⊗ Δ[1] ⟶ T) :
    (K ⊗ (∂Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ T where
  app Δ := ↾fun z => if stdSimplex.asOrderHom z.1.2.1 0 = 0
    then G.app Δ ((z.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)
    else G'.app Δ ((z.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)
  naturality Δ Δ' f := ConcreteCategory.hom_ext _ _ fun ⟨⟨x, ⟨b, hb⟩⟩, c⟩ => by
    have hconst : ∀ i, stdSimplex.asOrderHom b i = stdSimplex.asOrderHom b 0 := by
      intro i
      have h0 : stdSimplex.asOrderHom b 0 ≤ stdSimplex.asOrderHom b i :=
        (stdSimplex.asOrderHom b).monotone (Fin.zero_le i)
      by_contra h
      refine hb fun y => ?_
      obtain ⟨h₁, h₂⟩ : stdSimplex.asOrderHom b 0 = 0 ∧ stdSimplex.asOrderHom b i = 1 := by
        have h' := lt_of_le_of_ne h0 (Ne.symm h)
        constructor <;> (apply Fin.ext; simp only [Fin.lt_def] at h'; simp; omega)
      fin_cases y
      exacts [⟨0, h₁⟩, ⟨i, h₂⟩]
    have h0 : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f b) 0 = stdSimplex.asOrderHom b 0 :=
      hconst _
    let z : (K ⊗ Δ[1] : SSet.{u}).obj Δ := (x, c)
    show (if stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f b) 0 = 0
        then G.app Δ' ((K ⊗ Δ[1] : SSet.{u}).map f z)
        else G'.app Δ' ((K ⊗ Δ[1] : SSet.{u}).map f z)) =
      T.map f (if stdSimplex.asOrderHom b 0 = 0 then G.app Δ z else G'.app Δ z)
    rw [h0]
    split
    · exact NatTrans.naturality_apply G f z
    · exact NatTrans.naturality_apply G' f z

/-- A constant simplex of `Δ[1]` lies in its boundary. -/
theorem const_mem_boundary_one (c : Fin 2) {Δ : SimplexCategoryᵒᵖ} (x : K.obj Δ) :
    (SSet.const (stdSimplex.obj₀Equiv.symm c) : K ⟶ Δ[1]).app Δ x ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (if c = 0 then 1 else 0)
  replace ha : c = if c = 0 then 1 else 0 := ha
  fin_cases c <;> simp at ha

/-- **Uniqueness of transport.**  CoCartesian transformations over an edge with the same start
have naturally equivalent ends. -/
theorem areNaturallyEquivalent_of_transformations (hp : IsCoCartesianFibration p) {f : S _⦋1⦌}
    {t : S _⦋0⦌} (ht : S.δ 0 f = t) {G G' : K ⊗ Δ[1] ⟶ X}
    (hG : IsCoCartesianTransformation p f G) (hG' : IsCoCartesianTransformation p f G')
    (h₀ : ι₀ ≫ G = ι₀ ≫ G') {F F' : K ⟶ (fibre p t : SSet.{u})}
    (hF : ι₁ ≫ G = F ≫ (fibre p t).ι) (hF' : ι₁ ≫ G' = F' ≫ (fibre p t).ι) :
    AreNaturallyEquivalent F F' := by
  let i : K ⊗ (∂Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] := K ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have : ∀ Δ, Mono (i.app Δ) := fun Δ => (mono_iff_injective _).2 fun x y h =>
    by
      obtain ⟨x₁, x₂⟩ := x
      obtain ⟨y₁, y₂⟩ := y
      change ((x₁, x₂.1) : K.obj Δ × _) = (y₁, y₂.1) at h
      exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :))
  have : Mono i := NatTrans.mono_of_mono_app i
  have hglue : ∀ (Δ) (z : ((K ⊗ (∂Δ[1] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).obj Δ),
      (endsMap G G').app Δ z = if stdSimplex.asOrderHom z.1.2.1 0 = 0
        then G.app Δ ((z.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)
        else G'.app Δ ((z.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ) := fun _ _ => rfl
  obtain ⟨L, hLp, hLA, hL₀, hLc⟩ := hp.exists_coCartesian_homotopy_of_mono i
    (fst _ _ ≫ ι₀ ≫ G) (snd _ _ ≫ SSet.yonedaEquiv.symm f) (endsMap G G')
    (by
      rw [Category.assoc, Category.assoc, hG.1, ← Category.assoc (ι₀ : K ⟶ _), ι₀_snd,
        ← Category.assoc, ι₀_snd]
      rfl)
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => by
      show p.app Δ ((endsMap G G').app Δ z) = _
      rw [hglue]
      split
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hG.1 Δ)
          ((z.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hG'.1 Δ)
          ((z.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)))
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => by
      show (endsMap G G').app Δ ((ι₀ : K ⊗ (∂Δ[1] : SSet.{u}) ⟶ _).app Δ z) =
        (ι₀ ≫ G).app Δ z.1
      rw [hglue]
      split
      · rfl
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ Δ) z.1).symm))
    (fun k => by
      show IsCoCartesianEdge p ((endsMap G G').app _ _)
      rw [hglue]
      split
      · exact hG.2 k.1
      · exact hG'.2 k.1)
  have hE : (ι₁ ≫ L) ≫ p = SSet.const t := by
    rw [Category.assoc, hLp, ← Category.assoc, ι₁_snd, const_comp, yonedaEquiv_symm_app_one, ht]
  refine ⟨Subcomplex.lift (ι₁ ≫ L) (range_le_fibre p t _ hE), ?_, ?_,
    fun k => isInvertibleEdge_fibre hp _ ?_⟩
  · refine (cancel_mono (fibre p t).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, ← hF]
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hLA Δ)
      ((((x, ⟨_, const_mem_boundary_one 0 x⟩) : (K ⊗ (∂Δ[1] : SSet.{u})).obj Δ), _) :
        ((K ⊗ (∂Δ[1] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).obj Δ)).trans ((hglue Δ _).trans ?_)
    exact if_pos rfl
  · refine (cancel_mono (fibre p t).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, ← hF']
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hLA Δ)
      ((((x, ⟨_, const_mem_boundary_one 1 x⟩) : (K ⊗ (∂Δ[1] : SSet.{u})).obj Δ), _) :
        ((K ⊗ (∂Δ[1] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).obj Δ)).trans ((hglue Δ _).trans ?_)
    exact if_neg (show ¬ (1 : Fin 2) = 0 by decide)
  let id₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  let v (c : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm c
  have hv₁ : (Δ[1] : SSet.{u}).δ 1 id₁ = v 0 := stdSimplex_δ_one_id
  have hv₀ : (Δ[1] : SSet.{u}).δ 0 id₁ = v 1 := stdSimplex_δ_zero_id
  let P := ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u})
  have hcomp : ∀ q : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (L.app _ ((K ⊗ Δ[1] : SSet.{u}).σ 0 q, id₁)) := fun q => by
    refine (congrArg (IsCoCartesianEdge p) ?_).mp (hLc q)
    exact congrArg (L.app _) (Prod.ext (const_app_one (A := Δ[1]) q id₁) rfl)
  -- the side over the first end is degenerate
  have hflat : IsCoCartesianEdge p
      (L.app _ ((K.σ 0 k, id₁), (Δ[1] : SSet.{u}).σ 0 (v 0))) := by
    refine (congrArg (IsCoCartesianEdge p) ?_).mp
      (isCoCartesianEdge_degenerateEdge hp ((ι₀ ≫ G).app _ k))
    refine (σ_naturality_apply (ι₀ ≫ G) 0 k).symm.trans ?_
    refine Eq.trans ?_ (congrArg (L.app _) (Prod.ext rfl
      (const_app_one (A := (K ⊗ Δ[1] : SSet.{u})) (v 0) (K.σ 0 k, id₁))))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL₀ (op ⦋1⦌))
      ((K.σ 0 k, id₁) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌)).symm
  -- hence the diagonal is coCartesian
  have hd : IsCoCartesianEdge p (L.app _ ((K.σ 0 k, id₁), id₁)) := by
    let T : P _⦋2⦌ := ((K.σ 0 (K.σ 0 k), (Δ[1] : SSet.{u}).σ 1 id₁), (Δ[1] : SSet.{u}).σ 0 id₁)
    have d₂ : P.δ 2 T = ((K.σ 0 k, id₁), (Δ[1] : SSet.{u}).σ 0 (v 0)) :=
      Prod.ext (Prod.ext ((δ_comp_σ_of_gt_apply (S := K) (i := (1 : Fin 2)) (j := (0 : Fin 1))
          (by decide) _).trans (congrArg _ (δ_comp_σ_succ_apply (S := K) (0 : Fin 1) k)))
          (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁))
        ((δ_comp_σ_of_gt_apply (S := (Δ[1] : SSet.{u})) (i := (1 : Fin 2)) (j := (0 : Fin 1))
          (by decide) id₁).trans (congrArg _ hv₁))
    have d₀ : P.δ 0 T = ((K ⊗ Δ[1] : SSet.{u}).σ 0 (k, v 1), id₁) :=
      Prod.ext (Prod.ext (δ_comp_σ_self_apply (S := K) (0 : Fin 2) _)
          ((δ_comp_σ_of_le_apply (S := (Δ[1] : SSet.{u})) (i := (0 : Fin 2)) (j := (0 : Fin 1))
            le_rfl id₁).trans (congrArg _ hv₀)))
        (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁)
    have d₁ : P.δ 1 T = ((K.σ 0 k, id₁), id₁) :=
      Prod.ext (Prod.ext (δ_comp_σ_succ_apply (S := K) (0 : Fin 2) _)
          (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁))
        (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁)
    have := isCoCartesianEdge_long hp (L.app _ T)
      (by rw [← δ_naturality_apply, d₂]; exact hflat)
      (by rw [← δ_naturality_apply, d₀]; exact hcomp _)
    rwa [← δ_naturality_apply, d₁] at this
  let T : P _⦋2⦌ := ((K.σ 0 (K.σ 0 k), (Δ[1] : SSet.{u}).σ 0 id₁), (Δ[1] : SSet.{u}).σ 1 id₁)
  have d₂ : P.δ 2 T = ((K ⊗ Δ[1] : SSet.{u}).σ 0 (k, v 0), id₁) :=
    Prod.ext (Prod.ext ((δ_comp_σ_of_gt_apply (S := K) (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by decide) _).trans (congrArg _ (δ_comp_σ_succ_apply (S := K) (0 : Fin 1) k)))
        ((δ_comp_σ_of_gt_apply (S := (Δ[1] : SSet.{u})) (i := (1 : Fin 2)) (j := (0 : Fin 1))
          (by decide) id₁).trans (congrArg _ hv₁)))
      (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁)
  have d₁ : P.δ 1 T = ((K.σ 0 k, id₁), id₁) :=
    Prod.ext (Prod.ext (δ_comp_σ_succ_apply (S := K) (0 : Fin 2) _)
        (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁))
      (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁)
  have d₀ : P.δ 0 T = ((K.σ 0 k, id₁), (Δ[1] : SSet.{u}).σ 0 (v 1)) :=
    Prod.ext (Prod.ext (δ_comp_σ_self_apply (S := K) (0 : Fin 2) _)
        (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁))
      ((δ_comp_σ_of_le_apply (S := (Δ[1] : SSet.{u})) (i := (0 : Fin 2)) (j := (0 : Fin 1))
        le_rfl id₁).trans (congrArg _ hv₀))
  have hlast := isCoCartesianEdge_second hp (L.app _ T)
    (by rw [← δ_naturality_apply, d₂]; exact hcomp _)
    (by rw [← δ_naturality_apply, d₁]; exact hd)
  rw [← δ_naturality_apply, d₀] at hlast
  refine (congrArg (IsCoCartesianEdge p) ?_).mp hlast
  exact congrArg (L.app _) (Prod.ext (Prod.ext (const_app_one (A := Δ[1]) k id₁).symm rfl)
    (const_app_one (A := (K ⊗ Δ[1] : SSet.{u})) (v 1) _).symm)

/-- A coCartesian transformation over `f : s ⟶ t` that starts at `β` and ends at `γ` has `γ`
naturally equivalent to `β` followed by any functor associated to `f`. -/
theorem natEquiv_comp_of_transformation [Quasicategory K] (hp : IsCoCartesianFibration p)
    {s t : S _⦋0⦌} {f : Edge s t} {P : (fibre p s : SSet.{u}) ⟶ (fibre p t : SSet.{u})}
    (hP : IsAssociatedFunctor p f P) {h : K ⊗ Δ[1] ⟶ X}
    (hh : IsCoCartesianTransformation p f.edge h) {β : K ⟶ (fibre p s : SSet.{u})}
    {γ : K ⟶ (fibre p t : SSet.{u})} (h₀ : ι₀ ≫ h = β ≫ (fibre p s).ι)
    (h₁ : ι₁ ≫ h = γ ≫ (fibre p t).ι) : NatEquiv (β ≫ P) γ := by
  have := hp.1
  obtain ⟨g, hg, hg₀, hg₁⟩ := hP
  refine CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_transformations hp f.tgt_eq (G := β ▷ Δ[1] ≫ g) (G' := h)
      ⟨?_, fun k => ?_⟩ hh ?_ ?_ h₁)
  · rw [Category.assoc, hg.1, whiskerRight_snd_assoc]
  · refine (congrArg (IsCoCartesianEdge p) ?_).mp (hg.2 (β.app _ k))
    rw [lift_whiskerRight_assoc, const_comp]
  · rw [ι₀_comp_assoc, hg₀, h₀]
  · rw [ι₁_comp_assoc, hg₁, Category.assoc]

end InfinityCat.Straightening
