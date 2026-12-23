import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Straightening.VerticalTransport
import Canon.Lemmas.Quasicategory.ArrowEval

/-!
# Left fibrations and equivalences over the base

An inner fibration that is equivalent over its base to a left fibration is a left fibration.  A
horn is filled in the left fibration, the simplex is carried back by the inverse, and the result
is corrected along the natural equivalence.  Over a simplex this is a homotopy in an
infinity-category, and it stays over the base as invertible edges of a simplex are constant.

## Main result

* `InfinityCat.IsEquivalenceOver.leftFibrations`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The ends of an invertible edge of a simplex are equal. -/
theorem eq_of_isInvertibleEdge_stdSimplex {n : ℕ} {x y : (Δ[n] : SSet.{u}) _⦋0⦌} {e : Edge x y}
    (h : IsInvertibleEdge e) : x = y := by
  obtain ⟨e', -⟩ := h
  have key {x y : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge x y) :
      stdSimplex.obj₀Equiv x ≤ stdSimplex.obj₀Equiv y :=
    (congrArg stdSimplex.obj₀Equiv e.src_eq).ge.trans
      (((stdSimplex.objEquiv e.edge).toOrderHom.monotone (Fin.zero_le (1 : Fin 2))).trans
        (congrArg stdSimplex.obj₀Equiv e.tgt_eq).le)
  exact stdSimplex.obj₀Equiv.injective (le_antisymm (key e) (key e'))

/-- **An inner fibration equivalent over its base to a left fibration is a left fibration.** -/
theorem IsEquivalenceOver.leftFibrations {E Y S : SSet.{u}} {p : E ⟶ S} {q : Y ⟶ S} {e : E ⟶ Y}
    (h : IsEquivalenceOver p q e) (hq : SSet.leftFibrations q) : SSet.leftFibrations p := by
  obtain ⟨he, g, hg, ⟨hp, H, h₀, h₁, hH, hinv⟩, -⟩ := h
  rintro _ _ _ ⟨k, hk⟩
  rename_i n
  refine ⟨fun {a v} sq => ?_⟩
  let i := (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  have := hq _ (leftHornInclusions.intro k hk)
  have sq' : CommSq (a ≫ e) i q v := ⟨by rw [Category.assoc, he, sq.w]⟩
  -- the pullback to the simplex is an infinity-category `M`
  let M := pullback p v
  have := ChainColimit.quasicategory_stdSimplex.{u} (n + 1)
  have := ChainColimit.quasicategory_stdSimplex.{u} 0
  have := Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback p v) hp
  have : Quasicategory M := quasicategory_of_innerFibration (pullback.snd p v)
  have hM := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from M)
    stdSimplex.isTerminalObj₀).1 inferInstance
  have hM' : IsCoCartesianFibration (stdSimplex.isTerminalObj₀.from M) :=
    ⟨hM, fun z _ _ => ⟨M.σ 0 z, δ_comp_σ_succ_apply 0 z,
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _), isCoCartesianEdge_σ hM z⟩⟩
  -- the equivalence on the horn, and the simplex carried back
  let b : (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ M := pullback.lift (a ▷ Δ[1] ≫ H) (fst _ _ ≫ i) (by
    rw [Category.assoc, hH, whiskerRight_fst_assoc, Category.id_comp, sq.w, Category.assoc])
  let c : Δ[n + 1] ⟶ M := pullback.lift (sq'.lift ≫ g) (𝟙 _) (by
    rw [Category.assoc, hg, sq'.fac_right, Category.id_comp])
  obtain ⟨G, -, hGi, hG₁, hGc⟩ := Straightening.exists_vertical_homotopy_one_of_mono hM' i c b
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, h₁, Category.assoc, pullback.lift_fst,
          sq'.fac_left_assoc, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.assoc, pullback.lift_snd,
          Category.comp_id]) fun z => by
    obtain ⟨ε, hε, hεi⟩ := hinv (a.app _ z)
    let φ : (fibre p ((𝟙 E ≫ p).app _ (a.app _ z)) : SSet.{u}) ⟶ M :=
      pullback.lift (fibre p _).ι (SSet.const (i.app _ z)) (by
        rw [fibre_ι_comp, SSet.const_comp]
        exact congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) z))
    have hφ : SSet.yonedaEquiv.symm ε ≫ φ = lift (SSet.const z) (𝟙 Δ[1]) ≫ b := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
          lift_whiskerRight_assoc, SSet.const_comp, SSet.yonedaEquiv_symm_comp]
        exact SSet.yonedaEquiv.symm_apply_eq.2 hε
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, lift_fst_assoc,
          SSet.comp_const, SSet.const_comp]
    rw [← hφ, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact isCoCartesianEdge_of_isInvertibleEdge hM ((Edge.mk' ε).map φ)
      ((isInvertibleEdge_iff_edge _).1 (hεi.map φ))
  -- the correction does not move the vertices of the simplex
  have hG : ι₀ ≫ G ≫ pullback.snd p v = 𝟙 _ := by
    refine stdSimplex.hom_ext_of_vertices fun j => ?_
    have h := eq_of_isInvertibleEdge_stdSimplex (((isInvertibleEdge_iff_edge (Edge.mk' _)).2
      ((hGc j).invStruct_of_degenerate (s := stdSimplex.obj₀Equiv.symm 0)
        (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))).map (pullback.snd p v))
    rw [δ_one_component, δ_zero_component, hG₁] at h
    have hc : c ≫ pullback.snd p v = 𝟙 _ := pullback.lift_snd _ _ _
    exact h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hc _) j)
  refine ⟨⟨⟨ι₀ ≫ G ≫ pullback.fst p v, ?_, ?_⟩⟩⟩
  · rw [← ι₀_comp_assoc, reassoc_of% hGi, pullback.lift_fst, ι₀_comp_assoc, h₀, Category.comp_id]
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hG]

end InfinityCat
