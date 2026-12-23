import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.PrLLimits.InvertiblePart
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.SSet.IsofibrationExamples
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Restriction that is bijective on natural equivalence classes

A monomorphism of simplicial sets has the left lifting property against the isofibrations of
quasicategories exactly when restriction along it is bijective on the natural equivalence classes
of maps into every quasicategory (Joyal; Lurie, *Higher topos theory*, Corollary 2.4.6.5).

## Main results

* `FoundationalLemmas.Joyal.RestrictionBijective.hasLiftingProperty`
* `FoundationalLemmas.Joyal.restrictionBijective_of_llp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

open SSet.Truncated (HomotopyCategory)

namespace FoundationalLemmas.Joyal

open InfinityCat CobordismGeneral.Localisation

variable {A B C X Y Z : SSet.{u}}

/-- Restriction along `s` is bijective on the natural equivalence classes of the maps into every
quasicategory. -/
def RestrictionBijective (s : A ⟶ B) : Prop :=
  ∀ (Z : SSet.{u}) [Quasicategory Z], (∀ a : A ⟶ Z, ∃ b : B ⟶ Z, NatEquiv (s ≫ b) a) ∧
    ∀ b b' : B ⟶ Z, NatEquiv (s ≫ b) (s ≫ b') → NatEquiv b b'

/-- The isofibrations of quasicategories, as a class of morphisms. -/
def isofibrations : MorphismProperty SSet.{u} := fun _ _ q => InfinityCat.IsIsofibration q

/-- Natural equivalence of maps into a quasicategory is the existence of an invertible homotopy,
whatever the source. -/
theorem natEquiv_iff_areNaturallyEquivalent [Quasicategory Z] {f g : A ⟶ Z} :
    NatEquiv f g ↔ AreNaturallyEquivalent f g :=
  areNaturallyEquivalent_iff_nonempty_iso.symm

variable {s : A ⟶ B}

/-- If restriction along `s` is bijective on natural equivalence classes, it is an equivalence of
the quasicategories of maps. -/
theorem RestrictionBijective.isEquivalence_pre (hs : RestrictionBijective s) (Y : SSet.{u})
    [Quasicategory Y] : InfinityCat.IsEquivalence ((pre s).app Y) := by
  obtain ⟨g, hg⟩ := (hs ((ihom ((ihom A).obj Y)).obj Y)).1 (swapVariables (𝟙 _))
  let G := swapVariables g
  have hG : NatEquiv (G ≫ (pre s).app Y) (𝟙 _) := by
    rw [← swapVariables_swapVariables (G ≫ (pre s).app Y),
      ← swapVariables_swapVariables (𝟙 ((ihom A).obj Y)), swapVariables_comp_pre,
      swapVariables_swapVariables]
    exact natEquiv_swapVariables hg
  have hG' : NatEquiv ((pre s).app Y ≫ G) (𝟙 _) := by
    rw [← swapVariables_swapVariables ((pre s).app Y ≫ G),
      ← swapVariables_swapVariables (𝟙 ((ihom B).obj Y))]
    refine natEquiv_swapVariables ((hs _).2 _ _ ?_)
    rw [← swapVariables_comp_pre s, ← swapVariables_comp_pre s, Category.id_comp, Category.assoc]
    refine natEquiv_swapVariables ?_
    have := natEquiv_comp_left ((pre s).app Y) hG
    rwa [Category.comp_id] at this
  exact ⟨inferInstance, inferInstance, G,
    areNaturallyEquivalent_of_natEquiv (natEquiv_symm hG'),
    areNaturallyEquivalent_of_natEquiv hG⟩

/-- A map into a quasicategory extends strictly along a monomorphism with bijective restriction. -/
theorem RestrictionBijective.exists_extension [Mono s] (hs : RestrictionBijective s)
    [Quasicategory X] (u : A ⟶ X) : ∃ b : B ⟶ X, s ≫ b = u := by
  obtain ⟨b₀, ⟨m⟩⟩ := (hs X).1 u
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (E := (ihom A).obj X)
    (x := diagramVertex (s ≫ b₀)) (y := diagramVertex u) m.hom
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk ε (by rw [hε]; exact m.isIso_hom)
  obtain ⟨x', e, -, he⟩ := (isIsofibration_pre (Y := X) s).2.2.2 (diagramVertex b₀)
    (diagramVertex u) (ε.ofEq (pre_app_diagramVertex s b₀).symm rfl) ⟨I.ofEq rfl⟩
  refine ⟨homOfVertex x', ?_⟩
  rw [← homOfVertex_pre_app_vertex, ← e.tgt_eq, δ_naturality_apply, he]
  exact (congrArg homOfVertex ε.tgt_eq).trans (homOfVertex_diagramVertex_eq u)

/-- Two maps that agree on `A` and have bijective restriction are joined by an invertible homotopy
that is constant on `A`. -/
theorem RestrictionBijective.exists_relative_homotopy [Mono s] (hs : RestrictionBijective s)
    [Quasicategory Y] (f g : B ⟶ Y) (h : s ≫ f = s ≫ g) :
    ∃ H : B ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ s ▷ Δ[1] ≫ H = fst _ _ ≫ s ≫ g ∧
      ∀ b : B _⦋0⦌, Y.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ H)) := by
  let ρ := (pre s).app Y
  have : InnerFibration ρ := inferInstance
  let d := diagramVertex (s ≫ g)
  have hf : ρ.app _ (diagramVertex f) = d :=
    (pre_app_diagramVertex s f).trans (congrArg diagramVertex h)
  have hg : ρ.app _ (diagramVertex g) = d := pre_app_diagramVertex s g
  let e₀ : Edge (ρ.app _ (diagramVertex f)) (ρ.app _ (diagramVertex g)) :=
    Edge.mk (((ihom A).obj Y).σ 0 d) ((δ_comp_σ_succ_apply (0 : Fin 1) _).trans hf.symm)
      ((δ_comp_σ_self_apply (0 : Fin 1) _).trans hg.symm)
  have hiso : IsIso (HomotopyCategory.homMk e₀.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk e₀).1 (SSet.isInvertibleEdge_degenerateEdge _ d)
  have := isEquivalence_hoFunctor_map (hs.isEquivalence_pre Y)
  obtain ⟨m, hm⟩ := this.full.map_surjective
    (X := HomotopyCategory.mk (V := (truncation 2).obj ((ihom B).obj Y)) (diagramVertex f))
    (Y := HomotopyCategory.mk (V := (truncation 2).obj ((ihom B).obj Y)) (diagramVertex g))
    (HomotopyCategory.homMk e₀.toTruncated)
  have hmi : IsIso m := by
    have : IsIso ((hoFunctor.map ρ).toFunctor.map m) := hm ▸ hiso
    exact isIso_of_reflects_iso m (hoFunctor.map ρ).toFunctor
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := (ihom B).obj Y) (x := diagramVertex f)
    (y := diagramVertex g) m
  have hcls : HomotopyCategory.homMk (c.map ρ).toTruncated =
      HomotopyCategory.homMk e₀.toTruncated :=
    (congrArg (hoFunctor.map ρ).toFunctor.map hc).trans hm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (c.map ρ) (Edge.id _) e₀).2
    (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans hcls)
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over ρ c.edge (Edge.id (diagramVertex g)).edge
    (c.tgt_eq.trans (Edge.id _).src_eq.symm) t.simplex t.d₂
    (t.d₀.trans (σ_naturality_apply ρ 0 _).symm)
  let e : Edge (diagramVertex f) (diagramVertex g) := Edge.mk (((ihom B).obj Y).δ 1 σ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).trans
      ((congrArg (((ihom B).obj Y).δ 1) hσ₂).trans c.src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm.trans
      ((congrArg (((ihom B).obj Y).δ 0) hσ₀).trans (Edge.id _).tgt_eq))
  have he : HomotopyCategory.homMk e.toTruncated = m :=
    ((TwoCells.nonempty_compStruct_iff c (Edge.id _) e).1
      ⟨Edge.CompStruct.mk σ hσ₂ hσ₀ rfl⟩).symm.trans
      (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans hc)
  obtain ⟨I⟩ := (SSet.isInvertibleEdge_iff_isIso_homMk e).2 (he ▸ hmi)
  let H : B ⊗ Δ[1] ⟶ Y := uncurry (SSet.yonedaEquiv.symm e.edge)
  have hH : SSet.yonedaEquiv (curry H) = e.edge := by rw [curry_uncurry, Equiv.apply_symm_apply]
  have hend : ∀ (j : Fin 2) (k : B ⟶ Y), ((ihom B).obj Y).δ j.rev e.edge = diagramVertex k →
      lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H = k := fun j k hk => by
    rw [← hH, δ_rev_yonedaEquiv_curry] at hk
    exact diagramVertex_injective hk
  refine ⟨H, hend 0 _ e.src_eq, hend 1 _ e.tgt_eq, ?_, fun b => ?_⟩
  · have he₁ : ρ.app _ e.edge = ((ihom A).obj Y).σ 0 d :=
      (δ_naturality_apply ρ 1 σ).trans ((congrArg _ hσ).trans t.d₁)
    refine curry_injective (SSet.yonedaEquiv.injective ?_)
    rw [← curry_pre_app, SSet.yonedaEquiv_comp, hH]
    exact he₁.trans (map_diagramVertex (SimplexCategory.σ 0) (s ≫ g))
  · rw [component_uncurry]
    exact ⟨(I.map (evalAt Y b)).ofEq rfl⟩

/-- A monomorphism along which restriction is bijective on natural equivalence classes lifts
against every isofibration of quasicategories. -/
theorem RestrictionBijective.hasLiftingProperty [Mono s] (hs : RestrictionBijective s)
    {q : X ⟶ Y} (hq : InfinityCat.IsIsofibration q) : HasLiftingProperty s q := by
  obtain ⟨hX, hY, hqi, hlift⟩ := id hq
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨b, hb⟩ := hs.exists_extension u
  obtain ⟨H, hH₀, hH₁, hHs, hHi⟩ := hs.exists_relative_homotopy (b ≫ q) v
    (by rw [← Category.assoc, hb, sq.w])
  let R := Subcomplex.range s
  let e := inv (Subcomplex.toRange s)
  have he : e ≫ s = R.ι := by simp [e, R]
  let g : (R : SSet.{u}) ⊗ Δ[1] ⟶ X := fst _ _ ≫ e ≫ u
  have hgq : g ≫ q = R.ι ▷ Δ[1] ≫ H := by
    rw [← he, comp_whiskerRight_assoc, hHs, whiskerRight_fst_assoc]
    simp [g, sq.w]
  obtain ⟨G, hG, -, hGq, -⟩ := exists_coCartesian_homotopy_extension (p := q) R g b H
    (by rw [ι₀_fst_assoc, ← he, Category.assoc, hb]) hgq hH₀.symm
    (fun k => by
      rw [component_fst_comp]
      exact isCoCartesianEdge_degenerate _)
    fun k _ => by
      obtain ⟨I⟩ := hHi k
      let f : Edge (q.app _ (b.app _ k))
          (Y.δ 0 (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) :=
        Edge.mk _ (by rw [δ_one_component, hH₀]; rfl) rfl
      obtain ⟨x', e', ⟨J⟩, he'⟩ := hlift _ _ f ⟨I.ofEq rfl⟩
      exact ⟨e'.edge, e'.src_eq, he',
        isCoCartesianEdge_of_isInvertibleEdge hqi e' ⟨J.ofEq rfl⟩⟩
  refine ⟨⟨{ l := ι₁ ≫ G, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Subcomplex.toRange_ι s, Category.assoc, ← ι₁_comp_assoc, hG, ι₁_fst_assoc]
    simp [e, R]
  · rw [Category.assoc, hGq, hH₁]

/-- A map that lifts against every isofibration of quasicategories has restriction bijective on
natural equivalence classes. -/
theorem restrictionBijective_of_llp (hs : isofibrations.llp s) : RestrictionBijective s := by
  intro Z _
  have := InfinityCat.HomInitial.quasicategory_point.{u}
  refine ⟨fun a => ?_, fun b b' h => ?_⟩
  · have hT : isofibrations (stdSimplex.isTerminalObj₀.from Z) :=
      (SSet.isIsofibration_iff_infinityCat _).1
        ((SSet.isIsofibration_iff_quasicategory_of_isTerminal stdSimplex.isTerminalObj₀ _).2
          inferInstance)
    have := hs _ hT
    have sq : CommSq a s (stdSimplex.isTerminalObj₀.from Z) (stdSimplex.isTerminalObj₀.from B) :=
      ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact ⟨sq.lift, by rw [sq.fac_left]; exact ⟨Iso.refl _⟩⟩
  · obtain ⟨H, h₀, h₁, hH⟩ := natEquiv_iff_areNaturallyEquivalent.1 h
    let P := arrowsFrom.invertiblePart (𝟙 Z)
    let p := P.ι ≫ lift (arrowsFrom.base (𝟙 Z)) (arrowsFrom.π (𝟙 Z))
    have hp : isofibrations p := (arrowsFrom.isIsofibration_baseπ (𝟙 Z)).comp_fullSubcomplex_ι
      arrowsFrom.mem_invertibleVertices_of_invertible
    have := hs p hp
    let m : A ⟶ arrowsFrom (𝟙 Z) := arrowsFrom.mk (s ≫ b) H (by rw [h₀, Category.comp_id])
    have comp (f : A ⟶ arrowsFrom (𝟙 Z)) (k : A _⦋0⦌) :
        (arrowsFromEdge (f.app _ k)).edge =
          SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ arrowsFrom.homotopy f) := by
      conv_rhs => rw [← Category.comp_id f, arrowsFrom.homotopy_comp, lift_whiskerRight_assoc,
        const_comp]
      exact arrowsFrom.edge_component_homotopy _
    have hm : Subcomplex.range m ≤ P := range_le_fullSubcomplex m fun k =>
      InfinityCat.isInvertibleEdge_of_edge_eq
        ((comp m k).trans (by rw [arrowsFrom.homotopy_mk]; rfl)).symm (hH k)
    have sq : CommSq (Subcomplex.lift m hm) s p (lift b b') := ⟨by
      rw [Subcomplex.lift_ι_assoc]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [m, arrowsFrom.mk_base]
      · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← arrowsFrom.ι₁_homotopy,
          arrowsFrom.homotopy_mk, h₁]⟩
    let l : B ⟶ arrowsFrom (𝟙 Z) := sq.lift ≫ P.ι
    have hl : l ≫ lift (arrowsFrom.base (𝟙 Z)) (arrowsFrom.π (𝟙 Z)) = lift b b' :=
      (Category.assoc _ _ _).trans sq.fac_right
    refine natEquiv_iff_areNaturallyEquivalent.2
      ⟨arrowsFrom.homotopy l, ?_, ?_, fun k => ?_⟩
    · simpa [arrowsFrom.ι₀_homotopy] using congrArg (· ≫ fst Z Z) hl
    · simpa [arrowsFrom.ι₁_homotopy] using congrArg (· ≫ snd Z Z) hl
    · refine InfinityCat.isInvertibleEdge_of_edge_eq (f := arrowsFromEdge (l.app _ k)) ?_
        ((vertex_mem_fullSubcomplex_iff _).1 (sq.lift.app _ k).2)
      rw [← Category.comp_id l, arrowsFrom.homotopy_comp, lift_whiskerRight_assoc, const_comp]
      exact arrowsFrom.edge_component_homotopy _

end FoundationalLemmas.Joyal
