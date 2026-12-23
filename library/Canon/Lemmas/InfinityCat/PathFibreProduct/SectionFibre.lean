import Canon.Lemmas.InfinityCat.PathFibreProduct.DiscreteFibres
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Fibres of the self-intersection of a section

Let `z : U ⟶ V` become, after an equivalence `e : V ⟶ W` over `B`, homotopic to a strict section
`z'` of a left fibration `φ : W ⟶ U`, and let `π : T ⟶ U` be a map out of a trivial fibration over
`B`.  The fibre over `π` of the first projection of the fibre product by paths of `z` with itself
is the fibre product by paths with itself of the point that `z'` gives in the strict fibre of `φ`
over `π`: a path in `W` from `z' π` to `z' y` lies over a path out of `π`, and those form a
trivial fibration over the base.

## Main results

* `InfinityCat.pathFibreProduct.exists_trivialSpan_postcomp`: invariance along equivalences.
* `InfinityCat.pathFibreProduct.exists_trivialSpan_sectionFibre`
* `InfinityCat.pathFibreProduct.rlp_monomorphisms_pullback_self_of_discrete`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {T U V : Over B}

/-- The strict fibre of a map over a point, as an object over the base. -/
abbrev pointFibre (φ : V ⟶ U) (π : T ⟶ U) : Over B :=
  Over.mk (pullback.snd φ.left π.left ≫ T.hom)

/-- The point of the fibre of a left inverse given by a strict section. -/
def sectionPoint (z : U ⟶ V) (φ : V ⟶ U) (π : T ⟶ U) (hz : z ≫ φ = 𝟙 U) :
    T ⟶ pointFibre φ π :=
  Over.homMk (pullback.lift (π ≫ z).left (𝟙 T.left) (by
    rw [Category.id_comp, ← Over.comp_left, Category.assoc, hz, Category.comp_id]))
    ((pullback.lift_snd_assoc _ _ _ _).trans (Category.id_comp _))

/-- For a strict section, the paths from its value at a point to its values are linked to the
loops in the fibre over the point. -/
private theorem exists_trivialSpan_strictSection (z : U ⟶ V) (φ : V ⟶ U)
    (π : T ⟶ U) (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    (hT : (MorphismProperty.monomorphisms SSet.{u}).rlp T.hom)
    (hφ : leftFibrations φ.left) (hz : z ≫ φ = 𝟙 U) :
    ∃ (Q : Over B) (p : Q ⟶ pathFibreProduct (π ≫ z) z)
      (q : Q ⟶ pathFibreProduct (sectionPoint z φ π hz) (sectionPoint z φ π hz)),
      (MorphismProperty.monomorphisms SSet.{u}).rlp p.left ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp q.left := by
  have hT' : leftFibrations T.hom := .of_rlp_monomorphisms hT
  have hzφ : z.left ≫ φ.left = 𝟙 U.left := congrArg CommaMorphism.left hz
  let E := pathFibreProduct (π ≫ z) z
  let T₀ : Over B := Over.mk (pullback.fst π.left (VerticalPath.source U.hom) ≫ T.hom)
  have hT₀ : (MorphismProperty.monomorphisms SSet.{u}).rlp T₀.hom :=
    (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
        hU.rlp_monomorphisms_source) hT
  let pr := pullback.fst (imagesOfPair (π ≫ z) z) (VerticalPath.ends V.hom)
  let γ := pullback.snd (imagesOfPair (π ≫ z) z) (VerticalPath.ends V.hom)
  let m := VerticalPath.map φ.left (Over.w φ)
  have hγ₀ : γ ≫ VerticalPath.source V.hom = (pr ≫ pullback.fst _ _) ≫ π.left ≫ z.left := by
    rw [← VerticalPath.ends_fst, ← pullback.condition_assoc, imagesOfPair_comp_fst,
      Category.assoc, Over.comp_left]
  have hγ₁ : γ ≫ VerticalPath.target V.hom = (pr ≫ pullback.snd _ _) ≫ z.left := by
    rw [← VerticalPath.ends_snd, ← pullback.condition_assoc, imagesOfPair_comp_snd,
      Category.assoc]
  have hF₀ : (pr ≫ pullback.fst _ _) ≫ π.left = (γ ≫ m) ≫ VerticalPath.source U.hom := by
    simp only [m, Category.assoc, VerticalPath.map_source]
    rw [reassoc_of% hγ₀, hzφ, Category.comp_id]
  let F₀ : pullback (imagesOfPair (π ≫ z) z) (VerticalPath.ends V.hom) ⟶
      pullback π.left (VerticalPath.source U.hom) :=
    pullback.lift (pr ≫ pullback.fst _ _) (γ ≫ m) hF₀
  let F : E ⟶ T₀ := Over.homMk F₀ ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _))
  -- the paths in the point, mapped to paths out of its image
  let mπ := VerticalPath.map π.left (Over.w π)
  let T₁ : Over B := Over.mk (VerticalPath.proj T.hom)
  have hT₁ : (MorphismProperty.monomorphisms SSet.{u}).rlp T₁.hom := by
    change MorphismProperty.rlp _ (VerticalPath.proj T.hom)
    rw [← VerticalPath.source_comp]
    exact (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
      hT'.rlp_monomorphisms_source hT
  let w₀ : VerticalPath T.hom ⟶ pullback π.left (VerticalPath.source U.hom) :=
    pullback.lift (VerticalPath.source T.hom) mπ (VerticalPath.map_source _ _).symm
  let w : T₁ ⟶ T₀ := Over.homMk w₀
    ((pullback.lift_fst_assoc _ _ _ _).trans (VerticalPath.source_comp _))
  have hF : leftFibrations F.left := by
    change leftFibrations F₀
    intro M N j hj
    refine ⟨fun {top bot} sq ↦ ?_⟩
    let t := bot ≫ pullback.fst π.left (VerticalPath.source U.hom)
    let γ₀ := bot ≫ pullback.snd π.left (VerticalPath.source U.hom)
    let y := γ₀ ≫ VerticalPath.target U.hom
    have ht : t ≫ π.left = γ₀ ≫ VerticalPath.source U.hom := by
      simp only [t, γ₀, Category.assoc, pullback.condition]
    have hty : t ≫ T.hom = y ≫ U.hom := by
      simp only [y, Category.assoc, VerticalPath.target_comp]
      rw [← Over.w π, reassoc_of% ht, VerticalPath.source_comp]
    let ty : N ⟶ pullback T.hom U.hom := pullback.lift t y hty
    have hend : γ₀ ≫ VerticalPath.ends U.hom =
        (ty ≫ imagesOfPair (π ≫ z) z) ≫ VerticalPath.endsMap φ.left (Over.w φ) := by
      apply pullback.hom_ext
      · simp [ty, pullback.lift_fst_assoc, hzφ, ht]
      · simp [ty, pullback.lift_snd, hzφ, y]
    have h₁ : top ≫ pr ≫ pullback.fst _ _ = j ≫ t := by
      simpa [F₀, t, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) sq.w
    have h₂ : top ≫ γ ≫ m = j ≫ γ₀ := by
      simpa [F₀, γ₀, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) sq.w
    have h₃ : top ≫ pr ≫ pullback.snd _ _ = j ≫ y := by
      simp only [y]
      rw [← reassoc_of% h₂]
      simp only [m, VerticalPath.map_target]
      rw [reassoc_of% hγ₁, hzφ, Category.comp_id]
    have htop : top ≫ pr = j ≫ ty := by
      apply pullback.hom_ext
      · simpa [ty, pullback.lift_fst] using h₁
      · simpa [ty, pullback.lift_snd] using h₃
    have := VerticalPath.leftFibrations_map_ends φ.left (Over.w φ) hφ j hj
    have sq' : CommSq (top ≫ γ) j
        (pullback.lift (VerticalPath.map φ.left (Over.w φ)) (VerticalPath.ends V.hom)
          (VerticalPath.map_ends _ _))
        (pullback.lift γ₀ (ty ≫ imagesOfPair (π ≫ z) z) hend) := ⟨by
      apply pullback.hom_ext
      · simpa [m, pullback.lift_fst] using h₂
      · simp only [Category.assoc, pullback.lift_snd, γ, ← pullback.condition]
        exact (reassoc_of% htop) _⟩
    have hLm : sq'.lift ≫ m = γ₀ :=
      (congrArg (sq'.lift ≫ ·) (pullback.lift_fst _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) sq'.fac_right).trans
          (pullback.lift_fst _ _ _)))
    have hLe : ty ≫ imagesOfPair (π ≫ z) z = sq'.lift ≫ VerticalPath.ends V.hom := by
      exact ((congrArg (sq'.lift ≫ ·) (pullback.lift_snd _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) sq'.fac_right).trans
          (pullback.lift_snd _ _ _)))).symm
    refine ⟨⟨⟨pullback.lift ty sq'.lift hLe, ?_, ?_⟩⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        exact htop.symm
      · rw [Category.assoc, pullback.lift_snd, sq'.fac_left]
    · apply pullback.hom_ext
      · simp [F₀, pr, t, ty, pullback.lift_fst, pullback.lift_fst_assoc]
      · simp [F₀, γ, γ₀, hLm, pullback.lift_snd, pullback.lift_snd_assoc]
  let G := pointFibre φ π
  let s := sectionPoint z φ π hz
  let prG := pullback.fst (imagesOfPair s s) (VerticalPath.ends G.hom)
  let γG := pullback.snd (imagesOfPair s s) (VerticalPath.ends G.hom)
  let t := prG ≫ pullback.fst T.hom T.hom
  let t' := prG ≫ pullback.snd T.hom T.hom
  have hG : pullback.fst φ.left π.left ≫ V.hom = G.hom := by
    change _ = pullback.snd _ _ ≫ T.hom
    rw [← Over.w φ, ← Over.w π, pullback.condition_assoc]
  let k := VerticalPath.map (pullback.fst φ.left π.left) hG
  let k' : VerticalPath G.hom ⟶ VerticalPath T.hom :=
    VerticalPath.map (p := G.hom) (pullback.snd φ.left π.left) rfl
  have hs₁ : s.left ≫ pullback.fst φ.left π.left = π.left ≫ z.left := pullback.lift_fst _ _ _
  have hs₂ : s.left ≫ pullback.snd φ.left π.left = 𝟙 T.left := pullback.lift_snd _ _ _
  have hG₀ : γG ≫ VerticalPath.source G.hom = t ≫ s.left := by
    rw [← VerticalPath.ends_fst, ← pullback.condition_assoc, imagesOfPair_comp_fst,
      Category.assoc]
  have hG₁ : γG ≫ VerticalPath.target G.hom = t' ≫ s.left := by
    rw [← VerticalPath.ends_snd, ← pullback.condition_assoc, imagesOfPair_comp_snd,
      Category.assoc]
  have ht₀ : (γG ≫ k') ≫ VerticalPath.source T.hom = t := by
    simp [k', VerticalPath.map_source, reassoc_of% hG₀, hs₂]
  have ht₁ : (γG ≫ k') ≫ VerticalPath.target T.hom = t' := by
    simp [k', VerticalPath.map_target, reassoc_of% hG₁, hs₂]
  let a₀ : pullback (imagesOfPair s s) (VerticalPath.ends G.hom) ⟶
      pullback (imagesOfPair (π ≫ z) z) (VerticalPath.ends V.hom) :=
    pullback.lift
      (pullback.lift t (t' ≫ π.left) (by
        simp only [t, t', Category.assoc, Over.w, pullback.condition]))
      (γG ≫ k) (by
        apply pullback.hom_ext
        · simp [k, pullback.lift_fst_assoc, VerticalPath.map_source, reassoc_of% hG₀, hs₁]
        · simp [k, pullback.lift_snd_assoc, VerticalPath.map_target, reassoc_of% hG₁, hs₁])
  let a : pathFibreProduct s s ⟶ E := Over.homMk a₀ (by
    change a₀ ≫ pullback.fst _ _ ≫ pullback.fst T.hom U.hom ≫ T.hom =
      prG ≫ pullback.fst _ _ ≫ T.hom
    rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc])
  let b : pathFibreProduct s s ⟶ T₁ := Over.homMk (γG ≫ k') (by
    change (γG ≫ k') ≫ VerticalPath.proj T.hom = prG ≫ pullback.fst _ _ ≫ T.hom
    rw [← VerticalPath.source_comp, Category.assoc, reassoc_of% ht₀]
    exact Category.assoc _ _ _)
  have hw : a₀ ≫ F₀ = (γG ≫ k') ≫ w₀ := by
    apply pullback.hom_ext
    · simp only [a₀, F₀, w₀, pr, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [← ht₀, Category.assoc]
    · simp only [a₀, F₀, w₀, γ, k, k', m, mπ, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]
      apply VerticalPath.hom_ext
      simp only [comp_whiskerRight_assoc, VerticalPath.map_ev, VerticalPath.map_ev_assoc,
        pullback.condition]
  have hsq : IsPullback a₀ (γG ≫ k') F₀ w₀ := by
    refine IsPullback.mk' hw (fun N x x' h h' ↦ ?_) fun N u v huv ↦ ?_
    · have hpr : x ≫ prG = x' ≫ prG := by
        apply pullback.hom_ext <;> simp only [Category.assoc]
        · have e := congrArg (· ≫ VerticalPath.source T.hom) h'
          simp only [Category.assoc] at e ht₀
          simpa only [t, ht₀] using e
        · have e := congrArg (· ≫ VerticalPath.target T.hom) h'
          simp only [Category.assoc] at e ht₁
          simpa only [t', ht₁] using e
      have hpath : (x ≫ γG) ≫ k = (x' ≫ γG) ≫ k := by
        simpa [a₀, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) h
      have hpath' : (x ≫ γG) ≫ k' = (x' ≫ γG) ≫ k' := by
        simpa only [Category.assoc] using h'
      refine pullback.hom_ext hpr (VerticalPath.hom_ext _ (pullback.hom_ext ?_ ?_))
      · have e := congrArg (fun w ↦ w ▷ Δ[1] ≫ VerticalPath.ev V.hom) hpath
        simpa [k, VerticalPath.map_ev] using e
      · have e := congrArg (fun w ↦ w ▷ Δ[1] ≫ VerticalPath.ev T.hom) hpath'
        simpa [k', VerticalPath.map_ev] using e
    · have hu₁ : u ≫ pr ≫ pullback.fst _ _ = v ≫ VerticalPath.source T.hom := by
        simpa [F₀, w₀, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) huv
      have hu₂ : u ≫ γ ≫ m = v ≫ mπ := by
        simpa [F₀, w₀, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) huv
      have hu₃ : u ≫ pr ≫ pullback.snd _ _ = (v ≫ VerticalPath.target T.hom) ≫ π.left := by
        have e := congrArg (· ≫ VerticalPath.target U.hom) hu₂
        simp only [m, mπ, Category.assoc, VerticalPath.map_target] at e
        rw [reassoc_of% hγ₁, hzφ, Category.comp_id] at e
        rw [e, Category.assoc]
      let Φ : N ⊗ Δ[1] ⟶ pullback φ.left π.left :=
        pullback.lift ((u ≫ γ) ▷ Δ[1] ≫ VerticalPath.ev V.hom)
          (v ▷ Δ[1] ≫ VerticalPath.ev T.hom) (by
          rw [Category.assoc, Category.assoc, ← VerticalPath.map_ev φ.left (Over.w φ),
            ← VerticalPath.map_ev π.left (Over.w π), ← comp_whiskerRight_assoc,
            ← comp_whiskerRight_assoc, Category.assoc, hu₂])
      have hΦ : Φ ≫ G.hom = CartesianMonoidalCategory.fst _ _ ≫ v ≫ VerticalPath.proj T.hom := by
        change Φ ≫ pullback.snd _ _ ≫ T.hom = _
        rw [pullback.lift_snd_assoc, Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc]
      let c := VerticalPath.curry G.hom Φ hΦ
      let pair : N ⟶ pullback T.hom T.hom :=
        pullback.lift (v ≫ VerticalPath.source T.hom) (v ≫ VerticalPath.target T.hom)
          (by simp only [Category.assoc, VerticalPath.source_comp, VerticalPath.target_comp])
      have hc : pair ≫ imagesOfPair s s = c ≫ VerticalPath.ends G.hom := by
        apply pullback.hom_ext <;>
          simp only [pair, Category.assoc, imagesOfPair_comp_fst, imagesOfPair_comp_snd,
            pullback.lift_fst_assoc, pullback.lift_snd_assoc, c]
        · refine Eq.trans ?_ (congrArg (_ ≫ ·) (VerticalPath.ends_fst G.hom)).symm
          rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev]
          apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc, hs₁, Category.assoc, pullback.lift_fst,
              ← VerticalPath.comp_source, Category.assoc, hγ₀, ← reassoc_of% hu₁]
            simp only [Category.assoc]
          · rw [Category.assoc, Category.assoc, hs₂, Category.assoc, pullback.lift_snd,
              ← VerticalPath.comp_source, Category.comp_id]
        · refine Eq.trans ?_ (congrArg (_ ≫ ·) (VerticalPath.ends_snd G.hom)).symm
          rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev]
          apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc, hs₁, Category.assoc, pullback.lift_fst,
              ← VerticalPath.comp_target, Category.assoc, hγ₁]
            simp only [Category.assoc, reassoc_of% hu₃]
          · rw [Category.assoc, Category.assoc, hs₂, Category.assoc, pullback.lift_snd,
              ← VerticalPath.comp_target, Category.comp_id]
      refine ⟨pullback.lift pair c hc, ?_, ?_⟩
      · apply pullback.hom_ext (pullback.hom_ext ?_ ?_) (VerticalPath.hom_ext _ ?_)
        · simp [a₀, t, prG, pair, pullback.lift_fst, pullback.lift_fst_assoc, pr, hu₁]
        · simp [a₀, t', prG, pair, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
            pullback.lift_snd_assoc, pr, hu₃]
        · simp [a₀, γG, k, c, γ, pullback.lift_snd, pullback.lift_snd_assoc,
            VerticalPath.map_ev, reassoc_of% VerticalPath.whiskerRight_curry_ev, Φ,
            pullback.lift_fst]
      · refine VerticalPath.hom_ext _ ?_
        simp [γG, k', c, Φ, pullback.lift_snd, pullback.lift_snd_assoc, VerticalPath.map_ev,
          reassoc_of% VerticalPath.whiskerRight_curry_ev]
  obtain ⟨Q, p, q, -, hp, hq, -⟩ := exists_trivialSpan_left (f := F) (g := w) a b
    (leftFibrations_hom _ _ hT' hU hV) (.of_rlp_monomorphisms hT₀) hF hsq
    (Over.OverMorphism.ext hw)
  have hpF : (MorphismProperty.monomorphisms SSet.{u}).rlp (fst F w).left := by
    refine (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip ?_)
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback E.hom T₁.hom).flip hT₁)
    exact VerticalPath.rlp_monomorphisms_ends hT₀
  exact ⟨Q, q ≫ fst F w, p,
    (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _ hq hpF, hp⟩

/-- **Invariance along equivalences.** Fibre products by paths are linked by spans of trivial
fibrations to their images along an equivalence over the base of their targets. -/
theorem exists_trivialSpan_postcomp_fst [Quasicategory B] {X W : Over B}
    (hV : leftFibrations V.hom) (hW : leftFibrations W.hom) (a : X ⟶ V) (b : U ⟶ V) (e : V ⟶ W)
    (he : IsEquivalenceOver V.hom W.hom e.left) :
    ∃ (Q : Over B) (p : Q ⟶ pathFibreProduct a b) (q : Q ⟶ pathFibreProduct (a ≫ e) (b ≫ e)),
      (MorphismProperty.monomorphisms SSet.{u}).rlp p.left ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp q.left ∧
          p ≫ fst a b = q ≫ fst (a ≫ e) (b ≫ e) := by
  let P := pathFibreProduct (𝟙 W) e
  have hP : leftFibrations P.hom := leftFibrations_hom _ _ hW hV hW
  have hsnd := trivialFibrations_snd_id e hW
  have w : e ≫ 𝟙 W = 𝟙 V ≫ e := by simp
  let c : V ⟶ P := lift e (𝟙 V) w
  obtain ⟨hc₁, hc₂, -⟩ := lift_projections (f := 𝟙 W) (g := e) e (𝟙 V) w
  have hc₁' : c ≫ fst (𝟙 W) e = e := Over.OverMorphism.ext hc₁
  have hc₂' : c ≫ snd (𝟙 W) e = 𝟙 V := Over.OverMorphism.ext hc₂
  -- the mapping path object is equivalent to the target
  have := hV.innerFibration
  have := hW.innerFibration
  have := hP.innerFibration
  obtain ⟨-, g, hg, hge, hge'⟩ := he
  obtain ⟨H, hH, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section hsnd
    (congrArg CommaMorphism.left hc₂')
  have hsn : AreNaturallyEquivalentOver P.hom (𝟙 P.left) ((snd (𝟙 W) e).left ≫ c.left) :=
    areNaturallyEquivalentOver_of_overHomotopy (T := P) hP H hH₀ hH₁
      (by rw [← Over.w (snd (𝟙 W) e), reassoc_of% hH])
  have hfs : AreNaturallyEquivalentOver W.hom (fst (𝟙 W) e).left
      ((snd (𝟙 W) e).left ≫ e.left) :=
    areNaturallyEquivalentOver_of_overHomotopy (T := P) hW (homotopy (𝟙 W) e)
      ((ι₀_homotopy _ _).trans (Category.comp_id _)) (ι₁_homotopy _ _) (homotopy_hom _ _)
  have hgc : (g ≫ c.left) ≫ P.hom = W.hom := by rw [Category.assoc, Over.w c, hg]
  have hfst : (MorphismProperty.monomorphisms SSet.{u}).rlp (fst (𝟙 W) e).left := by
    refine rlp_monomorphisms_of_isEquivalenceOver (leftFibrations_fst_id e hV hW) hW
      (p := P.hom) ⟨Over.w _, g ≫ c.left, hgc, ?_, ?_⟩
    · refine CatTransfer.areNaturallyEquivalentOver_trans
        (leftFibrations.isCoCartesianFibration hP) hsn ?_
      refine CatTransfer.areNaturallyEquivalentOver_trans
        (leftFibrations.isCoCartesianFibration hP) ?_
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := P.hom) (g ≫ c.left) hgc
          (CatTransfer.areNaturallyEquivalentOver_symm
            (leftFibrations.isCoCartesianFibration hW) hfs))
      simpa only [Category.assoc, Category.id_comp] using
        CatTransfer.areNaturallyEquivalentOver_comp_left (snd (𝟙 W) e).left
          (CatTransfer.areNaturallyEquivalentOver_comp_right (r := P.hom) c.left (Over.w c) hge)
    · rwa [Category.assoc, show c.left ≫ (fst (𝟙 W) e).left = e.left from hc₁]
  obtain ⟨ρ, hρ, hρf⟩ := exists_rlp_postcomp_fst (a ≫ c) (b ≫ c) (snd (𝟙 W) e) hP hV hsnd
  obtain ⟨ρ', hρ', hρf'⟩ := exists_rlp_postcomp_fst (a ≫ c) (b ≫ c) (fst (𝟙 W) e) hP hW hfst
  have h : ∃ (Q : Over B)
      (p : Q ⟶ pathFibreProduct ((a ≫ c) ≫ snd (𝟙 W) e) ((b ≫ c) ≫ snd (𝟙 W) e))
      (q : Q ⟶ pathFibreProduct ((a ≫ c) ≫ fst (𝟙 W) e) ((b ≫ c) ≫ fst (𝟙 W) e)),
      (MorphismProperty.monomorphisms SSet.{u}).rlp p.left ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp q.left ∧
          p ≫ fst ((a ≫ c) ≫ snd (𝟙 W) e) ((b ≫ c) ≫ snd (𝟙 W) e) =
            q ≫ fst ((a ≫ c) ≫ fst (𝟙 W) e) ((b ≫ c) ≫ fst (𝟙 W) e) :=
    ⟨_, ρ, ρ', hρ, hρ', hρf.trans hρf'.symm⟩
  rw [Category.assoc, Category.assoc, hc₂', Category.comp_id, Category.comp_id, Category.assoc,
    Category.assoc, hc₁'] at h
  exact h

/-- **Invariance along equivalences.** -/
theorem exists_trivialSpan_postcomp [Quasicategory B] {X W : Over B}
    (hV : leftFibrations V.hom) (hW : leftFibrations W.hom) (a : X ⟶ V) (b : U ⟶ V) (e : V ⟶ W)
    (he : IsEquivalenceOver V.hom W.hom e.left) :
    ∃ (Q : Over B) (p : Q ⟶ pathFibreProduct a b) (q : Q ⟶ pathFibreProduct (a ≫ e) (b ≫ e)),
      (MorphismProperty.monomorphisms SSet.{u}).rlp p.left ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp q.left :=
  let ⟨Q, p, q, hp, hq, _⟩ := exists_trivialSpan_postcomp_fst hV hW a b e he
  ⟨Q, p, q, hp, hq⟩

/-- **The fibre of the self-intersection of a section.** If `z` becomes after an equivalence `e`
homotopic to a strict section `z'` of a left fibration `φ`, the fibre over `π` of the first
projection of the self-intersection of `z` is linked by trivial fibrations to the
self-intersection of the point of `z'` in the strict fibre of `φ` over `π`. -/
theorem exists_trivialSpan_sectionFibre [Quasicategory B] {W : Over B} (z : U ⟶ V) (e : V ⟶ W)
    (φ : W ⟶ U) (π : T ⟶ U) (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    (hW : leftFibrations W.hom) (hT : (MorphismProperty.monomorphisms SSet.{u}).rlp T.hom)
    (he : IsEquivalenceOver V.hom W.hom e.left) (hφ : leftFibrations φ.left) (z' : U ⟶ W)
    (hz' : z' ≫ φ = 𝟙 U) (hz : AreNaturallyEquivalentOver W.hom (z ≫ e).left z'.left) :
    ∃ (Q : Over B) (p : Q ⟶ pathFibreProduct (fst z z) π)
      (q : Q ⟶ pathFibreProduct (sectionPoint z' φ π hz') (sectionPoint z' φ π hz')),
      (MorphismProperty.monomorphisms SSet.{u}).rlp p.left ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp q.left := by
  -- the fibre of the first projection is the fibre product by paths of `π ≫ z` and `z`
  obtain ⟨m, hm, hm₂, hm₃⟩ := exists_map_fst π z z
  have hsq := isPullback_of_fst π z z hm hm₂ hm₃
  obtain ⟨Q₁, p₁, q₁, -, hp₁, hq₁, -⟩ := exists_trivialSpan_left (f := fst z z) (g := π) m
    (fst (π ≫ z) z) (leftFibrations_hom z z hU hU hV) hU (leftFibrations_fst z z hU hV) hsq hm
  have h₂ := exists_trivialSpan_postcomp hV hW (π ≫ z) z e he
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := hz
  rw [Over.w (z ≫ e)] at hH
  have h₃ := exists_trivialSpan_of_homotopy π (𝟙 U) hW H h₀ (z' := z') h₁ hH
  rw [Category.id_comp, Category.id_comp, ← Category.assoc] at h₃
  exact exists_trivialSpan_trans ⟨Q₁, q₁, p₁, hq₁, hp₁⟩ (exists_trivialSpan_trans h₂
    (exists_trivialSpan_trans h₃ (exists_trivialSpan_strictSection z' φ π hU hW hT hφ hz')))

/-- A span of trivial fibrations gives an equivalence over the base. -/
theorem exists_isEquivalenceOver_of_trivialSpan_section [Quasicategory B] {X Y Q : Over B}
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (p : Q ⟶ X) (q : Q ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p.left)
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q.left) :
    ∃ (e : X ⟶ Y) (σ : X ⟶ Q), IsEquivalenceOver X.hom Y.hom e.left ∧
      σ ≫ p = 𝟙 X ∧ σ ≫ q = e := by
  obtain ⟨σ, -, hσ⟩ := exists_lift_of_rlp_mono hp (⊥ : X.left.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to Q.left) (𝟙 X.left)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨τ, -, hτ⟩ := exists_lift_of_rlp_mono hq (⊥ : Y.left.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to Q.left) (𝟙 Y.left)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨H, hH, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section hp hσ
  obtain ⟨K, hK, hK₀, hK₁, -⟩ := LeftStraighten.exists_contraction_of_section hq hτ
  have hσh : σ ≫ Q.hom = X.hom := by rw [← Over.w p, reassoc_of% hσ]
  have hτh : τ ≫ Q.hom = Y.hom := by rw [← Over.w q, reassoc_of% hτ]
  refine ⟨Over.homMk σ hσh ≫ q, Over.homMk σ hσh, ⟨Over.w _,
    τ ≫ p.left, by rw [Category.assoc, Over.w p, hτh],
    ?_, CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hY) ?_⟩,
    Over.OverMorphism.ext hσ, rfl⟩
  · refine areNaturallyEquivalentOver_of_overHomotopy (T := X) hX (σ ▷ Δ[1] ≫ K ≫ p.left) ?_ ?_ ?_
    · rw [ι₀_comp_assoc, reassoc_of% hK₀, hσ]
    · rw [ι₁_comp_assoc, reassoc_of% hK₁]
      simp
    · rw [Category.assoc, Category.assoc, Over.w p, ← Over.w q, reassoc_of% hK,
        whiskerRight_fst_assoc, Over.w q, hσh]
  · refine areNaturallyEquivalentOver_of_overHomotopy (T := Y) hY (τ ▷ Δ[1] ≫ H ≫ q.left) ?_ ?_ ?_
    · rw [ι₀_comp_assoc, reassoc_of% hH₀, hτ]
    · rw [ι₁_comp_assoc, reassoc_of% hH₁]
      simp
    · rw [Category.assoc, Category.assoc, Over.w q, ← Over.w p, reassoc_of% hH,
        whiskerRight_fst_assoc, Over.w p, hτh]

/-- A span of trivial fibrations gives an equivalence over the base. -/
theorem exists_isEquivalenceOver_of_trivialSpan [Quasicategory B] {X Y Q : Over B}
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (p : Q ⟶ X) (q : Q ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p.left)
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q.left) :
    ∃ e : X ⟶ Y, IsEquivalenceOver X.hom Y.hom e.left :=
  let ⟨e, _, he, _⟩ := exists_isEquivalenceOver_of_trivialSpan_section hX hY p q hp hq
  ⟨e, he⟩

/-- Along a span of trivial fibrations, contractibility over a map to the base passes from one
end to the other. -/
theorem rlp_monomorphisms_pullback_of_trivialSpan {X Y Q : Over B} (p : Q ⟶ X) (q : Q ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p.left)
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q.left) {N : SSet.{u}} (j : N ⟶ B)
    (hY : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd Y.hom j)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd X.hom j) := by
  rintro A K i (_ : Mono i)
  refine ⟨fun {top bot} sq ↦ ?_⟩
  obtain ⟨a, -, ha⟩ := exists_lift_of_rlp_mono hp (⊥ : A.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to Q.left) (top ≫ pullback.fst _ _)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have ha' : a ≫ q.left ≫ Y.hom = (i ≫ bot) ≫ j := by
    rw [Over.w q, ← Over.w p, reassoc_of% ha, pullback.condition, reassoc_of% sq.w]
    simp only [Category.assoc]
  obtain ⟨y, hy, hy'⟩ := exists_lift_of_rlp_mono hY i
    (pullback.lift (a ≫ q.left) (i ≫ bot) (by rw [Category.assoc, ha'])) bot
    (pullback.lift_snd _ _ _)
  obtain ⟨b, hb, hb'⟩ := exists_lift_of_rlp_mono hq i a (y ≫ pullback.fst _ _)
    (by rw [reassoc_of% hy, pullback.lift_fst])
  have hbj : (b ≫ p.left) ≫ X.hom = bot ≫ j := by
    rw [Category.assoc, Over.w p, ← Over.w q, reassoc_of% hb', pullback.condition,
      reassoc_of% hy']
  refine ⟨⟨⟨pullback.lift (b ≫ p.left) bot hbj, ?_, pullback.lift_snd _ _ _⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, reassoc_of% hb, ha]
  · rw [Category.assoc, pullback.lift_snd, sq.w]

/-- The self-intersection of a point is contractible where its target is, up to a trivial
fibration, discrete. -/
theorem rlp_monomorphisms_pullback_self_of_discrete {G : Over B} (z₀ : T ⟶ G)
    (hT : (MorphismProperty.monomorphisms SSet.{u}).rlp T.hom)
    {N D : SSet.{u}} {j : N ⟶ B} {e : pullback G.hom j ⟶ D} {dD : D ⟶ N}
    (hd : IsDiscreteLeftFibration dD) (he : trivialFibrations e)
    (hdD : e ≫ dD = pullback.snd G.hom j) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd (pathFibreProduct z₀ z₀).hom j) := by
  let P := pathFibreProduct z₀ z₀
  have hTj : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd T.hom j) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom j) hT
  obtain ⟨c, -, hc⟩ := exists_lift_of_rlp_mono hTj (⊥ : N.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) (𝟙 N) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨H, hH, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section hTj hc
  let σ : pullback T.hom j ⟶ pullback G.hom j :=
    pullback.lift (pullback.fst _ _ ≫ z₀.left) (pullback.snd _ _)
      (by rw [Category.assoc, Over.w z₀, pullback.condition])
  let pX : pullback P.hom j ⟶ pullback T.hom j :=
    pullback.lift (pullback.fst _ _ ≫ (fst z₀ z₀).left) (pullback.snd _ _)
      (by rw [Category.assoc, Over.w, pullback.condition])
  let pU : pullback P.hom j ⟶ pullback T.hom j :=
    pullback.lift (pullback.fst _ _ ≫ (snd z₀ z₀).left) (pullback.snd _ _)
      (by rw [Category.assoc, Over.w, pullback.condition])
  have hσ : σ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  let F : N ⟶ D := c ≫ σ ≫ e
  have hFd : F ≫ dD = 𝟙 N := by
    simp only [F, Category.assoc, hdD, hσ, hc]
  -- a homotopy into the discrete fibration is constant
  have hF : pullback.snd T.hom j ≫ F = σ ≫ e := by
    have h := hd.cylinder_eq (H ≫ σ ≫ e)
      (h := pullback.snd T.hom j) (by simp only [Category.assoc, hdD, hσ, hH])
    have h' := congrArg (ι₁ ≫ ·) h
    rw [reassoc_of% hH₁, ι₁_fst_assoc, reassoc_of% hH₀] at h'
    exact h'
  have : Mono F := (IsSplitMono.mk' (f := F) ⟨dD, hFd⟩).mono
  exact rlp_monomorphisms_of_discrete (X := T) (U := T) (V := G) (f := z₀) (g := z₀)
    (IsPullback.of_hasPullback G.hom j) (f' := σ) (g' := σ) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback P.hom j) (pX := pX) (pU := pU) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (eX := pullback.snd T.hom j) (eU := pullback.snd T.hom j) (F := F) (G := F) hd
    hF hF hdD hTj hTj he (IsPullback.of_hasPullback T.hom j) (IsPullback.of_hasPullback T.hom j)
    (IsKernelPair.id_of_mono F) (e := pullback.snd P.hom j) (by simp [pX, pullback.lift_snd])
    (by simp [pU, pullback.lift_snd])

end InfinityCat.pathFibreProduct
