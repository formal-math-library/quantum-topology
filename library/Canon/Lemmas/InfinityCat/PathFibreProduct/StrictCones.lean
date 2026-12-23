import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.TangleGeneral.Fibration.Deformation

/-!
# Strict pullbacks along left fibrations and fibre products by paths

A left fibration between trivial fibrations over a common base is a trivial fibration, as a
homotopy between two lifts can be lifted from its start.  So, for a left fibration between left
fibrations over `B`, restriction of vertical paths to either end is a trivial fibration.  Hence a
strict pullback along a left fibration, on either side, compares with the fibre product by paths by
a span of trivial fibrations, of which the first has a section.

## Main results

* `SSet.leftFibrations.rlp_monomorphisms_of_comp_eq`: the two out of three property.
* `InfinityCat.pathFibreProduct.exists_trivialSpan_left`,
  `InfinityCat.pathFibreProduct.exists_trivialSpan_right`: the spans.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet
open MorphismProperty SSet.modelCategoryQuillen

noncomputable section

namespace SSet

/-- A left fibration between trivial fibrations over a common base is a trivial fibration. -/
theorem leftFibrations.rlp_monomorphisms_of_comp_eq {X Y T : SSet.{u}} {φ : X ⟶ Y} {q : Y ⟶ T}
    {p : X ⟶ T} (hφ : leftFibrations φ) (h : φ ≫ q = p)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp φ := by
  rintro M N i (hi : Mono i)
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have := hp i hi
  have sq₀ : CommSq top i p (bot ≫ q) := ⟨by rw [← h, reassoc_of% sq.w]⟩
  obtain ⟨G, hG₀, hG₁, -, hGi⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms hq i
    (sq₀.lift ≫ φ) bot (by rw [sq₀.fac_left_assoc, sq.w])
    (by rw [Category.assoc, h, sq₀.fac_right])
  obtain ⟨L, hL, hLu, -⟩ := hφ.exists_homotopy_lift i G (fst _ _ ≫ top) sq₀.lift
    (by rw [hGi, sq₀.fac_left_assoc, Category.assoc]) hG₀.symm
    (by rw [sq₀.fac_left, ι₀_fst_assoc])
  refine ⟨⟨⟨ι₁ ≫ L, ?_, by rw [Category.assoc, hL, hG₁]⟩⟩⟩
  rw [← ι₁_comp_assoc, hLu, ι₁_fst_assoc]

namespace VerticalPath

variable {E E' B : SSet.{u}} {p : E ⟶ B} {p' : E' ⟶ B} (φ : E ⟶ E') (hφ : φ ≫ p' = p)

/-- The image of a family of vertical paths. -/
def map : VerticalPath p ⟶ VerticalPath p' :=
  curry p' (ev p ≫ φ) (h := proj p) (by rw [Category.assoc, hφ, ev_comp])

/-- The evaluation of an image of paths. -/
@[reassoc]
theorem map_ev : map φ hφ ▷ Δ[1] ≫ ev p' = ev p ≫ φ :=
  whiskerRight_curry_ev _ _ _

/-- The image of a path starts at the image of its start. -/
@[reassoc]
theorem map_source : map φ hφ ≫ source p' = source p ≫ φ := by
  rw [comp_source, map_ev, source, Category.assoc]

/-- The image of a path ends at the image of its end. -/
@[reassoc]
theorem map_target : map φ hφ ≫ target p' = target p ≫ φ := by
  rw [comp_target, map_ev, target, Category.assoc]

/-- The image of a constant path is constant. -/
theorem refl_map : VerticalPath.refl p ≫ map φ hφ = φ ≫ VerticalPath.refl p' := by
  apply hom_ext p'
  rw [comp_whiskerRight_assoc, map_ev, comp_whiskerRight_assoc, VerticalPath.refl,
    VerticalPath.refl, whiskerRight_curry_ev, ← Category.assoc, whiskerRight_curry_ev,
    whiskerRight_fst]

/-- A vertical path has a lift along a left fibration with a given end and a given restriction
along a left horn inclusion. -/
theorem exists_lift_end (hf : leftFibrations φ) (e : Fin 2) {Z W : SSet.{u}} {j : Z ⟶ W}
    (hj : leftHornInclusions j) (top : Z ⟶ VerticalPath p) (G : W ⟶ VerticalPath p') (b : W ⟶ E)
    (hG : top ≫ map φ hφ = j ≫ G)
    (hb : lift (𝟙 Z) (const (stdSimplex.obj₀Equiv.symm e)) ≫ top ▷ Δ[1] ≫ ev p = j ≫ b)
    (hGb : lift (𝟙 W) (const (stdSimplex.obj₀Equiv.symm e)) ≫ G ▷ Δ[1] ≫ ev p' = b ≫ φ) :
    ∃ L : W ⟶ VerticalPath p, j ≫ L = top ∧ L ≫ map φ hφ = G ∧
      lift (𝟙 W) (const (stdSimplex.obj₀Equiv.symm e)) ≫ L ▷ Δ[1] ≫ ev p = b := by
  let c : (Δ[0] : SSet.{u}) ⟶ Δ[1] := const (stdSimplex.obj₀Equiv.symm e)
  have : Mono c := stdSimplex.isTerminalObj₀.mono_from c
  have hc : ∀ T : SSet.{u}, c ▷ T ≫ (β_ Δ[1] T).hom =
      snd Δ[0] T ≫ lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm e)) := fun T ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [c]
  obtain ⟨L, hL, hLu, hLv⟩ := hf.exists_lift_pushoutProduct c j
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj))
    ((β_ _ _).hom ≫ G ▷ Δ[1] ≫ ev p') (snd _ _ ≫ b) ((β_ _ _).hom ≫ top ▷ Δ[1] ≫ ev p)
    (by rw [Category.assoc, ← hGb, ← Category.assoc (c ▷ W), hc, Category.assoc])
    (by
      rw [Category.assoc, Category.assoc, ← map_ev φ hφ, ← comp_whiskerRight_assoc, hG,
        comp_whiskerRight_assoc, ← BraidedCategory.braiding_naturality_right_assoc])
    (by
      rw [← Category.assoc (c ▷ Z), hc, Category.assoc, hb, whiskerLeft_snd_assoc])
  have hLp : ((β_ W Δ[1]).hom ≫ L) ≫ p = fst _ _ ≫ G ≫ proj p' := by
    rw [← hφ, Category.assoc, reassoc_of% hL, ev_comp, whiskerRight_fst_assoc,
      SymmetricCategory.symmetry_assoc]
  refine ⟨curry p ((β_ _ _).hom ≫ L) hLp, hom_ext p ?_, hom_ext p' ?_, ?_⟩
  · rw [comp_whiskerRight_assoc, whiskerRight_curry_ev,
      BraidedCategory.braiding_naturality_left_assoc, hLv, SymmetricCategory.symmetry_assoc]
  · rw [comp_whiskerRight_assoc, map_ev, ← Category.assoc, whiskerRight_curry_ev, Category.assoc,
      hL, SymmetricCategory.symmetry_assoc]
  · rw [whiskerRight_curry_ev]
    have e' : lift (𝟙 W) (const (stdSimplex.obj₀Equiv.symm e)) ≫ (β_ W Δ[1]).hom =
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ c ▷ W := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [c]
      · simp
    rw [← Category.assoc, e', Category.assoc, hLu, lift_snd_assoc, Category.id_comp]

/-- Vertical paths in `E` are trivially fibred over their images and their sources, for a left
fibration `φ` of left fibrations. -/
theorem rlp_monomorphisms_map_source (hp : leftFibrations p) (hp' : leftFibrations p')
    (hf : leftFibrations φ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Limits.pullback.lift (map φ hφ) (source p) (map_source φ hφ) :
        VerticalPath p ⟶ Limits.pullback (source p') φ) := by
  refine leftFibrations.rlp_monomorphisms_of_comp_eq ?_ (pullback.lift_snd _ _ _)
    hp.rlp_monomorphisms_source
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hp'.rlp_monomorphisms_source)
  intro Z W j hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  obtain ⟨L, hL, hLm, hLb⟩ := exists_lift_end φ hφ hf 0 hj top (bot ≫ pullback.fst _ _)
    (bot ≫ pullback.snd _ _)
    (by rw [← pullback.lift_fst (map φ hφ) (source p) (map_source φ hφ), reassoc_of% sq.w])
    ((comp_source p top).symm.trans (by
      rw [← pullback.lift_snd (map φ hφ) (source p) (map_source φ hφ), reassoc_of% sq.w]))
    ((comp_source p' _).symm.trans (by simp [pullback.condition]))
  refine ⟨⟨⟨L, hL, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, pullback.lift_fst, hLm]
  · rw [Category.assoc, pullback.lift_snd, comp_source]
    exact hLb

/-- Vertical paths in `E` are trivially fibred over their images and their targets, for a left
fibration `φ` of left fibrations. -/
theorem rlp_monomorphisms_map_target (hp : leftFibrations p) (hp' : leftFibrations p')
    (hf : leftFibrations φ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Limits.pullback.lift (map φ hφ) (target p) (map_target φ hφ) :
        VerticalPath p ⟶ Limits.pullback (target p') φ) := by
  refine leftFibrations.rlp_monomorphisms_of_comp_eq ?_ (pullback.lift_snd _ _ _)
    hp.rlp_monomorphisms_target
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hp'.rlp_monomorphisms_target)
  intro Z W j hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  obtain ⟨L, hL, hLm, hLb⟩ := exists_lift_end φ hφ hf 1 hj top (bot ≫ pullback.fst _ _)
    (bot ≫ pullback.snd _ _)
    (by rw [← pullback.lift_fst (map φ hφ) (target p) (map_target φ hφ), reassoc_of% sq.w])
    ((comp_target p top).symm.trans (by
      rw [← pullback.lift_snd (map φ hφ) (target p) (map_target φ hφ), reassoc_of% sq.w]))
    ((comp_target p' _).symm.trans (by simp [pullback.condition]))
  refine ⟨⟨⟨L, hL, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, pullback.lift_fst, hLm]
  · rw [Category.assoc, pullback.lift_snd, comp_target]
    exact hLb

end VerticalPath

end SSet

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {T X U V : Over B} {f : X ⟶ V} {g : U ⟶ V} (a : T ⟶ X) (b : T ⟶ U)

/-- Along a left fibration `f` a strict pullback compares with the fibre product by paths by a
span of trivial fibrations, the first with a section. -/
theorem exists_trivialSpan_left (hX : leftFibrations X.hom) (hV : leftFibrations V.hom)
    (hf : leftFibrations f.left) (h : IsPullback a.left b.left f.left g.left)
    (w : a ≫ f = b ≫ g) :
    ∃ (Q : Over B) (p : Q ⟶ T) (q : Q ⟶ pathFibreProduct f g) (s : T ⟶ Q),
      (MorphismProperty.monomorphisms SSet.{u}).rlp p.left ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp q.left ∧
      s ≫ p = 𝟙 T ∧ s ≫ q = lift a b w := by
  let m := VerticalPath.map f.left (Over.w f)
  let F := pullback.fst a.left (VerticalPath.target X.hom)
  let S := pullback.snd a.left (VerticalPath.target X.hom)
  have hFS : F ≫ a.left = S ≫ VerticalPath.target X.hom := pullback.condition
  have w₁ : (S ≫ VerticalPath.source X.hom) ≫ X.hom = (F ≫ b.left) ≫ U.hom := by
    rw [Category.assoc, Category.assoc, Over.w b, VerticalPath.source_comp,
      ← VerticalPath.target_comp, ← reassoc_of% hFS, Over.w a]
  let Q : Over B := Over.mk (F ≫ T.hom)
  let p : Q ⟶ T := Over.homMk F rfl
  let q₀ : pullback a.left (VerticalPath.target X.hom) ⟶
      pullback (imagesOfPair f g) (VerticalPath.ends V.hom) :=
    pullback.lift (pullback.lift (S ≫ VerticalPath.source X.hom) (F ≫ b.left) w₁)
        (S ≫ m) (by
          apply pullback.hom_ext
          · simp only [imagesOfPair, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
              VerticalPath.ends_fst, m, VerticalPath.map_source]
          · simp only [imagesOfPair, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
              VerticalPath.ends_snd, m, VerticalPath.map_target]
            rw [← h.w, reassoc_of% hFS])
  let q : Q ⟶ pathFibreProduct f g := Over.homMk q₀
      (by
        change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom ≫ X.hom = F ≫ T.hom
        rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, w₁, Category.assoc, Over.w b])
  let s : T ⟶ Q := Over.homMk (pullback.lift (𝟙 _) (a.left ≫ VerticalPath.refl X.hom) (by
      rw [Category.id_comp, Category.assoc, VerticalPath.refl_target, Category.comp_id])) (by
    change pullback.lift _ _ _ ≫ F ≫ T.hom = T.hom
    rw [pullback.lift_fst_assoc, Category.id_comp])
  refine ⟨Q, p, q, s, MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
    hX.rlp_monomorphisms_target, ?_, Over.OverMorphism.ext (pullback.lift_fst _ _ _), ?_⟩
  · change (MorphismProperty.monomorphisms SSet.{u}).rlp q₀
    intro M N i hi
    refine ⟨fun {top bot} sq ↦ ?_⟩
    let γ₀ := bot ≫ pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom)
    let x₀ := bot ≫ pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom) ≫
      pullback.fst X.hom U.hom
    let u₀ := bot ≫ pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom) ≫
      pullback.snd X.hom U.hom
    have hb₁ : γ₀ ≫ VerticalPath.target V.hom = u₀ ≫ g.left := by
      simp only [γ₀, u₀, Category.assoc]
      rw [← VerticalPath.ends_snd, ← pullback.condition_assoc,
        show imagesOfPair f g ≫ pullback.snd V.hom V.hom = _ from pullback.lift_snd _ _ _]
    have hb₀ : γ₀ ≫ VerticalPath.source V.hom = x₀ ≫ f.left := by
      simp only [γ₀, x₀, Category.assoc]
      rw [← VerticalPath.ends_fst, ← pullback.condition_assoc,
        show imagesOfPair f g ≫ pullback.fst V.hom V.hom = _ from pullback.lift_fst _ _ _]
    have := VerticalPath.rlp_monomorphisms_map_source f.left (Over.w f) hX hV hf i hi
    have hq₁ : q₀ ≫ pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom) = S ≫ m :=
      pullback.lift_snd _ _ _
    have hq₂ : q₀ ≫ pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom) =
        pullback.lift (S ≫ VerticalPath.source X.hom) (F ≫ b.left) w₁ :=
      pullback.lift_fst _ _ _
    have sq' : CommSq (top ≫ S) i
        (pullback.lift m (VerticalPath.source X.hom) (VerticalPath.map_source _ _))
        (pullback.lift γ₀ x₀ hb₀) := ⟨by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, γ₀, ← hq₁, reassoc_of% sq.w]
      · simp only [Category.assoc, pullback.lift_snd, x₀, ← reassoc_of% sq.w,
          reassoc_of% hq₂, pullback.lift_fst]⟩
    have hm : sq'.lift ≫ m = γ₀ := by
      have e := congrArg (· ≫ pullback.fst _ _) sq'.fac_right
      simpa only [Category.assoc, pullback.lift_fst] using e
    have ht : sq'.lift ≫ VerticalPath.source X.hom = x₀ := by
      have e := congrArg (· ≫ pullback.snd _ _) sq'.fac_right
      simpa only [Category.assoc, pullback.lift_snd] using e
    have hw : (sq'.lift ≫ VerticalPath.target X.hom) ≫ f.left = u₀ ≫ g.left := by
      refine Eq.trans ?_ ((congrArg (· ≫ VerticalPath.target V.hom) hm).trans hb₁)
      rw [Category.assoc, Category.assoc, VerticalPath.map_target]
    let t := h.lift (sq'.lift ≫ VerticalPath.target X.hom) u₀ hw
    refine ⟨⟨⟨pullback.lift t sq'.lift (h.lift_fst _ _ _), ?_, ?_⟩⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        apply h.hom_ext
        · simp only [t, Category.assoc, h.lift_fst, sq'.fac_left_assoc]
          rw [hFS]
        · simp only [t, Category.assoc, h.lift_snd, u₀]
          rw [← reassoc_of% sq.w, reassoc_of% hq₂, pullback.lift_snd]
      · rw [Category.assoc, pullback.lift_snd, sq'.fac_left]
    · change pullback.lift t sq'.lift _ ≫ q₀ = bot
      apply pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
      · rw [Category.assoc, Category.assoc, reassoc_of% hq₂, pullback.lift_fst,
          pullback.lift_snd_assoc, ht]
        exact (Category.assoc _ _ _).symm
      · rw [Category.assoc, Category.assoc, reassoc_of% hq₂, pullback.lift_snd,
          pullback.lift_fst_assoc, h.lift_snd]
        exact (Category.assoc _ _ _).symm
      · rw [Category.assoc, hq₁, pullback.lift_snd_assoc, hm]
  · refine Over.OverMorphism.ext ?_
    change pullback.lift _ _ _ ≫ pullback.lift _ _ _ =
      pullback.lift (pullback.lift a.left b.left _) _ _
    apply pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
        pullback.lift_snd_assoc, Category.assoc, VerticalPath.refl_source, Category.comp_id]
      exact ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)).symm.trans
        (Category.assoc _ _ _).symm
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
        pullback.lift_fst_assoc, Category.id_comp]
      exact ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)).symm.trans
        (Category.assoc _ _ _).symm
    · simp only [Category.assoc, pullback.lift_snd, S, m, pullback.lift_snd_assoc]
      rw [VerticalPath.refl_map]
      exact (Category.assoc _ _ _).symm

/-- Along a left fibration `g` a strict pullback compares with the fibre product by paths by a
span of trivial fibrations, the first with a section. -/
theorem exists_trivialSpan_right (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    (hg : leftFibrations g.left) (h : IsPullback a.left b.left f.left g.left)
    (w : a ≫ f = b ≫ g) :
    ∃ (Q : Over B) (p : Q ⟶ T) (q : Q ⟶ pathFibreProduct f g) (s : T ⟶ Q),
      (MorphismProperty.monomorphisms SSet.{u}).rlp p.left ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp q.left ∧
      s ≫ p = 𝟙 T ∧ s ≫ q = lift a b w := by
  let m := VerticalPath.map g.left (Over.w g)
  let F := pullback.fst b.left (VerticalPath.source U.hom)
  let S := pullback.snd b.left (VerticalPath.source U.hom)
  have hFS : F ≫ b.left = S ≫ VerticalPath.source U.hom := pullback.condition
  have w₁ : (F ≫ a.left) ≫ X.hom = (S ≫ VerticalPath.target U.hom) ≫ U.hom := by
    rw [Category.assoc, Category.assoc, Over.w a, VerticalPath.target_comp,
      ← VerticalPath.source_comp, ← reassoc_of% hFS, Over.w b]
  let Q : Over B := Over.mk (F ≫ T.hom)
  let p : Q ⟶ T := Over.homMk F rfl
  let q₀ : pullback b.left (VerticalPath.source U.hom) ⟶
      pullback (imagesOfPair f g) (VerticalPath.ends V.hom) :=
    pullback.lift (pullback.lift (F ≫ a.left) (S ≫ VerticalPath.target U.hom) w₁)
        (S ≫ m) (by
          apply pullback.hom_ext
          · simp only [imagesOfPair, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
              VerticalPath.ends_fst, m, VerticalPath.map_source]
            rw [h.w, reassoc_of% hFS]
          · simp only [imagesOfPair, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
              VerticalPath.ends_snd, m, VerticalPath.map_target])
  let q : Q ⟶ pathFibreProduct f g := Over.homMk q₀
      (by
        change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom ≫ X.hom = F ≫ T.hom
        rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc, Over.w a])
  let s : T ⟶ Q := Over.homMk (pullback.lift (𝟙 _) (b.left ≫ VerticalPath.refl U.hom) (by
      rw [Category.id_comp, Category.assoc, VerticalPath.refl_source, Category.comp_id])) (by
    change pullback.lift _ _ _ ≫ F ≫ T.hom = T.hom
    rw [pullback.lift_fst_assoc, Category.id_comp])
  refine ⟨Q, p, q, s, MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
    hU.rlp_monomorphisms_source, ?_, Over.OverMorphism.ext (pullback.lift_fst _ _ _), ?_⟩
  · change (MorphismProperty.monomorphisms SSet.{u}).rlp q₀
    intro M N i hi
    refine ⟨fun {top bot} sq ↦ ?_⟩
    let γ₀ := bot ≫ pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom)
    let x₀ := bot ≫ pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom) ≫
      pullback.fst X.hom U.hom
    let u₀ := bot ≫ pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom) ≫
      pullback.snd X.hom U.hom
    have hb₁ : γ₀ ≫ VerticalPath.target V.hom = u₀ ≫ g.left := by
      simp only [γ₀, u₀, Category.assoc]
      rw [← VerticalPath.ends_snd, ← pullback.condition_assoc,
        show imagesOfPair f g ≫ pullback.snd V.hom V.hom = _ from pullback.lift_snd _ _ _]
    have hb₀ : γ₀ ≫ VerticalPath.source V.hom = x₀ ≫ f.left := by
      simp only [γ₀, x₀, Category.assoc]
      rw [← VerticalPath.ends_fst, ← pullback.condition_assoc,
        show imagesOfPair f g ≫ pullback.fst V.hom V.hom = _ from pullback.lift_fst _ _ _]
    have := VerticalPath.rlp_monomorphisms_map_target g.left (Over.w g) hU hV hg i hi
    have hq₁ : q₀ ≫ pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom) = S ≫ m :=
      pullback.lift_snd _ _ _
    have hq₂ : q₀ ≫ pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom) =
        pullback.lift (F ≫ a.left) (S ≫ VerticalPath.target U.hom) w₁ :=
      pullback.lift_fst _ _ _
    have sq' : CommSq (top ≫ S) i
        (pullback.lift m (VerticalPath.target U.hom) (VerticalPath.map_target _ _))
        (pullback.lift γ₀ u₀ hb₁) := ⟨by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, γ₀, ← hq₁, reassoc_of% sq.w]
      · simp only [Category.assoc, pullback.lift_snd, u₀, ← reassoc_of% sq.w,
          reassoc_of% hq₂]⟩
    have hm : sq'.lift ≫ m = γ₀ := by
      have e := congrArg (· ≫ pullback.fst _ _) sq'.fac_right
      simpa only [Category.assoc, pullback.lift_fst] using e
    have ht : sq'.lift ≫ VerticalPath.target U.hom = u₀ := by
      have e := congrArg (· ≫ pullback.snd _ _) sq'.fac_right
      simpa only [Category.assoc, pullback.lift_snd] using e
    have hw : x₀ ≫ f.left = (sq'.lift ≫ VerticalPath.source U.hom) ≫ g.left := by
      refine hb₀.symm.trans ((congrArg (· ≫ VerticalPath.source V.hom) hm).symm.trans ?_)
      rw [Category.assoc, VerticalPath.map_source, Category.assoc]
    let t := h.lift x₀ (sq'.lift ≫ VerticalPath.source U.hom) hw
    refine ⟨⟨⟨pullback.lift t sq'.lift (h.lift_snd _ _ _), ?_, ?_⟩⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        apply h.hom_ext
        · simp only [t, Category.assoc, h.lift_fst, x₀]
          rw [← reassoc_of% sq.w, reassoc_of% hq₂, pullback.lift_fst]
        · simp only [t, Category.assoc, h.lift_snd, sq'.fac_left_assoc]
          rw [hFS]
      · rw [Category.assoc, pullback.lift_snd, sq'.fac_left]
    · change pullback.lift t sq'.lift _ ≫ q₀ = bot
      apply pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
      · rw [Category.assoc, Category.assoc, reassoc_of% hq₂, pullback.lift_fst,
          pullback.lift_fst_assoc, h.lift_fst]
        exact (Category.assoc _ _ _).symm
      · rw [Category.assoc, Category.assoc, reassoc_of% hq₂, pullback.lift_snd,
          pullback.lift_snd_assoc, ht]
        exact (Category.assoc _ _ _).symm
      · rw [Category.assoc, hq₁, pullback.lift_snd_assoc, hm]
  · refine Over.OverMorphism.ext ?_
    change pullback.lift _ _ _ ≫ pullback.lift _ _ _ =
      pullback.lift (pullback.lift a.left b.left _) _ _
    apply pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, Category.id_comp]
      exact ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)).symm.trans
        (Category.assoc _ _ _).symm
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.assoc, VerticalPath.refl_target, Category.comp_id]
      exact ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)).symm.trans
        (Category.assoc _ _ _).symm
    · simp only [Category.assoc, pullback.lift_snd, S, m, pullback.lift_snd_assoc]
      rw [VerticalPath.refl_map, ← h.w_assoc]
      exact (Category.assoc _ _ _).symm

end InfinityCat.pathFibreProduct
