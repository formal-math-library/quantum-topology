import Canon.Lemmas.InfinityCat.PathFibreProduct.StrictCones
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration

/-!
# Invariance of fibre products by paths

For left fibrations over a base, a map of vertical paths to their images and their ends along a
left fibration is a left fibration, and a trivial fibration if the map is one.  So fibre products
by paths are sent to each other by trivial fibrations along trivial fibrations of their targets,
and, applied to vertical paths, are linked by spans of trivial fibrations along homotopic maps.

## Main results

* `InfinityCat.pathFibreProduct.exists_rlp_postcomp`
* `InfinityCat.pathFibreProduct.exists_trivialSpan_of_homotopy`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet
open MorphismProperty SSet.modelCategoryQuillen

noncomputable section

namespace SSet

/-- A trivial fibration is a left fibration. -/
theorem leftFibrations.of_rlp_monomorphisms {X Y : SSet.{u}} {t : X ⟶ Y}
    (ht : (monomorphisms SSet.{u}).rlp t) : leftFibrations t := by
  rintro _ _ _ ⟨i, hi⟩
  exact ht _ (monomorphisms.infer_property _)

/-- Spans of trivial fibrations over a base compose. -/
theorem exists_trivialSpan_trans {B : SSet.{u}} {X Y Z : Over B}
    (h₁ : ∃ (Q : Over B) (p : Q ⟶ X) (q : Q ⟶ Y),
      (monomorphisms SSet.{u}).rlp p.left ∧ (monomorphisms SSet.{u}).rlp q.left)
    (h₂ : ∃ (Q : Over B) (p : Q ⟶ Y) (q : Q ⟶ Z),
      (monomorphisms SSet.{u}).rlp p.left ∧ (monomorphisms SSet.{u}).rlp q.left) :
    ∃ (Q : Over B) (p : Q ⟶ X) (q : Q ⟶ Z),
      (monomorphisms SSet.{u}).rlp p.left ∧ (monomorphisms SSet.{u}).rlp q.left := by
  obtain ⟨Q, p, q, hp, hq⟩ := h₁
  obtain ⟨Q', p', q', hp', hq'⟩ := h₂
  let sq := IsPullback.of_hasPullback q.left p'.left
  refine ⟨Over.mk (pullback.fst q.left p'.left ≫ Q.hom),
    Over.homMk (pullback.fst q.left p'.left ≫ p.left)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w p))),
    Over.homMk (pullback.snd q.left p'.left ≫ q'.left) (by
      change (_ ≫ q'.left) ≫ Z.hom = pullback.fst _ _ ≫ Q.hom
      rw [Category.assoc, Over.w q', ← Over.w p', ← Over.w q, pullback.condition_assoc]),
    ?_, ?_⟩
  · exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (MorphismProperty.of_isPullback sq.flip hp') hp
  · exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (MorphismProperty.of_isPullback sq hq) hq'

namespace VerticalPath

variable {E E' B : SSet.{u}} {p : E ⟶ B} {p' : E' ⟶ B} (φ : E ⟶ E') (hφ : φ ≫ p' = p)

/-- The image of a pair of points over the base. -/
def endsMap : Limits.pullback p p ⟶ Limits.pullback p' p' :=
  Limits.pullback.lift (pullback.fst p p ≫ φ) (pullback.snd p p ≫ φ)
    (by rw [Category.assoc, Category.assoc, hφ, pullback.condition])

@[reassoc (attr := simp)]
theorem endsMap_fst : endsMap φ hφ ≫ pullback.fst p' p' = pullback.fst p p ≫ φ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem endsMap_snd : endsMap φ hφ ≫ pullback.snd p' p' = pullback.snd p p ≫ φ :=
  pullback.lift_snd _ _ _

/-- The images of the ends of a vertical path are the ends of its image. -/
@[reassoc]
theorem map_ends : map φ hφ ≫ ends p' = ends p ≫ endsMap φ hφ := by
  apply pullback.hom_ext <;> simp [map_source, map_target]

/-- Vertical paths are a left fibration over their images and their ends, for a left fibration
`φ`. -/
theorem leftFibrations_map_ends (hf : leftFibrations φ) :
    leftFibrations (Limits.pullback.lift (map φ hφ) (ends p) (map_ends φ hφ) :
      VerticalPath p ⟶ Limits.pullback (ends p') (endsMap φ hφ)) := by
  intro Z W j hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let i : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := ∂Δ[1].ι
  let G := bot ≫ pullback.fst _ _
  let f := bot ≫ pullback.snd _ _ ≫ pullback.fst p p
  let g := bot ≫ pullback.snd _ _ ≫ pullback.snd p p
  have hG₀ : G ≫ source p' = f ≫ φ := by
    simp [G, f, ← ends_fst, pullback.condition_assoc]
  have hG₁ : G ≫ target p' = g ≫ φ := by
    simp [G, g, ← ends_snd, pullback.condition_assoc]
  let u' : W ⊗ (∂Δ[1] : SSet.{u}) ⟶ E :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      Eventual.endsDesc (Z := Δ[0]) (fst W _ ≫ f) (fst W _ ≫ g)
  have hend : ∀ ε, Eventual.endIncl W ε ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
      lift (𝟙 W) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        Eventual.endIncl W ε ▷ Δ[0] := fun ε ↦ rfl
  have hu₀ : Eventual.endIncl W 0 ≫ u' = f := by
    rw [← Category.assoc, hend, Category.assoc, Eventual.endIncl_zero_endsDesc, lift_fst_assoc,
      Category.id_comp]
  have hu₁ : Eventual.endIncl W 1 ≫ u' = g := by
    rw [← Category.assoc, hend, Category.assoc, Eventual.endIncl_one_endsDesc, lift_fst_assoc,
      Category.id_comp]
  have hu' : u' ≫ φ = (W ◁ i) ≫ G ▷ Δ[1] ≫ ev p' := by
    apply Eventual.ends_hom_ext'
    intro ε
    fin_cases ε
    · change Eventual.endIncl W 0 ≫ _ = Eventual.endIncl W 0 ≫ _
      rw [reassoc_of% hu₀, ← Category.assoc (Eventual.endIncl W 0),
        (Eventual.endIncl_whiskerLeft W).1, ← comp_source, hG₀]
    · change Eventual.endIncl W 1 ≫ _ = Eventual.endIncl W 1 ≫ _
      rw [reassoc_of% hu₁, ← Category.assoc (Eventual.endIncl W 1),
        (Eventual.endIncl_whiskerLeft W).2, ← comp_target, hG₁]
  have hm : top ≫ map φ hφ = j ≫ G := by
    simpa [G, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) sq.w
  have hf' : top ≫ source p = j ≫ f := by
    simpa [f, pullback.lift_snd_assoc] using congrArg (· ≫ pullback.snd _ _ ≫ pullback.fst p p) sq.w
  have hg' : top ≫ target p = j ≫ g := by
    simpa [g, pullback.lift_snd_assoc] using congrArg (· ≫ pullback.snd _ _ ≫ pullback.snd p p) sq.w
  have hzu : (Z ◁ i) ≫ (top ▷ Δ[1]) ≫ ev p = (j ▷ _) ≫ u' := by
    apply Eventual.ends_hom_ext'
    intro ε
    fin_cases ε
    · change Eventual.endIncl Z 0 ≫ _ = Eventual.endIncl Z 0 ≫ _
      rw [← Category.assoc, (Eventual.endIncl_whiskerLeft Z).1, ← comp_source, hf',
        reassoc_of% (show Eventual.endIncl Z 0 ≫ j ▷ (∂Δ[1] : SSet.{u}) =
          j ≫ Eventual.endIncl W 0 from rfl), hu₀]
    · change Eventual.endIncl Z 1 ≫ _ = Eventual.endIncl Z 1 ≫ _
      rw [← Category.assoc, (Eventual.endIncl_whiskerLeft Z).2, ← comp_target, hg',
        reassoc_of% (show Eventual.endIncl Z 1 ≫ j ▷ (∂Δ[1] : SSet.{u}) =
          j ≫ Eventual.endIncl W 1 from rfl), hu₁]
  obtain ⟨L, hL, hLu, hLv⟩ := hf.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj))
    ((β_ _ _).hom ≫ G ▷ Δ[1] ≫ ev p') ((β_ _ _).hom ≫ u') ((β_ _ _).hom ≫ top ▷ Δ[1] ≫ ev p)
    (by rw [Category.assoc, hu', ← BraidedCategory.braiding_naturality_left_assoc])
    (by
      rw [Category.assoc, Category.assoc, ← map_ev φ hφ, ← comp_whiskerRight_assoc, hm,
        comp_whiskerRight_assoc, ← BraidedCategory.braiding_naturality_right_assoc])
    (by
      rw [BraidedCategory.braiding_naturality_left_assoc, hzu,
        BraidedCategory.braiding_naturality_right_assoc])
  have hLp : ((β_ W Δ[1]).hom ≫ L) ≫ p = fst _ _ ≫ G ≫ proj p' := by
    rw [← hφ, Category.assoc, reassoc_of% hL, ev_comp, whiskerRight_fst_assoc,
      SymmetricCategory.symmetry_assoc]
  refine ⟨⟨⟨curry p ((β_ _ _).hom ≫ L) hLp, ?_, ?_⟩⟩⟩
  · apply hom_ext p
    rw [comp_whiskerRight_assoc, whiskerRight_curry_ev,
      BraidedCategory.braiding_naturality_left_assoc, hLv, SymmetricCategory.symmetry_assoc]
  · have hLu' : (W ◁ i) ≫ (β_ W Δ[1]).hom ≫ L = u' := by
      rw [BraidedCategory.braiding_naturality_right_assoc, hLu, SymmetricCategory.symmetry_assoc]
    apply pullback.hom_ext (hom_ext p' ?_) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, comp_whiskerRight_assoc, map_ev, ← Category.assoc,
        whiskerRight_curry_ev, Category.assoc, hL, SymmetricCategory.symmetry_assoc]
    · refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)))).trans
          (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ends_fst p))).trans ?_
      rw [comp_source, whiskerRight_curry_ev, ← (Eventual.endIncl_whiskerLeft W).1,
        Category.assoc, hLu', hu₀]
    · refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)))).trans
          (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ends_snd p))).trans ?_
      rw [comp_target, whiskerRight_curry_ev, ← (Eventual.endIncl_whiskerLeft W).2,
        Category.assoc, hLu', hu₁]

/-- Vertical paths are trivially fibred over their images and their ends, for a trivial
fibration `φ` of left fibrations. -/
theorem rlp_monomorphisms_map_ends (hp : leftFibrations p) (hp' : leftFibrations p')
    (hf : (monomorphisms SSet.{u}).rlp φ) :
    (monomorphisms SSet.{u}).rlp (Limits.pullback.lift (map φ hφ) (ends p) (map_ends φ hφ) :
      VerticalPath p ⟶ Limits.pullback (ends p') (endsMap φ hφ)) := by
  have hpairs : (monomorphisms SSet.{u}).rlp
      (endsMap φ hφ) := by
    rintro M N i (_ : Mono i)
    refine ⟨fun {top bot} sq ↦ ?_⟩
    obtain ⟨a, ha, ha'⟩ := InfinityCat.exists_lift_of_rlp_mono hf i (top ≫ pullback.fst p p)
      (bot ≫ pullback.fst p' p')
      (by simpa using congrArg (· ≫ pullback.fst p' p') sq.w)
    obtain ⟨b, hb, hb'⟩ := InfinityCat.exists_lift_of_rlp_mono hf i (top ≫ pullback.snd p p)
      (bot ≫ pullback.snd p' p')
      (by simpa using congrArg (· ≫ pullback.snd p' p') sq.w)
    have hab : a ≫ p = b ≫ p := by
      rw [← hφ, reassoc_of% ha', reassoc_of% hb', pullback.condition]
    refine ⟨⟨⟨pullback.lift a b hab, ?_, ?_⟩⟩⟩
    · exact pullback.hom_ext (by simpa [pullback.lift_fst] using ha)
        (by simpa [pullback.lift_snd] using hb)
    · exact pullback.hom_ext (by simpa [pullback.lift_fst_assoc] using ha')
        (by simpa [pullback.lift_snd_assoc] using hb')
  refine (leftFibrations_map_ends φ hφ (.of_rlp_monomorphisms hf)).rlp_monomorphisms_of_comp_eq
    (q := pullback.fst _ _ ≫ source p') (p := source p ≫ φ) ?_
    ((monomorphisms SSet.{u}).rlp.comp_mem _ _ hp.rlp_monomorphisms_source hf)
    ((monomorphisms SSet.{u}).rlp.comp_mem _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip hpairs)
      hp'.rlp_monomorphisms_source)
  rw [pullback.lift_fst_assoc, map_source]

/-- The ends of the vertical paths of a trivial fibration form a trivial fibration. -/
theorem rlp_monomorphisms_ends (hp : (monomorphisms SSet.{u}).rlp p) :
    (monomorphisms SSet.{u}).rlp (ends p) := by
  have hp' := leftFibrations.of_rlp_monomorphisms hp
  exact hp'.leftFibrations_ends.rlp_monomorphisms_of_comp_eq (ends_fst_assoc p p)
    ((monomorphisms SSet.{u}).rlp.comp_mem _ _ hp'.rlp_monomorphisms_source hp)
    ((monomorphisms SSet.{u}).rlp.comp_mem _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback p p).flip hp) hp)

end VerticalPath

end SSet

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}}

/-- The first image of a pair of points. -/
@[reassoc (attr := simp)]
theorem imagesOfPair_comp_fst {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V) :
    imagesOfPair f g ≫ pullback.fst V.hom V.hom = pullback.fst X.hom U.hom ≫ f.left :=
  pullback.lift_fst _ _ _

/-- The second image of a pair of points. -/
@[reassoc (attr := simp)]
theorem imagesOfPair_comp_snd {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V) :
    imagesOfPair f g ≫ pullback.snd V.hom V.hom = pullback.snd X.hom U.hom ≫ g.left :=
  pullback.lift_snd _ _ _

/-- **Trivial fibrations of the targets.** Along a trivial fibration `t` of left fibrations
fibre products by paths are trivially fibred. -/
theorem exists_rlp_postcomp_fst {X U V V' : Over B} (a : X ⟶ V') (b : U ⟶ V') (t : V' ⟶ V)
    (hV' : leftFibrations V'.hom) (hV : leftFibrations V.hom)
    (ht : (monomorphisms SSet.{u}).rlp t.left) :
    ∃ ρ : pathFibreProduct a b ⟶ pathFibreProduct (a ≫ t) (b ≫ t),
      (monomorphisms SSet.{u}).rlp ρ.left ∧ ρ ≫ fst (a ≫ t) (b ≫ t) = fst a b := by
  let m := VerticalPath.map t.left (Over.w t)
  let c := VerticalPath.endsMap t.left (Over.w t)
  let F := pullback.fst (imagesOfPair a b) (VerticalPath.ends V'.hom)
  let S := pullback.snd (imagesOfPair a b) (VerticalPath.ends V'.hom)
  have hc : imagesOfPair (a ≫ t) (b ≫ t) = imagesOfPair a b ≫ c := by
    apply pullback.hom_ext <;> simp [c]
  have hw : F ≫ imagesOfPair (a ≫ t) (b ≫ t) = (S ≫ m) ≫ VerticalPath.ends V.hom := by
    rw [hc, pullback.condition_assoc, Category.assoc, VerticalPath.map_ends]
  let ρ₀ : pullback (imagesOfPair a b) (VerticalPath.ends V'.hom) ⟶
      pullback (imagesOfPair (a ≫ t) (b ≫ t)) (VerticalPath.ends V.hom) :=
    pullback.lift F (S ≫ m) hw
  refine ⟨Over.homMk ρ₀ (by
    change ρ₀ ≫ pullback.fst _ _ ≫ _ = F ≫ _
    rw [pullback.lift_fst_assoc]), ?_, Over.OverMorphism.ext
      (pullback.lift_fst_assoc _ _ _ _)⟩
  change (monomorphisms SSet.{u}).rlp ρ₀
  rintro M N i (_ : Mono i)
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have h₁ : top ≫ F = i ≫ bot ≫ pullback.fst _ _ := by
    simpa [ρ₀, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) sq.w
  have h₂ : top ≫ S ≫ m = i ≫ bot ≫ pullback.snd _ _ := by
    simpa [ρ₀, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) sq.w
  let pr := bot ≫ pullback.fst (imagesOfPair (a ≫ t) (b ≫ t)) (VerticalPath.ends V.hom)
  let γ := bot ≫ pullback.snd (imagesOfPair (a ≫ t) (b ≫ t)) (VerticalPath.ends V.hom)
  have hγ : γ ≫ VerticalPath.ends V.hom = (pr ≫ imagesOfPair a b) ≫ c := by
    rw [Category.assoc, Category.assoc, ← hc, ← pullback.condition]
    exact (Category.assoc _ _ _).symm
  obtain ⟨L, hL, hL'⟩ := exists_lift_of_rlp_mono
    (VerticalPath.rlp_monomorphisms_map_ends t.left (Over.w t) hV' hV ht) i (top ≫ S)
    (pullback.lift γ (pr ≫ imagesOfPair a b) hγ) (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, γ, h₂, m]
      · simp only [Category.assoc, pullback.lift_snd, S, ← pullback.condition, pr]
        exact (reassoc_of% h₁) (imagesOfPair a b))
  have hLm : L ≫ m = γ := by
    simpa [pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) hL'
  have hLe : pr ≫ imagesOfPair a b = L ≫ VerticalPath.ends V'.hom := by
    simpa [pullback.lift_snd] using (congrArg (· ≫ pullback.snd _ _) hL').symm
  refine ⟨⟨⟨pullback.lift pr L hLe, ?_, ?_⟩⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      exact h₁.symm
    · rw [Category.assoc, pullback.lift_snd, hL]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hLm]

/-- **Postcomposition with a trivial fibration.** -/
theorem exists_rlp_postcomp {X U V V' : Over B} (a : X ⟶ V') (b : U ⟶ V') (t : V' ⟶ V)
    (hV' : leftFibrations V'.hom) (hV : leftFibrations V.hom)
    (ht : (monomorphisms SSet.{u}).rlp t.left) :
    ∃ ρ : pathFibreProduct a b ⟶ pathFibreProduct (a ≫ t) (b ≫ t),
      (monomorphisms SSet.{u}).rlp ρ.left :=
  let ⟨ρ, hρ, _⟩ := exists_rlp_postcomp_fst a b t hV' hV ht
  ⟨ρ, hρ⟩

/-- **Homotopy invariance.** Fibre products by paths of two pairs of maps with the common
factors `a`, `b` and homotopic second factors are linked by a span of trivial fibrations. -/
theorem exists_trivialSpan_of_homotopy {X U W V : Over B} (a : X ⟶ W) (b : U ⟶ W) {z z' : W ⟶ V}
    (hV : leftFibrations V.hom) (H : W.left ⊗ Δ[1] ⟶ V.left) (h₀ : ι₀ ≫ H = z.left)
    (h₁ : ι₁ ≫ H = z'.left) (hH : H ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ W.hom) :
    ∃ (Q : Over B) (p : Q ⟶ pathFibreProduct (a ≫ z) (b ≫ z))
      (q : Q ⟶ pathFibreProduct (a ≫ z') (b ≫ z')),
      (monomorphisms SSet.{u}).rlp p.left ∧ (monomorphisms SSet.{u}).rlp q.left := by
  let P : Over B := Over.mk (VerticalPath.proj V.hom)
  let s : P ⟶ V := Over.homMk (VerticalPath.source V.hom) (VerticalPath.source_comp V.hom)
  let e : P ⟶ V := Over.homMk (VerticalPath.target V.hom) (VerticalPath.target_comp V.hom)
  have hP : leftFibrations P.hom := by
    change leftFibrations (VerticalPath.proj V.hom)
    rw [← VerticalPath.source_comp]
    exact leftHornInclusions.{u}.rlp.comp_mem _ _
      (SSet.leftFibrations.of_rlp_monomorphisms hV.rlp_monomorphisms_source) hV
  let h : W ⟶ P := Over.homMk (VerticalPath.curry V.hom H hH) (by
    change _ ≫ VerticalPath.proj V.hom = W.hom
    rw [← VerticalPath.source_comp, ← Category.assoc, VerticalPath.comp_source,
      VerticalPath.whiskerRight_curry_ev, h₀, Over.w z])
  have hs : h ≫ s = z := Over.OverMorphism.ext (by
    change VerticalPath.curry V.hom H hH ≫ VerticalPath.source V.hom = _
    rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, h₀])
  have he : h ≫ e = z' := Over.OverMorphism.ext (by
    change VerticalPath.curry V.hom H hH ≫ VerticalPath.target V.hom = _
    rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, h₁])
  have h₀' := exists_rlp_postcomp (a ≫ h) (b ≫ h) s hP hV hV.rlp_monomorphisms_source
  have h₁' := exists_rlp_postcomp (a ≫ h) (b ≫ h) e hP hV hV.rlp_monomorphisms_target
  rw [Category.assoc, Category.assoc, hs] at h₀'
  rw [Category.assoc, Category.assoc, he] at h₁'
  obtain ⟨p, hp⟩ := h₀'
  obtain ⟨q, hq⟩ := h₁'
  exact ⟨_, p, q, hp, hq⟩

/-- The first projection of a fibre product by paths is a left fibration. -/
theorem leftFibrations_fst {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V) (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) : leftFibrations (fst f g).left :=
  leftHornInclusions.{u}.rlp.comp_mem _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hV.leftFibrations_ends)
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hU)

end InfinityCat.pathFibreProduct
