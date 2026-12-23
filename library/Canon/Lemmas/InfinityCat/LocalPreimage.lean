import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.InfinityCat.LocalAtlas
import Canon.Lemmas.InfinityCat.LocalPoints
import Canon.Lemmas.InfinityCat.RestrictsPullback

/-!
# Locality of preimages of sets of points

Let `φ : W ⟶ V` be a left fibration over `B` and `g : K ⟶ K'` a monomorphism over `B`.  Restriction
along `g` is a trivial fibration on maps into the points of `W` over a set `S` of points of `V` as
soon as it is one on maps into the points in `S` and `φ` is local along the lifts of `g` with
values in `S`.  For an equivalence over `B` the same passes back to the preimage.

## Main results

* `SSet.restricts_fullSubcomplex_preimage`: left fibrations.
* `SSet.restricts_fullSubcomplex_preimage_of_homotopyRetract`: homotopy retracts.
* `SSet.restricts_lift_of_baseChange`: lifts through a base change.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace SSet

/-- A map into a full subcomplex has its vertices in the set. -/
theorem app_mem_of_fullSubcomplex {A X : SSet.{u}} {S : Set (X _⦋0⦌)}
    (f : A ⟶ (InfinityCat.fullSubcomplex X S : SSet.{u})) (a : A _⦋0⦌) :
    (f ≫ (InfinityCat.fullSubcomplex X S).ι).app _ a ∈ S :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (f.app _ a).2

variable {B : SSet.{u + 1}} {W V K K' : Over B} {g : K ⟶ K'} [Mono g.left]

/-- **Locality over the points of the base in a set.** -/
theorem restricts_fullSubcomplex_preimage (φ : W ⟶ V) (hφ : leftFibrations φ.left)
    (S : Set (V.left _⦋0⦌))
    (hV : Restricts g (Over.mk ((InfinityCat.fullSubcomplex V.left S).ι ≫ V.hom)))
    (hl : ∀ b : K' ⟶ V, (∀ k', b.left.app _ k' ∈ S) → Restricts (Over.homMk g.left rfl :
      Over.mk (g.left ≫ b.left) ⟶ Over.mk b.left) (Over.mk φ.left)) :
    Restricts g (Over.mk
      ((InfinityCat.fullSubcomplex W.left (φ.left.app (op ⦋0⦌) ⁻¹' S)).ι ≫ W.hom)) := by
  let S' : Set (W.left _⦋0⦌) := φ.left.app (op ⦋0⦌) ⁻¹' S
  let i : (InfinityCat.fullSubcomplex W.left S' : SSet.{u + 1}) ⟶ W.left :=
    (InfinityCat.fullSubcomplex W.left S').ι
  let i₀ : (InfinityCat.fullSubcomplex V.left S : SSet.{u + 1}) ⟶ V.left :=
    (InfinityCat.fullSubcomplex V.left S).ι
  have hrf : Subcomplex.range (i ≫ φ.left) ≤ InfinityCat.fullSubcomplex V.left S :=
    InfinityCat.range_le_fullSubcomplex _ fun a => app_mem_of_fullSubcomplex (S := S') (𝟙 _) a
  let f : Over.mk (i ≫ W.hom) ⟶ Over.mk (i₀ ≫ V.hom) :=
    Over.homMk (Subcomplex.lift (i ≫ φ.left) hrf)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom)
        (Subcomplex.lift_ι (i ≫ φ.left) hrf)).trans
          ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) (Over.w φ)))))
  have hf : f.left ≫ i₀ = i ≫ φ.left := Subcomplex.lift_ι (i ≫ φ.left) hrf
  -- lifts in the whole space with values over `S` land in the preimage
  have land : ∀ {A : SSet.{u + 1}} (w : A ⟶ W.left)
      (c : A ⟶ (InfinityCat.fullSubcomplex V.left S : SSet.{u + 1})), w ≫ φ.left = c ≫ i₀ →
      ∃ w', w' ≫ i = w ∧ w' ≫ f.left = c := fun w c h => by
    refine ⟨Subcomplex.lift w (InfinityCat.range_le_fullSubcomplex _ fun a =>
      (show (w ≫ φ.left).app _ a ∈ S from h ▸ app_mem_of_fullSubcomplex c a)),
      Subcomplex.lift_ι _ _, ?_⟩
    rw [← cancel_mono i₀, Category.assoc, hf, ← Category.assoc]
    exact (congrArg (· ≫ φ.left) (Subcomplex.lift_ι _ _)).trans h
  refine Restricts.of_lifts f (fun A C a ha => ⟨fun {top bot} sq => ?_⟩) hV fun b => ?_
  · have := hφ a ha
    have sq' : CommSq (top ≫ i) a φ.left (bot ≫ i₀) := ⟨by
      rw [Category.assoc, ← hf, ← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨w', hw, hwc⟩ := land sq'.lift bot sq'.fac_right
    exact ⟨⟨⟨w', (cancel_mono i).1 (by rw [Category.assoc, hw, sq'.fac_left]), hwc⟩⟩⟩
  · let b' : K' ⟶ V := Over.homMk (b.left ≫ i₀) ((Category.assoc _ _ _).trans (Over.w b))
    intro A C a ha
    refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
    change u ≫ f.left = fst _ _ ≫ b.left at hu
    change v ≫ f.left = fst _ _ ≫ g.left ≫ b.left at hv
    obtain ⟨w, hw, hwu, hwv⟩ := exists_extension
      (hl b' (fun k' => app_mem_of_fullSubcomplex b.left k') a ha) (u ≫ i) (v ≫ i)
      (show (u ≫ i) ≫ φ.left = fst _ _ ≫ b.left ≫ i₀ by
        rw [Category.assoc, ← hf, reassoc_of% hu])
      (show (v ≫ i) ≫ φ.left = fst _ _ ≫ g.left ≫ b.left ≫ i₀ by
        rw [Category.assoc, ← hf, reassoc_of% hv])
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) huv).trans (Category.assoc _ _ _)))
    obtain ⟨w', hw', hwb⟩ := land w (fst _ _ ≫ b.left)
      (hw.trans (Category.assoc _ _ _).symm)
    exact ⟨w', hwb, (cancel_mono i).1 (by rw [Category.assoc, hw']; exact hwu),
      (cancel_mono i).1 (by rw [Category.assoc, hw']; exact hwv)⟩

/-- **Locality of the preimage under a map with a homotopy retraction over the base.** -/
theorem restricts_fullSubcomplex_preimage_of_homotopyRetract
    (hW : leftFibrations W.hom) (e : W ⟶ V) (r : V ⟶ W)
    (H : W.left ⊗ Δ[1] ⟶ W.left) (hH : H ≫ W.hom = fst _ _ ≫ W.hom) (hH₀ : ι₀ ≫ H = 𝟙 _)
    (hH₁ : ι₁ ≫ H = e.left ≫ r.left) (S : Set (V.left _⦋0⦌))
    (hfwd : ∀ x y, Edge x y → x ∈ S → y ∈ S)
    (hr : ∀ v ∈ S, e.left.app _ (r.left.app _ v) ∈ S)
    (hV : Restricts g (Over.mk ((InfinityCat.fullSubcomplex V.left S).ι ≫ V.hom))) :
    Restricts g (Over.mk
      ((InfinityCat.fullSubcomplex W.left (e.left.app (op ⦋0⦌) ⁻¹' S)).ι ≫ W.hom)) := by
  let S' : Set (W.left _⦋0⦌) := e.left.app (op ⦋0⦌) ⁻¹' S
  have hfwd' : ∀ x y, Edge x y → x ∈ S' → y ∈ S' := fun x y d hx => hfwd _ _ (d.map e.left) hx
  let i : (InfinityCat.fullSubcomplex W.left S' : SSet.{u + 1}) ⟶ W.left :=
    (InfinityCat.fullSubcomplex W.left S').ι
  let i₀ : (InfinityCat.fullSubcomplex V.left S : SSet.{u + 1}) ⟶ V.left :=
    (InfinityCat.fullSubcomplex V.left S).ι
  let f : Over.mk (i ≫ W.hom) ⟶ Over.mk (i₀ ≫ V.hom) :=
    Over.homMk (Subcomplex.lift (i ≫ e.left)
      (InfinityCat.range_le_fullSubcomplex _ fun a => app_mem_of_fullSubcomplex (𝟙 _) a))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom)
        (Subcomplex.lift_ι (i ≫ e.left) _)).trans
          ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) (Over.w e)))))
  let q : Over.mk (i₀ ≫ V.hom) ⟶ Over.mk (i ≫ W.hom) :=
    Over.homMk (Subcomplex.lift (i₀ ≫ r.left)
      (InfinityCat.range_le_fullSubcomplex _ fun a =>
        hr _ (app_mem_of_fullSubcomplex (𝟙 _) a)))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.hom)
        (Subcomplex.lift_ι (i₀ ≫ r.left) _)).trans
          ((Category.assoc _ _ _).trans (congrArg (i₀ ≫ ·) (Over.w r)))))
  have hrange : Subcomplex.range (i ▷ Δ[1] ≫ H) ≤ InfinityCat.fullSubcomplex W.left S' :=
    InfinityCat.range_le_fullSubcomplex _ fun ⟨x, t⟩ => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      match j with
      | 0 =>
        have h : (ι₀ ≫ i ▷ Δ[1] ≫ H).app (op ⦋0⦌) x = i.app _ x := by
          rw [ι₀_comp_assoc, hH₀, Category.comp_id]
        exact Set.mem_of_eq_of_mem h (app_mem_of_fullSubcomplex (𝟙 _) x)
      | 1 =>
        have h : (ι₁ ≫ i ▷ Δ[1] ≫ H).app (op ⦋0⦌) x =
            r.left.app _ (e.left.app _ (i.app _ x)) := by
          rw [ι₁_comp_assoc, hH₁]
          rfl
        exact Set.mem_of_eq_of_mem h (hr _ (app_mem_of_fullSubcomplex (𝟙 _) x :))
  refine Restricts.of_homotopyRetract ?_ f q (Subcomplex.lift (i ▷ Δ[1] ≫ H) hrange) ?_ ?_ ?_ hV
  · exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι S' hfwd') hW
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ W.hom) (Subcomplex.lift_ι _ _)).trans ?_)
    rw [Category.assoc, hH, whiskerRight_fst_assoc]
    rfl
  · refine (cancel_mono i).1 ((Category.assoc _ _ _).trans
      ((congrArg (ι₀ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_))
    rw [ι₀_comp_assoc, hH₀, Category.comp_id, Category.id_comp]
  · refine (cancel_mono i).1 ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_))
    rw [ι₁_comp_assoc, hH₁]
    simp only [Category.assoc, f, q, Over.homMk_left]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r.left)
      (Subcomplex.lift_ι (i ≫ e.left) _).symm)).trans (Category.assoc _ _ _)

/-- A left fibration is local along a lift factoring through a map `p` when the base change along
`p` and the source of `p` are local. -/
theorem restricts_lift_of_baseChange {E : Over B} (hE : leftFibrations E.hom) (φ : W ⟶ V)
    (hφ : leftFibrations φ.left) (p : E ⟶ V)
    (hgP : Restricts g (Over.mk (pullback.snd φ.left p.left ≫ E.hom))) (hgE : Restricts g E)
    (e : K' ⟶ E) :
    Restricts (Over.homMk g.left rfl : Over.mk (g.left ≫ (e ≫ p).left) ⟶ Over.mk (e ≫ p).left)
      (Over.mk φ.left) := by
  have hr : leftFibrations (pullback.snd φ.left p.left) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) hφ
  have h := Restricts.lift (W := Over.mk (pullback.snd φ.left p.left ≫ E.hom))
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hr hE) hE
    (Over.homMk (pullback.snd φ.left p.left) rfl) hr hgP hgE e
  exact restricts_congr (i := g.left) (a := (g.left ≫ e.left) ≫ p.left) (b := e.left ≫ p.left)
    (a' := g.left ≫ (e ≫ p).left) (b' := (e ≫ p).left) (Category.assoc _ _ _).symm
    (Category.assoc _ _ _) rfl
    ((restricts_over_pullback_iff (W := Over.mk φ.left)
      (Over.homMk g.left rfl : Over.mk (g.left ≫ e.left) ⟶ Over.mk e.left)).1 h)

end SSet

end
