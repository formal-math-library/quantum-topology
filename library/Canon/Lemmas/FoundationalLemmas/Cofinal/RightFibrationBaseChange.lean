import Canon.AlgebraicTopology.Quasicategory.ProperSmooth
import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Right fibrations pull left anodyne maps back to left anodyne maps

For a left horn the standard simplex contracts into it by moving the vertex after the missing
face back by one, and a right fibration lifts that contraction from its end `1`.  As pullback has a
right adjoint, the same then holds of every left anodyne map.

## Main results

* `FoundationalLemmas.Cofinal.leftAnodyne_of_isPullback_horn`: the case of a left horn.
* `FoundationalLemmas.Cofinal.leftAnodyne_of_isPullback`: base change of left anodyne maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace FoundationalLemmas.Cofinal

variable {n : ℕ}

/-- The monotone map that sends the successor of `i` to `i`. -/
def pullBack (i : Fin (n + 2)) : Fin (n + 2) →o Fin (n + 2) where
  toFun a := if a.1 = i.1 + 1 then i else a
  monotone' a b hab := by
    dsimp only
    split <;> split <;> omega

/-- The map does not increase a vertex. -/
theorem pullBack_le (i a : Fin (n + 2)) : pullBack i a ≤ a := by
  change (if a.1 = i.1 + 1 then i else a) ≤ a
  split <;> omega

/-- The contraction of a simplex at time `0` onto the image of `pullBack i`. -/
def pullBackHomotopy (i : Fin (n + 2)) : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] where
  app d := ↾fun z => stdSimplex.objMk
    { toFun := fun k => if stdSimplex.asOrderHom z.2 k = 0
        then pullBack i (stdSimplex.asOrderHom z.1 k) else stdSimplex.asOrderHom z.1 k
      monotone' := fun k l hkl => by
        have h₁ := (stdSimplex.asOrderHom z.1).monotone hkl
        have h₂ := (stdSimplex.asOrderHom z.2).monotone hkl
        dsimp only
        split <;> split
        · exact (pullBack i).monotone h₁
        · exact (pullBack_le i _).trans h₁
        · rename_i hk hl
          rw [hl] at h₂
          exact absurd (le_antisymm h₂ (Fin.zero_le _)) hk
        · exact h₁ }
  naturality _ _ _ := rfl

/-- The contraction moves the simplex into the horn at time `0` and keeps the horn in itself. -/
theorem pullBackHomotopy_mem_horn (i : Fin (n + 2)) (hi : i < Fin.last (n + 1))
    {d : SimplexCategoryᵒᵖ} (z : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).obj d)
    (hz : (∀ k, stdSimplex.asOrderHom z.2 k = 0) ∨
      z.1 ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d) :
    (pullBackHomotopy i).app d z ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d := by
  have hi' : i.1 + 1 < n + 2 := by
    have : i.1 < n + 1 := hi
    omega
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  rcases hz with hz | hz
  · refine ⟨⟨i.1 + 1, hi'⟩, ?_⟩
    rintro (⟨k, hk⟩ | hk)
    · change (if stdSimplex.asOrderHom z.2 k = 0 then _ else _) = _ at hk
      rw [if_pos (hz k)] at hk
      change (if _ then i else _) = _ at hk
      split at hk
      · exact absurd (congrArg Fin.val hk) (by simp)
      · next h => exact h (congrArg Fin.val hk)
    · simp [Fin.ext_iff] at hk
  · rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem] at hz
    obtain ⟨j, hj⟩ := hz
    refine ⟨j, ?_⟩
    rintro (⟨k, hk⟩ | hk)
    · change (if _ then if _ then i else _ else _) = _ at hk
      split at hk
      · split at hk
        · exact hj (Or.inr hk.symm)
        · exact hj (Or.inl ⟨k, hk⟩)
      · exact hj (Or.inl ⟨k, hk⟩)
    · exact hj (Or.inr hk)

/-- **The base change of a left horn along a right fibration is left anodyne.** -/
theorem leftAnodyne_of_isPullback_horn {i : Fin (n + 2)} (hi : i < Fin.last (n + 1))
    {P Q : SSet.{u}} {r : Q ⟶ Δ[n + 1]} (hr : InfinityCat.IsRightFibration r) {j : P ⟶ Q}
    {a : P ⟶ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)}
    (sq : IsPullback j a r (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) :
    SSet.leftAnodyne j := by
  have : Mono j := sq.mono_fst_of_mono
  let h := pullBackHomotopy.{u} i
  have h₁ : ι₁ ≫ h = 𝟙 (Δ[n + 1] : SSet.{u}) := by
    ext d x
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
    funext k
    change (if (1 : Fin 2) = 0 then pullBack i (stdSimplex.asOrderHom x k) else
      stdSimplex.asOrderHom x k) = _
    exact if_neg (by decide)
  obtain ⟨s, hs⟩ : ∃ s : (Δ[n + 1] : SSet.{u}) ⟶ Λ[n + 1, i],
      s ≫ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι = ι₀ ≫ h :=
    ⟨Subcomplex.lift (ι₀ ≫ h) (by
      rintro d - ⟨x, rfl⟩
      exact pullBackHomotopy_mem_horn i hi _ (Or.inl fun k => rfl)), Subcomplex.lift_ι _ _⟩
  obtain ⟨t, ht⟩ : ∃ t : (Λ[n + 1, i] : SSet.{u}) ⊗ Δ[1] ⟶ Λ[n + 1, i],
      t ≫ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι =
        ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1]) ≫ h :=
    ⟨Subcomplex.lift (((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1]) ≫ h) (by
      rintro d - ⟨⟨x, e⟩, rfl⟩
      exact pullBackHomotopy_mem_horn i hi _ (Or.inr x.2)), Subcomplex.lift_ι _ _⟩
  have he : ∀ {Y : SSet.{u}} (f g : ((⊥ : Q.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ Y), f = g :=
    fun f g => by
      ext d x
      exact x.1.2.elim
  obtain ⟨H, hH, -, hH₁⟩ := InfinityCat.exists_homotopy_lift hr (⊥ : Q.Subcomplex).ι
    ((r ▷ Δ[1]) ≫ h) (fst _ _ ≫ (⊥ : Q.Subcomplex).ι) (𝟙 Q) (he _ _)
    (by rw [Category.id_comp, ι₁_comp_assoc, h₁, Category.comp_id]) (by
      ext d x
      exact x.2.elim)
  refine SSet.leftAnodyne_of_deformation j (sq.lift (ι₀ ≫ H) (r ≫ s) ?_) H
    (sq.lift ((j ▷ Δ[1]) ≫ H) ((a ▷ Δ[1]) ≫ t) ?_) (sq.lift_fst _ _ _).symm hH₁
    (sq.lift_fst _ _ _)
  · rw [Category.assoc, Category.assoc, hs, hH, ι₀_comp_assoc]
  · rw [Category.assoc, Category.assoc, ht, hH, ← comp_whiskerRight_assoc, sq.w,
      comp_whiskerRight_assoc]

/-- **Right fibrations pull left anodyne maps back to left anodyne maps.** -/
theorem leftAnodyne_of_isPullback {A B P Q : SSet.{u}} {i : A ⟶ B} (hi : SSet.leftAnodyne i)
    {r : Q ⟶ B} (hr : InfinityCat.IsRightFibration r) {j : P ⟶ Q} {a : P ⟶ A}
    (sq : IsPullback j a r i) : SSet.leftAnodyne j := by
  have hsq : ∀ {Y Y' : Over B} (k : Y ⟶ Y'),
      IsPullback ((Over.pullback r).map k).left (pullback.fst Y.hom r) (pullback.fst Y'.hom r)
        k.left := fun {Y Y'} k => by
    have w : ((Over.pullback r).map k).left ≫ pullback.fst Y'.hom r =
        pullback.fst Y.hom r ≫ k.left := pullback.lift_fst _ _ _
    refine (IsPullback.of_bot (v₁₁ := ((Over.pullback r).map k).left)
      (v₂₁ := pullback.snd Y'.hom r) ?_ w.symm (IsPullback.of_hasPullback Y'.hom r)).flip
    have e : ((Over.pullback r).map k).left ≫ pullback.snd Y'.hom r = pullback.snd Y.hom r :=
      pullback.lift_snd _ _ _
    rw [e, Over.w k]
    exact IsPullback.of_hasPullback Y.hom r
  have hadj := (SSet.pullbackPushforwardAdj r).comp (Over.forgetAdjStar Q)
  let iB : Over.mk i ⟶ Over.mk (𝟙 B) := Over.homMk i (Category.comp_id i)
  refine (SSet.leftAnodyne.arrow_mk_iso_iff (Arrow.isoMk (sq.flip.isoPullback)
    (asIso (pullback.snd (𝟙 B) r)).symm ?_)).2
      (fun E F p hp => ?_ : SSet.leftAnodyne ((Over.pullback r).map iB).left)
  · refine (cancel_mono (pullback.snd (𝟙 B) r)).1 ?_
    exact (Category.assoc _ _ _).trans ((congrArg (sq.flip.isoPullback.hom ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((sq.flip.isoPullback_hom_snd).trans
        (((Category.comp_id j).symm.trans (congrArg (j ≫ ·)
          (asIso (pullback.snd (𝟙 B) r)).inv_hom_id.symm)).trans (Category.assoc _ _ _).symm)))
  refine (hadj.hasLiftingProperty_iff iB p).2 ?_
  let q := (Over.star Q ⋙ SSet.pushforward r).map p
  have hq : SSet.leftFibrations q.left := by
    intro U V ι hι
    refine ⟨fun {f g} c => ?_⟩
    obtain @⟨m, k, hk⟩ := hι
    let hg := g ≫ ((Over.star Q ⋙ SSet.pushforward r).obj F).hom
    let ι' : Over.mk ((Λ[m + 1, k] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ hg) ⟶ Over.mk hg :=
      Over.homMk (Λ[m + 1, k] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι rfl
    have hlift : HasLiftingProperty ι' q :=
      (hadj.hasLiftingProperty_iff ι' p).1 (leftAnodyne_of_isPullback_horn hk
        (isRightFibration_of_isPullback (IsPullback.of_hasPullback hg r).flip hr) (hsq ι') p hp)
    let f' : Over.mk ((Λ[m + 1, k] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ hg) ⟶
        (Over.star Q ⋙ SSet.pushforward r).obj E :=
      Over.homMk f ((congrArg (f ≫ ·) (Over.w q).symm).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) c.w)).trans (Category.assoc _ _ _)))
    have c' : CommSq f' ι' q (Over.homMk g rfl) := ⟨Over.OverMorphism.ext c.w⟩
    exact ⟨⟨⟨c'.lift.left, congrArg CommaMorphism.left c'.fac_left,
      congrArg CommaMorphism.left c'.fac_right⟩⟩⟩
  refine ⟨fun {f g} c => ?_⟩
  have := hi q.left hq
  have c₀ : CommSq f.left i q.left g.left := ⟨congrArg CommaMorphism.left c.w⟩
  refine ⟨⟨⟨Over.homMk c₀.lift ?_, Over.OverMorphism.ext c₀.fac_left,
    Over.OverMorphism.ext c₀.fac_right⟩⟩⟩
  rw [← Over.w q, ← Category.assoc, c₀.fac_right]
  exact Over.w g

end FoundationalLemmas.Cofinal

end
