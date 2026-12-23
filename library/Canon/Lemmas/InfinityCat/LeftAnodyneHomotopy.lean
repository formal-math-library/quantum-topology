import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Uniqueness of lifts along left anodyne maps

Two lifts in a left fibration that agree on the source of a left anodyne monomorphism are
homotopic over a constant homotopy of the base.  So left anodyne monomorphisms cancel on the
left, and a map of left fibrations over `B` sending a strongly initial vertex to a strongly
initial one has an inverse up to homotopy over `B`.

## Main results

* `SSet.leftFibrations.exists_homotopy_of_leftAnodyne`: uniqueness of lifts.
* `SSet.leftAnodyne_of_comp_left`: cancellation.
* `SSet.leftFibrations.isWeakEquivalence_fibre_of_isStronglyInitial`: maps preserving initial
  vertices are weak equivalences on fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

/-- Two lifts along a left anodyne monomorphism are homotopic over the base. -/
theorem leftFibrations.exists_homotopy_of_leftAnodyne {X T : SSet.{u}} {q : X ⟶ T}
    (hq : leftFibrations q) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (hi : leftAnodyne i)
    (f g : B ⟶ X) (hfg : i ≫ f = i ≫ g) (hq' : f ≫ q = g ≫ q) :
    ∃ H : B ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ H ≫ q = fst B _ ≫ f ≫ q ∧
      i ▷ Δ[1] ≫ H = fst A _ ≫ i ≫ f := by
  let j := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  obtain ⟨L, hL, hLu, hLv⟩ := hq.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι' _ hi) (fst B _ ≫ f ≫ q) (fst A _ ≫ i ≫ f)
    ((β_ B _).hom ≫ HigherCat.boundaryOneTensorDesc f g)
    (by rw [whiskerRight_fst_assoc, Category.assoc, Category.assoc])
    (by
      rw [whiskerLeft_fst_assoc]
      ext n ⟨x, v⟩
      change q.app n (if stdSimplex.asOrderHom v.1 0 = 0 then f.app n x else g.app n x) =
        q.app n (f.app n x)
      split_ifs
      · rfl
      · exact (congrArg (fun φ : B ⟶ T => φ.app n x) hq').symm)
    (by
      rw [whiskerLeft_fst_assoc]
      ext n ⟨a, v⟩
      change (if stdSimplex.asOrderHom v.1 0 = 0 then f.app n (i.app n a)
        else g.app n (i.app n a)) = f.app n (i.app n a)
      split_ifs
      · rfl
      · exact (congrArg (fun φ : A ⟶ X => φ.app n a) hfg).symm)
  obtain ⟨e₀, e₁⟩ := HigherCat.incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq
    (K := B) (L := (β_ Δ[1] B).hom ≫ L) (b₀ := f) (b₁ := g) (by
      rw [BraidedCategory.braiding_naturality_left_assoc, hLv, SymmetricCategory.symmetry_assoc])
  exact ⟨L, e₀, e₁, hL, hLu⟩

/-- If `i` and `i ≫ j` are left anodyne then so is the monomorphism `j`. -/
theorem leftAnodyne_of_comp_left {A B K : SSet.{u}} (i : A ⟶ B) (j : B ⟶ K) [Mono i] [Mono j]
    (hi : leftAnodyne i) (hij : leftAnodyne (i ≫ j)) : leftAnodyne j := by
  intro X T q hq
  refine ⟨fun {u v} sq => ?_⟩
  have := hij q hq
  have sq' : CommSq (i ≫ u) (i ≫ j) q v := ⟨by rw [Category.assoc, sq.w, Category.assoc]⟩
  have hL : i ≫ j ≫ sq'.lift = i ≫ u := by rw [← Category.assoc, sq'.fac_left]
  have hL' : (j ≫ sq'.lift) ≫ q = u ≫ q := by rw [Category.assoc, sq'.fac_right, sq.w]
  obtain ⟨H, H₀, H₁, hH, -⟩ := leftFibrations.exists_homotopy_of_leftAnodyne hq i hi u
    (j ≫ sq'.lift) hL.symm hL'.symm
  obtain ⟨L, hLq, hLu, -⟩ := leftFibrations.exists_homotopy_lift_one_of_const hq j v H sq'.lift
    (by rw [hH, sq.w]) sq'.fac_right H₁.symm
  exact ⟨⟨⟨ι₀ ≫ L, by rw [← ι₀_comp_assoc, hLu, H₀],
    by rw [Category.assoc, hLq, ι₀_fst_assoc]⟩⟩⟩

namespace leftFibrations

variable {X Y B T : SSet.{u}} {p : X ⟶ T} {q : Y ⟶ T}

/-- A map of left fibrations over `T` which, over `G : B ⟶ T`, sends a strongly initial vertex to
a strongly initial one is a weak equivalence on the fibres over the image of `G`. -/
theorem isWeakEquivalence_fibre_of_isStronglyInitial (hp : leftFibrations p)
    (hq : leftFibrations q) (f : X ⟶ Y) (hf : f ≫ q = p) (G : B ⟶ T)
    {x : (pullback p G) _⦋0⦌} (hx : InfinityCat.IsStronglyInitial x)
    (hy : InfinityCat.IsStronglyInitial
      ((pullback.map p G q G f (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)).app _ x))
    (b : (Δ[0] : SSet.{u}) ⟶ B) :
    HigherCat.IsWeakEquivalence (pullback.map p (b ≫ G) q (b ≫ G) f (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hf.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let F : pullback p G ⟶ pullback q G := pullback.map p G q G f (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans hf.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hF : F ≫ pullback.snd q G = pullback.snd p G :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hF₁ : F ≫ pullback.fst q G = pullback.fst p G ≫ f := pullback.lift_fst _ _ _
  have hpG : leftFibrations (pullback.snd p G) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hp
  have hqG : leftFibrations (pullback.snd q G) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hq
  let i : (Δ[0] : SSet.{u}) ⟶ pullback p G := yonedaEquiv.symm x
  let i' : (Δ[0] : SSet.{u}) ⟶ pullback q G := yonedaEquiv.symm (F.app _ x)
  have hii' : i ≫ F = i' := yonedaEquiv_symm_comp _ _
  have hmono : ∀ {Z : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ Z), Mono k := fun k => by
    have : ∀ m, Mono (k.app m) := fun m => (mono_iff_injective _).2
      fun a b _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  have := hmono i
  have := hmono i'
  have hi : leftAnodyne i := hx.leftAnodyne
  have hi' : leftAnodyne i' := hy.leftAnodyne
  have := hi' _ hpG
  have sq : CommSq i i' (pullback.snd p G) (pullback.snd q G) :=
    ⟨by rw [← hii', Category.assoc, hF]⟩
  obtain ⟨H, H₀, H₁, hH, -⟩ := hpG.exists_homotopy_of_leftAnodyne i hi (F ≫ sq.lift) (𝟙 _)
    (by rw [reassoc_of% hii', sq.fac_left, Category.comp_id])
    (by rw [Category.assoc, sq.fac_right, hF, Category.id_comp])
  obtain ⟨K, K₀, K₁, hK, -⟩ := hqG.exists_homotopy_of_leftAnodyne i' hi' (sq.lift ≫ F) (𝟙 _)
    (by rw [sq.fac_left_assoc, hii', Category.comp_id])
    (by rw [Category.assoc, hF, sq.fac_right, Category.id_comp])
  rw [Category.assoc, sq.fac_right, hF] at hH
  rw [Category.assoc, hF, sq.fac_right] at hK
  let εX : pullback p (b ≫ G) ⟶ pullback p G :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ b)
      (by rw [pullback.condition, Category.assoc])
  let εY : pullback q (b ≫ G) ⟶ pullback q G :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ b)
      (by rw [pullback.condition, Category.assoc])
  let φ : pullback p (b ≫ G) ⟶ pullback q (b ≫ G) := pullback.map _ _ _ _ f (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans hf.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hεX : εX ≫ pullback.snd p G = pullback.snd p (b ≫ G) ≫ b := pullback.lift_snd _ _ _
  have hεY : εY ≫ pullback.snd q G = pullback.snd q (b ≫ G) ≫ b := pullback.lift_snd _ _ _
  have hφ₁ : φ ≫ pullback.fst q (b ≫ G) = pullback.fst p (b ≫ G) ≫ f := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd q (b ≫ G) = pullback.snd p (b ≫ G) :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hφε : φ ≫ εY = εX ≫ F := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, hφ₁, Category.assoc, hF₁, pullback.lift_fst_assoc])
    (by rw [Category.assoc, hεY, reassoc_of% hφ₂, Category.assoc, hF, hεX])
  let ρ : pullback q (b ≫ G) ⟶ pullback p (b ≫ G) :=
    pullback.lift (εY ≫ sq.lift ≫ pullback.fst p G) (pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc, pullback.condition, sq.fac_right_assoc,
        reassoc_of% hεY])
  have hρε : ρ ≫ εX = εY ≫ sq.lift := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc])
    (by rw [Category.assoc, hεX, pullback.lift_snd_assoc, Category.assoc, sq.fac_right, hεY])
  let Φ : pullback p (b ≫ G) ⊗ Δ[1] ⟶ pullback p (b ≫ G) :=
    pullback.lift (εX ▷ Δ[1] ≫ H ≫ pullback.fst p G) (fst _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hH,
        whiskerRight_fst_assoc, reassoc_of% hεX, Category.assoc])
  let Ψ : pullback q (b ≫ G) ⊗ Δ[1] ⟶ pullback q (b ≫ G) :=
    pullback.lift (εY ▷ Δ[1] ≫ K ≫ pullback.fst q G) (fst _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hK,
        whiskerRight_fst_assoc, reassoc_of% hεY, Category.assoc])
  refine HigherCat.isWeakEquivalence_of_homotopyInverse φ ρ
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyOfCylinder Φ ?_ ?_))
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyOfCylinder Ψ ?_ ?_))
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, reassoc_of% H₀, Category.assoc,
        pullback.lift_fst, reassoc_of% hφε]
    · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.assoc, pullback.lift_snd, hφ₂]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, reassoc_of% H₁, pullback.lift_fst,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.id_comp]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, reassoc_of% K₀, hF₁, Category.assoc,
        hφ₁, ← reassoc_of% hρε, pullback.lift_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.assoc, hφ₂, pullback.lift_snd]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, reassoc_of% K₁, pullback.lift_fst,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.id_comp]

end leftFibrations

end SSet
