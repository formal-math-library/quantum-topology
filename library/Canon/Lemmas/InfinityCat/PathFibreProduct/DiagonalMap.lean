import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.InfinityCat.PathFibreProductComparison

/-!
# Maps out of a self fibre product by paths

Let `z : W ⟶ V` and `c : V ⟶ V'`, and let `a`, `b` be maps out of `W` with `a ≫ f = b ≫ g`.  A
homotopy over the base from `z ≫ c` to `a ≫ f` moves the images of the paths of `z` to paths from
`a ≫ f` to `b ≫ g`, and the moving can be chosen constant on the diagonal, along which the
homotopy lifts through the ends of vertical paths.  So there is a map of fibre products by paths
that carries the diagonal exactly to the pair `(a, b)` with constant paths.  It comes with the
homotopy `H` and a homotopy `L` of vertical paths, which determine its path up to homotopy: at
every point the image of the path of `z`, carried along `H` at both ends.

## Main results

* `InfinityCat.pathFibreProduct.exists_map_of_homotopy`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {W V V' X U : Over B}

/-- **A map of fibre products by paths extending a strict pair on the diagonal.** -/
theorem exists_map_of_homotopy (hV' : leftFibrations V'.hom) (z : W ⟶ V) (c : V ⟶ V')
    {f : X ⟶ V'} {g : U ⟶ V'} (a : W ⟶ X) (b : W ⟶ U) (w : a ≫ f = b ≫ g)
    (h : AreNaturallyEquivalentOver V'.hom (z ≫ c).left (a ≫ f).left) :
    ∃ φ : pathFibreProduct z z ⟶ pathFibreProduct f g,
      φ ≫ fst f g = fst z z ≫ a ∧ φ ≫ snd f g = snd z z ≫ b ∧
        lift (𝟙 W) (𝟙 W) rfl ≫ φ = lift a b w ∧
        ∃ (H : W.left ⊗ Δ[1] ⟶ V'.left)
          (L : (pathFibreProduct z z).left ⊗ Δ[1] ⟶ VerticalPath V'.hom),
          ι₀ ≫ H = (z ≫ c).left ∧ ι₁ ≫ H = (a ≫ f).left ∧
            H ≫ V'.hom = CartesianMonoidalCategory.fst _ _ ≫ W.hom ∧
            L ≫ VerticalPath.source V'.hom = (fst z z).left ▷ Δ[1] ≫ H ∧
            L ≫ VerticalPath.target V'.hom = (snd z z).left ▷ Δ[1] ≫ H ∧
            (ι₀ ≫ L) ▷ Δ[1] ≫ VerticalPath.ev V'.hom = homotopy z z ≫ c.left ∧
            (ι₁ ≫ L) ▷ Δ[1] ≫ VerticalPath.ev V'.hom = φ.left ▷ Δ[1] ≫ homotopy f g := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  rw [Over.w (z ≫ c)] at hH
  let P := pathFibreProduct z z
  let d : W ⟶ P := lift (𝟙 W) (𝟙 W) rfl
  obtain ⟨hd₁, hd₂, hd₃⟩ := lift_projections (f := z) (g := z) (𝟙 W) (𝟙 W) rfl
  have : Mono d.left := (IsSplitMono.mk' (f := d.left) ⟨(fst z z).left, hd₁⟩).mono
  let v : P.left ⟶ VerticalPath V'.hom :=
    VerticalPath.curry V'.hom (homotopy z z ≫ c.left) (h := P.hom)
      (by rw [Category.assoc, Over.w c]; exact homotopy_hom z z)
  let G : P.left ⊗ Δ[1] ⟶ pullback V'.hom V'.hom :=
    pullback.lift ((fst z z).left ▷ Δ[1] ≫ H) ((snd z z).left ▷ Δ[1] ≫ H) (by
      rw [Category.assoc, Category.assoc, hH, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        Over.w, Over.w])
  obtain ⟨L, hL, hLd, hL₀⟩ := hV'.leftFibrations_ends.exists_homotopy_lift d.left G
    (H ≫ VerticalPath.refl V'.hom) v
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, VerticalPath.ends_fst, VerticalPath.refl_source,
          Category.comp_id, Category.assoc, pullback.lift_fst, ← comp_whiskerRight_assoc, hd₁,
          Over.id_left, id_whiskerRight, Category.id_comp]
      · rw [Category.assoc, Category.assoc, VerticalPath.ends_snd, VerticalPath.refl_target,
          Category.comp_id, Category.assoc, pullback.lift_snd, ← comp_whiskerRight_assoc, hd₂,
          Over.id_left, id_whiskerRight, Category.id_comp])
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, VerticalPath.ends_fst, Category.assoc, pullback.lift_fst,
          VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, ι₀_comp_assoc, h₀,
          reassoc_of% (ι₀_homotopy z z)]
        rfl
      · rw [Category.assoc, VerticalPath.ends_snd, Category.assoc, pullback.lift_snd,
          VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, ι₀_comp_assoc, h₀,
          reassoc_of% (ι₁_homotopy z z)]
        rfl)
    (by
      apply VerticalPath.hom_ext
      rw [comp_whiskerRight_assoc, VerticalPath.whiskerRight_curry_ev, ← Category.assoc ι₀, h₀,
        reassoc_of% hd₃, comp_whiskerRight_assoc, VerticalPath.refl,
        VerticalPath.whiskerRight_curry_ev, whiskerRight_fst, Over.id_left, Category.id_comp]
      rfl)
  have hw : ((fst z z).left ≫ a.left) ≫ X.hom = ((snd z z).left ≫ b.left) ≫ U.hom := by
    rw [Category.assoc, Category.assoc, Over.w a, Over.w b, Over.w, Over.w]
  let φ : P ⟶ pathFibreProduct f g := Over.homMk
    (pullback.lift (pullback.lift ((fst z z).left ≫ a.left) ((snd z z).left ≫ b.left) hw)
      (ι₁ ≫ L) (by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_fst,
            pullback.lift_fst_assoc, Category.assoc, Category.assoc, reassoc_of% hL, pullback.lift_fst,
            ι₁_comp_assoc, h₁]
          rfl
        · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_snd,
            pullback.lift_snd_assoc, Category.assoc, Category.assoc, reassoc_of% hL, pullback.lift_snd,
            ι₁_comp_assoc, h₁, w]
          rfl))
    (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom ≫ X.hom = P.hom
      rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc, Over.w a, Over.w])
  refine ⟨φ, ?_, ?_, Over.OverMorphism.ext (pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_),
    H, L, h₀, h₁, hH, ?_, ?_, ?_, ?_⟩
  · ext1
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom = _
    rw [pullback.lift_fst_assoc, pullback.lift_fst]
    rfl
  · ext1
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.snd X.hom U.hom = _
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
    rfl
  · change ((d.left ≫ pullback.lift _ _ _) ≫ _) ≫ _ = (pullback.lift _ _ _ ≫ _) ≫ _
    simp only [Category.assoc, pullback.lift_fst]
    rw [reassoc_of% hd₁]
    rfl
  · change ((d.left ≫ pullback.lift _ _ _) ≫ _) ≫ _ = (pullback.lift _ _ _ ≫ _) ≫ _
    simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]
    rw [reassoc_of% hd₂]
    rfl
  · change (d.left ≫ pullback.lift _ _ _) ≫ _ = pullback.lift _ _ _ ≫ _
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← ι₁_comp_assoc, hLd,
      reassoc_of% h₁]
  · rw [← VerticalPath.ends_fst, reassoc_of% hL, pullback.lift_fst]
  · rw [← VerticalPath.ends_snd, reassoc_of% hL, pullback.lift_snd]
  · rw [hL₀, VerticalPath.whiskerRight_curry_ev]
  · change _ = (φ.left ▷ Δ[1]) ≫ pullback.snd _ _ ▷ Δ[1] ≫ VerticalPath.ev V'.hom
    refine Eq.trans ?_ (comp_whiskerRight_assoc _ _ _ _)
    exact congrArg (fun m => m ▷ Δ[1] ≫ VerticalPath.ev V'.hom) (pullback.lift_snd _ _ _).symm


end InfinityCat.pathFibreProduct
