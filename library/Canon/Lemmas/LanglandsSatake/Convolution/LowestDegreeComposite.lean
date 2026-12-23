import Canon.Lemmas.LanglandsSatake.Exact.Amplitude

/-!
# Maps into the image of a lowest cohomology object

Let `G` be a triangulated functor of derived categories which sends objects of a class `S`, placed
in degree zero, to degrees at least `-a`. If `φ : W ⟶ X` is invertible on cohomology in degree `a`,
`W` lives in that degree, `X` is bounded in degrees at least `a` and its cohomology in higher
degrees lies in `S`, then composition with `G φ` is a bijection from the maps `M ⟶ G W` to the maps
`M ⟶ G X`, for `M` in non-positive degrees. So a composite of two lowest degree push-forwards is a
lowest degree push-forward.

## Main results

* `LanglandsSatake.isGE_cone_of_isIso_homology`
* `LanglandsSatake.bijective_comp_map_of_isIso_homology`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w w' v v' u u'

namespace LanglandsSatake

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The cone of a map from an object in degree `a` to one in degrees at least `a`, invertible on
cohomology in degree `a`, is in degrees at least `a + 1`, and has the cohomology of the target
there. -/
theorem isGE_cone_of_isIso_homology {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
    (a : ℤ) [T.obj₁.IsGE a] [T.obj₁.IsLE a] [T.obj₂.IsGE a]
    (hφ : IsIso ((homologyFunctor C a).map T.mor₁)) :
    T.obj₃.IsGE (a + 1) ∧
      ∀ i, a + 1 ≤ i →
        Nonempty ((homologyFunctor C i).obj T.obj₂ ≅ (homologyFunctor C i).obj T.obj₃) := by
  have hzero : IsZero ((homologyFunctor C a).obj T.obj₃) := by
    refine (HomologySequence.exact₃ T hT a (a + 1) rfl).isZero_of_both_zeros ?_
      ((isZero_of_isLE T.obj₁ a (a + 1) (by omega)).eq_of_tgt _ _)
    exact (HomologySequence.epi_homologyMap_mor₁_iff T hT a).1 inferInstance
  refine ⟨(isGE_iff _ (a + 1)).2 fun i hi => ?_, fun i hi => ?_⟩
  · rcases lt_or_ge i a with h | h
    · refine (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
        ((isZero_of_isGE T.obj₂ a i h).eq_of_src _ _) ?_
      rcases lt_or_ge (i + 1) a with h' | h'
      · exact (isZero_of_isGE T.obj₁ a (i + 1) h').eq_of_tgt _ _
      · obtain rfl : a = i + 1 := by omega
        exact (HomologySequence.mono_homologyMap_mor₁_iff T hT i (i + 1) rfl).1 inferInstance
    · obtain rfl : i = a := by omega
      exact hzero
  · have : Mono ((homologyFunctor C i).map T.mor₂) :=
      (HomologySequence.mono_homologyMap_mor₂_iff T hT i).2
        ((isZero_of_isLE T.obj₁ a i (by omega)).eq_of_src _ _)
    have : Epi ((homologyFunctor C i).map T.mor₂) :=
      (HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl).2
        ((isZero_of_isLE T.obj₁ a (i + 1) (by omega)).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi ((homologyFunctor C i).map T.mor₂)
    exact ⟨asIso ((homologyFunctor C i).map T.mor₂)⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (G : DerivedCategory C ⥤ DerivedCategory D) [G.CommShift ℤ] [G.IsTriangulated]
  (S : ObjectProperty C) [S.IsClosedUnderIsomorphisms]

/-- **Lowest degrees compose.** If `G` sends `S` to degrees at least `-a`, `φ : W ⟶ X` from an
object in degree `a` is invertible on cohomology there, and `X` is bounded, in degrees at least
`a`, with its higher cohomology in `S`, then `f ↦ f ≫ G φ` is bijective on the maps out of any
object in non-positive degrees. -/
theorem bijective_comp_map_of_isIso_homology (a : ℤ)
    (hG : ∀ Y, S Y → (G.obj ((singleFunctor C 0).obj Y)).IsGE (-a)) (hzero : ∀ Y, IsZero Y → S Y)
    {W X : DerivedCategory C} [W.IsGE a] [W.IsLE a] [X.IsGE a] {b : ℤ} [X.IsLE b]
    (hX : ∀ i, a + 1 ≤ i → S ((homologyFunctor C i).obj X))
    (φ : W ⟶ X) (hφ : IsIso ((homologyFunctor C a).map φ))
    (M : DerivedCategory D) [M.IsLE 0] :
    Function.Bijective fun f : M ⟶ G.obj W => f ≫ G.map φ := by
  obtain ⟨Z, π, δ, hT⟩ := distinguished_cocone_triangle φ
  let T := Triangle.mk φ π δ
  have : T.obj₁.IsGE a := ‹W.IsGE a›
  have : T.obj₁.IsLE a := ‹W.IsLE a›
  have : T.obj₂.IsGE a := ‹X.IsGE a›
  obtain ⟨hge, hiso⟩ := isGE_cone_of_isIso_homology (T := T) hT a hφ
  have hS : ∀ i, S ((homologyFunctor C i).obj Z) := fun i => by
    rcases lt_or_ge i (a + 1) with hi | hi
    · exact hzero _ (isZero_of_isGE Z (a + 1) i hi (hX := hge))
    · obtain ⟨e⟩ := hiso i hi
      exact S.prop_of_iso e (hX i hi)
  have hle : Z.IsLE (max b a) := (isLE_iff _ _).2 fun i hi =>
    (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
      ((isZero_of_isLE X b i (by omega)).eq_of_src _ _)
      ((isZero_of_isLE T.obj₁ a (i + 1) (by omega)).eq_of_tgt _ _)
  have hGZ : (G.obj Z).IsGE (a + 1 + -a) := DerivedCategory.isGE_obj_of_single G S hG hge hle hS
  have hGT := G.map_distinguished T hT
  refine ⟨fun f g h => ?_, fun f => ?_⟩
  · rw [← sub_eq_zero]
    have h0 : (f - g) ≫ G.map φ = 0 := by rw [Preadditive.sub_comp, sub_eq_zero]; exact h
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hGT) (f - g) h0
    have h2 : ((G.mapTriangle.obj T).invRotate.obj₁).IsGE 2 :=
      TStructure.t.isGE_shift (G.obj Z) (a + 1 + -a) (-1) 2 (by omega)
    rw [hx, TStructure.t.zero x 0 2 (by omega)]
    exact zero_comp
  · obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ hGT f
      (TStructure.t.zero (f ≫ G.map π) 0 (a + 1 + -a) (by omega))
    exact ⟨x, hx.symm⟩

end LanglandsSatake

end
