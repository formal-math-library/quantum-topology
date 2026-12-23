import Canon.Lemmas.InfinityCat.Operators.PointwiseFibre
import Canon.Lemmas.LanglandsSpectral.SL.FibreOverInitial

/-!
# Lifts of homotopies with Cartesian values

If the edges of the values of a homotopy in the base have Cartesian lifts with given targets,
then so does the homotopy, with these Cartesian values at the vertices of the shape.

## Main results

* `LanglandsSpectral.exists_cartesian_ihom_lift`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open MonoidalClosed (curry uncurry)

noncomputable section

namespace LanglandsSpectral

variable {X S K : SSet.{u}} {p : X ⟶ S} [InnerFibration p]

/-- An edge of `Fun(K, S)` into the image of a diagram in `X` has a lift with Cartesian values at
the vertices of `K`, if its values have such lifts. -/
theorem exists_cartesian_ihom_lift (P : X _⦋1⦌ → Prop) {x : ((ihom K).obj X) _⦋0⦌}
    {f : ((ihom K).obj S) _⦋1⦌} (hf : ((ihom K).obj S).δ 0 f = ((ihom K).map p).app _ x)
    (h : ∀ l : K _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 0 e = ((ihom.ev K).app X).app _ (l, x) ∧
      p.app _ e = ((ihom.ev K).app S).app _ (K.σ 0 l, f) ∧ SSet.IsCartesianEdge p e ∧ P e) :
    ∃ g : ((ihom K).obj X) _⦋1⦌, ((ihom K).obj X).δ 0 g = x ∧ ((ihom K).map p).app _ g = f ∧
      ∀ l : K _⦋0⦌, SSet.IsCartesianEdge p (((ihom.ev K).app X).app _ (K.σ 0 l, g)) ∧
        P (((ihom.ev K).app X).app _ (K.σ 0 l, g)) := by
  choose e he₀ hep hec heP using h
  let A := vertexSubcomplex K
  obtain ⟨g, hg⟩ := exists_homotopy_vertexSubcomplex fun l => SSet.yonedaEquiv.symm (e l)
  have htr : ∀ l, homotopyTrace g ⟨l, mem_vertexSubcomplex l⟩ = e l := fun l => by
    unfold homotopyTrace
    rw [hg, Equiv.apply_symm_apply]
  let G₁ : K ⊗ Δ[1] ⟶ S := uncurry (SSet.yonedaEquiv.symm f)
  let w : K ⟶ X := lift (𝟙 K) (SSet.const x) ≫ (ihom.ev K).app X
  have hval : ∀ {Y : SSet.{u}} (φ : Δ[1] ⟶ (ihom K).obj Y) (l : K _⦋0⦌),
      homotopyTrace (uncurry φ) l =
        ((ihom.ev K).app Y).app _ (K.σ 0 l, SSet.yonedaEquiv φ) := fun φ l => by
    rw [← ev_app_component, homotopyTrace, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
      Category.id_comp]
  have hgG : g ≫ p = A.ι ▷ Δ[1] ≫ G₁ := vertexSubcomplex_cylinder_ext fun l => by
    rw [homotopyTrace_whiskerRight A.ι G₁ ⟨l, mem_vertexSubcomplex l⟩]
    refine Eq.trans ?_ (hval _ l).symm
    rw [Equiv.apply_symm_apply, ← hep l, ← htr l]
    unfold homotopyTrace
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have hg₁ : ι₁ ≫ g = A.ι ≫ w := vertexSubcomplex_hom_ext fun l => by
    refine Eq.trans (Eq.trans ?_ (overObjects.yonedaEquiv_symm_app_rev (e l) 0)) ?_
    · rw [← hg l]
      refine congrArg (g.app _) (Prod.ext ?_ ?_)
      · exact (SSet.const_app_vertex (Y := (A : SSet.{u})) (Z := (Δ[1] : SSet.{u})) _ _).symm
      · exact SSet.stdSimplex.ext _ _ fun _ => rfl
    · rw [he₀ l]
      exact congrArg (fun z => ((ihom.ev K).app X).app _ (l, z))
        (SSet.const_app_vertex x l).symm
  let swap : ∀ Y : SSet.{u}, Δ[1] ⊗ Y ⟶ Y ⊗ Δ[1] := fun Y => lift (snd _ _) (fst _ _)
  have hswap : ∀ {Y : SSet.{u}}, lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫
      swap Y = ι₁ := by
    intro Y
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap, ι₁]
  have hnat : Δ[1] ◁ A.ι ≫ swap _ = swap _ ≫ A.ι ▷ Δ[1] := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  obtain ⟨l, hl, hl₁, hlp⟩ := exists_lift_homotopy_one_of_isCartesianEdge (p := p) A
    mem_vertexSubcomplex (swap _ ≫ g) w (swap _ ≫ G₁)
    (by rw [← Category.assoc, hswap, hg₁])
    (by rw [Category.assoc, hgG, reassoc_of% hnat])
    (by
      rw [← Category.assoc, hswap]
      dsimp only [w, G₁]
      rw [Category.assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc, MonoidalClosed.uncurry_eq,
        ← Category.assoc ι₁]
      refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, ι₁_fst]
      · rw [lift_snd, const_comp, Category.assoc, whiskerLeft_snd, ← Category.assoc ι₁, ι₁_snd,
          const_comp, ← hf]
        exact congrArg SSet.const (overObjects.yonedaEquiv_symm_app_rev f 0).symm)
    fun m b _ _ => by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
      exact (congrArg (SSet.IsCartesianEdge p) (htr _)).mpr (hec _)
  let swap' : K ⊗ Δ[1] ⟶ Δ[1] ⊗ K := lift (snd _ _) (fst _ _)
  have hswap' : swap' ≫ swap K = 𝟙 _ := by simp [swap, swap', comp_lift]
  let F : K ⊗ Δ[1] ⟶ X := swap' ≫ l
  have hFA : A.ι ▷ Δ[1] ≫ F = g := by
    have e : A.ι ▷ Δ[1] ≫ swap' = lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ A.ι := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap']
    rw [reassoc_of% e, hl, ← Category.assoc, show lift (snd (A : SSet.{u}) Δ[1]) (fst _ _) ≫
      swap _ = 𝟙 _ by simp [swap, comp_lift], Category.id_comp]
  have hF₁ : ι₁ ≫ F = w := by
    rw [← Category.assoc, show ι₁ ≫ swap' = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap', ι₁]]
    exact hl₁
  refine ⟨SSet.yonedaEquiv (curry F), ?_, ?_, fun v => ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← MonoidalClosed.curry_natural_left]
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
    calc (K ◁ stdSimplex.δ 0 ≫ F) = fst K Δ[0] ≫ ι₁ ≫ F := by
          rw [← Category.assoc (fst K Δ[0])]
          refine congrArg (· ≫ F) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
          · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
          · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const]
            exact (congrArg (snd K Δ[0] ≫ ·) (SSet.yonedaEquiv.injective
              (by decide +kernel : _ = _) :
                stdSimplex.δ 0 = SSet.const (stdSimplex.obj₀Equiv.symm 1))).trans (comp_const _ _)
      _ = K ◁ SSet.yonedaEquiv.symm x ≫ (ihom.ev K).app X := by
          rw [hF₁, ← Category.assoc]
          refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
          · rw [Category.assoc, lift_fst, whiskerLeft_fst, Category.comp_id]
          · rw [Category.assoc, lift_snd, whiskerLeft_snd, comp_const]
            rw [show SSet.yonedaEquiv.symm x = (SSet.const x : Δ[0] ⟶ _) from
              SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
                (const_app_vertex (X := Δ[0]) x (stdSimplex.obj₀Equiv.symm 0)).symm), comp_const]
  · rw [← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right,
      show F ≫ p = G₁ by rw [Category.assoc, hlp, reassoc_of% hswap'],
      MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
  · have h : ((ihom.ev K).app X).app _ (K.σ 0 v, SSet.yonedaEquiv (curry F)) = e v := by
      rw [← hval, MonoidalClosed.uncurry_curry, ← htr v, ← hFA]
      exact (homotopyTrace_whiskerRight A.ι F ⟨v, mem_vertexSubcomplex v⟩).symm
    rw [h]
    exact ⟨hec v, heP v⟩

end LanglandsSpectral
