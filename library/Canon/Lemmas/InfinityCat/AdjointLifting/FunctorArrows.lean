import Canon.Lemmas.InfinityCat.CommaInitialOverSource
import Canon.Lemmas.InfinityCat.DiscreteColimitFamilies
import Canon.Lemmas.InfinityCat.KanPairExtension
import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialVertices
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Universal arrows between diagrams

Let `G : X ⟶ S` be a functor of quasicategories.  A family of arrows from the values of a diagram
`y : K ⟶ S` to those of `g ≫ G`, all of which are universal arrows to `G`, is a universal arrow to
`Fun(K, G)`.  If every value of `y` has some universal arrow to `G`, there is such a family, since
universal arrows are initial over their sources among all arrows into values of `G`.

See more: Lurie, *Higher topos theory*, Propositions 4.3.2.17 and 5.2.4.2.

## Main results

* `InfinityCat.exists_extension_of_isUniversalArrow`: families with universal components extend.
* `InfinityCat.exists_diagram_of_isUniversalArrow`: the family of universal arrows of a diagram.
* `InfinityCat.isUniversalArrow_familyEdge`: it is universal among diagrams.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

noncomputable section

namespace InfinityCat

variable {K L X S B : SSet.{u}} {G : X ⟶ S}

namespace arrowsInto

/-- The family of arrows of a map to the arrows into values of `G`. -/
def homotopy (f : K ⟶ pullback G (arrowTarget S)) : K ⊗ Δ[1] ⟶ S :=
  lift (snd K Δ[1]) (fst K Δ[1]) ≫ uncurry (f ≫ pullback.snd G (arrowTarget S))

/-- The map of a family of arrows into values of `G`. -/
def mk (g : K ⟶ X) (H : K ⊗ Δ[1] ⟶ S) (h : ι₁ ≫ H = g ≫ G) : K ⟶ pullback G (arrowTarget S) :=
  pullback.lift g (curry (lift (snd _ _) (fst _ _) ≫ H))
    (h.symm.trans (arrowsFrom.comp_arrowEnd H 1).symm)

theorem mk_fst (g : K ⟶ X) (H : K ⊗ Δ[1] ⟶ S) (h : ι₁ ≫ H = g ≫ G) :
    mk g H h ≫ pullback.fst G (arrowTarget S) = g :=
  pullback.lift_fst _ _ _

theorem curry_homotopy (f : K ⟶ pullback G (arrowTarget S)) :
    curry (lift (snd Δ[1] K) (fst Δ[1] K) ≫ homotopy f) = f ≫ pullback.snd _ _ := by
  rw [homotopy, ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd, Category.id_comp,
    curry_uncurry]

theorem homotopy_mk (g : K ⟶ X) (H : K ⊗ Δ[1] ⟶ S) (h : ι₁ ≫ H = g ≫ G) :
    homotopy (mk g H h) = H := by
  rw [homotopy, mk, pullback.lift_snd, uncurry_curry, ← Category.assoc, comp_lift,
    lift_fst, lift_snd, lift_fst_snd, Category.id_comp]

theorem ι₀_homotopy (f : K ⟶ pullback G (arrowTarget S)) :
    ι₀ ≫ homotopy f = f ≫ pullback.snd _ _ ≫ arrowSource S :=
  (arrowsFrom.comp_arrowEnd (homotopy f) 0).symm.trans
    ((congrArg (· ≫ arrowSource S) (curry_homotopy f)).trans (Category.assoc _ _ _))

theorem ι₁_homotopy (f : K ⟶ pullback G (arrowTarget S)) :
    ι₁ ≫ homotopy f = (f ≫ pullback.fst _ _) ≫ G :=
  (arrowsFrom.comp_arrowEnd (homotopy f) 1).symm.trans
    ((congrArg (· ≫ arrowTarget S) (curry_homotopy f)).trans ((Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm)))

theorem homotopy_comp (i : L ⟶ K) (f : K ⟶ pullback G (arrowTarget S)) :
    homotopy (i ≫ f) = (i ▷ Δ[1]) ≫ homotopy f := by
  rw [homotopy, homotopy, Category.assoc, uncurry_natural_left, ← Category.assoc,
    ← Category.assoc]
  rfl

theorem hom_ext {f f' : K ⟶ pullback G (arrowTarget S)}
    (h : f ≫ pullback.fst _ _ = f' ≫ pullback.fst _ _) (h' : homotopy f = homotopy f') :
    f = f' := by
  refine pullback.hom_ext h ?_
  rw [← curry_homotopy, ← curry_homotopy, h']

/-- The arrows out of one source have the same family. -/
theorem homotopy_underToArrowsInto {a : S _⦋0⦌} (f : K ⟶ underObjects G a) :
    homotopy (f ≫ underToArrowsInto G a) = underObjects.homotopy f := by
  rw [homotopy, Category.assoc]
  refine congrArg (fun φ => lift (snd K Δ[1]) (fst K Δ[1]) ≫ uncurry (f ≫ φ)) ?_
  exact pullback.lift_snd _ _ _

end arrowsInto

/-- **Extension of families of arrows into values of a map**: a family given on a simplicial subset
with all vertices extends over given sources as soon as its components at the first vertices of the
new simplices are universal arrows. -/
theorem exists_extension_of_isUniversalArrow [Quasicategory X] [Quasicategory S] {G : X ⟶ S}
    (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (y : B ⟶ S)
    (g : (A : SSet.{u}) ⟶ X) (H : (A : SSet.{u}) ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = A.ι ≫ y)
    (h₁ : ι₁ ≫ H = g ≫ G)
    (hu : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj (op ⦋n + 1⦌) →
      IsUniversalArrow G (d := g.app _ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩)
        (MapEdge.component H h₀ h₁ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩)) :
    ∃ (L : B ⟶ X) (M : B ⊗ Δ[1] ⟶ S), A.ι ≫ L = g ∧ (A.ι ▷ Δ[1]) ≫ M = H ∧ ι₀ ≫ M = y ∧
      ι₁ ≫ M = L ≫ G := by
  have key : ∀ (a : (A : SSet.{u}) _⦋0⦌), IsUniversalArrow G (d := g.app _ a)
      (MapEdge.component H h₀ h₁ a) → IsInitialOver (pullback.snd G (arrowTarget S) ≫ arrowSource S)
        ((arrowsInto.mk g H h₁).app _ a) := fun a ha => by
    have h := isInitialOver_source_of_isStronglyInitial G
      (underObjects.isStronglyInitial_of_isUniversalArrow ha)
    refine (congrArg (IsInitialOver _) ?_).mpr h
    let v : (underObjects G ((A.ι ≫ y).app _ a)) _⦋0⦌ :=
      underObjects.ofEdge (d := g.app _ a) (MapEdge.component H h₀ h₁ a)
    have hc : SSet.const (X := Δ[0]) a ≫ arrowsInto.mk g H h₁ =
        SSet.const v ≫ underToArrowsInto G ((A.ι ≫ y).app _ a) := by
      refine arrowsInto.hom_ext ?_ ?_
      · rw [Category.assoc, arrowsInto.mk_fst, Category.assoc,
          show underToArrowsInto G ((A.ι ≫ y).app _ a) ≫ pullback.fst G (arrowTarget S) =
            underObjects.base G _ from pullback.lift_fst _ _ _, const_comp, const_comp]
        exact congrArg SSet.const (underObjects.base_ofEdge (d := g.app _ a) _).symm
      · rw [arrowsInto.homotopy_comp, arrowsInto.homotopy_mk, arrowsInto.homotopy_underToArrowsInto]
        refine Eq.trans ?_ (underObjects.homotopy_const_ofEdge (d := g.app _ a) _ _).symm
        refine Eq.trans ?_ (congrArg (snd Δ[0] Δ[1] ≫ ·)
          (SSet.yonedaEquiv.symm_apply_apply (lift (SSet.const a) (𝟙 Δ[1]) ≫ H))).symm
        rw [← Category.assoc]
        exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    rw [const_comp, const_comp] at hc
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hc
  obtain ⟨F, hF, hFy⟩ := IsInitialOver.exists_extension A hA (arrowsInto.mk g H h₁) y (by
    rw [← arrowsInto.ι₀_homotopy, arrowsInto.homotopy_mk, h₀])
    fun n b hb hbA => key _ (hu n b hb hbA)
  refine ⟨F ≫ pullback.fst _ _, arrowsInto.homotopy F, ?_, ?_, ?_, arrowsInto.ι₁_homotopy F⟩
  · rw [← Category.assoc, hF, arrowsInto.mk_fst]
  · rw [← arrowsInto.homotopy_comp, hF, arrowsInto.homotopy_mk]
  · rw [arrowsInto.ι₀_homotopy, hFy]

/-- If every value of a diagram has a universal arrow to `G`, the diagram has a family of universal
arrows to the image of a diagram. -/
theorem exists_diagram_of_isUniversalArrow [Quasicategory X] [Quasicategory S] {G : X ⟶ S}
    (y : K ⟶ S) (h : ∀ k, ∃ (x : X _⦋0⦌) (e : Edge (y.app _ k) (G.app _ x)), IsUniversalArrow G e) :
    ∃ (g : K ⟶ X) (H : K ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = y) (h₁ : ι₁ ≫ H = g ≫ G),
      ∀ k, IsUniversalArrow G (d := g.app _ k) (MapEdge.component H h₀ h₁ k) := by
  choose x e he using h
  obtain ⟨F, hF, hFy⟩ := IsInitialOver.exists_extension_vertices
    (fun k => (underToArrowsInto G (y.app _ k)).app _ (underObjects.ofEdge (e k))) y
    (fun k => by
      have h := arrowsInto.ι₀_homotopy (SSet.const (X := Δ[0]) (underObjects.ofEdge (e k)) ≫
        underToArrowsInto G (y.app _ k))
      rw [arrowsInto.homotopy_underToArrowsInto, (underObjects.homotopy_ends _).1, Category.assoc,
        const_comp] at h
      have h' := congrArg SSet.yonedaEquiv h
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
      exact h'.symm)
    fun k => isInitialOver_source_of_isStronglyInitial G
      (underObjects.isStronglyInitial_of_isUniversalArrow (he k))
  refine ⟨F ≫ pullback.fst _ _, arrowsInto.homotopy F, (arrowsInto.ι₀_homotopy F).trans hFy,
    arrowsInto.ι₁_homotopy F, fun k => ?_⟩
  have hc : SSet.const (X := Δ[0]) k ≫ F =
      SSet.const (underObjects.ofEdge (e k)) ≫ underToArrowsInto G (y.app _ k) := by
    rw [const_comp, const_comp, hF]
  refine (he k).of_endpoints_eq rfl ?_ _ ?_
  · have h := congrArg (· ≫ pullback.fst G (arrowTarget S)) hc
    rw [Category.assoc, Category.assoc, const_comp, show underToArrowsInto G (y.app _ k) ≫
      pullback.fst G (arrowTarget S) = underObjects.base G _ from pullback.lift_fst _ _ _,
      const_comp, underObjects.base_ofEdge] at h
    simpa only [SSet.yonedaEquiv_const] using (congrArg SSet.yonedaEquiv h).symm
  · have h := congrArg arrowsInto.homotopy hc
    rw [arrowsInto.homotopy_comp, arrowsInto.homotopy_underToArrowsInto,
      underObjects.homotopy_const_ofEdge] at h
    rw [← SSet.yonedaEquiv.apply_symm_apply (e k).edge]
    refine congrArg SSet.yonedaEquiv ?_
    have h' := congrArg (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫ ·) h
    rw [lift_snd_assoc, Category.id_comp, ← Category.assoc, lift_whiskerRight, comp_const] at h'
    exact h'

/-- A family of arrows with universal components is universal to composition. -/
theorem isUniversalArrow_ihom_map [Quasicategory X] [Quasicategory S] {G : X ⟶ S} {y : K ⟶ S}
    {g : K ⟶ X} (H : K ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = y) (h₁ : ι₁ ≫ H = g ≫ G)
    (hu : ∀ k, IsUniversalArrow G (d := g.app _ k) (MapEdge.component H h₀ h₁ k))
    {c : ((ihom K).obj S) _⦋0⦌} (hc : ∀ Z : SSet.{u}, (SSet.const c : Z ⟶ _) = curry (fst K Z ≫ y))
    {d : ((ihom K).obj X) _⦋0⦌} (hd : ∀ Z : SSet.{u}, (SSet.const d : Z ⟶ _) = curry (fst K Z ≫ g))
    (e : Edge c (((ihom K).map G).app _ d)) (he : SSet.yonedaEquiv.symm e.edge = curry H) :
    IsUniversalArrow ((ihom K).map G) e := by
  refine underObjects.isUniversalArrow_of_isStronglyInitial fun n σ hσ => ?_
  let A : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd K Δ[n + 1])
  have hA : ∀ b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨r₁, hr₁'⟩ : ∃ r₁ : (A : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}),
      r₁ ≫ (∂Δ[n + 1] : Subcomplex.{u} _).ι = A.ι ≫ snd _ _ :=
    ⟨Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2), Subcomplex.lift_ι _ _⟩
  obtain ⟨r, hr₀, hr₁⟩ : ∃ r : (A : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}),
      r ≫ fst _ _ = A.ι ≫ fst _ _ ∧
        r ≫ snd _ _ ≫ (∂Δ[n + 1] : Subcomplex.{u} _).ι = A.ι ≫ snd _ _ :=
    ⟨lift (A.ι ≫ fst _ _) r₁, lift_fst _ _, by rw [lift_snd_assoc, hr₁']⟩
  let g' : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X := uncurry (σ ≫ underObjects.base _ _)
  let H' : (K ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ S :=
    (α_ _ _ _).hom ≫ uncurry (underObjects.homotopy σ)
  have hH₀ : ι₀ ≫ H' = fst _ _ ≫ y := by
    have h : ι₀ ≫ (α_ K (∂Δ[n + 1] : SSet.{u}) Δ[1]).hom = K ◁ ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    rw [← Category.assoc, h, ← uncurry_natural_left, (underObjects.homotopy_ends σ).1, hc,
      uncurry_curry]
  have hH₁ : ι₁ ≫ H' = g' ≫ G := by
    have h : ι₁ ≫ (α_ K (∂Δ[n + 1] : SSet.{u}) Δ[1]).hom = K ◁ ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    rw [← Category.assoc, h, ← uncurry_natural_left, (underObjects.homotopy_ends σ).2,
      uncurry_natural_right]
  -- the components at the first vertex of the simplex are those of `H`
  let c₀ : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const (boundaryVertex n 0)
  have hσ₀ : c₀ ≫ σ = SSet.const (underObjects.ofEdge e) := (const_comp _ _).trans (congrArg _ hσ)
  have hH' : ((K ◁ c₀) ▷ Δ[1]) ≫ H' = (fst K Δ[0] ▷ Δ[1]) ≫ H := by
    rw [associator_naturality_middle_assoc, ← uncurry_natural_left, ← underObjects.homotopy_comp,
      hσ₀, underObjects.homotopy_const_ofEdge, he, ← curry_natural_left, uncurry_curry,
      ← Category.assoc]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hg' : K ◁ c₀ ≫ g' = fst K Δ[0] ≫ g := by
    rw [← uncurry_natural_left, reassoc_of% hσ₀, const_comp, underObjects.base_ofEdge, hd,
      uncurry_curry]
  obtain ⟨L, M, hL, hM, hM₀, hM₁⟩ := exists_extension_of_isUniversalArrow (G := G) A hA
    (fst _ _ ≫ y) (r ≫ g') ((r ▷ Δ[1]) ≫ H')
    (by rw [ι₀_comp_assoc, hH₀, reassoc_of% hr₀])
    (by rw [ι₁_comp_assoc, hH₁, Category.assoc]) (fun m b hb hbA => by
      let b₀ : (A : SSet.{u}) _⦋0⦌ :=
        ⟨(K ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hA _⟩
      let k : K _⦋0⦌ := b₀.1.1
      have hs : b₀.1.2 = (boundaryVertex.{u} n 0).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hbA h
        obtain ⟨l, hl⟩ := hs 0
        exact SSet.stdSimplex.ext _ _ fun i => le_antisymm
          (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le l)).trans hl.le) (Fin.zero_le _)
      have hb₀ : SSet.const (X := Δ[1]) b₀ ≫ r = SSet.const k ≫
          lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ K ◁ c₀ := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_
          ((cancel_mono (∂Δ[n + 1] : Subcomplex.{u} _).ι).1 ?_)
        · rw [Category.assoc, hr₀, ← Category.assoc, const_comp, const_comp]
          simp
          rfl
        · rw [Category.assoc, Category.assoc, hr₁, ← Category.assoc, const_comp, const_comp]
          simp only [lift_whiskerLeft, comp_lift, lift_snd, Category.comp_id, const_comp,
            comp_const, c₀]
          exact congrArg SSet.const hs
      refine (hu k).of_endpoints_eq rfl ?_ _ ?_
      · have h := congrArg (· ≫ g') hb₀
        rw [Category.assoc, Category.assoc, Category.assoc, hg', lift_fst_assoc, Category.id_comp,
          const_comp, const_comp] at h
        simpa only [const_app_vertex] using
          (congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) h).symm
      · refine congrArg SSet.yonedaEquiv ?_
        rw [← Category.assoc, lift_whiskerRight, hb₀, ← Category.assoc (SSet.const k),
          ← lift_whiskerRight, Category.assoc, hH', ← Category.assoc, lift_whiskerRight,
          Category.assoc, lift_fst, Category.comp_id])
  obtain ⟨j, hj⟩ : ∃ j : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ (A : SSet.{u}),
      j ≫ A.ι = K ◁ (∂Δ[n + 1] : Subcomplex.{u} _).ι :=
    ⟨Subcomplex.lift (K ◁ (∂Δ[n + 1] : Subcomplex.{u} _).ι) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2.2), Subcomplex.lift_ι _ _⟩
  have hjr : j ≫ r = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_
      ((cancel_mono (∂Δ[n + 1] : Subcomplex.{u} _).ι).1 ?_)
    · rw [Category.assoc, hr₀, reassoc_of% hj, whiskerLeft_fst, Category.id_comp]
    · rw [Category.assoc, Category.assoc, hr₁, reassoc_of% hj, whiskerLeft_snd, Category.id_comp]
  refine ⟨underObjects.mk (curry L) (curry ((α_ _ _ _).inv ≫ M)) ?_ ?_, underObjects.hom_ext ?_ ?_⟩
  · rw [← curry_natural_left, ← Category.assoc, show K ◁ ι₀ ≫ (α_ K Δ[n + 1] Δ[1]).inv = ι₀ from
      CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (by simp)) (by simp), hM₀, hc]
  · rw [← curry_natural_left, ← Category.assoc, show K ◁ ι₁ ≫ (α_ K Δ[n + 1] Δ[1]).inv = ι₁ from
      CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (by simp)) (by simp), hM₁, curry_natural_right]
  · rw [Category.assoc, underObjects.mk_base, ← curry_natural_left, ← hj, Category.assoc, hL,
      reassoc_of% hjr, curry_uncurry]
  · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← curry_natural_left,
      ← Category.assoc, associator_inv_naturality_middle, ← hj, comp_whiskerRight, Category.assoc,
      Category.assoc, hM, ← comp_whiskerRight_assoc, hjr, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc, curry_uncurry]

/-- A constant map to the maps out of `K` is a constant family. -/
theorem const_mapVertex (Z : SSet.{u}) (y : K ⟶ S) :
    (SSet.const (mapVertex y) : Z ⟶ (ihom K).obj S) = curry (fst K Z ≫ y) :=
  ((curry_fst_eq_const_mapVertex y).trans
    (congrArg SSet.const (TwoCells.funSimplex_eq_yonedaEquiv_curry _))).symm

/-- The edge of the maps out of `K` of a family of arrows into values of `G`. -/
def familyEdge {y : K ⟶ S} {g : K ⟶ X} (H : K ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = y)
    (h₁ : ι₁ ≫ H = g ≫ G) :
    Edge (X := (ihom K).obj S) (mapVertex y) (((ihom K).map G).app _ (mapVertex g)) :=
  Edge.mk (mapSimplex H) (by rw [δ_one_mapSimplex, h₀])
    (by rw [δ_zero_mapSimplex, h₁, ihom_map_app_mapVertex])

/-- **A family of universal arrows is a universal arrow between diagrams.** -/
theorem isUniversalArrow_familyEdge [Quasicategory X] [Quasicategory S] {y : K ⟶ S}
    {g : K ⟶ X} (H : K ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = y) (h₁ : ι₁ ≫ H = g ≫ G)
    (hu : ∀ k, IsUniversalArrow G (d := g.app _ k) (MapEdge.component H h₀ h₁ k)) :
    IsUniversalArrow ((ihom K).map G) (familyEdge H h₀ h₁) :=
  isUniversalArrow_ihom_map H h₀ h₁ hu (fun Z => const_mapVertex Z y) (fun Z => const_mapVertex Z g)
    _ (SSet.yonedaEquiv.symm_apply_apply _)

end InfinityCat
