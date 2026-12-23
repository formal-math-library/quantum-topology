import Canon.InfinityCat.LeftModuleObject
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Final vertices of the fibres of a comma category

For a map `F : C ⟶ D` let `M` be the simplicial set of the arrows of `D` out of values of `F`,
over `D` by the target, and for a vertex `d` let `F / d` be the pullback of the fat slice `D // d`
along `F`.  A vertex of `M` that is strongly final in the fibre `F / d` at its target is final
over `D` (compare Lurie, *Higher topos theory*, Proposition 4.3.1.10, for the dual).

For a boundary in `M` over a simplex of `D` the arrows are composed with the collapse of the
simplex onto its last vertex, the boundary so obtained in `F / d` is filled, and the square
between the filler and the collapse is filled backwards from the constant map at `d`.

## Main definitions and results

* `InfinityCat.arrowsFrom F`, `InfinityCat.overObjects F d`: `M` and `F / d`.
* `InfinityCat.arrowsFrom.isFinalOver_π`: fibrewise final vertices are final over `D`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {C D Z Z' : SSet.{u}}

/-- The simplicial set of arrows of `D` out of values of `F`, with the object of `C`. -/
noncomputable abbrev arrowsFrom (F : C ⟶ D) : SSet.{u} :=
  Limits.pullback F (arrowEnd D 0)

namespace arrowsFrom

variable (F : C ⟶ D)

/-- The object of `C` of an arrow out of a value of `F`. -/
noncomputable def base : arrowsFrom F ⟶ C := Limits.pullback.fst _ _

/-- The target of an arrow out of a value of `F`. -/
noncomputable def π : arrowsFrom F ⟶ D := Limits.pullback.snd _ _ ≫ arrowEnd D 1

variable {F}

/-- The family of arrows of a map to `arrowsFrom F`, as a homotopy. -/
noncomputable def homotopy (f : Z ⟶ arrowsFrom F) : Z ⊗ Δ[1] ⟶ D :=
  lift (snd Z Δ[1]) (fst Z Δ[1]) ≫ uncurry (f ≫ Limits.pullback.snd F (arrowEnd D 0))

/-- The ends of a family of arrows given as a homotopy. -/
theorem comp_arrowEnd (H : Z ⊗ Δ[1] ⟶ D) (i : Fin 2) :
    curry (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ H) ≫ arrowEnd D i =
      lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H := by
  rw [arrowEnd, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (curry (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ H)) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Z) ≫
        (Δ[1] ◁ curry (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ H)) from by
      rw [lift_whiskerLeft, Category.id_comp], Category.assoc, ← uncurry_eq, uncurry_curry]
  rw [← Category.assoc]
  congr 1

/-- The homotopy of a map starts at the values of `F`. -/
theorem ι₀_homotopy (f : Z ⟶ arrowsFrom F) : ι₀ ≫ homotopy f = (f ≫ base F) ≫ F := by
  have h := comp_arrowEnd (homotopy f) 0
  rw [homotopy, ← Category.assoc (lift (snd Δ[1] Z) _), comp_lift, lift_fst, lift_snd,
    lift_fst_snd, Category.id_comp, curry_uncurry] at h
  rw [Category.assoc, base, Limits.pullback.condition, ← Category.assoc, h]
  rfl

/-- The homotopy of a map ends at the targets. -/
theorem ι₁_homotopy (f : Z ⟶ arrowsFrom F) : ι₁ ≫ homotopy f = f ≫ π F := by
  have h := comp_arrowEnd (homotopy f) 1
  rw [homotopy, ← Category.assoc (lift (snd Δ[1] Z) _), comp_lift, lift_fst, lift_snd,
    lift_fst_snd, Category.id_comp, curry_uncurry] at h
  rw [π, ← Category.assoc, h]
  rfl

/-- The map to `arrowsFrom F` of a map to `C` and a homotopy from its image. -/
noncomputable def mk (g : Z ⟶ C) (H : Z ⊗ Δ[1] ⟶ D) (h : ι₀ ≫ H = g ≫ F) : Z ⟶ arrowsFrom F :=
  Limits.pullback.lift g (curry (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ H))
    ((comp_arrowEnd H 0).trans h).symm

/-- The object of `C` of the map of a pair. -/
theorem mk_base (g : Z ⟶ C) (H : Z ⊗ Δ[1] ⟶ D) (h : ι₀ ≫ H = g ≫ F) : mk g H h ≫ base F = g :=
  Limits.pullback.lift_fst _ _ _

/-- The homotopy of the map of a pair. -/
theorem homotopy_mk (g : Z ⟶ C) (H : Z ⊗ Δ[1] ⟶ D) (h : ι₀ ≫ H = g ≫ F) :
    homotopy (mk g H h) = H := by
  rw [homotopy, mk, Limits.pullback.lift_snd, uncurry_curry, ← Category.assoc, comp_lift,
    lift_fst, lift_snd, lift_fst_snd, Category.id_comp]

/-- The homotopy of a restricted map is the restricted homotopy. -/
theorem homotopy_comp (i : Z' ⟶ Z) (f : Z ⟶ arrowsFrom F) :
    homotopy (i ≫ f) = (i ▷ Δ[1]) ≫ homotopy f := by
  rw [homotopy, homotopy, Category.assoc, uncurry_natural_left, ← Category.assoc,
    ← Category.assoc]
  rfl

/-- A map is determined by its map to `C` and its homotopy. -/
theorem hom_ext {f f' : Z ⟶ arrowsFrom F} (h : f ≫ base F = f' ≫ base F)
    (h' : homotopy f = homotopy f') : f = f' := by
  refine Limits.pullback.hom_ext h (uncurry_injective ?_)
  have := congrArg (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ ·) h'
  simpa only [homotopy, ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd,
    Category.id_comp] using this

end arrowsFrom

/-- The pullback `F / d` of the fat slice over `d` along `F`. -/
noncomputable abbrev overObjects (F : C ⟶ D) (d : D _⦋0⦌) : SSet.{u} :=
  Limits.pullback F (altSliceOver.forget (SSet.yonedaEquiv.symm d))

namespace overObjects

variable {F : C ⟶ D} {d : D _⦋0⦌}

/-- The object of `C` of an object over `d`. -/
noncomputable def base (F : C ⟶ D) (d : D _⦋0⦌) : overObjects F d ⟶ C :=
  Limits.pullback.fst _ _

/-- The cocone of a map to `F / d`. -/
noncomputable def homotopy (f : Z ⟶ overObjects F d) : Z ⊗ Δ[1] ⟶ D :=
  ((f ≫ Limits.pullback.snd _ _) ▷ Δ[1]) ≫ altSliceOver.cocone d

/-- The cocone of a map starts at the values of `F`. -/
theorem ι₀_homotopy (f : Z ⟶ overObjects F d) : ι₀ ≫ homotopy f = (f ≫ base F d) ≫ F := by
  rw [homotopy, ι₀_comp_assoc, altSliceOver.ι₀_cocone, Category.assoc, Category.assoc, base,
    Limits.pullback.condition]

/-- The cocone of a map ends at `d`. -/
theorem ι₁_homotopy (f : Z ⟶ overObjects F d) : ι₁ ≫ homotopy f = SSet.const d := by
  rw [homotopy, ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]

/-- The map to `F / d` of a map to `C` and a homotopy from its image to `d`. -/
noncomputable def mk (g : Z ⟶ C) (R : Z ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ R = g ≫ F)
    (h₁ : ι₁ ≫ R = SSet.const d) : Z ⟶ overObjects F d :=
  Limits.pullback.lift g (altSliceOver.lift ((fst Z Δ[0] ▷ Δ[1]) ≫ R) (g ≫ F)
    (by rw [ι₀_comp_assoc, h₀])
    (by rw [ι₁_comp_assoc, h₁, comp_const, SSet.yonedaEquiv_symm_zero, comp_const]))
    (altSliceOver.lift_forget _ _ _ _).symm

/-- The object of `C` of the map of a pair. -/
theorem mk_base (g : Z ⟶ C) (R : Z ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ R = g ≫ F)
    (h₁ : ι₁ ≫ R = SSet.const d) : mk g R h₀ h₁ ≫ base F d = g :=
  Limits.pullback.lift_fst _ _ _

/-- The cocone of the map of a pair. -/
theorem homotopy_mk (g : Z ⟶ C) (R : Z ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ R = g ≫ F)
    (h₁ : ι₁ ≫ R = SSet.const d) : homotopy (mk g R h₀ h₁) = R := by
  let s : Z ⟶ Z ⊗ Δ[0] := lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have hs : (s ▷ Δ[1]) ≫ (fst Z Δ[0] ▷ Δ[1]) = 𝟙 _ := by
    rw [← comp_whiskerRight, lift_fst, id_whiskerRight]
  rw [homotopy, mk, Limits.pullback.lift_snd, ← Category.id_comp (_ ≫ altSliceOver.cocone d), ← hs,
    Category.assoc, altSliceOver.whiskerRight_comp_cocone, altSliceOver.lift_eval,
    ← Category.assoc, hs, Category.id_comp]

/-- The cocone of a restricted map is the restricted cocone. -/
theorem homotopy_comp (i : Z' ⟶ Z) (f : Z ⟶ overObjects F d) :
    homotopy (i ≫ f) = (i ▷ Δ[1]) ≫ homotopy f := by
  rw [homotopy, homotopy, ← comp_whiskerRight_assoc, Category.assoc]

/-- A map is determined by its map to `C` and its cocone. -/
theorem hom_ext {f f' : Z ⟶ overObjects F d} (h : f ≫ base F d = f' ≫ base F d)
    (h' : homotopy f = homotopy f') : f = f' :=
  Limits.pullback.hom_ext h (altSliceOver.hom_ext_cocone h')

/-- An arrow out of a value of `F`, as an object over its target. -/
noncomputable def ofArrow (m : (arrowsFrom F) _⦋0⦌) :
    (overObjects F ((arrowsFrom.π F).app _ m)) _⦋0⦌ :=
  SSet.yonedaEquiv (mk (SSet.yonedaEquiv.symm m ≫ arrowsFrom.base F)
    (arrowsFrom.homotopy (SSet.yonedaEquiv.symm m)) (arrowsFrom.ι₀_homotopy _)
    (by rw [arrowsFrom.ι₁_homotopy, SSet.yonedaEquiv_symm_zero, const_comp]))

end overObjects

/-- A simplex of a boundary all whose vertices are the vertex `i` is the constant one. -/
theorem boundary_eq_const {n : ℕ} {i : Fin (n + 2)} {q : ℕ}
    (a : (∂Δ[n + 1] : SSet.{u}) _⦋q⦌) (h : ∀ l, a.1 l = i) :
    a = (SSet.const (boundaryVertex n i) : (∂Δ[n + 1] : SSet.{u}) ⟶ _).app _ a :=
  Subtype.ext (stdSimplex.ext _ _ fun l => h l)

namespace arrowsFrom

variable [Quasicategory D] {F : C ⟶ D}

/-- A vertex of `arrowsFrom F` that is strongly final among the objects over its target is final
over `D`. -/
theorem isFinalOver_π (m : (arrowsFrom F) _⦋0⦌)
    (hm : IsStronglyFinal (overObjects.ofArrow m)) : IsFinalOver (π F) m := by
  intro n σ τ hστ hlast
  let d : D _⦋0⦌ := (π F).app _ m
  let L : Fin (n + 2) := Fin.last (n + 1)
  let pm : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n L
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let H : (A : SSet.{u}) ⊗ Δ[1] ⟶ D := homotopy σ
  have hH₁ : ι₁ ≫ H = A.ι ≫ τ := (ι₁_homotopy σ).trans hστ
  -- the collapse of the simplex onto its last vertex
  let col : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
    mapOfPair ⟨fun x => if x.2 = 0 then x.1 else L, fun x y h => by
      dsimp only
      by_cases hy : y.2 = 0
      · rw [if_pos hy, if_pos (le_antisymm (h.2.trans hy.le) (Fin.zero_le _))]
        exact h.1
      · rw [if_neg hy]
        exact Fin.le_last _⟩
  let Lc : Δ[n + 1] ⊗ Δ[1] ⟶ D := col ≫ τ
  have hLc₀ : ι₀ ≫ Lc = τ := by
    rw [← Category.assoc]
    conv_rhs => rw [← Category.id_comp τ]
    congr 1
    ext ⟨⟨q⟩⟩ x
    rfl
  have hd : τ.app _ (stdSimplex.obj₀Equiv.symm L) = d := by
    have := congrArg (fun f => f.app _ pm) hστ
    exact this.symm.trans (congrArg ((π F).app _) hlast)
  have hLcL : ∀ (q : ℕ) (x : (Δ[n + 1] : SSet.{u}) _⦋q⦌) (s : (Δ[1] : SSet.{u}) _⦋q⦌),
      (∀ l, x l = L) → Lc.app _ (x, s) = D.map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op d := by
    intro q x s hx
    have : col.app _ (x, s) =
        (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm L) :=
      stdSimplex.ext _ _ fun l => by
        change (if s l = 0 then x l else L) = L
        split_ifs
        exacts [hx l, rfl]
    refine (congrArg (τ.app _) this).trans ?_
    rw [NatTrans.naturality_apply, hd]
  -- compose the boundary with the collapse
  let ε : Δ[1] ⟶ D := lift (SSet.const pm) (𝟙 Δ[1]) ≫ H
  let V : (A : SSet.{u}).Subcomplex := (stdSimplex.face {L}).preimage A.ι
  have hV : ∀ (k : SimplexCategoryᵒᵖ) (a : (A : SSet.{u}).obj k), a ∈ V.obj k →
      ∀ t, H.app k (a, t) = ε.app k t := by
    rintro ⟨⟨q⟩⟩ a ha t
    refine congrArg (fun b => H.app _ (b, t)) ?_
    exact boundary_eq_const a fun l => Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ a.1).1 ha l)
  let f₀₁ : (A : SSet.{u}) ⊗ Δ[2] ⟶ D :=
    lift (fst _ _) (snd _ _ ≫ stdSimplex.σ 1) ≫ H
  let f₁₂ : (A : SSet.{u}) ⊗ Δ[2] ⟶ D :=
    lift (fst _ _ ≫ A.ι) (snd _ _ ≫ stdSimplex.σ 0) ≫ Lc
  let fV : (A : SSet.{u}) ⊗ Δ[2] ⟶ D := snd _ _ ≫ stdSimplex.σ 1 ≫ ε
  let P₀₁ : ((A : SSet.{u}) ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd _ _)
  let P₁₂ : ((A : SSet.{u}) ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd _ _)
  let PV : ((A : SSet.{u}) ⊗ Δ[2]).Subcomplex := V.preimage (fst _ _)
  have hend₁ : ∀ (k : SimplexCategoryᵒᵖ) (w : (Δ[2] : SSet.{u}).obj k),
      w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj k →
        (stdSimplex.σ (n := 1) 1).app k w = endSimplex k 1 := by
    rintro ⟨⟨q⟩⟩ w hw
    refine stdSimplex.ext _ _ fun j => ?_
    have := (stdSimplex.mem_face_iff _ w).1 hw j
    change Fin.predAbove 1 (w j) = 1
    generalize w j = i at this
    fin_cases i <;> simp_all <;> rfl
  have hend₀ : ∀ (k : SimplexCategoryᵒᵖ) (w : (Δ[2] : SSet.{u}).obj k),
      w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj k →
        (stdSimplex.σ (n := 1) 0).app k w = endSimplex k 0 := by
    rintro ⟨⟨q⟩⟩ w hw
    refine stdSimplex.ext _ _ fun j => ?_
    have := (stdSimplex.mem_face_iff _ w).1 hw j
    change Fin.predAbove 0 (w j) = 0
    generalize w j = i at this
    fin_cases i <;> simp_all
  have hH₁' : ∀ k a, H.app k (a, endSimplex k 1) = τ.app k a.1 := fun k a =>
    congrArg (fun f : (A : SSet.{u}) ⟶ D => f.app k a) hH₁
  have hLc₀' : ∀ k x, Lc.app k (x, endSimplex k 0) = τ.app k x := fun k x =>
    congrArg (fun f : Δ[n + 1] ⟶ D => f.app k x) hLc₀
  obtain ⟨g, hg₀₁, hg₁₂⟩ := exists_glue P₀₁ P₁₂ (P₀₁ ⊔ P₁₂) le_rfl (P₀₁.ι ≫ f₀₁) (P₁₂.ι ≫ f₁₂)
    (by
      rintro k ⟨a, w⟩ h₁ h₂
      change H.app k (a, (stdSimplex.σ (n := 1) 1).app k w) =
        Lc.app k (a.1, (stdSimplex.σ (n := 1) 0).app k w)
      rw [hend₁ k w h₂, hend₀ k w h₁]
      exact (hH₁' k a).trans (hLc₀' k a.1).symm)
  have hhorn : ∀ (k : SimplexCategoryᵒᵖ) (w : (Δ[2] : SSet.{u}).obj k),
      w ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj k →
        w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj k ∨
        w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj k := by
    intro k w hw
    rw [← horn₂₁.sq.sup_eq] at hw
    exact hw
  obtain ⟨f, hfV, hf⟩ := exists_glue PV (P₀₁ ⊔ P₁₂) (V.unionProd Λ[2, 1]) (by
      intro k x hx
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
      · exact Or.inr ((hhorn k x.2 h).imp id id)
      · exact Or.inl h) (PV.ι ≫ fV) g (by
    rintro k ⟨a, w⟩ hV' hB
    rcases id hB with h | h
    · refine Eq.trans ?_ (hg₀₁ _ _ hB h).symm
      exact (hV k a hV' _).symm
    · refine Eq.trans ?_ (hg₁₂ _ _ hB h).symm
      obtain ⟨⟨q⟩⟩ := k
      change ε.app _ ((stdSimplex.σ (n := 1) 1).app _ w) = Lc.app _ (a.1, _)
      rw [hend₁ _ w h, ← hV _ a hV']
      refine (hH₁' _ a).trans ((hLc₀' _ a.1).symm.trans ?_)
      have hx := fun l => Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ a.1).1 hV' l)
      exact (hLcL q a.1 _ hx).trans (hLcL q a.1 _ hx).symm)
  obtain ⟨T, hT⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι V
    (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))) f
  have hmem : ∀ (k : SimplexCategoryᵒᵖ) (x : ((A : SSet.{u}) ⊗ Δ[2]).obj k)
      (hx : x ∈ (V.unionProd Λ[2, 1]).obj k), T.app k x = f.app k ⟨x, hx⟩ :=
    fun k x hx ↦ congrArg (fun φ ↦ φ.app k ⟨x, hx⟩) hT
  have h₀₁le : (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex) ≤ Λ[2, 1] :=
    horn₂₁.sq.le₂₄
  have h₁₂le : (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex) ≤ Λ[2, 1] :=
    horn₂₁.sq.le₃₄
  have hT₀₁ : ∀ k a w, w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj k →
      T.app k (a, w) = H.app k (a, (stdSimplex.σ (n := 1) 1).app k w) := fun k a w hw => by
    have hq := (Subcomplex.mem_unionProd_iff V Λ[2, 1] (a, w)).2 (Or.inl (h₀₁le _ hw))
    exact (hmem k (a, w) hq).trans ((hf k (a, w) hq (Or.inl hw)).trans
      (hg₀₁ k (a, w) (Or.inl hw) hw))
  have hT₁₂ : ∀ k a w, w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj k →
      T.app k (a, w) = Lc.app k (a.1, (stdSimplex.σ (n := 1) 0).app k w) := fun k a w hw => by
    have hq := (Subcomplex.mem_unionProd_iff V Λ[2, 1] (a, w)).2 (Or.inl (h₁₂le _ hw))
    exact (hmem k (a, w) hq).trans ((hf k (a, w) hq (Or.inr hw)).trans
      (hg₁₂ k (a, w) (Or.inr hw) hw))
  have hTV : ∀ k a w, a ∈ V.obj k →
      T.app k (a, w) = ε.app k ((stdSimplex.σ (n := 1) 1).app k w) := fun k a w ha => by
    have hq := (Subcomplex.mem_unionProd_iff V Λ[2, 1] (a, w)).2 (Or.inr ha)
    exact (hmem k (a, w) hq).trans (hfV k (a, w) hq ha)
  -- the boundary in `F / d`
  let R : (A : SSet.{u}) ⊗ Δ[1] ⟶ D := ((A : SSet.{u}) ◁ stdSimplex.δ 1) ≫ T
  have hmemδ : ∀ (k : SimplexCategoryᵒᵖ) (i : Fin 3) (s : Finset (Fin 3)) (j : Fin 2),
      (i.succAbove j ∈ s) → (stdSimplex.δ (n := 1) i).app k (endSimplex.{u} k j) ∈
        (stdSimplex.face s : (Δ[2] : SSet.{u}).Subcomplex).obj k := fun k i s j hj => by
    rw [stdSimplex.mem_face_iff]
    exact fun _ => hj
  have hR₀ : ι₀ ≫ R = (σ ≫ base F) ≫ F := by
    rw [← ι₀_homotopy σ]
    ext k a
    refine (hT₀₁ k a _ (hmemδ k 1 {0, 1} 0 (by decide))).trans ?_
    exact congrArg (fun t => H.app k (a, t)) (stdSimplex.ext _ _ fun _ => rfl)
  have hR₁ : ι₁ ≫ R = SSet.const d := by
    ext ⟨⟨q⟩⟩ a
    refine (hT₁₂ _ a _ (hmemδ (op ⦋q⦌) 1 {1, 2} 1 (by decide))).trans ?_
    have : (a.1, (stdSimplex.σ (n := 1) 0).app (op ⦋q⦌) ((stdSimplex.δ (n := 1) 1).app (op ⦋q⦌)
        (endSimplex (op ⦋q⦌) 1))) = ((a.1, endSimplex (op ⦋q⦌) 1) : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).obj (op ⦋q⦌)) :=
      Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)
    rw [this]
    have hc : col.app (op ⦋q⦌) (a.1, endSimplex (op ⦋q⦌) 1) =
        (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm L) :=
      stdSimplex.ext _ _ fun l =>
        show (if (1 : Fin 2) = 0 then a.1 l else L) = L from if_neg (by decide)
    refine (congrArg (τ.app (op ⦋q⦌)) hc).trans ?_
    rw [NatTrans.naturality_apply, hd]
    rfl
  let σ₀ := overObjects.mk (σ ≫ base F) R hR₀ hR₁
  obtain ⟨ρ, hρ⟩ := hm n σ₀ (by
    rw [overObjects.ofArrow, ← SSet.yonedaEquiv.symm_apply_eq]
    have e : SSet.yonedaEquiv.symm m = SSet.yonedaEquiv.symm pm ≫ σ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hlast.symm
    have e' : SSet.yonedaEquiv.symm (σ₀.app _ pm) = SSet.yonedaEquiv.symm pm ≫ σ₀ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [e']
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, overObjects.mk_base, e, Category.assoc]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, overObjects.homotopy_mk, e,
        homotopy_comp]
      ext ⟨⟨q⟩⟩ ⟨z, t⟩
      have hz : ∀ l, ((SSet.yonedaEquiv.symm pm).app (op ⦋q⦌) z).1 l = L := fun l => rfl
      have hzV : (SSet.yonedaEquiv.symm pm).app (op ⦋q⦌) z ∈ V.obj (op ⦋q⦌) := by
        change _ ∈ (stdSimplex.face {L} : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋q⦌)
        rw [stdSimplex.mem_face_iff]
        exact fun l => Finset.mem_singleton.2 (hz l)
      refine (hTV _ _ _ hzV).trans ((hV _ _ hzV _).symm.trans ?_)
      exact congrArg (fun s => H.app _ (_, s))
        (stdSimplex.ext _ _ fun l => (by decide : ∀ r : Fin 2,
          Fin.predAbove 1 ((1 : Fin 3).succAbove r) = r) (t l)))
  let g₁ : Δ[n + 1] ⟶ C := ρ ≫ overObjects.base F d
  let R₁ : Δ[n + 1] ⊗ Δ[1] ⟶ D := overObjects.homotopy ρ
  have hg : A.ι ≫ g₁ = σ ≫ base F := by
    rw [← Category.assoc, hρ, overObjects.mk_base]
  have hR₁A : (A.ι ▷ Δ[1]) ≫ R₁ = R := by
    rw [← overObjects.homotopy_comp, hρ, overObjects.homotopy_mk]
  -- the square between the filler and the collapse
  let toTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
    mapOfPair ⟨fun x => if x.2 = 0 then (if x.1 = 0 then 0 else 1) else 2, by
      have : ∀ a b a' b' : Fin 2, a ≤ a' → b ≤ b' →
          (if b = 0 then (if a = 0 then (0 : Fin 3) else 1) else 2) ≤
            (if b' = 0 then (if a' = 0 then (0 : Fin 3) else 1) else 2) := by decide
      exact fun x y h => this _ _ _ _ h.1 h.2⟩
  let S : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex := A.preimage (fst _ _)
  let GS : (S : SSet.{u}) ⊗ Δ[1] ⟶ D :=
    lift (fst _ _ ≫ Subcomplex.lift (S.ι ≫ fst _ _) (by
        rintro k _ ⟨x, rfl⟩
        exact x.2))
      (lift (snd _ _) (fst _ _ ≫ S.ι ≫ snd _ _) ≫ toTriangle) ≫ T
  obtain ⟨f', hf'₀, hf'₁, hf'S⟩ := exists_glueEnds S GS R₁ Lc (by
      ext ⟨⟨q⟩⟩ ⟨⟨x, r⟩, hx⟩
      refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋q⦌) (⟨x, hx⟩, r)) hR₁A).symm
      refine congrArg (fun w => T.app _ (⟨x, hx⟩, w)) (stdSimplex.ext _ _ fun l => ?_)
      exact (by decide : ∀ b : Fin 2, (if b = 0 then (if (0 : Fin 2) = 0 then (0 : Fin 3) else 1)
        else 2) = (1 : Fin 3).succAbove b) (r l))
    (by
      ext ⟨⟨q⟩⟩ ⟨⟨x, r⟩, hx⟩
      have hw : toTriangle.app _ (endSimplex (op ⦋q⦌) 1, r) ∈
          (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋q⦌) := by
        rw [stdSimplex.mem_face_iff]
        exact fun l => (by decide : ∀ b : Fin 2, (if b = 0 then
          (if (1 : Fin 2) = 0 then (0 : Fin 3) else 1) else 2) ∈ ({1, 2} : Finset (Fin 3))) (r l)
      refine (hT₁₂ _ ⟨x, hx⟩ _ hw).trans ?_
      refine congrArg (fun t => Lc.app _ (x, t)) (stdSimplex.ext _ _ fun l => ?_)
      exact (by decide : ∀ b : Fin 2, Fin.predAbove 0 (if b = 0 then
        (if (1 : Fin 2) = 0 then (0 : Fin 3) else 1) else 2) = b) (r l))
  let W : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex := A.unionProd ∂Δ[1]
  let perm : (Δ[n + 1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((Δ[n + 1] ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  let G : (W : SSet.{u}) ⊗ Δ[1] ⟶ D :=
    Subcomplex.lift ((W.ι ▷ Δ[1]) ≫ perm) (by
      rintro k _ ⟨⟨⟨⟨x, s⟩, hw⟩, r⟩, rfl⟩
      refine (Subcomplex.mem_unionProd_iff S ∂Δ[1] _).2 ?_
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hw with h | h
      · exact Or.inl h
      · exact Or.inr h) ≫ f'
  have hW : ∀ x : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌, x ∈ W.obj (op ⦋0⦌) := fun x =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  have hG₁ : ι₁ ≫ G = W.ι ≫ SSet.const d := by
    ext ⟨⟨q⟩⟩ ⟨⟨x, s⟩, hw⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hw with h | h
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases i
      · refine (hf'₀ _ _ rfl).trans ?_
        exact congrArg (fun φ => φ.app (op ⦋q⦌) x) (overObjects.ι₁_homotopy ρ)
      · refine (hf'₁ _ _ rfl).trans ?_
        have hc : col.app (op ⦋q⦌) (x, endSimplex (op ⦋q⦌) 1) =
            (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const (op ⦋q⦌).unop ⦋0⦌ 0).op
              (stdSimplex.obj₀Equiv.symm L) :=
          stdSimplex.ext _ _ fun l =>
            show (if (1 : Fin 2) = 0 then x l else L) = L from if_neg (by decide)
        refine (congrArg (τ.app (op ⦋q⦌)) hc).trans ?_
        rw [NatTrans.naturality_apply, hd]
        rfl
    · refine Eq.trans (hf'S _ _ (by exact h)) (Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋q⦌) ⟨x, h⟩) hR₁))
      refine congrArg (fun w => T.app (op ⦋q⦌) (⟨x, h⟩, w)) (stdSimplex.ext _ _ fun l => ?_)
      exact (by decide : ∀ a : Fin 2, (if (1 : Fin 2) = 0 then (if a = 0 then (0 : Fin 3) else 1)
        else 2) = (1 : Fin 3).succAbove 1) (s l)
  obtain ⟨Q, hQW, hQ₁⟩ := exists_cylinder_extension W hW G (SSet.const d) hG₁ fun p b hb hbW => by
    obtain ⟨x, s⟩ := b
    have hx : x (Fin.last (p + 1)) = L := by
      have hsurj : Function.Surjective (stdSimplex.asOrderHom x) := by
        by_contra h
        exact hbW ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
      obtain ⟨i, hi⟩ := hsurj L
      exact le_antisymm (Fin.le_last _)
        (hi.symm.le.trans ((stdSimplex.asOrderHom x).monotone (Fin.le_last i)))
    have hs : s (Fin.last (p + 1)) = 1 := by
      have hsurj : Function.Surjective (stdSimplex.asOrderHom s) := by
        by_contra h
        exact hbW ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      obtain ⟨i, hi⟩ := hsurj 1
      exact le_antisymm (Fin.le_last _)
        (hi.symm.le.trans ((stdSimplex.asOrderHom s).monotone (Fin.le_last i)))
    refine ⟨(Edge.InvStruct.invStructId d).ofEq ?_⟩
    refine Eq.symm ((hf'₁ _ _ ?_).trans ?_)
    · exact stdSimplex.ext _ _ fun _ => hs
    · exact (hLcL _ _ _ fun _ => hx).trans
        (congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => D.map f.op d) (Subsingleton.elim _ _))
  let Hbar : Δ[n + 1] ⊗ Δ[1] ⟶ D := ι₀ ≫ Q
  have hHends : ∀ (k : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj k) (i : Fin 2),
      (x, endSimplex k i) ∈ W.obj k := fun k x i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hQW' : ∀ (k : SimplexCategoryᵒᵖ) (q : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).obj k)
      (hq : q ∈ W.obj k), Hbar.app k q = G.app k (⟨q, hq⟩, endSimplex k 0) := fun k q hq =>
    congrArg (fun φ => φ.app k (⟨q, hq⟩, endSimplex k 0)) hQW
  refine ⟨mk g₁ Hbar ?_, hom_ext ?_ ?_, ?_⟩
  · rw [← overObjects.ι₀_homotopy ρ]
    ext k x
    exact (hQW' k _ (hHends k x 0)).trans (hf'₀ k _ rfl)
  · rw [Category.assoc, mk_base, hg]
  · rw [homotopy_comp, homotopy_mk]
    ext ⟨⟨q⟩⟩ ⟨a, s⟩
    have hq : (a.1, s) ∈ W.obj (op ⦋q⦌) := (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)
    refine (hQW' _ _ hq).trans (Eq.trans (hf'S _ _ (by exact a.2)) ?_)
    have hw : toTriangle.app _ (s, endSimplex (op ⦋q⦌) 0) ∈
        (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋q⦌) := by
      rw [stdSimplex.mem_face_iff]
      exact fun l => (by decide : ∀ a : Fin 2, (if (0 : Fin 2) = 0 then
        (if a = 0 then (0 : Fin 3) else 1) else 2) ∈ ({0, 1} : Finset (Fin 3))) (s l)
    refine (hT₀₁ _ a _ hw).trans ?_
    refine congrArg (fun t => H.app _ (a, t)) (stdSimplex.ext _ _ fun l => ?_)
    exact (by decide : ∀ b : Fin 2, Fin.predAbove 1 (if (0 : Fin 2) = 0 then
      (if b = 0 then (0 : Fin 3) else 1) else 2) = b) (s l)
  · rw [← ι₁_homotopy, homotopy_mk, ← hLc₀]
    ext k x
    exact (hQW' k _ (hHends k x 1)).trans (hf'₁ k _ rfl)

end arrowsFrom

end InfinityCat
