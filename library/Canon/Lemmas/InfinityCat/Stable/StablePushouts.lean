import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.Monadicity.FamilyCalculus
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.Stable.FunctorCofibres
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence

/-!
# Finite colimits in stable ∞-categories

In a stable ∞-category every span `b ← a → c` extends to a pushout square.  The edge `a ⟶ b` is
the right side of a pushout square with zero lower left corner `0`, that of its fibre `w`; the
composite `w ⟶ a ⟶ c` has a pushout along `w ⟶ 0`; and by the universal property of the first
square the two form a rectangle, whose right square is the one sought.  With a zero object this
gives all finite colimits (Lurie, *Higher algebra*, Proposition 1.1.3.4).

## Main results

* `InfinityCat.exists_pushoutSquare_of_stable`: pushouts exist.
* `InfinityCat.hasFiniteColimits_of_stable`: finite colimits exist.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The upper row of the square. -/
def squareTopRow : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The column `i` of the square. -/
def squareColumn (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

/-- A map out of the span of the square, read on its arms. -/
theorem squareSpan_app_eq (q : (squareSpan : SSet.{u}) ⟶ C) {d : SimplexCategoryᵒᵖ}
    (p : (squareSpan : SSet.{u}).obj d) :
    ((∀ l, stdSimplex.asOrderHom p.1.1 l = 0) →
        q.app d p = q.app d ((Subcomplex.lift (squareColumn 0) (B := squareSpan) (by
          rintro d _ ⟨y, rfl⟩
          exact Or.inl fun _ => rfl)).app d p.1.2)) ∧
      ((∀ l, stdSimplex.asOrderHom p.1.2 l = 0) →
        q.app d p = q.app d ((Subcomplex.lift squareTopRow (B := squareSpan) (by
          rintro d _ ⟨y, rfl⟩
          exact Or.inr fun _ => rfl)).app d p.1.1)) := by
  refine ⟨fun h => congrArg (q.app d) (Subtype.ext ?_),
    fun h => congrArg (q.app d) (Subtype.ext ?_)⟩
  · exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => (h l).trans rfl) rfl
  · exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (h l).trans rfl)

variable [Quasicategory C]

/-- Two composable maps from the interval bound a triangle. -/
theorem exists_triangle_of_composable (a b : (Δ[1] : SSet.{u}) ⟶ C)
    (h : stdSimplex.δ 0 ≫ a = stdSimplex.δ 1 ≫ b) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ 2 ≫ σ = a ∧ stdSimplex.δ 0 ≫ σ = b := by
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (i := (1 : Fin 3)) (by decide) (by decide)
    (horn₂₁.isPushout.desc a b h)
  refine ⟨σ, ?_, ?_⟩
  · rw [← horn₂₁.isPushout.inl_desc a b h, hσ, horn.ι_ι_assoc]
  · rw [← horn₂₁.isPushout.inr_desc a b h, hσ, horn.ι_ι_assoc]

/-- **In a stable ∞-category every span extends to a pushout square.** -/
theorem exists_pushoutSquare_of_stable (hC : IsStableCategory C)
    (q : (squareSpan : SSet.{u}) ⟶ C) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, squareSpan.ι ≫ z = q ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  let f : (Δ[1] : SSet.{u}) ⟶ C := Subcomplex.lift (squareColumn 0) (B := squareSpan) (by
    rintro d _ ⟨y, rfl⟩
    exact Or.inl fun _ => rfl) ≫ q
  let g : (Δ[1] : SSet.{u}) ⟶ C := Subcomplex.lift squareTopRow (B := squareSpan) (by
    rintro d _ ⟨y, rfl⟩
    exact Or.inr fun _ => rfl) ≫ q
  -- the fibre square of `f`
  obtain ⟨r, hrf, hr₀, hr⟩ : ∃ r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, squareColumn 1 ≫ r = f ∧
      IsZeroVertex C (r.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map r) ((unitSquareTriangle 1 0).map r) := by
    obtain ⟨x', y'', g', f', g'', h, τ₁, τ₂, hy, hpb⟩ :=
      hC.exists_fiber (Edge.mk (SSet.yonedaEquiv f) rfl rfl)
    obtain ⟨w, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hw, -⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂
    have hz : IsZeroVertex C (w.app _ (unitSquareVertex 0 1)) := hw.symm ▸ hy
    refine ⟨w, SSet.yonedaEquiv.injective ?_, hz, (isPullbackSquare_iff_isPushoutSquare hC w hz).1
      ((NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map w)
        (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂).2 hpb)⟩
    refine Eq.trans ?_ ((congrArg (C.δ 0) h₂).trans τ₂.d₀)
    refine Eq.trans ?_ ((unitSquareTriangle 1 0).map w).d₀.symm
    exact congrArg (w.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  -- the upper row of the rectangle
  obtain ⟨σ, hσ₂, hσ₀⟩ := exists_triangle_of_composable (squareTopRow ≫ r) g (by
    have e : stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ f := by
      simp only [f, g, ← Category.assoc]
      refine congrArg (· ≫ q) ?_
      refine (cancel_mono squareSpan.ι).1 ?_
      ext d y <;>
      · refine SSet.stdSimplex.ext _ _ fun l => ?_
        have h0 : stdSimplex.asOrderHom y l = 0 := Subsingleton.elim (α := Fin 1) _ _
        first
          | exact (congrArg (fun a => (1 : Fin 2).succAbove a) h0).trans rfl
          | exact ((congrArg (fun a => (1 : Fin 2).succAbove a) h0).trans rfl).symm
    rw [e, ← hrf]
    simp only [← Category.assoc]
    refine congrArg (· ≫ r) ?_
    ext d y <;>
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      have h0 : stdSimplex.asOrderHom y l = 0 := Subsingleton.elim (α := Fin 1) _ _
      first
        | exact (congrArg (fun a => (0 : Fin 2).succAbove a) h0).trans rfl
        | exact ((congrArg (fun a => (1 : Fin 2).succAbove a) h0).trans rfl).symm)
  -- the rim of the rectangle
  let A : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun d => {x | ∀ l, stdSimplex.asOrderHom x.2 l = 0}
      map := fun φ _ h l => h (φ.unop.toOrderHom l) }
  let B : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun d => {x | ∀ l, stdSimplex.asOrderHom x.1 l = 0}
      map := fun φ _ h l => h (φ.unop.toOrderHom l) }
  obtain ⟨R, hRA, hRB⟩ := exists_glue A B rectangleRim (fun _ _ hx => hx)
    (A.ι ≫ fst _ _ ≫ σ) (B.ι ≫ snd _ _ ≫ squareColumn 0 ≫ r) (fun d x hA hB => by
      refine Eq.trans ?_ ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C => φ.app d (endSimplex d 0))
        hσ₂).trans ?_)
      · exact congrArg (σ.app d) (SSet.stdSimplex.ext _ _ fun l => (hB l).trans rfl)
      · exact congrArg (r.app d) (Prod.ext rfl
          (SSet.stdSimplex.ext _ _ fun l => ((hA l).trans rfl).symm)))
  -- on the span, the left end of the cylinder is the fibre square
  have hR₂ : ∀ d (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d) (hp : p ∈ squareSpan.obj d),
      R.app d ⟨_, leftCylinder_mem_rim hp (endSimplex d 0)⟩ = r.app d p := by
    rintro d p (hp | hp)
    · refine (hRB d (leftCylinder.app d (p, endSimplex d 0)) _ fun l =>
        (congrArg (fun a => (![![0, 0], ![1, 2]] a (0 : Fin 2) : Fin 3)) (hp l)).trans rfl).trans ?_
      exact congrArg (r.app d) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (hp l).symm) rfl)
    · refine (hRA d (leftCylinder.app d (p, endSimplex d 0)) _ hp).trans (Eq.trans ?_
        ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C => φ.app d p.1) hσ₂).trans ?_))
      · exact congrArg (fun x : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d => σ.app d x.1)
          (leftCylinder_end 0 d p)
      · exact congrArg (r.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (hp l).symm))
  -- the pushout on the outer span
  let G : (squareSpan : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    Subcomplex.lift (squareSpan.ι ▷ Δ[1] ≫ leftCylinder) (B := rectangleRim) (by
      rintro d _ ⟨⟨⟨p, hp⟩, t⟩, rfl⟩
      exact leftCylinder_mem_rim hp t) ≫ R
  obtain ⟨zo, hzo, hpo⟩ := exists_pushoutSquare_of_isZeroVertex hC (ι₁ ≫ G) (by
    refine cast (congrArg (IsZeroVertex C) ?_) hr₀
    refine ((hRB _ _ _ fun l => ?_).trans ?_).symm
    · exact rfl
    · rfl)
  obtain ⟨F₀, hF₀, hF₁, hFS⟩ := exists_glueEnds (S := squareSpan) (G := G) (g₀ := r) (g₁ := zo)
    (by
      ext d ⟨p, hp⟩
      exact hR₂ d p hp) hzo.symm
  obtain ⟨F, hF⟩ := IsInitialExtension.exists_extension
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) (fun b => by simp [boundary_obj_eq_univ]) F₀
    fun k b _ hb => by
      convert isInitialExtension_squareSpan_of_isPushoutSquare r hr using 1
      ext d p
      refine hF₀ d _ (SSet.stdSimplex.ext _ _ fun l => ?_)
      exact asOrderHom_zero_of_not_mem_boundary hb
  have hmem : ∀ d i, endSimplex d i ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d :=
    fun d i hu => by
      obtain ⟨l, hl⟩ := hu (1 - i)
      exact (by decide : ∀ i : Fin 2, i ≠ 1 - i) i (hl.symm.trans rfl).symm
  have hFr : ∀ d p, F.app d (p, endSimplex d 0) = r.app d p := fun d p =>
    (congrArg (fun φ => φ.app d ⟨(p, endSimplex d 0), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (hmem d 0))⟩) hF).trans (hF₀ d _ rfl)
  have hFz : ∀ d p, F.app d (p, endSimplex d 1) = zo.app d p := fun d p =>
    (congrArg (fun φ => φ.app d ⟨(p, endSimplex d 1), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (hmem d 1))⟩) hF).trans (hF₁ d _ rfl)
  have hFG : ∀ d p (hp : p ∈ squareSpan.obj d) t,
      F.app d (p, t) = R.app d ⟨_, leftCylinder_mem_rim hp t⟩ := fun d p hp t =>
    (congrArg (fun φ => φ.app d ⟨(p, t), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr hp)⟩) hF).trans (hFS d _ hp)
  -- the rectangle
  let D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ toLeftCylinder ≫ F
  have hl : stdSimplex.δ 2 ▷ Δ[1] ≫ D = r := by
    ext d ⟨a, b⟩
    refine Eq.trans (congrArg (F.app d) (show toLeftCylinder.app d
      (endSimplex d 0, (stdSimplex.δ.{u} 2 ▷ (Δ[1] : SSet.{u})).app d (a, b)) =
        ((a, b), endSimplex d 0) from Prod.ext (Prod.ext ?_ rfl) ?_)) (hFr d (a, b))
    · exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ a : Fin 2,
        (![0, 1, 1] ((2 : Fin 3).succAbove a) : Fin 2) = a) _
    · exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ a : Fin 2,
        max (![0, 0, 1] ((2 : Fin 3).succAbove a)) (0 : Fin 2) = 0) _
  -- the outer square moves to the pushout on the outer span
  let H : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (fst _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
      mapOfPair ⟨fun p => max p.1 p.2, fun p q h => max_le_max h.1 h.2⟩) ≫ F
  let e : Monadicity.FamilyArrow (stdSimplex.δ 1 ▷ Δ[1] ≫ D) zo :=
    { map := H
      src := by
        ext d ⟨a, b⟩
        refine congrArg (F.app d) (Prod.ext (Prod.ext ?_ rfl) ?_)
        · exact SSet.stdSimplex.ext _ _ fun l => ((by decide : ∀ a : Fin 2,
            (![0, 1, 1] ((1 : Fin 3).succAbove a) : Fin 2) = a) _).symm
        · exact SSet.stdSimplex.ext _ _ fun l => ((by decide : ∀ a : Fin 2,
            max (![0, 0, 1] ((1 : Fin 3).succAbove a)) (0 : Fin 2) = max a 0) _).symm
      tgt := by
        ext d ⟨a, b⟩
        refine Eq.trans (congrArg (F.app d) (show ((a, b), (mapOfPair
            ⟨fun p : Fin 2 × Fin 2 => max p.1 p.2, fun p q h => max_le_max h.1 h.2⟩).app d
              (a, endSimplex d 1)) = ((a, b), endSimplex d 1) from Prod.ext rfl ?_)) (hFz d (a, b))
        exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ a : Fin 2, max a 1 = 1) _ }
  have he : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).IsInvertibleEdge e.edge.edge := by
    refine isInvertibleEdge_curry_of_components H fun k => ?_
    suffices h : ∃ v, lift (SSet.const k) (𝟙 Δ[1]) ≫ H = SSet.const v by
      obtain ⟨v, hv⟩ := h
      rw [hv]
      exact ⟨(Edge.InvStruct.invStructId v).ofEq
        ((const_app_edge v (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm)⟩
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (stdSimplex.asOrderHom k.1 0) with h | h
    · have hk : k ∈ squareSpan.obj (op ⦋0⦌) :=
        Or.inl fun l => by rw [Subsingleton.elim (α := Fin 1) l 0, h]
      refine ⟨r.app _ k, ?_⟩
      ext d t
      have hkd := squareSpan.map (SimplexCategory.const d.unop ⦋0⦌ 0).op hk
      refine (hFG d _ hkd _).trans (Eq.trans ?_ ((hR₂ d _ hkd).trans
        (NatTrans.naturality_apply r _ k)))
      refine congrArg (R.app d) (Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl))
      have key : ∀ a t : Fin 2, a = 0 →
          (![![0, 0], ![1, 2]] a (max a t) : Fin 3) = ![![0, 0], ![1, 2]] a 0 := by decide
      exact key _ _ h
    · refine ⟨zo.app _ k, ?_⟩
      ext d t
      let kd := ((Δ[1] : SSet.{u}) ⊗ Δ[1]).map (SimplexCategory.const d.unop ⦋0⦌ 0).op k
      refine Eq.trans (congrArg (F.app d) (show (kd, (mapOfPair
          ⟨fun p : Fin 2 × Fin 2 => max p.1 p.2, fun p q h => max_le_max h.1 h.2⟩).app d
            (kd.1, t)) = (kd, endSimplex d 1) from Prod.ext rfl ?_)) ((hFz d _).trans
        (NatTrans.naturality_apply zo _ k))
      refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact (congrArg (fun a => max a (stdSimplex.asOrderHom t l)) h).trans
        (max_eq_left (Fin.le_last _))
  have hvert : ∀ (a : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      Monadicity.familyVertex a = homVertexEquiv _ C a := fun a =>
    Functor.functorHom_ext fun Y φ => rfl
  have ho := isPushoutSquare_of_invertible (Edge.ofEq e.edge (hvert _) (hvert _)) he hpo
  refine ⟨stdSimplex.δ 0 ▷ Δ[1] ≫ D, ?_, isPushoutSquare_right (hl.symm ▸ hr) ho⟩
  ext d ⟨⟨a, b⟩, hp | hp⟩
  · refine Eq.trans ?_ (((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C => φ.app d b) hrf)).trans
      ((squareSpan_app_eq q ⟨(a, b), Or.inl hp⟩).1 hp).symm)
    refine Eq.trans (congrArg (F.app d) (show toLeftCylinder.app d
      (endSimplex d 0, (stdSimplex.δ.{u} 0 ▷ (Δ[1] : SSet.{u})).app d (a, b)) =
        ((endSimplex d 1, b), endSimplex d 0) from Prod.ext (Prod.ext ?_ rfl) ?_)) (hFr d _)
    · exact SSet.stdSimplex.ext _ _ fun l => (congrArg (fun a => (![0, 1, 1]
        ((0 : Fin 3).succAbove a) : Fin 2)) (hp l)).trans rfl
    · exact SSet.stdSimplex.ext _ _ fun l => (congrArg (fun a => max (![0, 0, 1]
        ((0 : Fin 3).succAbove a)) (0 : Fin 2)) (hp l)).trans rfl
  · refine Eq.trans ?_ (((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C => φ.app d a) hσ₀)).trans
      ((squareSpan_app_eq q ⟨(a, b), Or.inr hp⟩).2 hp).symm)
    let y := toLeftCylinder.app d
      (endSimplex d 0, (stdSimplex.δ.{u} 0 ▷ (Δ[1] : SSet.{u})).app d (a, b))
    refine (hFG d y.1 (Or.inr hp) y.2).trans
      ((hRA d (leftCylinder.app d y) _ hp).trans (congrArg (σ.app d) ?_))
    exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ a : Fin 2,
      (![![0, 0], ![1, 2]] (![0, 1, 1] ((0 : Fin 3).succAbove a) : Fin 2)
        (max (![0, 0, 1] ((0 : Fin 3).succAbove a)) (0 : Fin 2)) : Fin 3) =
          (0 : Fin 3).succAbove a) _

/-- **A stable ∞-category has all finite colimits.** -/
theorem hasFiniteColimits_of_stable (hC : IsStableCategory C) : SSet.HasFiniteColimits C := by
  obtain ⟨v, hv⟩ := hC.exists_zero
  refine hasFiniteColimits_of_pushouts (isStronglyInitial_of_isHomInitial hv.1)
    (hasColimitsOfShape_of_iso_shape squareSpanIsoPushout fun q => ?_)
  obtain ⟨z, hz, hpo⟩ := exists_pushoutSquare_of_stable hC q
  exact ⟨_, _, by rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp, hz],
    (isPushoutSquare_iff_squareSpan z).1 hpo⟩

end InfinityCat
