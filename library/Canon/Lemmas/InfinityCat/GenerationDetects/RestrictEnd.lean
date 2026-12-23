import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Restriction of slices to the target of an edge

For an edge `e : x ⟶ y` of a quasicategory `D`, restriction sends the slice over `e` to the slice
over `y`.  It lifts homotopies from their end `1`, and from their end `0` when the projection
of the new edges at first vertices to `D` is degenerate.  This is what one needs to move a
boundary into a fibre and back.

## Main results

* `InfinityCat.altSliceOver.restrictEnd`: the restriction.
* `InfinityCat.altSliceOver.exists_homotopy_lift_one`,
  `InfinityCat.altSliceOver.exists_homotopy_lift_zero`: the two lifting properties.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.altSliceOver

open HomInitial (endMap)

variable {D : SSet.{u}} (e : Δ[1] ⟶ D)

/-- The target of an edge, as a diagram on the point. -/
noncomputable abbrev endPoint : (Δ[0] : SSet.{u}) ⟶ D :=
  SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ e

/-- The restriction of the slice over an edge to the slice over its target. -/
noncomputable def restrictEnd : altSliceOver e ⟶ altSliceOver (endPoint e) :=
  altSliceOver.lift ((_ ◁ SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ≫ eval e) (forget e)
    (by rw [ι₀_comp_assoc, ι₀_eval, whiskerLeft_fst_assoc])
    (by rw [ι₁_comp_assoc, ι₁_eval, whiskerLeft_snd_assoc])

/-- The restriction is over `D`. -/
theorem restrictEnd_forget : restrictEnd e ≫ forget (endPoint e) = forget e :=
  lift_forget _ _ _ _

/-- The cylinder of a restricted map is the part over the target of its cylinder. -/
theorem comp_restrictEnd_eval {Z : SSet.{u}} (f : Z ⟶ altSliceOver e) :
    ((f ≫ restrictEnd e) ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e) =
      (Z ◁ SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ≫ (f ▷ Δ[1] ▷ Δ[1]) ≫ eval e := by
  rw [MonoidalCategory.comp_whiskerRight, comp_whiskerRight_assoc, restrictEnd, lift_eval,
    ← comp_whiskerRight_assoc, ← whisker_exchange, comp_whiskerRight_assoc]

variable {Z : SSet.{u}}

/-- The cylinder of a map on `Δ[1] ⊗ Z` to the slice over `e`, on the simplices whose point of
`Z` lies in `A` or whose point of the interval under `e` is the target, and at both ends, is
glued to a map. -/
theorem exists_glue_cylinder (A : Z.Subcomplex) (u : Δ[1] ⊗ (A : SSet.{u}) ⟶ altSliceOver e)
    (H : Δ[1] ⊗ Z ⟶ altSliceOver (endPoint e))
    (hu : u ≫ restrictEnd e = Δ[1] ◁ A.ι ≫ H) :
    ∃ g : Δ[1] ⊗ ((((A.preimage (fst Z Δ[1]) ⊔ (Subcomplex.range
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).preimage
            (snd Z Δ[1]))).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : ((Z ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex) :
          SSet.{u}) ⟶ D,
      ∀ d s (z : ((Z ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj d) hz,
        (∀ hA : z.1.1 ∈ A.obj d, g.app d (s, ⟨z, hz⟩) =
          ((u ▷ Δ[1] ▷ Δ[1]) ≫ eval e).app d (((s, ⟨z.1.1, hA⟩), z.1.2), z.2)) ∧
        (z.1.2 = endSimplex d 1 → g.app d (s, ⟨z, hz⟩) =
          ((H ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e)).app d
            (((s, z.1.1), (stdSimplex.isTerminalObj₀.from Δ[1]).app d z.1.2), z.2)) ∧
        (z.2 = endSimplex d 0 →
          g.app d (s, ⟨z, hz⟩) = (H ≫ forget (endPoint e)).app d (s, z.1.1)) ∧
        (z.2 = endSimplex d 1 → g.app d (s, ⟨z, hz⟩) = e.app d z.1.2) := by
  let c : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  let T : SSet.{u} := Δ[1] ⊗ (Z ⊗ Δ[1])
  let S₀ : T.Subcomplex := A.preimage (snd _ _ ≫ fst _ _)
  let S₁ : T.Subcomplex := (Subcomplex.range c).preimage (snd _ _ ≫ snd _ _)
  let P₀ : (T ⊗ Δ[1] : SSet.{u}).Subcomplex := S₀.preimage (fst _ _)
  let P₁ : (T ⊗ Δ[1] : SSet.{u}).Subcomplex := S₁.preimage (fst _ _)
  let g₀ : (P₀ : SSet.{u}) ⟶ D := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (P₀.ι ≫ fst _ _ ≫ fst _ _)
      (Subcomplex.lift (P₀.ι ≫ fst _ _ ≫ snd _ _ ≫ fst _ _) (by
        rintro d _ ⟨z, rfl⟩
        exact z.2))) (P₀.ι ≫ fst _ _ ≫ snd _ _ ≫ snd _ _)) (P₀.ι ≫ snd _ _) ≫
      (u ▷ Δ[1] ▷ Δ[1]) ≫ eval e
  let g₁ : (P₁ : SSet.{u}) ⟶ D := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (P₁.ι ≫ fst _ _ ≫ fst _ _)
      (P₁.ι ≫ fst _ _ ≫ snd _ _ ≫ fst _ _))
      (P₁.ι ≫ fst _ _ ≫ snd _ _ ≫ snd _ _ ≫ stdSimplex.isTerminalObj₀.from _))
      (P₁.ι ≫ snd _ _) ≫ (H ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e)
  have hc : ∀ d (ε : (Δ[1] : SSet.{u}).obj d), ε ∈ (Subcomplex.range c).obj d →
      c.app d ((stdSimplex.isTerminalObj₀.from Δ[1]).app d ε) = ε := by
    rintro d _ ⟨o, rfl⟩
    rfl
  obtain ⟨G, hG₀, hG₁⟩ := exists_glue P₀ P₁ ((S₀ ⊔ S₁).preimage (fst _ _))
    (fun d z hz => hz.imp id id) g₀ g₁ fun d z h₀ h₁ => by
      obtain ⟨⟨s, y, ε⟩, t⟩ := z
      have key := ConcreteCategory.congr_hom (NatTrans.congr_app (comp_restrictEnd_eval e u) d)
        ((((s, ⟨y, h₀⟩), (stdSimplex.isTerminalObj₀.from Δ[1]).app d ε), t) :
          (((Δ[1] ⊗ (A : SSet.{u})) ⊗ Δ[0]) ⊗ Δ[1]).obj d)
      rw [hu] at key
      refine Eq.trans ?_ key.symm
      exact congrArg (fun ε' => ((u ▷ Δ[1] ▷ Δ[1]) ≫ eval e).app d (((s, ⟨y, h₀⟩), ε'), t))
        (hc d ε h₁).symm
  let j : ((S₀ ⊔ S₁ : T.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶
      (((S₀ ⊔ S₁).preimage (fst T Δ[1]) : (T ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    Subcomplex.lift ((S₀ ⊔ S₁).ι ▷ Δ[1]) (by
      rintro d _ ⟨z, rfl⟩
      exact z.1.2)
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds (S₀ ⊔ S₁) (j ≫ G)
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ H ≫ forget (endPoint e))
    (snd _ _ ≫ snd _ _ ≫ e) (by
      ext d ⟨⟨s, y, ε⟩, hy⟩
      obtain h | h := hy
      · refine (hG₀ d _ _ h).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_eval e) d)
          ((u.app d (s, ⟨y, h⟩), ε) : (altSliceOver e ⊗ Δ[1] : SSet.{u}).obj d)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          ((congrArg (u ≫ ·) (restrictEnd_forget e).symm).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hu).trans (Category.assoc _ _ _)))) d)
          ((s, ⟨y, h⟩) : (Δ[1] ⊗ (A : SSet.{u}) : SSet.{u}).obj d)
      · refine (hG₁ d _ _ h).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_eval (endPoint e)) d)
          ((H.app d (s, y), (stdSimplex.isTerminalObj₀.from Δ[1]).app d ε) :
          (altSliceOver (endPoint e) ⊗ Δ[0] : SSet.{u}).obj d)) (by
      ext d ⟨⟨s, y, ε⟩, hy⟩
      obtain h | h := hy
      · refine (hG₀ d _ _ h).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_eval e) d)
          ((u.app d (s, ⟨y, h⟩), ε) : (altSliceOver e ⊗ Δ[1] : SSet.{u}).obj d)
      · refine (hG₁ d _ _ h).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_eval (endPoint e)) d)
          ((H.app d (s, y), (stdSimplex.isTerminalObj₀.from Δ[1]).app d ε) :
          (altSliceOver (endPoint e) ⊗ Δ[0] : SSet.{u}).obj d)).trans ?_
        exact congrArg (e.app d) (hc d ε h))
  refine ⟨Subcomplex.lift (CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ Subcomplex.ι _ ≫ fst _ _))
    (snd _ _ ≫ Subcomplex.ι _ ≫ snd _ _)) (by
      rintro d _ ⟨⟨s, z, hz⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (((Subcomplex.mem_unionProd_iff _ _ _).1 hz).imp
        id fun h => h.imp id id)) ≫ f,
      fun d s z hz => ⟨fun hA => ?_, fun h1 => ?_, fun h => hf₀ d _ h,
      fun h => hf₁ d _ h⟩⟩
  · refine Eq.trans (hfG d _ ?_) (hG₀ d _ _ hA)
    exact Or.inl hA
  · have hm : z.1.2 ∈ (Subcomplex.range c).obj d := by
      rw [h1]
      exact ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0), rfl⟩
    refine Eq.trans (hfG d _ ?_) (hG₁ d _ _ hm)
    exact Or.inr hm

/-- The vertices of `(Z ⊗ Δ[1]) ⊗ Δ[1]` lie over the ends of the last factor. -/
theorem vertex_mem_unionProd (S : (Z ⊗ Δ[1] : SSet.{u}).Subcomplex)
    (b : ((Z ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    b ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj (op ⦋0⦌) :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))

/-- A cylinder that extends the glued one gives the lift. -/
theorem exists_lift_of_cylinder (A : Z.Subcomplex) {u : Δ[1] ⊗ (A : SSet.{u}) ⟶ altSliceOver e}
    {H : Δ[1] ⊗ Z ⟶ altSliceOver (endPoint e)} (hu : u ≫ restrictEnd e = Δ[1] ◁ A.ι ≫ H)
    {g : Δ[1] ⊗ ((((A.preimage (fst Z Δ[1]) ⊔ (Subcomplex.range
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).preimage
            (snd Z Δ[1]))).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : ((Z ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex) :
          SSet.{u}) ⟶ D}
    (hg : ∀ d s (z : ((Z ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj d) hz,
      (∀ hA : z.1.1 ∈ A.obj d, g.app d (s, ⟨z, hz⟩) =
        ((u ▷ Δ[1] ▷ Δ[1]) ≫ eval e).app d (((s, ⟨z.1.1, hA⟩), z.1.2), z.2)) ∧
      (z.1.2 = endSimplex d 1 → g.app d (s, ⟨z, hz⟩) =
        ((H ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e)).app d
          (((s, z.1.1), (stdSimplex.isTerminalObj₀.from Δ[1]).app d z.1.2), z.2)) ∧
      (z.2 = endSimplex d 0 →
        g.app d (s, ⟨z, hz⟩) = (H ≫ forget (endPoint e)).app d (s, z.1.1)) ∧
      (z.2 = endSimplex d 1 → g.app d (s, ⟨z, hz⟩) = e.app d z.1.2))
    (i : Fin 2) {w : Z ⟶ altSliceOver e} (hw : w ≫ restrictEnd e = endMap i Z ≫ H)
    {l : Δ[1] ⊗ ((Z ⊗ Δ[1]) ⊗ Δ[1]) ⟶ D}
    (hl : Δ[1] ◁ Subcomplex.ι _ ≫ l = g)
    (hlw : endMap i _ ≫ l = (w ▷ Δ[1] ▷ Δ[1]) ≫ eval e) :
    ∃ L : Δ[1] ⊗ Z ⟶ altSliceOver e, L ≫ restrictEnd e = H ∧ Δ[1] ◁ A.ι ≫ L = u ∧
      endMap i Z ≫ L = w := by
  let c : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  let E : ((Δ[1] ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] ⟶ D := CartesianMonoidalCategory.lift
    (fst _ _ ≫ fst _ _ ≫ fst _ _) (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
      (fst _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _)) (snd _ _)) ≫ l
  have hl' : ∀ d s (z : ((Z ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj d) hz,
      l.app d (s, z) = g.app d (s, ⟨z, hz⟩) :=
    fun d s z hz => congrArg (fun φ => φ.app d (s, ⟨z, hz⟩)) hl
  have hends : ∀ d (y : (Z ⊗ Δ[1] : SSet.{u}).obj d) (j : Fin 2),
      ((y, endSimplex d j) : ((Z ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj d) ∈
        ((A.preimage (fst Z Δ[1]) ⊔ (Subcomplex.range c).preimage (snd Z Δ[1])).unionProd
          (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun d y j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have E₀ : ι₀ ≫ E = fst _ _ ≫ H ≫ forget (endPoint e) := by
    ext d ⟨⟨s, y⟩, ε⟩
    exact (hl' d s _ (hends d (y, ε) 0)).trans ((hg d s _ _).2.2.1 rfl)
  have E₁ : ι₁ ≫ E = snd _ _ ≫ e := by
    ext d ⟨⟨s, y⟩, ε⟩
    exact (hl' d s _ (hends d (y, ε) 1)).trans ((hg d s _ _).2.2.2 rfl)
  refine ⟨altSliceOver.lift E (H ≫ forget _) E₀ E₁, ?_, ?_, ?_⟩
  · refine altSliceOver.hom_ext ?_ (by rw [Category.assoc, restrictEnd_forget, lift_forget])
    rw [comp_restrictEnd_eval, lift_eval]
    ext d ⟨⟨⟨s, y⟩, o⟩, t⟩
    have hm : ((y, c.app d o), t) ∈
        ((A.preimage (fst Z Δ[1]) ⊔ (Subcomplex.range c).preimage (snd Z Δ[1])).unionProd
          (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr ⟨o, rfl⟩))
    refine (hl' d s _ hm).trans (((hg d s _ hm).2.1 rfl).trans ?_)
    exact congrArg (fun o' => ((H ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e)).app d (((s, y), o'), t))
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  · refine altSliceOver.hom_ext ?_ (by
      rw [Category.assoc, lift_forget, ← restrictEnd_forget e, ← Category.assoc u, hu,
        Category.assoc])
    rw [MonoidalCategory.comp_whiskerRight, comp_whiskerRight_assoc, lift_eval]
    ext d ⟨⟨⟨s, y⟩, ε⟩, t⟩
    have hm : ((y.1, ε), t) ∈
        ((A.preimage (fst Z Δ[1]) ⊔ (Subcomplex.range c).preimage (snd Z Δ[1])).unionProd
          (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inl y.2))
    exact (hl' d s _ hm).trans ((hg d s _ hm).1 y.2)
  · refine altSliceOver.hom_ext ?_ (by
      rw [Category.assoc, lift_forget, ← restrictEnd_forget e, ← Category.assoc w, hw,
        Category.assoc])
    rw [MonoidalCategory.comp_whiskerRight, comp_whiskerRight_assoc, lift_eval]
    ext d ⟨⟨y, ε⟩, t⟩
    exact congrArg (fun φ => φ.app d ((y, ε), t)) hlw

/-- The cylinder of the end `w` agrees with the glued one at that end. -/
theorem endMap_glue_eq (A : Z.Subcomplex) {u : Δ[1] ⊗ (A : SSet.{u}) ⟶ altSliceOver e}
    {H : Δ[1] ⊗ Z ⟶ altSliceOver (endPoint e)}
    {g : Δ[1] ⊗ ((((A.preimage (fst Z Δ[1]) ⊔ (Subcomplex.range
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).preimage
            (snd Z Δ[1]))).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : ((Z ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex) :
          SSet.{u}) ⟶ D}
    (hg : ∀ d s (z : ((Z ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj d) hz,
      (∀ hA : z.1.1 ∈ A.obj d, g.app d (s, ⟨z, hz⟩) =
        ((u ▷ Δ[1] ▷ Δ[1]) ≫ eval e).app d (((s, ⟨z.1.1, hA⟩), z.1.2), z.2)) ∧
      (z.1.2 = endSimplex d 1 → g.app d (s, ⟨z, hz⟩) =
        ((H ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e)).app d
          (((s, z.1.1), (stdSimplex.isTerminalObj₀.from Δ[1]).app d z.1.2), z.2)) ∧
      (z.2 = endSimplex d 0 →
        g.app d (s, ⟨z, hz⟩) = (H ≫ forget (endPoint e)).app d (s, z.1.1)) ∧
      (z.2 = endSimplex d 1 → g.app d (s, ⟨z, hz⟩) = e.app d z.1.2))
    (i : Fin 2) {w : Z ⟶ altSliceOver e} (hw : w ≫ restrictEnd e = endMap i Z ≫ H)
    (huw : endMap i (A : SSet.{u}) ≫ u = A.ι ≫ w) :
    endMap i _ ≫ g = Subcomplex.ι _ ≫ (w ▷ Δ[1] ▷ Δ[1]) ≫ eval e := by
  have hc : ∀ d (ε : (Δ[1] : SSet.{u}).obj d), ε ∈ (Subcomplex.range
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).obj d →
      ε = endSimplex d 1 := by
    rintro d _ ⟨o, rfl⟩
    exact stdSimplex.ext _ _ fun _ => rfl
  ext d ⟨⟨⟨y, ε⟩, t⟩, hz⟩
  obtain h | h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hz
  · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
    obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
    · refine ((hg d (endSimplex d i) _ hz).2.2.1 rfl).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_eval e) d)
        ((w.app d y, ε) : (altSliceOver e ⊗ Δ[1] : SSet.{u}).obj d)).symm
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        ((congrArg (w ≫ ·) (restrictEnd_forget e).symm).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hw).trans (Category.assoc _ _ _)))).symm d) y
    · refine ((hg d (endSimplex d i) _ hz).2.2.2 rfl).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_eval e) d)
        ((w.app d y, ε) : (altSliceOver e ⊗ Δ[1] : SSet.{u}).obj d)).symm
  · refine ((hg d (endSimplex d i) _ hz).1 h).trans ?_
    exact congrArg (fun s => (eval e).app d ((s, ε), t))
      (ConcreteCategory.congr_hom (NatTrans.congr_app huw d) ⟨y, h⟩)
  · obtain rfl := hc d ε h
    refine ((hg d (endSimplex d i) _ hz).2.1 rfl).trans ?_
    have key := ConcreteCategory.congr_hom (NatTrans.congr_app (comp_restrictEnd_eval e w) d)
      (((y, (stdSimplex.isTerminalObj₀.from Δ[1]).app d (endSimplex d 1)), t) :
        ((Z ⊗ Δ[0]) ⊗ Δ[1]).obj d)
    rw [hw] at key
    refine key.trans ?_
    exact congrArg (fun ε' => ((w ▷ Δ[1] ▷ Δ[1]) ≫ eval e).app d ((y, ε'), t))
      (stdSimplex.ext _ _ fun _ => rfl)

variable [Quasicategory D]

/-- Restriction to the target lifts homotopies from their end `1`. -/
theorem exists_homotopy_lift_one (A : Z.Subcomplex) (u : Δ[1] ⊗ (A : SSet.{u}) ⟶ altSliceOver e)
    (H : Δ[1] ⊗ Z ⟶ altSliceOver (endPoint e)) (w : Z ⟶ altSliceOver e)
    (hu : u ≫ restrictEnd e = Δ[1] ◁ A.ι ≫ H) (hw : w ≫ restrictEnd e = endMap 1 Z ≫ H)
    (huw : endMap 1 (A : SSet.{u}) ≫ u = A.ι ≫ w) :
    ∃ L : Δ[1] ⊗ Z ⟶ altSliceOver e, L ≫ restrictEnd e = H ∧ Δ[1] ◁ A.ι ≫ L = u ∧
      endMap 1 Z ≫ L = w := by
  obtain ⟨g, hg⟩ := exists_glue_cylinder e A u H hu
  obtain ⟨l, hl, hlw⟩ := HomInitial.exists_extension_one _ (vertex_mem_unionProd _) g
    ((w ▷ Δ[1] ▷ Δ[1]) ≫ eval e) (endMap_glue_eq e A hg 1 hw huw) fun n b _ hb => by
      refine ⟨e.app _ ((Δ[1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b.1.2), ?_⟩
      refine ((hg _ _ _ _).2.2.2 (stdSimplex.ext _ _ fun _ => ?_)).trans ?_
      · change b.2 (Fin.last _) = 1
        by_contra h
        have h0 : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide
        refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_))
        rw [show b.2 = endSimplex _ 0 from stdSimplex.ext _ _ fun j => le_antisymm
          (((stdSimplex.asOrderHom b.2).monotone (Fin.le_last j)).trans (h0 _ h).le)
          (Fin.zero_le _)]
        exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
      · change e.app _ _ = D.σ 0 _
        rw [← SSet.σ_naturality_apply]
        exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => e.app _ ((Δ[1] : SSet.{u}).map r.op
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b.1.2)))
          (Subsingleton.elim _ _)
  exact exists_lift_of_cylinder e A hu hg 1 hw hl hlw

/-- Restriction to the target lifts homotopies from their end `0` if their projections to `D`
are degenerate at the first vertices of the simplices outside the subcomplex. -/
theorem exists_homotopy_lift_zero (A : Z.Subcomplex)
    (u : Δ[1] ⊗ (A : SSet.{u}) ⟶ altSliceOver e) (H : Δ[1] ⊗ Z ⟶ altSliceOver (endPoint e))
    (w : Z ⟶ altSliceOver e) (hu : u ≫ restrictEnd e = Δ[1] ◁ A.ι ≫ H)
    (hw : w ≫ restrictEnd e = endMap 0 Z ≫ H)
    (huw : endMap 0 (A : SSet.{u}) ≫ u = A.ι ≫ w)
    (hH : ∀ (n : ℕ) (z : Z _⦋n + 1⦌), z ∉ A.obj (op ⦋n + 1⦌) → ∃ a, SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 Δ[1])
        (SSet.const (Z.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op z)) ≫
          H ≫ forget (endPoint e)) = D.σ 0 a) :
    ∃ L : Δ[1] ⊗ Z ⟶ altSliceOver e, L ≫ restrictEnd e = H ∧ Δ[1] ◁ A.ι ≫ L = u ∧
      endMap 0 Z ≫ L = w := by
  obtain ⟨g, hg⟩ := exists_glue_cylinder e A u H hu
  obtain ⟨l, hl, hlw⟩ := HomInitial.exists_extension_zero _ (vertex_mem_unionProd _) g
    ((w ▷ Δ[1] ▷ Δ[1]) ≫ eval e) (endMap_glue_eq e A hg 0 hw huw) fun n b _ hb => by
      obtain ⟨a, ha⟩ := hH n b.1.1 fun h =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inl h)))
      refine ⟨a, ((hg _ _ _ _).2.2.1 (stdSimplex.ext _ _ fun _ => ?_)).trans ha⟩
      change b.2 0 = 0
      by_contra h
      have h1 : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
      refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_))
      rw [show b.2 = endSimplex _ 1 from stdSimplex.ext _ _ fun j => le_antisymm (Fin.le_last _)
        ((h1 _ h).symm.le.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le j)))]
      exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  exact exists_lift_of_cylinder e A hu hg 0 hw hl hlw

end InfinityCat.altSliceOver
