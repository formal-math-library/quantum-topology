import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.LeftStraighten.Cube.Basic
import Canon.Lemmas.InfinityCat.LinearFunctors.Arrows.Nerve
import Canon.Lemmas.InfinityCat.LinearFunctors.Arrows.ToEnd
import Canon.Lemmas.InfinityCat.Straightening.Homotopy

/-!
# Families on the arrows that lead to the end, given at their levels

The coCartesian arrows that lead to the end of a cylinder have a level in `Δ[1]`, the place where
they start.  A map from their points to a family over the nerve of a category, given at the end of
the cylinder and for the arrows of the levels `0` and `1`, extends to all of them: the arrows of the
level `1` are invertible, and every other simplex has its last vertex there.

## Main definitions and results

* `InfinityCat.coCartesianArrowsOver.ExtendsLast`: maps over the base that are given at the end.
* `InfinityCat.coCartesianArrowsOver.exists_extension_of_levels`: extension from the levels.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open LanglandsTheory.Hecke (verticalEdge)

noncomputable section

namespace InfinityCat.coCartesianArrowsOver

section

variable {X Y S W K K' : SSet.{u}} {p : X ⟶ S} {p' : Y ⟶ S}
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}

/-- The level of the end. -/
theorem lastInclusion_level : lastInclusion p g ≫ pullback.snd _ _ ≫ fst _ _ =
    SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [← Category.assoc, lastInclusion_snd, Category.assoc, lift_fst, comp_const]

/-- A family in the cylinder at the level of its end factors through the end. -/
theorem exists_last (k : K ⟶ cylinder p g)
    (hk : k ≫ pullback.snd _ _ ≫ fst _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    ∃ l : K ⟶ last p g, l ≫ lastInclusion p g = k := by
  have hk' : k ≫ pullback.snd _ _ = (k ≫ pullback.snd _ _ ≫ snd _ _) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, Category.assoc, hk, lift_fst, comp_const])
      (by simp)
  refine ⟨pullback.lift (k ≫ pullback.fst _ _) (k ≫ pullback.snd _ _ ≫ snd _ _) ?_,
    pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hk', Category.assoc,
      lift_const_uncurry]
  · rw [Category.assoc, lastInclusion_fst, pullback.lift_fst]
  · rw [Category.assoc, lastInclusion_snd, pullback.lift_snd_assoc, ← hk']

/-- The map `F` to `Y`, on a family `e` of points of the cylinder, lies over the base and is given
by `φ` at the end of the cylinder. -/
structure ExtendsLast (p' : Y ⟶ S) (φ : last p g ⟶ Y) (e : K ⟶ cylinder p g) (F : K ⟶ Y) :
    Prop where
  /-- The map lies over the base. -/
  comp_eq : F ≫ p' = e ≫ pullback.fst _ _ ≫ p
  /-- The map is given by `φ` at the end. -/
  app_eq {d : SimplexCategoryᵒᵖ} (x : K.obj d) (l : (last p g).obj d)
    (h : e.app d x = (lastInclusion p g).app d l) : F.app d x = φ.app d l

namespace ExtendsLast

variable {φ : last p g ⟶ Y} {e : K ⟶ cylinder p g} {F : K ⟶ Y}

/-- Composition with a map of the parameters. -/
theorem precomp (h : ExtendsLast p' φ e F) (k : K' ⟶ K) : ExtendsLast p' φ (k ≫ e) (k ≫ F) :=
  ⟨by rw [Category.assoc, h.comp_eq, Category.assoc], fun x l hx => h.app_eq (k.app _ x) l hx⟩

/-- The values at the end. -/
theorem comp_eq_of_last (h : ExtendsLast p' φ e F) {k : K' ⟶ K} {l : K' ⟶ last p g}
    (hk : k ≫ e = l ≫ lastInclusion p g) : k ≫ F = l ≫ φ := by
  ext d x
  exact h.app_eq _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app hk d) x)

end ExtendsLast

variable (p g) in
/-- The level of an arrow that leads to the end. -/
abbrev toEndLevel : toEnd p g ⟶ Δ[1] := proj _ _ ≫ fst _ _

/-- The level of a point of an arrow that leads to the end. -/
theorem toEndPoint_level : toEndPoint p g ≫ pullback.snd _ _ ≫ fst _ _ =
    Δ[1] ◁ toEndLevel p g ≫ supSquare := by
  rw [← Category.assoc, toEndPoint_snd, Category.assoc, supMap_fst,
    ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- An arrow that starts at the end is an invertible edge of the end. -/
theorem exists_invertible_of_level (hp : IsCoCartesianFibration p) (x : toEnd p g _⦋0⦌)
    (hx : (toEndLevel p g).app _ x = stdSimplex.obj₀Equiv.symm 1) :
    ∃ (l : Δ[1] ⟶ last p g) (w : W _⦋0⦌), l ≫ lastInclusion p g =
        lift (𝟙 Δ[1]) (SSet.const x) ≫ toEndPoint p g ∧ l ≫ pullback.snd _ _ = SSet.const w ∧
      Nonempty (Edge.mk' (SSet.yonedaEquiv l)).InvStruct := by
  let w : W _⦋0⦌ := (proj _ _ ≫ snd _ _).app _ x
  have hx' : (proj _ _).app _ x =
      (show (Δ[1] ⊗ W : SSet.{u}) _⦋0⦌ from (stdSimplex.obj₀Equiv.symm 1, w)) := Prod.ext hx rfl
  have hsnd : (lift (𝟙 Δ[1]) (SSet.const x) ≫ toEndPoint p g) ≫ pullback.snd _ _ =
      SSet.const (show (Δ[1] ⊗ W : SSet.{u}) _⦋0⦌ from (stdSimplex.obj₀Equiv.symm 1, w)) := by
    rw [Category.assoc, toEndPoint_snd, lift_whiskerLeft_assoc, const_comp, hx',
      lift_const_one_supMap]
  obtain ⟨l, hl⟩ := exists_last (lift (𝟙 Δ[1]) (SSet.const x) ≫ toEndPoint p g) (by
    rw [← Category.assoc, hsnd, const_comp]
    rfl)
  have hlw : l ≫ pullback.snd _ _ = SSet.const w := by
    have h := congrArg (· ≫ snd _ _) hsnd
    rw [← hl] at h
    simp only [Category.assoc, lastInclusion, pullback.lift_snd_assoc, lift_snd,
      Category.comp_id] at h
    exact h.trans (const_comp _ _)
  refine ⟨l, w, hl, hlw, ?_⟩
  have hL := hp.of_isPullback (IsPullback.of_hasPullback p (g ≫ arrowEnd S 1))
  have := hL.1
  have hco : IsCoCartesianEdge (pullback.snd p (g ≫ arrowEnd S 1)) (SSet.yonedaEquiv l) := by
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    have h := isCoCartesianEdge_arrow x
    rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
        (IsPullback.of_hasPullback p (uncurry g)), ihomEdge_app, ← hl, ← SSet.yonedaEquiv_comp,
      Category.assoc, lastInclusion, pullback.lift_fst, SSet.yonedaEquiv_comp] at h
    exact h
  exact hco.invStruct_of_degenerate (s := w) (by
    rw [← SSet.yonedaEquiv_comp, hlw, yonedaEquiv_const_edge])

/-- The ends of the arrows that lead to the end. -/
theorem exists_toEnd_finish (z : K ⟶ toEnd p g) :
    ∃ l : K ⟶ last p g, l ≫ lastInclusion p g =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ Δ[1] ◁ z ≫ toEndPoint p g :=
  exists_last _ (by
    simp only [Category.assoc]
    rw [reassoc_of% toEndPoint_snd (p := p) (g := g), supMap_fst, lift_whiskerLeft_assoc,
      lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, lift_one_const_supSquare])

end

section Levels

variable {X S W Z : SSet.{u}} {p : X ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}
  {z : Z ⟶ toEnd p g} {A : Z.Subcomplex}

/-- The last vertex of a simplex whose level is not constant is at the end. -/
theorem level_last_of_notMem
    (hA : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (z ≫ toEndLevel p g) ≤ A) {n : ℕ}
    {b : Z _⦋n⦌} (hb : b ∉ A.obj (op ⦋n⦌)) :
    (z ≫ toEndLevel p g).app _ (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op b) =
      stdSimplex.obj₀Equiv.symm 1 := by
  have h : (z ≫ toEndLevel p g).app _ b ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
    fun h => hb (hA _ h)
  rw [subsetCube.mem_boundary_one_iff, not_or] at h
  rw [NatTrans.naturality_apply]
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  exact Fin.eq_one_of_ne_zero _ h.1

end Levels

section Nerve

variable {D : Type u} [Category.{0} D] {X Y W Z : SSet.{u}} {p : X ⟶ nerve D} {p' : Y ⟶ nerve D}
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)} {φ : last p g ⟶ Y}

/-- **Extension from the levels.**  A map on the points of the arrows that lead to the end, given at
the end and for a set of arrows that contains those of the levels `0` and `1`, extends. -/
theorem exists_extension_of_levels [InnerFibration p'] (hp : IsCoCartesianFibration p)
    (hφ : φ ≫ p' = pullback.fst _ _ ≫ p) (z : Z ⟶ toEnd p g) (A : Z.Subcomplex)
    (hA : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (z ≫ toEndLevel p g) ≤ A)
    (H : Δ[1] ⊗ (A : SSet.{u}) ⟶ Y)
    (hH : ExtendsLast p' φ (Δ[1] ◁ A.ι ≫ Δ[1] ◁ z ≫ toEndPoint p g) H) :
    ∃ F : Δ[1] ⊗ Z ⟶ Y, ExtendsLast p' φ (Δ[1] ◁ z ≫ toEndPoint p g) F ∧ Δ[1] ◁ A.ι ≫ F = H := by
  have := quasicategory_of_innerFibration p'
  obtain ⟨l, hl⟩ := exists_toEnd_finish z
  have hAv (x : Z _⦋0⦌) : x ∈ A.obj (op ⦋0⦌) := hA _ (subsetCube.mem_boundary_one_iff.2 <| by
    generalize (stdSimplex.objEquiv ((z ≫ toEndLevel p g).app _ x)).toOrderHom = t
    rcases Fin.exists_fin_two.1 ⟨t 0, rfl⟩ with h | h
    exacts [Or.inl h, Or.inr h])
  -- the components at the end are invertible
  have hlast : ∀ (n : ℕ) (b : Z _⦋n⦌), b ∉ A.obj (op ⦋n⦌) →
      ∃ (c : Δ[1] ⟶ last p g) (w : W _⦋0⦌), c ≫ lastInclusion p g = lift (𝟙 Δ[1]) (SSet.const
          (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op b)) ≫ Δ[1] ◁ z ≫ toEndPoint p g ∧
        c ≫ pullback.snd _ _ = SSet.const w ∧
        Nonempty (Edge.mk' (SSet.yonedaEquiv c)).InvStruct := fun n b hb => by
    obtain ⟨c, w, hc, hcw, hI⟩ := exists_invertible_of_level hp
      (z.app _ (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op b))
      (level_last_of_notMem hA hb)
    exact ⟨c, w, by rw [hc, lift_whiskerLeft_assoc, const_comp], hcw, hI⟩
  obtain ⟨F, hF, hF₁⟩ := exists_cylinder_extension A hAv ((β_ _ _).hom ≫ H) (l ≫ φ) (by
    have h := hH.comp_eq_of_last (k := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _))
      (l := A.ι ≫ l) (by
        rw [Category.assoc, hl]
        rfl)
    exact h.trans (Category.assoc _ _ _)) (fun n b _ hb => by
    obtain ⟨c, w, hc, -, ⟨I⟩⟩ := hlast _ b hb
    have h := hH.comp_eq_of_last (k := lift (𝟙 Δ[1]) (SSet.const
      (⟨Z.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hAv _⟩ :
        (A : SSet.{u}) _⦋0⦌))) (l := c) (by
        rw [hc]
        rfl)
    exact ⟨(I.map φ).ofEq (congrArg SSet.yonedaEquiv h).symm⟩)
  have hFp : F ≫ p' = (β_ _ _).hom ≫ Δ[1] ◁ z ≫ toEndPoint p g ≫ pullback.fst _ _ ≫ p := by
    refine nerve_cylinder_ext_of_subcomplex A hAv ?_ ?_ fun e he => ?_
    · have h := congrArg (· ≫ pullback.fst _ _ ≫ p) hl
      simp only [Category.assoc, lastInclusion, pullback.lift_fst_assoc] at h
      rw [← Category.assoc, hF₁, Category.assoc, hφ, h]
      rfl
    · rw [← Category.assoc, hF, Category.assoc, hH.comp_eq]
      rfl
    · obtain ⟨c, w, hc, hcw, -⟩ := hlast _ e he
      refine ⟨(g ≫ arrowEnd _ 1).app _ w, ?_⟩
      have h := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ pullback.fst _ _ ≫ p)) hc
      simp only [Category.assoc, lastInclusion, pullback.lift_fst_assoc] at h
      rw [pullback.condition, ← Category.assoc, hcw, const_comp, yonedaEquiv_const_edge] at h
      refine Eq.trans ?_ h.symm
      refine congrArg ((Δ[1] ◁ z ≫ toEndPoint p g ≫ pullback.fst _ _ ≫ p).app _)
        (Prod.ext ?_ ?_ : ((verticalEdge, Z.σ 0 (Z.δ 0 e)) : (Δ[1] ⊗ Z : SSet.{u}) _⦋1⦌) = _)
      · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
      · refine (yonedaEquiv_const_edge _).symm.trans (congrArg (fun v => SSet.yonedaEquiv
          (SSet.const v)) (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => Z.map f.op e) ?_))
        ext i
        fin_cases i
        rfl
  refine ⟨(β_ _ _).hom ≫ F, ⟨?_, fun {d} x l' h => ?_⟩, ?_⟩
  · rw [Category.assoc, hFp]
    rfl
  · obtain ⟨s, x⟩ := x
    have hs : (stdSimplex.objEquiv s).toOrderHom 0 ⊔
        (stdSimplex.objEquiv ((z ≫ toEndLevel p g).app d x)).toOrderHom 0 = 1 := by
      have h₁ : supSquare.app d (s, (z ≫ toEndLevel p g).app d x) =
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : last p g ⟶ Δ[1]).app d l' := by
        have h' := congrArg ((pullback.snd p (uncurry g) ≫ fst _ _).app d) h
        exact (congrArg (fun φ => φ.app d (s, z.app d x)) toEndPoint_level).symm.trans
          (h'.trans (congrArg (fun φ => φ.app d l') lastInclusion_level))
      exact congrArg (fun t => (stdSimplex.objEquiv t).toOrderHom 0) h₁
    rcases le_total ((stdSimplex.objEquiv s).toOrderHom 0)
      ((stdSimplex.objEquiv ((z ≫ toEndLevel p g).app d x)).toOrderHom 0) with hle | hle
    · rw [sup_eq_right.2 hle] at hs
      have hx : x ∈ A.obj d := hA _ (subsetCube.mem_boundary_one_iff.2 (Or.inr hs))
      exact (congrArg (fun φ => φ.app d ((⟨x, hx⟩ : (A : SSet.{u}).obj d), s)) hF).trans
        (hH.app_eq (s, (⟨x, hx⟩ : (A : SSet.{u}).obj d)) l' h)
    · rw [sup_eq_left.2 hle] at hs
      obtain rfl := Straightening.eq_ι₁_snd x hs
      have hx : l.app d x = l' := (CategoryTheory.mono_iff_injective ((lastInclusion p g).app d)).1
        inferInstance ((congrArg (fun φ => φ.app d x) hl).trans h)
      exact (congrArg (fun φ => φ.app d x) hF₁).trans (congrArg (φ.app d) hx)
  · exact congrArg ((β_ _ _).hom ≫ ·) hF

end Nerve

end InfinityCat.coCartesianArrowsOver
