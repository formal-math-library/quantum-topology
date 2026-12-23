import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.InfinityCat.TwistedArrow.Restriction

/-!
# Twisted arrows with a fixed target

If a simplicial set `R` over `X` by a right fibration has a strongly final vertex over `c`, the
twisted arrows of `X` with target `c` have the identity of `c` as strongly initial vertex: a
boundary lifts to twisted arrows of `R` with target the final vertex, and there the simplices
missing from the box of the boundary all end at the final vertex.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.10.

## Main definitions and results

* `SSet.TwistedArrow.idArrow`: an identity as a vertex of the twisted arrows.
* `InfinityCat.isStronglyFinal_of_contraction`: a contraction with invertible component at its end.
* `SSet.TwistedArrow.isStronglyInitial_idArrow`: the identity is strongly initial over its target.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace InfinityCat

open SSet

/-- A vertex onto which a quasicategory contracts, by a homotopy with invertible component at
that vertex, is strongly final. -/
theorem isStronglyFinal_of_contraction {E : SSet.{u}} [Quasicategory E] {x : E _⦋0⦌}
    (H : E ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ H = 𝟙 E) (h₁ : ι₁ ≫ H = SSet.const x)
    (hx : Nonempty (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))).InvStruct) :
    IsStronglyFinal x := by
  intro n σ hσ
  obtain ⟨I⟩ := hx
  have hA : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun y => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨φ, hφ, -⟩ := exists_cylinder_extension ∂Δ[n + 1] hA (σ ▷ Δ[1] ≫ H) (SSet.const x)
    (by rw [ι₁_comp_assoc, h₁, comp_const, comp_const]) fun m b _ hb => by
      refine ⟨I.ofEq (congrArg SSet.yonedaEquiv ?_).symm⟩
      rw [← Category.assoc, lift_whiskerRight]
      refine congrArg (fun g => lift g (𝟙 Δ[1]) ≫ H)
        ((const_comp _ σ).trans (congrArg SSet.const ?_))
      refine (congrArg (σ.app _) (Subtype.ext ?_)).trans hσ
      ext i : 1
      have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
        by_contra h
        exact hb h
      obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
      exact le_antisymm (Fin.le_last _)
        (hi.symm.le.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last i)))
  refine ⟨ι₀ ≫ φ, ?_⟩
  rw [← ι₀_comp_assoc, hφ, ι₀_comp_assoc, h₀, Category.comp_id]

end InfinityCat

namespace SSet.TwistedArrow

open SimplexCategory InfinityCat

/-- The identity of a vertex as a twisted arrow. -/
def idArrow {X : SSet.{u}} (c : X _⦋0⦌) : (edgewiseSubdivision.obj X) _⦋0⦌ :=
  X.map (SimplexCategory.const (edgewise.obj ⦋0⦌) ⦋0⦌ 0).op c

/-- An identity goes to an identity. -/
lemma map_idArrow {X Y : SSet.{u}} (r : X ⟶ Y) (c : X _⦋0⦌) :
    (edgewiseSubdivision.map r).app _ (idArrow c) = idArrow (r.app _ c) :=
  NatTrans.naturality_apply r _ c

/-- The target of an identity. -/
lemma target_idArrow {X : SSet.{u}} (c : X _⦋0⦌) :
    (X.twistedDiagonal ≫ snd _ _).app (op ⦋0⦌) (idArrow c) = c := by
  change X.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).op (idArrow c) = c
  refine (map_comp_op X _ _ c).symm.trans ?_
  exact (congrArg (fun g => X.map g c) (Quiver.Hom.unop_inj
    (SimplexCategory.isTerminalZero.hom_ext _ _))).trans (Functor.map_id_apply X _ c)

/-- In a simplicial set with a strongly final vertex, boundaries of twisted arrows with that
target and first vertex the identity fill. -/
lemma exists_filler_of_isStronglyFinal {R : SSet.{u}} {pt : R _⦋0⦌} (hpt : IsStronglyFinal pt)
    {n : ℕ} (a : (∂Δ[n + 1] : SSet.{u}) ⟶ edgewiseSubdivision.obj R)
    (ha : a ≫ R.twistedDiagonal ≫ snd _ _ = SSet.const pt)
    (ha₀ : a.app _ (boundaryVertex n 0) = idArrow pt) :
    ∃ l : Δ[n + 1] ⟶ edgewiseSubdivision.obj R,
      ∂Δ[n + 1].ι ≫ l = a ∧ l ≫ R.twistedDiagonal ≫ snd _ _ = SSet.const pt := by
  let bR : R.obj (op ⦋n + 1⦌) := R.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op pt
  have hbR : ∀ {l : SimplexCategory} (f : l ⟶ ⦋n + 1⦌),
      R.map f.op bR = R.map (SimplexCategory.const l ⦋0⦌ 0).op pt := fun {l} f =>
    (map_comp_op R _ _ pt).symm.trans (congrArg (fun g => R.map g pt)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
  obtain ⟨F, hF⟩ := exists_boxMap (X := R) (a := a) (bL := bR) (bR := bR) (left := False)
    (fun hl => hl.elim) (fun l f hA =>
      (congrArg (fun ψ : (∂Δ[n + 1] : SSet.{u}) ⟶ R => ψ.app (op l) ⟨_, hA⟩) ha).trans
        (hbR f).symm)
  let A := box (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) False
  have hA : ∀ y : (Δ[(edgewise.obj ⦋n + 1⦌).len] : SSet.{u}) _⦋0⦌, y ∈ A.obj (op ⦋0⦌) := by
    intro y
    rw [mem_box_boundary_iff]
    have huniq : ∀ i : Fin 1, stdSimplex.asOrderHom y i = stdSimplex.asOrderHom y 0 := fun i =>
      congrArg _ (Subsingleton.elim i 0)
    rcases exists_copy (m := ⦋n + 1⦌) (stdSimplex.asOrderHom y 0) with ⟨b, hb⟩ | ⟨b, hb⟩
    · obtain ⟨a', ha'⟩ := exists_ne b
      exact Or.inr ⟨a', fun i => ⟨fun e => ha' (leftCopy_injective
        ((hb.trans ((huniq i).symm.trans e)).symm)),
        fun e => (leftCopy_lt_rightCopy b a').ne (hb.trans ((huniq i).symm.trans e))⟩⟩
    · exact Or.inl fun i => ⟨b, hb.trans (huniq i).symm⟩
  have hfin : ∀ {m : ℕ} (b : (Δ[(edgewise.obj ⦋n + 1⦌).len] : SSet.{u}) _⦋m + 1⦌),
      b ∉ A.obj (op ⦋m + 1⦌) →
      F.app _ ⟨(Δ[(edgewise.obj ⦋n + 1⦌).len] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b, hA _⟩ = pt := by
    intro m b hb
    rw [mem_box_boundary_iff, not_or] at hb
    obtain ⟨hR, hC⟩ := hb
    rcases exists_copy (m := ⦋n + 1⦌) (stdSimplex.asOrderHom b (Fin.last (m + 1))) with
      ⟨c, hc⟩ | ⟨c, hc⟩
    · -- all vertices are in the first half, so the last one is the first copy of `0`
      have hc₀ : c = 0 := by
        by_contra hne
        refine hC ⟨0, fun i => ?_⟩
        have hle : stdSimplex.asOrderHom b i ≤ leftCopy (m := ⦋n + 1⦌) c :=
          hc ▸ (stdSimplex.asOrderHom b).monotone (Fin.le_last i)
        exact ⟨(hle.trans_lt (leftCopy_lt_leftCopy.2 (Fin.pos_iff_ne_zero.2 hne))).ne,
          (hle.trans_lt (leftCopy_lt_rightCopy _ _)).ne⟩
      subst hc₀
      have hA₀ : stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ∈
          (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
        (boundaryVertex n 0).2
      refine (hF _ _ (R.map (SimplexCategory.const ⦋0⦌ (edgewise.obj ⦋0⦌)
        (leftCopy (m := ⦋0⦌) 0)).op (a.app _ (boundaryVertex n 0))) (Or.inl ⟨⦋0⦌,
          SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0, fun i j hij => absurd hij
            (Subsingleton.elim (α := Fin 1) i j ▸ lt_irrefl _), hA₀,
          SimplexCategory.const ⦋0⦌ (edgewise.obj ⦋0⦌) (leftCopy (m := ⦋0⦌) 0), ?_, rfl⟩)).trans ?_
      · ext i : 3
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
        exact (edgewise_map_leftCopy _ _).trans hc
      · rw [ha₀]
        refine (map_comp_op R _ _ pt).symm.trans ?_
        exact (congrArg (fun g => R.map g pt) (Quiver.Hom.unop_inj
          (SimplexCategory.isTerminalZero.hom_ext _ _))).trans (Functor.map_id_apply R _ pt)
    · refine (hF _ _ (R.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ c).op bR) (Or.inr (Or.inr
        ⟨SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ c, ?_, rfl⟩))).trans ?_
      · ext i : 3
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
        exact hc
      · exact (hbR _).trans ((congrArg (fun g => R.map g pt) (Quiver.Hom.unop_inj
          (SimplexCategory.isTerminalZero.hom_ext _ _))).trans (Functor.map_id_apply R _ pt))
  obtain ⟨G, hG, -⟩ := SSet.EdgeExtension.exists_lift_of_boundaries
    (stdSimplex.isTerminalObj₀.from R) hA F (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun m b _ hbA α _ hvert => by
      obtain ⟨τ, hτ⟩ := hpt m α ((hvert _).trans (hfin b hbA))
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let σ : R.obj (op (edgewise.obj ⦋n + 1⦌)) := yonedaEquiv G
  refine ⟨(yonedaEquiv (X := edgewiseSubdivision.obj R)).symm σ, ?_, ?_⟩
  · refine boundary.hom_ext fun j => yonedaEquiv.injective ?_
    have hj : stdSimplex.objEquiv.symm (δ j) ∈
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋n⦌) :=
      (mem_boundary_iff_notMem_range (d := n) _).2
        ⟨j, fun ⟨e, he⟩ => Fin.succAbove_ne j e he⟩
    change R.map (edgewise.map (𝟙 ⦋n⦌ ≫ δ j)).op σ =
      a.app (op ⦋n⦌) ⟨stdSimplex.objEquiv.symm (𝟙 ⦋n⦌ ≫ δ j), _⟩
    simp only [Category.id_comp]
    refine (map_eq_of_extension hG (edgewise.map (δ j)) (Or.inr (Or.inr ⟨_, δ j, strictMono_δ j,
      hj, fun i c hc => exists_of_comp_edgewise_map (δ j) (𝟙 _) i hc⟩))).trans ?_
    exact hF _ _ _ (Or.inl ⟨_, δ j, strictMono_δ j, hj, 𝟙 _,
      (Category.id_comp _).trans ((stdSimplex.objEquiv.{u}).apply_symm_apply _).symm,
      (Functor.map_id_apply R _ _).symm⟩)
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    refine (congrArg ((R.twistedDiagonal ≫ snd _ _).app _)
      ((yonedaEquiv (X := edgewiseSubdivision.obj R)).apply_symm_apply _)).trans ?_
    change R.map (AugmentedSimplexCategory.inr' ⦋n + 1⦌ ⦋n + 1⦌).op σ = bR
    refine (map_eq_of_extension hG _ (Or.inr (Or.inl fun i => ⟨i, rfl⟩))).trans ?_
    exact hF _ _ _ (Or.inr (Or.inr ⟨𝟙 _,
      (Category.id_comp _).trans ((stdSimplex.objEquiv.{u}).apply_symm_apply _).symm,
      (Functor.map_id_apply R _ _).symm⟩))

/-- For a right fibration over `X` with a strongly final vertex over `c`, the identity is strongly
initial among the twisted arrows of `X` with target `c`. -/
theorem isStronglyInitial_idArrow {R X Z : SSet.{u}} {r : R ⟶ X}
    (hr : InfinityCat.IsRightFibration r) {pt : R _⦋0⦌} (hpt : IsStronglyFinal pt)
    {i : Z ⟶ edgewiseSubdivision.obj X} {t : Z ⟶ Δ[0]}
    (h : IsPullback i t (X.twistedDiagonal ≫ snd _ _) (SSet.const (r.app _ pt)))
    {v : Z _⦋0⦌} (hv : i.app _ v = idArrow (r.app _ pt)) :
    IsStronglyInitial v := by
  intro n σ hσ
  let p₁ : pullback r (X.twistedDiagonal ≫ snd _ _) ⟶ R := pullback.fst _ _
  let p₂ : pullback r (X.twistedDiagonal ≫ snd _ _) ⟶ edgewiseSubdivision.obj X :=
    pullback.snd _ _
  let φ : edgewiseSubdivision.obj R ⟶ pullback r (X.twistedDiagonal ≫ snd _ _) :=
    pullback.lift (R.twistedDiagonal ≫ snd _ _) (edgewiseSubdivision.map r) (by
      ext d x
      exact NatTrans.naturality_apply r (AugmentedSimplexCategory.inr' d.unop d.unop).op x)
  have hφ₁ : φ ≫ p₁ = R.twistedDiagonal ≫ snd _ _ := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ p₂ = edgewiseSubdivision.map r := pullback.lift_snd _ _ _
  let ψ : (∂Δ[n + 1] : SSet.{u}) ⟶ pullback r (X.twistedDiagonal ≫ snd _ _) :=
    pullback.lift (SSet.const pt) (σ ≫ i) (by
      rw [Category.assoc, h.w, comp_const, comp_const, const_comp])
  let e : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1] := yonedaEquiv.symm (boundaryVertex n 0)
  have : Mono e := by
    have : ∀ m, Mono (e.app m) := fun m => (mono_iff_injective _).2 fun x y _ =>
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  have he : ∀ {Y : SSet.{u}} (g : (∂Δ[n + 1] : SSet.{u}) ⟶ Y),
      yonedaEquiv (e ≫ g) = g.app _ (boundaryVertex n 0) := fun g => by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  have sq : CommSq (yonedaEquiv.symm (idArrow pt)) e φ ψ := ⟨by
    refine pullback.hom_ext (yonedaEquiv.injective ?_) (yonedaEquiv.injective ?_)
    · rw [Category.assoc, Category.assoc, show φ ≫ pullback.fst _ _ = _ from hφ₁,
        pullback.lift_fst, yonedaEquiv_comp, Equiv.apply_symm_apply, he]
      exact (target_idArrow pt).trans (const_app_zero pt (boundaryVertex n 0)).symm
    · rw [Category.assoc, Category.assoc, show φ ≫ pullback.snd _ _ = _ from hφ₂,
        pullback.lift_snd, yonedaEquiv_comp, Equiv.apply_symm_apply, he, map_idArrow,
        NatTrans.comp_app_apply, hσ, hv]⟩
  have := rlp_comparison hr (IsPullback.of_hasPullback _ _) φ hφ₁ hφ₂ e
    (MorphismProperty.monomorphisms.infer_property _)
  have ha : sq.lift ≫ R.twistedDiagonal ≫ snd _ _ = SSet.const pt := by
    rw [← hφ₁, ← Category.assoc, sq.fac_right, pullback.lift_fst]
  have ha₀ : sq.lift.app _ (boundaryVertex n 0) = idArrow pt := by
    rw [← he, sq.fac_left, Equiv.apply_symm_apply]
  obtain ⟨l, hl, hl'⟩ := exists_filler_of_isStronglyFinal hpt sq.lift ha ha₀
  have hsnd : (l ≫ edgewiseSubdivision.map r) ≫ X.twistedDiagonal ≫ snd _ _ =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (r.app _ pt) := by
    rw [comp_const, ← const_comp pt r, ← hl', Category.assoc, Category.assoc]
    congr 1
    ext d x
    exact (NatTrans.naturality_apply r (AugmentedSimplexCategory.inr' d.unop d.unop).op x).symm
  refine ⟨h.lift (l ≫ edgewiseSubdivision.map r) (stdSimplex.isTerminalObj₀.from _) hsnd,
    h.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  rw [Category.assoc, h.lift_fst, reassoc_of% hl, ← hφ₂, sq.fac_right_assoc, pullback.lift_snd]

end SSet.TwistedArrow
