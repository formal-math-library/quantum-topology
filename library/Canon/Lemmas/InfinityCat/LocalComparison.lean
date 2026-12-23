import Canon.Lemmas.DerivedGeometry.MappingPrestack.ConeLocality
import Canon.Lemmas.InfinityCat.LocallyContractibleFibres
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Comparing left fibrations on parts that are everything locally

Let `f : W ⟶ M` be a left fibration of left fibrations over `B`, and `P` and `Q` sets of points of
`W` and `M` closed under targets of edges, such that the points in `P` of the base change of `f`
to `Q` form a trivial fibration over `Q`.  If every point of `W` and of `M` is the apex of a cone,
along which both are local, whose base lands in `P`, respectively in `Q`, then `f` is a trivial
fibration.  For stacks of torsors `P` and `Q` consist of the trivial torsors.

## Main result

* `SSet.leftFibrations.rlp_monomorphisms_of_locally_mem`.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace SSet.leftFibrations

open InfinityCat InfinityCat.LeftLocalization

variable {B : SSet.{u}} {W M : Over B}

/-- A map of left fibrations is a trivial fibration when it is one between parts of source and
target in which every point lies locally. -/
theorem rlp_monomorphisms_of_locally_mem (hW : leftFibrations W.hom) (hM : leftFibrations M.hom)
    (f : W ⟶ M) (hf : leftFibrations f.left) (P : Set (W.left _⦋0⦌)) (Q : Set (M.left _⦋0⦌))
    (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hQ : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((InfinityCat.fullSubcomplex (pullback f.left (InfinityCat.fullSubcomplex M.left Q).ι)
          {x | (pullback.fst f.left (InfinityCat.fullSubcomplex M.left Q).ι).app _ x ∈ P}).ι ≫
        pullback.snd f.left (InfinityCat.fullSubcomplex M.left Q).ι))
    (hlocW : ∀ x : W.left _⦋0⦌, ∃ (K K' : Over B) (g : K ⟶ K') (_ : Mono g.left)
      (t : K'.left _⦋0⦌), Restricts g W ∧ Restricts g M ∧
        leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ K'.left) ∧
        K'.hom.app _ t = W.hom.app _ x ∧
        ∀ b : K' ⟶ W, b.left.app _ t = x → ∀ k, (g.left ≫ b.left).app _ k ∈ P)
    (hlocM : ∀ y : M.left _⦋0⦌, ∃ (K K' : Over B) (g : K ⟶ K') (_ : Mono g.left)
      (t : K'.left _⦋0⦌), Restricts g W ∧ Restricts g M ∧
        leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ K'.left) ∧
        K'.hom.app _ t = M.hom.app _ y ∧
        ∀ b : K' ⟶ M, b.left.app _ t = y → ∀ k, (g.left ≫ b.left).app _ k ∈ Q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp f.left := by
  let ιQ : (InfinityCat.fullSubcomplex M.left Q : SSet.{u}) ⟶ M.left :=
    (InfinityCat.fullSubcomplex M.left Q).ι
  have hιQ : leftFibrations ιQ := leftFibrations_fullSubcomplex_ι Q hQ
  let p : pullback f.left ιQ ⟶ W.left := pullback.fst f.left ιQ
  let q : pullback f.left ιQ ⟶ (InfinityCat.fullSubcomplex M.left Q : SSet.{u}) :=
    pullback.snd f.left ιQ
  have hqf : leftFibrations q := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback f.left ιQ) hf
  let PF : Set ((pullback f.left ιQ) _⦋0⦌) := {x | p.app _ x ∈ P}
  -- every point over `Q` is in `P`
  have hall : ∀ x, x ∈ PF := by
    refine mem_of_locally (F := Over.mk q) PF htriv (fun z l _ h₀ => ?_) fun x => ?_
    · let d : Edge (p.app _ (l.app _ (stdSimplex.obj₀Equiv.symm 0)))
          (p.app _ (l.app _ (stdSimplex.obj₀Equiv.symm 1))) :=
        Edge.mk (yonedaEquiv (l ≫ p))
          ((δ_naturality_apply (l ≫ p) 1 _).symm.trans
            (congrArg ((l ≫ p).app _) (stdSimplex.obj₀Equiv.injective rfl)))
          ((δ_naturality_apply (l ≫ p) 0 _).symm.trans
            (congrArg ((l ≫ p).app _) (stdSimplex.obj₀Equiv.injective rfl)))
      exact hP _ _ d h₀
    · obtain ⟨K, K', g, _, t, hgW, hgM, ht, htx, hb⟩ := hlocW (p.app _ x)
      have := ht _ hW
      have sq : CommSq (SSet.const (p.app _ x) : (Δ[0] : SSet.{u}) ⟶ W.left) (SSet.const t)
          W.hom K'.hom := ⟨by rw [SSet.const_comp, SSet.const_comp, htx]⟩
      let b : K' ⟶ W := Over.homMk sq.lift sq.fac_right
      have hbt : b.left.app _ t = p.app _ x := by
        have e : SSet.const (sq.lift.app _ t) =
            (SSet.const (p.app _ x) : (Δ[0] : SSet.{u}) ⟶ W.left) :=
          (SSet.const_comp _ _).symm.trans sq.fac_left
        simpa [b, yonedaEquiv_const] using congrArg yonedaEquiv e
      have := ht _ hιQ
      have sq' : CommSq (SSet.const (q.app _ x) :
          (Δ[0] : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex M.left Q : SSet.{u}))
          (SSet.const t) ιQ (b ≫ f).left := ⟨by
        rw [SSet.const_comp, SSet.const_comp]
        exact congrArg SSet.const ((ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := f.left) (g := ιQ)) (op ⦋0⦌)) x).symm.trans
            (congrArg (f.left.app _) hbt).symm)⟩
      let bF : K'.left ⟶ pullback f.left ιQ :=
        pullback.lift b.left sq'.lift sq'.fac_right.symm
      have hbF : bF.app _ t = x := by
        have e : (SSet.const t : (Δ[0] : SSet.{u}) ⟶ K'.left) ≫ bF = SSet.const x := by
          refine pullback.hom_ext ?_ ?_
          · rw [Category.assoc, pullback.lift_fst, SSet.const_comp, hbt, SSet.const_comp]
          · rw [Category.assoc, pullback.lift_snd, sq'.fac_left, SSet.const_comp]
        rw [SSet.const_comp] at e
        simpa [yonedaEquiv_const] using congrArg yonedaEquiv e
      let T : Over (InfinityCat.fullSubcomplex M.left Q : SSet.{u}) := Over.mk sq'.lift
      let gT : Over.mk (g.left ≫ sq'.lift) ⟶ T := Over.homMk g.left rfl
      refine ⟨_, T, gT, inferInstanceAs (Mono g.left), Over.homMk bF (pullback.lift_snd _ _ _), t,
        (restricts_over_pullback_iff (W := Over.mk f.left) gT).2 ?_, hbF, fun k => ?_⟩
      · exact restricts_congr (i := g.left) (a := g.left ≫ (b ≫ f).left) (b := (b ≫ f).left)
          (a' := (g.left ≫ sq'.lift) ≫ ιQ) (b' := sq'.lift ≫ ιQ)
          rfl (by rw [Category.assoc, sq'.fac_right]) sq'.fac_right.symm
          (Restricts.lift hW hM f hf hgW hgM (b ≫ f))
      · change p.app _ ((g.left ≫ bF).app _ k) ∈ P
        have e : (g.left ≫ bF) ≫ p = g.left ≫ b.left :=
          (Category.assoc _ _ _).trans (congrArg (g.left ≫ ·) (pullback.lift_fst _ _ _))
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) k) ▸ hb b hbt k
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    refine hqf.rlp_monomorphisms_of_fibres fun z n u hu => ?_
    let i : (InfinityCat.fullSubcomplex _ PF : SSet.{u}) ⟶ pullback f.left ιQ :=
      (InfinityCat.fullSubcomplex _ PF).ι
    have : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (i ≫ q) :=
      htriv _ (MorphismProperty.monomorphisms.infer_property _)
    let u₀ : (∂Δ[n] : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex _ PF : SSet.{u}) :=
      Subcomplex.lift u (fun _ _ _ _ => hall _)
    have sq : CommSq u₀ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (i ≫ q) (SSet.const z) :=
      ⟨by rw [SSet.comp_const]; exact hu⟩
    exact ⟨sq.lift ≫ i, by rw [← Category.assoc, sq.fac_left]; rfl,
      (Category.assoc _ _ _).trans sq.fac_right⟩
  -- every fibre is that over a point of `Q`, locally
  refine rlp_monomorphisms_of_locally hW hM f hf fun y => ?_
  obtain ⟨K, K', g, _, t, hgW, hgM, ht, hty, hb⟩ := hlocM y
  have := ht _ hM
  have sq : CommSq (SSet.const y : (Δ[0] : SSet.{u}) ⟶ M.left) (SSet.const t) M.hom K'.hom :=
    ⟨by rw [SSet.const_comp, SSet.const_comp, hty]⟩
  let b : K' ⟶ M := Over.homMk sq.lift sq.fac_right
  have hbt : b.left.app _ t = y := by
    have e : SSet.const (sq.lift.app _ t) = (SSet.const y : (Δ[0] : SSet.{u}) ⟶ M.left) :=
      (SSet.const_comp _ _).symm.trans sq.fac_left
    simpa [b, yonedaEquiv_const] using congrArg yonedaEquiv e
  refine ⟨K, K', g, inferInstance, b, t, hgW, hgM, ht, hbt, fun k => ?_⟩
  let m := (g.left ≫ b.left).app _ k
  let z : (Δ[0] : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex M.left Q : SSet.{u}) :=
    Subcomplex.lift (SSet.const m) (by
      rintro n _ ⟨a, rfl⟩ v
      rw [← NatTrans.naturality_apply, SSet.const_app_vertex]
      exact hb b hbt k)
  have hz : z ≫ ιQ = SSet.const m := Subcomplex.lift_ι _ _
  rw [show (SSet.const m : (Δ[0] : SSet.{u}) ⟶ M.left) = z ≫ ιQ from hz.symm]
  let c : pullback f.left (z ≫ ιQ) ⟶ pullback f.left ιQ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ z)
      (by rw [Category.assoc]; exact pullback.condition)
  have hc : IsPullback c (pullback.snd f.left (z ≫ ιQ)) q z :=
    IsPullback.of_right (h₁₂ := pullback.fst f.left ιQ)
      (by rw [pullback.lift_fst]; exact IsPullback.of_hasPullback _ _)
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f.left ιQ)
  exact MorphismProperty.of_isPullback
    (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) hc hq

end SSet.leftFibrations
