import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.HoPoint
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.HomSquare
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.PairArrow
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.ProductArrows
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.Reflect
import Canon.Lemmas.HigherCat.Suspension

/-!
# Arrows of a homotopy fibre of Segal spaces

* `exists_arrow_lift`: an arrow between the images of two points whose image is an identity comes
  from the fibre.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The levels of a Segal space are Kan complexes, at every index. -/
theorem IsSegalSpace.kanComplex_obj {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    (n : SimplexCategoryᵒᵖ) : SSet.KanComplex (Z.obj n) := by
  obtain ⟨⟨n⟩⟩ := n
  exact hZ.1 n

namespace Bridge

/-- The constant simplicial space on a point. -/
abbrev terminalSpace : SimplicialObject SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj Δ[0]

/-- The map to the constant simplicial space on a point. -/
noncomputable def toTerminalSpace (M : SimplicialObject SSet.{u}) : M ⟶ terminalSpace where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The point of the constant simplicial space on a point is unique. -/
theorem subsingleton_terminalSpace_point (x y : (terminalSpace.{u} _⦋0⦌) _⦋0⦌) : x = y :=
  SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The constant simplicial space on a point has one arrow. -/
theorem subsingleton_terminalSpace_arrow : Subsingleton (HoArrow terminalSpace.{u}) := by
  refine ⟨fun ⟨x, y, c⟩ ⟨x', y', c'⟩ => ?_⟩
  obtain rfl := subsingleton_terminalSpace_point x x'
  obtain rfl := subsingleton_terminalSpace_point y y'
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨c', rfl⟩ := SSet.π₀.mk_surjective c'
  obtain rfl : c = c' := by
    refine SSet.yonedaEquiv.symm.injective (hoPullback.hom_ext ?_ ?_ ?_)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · refine MonoidalClosed.uncurry_injective ?_
      ext : 1 <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rfl

/-- A point with a commuting image is sent to the pair of its two images. -/
theorem lift_app_eq_pairPoint {W F G H : SimplicialObject SSet.{u}} {a : W ⟶ F} {b : W ⟶ G}
    {f : F ⟶ H} {g : G ⟶ H} (w : a ≫ f = b ≫ g) (z : (W _⦋0⦌) _⦋0⦌) {x : (F _⦋0⦌) _⦋0⦌}
    {x' : (G _⦋0⦌) _⦋0⦌} (hx : (a.app (op ⦋0⦌)).app (op ⦋0⦌) z = x)
    (hx' : (b.app (op ⦋0⦌)).app (op ⦋0⦌) z = x')
    (e : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = (g.app (op ⦋0⦌)).app (op ⦋0⦌) x') :
    hoPullbackFunctor.pairPoint f g e =
      ((hoPullbackFunctor.lift w).app (op ⦋0⦌)).app (op ⦋0⦌) z := by
  subst hx hx'
  refine Eq.trans ?_ ((SSet.yonedaEquiv_comp (SSet.const z) _).trans
    (congrArg (((hoPullbackFunctor.lift w).app (op ⦋0⦌)).app (op ⦋0⦌)) (SSet.yonedaEquiv_const z)))
  refine congrArg SSet.yonedaEquiv (Eq.symm ?_)
  exact (hoPullback.comp_lift (congrArg (fun φ => φ.app (op ⦋0⦌)) w) (SSet.const z)).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (SSet.const_comp _ _))

/-- Over the homotopy fibre `M` of `p : E ⟶ A` at a point `u`, the pairs of points of `M` with a
path between their images split as the product of `M` and the loops of `A` at `u`. -/
theorem isWeakEquivalence_lift_fst_map {M E A : SSet.{u}} [SSet.KanComplex M] [SSet.KanComplex E]
    [SSet.KanComplex A] {j : M ⟶ E} {p : E ⟶ A} {t : M ⟶ Δ[0]} {u : Δ[0] ⟶ A}
    (w : j ≫ p = t ≫ u) (hX : IsWeakEquivalence (hoPullback.lift w)) :
    IsWeakEquivalence (lift (hoPullback.fst j j)
      (hoPullback.map (f' := u) (g' := u) t t p w w)) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  set l := hoPullback.map (f := j) (g := j) (f' := u) (g' := u) t t p w w
  set k := hoPullback.fst u u
  have := kanComplex_hoPullback j j
  have := kanComplex_hoPullback u u
  have := kanComplex_hoPullback (𝟙 E) (𝟙 E)
  have := kanComplex_hoPullback (𝟙 A) (𝟙 A)
  have wm : hoPullback.map (f := j) (g := j) (f' := 𝟙 E) (g' := 𝟙 E) j j (𝟙 _) (by simp) (by simp) ≫
        hoPullback.map (f' := 𝟙 A) (g' := 𝟙 A) p p p (by simp) (by simp) =
      l ≫ hoPullback.map (f' := 𝟙 A) (g' := 𝟙 A) u u (𝟙 _) (by simp) (by simp) := by
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ w w (by simp)
  have key := IsHomotopyPullback.of_isWeakEquivalence_lift wm
    (isWeakEquivalence_lift_hoPullback_map _ _ _ _ _ _ _ _ (wX := w) (wY := w)
      (wZ := show 𝟙 _ ≫ p = p ≫ 𝟙 _ by simp)
      hX hX (isWeakEquivalence_hoPullback_lift_id p) wm)
  have wG : (hoPullback.fst j j ≫ j) ≫ p = l ≫ k ≫ u := by
    rw [← Category.assoc l, hoPullback.map_fst, Category.assoc, Category.assoc, w]
  have hG := (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_fst_of_isIso (𝟙 E) (𝟙 E))
    (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_fst_of_isIso (𝟙 A) (𝟙 A))
    (a' := hoPullback.fst j j ≫ j) (b' := l) (f' := p) (g' := k ≫ u)
    ((hoPullback.map_fst _ _ _ _ _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (hoPullback.map_fst _ _ _ _ _)
    ((hoPullback.map_fst _ _ _ _ _).trans (Category.id_comp _).symm) wm wG).1 key
  -- the same square of the product
  have wP : (fst M _ ≫ j) ≫ p = snd M (hoPullback u u) ≫ k ≫ u := by
    rw [Category.assoc, w, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ u) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have sq := isPullback_hoPullback_map_snd k p u
  let m := lift (hoPullback.map (f := p) (g := k ≫ u) (f' := p) (g' := u) (𝟙 _) k (𝟙 _) (by simp)
    (by simp)) (hoPullback.snd p (k ≫ u))
  have : IsIso m := ⟨sq.lift (fst _ _) (snd _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    sq.hom_ext (by simp [m]) (by simp [m]), by ext : 1 <;> simp [m]⟩
  have hm : hoPullback.lift wP ≫ m = hoPullback.lift w ⊗ₘ 𝟙 (hoPullback u u) := by
    ext : 1
    · rw [Category.assoc, lift_fst, tensorHom_fst, hoPullback.lift_map wP, hoPullback.comp_lift w]
      exact hoPullback.lift_congr _ (Category.comp_id _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp [m]
  have := kanComplex_tensor M (hoPullback u u)
  have := kanComplex_hoPullback p u
  have hP : IsWeakEquivalence (hoPullback.lift wP) :=
    IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso m)
      (hm ▸ isWeakEquivalence_tensorHom_of_kanComplex hX (isWeakEquivalence_id _))
  refine IsWeakEquivalence.of_comp_right hP ?_
  have e : lift (hoPullback.fst j j) l ≫ hoPullback.lift wP = hoPullback.lift wG := by
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (lift_fst_assoc _ _ _) (lift_snd _ _)
  exact e ▸ hG.isWeakEquivalence_lift

/-- The space `M` is the levelwise homotopy fibre of `p` over the point `u`, along `j`. -/
structure IsFibreOver {M E A : SimplicialObject SSet.{u}} (j : M ⟶ E) (p : E ⟶ A)
    (u : terminalSpace ⟶ A) : Prop where
  segal_fibre : IsSegalSpace M
  segal_total : IsSegalSpace E
  segal_base : IsSegalSpace A
  isHomotopyPullback : ∀ n,
    IsHomotopyPullback (j.app n) ((toTerminalSpace M).app n) (p.app n) (u.app n)

namespace IsFibreOver

variable {M E A : SimplicialObject SSet.{u}} {j : M ⟶ E} {p : E ⟶ A} {u : terminalSpace ⟶ A}
  (h : IsFibreOver j p u)

/-- The square of a homotopy fibre commutes. -/
theorem w (h : IsFibreOver j p u) : j ≫ p = toTerminalSpace M ≫ u :=
  NatTrans.ext (funext fun n => (h.isHomotopyPullback n).w)

/-- An arrow between the images of two points whose image is an identity comes from the fibre. -/
theorem exists_arrow_lift (h : IsFibreOver j p u) (x y : (M _⦋0⦌) _⦋0⦌) (α : HoArrow E)
    (hs : α.src = (j.app (op ⦋0⦌)).app (op ⦋0⦌) x) (ht : α.tgt = (j.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    (hp : α.map p = HoArrow.id ((p.app (op ⦋0⦌)).app (op ⦋0⦌) α.src)) :
    ∃ γ : HoArrow M, γ.src = x ∧ γ.tgt = y ∧ γ.map j = α := by
  have hE := h.segal_total.kanComplex_obj
  have hA := h.segal_base.kanComplex_obj
  have : SSet.KanComplex (A _⦋0⦌) := hA _
  have : SSet.KanComplex (A _⦋1⦌) := hA _
  have hpt : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let z := ((toTerminalSpace M).app (op ⦋0⦌)).app (op ⦋0⦌) x
  have hz : ((u.app (op ⦋0⦌)).app (op ⦋0⦌)) z = (p.app (op ⦋0⦌)).app (op ⦋0⦌) α.src :=
    (congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) h.w).symm.trans
      (congrArg ((p.app (op ⦋0⦌)).app (op ⦋0⦌)) hs.symm)
  obtain ⟨es, et, γ', hγs, hγt, hγ₁, -⟩ := HoArrow.exists_arrow_over p u α (HoArrow.id z)
    (hp.trans ((congrArg HoArrow.id hz.symm).trans (HoArrow.map_id_arrow u z).symm))
  have hK : ∀ n, SSet.KanComplex ((hoPullbackFunctor p u).obj n) := fun n => by
    have := hE n
    have := hA n
    have : SSet.KanComplex (terminalSpace.{u}.obj n) := kanComplex_stdSimplex_zero
    exact kanComplex_hoPullback _ _
  have hw : ∀ n, IsWeakEquivalence ((hoPullbackFunctor.lift h.w).app n) := fun n => by
    have := hE n
    have := hA n
    have : SSet.KanComplex (terminalSpace.{u}.obj n) := kanComplex_stdSimplex_zero
    exact (h.isHomotopyPullback n).isWeakEquivalence_lift
  obtain ⟨γ, hs', ht', hγ⟩ := HoArrow.exists_lift (hoPullbackFunctor.lift h.w)
    h.segal_fibre.kanComplex_obj hK hw γ'
    (hγs.trans (lift_app_eq_pairPoint h.w x hs.symm rfl es))
    (hγt.trans (lift_app_eq_pairPoint h.w y ht.symm (subsingleton_terminalSpace_point _ _) et))
  refine ⟨γ, hs', ht', ?_⟩
  have e : hoPullbackFunctor.lift h.w ≫ hoPullbackFunctor.fst p u = j :=
    NatTrans.ext (funext fun n => hoPullback.lift_fst (h.isHomotopyPullback n).w)
  rw [← e, ← HoArrow.map_map, hγ, hγ₁]

/-- The loops of the base at the point, from the pairs of points of the fibre. -/
noncomputable def toLoops (h : IsFibreOver j p u) :
    hoPullbackFunctor j j ⟶ hoPullbackFunctor u u :=
  hoPullbackFunctor.map (toTerminalSpace M) (toTerminalSpace M) p h.w h.w

/-- The pair of a point with itself. -/
noncomputable def diag (_h : IsFibreOver j p u) : M ⟶ hoPullbackFunctor j j :=
  hoPullbackFunctor.lift (show 𝟙 M ≫ j = 𝟙 M ≫ j from rfl)

/-- The splitting of the pairs of points of the fibre. -/
noncomputable def split (h : IsFibreOver j p u) :
    hoPullbackFunctor j j ⟶ M ⊗ hoPullbackFunctor u u :=
  lift (hoPullbackFunctor.fst j j) h.toLoops

/-- Pairs of points of the fibre split as the product of the fibre and the loops. -/
theorem isWeakEquivalence_split (h : IsFibreOver j p u) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (h.split.app n) := by
  have := h.segal_fibre.kanComplex_obj n
  have := h.segal_total.kanComplex_obj n
  have := h.segal_base.kanComplex_obj n
  have : SSet.KanComplex (terminalSpace.{u}.obj n) := kanComplex_stdSimplex_zero
  exact isWeakEquivalence_lift_fst_map (h.isHomotopyPullback n).w
    (h.isHomotopyPullback n).isWeakEquivalence_lift

/-- The pair of a point with itself, projected. -/
theorem diag_fst (h : IsFibreOver j p u) : h.diag ≫ hoPullbackFunctor.fst j j = 𝟙 M :=
  NatTrans.ext (funext fun n =>
    hoPullback.lift_fst (a := (𝟙 M : M ⟶ M).app n) (b := (𝟙 M : M ⟶ M).app n) (f := j.app n) rfl)

/-- The pair of a point with itself, projected. -/
theorem diag_snd (h : IsFibreOver j p u) : h.diag ≫ hoPullbackFunctor.snd j j = 𝟙 M :=
  NatTrans.ext (funext fun n =>
    hoPullback.lift_snd (a := (𝟙 M : M ⟶ M).app n) (b := (𝟙 M : M ⟶ M).app n) (f := j.app n) rfl)

/-- The pairs of points form a Segal space. -/
theorem segal_pairs (h : IsFibreOver j p u) : IsSegalSpace (hoPullbackFunctor j j) :=
  isSegalSpace_hoPullbackFunctor j j h.segal_fibre h.segal_total h.segal_fibre

/-- The loops form a Segal space. -/
theorem segal_loops (h : IsFibreOver j p u) : IsSegalSpace (hoPullbackFunctor u u) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact isSegalSpace_hoPullbackFunctor u u (isSegalSpace_const _) h.segal_base
    (isSegalSpace_const _)

/-- The image of the point of a pair, projected. -/
theorem map_diag_fst (h : IsFibreOver j p u) (γ : HoArrow M) :
    (γ.map h.diag).map (hoPullbackFunctor.fst j j) = γ := by
  rw [HoArrow.map_map, h.diag_fst, HoPoint.map_id_arrow_eq]

/-- The image of the point of a pair, projected. -/
theorem map_diag_snd (h : IsFibreOver j p u) (γ : HoArrow M) :
    (γ.map h.diag).map (hoPullbackFunctor.snd j j) = γ := by
  rw [HoArrow.map_map, h.diag_snd, HoPoint.map_id_arrow_eq]

/-- Arrows between pairs are determined by their first projection and their loop. -/
theorem eq_of_split (h : IsFibreOver j p u) {δ δ' : HoArrow (hoPullbackFunctor j j)}
    (hs : δ.src = δ'.src) (ht : δ.tgt = δ'.tgt)
    (h₁ : δ.map (hoPullbackFunctor.fst j j) = δ'.map (hoPullbackFunctor.fst j j))
    (h₂ : δ.map h.toLoops = δ'.map h.toLoops) : δ = δ' := by
  refine HoArrow.eq_of_map_eq h.split h.segal_pairs.kanComplex_obj (fun n => ?_)
    h.isWeakEquivalence_split hs ht (HoArrow.eq_of_map_fst_snd ?_ ?_ ?_ ?_)
  · have := h.segal_fibre.kanComplex_obj n
    have := h.segal_loops.kanComplex_obj n
    exact kanComplex_tensor (M.obj n) ((hoPullbackFunctor u u).obj n)
  · rw [HoArrow.src_map, HoArrow.src_map, hs]
  · rw [HoArrow.tgt_map, HoArrow.tgt_map, ht]
  · rw [HoArrow.map_map, HoArrow.map_map, split, lift_fst]
    exact h₁
  · rw [HoArrow.map_map, HoArrow.map_map, split, lift_snd]
    exact h₂

/-- Two arrows with the same image are the projections of an arrow between pairs of equal
points. -/
theorem exists_pair (h : IsFibreOver j p u) {γ γ' : HoArrow M} (hs : γ'.src = γ.src)
    (ht : γ'.tgt = γ.tgt) (hj : γ.map j = γ'.map j) :
    ∃ δ : HoArrow (hoPullbackFunctor j j), δ.src = (h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) γ.src ∧
      δ.tgt = (h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) γ.tgt ∧
      δ.map (hoPullbackFunctor.fst j j) = γ ∧ δ.map (hoPullbackFunctor.snd j j) = γ' := by
  have : SSet.KanComplex (E _⦋0⦌) := h.segal_total.1 0
  have : SSet.KanComplex (E _⦋1⦌) := h.segal_total.1 1
  obtain ⟨es, et, δ, hδs, hδt, hδ₁, hδ₂⟩ := HoArrow.exists_arrow_over j j γ γ' hj
  have ww : 𝟙 M ≫ j = 𝟙 M ≫ j := rfl
  refine ⟨δ, hδs.trans ?_, hδt.trans ?_, hδ₁, hδ₂⟩
  · exact lift_app_eq_pairPoint (f := j) (g := j) ww γ.src (x := γ.src) (x' := γ'.src) rfl
      hs.symm es
  · exact lift_app_eq_pairPoint (f := j) (g := j) ww γ.tgt (x := γ.tgt) (x' := γ'.tgt) rfl
      ht.symm et

end IsFibreOver

end Bridge

end HigherCat

end FurtherTheory.FusionLoops
