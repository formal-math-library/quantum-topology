import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.RelativeTensor.BarIso
import Canon.Lemmas.InfinityCat.UnitVertexUnique

/-!
# Bilinear functors on the two-sided bar construction

Over the intervals and with values in an infinity-category over a point, bilinear functors are the
functors on the two-sided bar construction that are balanced and preserve small colimits in each
variable.

See more: Lurie, *Higher algebra*, Lemma 4.8.4.3.

## Main results

* `InfinityCat.isBilinearFunctor_toPoint_iff`
* `InfinityCat.bilinearFunctors_toPoint`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The map to the point. -/
abbrev toPoint (E : SSet.{u}) : E ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from E

/-- Over the point the coCartesian edges are the invertible ones. -/
theorem isCoCartesianEdge_toPoint_iff {E : SSet.{u}} [Quasicategory E] (e : E _⦋1⦌) :
    IsCoCartesianEdge (toPoint E) e ↔ IsInvertibleEdge (Edge.mk' e) := by
  have hE := CatTransfer.innerFibration_from E
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  constructor
  · intro h
    obtain ⟨I⟩ := IsCoCartesianEdge.isInvertibleEdge_of_base hE (Edge.mk' e) h
      ⟨(Edge.InvStruct.invStructId (stdSimplex.obj₀Equiv.symm 0)).ofEq
        (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩
    exact CoreKan.isInvertibleEdge_of_invStruct (I.ofEq rfl)
  · intro h
    obtain ⟨I⟩ := h.nonempty_invStruct
    exact isCoCartesianEdge_of_isInvertibleEdge hE (Edge.mk' e) ⟨I.ofEq rfl⟩

/-- The interval without steps is the only one whose set of steps is empty. -/
theorem NDelta.eq_pt_of_cut {i : (NDelta.{u} 1) _⦋0⦌} (h : NMarked.cut.app _ i = NMarked.pt 0) :
    i = NDelta.pt fun _ => ⦋0⦌ := by
  obtain ⟨⟨⟨n⟩⟩, rfl⟩ := ComposableArrows.mk₀_surjective i
  have h' : ∏ k, (n k).len = 0 :=
    congrArg (fun σ : ComposableArrows (MarkedFin.{u} Unit) 0 => (σ.obj 0).card) h
  rw [Fin.prod_univ_one] at h'
  obtain rfl : n = fun _ => ⦋0⦌ := funext fun k => by
    obtain rfl := Subsingleton.elim k 0
    exact SimplexCategory.ext h'
  rfl

/-- The fibre of the map to the point is everything. -/
noncomputable def fibreToPointIso (E : SSet.{u}) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (fibre (toPoint E) x : SSet.{u}) ≅ E where
  hom := (fibre (toPoint E) x).ι
  inv := Subcomplex.lift (𝟙 E) (range_le_fibre _ _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  hom_inv_id := by
    rw [← cancel_mono (fibre (toPoint E) x).ι, Category.assoc, Subcomplex.lift_ι, Category.comp_id,
      Category.id_comp]
  inv_hom_id := Subcomplex.lift_ι _ _

variable {V N M : SSet.{u}} (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V)
  (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V)

/-- **Over the intervals and with values over a point the bilinear functors are the balanced ones**
that preserve small colimits in each variable. -/
theorem isBilinearFunctor_toPoint_iff {E : SSet.{u}} [Quasicategory E]
    (F : bilinearDomain sN rN sM rM ⟶ E) :
    IsBilinearFunctor.{w} sN rN sM rM (toPoint E) (toPoint E) .intervals (toPoint _) (toPoint _) F ↔
      IsBalancedCocontinuous.{w} (snd V (NDelta.{u} 1)) (overIndex sN rN NMarked.cutFirst)
        (overIndex sM rM NMarked.cut) F := by
  have hb : barToBase (snd V (NDelta.{u} 1)) (overIndex sN rN NMarked.cutFirst)
      (overIndex sM rM NMarked.cut) = bilinearDomain.toBase sN rN sM rM .intervals := by
    rw [barToBase, overIndex_snd]
    rfl
  let o := NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌
  let e := fibreToPointIso E ((toPoint _).app _ o)
  let a : (tensoredUnderlying (snd V (NDelta.{u} 1)) (overIndex sN rN NMarked.cutFirst) :
      SSet.{u}) ≅ fibre sN (NMarked.cutFirst.app _ o) :=
    Subcomplex.eqToIso (congrArg (fun f => fibre f o) (overIndex_snd sN rN NMarked.cutFirst)) ≪≫
      fibreIsoOfIsPullback (IsPullback.of_hasPullback sN NMarked.cutFirst) o
  let b : (tensoredUnderlying (snd V (NDelta.{u} 1)) (overIndex sM rM NMarked.cut) : SSet.{u}) ≅
      fibre sM (NMarked.cut.app _ o) :=
    Subcomplex.eqToIso (congrArg (fun f => fibre f o) (overIndex_snd sM rM NMarked.cut)) ≪≫
      fibreIsoOfIsPullback (IsPullback.of_hasPullback sM NMarked.cut) o
  let j : (fibre (barToBase (snd V (NDelta.{u} 1)) (overIndex sN rN NMarked.cutFirst)
      (overIndex sM rM NMarked.cut)) o : SSet.{u}) ≅
        fibre (bilinearDomain.toBase sN rN sM rM .intervals) o :=
    Subcomplex.eqToIso (congrArg (fun f => fibre f o) hb)
  have hj : j.hom ≫ bilinearDomain.endsAt sN rN sM rM .intervals o =
      barEnds (snd V (NDelta.{u} 1)) _ _ ≫ (a.hom ⊗ₘ b.hom) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [← cancel_mono (fibre sN _).ι]
      simp only [Category.assoc, tensorHom_fst]
      rfl
    · rw [← cancel_mono (fibre sM _).ι]
      simp only [Category.assoc, tensorHom_snd]
      rfl
  have hF : ∀ h : F ≫ toPoint E = bilinearDomain.toBase sN rN sM rM .intervals ≫ toPoint _,
      j.hom ≫ fibreMapOver (toPoint _) F h o ≫ e.hom = (fibre _ o).ι ≫ F := fun h => rfl
  have key : ∀ {x : E _⦋1⦌}, IsCoCartesianEdge (toPoint E) x ↔ IsInvertibleEdge (Edge.mk' x) :=
    isCoCartesianEdge_toPoint_iff _
  refine ⟨fun ⟨_, h, hc, hi⟩ => ⟨fun x hx => key.1 (hc x (hb ▸ hx)), ?_⟩, fun ⟨hc, H, hH, hHF⟩ =>
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      fun x hx => key.2 (hc x (hb ▸ hx)), fun i _ hi => ?_⟩⟩
  · obtain ⟨H, hH, hHF⟩ := hi o (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    refine ⟨(a.hom ⊗ₘ b.hom) ≫ H ≫ e.hom, hH.conj a b e, ?_⟩
    have := (hHF.comp_left j.hom).comp_right e.hom
    simp only [Category.assoc] at this
    rw [hF, reassoc_of% hj] at this
    exact this
  · obtain rfl := NDelta.eq_pt_of_cut hi
    refine ⟨(a.inv ⊗ₘ b.inv) ≫ H ≫ e.inv, hH.conj a.symm b.symm e.symm, ?_⟩
    have := (hHF.comp_left j.inv).comp_right e.inv
    rw [← hF (stdSimplex.isTerminalObj₀.hom_ext _ _)] at this
    have h₂ : j.inv ≫ barEnds (snd V (NDelta.{u} 1)) (overIndex sN rN NMarked.cutFirst)
        (overIndex sM rM NMarked.cut) = bilinearDomain.endsAt sN rN sM rM .intervals o ≫
          (a.inv ⊗ₘ b.inv) := by
      rw [Iso.inv_comp_eq, reassoc_of% hj]
      simp
    rw [reassoc_of% h₂] at this
    simpa using this

/-- **The source's infinity-category of bilinear functors**: over the intervals and with values over
a point it is the full subcategory of the functors on the bar construction on the balanced ones that
preserve small colimits in each variable. -/
theorem bilinearFunctors_toPoint (E : SSet.{u}) [Quasicategory E] :
    bilinearFunctors.{w} sN rN sM rM (toPoint E) (toPoint E) .intervals (toPoint _) (toPoint _) =
      balancedFunctors.{w} (snd V (NDelta.{u} 1)) (overIndex sN rN NMarked.cutFirst)
        (overIndex sM rM NMarked.cut) E := by
  have h : fullSubcomplex ((ihom (bilinearDomain sN rN sM rM)).obj E)
      {x | IsBilinearFunctor.{w} sN rN sM rM (toPoint E) (toPoint E) .intervals (toPoint _)
        (toPoint _) ((homVertexEquiv _ E).symm x)} =
      balancedFunctors.{w} (snd V (NDelta.{u} 1)) (overIndex sN rN NMarked.cutFirst)
        (overIndex sM rM NMarked.cut) E :=
    congrArg (fullSubcomplex _) (Set.ext fun x => isBilinearFunctor_toPoint_iff sN rN sM rM _)
  refine (congrArg (_ ⊓ ·) h).trans (inf_eq_right.2 ?_)
  have e : ∀ {X Y : SSet.{u}} (f g : X ⟶ (ihom Y).obj (Δ[0] ⊗ Δ[0])), f = g := fun f g =>
    MonoidalClosed.uncurry_injective (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have := range_le_fibre ((ihom (bilinearDomain sN rN sM rM)).map (lift (toPoint E) (toPoint E)))
    (homVertexEquiv _ _ (lift (bilinearDomain.toBase sN rN sM rM .intervals ≫ toPoint _)
      (bilinearDomain.toAlgebra sN rN sM rM .intervals ≫ toPoint _)))
    (balancedFunctors.{w} (snd V (NDelta.{u} 1)) (overIndex sN rN NMarked.cutFirst)
      (overIndex sM rM NMarked.cut) E).ι (e _ _)
  exact fun m x hx => this m ⟨⟨x, hx⟩, rfl⟩

end InfinityCat
