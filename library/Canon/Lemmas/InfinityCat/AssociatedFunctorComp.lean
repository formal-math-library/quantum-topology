import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration

/-!
# Associated functors of a composite

Let `w : W ⟶ V` be a coCartesian fibration and let `F` be a functor between two fibres of
`q : V ⟶ S` associated to an edge `f` of `S`.  Then a functor between the fibres of `w ≫ q` that
lies over `F` is associated to `f`, and on each fibre of `w` it is associated to a coCartesian edge
of `V` over `f`.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_isAssociatedFunctor_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {W V S : SSet.{u}} {w : W ⟶ V} {q : V ⟶ S}

/-- The fibre over a vertex of a fibre lies in the fibre of the composite. -/
theorem fibre_le_fibre_comp {s : S _⦋0⦌} (x : (fibre q s : SSet.{u}) _⦋0⦌) :
    fibre w x.1 ≤ fibre (w ≫ q) s := fun Δ y hy =>
  range_le_fibre (w ≫ q) s (fibre w x.1).ι (by
    rw [← Category.assoc, fibre_ι_comp, const_comp, (vertex_mem_fibre_iff q s x.1).1 x.2]) Δ
    ⟨⟨y, hy⟩, rfl⟩

/-- A functor between fibres of `q` associated to an edge lifts to the fibres of `w ≫ q`, and on
each fibre of `w` the lift is associated to a coCartesian edge. -/
theorem IsCoCartesianFibration.exists_isAssociatedFunctor_comp [Quasicategory V]
    (hw : IsCoCartesianFibration w) {s t : S _⦋0⦌} {f : Edge s t}
    {F : (fibre q s : SSet.{u}) ⟶ (fibre q t : SSet.{u})} (hF : IsAssociatedFunctor q f F) :
    ∃ (G : (fibre (w ≫ q) s : SSet.{u}) ⟶ (fibre (w ≫ q) t : SSet.{u}))
      (a : ∀ x : (fibre q s : SSet.{u}) _⦋0⦌, Edge x.1 (F.app _ x).1),
      IsAssociatedFunctor (w ≫ q) f G ∧ G ≫ fibreComp w q t = fibreComp w q s ≫ F ∧
      (∀ e : (fibre (w ≫ q) s : SSet.{u}) _⦋1⦌,
        IsCoCartesianEdge w e.1 → IsCoCartesianEdge w (G.app _ e).1) ∧
      ∀ x, IsCoCartesianEdge q (a x).edge ∧ q.app _ (a x).edge = f.edge ∧
        ∃ A : (fibre w x.1 : SSet.{u}) ⟶ (fibre w (F.app _ x).1 : SSet.{u}),
          IsAssociatedFunctor w (a x) A ∧ A ≫ (fibre w (F.app _ x).1).ι =
            Subcomplex.homOfLE (fibre_le_fibre_comp x) ≫ G ≫ (fibre (w ≫ q) t).ι := by
  obtain ⟨h, ⟨hh, hhc⟩, hh₀, hh₁⟩ := hF
  obtain ⟨H, hH, hH₀, hHc⟩ := hw.exists_coCartesian_homotopy (fibre (w ≫ q) s).ι
    (fibreComp w q s ▷ Δ[1] ≫ h)
    (by rw [ι₀_comp_assoc, hh₀]; exact Subcomplex.fromPreimage_ι _ _)
  have hHq : H ≫ w ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge := by
    rw [← Category.assoc, hH, Category.assoc, hh, whiskerRight_snd_assoc]
  have hend : (ι₁ ≫ H) ≫ w ≫ q = const t := by
    rw [Category.assoc, hHq, ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, f.tgt_eq]
  let G : (fibre (w ≫ q) s : SSet.{u}) ⟶ (fibre (w ≫ q) t : SSet.{u}) :=
    Subcomplex.lift (ι₁ ≫ H) (range_le_fibre _ _ _ hend)
  have hG : G ≫ (fibre (w ≫ q) t).ι = ι₁ ≫ H := Subcomplex.lift_ι _ _
  have hcomp (k : (fibre (w ≫ q) s : SSet.{u}) _⦋0⦌) :
      w.app _ (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H)) =
        SSet.yonedaEquiv (lift (const ((fibreComp w q s).app _ k)) (𝟙 Δ[1]) ≫ h) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, ← Category.assoc, lift_whiskerRight,
      const_comp]
  have hedge (x : (fibre q s : SSet.{u}) _⦋0⦌) : ∃ a : Edge x.1 (F.app _ x).1,
      SSet.yonedaEquiv.symm a.edge = lift (const x) (𝟙 Δ[1]) ≫ h :=
    ⟨⟨_, (δ_one_component h x).trans (congrArg (fun m => m.app _ x) hh₀),
      (δ_zero_component h x).trans (congrArg (fun m => m.app _ x) hh₁)⟩,
      Equiv.symm_apply_apply _ _⟩
  choose a ha using hedge
  refine ⟨G, a, ⟨H, ⟨hHq, fun k => (hHc k).comp_of_app (by rw [hcomp]; exact hhc _)⟩, hH₀, hG.symm⟩,
    ?_, fun e he => ?_, fun x => ⟨?_, ?_, ?_⟩⟩
  · rw [← cancel_mono (fibre q t).ι, Category.assoc, Category.assoc, ← hh₁]
    refine (congrArg (G ≫ ·) (Subcomplex.fromPreimage_ι (fibre q t) w)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) hG).trans ?_)
    rw [Category.assoc, hH, ι₁_comp_assoc]
  · have := isCoCartesianEdge_app_end hw.1 H e (by rw [hH₀]; exact he) hHc
    rwa [← hG] at this
  · exact (Equiv.symm_apply_eq _).1 (ha x) ▸ hhc x
  · rw [(Equiv.symm_apply_eq _).1 (ha x), ← SSet.yonedaEquiv_comp, Category.assoc, hh,
      lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · let j : (fibre w x.1 : SSet.{u}) ⟶ (fibre (w ≫ q) s : SSet.{u}) :=
      Subcomplex.homOfLE (fibre_le_fibre_comp x)
    have hj : j ≫ fibreComp w q s = const x := by
      rw [← cancel_mono (fibre q s).ι, Category.assoc, const_comp]
      exact (congrArg (j ≫ ·) (Subcomplex.fromPreimage_ι (fibre q s) w)).trans
        (fibre_ι_comp w x.1)
    have hK : (j ▷ Δ[1] ≫ H) ≫ w = snd _ _ ≫ SSet.yonedaEquiv.symm (a x).edge := by
      rw [Category.assoc, hH, ← Category.assoc, ← comp_whiskerRight, hj, ha, ← Category.assoc]
      refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp
      · simp
    have hA : (ι₁ ≫ j ▷ Δ[1] ≫ H) ≫ w = const (F.app _ x).1 := by
      rw [Category.assoc, hK, ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, (a x).tgt_eq]
    refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hA), ⟨j ▷ Δ[1] ≫ H, ⟨hK, fun k => ?_⟩,
      by rw [ι₀_comp_assoc, hH₀]; rfl, (Subcomplex.lift_ι _ _).symm⟩,
      (Subcomplex.lift_ι _ _).trans (by rw [ι₁_comp_assoc, ← hG])⟩
    rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact hHc _

end InfinityCat
