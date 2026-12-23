import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.CompactObjects.SliceOver
import Canon.Lemmas.InfinityCat.LocalObjects.Cells
import Canon.Lemmas.InfinityCat.LocalObjects.Cone

/-!
# Cocones under a simplex and under its last vertex

If the inclusion `i` of diagrams is orthogonal to all fat slices over objects, then restriction of
cocones along `i`, with vertices in any family, is eventually trivial.  This applies to the
inclusion of the last vertex in a simplex.

## Main results

* `InfinityCat.sliceOver.exists_lift_of_isOrth`, `InfinityCat.sliceOver.eventuallyTrivial_of_isOrth`:
  orthogonal inclusions.
* `InfinityCat.sliceOver.eventuallyTrivial_lastVertex`: the last vertex of a simplex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.sliceOver

variable {D K N N' : SSet.{u}} {π : K ⟶ D}

/-- For a map orthogonal to all fat slices over objects, families of cocones in one fibre lift
along restriction, relative to a simplicial subset of the parameters. -/
theorem exists_lift_of_isOrth (i : N' ⟶ N) (q : N ⟶ D)
    (h : ∀ z : D _⦋0⦌, IsOrth (altSliceOver.forget (yonedaEquiv.symm z : Δ[0] ⟶ D)) q i)
    {T : SSet.{u}} (M : T.Subcomplex) {k : K _⦋0⦌} (u : (M : SSet.{u}) ⟶ sliceOver π q)
    (v : T ⟶ sliceOver π (i ≫ q)) (hu : u ≫ restrict π i rfl = M.ι ≫ v)
    (hv : v ≫ proj π (i ≫ q) = const k) :
    ∃ w : T ⟶ sliceOver π q, M.ι ≫ w = u ∧ w ≫ restrict π i rfl = v := by
  have huk : u ≫ proj π q = const k := by
    rw [← restrict_proj i (q' := i ≫ q) rfl, reassoc_of% hu, hv, comp_const]
  obtain ⟨Gu, u₀, u₁, hGu⟩ := exists_hom_eq u
  obtain ⟨Gv, v₀, v₁, hGv⟩ := exists_hom_eq v
  have huv : (i ▷ _) ▷ Δ[1] ≫ Gu = (N' ◁ M.ι) ▷ Δ[1] ≫ Gv := by
    rw [← hGu, ← hGv, hom_restrict, comp_hom] at hu
    exact hom_inj hu
  let z : D _⦋0⦌ := π.app _ k
  let sw : ∀ A B : SSet.{u}, A ⊗ B ⟶ B ⊗ A := fun A B => CartesianMonoidalCategory.lift (snd A B) (fst A B)
  obtain ⟨fu, hfu, hfu'⟩ := exists_lift_of_cocone (z := z) (snd _ N ≫ q) (sw _ N ▷ Δ[1] ≫ Gu)
    (by rw [ι₀_comp_assoc, u₀, lift_fst_assoc])
    (by rw [ι₁_comp_assoc, u₁, huk, const_comp, comp_const, comp_const])
  obtain ⟨fv, hfv, hfv'⟩ := exists_lift_of_cocone (z := z) (snd _ N' ≫ i ≫ q)
    (sw _ N' ▷ Δ[1] ≫ Gv) (by rw [ι₀_comp_assoc, v₀, lift_fst_assoc])
    (by rw [ι₁_comp_assoc, v₁, hv, const_comp, comp_const, comp_const])
  obtain ⟨g, hgv, hgu, hg⟩ := h z M fv fu hfv' hfu' (altSliceOver.hom_ext_cocone (by
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, hfv, hfu]
    ext d ⟨⟨y, b⟩, t⟩
    exact (congrArg (fun φ : (N' ⊗ (M : SSet.{u})) ⊗ Δ[1] ⟶ D => φ.app d ((b, y), t))
      huv).symm))
  let G : (N ⊗ T) ⊗ Δ[1] ⟶ D := sw N _ ▷ Δ[1] ≫ g ▷ Δ[1] ≫ altSliceOver.cocone z
  have G₀ : ι₀ ≫ G = fst N _ ≫ q := by
    rw [ι₀_comp_assoc, ι₀_comp_assoc, altSliceOver.ι₀_cocone, hg, lift_snd_assoc]
  have G₁ : ι₁ ≫ G = snd N T ≫ const k ≫ π := by
    rw [ι₁_comp_assoc, ι₁_comp_assoc, altSliceOver.ι₁_cocone, const_comp, comp_const, comp_const,
      comp_const]
  refine ⟨hom G (const k) G₀ G₁, ?_, ?_⟩
  · rw [comp_hom]
    conv_rhs => rw [← hGu]
    congr 1
    · have e := congrArg (fun f => f ▷ Δ[1] ≫ altSliceOver.cocone z) hgu
      simp only [comp_whiskerRight_assoc, hfu] at e
      ext d ⟨⟨b, y⟩, t⟩
      exact congrArg (fun φ : ((M : SSet.{u}) ⊗ N) ⊗ Δ[1] ⟶ D => φ.app d ((y, b), t)) e
    · rw [huk, comp_const]
  · rw [hom_restrict]
    conv_rhs => rw [← hGv]
    congr 1
    · have e := congrArg (fun f => f ▷ Δ[1] ≫ altSliceOver.cocone z) hgv
      simp only [comp_whiskerRight_assoc, hfv] at e
      ext d ⟨⟨b, y⟩, t⟩
      exact congrArg (fun φ : (T ⊗ N') ⊗ Δ[1] ⟶ D => φ.app d ((y, b), t)) e
    · exact hv.symm

/-- Restriction along a map that is orthogonal to all fat slices over objects is eventually
trivial. -/
theorem eventuallyTrivial_of_isOrth (i : N' ⟶ N) (q : N ⟶ D)
    (h : ∀ z : D _⦋0⦌, IsOrth (altSliceOver.forget (yonedaEquiv.symm z : Δ[0] ⟶ D)) q i) :
    EventuallyTrivial (restrict π i (q' := i ≫ q) rfl) (proj π (i ≫ q)) := by
  intro n k u v hu hv
  obtain ⟨w, hwu, hwv⟩ := exists_lift_of_isOrth i q h ∂Δ[n] u v hu hv
  exact hwu ▸ EventuallySolvable.of_lift hv w hwv

/-- The inclusion of the last vertex of a simplex is orthogonal to a map that lifts homotopies
from the end `1`. -/
theorem isOrth_lastVertex {R : SSet.{u}} {p : R ⟶ D} (hp : LiftsHomotopiesFromOne p) (d : ℕ)
    (q : Δ[d] ⟶ D) :
    IsOrth p q (const (stdSimplex.obj₀Equiv.symm (Fin.last d)) : Δ[0] ⟶ Δ[d]) := by
  let i : Δ[0] ⟶ (Δ[d] : SSet.{u}) := const (stdSimplex.obj₀Equiv.symm (Fin.last d))
  have hpt : ∀ {m : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj m) l,
      SSet.stdSimplex.asOrderHom (i.app m x) l = Fin.last d := fun _ _ => rfl
  have hi : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    exact fun x y _ => SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  refine IsOrth.iso_comp (asIso (Subcomplex.toRange i)) (i := (Subcomplex.range i).ι)
    (hp.isOrth_of_deformation _ q (deformToLast d) (ι₀_deformToLast d) ?_ ?_)
  · rintro m x t ⟨y, rfl⟩
    refine ⟨y, SSet.stdSimplex.ext _ _ fun l => ?_⟩
    change Fin.last d = ite _ _ _
    split_ifs with h
    · exact (hpt y l).symm
    · rfl
  · intro m x
    refine ⟨(SSet.stdSimplex.isTerminalObj₀.from Δ[d]).app m x, ?_⟩
    rw [deformToLast_app_one]
    rfl

/-- Restriction of cocones from a simplex to its last vertex is eventually trivial. -/
theorem eventuallyTrivial_lastVertex [Quasicategory D] (d : ℕ) (q : Δ[d] ⟶ D) :
    EventuallyTrivial
      (restrict π (const (stdSimplex.obj₀Equiv.symm (Fin.last d)) : Δ[0] ⟶ Δ[d])
        (q' := _ ≫ q) rfl) (proj π (_ ≫ q)) :=
  eventuallyTrivial_of_isOrth _ q fun z =>
    isOrth_lastVertex (LiftsHomotopiesFromOne.altSliceOver_forget z) d q

end InfinityCat.sliceOver
