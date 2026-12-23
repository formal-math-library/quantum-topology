import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceHorn
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalReflection
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalTuples

/-!
# Localising edges and their horns in a fibre

For a map `e : 1 ⟶ E` an edge of a symmetric monoidal infinity-category is *localising* if each
of its components becomes, after a coCartesian edge, invertible after tensoring with `E`.  If `e`
is idempotent, a localising edge of a fibre is initial among the edges from its source to local
tuples: by the Segal condition this is the corresponding fact about its components.

See more: Lurie, *Higher algebra*, Proposition 4.8.2.7.

## Main results

* `InfinityCat.Operators.exists_fill_horn_fibre`: horns of a fibre on a localising edge with the
  other vertices local have fillers.
* `InfinityCat.Operators.exists_fill_horn_const`: the same in the total space.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

namespace Operators

variable (C : SymmetricMonoidalInfinityCategory.{u})
  {E : Colours (isOperatorCategory_homotopyIndex C)}

/-- An edge is *localising* for `e : 1 ⟶ E` if its composite with each inert universal operation
on its target is a universal operation followed by a map that becomes invertible after tensoring
with `E`. -/
def IsLocalising (_ : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ E) {x y : C.total _⦋0⦌}
    (c : Edge x y) : Prop :=
  ∀ (v : Colours (isOperatorCategory_homotopyIndex C))
    (f : HomotopyCategory.mk (V := (truncation 2).obj C.total) y ⟶ v.1),
    IsUniversalArrow (homotopyIndex C.proj) f → FinPtd.IsInert ((homotopyIndex C.proj).map f) →
      ∃ (v₀ : Colours (isOperatorCategory_homotopyIndex C))
        (h : HomotopyCategory.mk (V := (truncation 2).obj C.total) x ⟶ v₀.1) (u : v₀ ⟶ v),
        IsUniversalArrow (homotopyIndex C.proj) h ∧ IsIso (E ◁ u) ∧ edgeClass C c ≫ f = h ≫ u.1

/-- The vertices of the horn other than the first include the end of the initial edge. -/
theorem hornInitialEdge_target_ne (n : ℕ) :
    ((Λ[n + 2, 0] : SSet.{u}).δ 0 (hornInitialEdge n)).1 ≠ stdSimplex.obj₀Equiv.symm 0 :=
  fun h => (zero_ne_one (α := Fin (n + 3)))
    (congrArg (fun z => stdSimplex.asOrderHom z (0 : Fin 1)) h).symm

variable {C} {e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ E}

/-- A horn of a fibre on a localising edge, with the other vertices local tuples, has a
filler. -/
theorem exists_fill_horn_fibre (he : IsIdempotentObject e) {m : ℕ}
    {w y : (fibre C.proj (NFin.pt m) : SSet.{u}) _⦋0⦌} (g : Edge w y)
    (hg : IsLocalising C e (g.map (fibre C.proj (NFin.pt m)).ι)) (n : ℕ)
    (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ fibre C.proj (NFin.pt m))
    (hσ₀ : σ₀.app _ (hornInitialEdge n) = g.edge)
    (hP : ∀ v : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌, v.1 ≠ stdSimplex.obj₀Equiv.symm 0 →
      (σ₀.app _ v).1 ∈ localTuples C e) :
    ∃ σ : Δ[n + 2] ⟶ (fibre C.proj (NFin.pt m) : SSet.{u}), Λ[n + 2, 0].ι ≫ σ = σ₀ := by
  let hPC := isOperatorCategory_homotopyIndex C
  obtain ⟨G, hG, hF⟩ := C.isSymmetricMonoidal.segal m
  obtain ⟨π, hπ, hnat⟩ := exists_tuple_of_associated C hG
  have hinert : ∀ a i, FinPtd.IsInert ((homotopyIndex C.proj).map (π a i)) := fun a i => by
    have := (hπ a i).toIsHomLift
    rw [IsHomLift.fac' (homotopyIndex C.proj) (FinPtd.rho.{u} m i) (π a i)]
    refine FinPtd.IsInert.comp ?_ (FinPtd.IsInert.comp ?_ ?_)
    · exact FinPtd.IsInert.of_isIso _
    · exact NFin.isInertEdge_rho m i
    · exact FinPtd.IsInert.of_isIso _
  -- the components are local
  have hloc : ∀ a, a.1 ∈ localTuples C e → ∀ i, IsIso (e ▷ colourOf ((G i).app _ a)) :=
    fun a ha i => ha (colourOf ((G i).app _ a)) (π a i) ((hπ a).isUniversalArrow i) (hinert a i)
  have hy : y.1 ∈ localTuples C e := by
    have h := hP _ (hornInitialEdge_target_ne n)
    rwa [δ_naturality_apply σ₀, hσ₀, g.tgt_eq] at h
  have hfill : ∀ i, ∃ σ : Δ[n + 2] ⟶ (underlying C.proj : SSet.{u}),
      Λ[n + 2, 0].ι ≫ σ = σ₀ ≫ G i := fun i => by
    refine exists_fill_horn_underlying he (g.map (G i)) (hloc y hy i) ?_ n (σ₀ ≫ G i)
      (congrArg ((G i).app _) hσ₀) fun v hv => hloc _ (hP v hv) i
    obtain ⟨v₀, h, u, hh, hu, hfac⟩ :=
      hg (colourOf ((G i).app _ y)) (π y i) ((hπ y).isUniversalArrow i) (hinert y i)
    have hmap : selection (x := v₀) h =
        selection (x := colourOf ((G i).app _ w)) (π w i) := by
      rw [← selection_comp_colourHom h u, ← hfac, ← selection_comp_colourHom
        (x := colourOf ((G i).app _ w)) (y := colourOf ((G i).app _ y)) (π w i)
        (classOf (g.map (G i))), classOf_val]
      exact congrArg (selection (x := colourOf ((G i).app _ y))) (hnat w y g i)
    let k : (colourOf ((G i).app _ w) : Colours hPC) ≅ v₀ :=
      descIso ((hπ w).isUniversalArrow i) hh hmap.symm
    have heq : classOf (g.map (G i)) = k.hom ≫ u := by
      refine colourHom_ext ((hπ w).isUniversalArrow i) ?_
      rw [classOf_val, ← hnat w y g i]
      exact hfac.trans (fac_descIso_assoc _).symm
    have : IsIso (E ◁ k.hom) := (whiskerLeftIso E k).isIso_hom
    rw [heq, MonoidalCategory.whiskerLeft_comp]
    infer_instance
  choose σ hσ using hfill
  exact hF.exists_fill_horn n 0 σ₀ (Pi.lift σ)
    (Limits.Pi.hom_ext _ _ fun i => by simp [hσ i])

/-- A horn over a constant simplex on a localising edge, with the other vertices local tuples, has
a filler over the constant simplex. -/
theorem exists_fill_horn_const (he : IsIdempotentObject e) {m : ℕ} {w y : C.total _⦋0⦌}
    (g : Edge w y) (hg : IsLocalising C e g) (n : ℕ) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ C.total)
    (hσ₀p : σ₀ ≫ C.proj = SSet.const (NFin.pt m))
    (hσ₀ : σ₀.app _ (hornInitialEdge n) = g.edge)
    (hP : ∀ v : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌, v.1 ≠ stdSimplex.obj₀Equiv.symm 0 →
      σ₀.app _ v ∈ localTuples C e) :
    ∃ σ : Δ[n + 2] ⟶ C.total, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ C.proj = SSet.const (NFin.pt m) := by
  let σ₁ := Subcomplex.lift σ₀ (range_le_fibre C.proj (NFin.pt m) σ₀ hσ₀p)
  let c := σ₁.app _ (hornInitialEdge n)
  have hc : c.1 = g.edge := hσ₀
  have hw : w ∈ (fibre C.proj (NFin.pt m)).obj (op ⦋0⦌) := by
    rw [← g.src_eq, ← hc]
    exact ((fibre C.proj (NFin.pt m) : SSet.{u}).δ 1 c).2
  have hy : y ∈ (fibre C.proj (NFin.pt m)).obj (op ⦋0⦌) := by
    rw [← g.tgt_eq, ← hc]
    exact ((fibre C.proj (NFin.pt m) : SSet.{u}).δ 0 c).2
  let g' : Edge (X := (fibre C.proj (NFin.pt m) : SSet.{u})) ⟨w, hw⟩ ⟨y, hy⟩ :=
    Edge.mk c (Subtype.ext ((congrArg (C.total.δ 1) hc).trans g.src_eq))
      (Subtype.ext ((congrArg (C.total.δ 0) hc).trans g.tgt_eq))
  obtain ⟨σ, hσ⟩ := exists_fill_horn_fibre he g'
    ((Edge.ext hc : g'.map (fibre C.proj (NFin.pt m)).ι = g) ▸ hg) n σ₁ rfl hP
  refine ⟨σ ≫ (fibre C.proj (NFin.pt m)).ι, ?_, ?_⟩
  · rw [← Category.assoc, hσ]
    exact Subcomplex.lift_ι _ _
  · rw [Category.assoc, fibre_ι_comp, comp_const]

end Operators

end InfinityCat
