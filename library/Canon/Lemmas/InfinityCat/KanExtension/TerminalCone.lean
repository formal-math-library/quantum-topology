import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdge

/-!
# Cones on categories with a terminal object

A cone on a category with a terminal object is a colimit cone over `p` as soon as its arrow from
that object to the apex goes to a coCartesian edge: for the category with one object the rims are
outer horns with that edge, and the terminal object reflects every object (compare Lurie,
*Higher topos theory*, Example 4.3.1.4 and Proposition 4.3.1.7).

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_subsingleton`
* `InfinityCat.NerveCone.isColimitOver_of_isTerminal`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite Limits

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{v} K] {X S : SSet.{max u v}} {p : X ⟶ S}
  {F : nerve (Join K (Fin 1)) ⟶ X}

/-- A cone on a point whose arrow goes to a coCartesian edge is a colimit cone. -/
theorem isColimitOver_of_subsingleton (t : K) (ht : ∀ k : K, k = t)
    (hhom : ∀ k k' : K, Subsingleton (k ⟶ k'))
    (h : IsCoCartesianEdge p (F.app _ (nerve.edgeMk (Join.edge t (0 : Fin 1))).edge)) :
    IsColimitOver p F := by
  intro r f w hw hF
  let J := Join K (Fin (r + 2))
  have : Quiver.IsThin J := fun a b ↦ by
    rcases a with a | a <;> rcases b with b | b
    · exact ⟨fun g g' ↦ ULift.ext _ _ ((hhom a b).elim _ _)⟩
    · exact ⟨fun g g' ↦ Subsingleton.elim (α := PUnit) _ _⟩
    · exact ⟨fun g ↦ (Join.false_of_right_to_left g).elim⟩
    · exact ⟨fun g g' ↦ ULift.down_injective (Subsingleton.elim _ _)⟩
  let pos : J → Fin (r + 3) := fun
    | .left _ => 0
    | .right l => l.succ
  have hpos : ∀ {a b : J}, (a ⟶ b) → pos a ≤ pos b := by
    rintro (a | a) (b | b) g
    · exact le_rfl
    · exact Fin.zero_le _
    · exact (Join.false_of_right_to_left g).elim
    · exact Fin.succ_le_succ_iff.2 (leOfHom g.down)
  let vtx : Fin (r + 3) → J := Fin.cases (.left t) .right
  have hvtx : ∀ a, vtx (pos a) = a := by
    rintro (a | a)
    · exact congrArg Join.left (ht a).symm
    · rfl
  have hvtx' : ∀ i, pos (vtx i) = i := fun i ↦ by
    induction i using Fin.cases <;> rfl
  have hmono : ∀ i j, i ≤ j → Nonempty (vtx i ⟶ vtx j) := fun i j hij ↦ by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact ⟨𝟙 _⟩
      | succ j => exact ⟨Join.edge t j⟩
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
      | succ j =>
        exact ⟨(Join.inclRight K _).map (homOfLE (Fin.succ_le_succ_iff.1 hij))⟩
  let Φ : ComposableArrows J (r + 2) :=
    { obj := vtx
      map := fun g ↦ (hmono _ _ (leOfHom g)).some
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let ψ : (Δ[r + 2] : SSet.{max u v}) ⟶ nerve J := SSet.yonedaEquiv.symm Φ
  let φ : nerve J ⟶ (Δ[r + 2] : SSet.{max u v}) :=
    { app := fun m ↦ ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun k ↦ pos ((x : ComposableArrows J m.unop.len).obj k), fun _ _ hkl ↦
          hpos ((x : ComposableArrows J m.unop.len).map (homOfLE hkl))⟩)
      naturality := fun _ _ _ ↦ rfl }
  have hφψ : ∀ m x, ψ.app m (φ.app m x) = x := fun m x ↦
    CategoryTheory.Functor.hext (fun i ↦ hvtx _) fun i j g ↦ by
      have hij := hvtx ((x : ComposableArrows J m.unop.len).obj i)
      have hij' := hvtx ((x : ComposableArrows J m.unop.len).obj j)
      exact Subsingleton.helim (congrArg₂ Quiver.Hom hij hij') _ _
  have hrim : ∀ (m : SimplexCategoryᵒᵖ) (s : (Δ[r + 2] : SSet.{max u v}).obj m),
      s ∈ (Λ[r + 2, 0] : (Δ[r + 2] : SSet.{max u v}).Subcomplex).obj m ↔
        ψ.app m s ∈ (rim K (r + 1)).obj m := by
    rintro ⟨⟨d⟩⟩ s
    refine (mem_horn_iff_notMem_range s 0).trans ⟨?_, ?_⟩
    · rintro ⟨j, hj, hs⟩
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
      refine ⟨l, fun i e ↦ hs ⟨i, ?_⟩⟩
      exact (hvtx' _).symm.trans (congrArg pos e)
    · rintro ⟨l, hl⟩
      refine ⟨l.succ, Fin.succ_ne_zero l, ?_⟩
      rintro ⟨i, hi⟩
      exact hl i ((congrArg vtx hi).trans (show vtx l.succ = .right l from rfl))
  let σ₀ : (Λ[r + 2, 0] : SSet.{max u v}) ⟶ X :=
    Subcomplex.lift (Λ[r + 2, 0].ι ≫ ψ) (by rintro m _ ⟨s, rfl⟩; exact (hrim m s.1).1 s.2) ≫ f
  obtain ⟨σ, hσ, hσp⟩ := h r σ₀ (ψ ≫ w) (by
      ext m s
      exact congrArg (fun ξ : (rim K (r + 1) : SSet.{max u v}) ⟶ S ↦ ξ.app m ⟨_, _⟩) hw) (by
      rw [← hF]
      refine congrArg (f.app _) (Subtype.ext ?_)
      refine CategoryTheory.Functor.hext (fun i ↦ ?_) fun i j g ↦ ?_
      · fin_cases i <;> rfl
      · refine Subsingleton.helim (congrArg₂ Quiver.Hom ?_ ?_) _ _
        · fin_cases i <;> rfl
        · fin_cases j <;> rfl)
  refine ⟨φ ≫ σ, ?_, ?_⟩
  · ext m x
    have hx : φ.app m x.1 ∈ (Λ[r + 2, 0] : (Δ[r + 2] : SSet.{max u v}).Subcomplex).obj m :=
      (hrim m _).2 ((hφψ m x.1).symm ▸ x.2)
    refine (congrArg (fun ξ : (Λ[r + 2, 0] : SSet.{max u v}) ⟶ X ↦ ξ.app m ⟨_, hx⟩) hσ).trans ?_
    exact congrArg (f.app m) (Subtype.ext (hφψ m x.1))
  · ext m x
    exact (congrArg (fun ξ : (Δ[r + 2] : SSet.{max u v}) ⟶ S ↦ ξ.app m (φ.app m x)) hσp).trans
      (congrArg (w.app m) (hφψ m x))

/-- **A cone on a category with a terminal object is a colimit cone** if the arrow from that
object to the apex goes to a coCartesian edge. -/
theorem isColimitOver_of_isTerminal [InnerFibration p] {t : K} (ht : IsTerminal t)
    (h : IsCoCartesianEdge p (F.app _ (nerve.edgeMk (Join.edge t (0 : Fin 1))).edge)) :
    IsColimitOver p F := by
  let P : ObjectProperty K := fun k ↦ k = t
  have hP : Reflective.HasReflections P := fun e _ ↦
    ⟨t, ht.from e, ⟨rfl, fun {z'} hz g ↦ by
      have e' : t = z' := hz.symm
      refine ⟨eqToHom e', ?_, fun k _ ↦ ?_⟩
      · exact (cancel_mono (eqToHom e'.symm)).1 (ht.hom_ext _ _)
      · exact (cancel_mono (eqToHom e'.symm)).1 (ht.hom_ext _ _)⟩⟩
  refine Reflective.isColimitOver_of_restrict hP ?_
  refine isColimitOver_of_subsingleton (⟨t, rfl⟩ : P.FullSubcategory)
    (fun k ↦ ObjectProperty.FullSubcategory.ext k.2) (fun k k' ↦ ⟨fun g g' ↦ ?_⟩) ?_
  · exact ObjectProperty.hom_ext _
      ((cancel_mono (eqToHom (k'.2 : k'.1 = t))).1 (ht.hom_ext _ _))
  · refine (congrArg (fun z ↦ IsCoCartesianEdge p (F.app _ z)) ?_).mpr h
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)

end InfinityCat.NerveCone
