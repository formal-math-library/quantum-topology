import Canon.Lemmas.InfinityCat.Limits.FullDiagramLimits
import Canon.Lemmas.InfinityCat.Limits.LimitInterchange
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.PointedPullback

/-!
# Diagrams with prescribed terminal objects and pullback squares

Let `X` be a quasicategory with pullbacks and a terminal object.  The diagrams in `X` that carry
given vertices to terminal objects and given squares to pullback squares are closed under limits
taken vertex by vertex, limits commuting with limits, so their limits are taken vertex by vertex.

## Main definitions

* `InfinityCat.pullbackDiagrams`: the diagrams.

## Main results

* `InfinityCat.mem_pullbackDiagrams_of_isFinalCone_evalAt`: closure under limits.
* `InfinityCat.isFinalCone_pullbackDiagrams_iff`: limits, vertex by vertex.
* `InfinityCat.isPullbackSquare_pullbackDiagrams_iff`: pullback squares, vertex by vertex.
* `InfinityCat.isHomTerminal_pullbackDiagrams_iff`: terminal objects, vertex by vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A L X : SSet.{u}} {T : Set (A _⦋0⦌)} {Q : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A)}

/-- A cone on the empty diagram is a limit exactly when its vertex is final. -/
theorem isFinalCone_iff_isStronglyFinal_of_isEmpty [Quasicategory X] [IsEmpty (L _⦋0⦌)]
    (e : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) : IsFinalCone e x ↔ IsStronglyFinal x := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : IsEmpty (L.op _⦋0⦌) := ⟨fun k => isEmptyElim (α := L _⦋0⦌) (opObjEquiv k)⟩
  rw [isFinalCone_iff_opCylinder (hom_ext_of_isEmpty_vertex _ _),
    isColimitCocone_iff_isStronglyInitial_of_isEmpty, isStronglyFinal_iff_isStronglyInitial_op]

/-- The diagrams on `A` that carry the vertices in `T` to terminal objects and the squares in `Q` to
pullback squares. -/
def pullbackDiagrams (T : Set (A _⦋0⦌)) (Q : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A)) (X : SSet.{u}) :
    ((ihom A).obj X).Subcomplex :=
  InfinityCat.fullSubcomplex _ {F | (∀ t ∈ T, IsHomTerminal X ((evalAt X t).app _ F)) ∧
    ∀ q ∈ Q, IsPullbackSquare ((unitSquareTriangle 0 1).map (q ≫ homOfVertex F))
      ((unitSquareTriangle 1 0).map (q ≫ homOfVertex F))}

theorem isFullInclusion_pullbackDiagrams : SSet.IsFullInclusion (pullbackDiagrams T Q X).ι :=
  SSet.isFullInclusion_infinityCat_fullSubcomplex _

instance [Quasicategory X] : Quasicategory (pullbackDiagrams T Q X : SSet.{u}) :=
  inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u}))

variable [Quasicategory X]
  (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
    ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) (h₀ : ∃ z, IsHomTerminal X z)
include hX h₀

/-- **A limit of such diagrams taken vertex by vertex** is one. -/
theorem mem_pullbackDiagrams_of_isFinalCone_evalAt {h : L ⊗ Δ[1] ⟶ (ihom A).obj X}
    {x : ((ihom A).obj X) _⦋0⦌} (hι₀ : ι₀ ≫ h = const x)
    (hh : ∀ a, IsFinalCone (h ≫ evalAt X a) ((evalAt X a).app _ x))
    (hl : ∀ l : L _⦋0⦌, (ι₁ ≫ h).app _ l ∈ (pullbackDiagrams T Q X).obj (op ⦋0⦌)) :
    x ∈ (pullbackDiagrams T Q X).obj (op ⦋0⦌) := by
  obtain ⟨z, hz⟩ := h₀
  have hl' := fun l => (vertex_mem_fullSubcomplex_iff _).1 (hl l)
  refine (vertex_mem_fullSubcomplex_iff _).2 ⟨fun t ht => ?_, fun q hq => ?_⟩
  · exact (hh t).isHomTerminal_apex (by rw [reassoc_of% hι₀, const_comp]) hz fun l => (hl' l).1 t ht
  · rw [isPullbackSquare_iff_isFinalCone]
    exact isFinalCone_homOfVertex_of_evalAt hι₀ hh q (d₀ := unitSquareVertex 0 0)
      ((congrArg (ι₀ ≫ ·) (Category.comp_id _).symm).trans
        (ι₀_cospanCollapse_comp (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]))))
      (fun l => (isPullbackSquare_iff_isFinalCone _).1 ((hl' l).2 q hq)) hX

/-- **Limits** of such diagrams are taken vertex by vertex. -/
theorem isFinalCone_pullbackDiagrams_iff
    (hL : ∀ p : L ⟶ X, ∃ (c : L ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    {h : L ⊗ Δ[1] ⟶ (pullbackDiagrams T Q X : SSet.{u})}
    {x : (pullbackDiagrams T Q X : SSet.{u}) _⦋0⦌} (hι₀ : ι₀ ≫ h = const x) :
    IsFinalCone h x ↔ ∀ a, IsFinalCone (h ≫ (pullbackDiagrams T Q X).ι ≫ evalAt X a)
      (((pullbackDiagrams T Q X).ι ≫ evalAt X a).app _ x) :=
  isFinalCone_fullSubcomplex_iff hL (fun _ _ hι hh hl => (vertex_mem_fullSubcomplex_iff _).1
    (mem_pullbackDiagrams_of_isFinalCone_evalAt hX h₀ hι hh fun l =>
      (vertex_mem_fullSubcomplex_iff _).2 (hl l))) hι₀

/-- Such diagrams have the **limits** that `X` has. -/
theorem exists_isFinalCone_pullbackDiagrams
    (hL : ∀ p : L ⟶ X, ∃ (c : L ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    (q : L ⟶ (pullbackDiagrams T Q X : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (pullbackDiagrams T Q X : SSet.{u}))
      (x : (pullbackDiagrams T Q X : SSet.{u}) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x := by
  obtain ⟨h, x, h₁, hι₀, hh, -⟩ := exists_isFinalCone_fullSubcomplex hL (fun _ _ hι hh hl =>
    (vertex_mem_fullSubcomplex_iff _).1 (mem_pullbackDiagrams_of_isFinalCone_evalAt hX h₀ hι hh
      fun l => (vertex_mem_fullSubcomplex_iff _).2 (hl l))) q
  exact ⟨h, x, h₁, hι₀, hh⟩

/-- **Pullback squares** of such diagrams are taken vertex by vertex. -/
theorem isPullbackSquare_pullbackDiagrams_iff
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (pullbackDiagrams T Q X : SSet.{u})) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      ∀ a, IsPullbackSquare
        ((unitSquareTriangle 0 1).map (z ≫ (pullbackDiagrams T Q X).ι ≫ evalAt X a))
        ((unitSquareTriangle 1 0).map (z ≫ (pullbackDiagrams T Q X).ι ≫ evalAt X a)) := by
  simp only [isPullbackSquare_iff_isFinalCone]
  exact isFinalCone_pullbackDiagrams_iff hX h₀ hX (ι₀_cospanCollapse_comp z)

/-- Such a diagram is **terminal** among them when its values are. -/
theorem isHomTerminal_pullbackDiagrams_iff (v : (pullbackDiagrams T Q X : SSet.{u}) _⦋0⦌) :
    IsHomTerminal (pullbackDiagrams T Q X : SSet.{u}) v ↔
      ∀ a, IsHomTerminal X (((pullbackDiagrams T Q X).ι ≫ evalAt X a).app _ v) := by
  have : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) :=
    ⟨fun x => x.2 (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩)⟩
  have : IsEmpty (((∂Δ[0] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
  obtain ⟨c⟩ := nonempty_hom_of_isEmpty (X := (∂Δ[0] : SSet.{u}) ⊗ Δ[1])
    (pullbackDiagrams T Q X : SSet.{u})
  simp only [← isStronglyFinal_iff_isHomTerminal]
  rw [← isFinalCone_iff_isStronglyFinal_of_isEmpty c]
  refine (isFinalCone_pullbackDiagrams_iff hX h₀ (fun p => ?_)
    (hom_ext_of_isEmpty_vertex _ _)).trans
      (forall_congr' fun a => isFinalCone_iff_isStronglyFinal_of_isEmpty _ _)
  obtain ⟨t, ht⟩ := h₀
  obtain ⟨η⟩ := nonempty_hom_of_isEmpty (X := (∂Δ[0] : SSet.{u}) ⊗ Δ[1]) X
  exact ⟨η, t, hom_ext_of_isEmpty_vertex _ _, hom_ext_of_isEmpty_vertex _ _,
    (isFinalCone_iff_isStronglyFinal_of_isEmpty _ _).2 ((isStronglyFinal_iff_isHomTerminal _).2 ht)⟩

end InfinityCat
