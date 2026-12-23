import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Maps that are bijective over the vertices

An equivalence of groupoids gives a map of nerves for which a simplex of the target, together with
vertices of the source over its vertices, comes from exactly one simplex of the source.  A map of
simplicial sets with this property is a weak homotopy equivalence if the identity of the target is
homotopic to a map whose vertices lie in the image.

## Main results

* `HigherCat.existsUnique_lift_of_vertices`: such a map lifts maps along lifts of the vertices.
* `HigherCat.isWeakEquivalence_of_vertices`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat

variable {A X Y : SSet.{u}} {f : X ⟶ Y}

/-- If a simplex with lifts of its vertices has exactly one lift, then a map with a lift of its
vertices has exactly one lift. -/
theorem existsUnique_lift_of_vertices
    (hf : ∀ (K : SimplexCategory) (x : Fin (K.len + 1) → X _⦋0⦌) (y : Y.obj (op K)),
      (∀ i, f.app _ (x i) = Y.map (⦋0⦌.const K i).op y) →
        ∃! z, (∀ i, X.map (⦋0⦌.const K i).op z = x i) ∧ f.app _ z = y)
    (b : A ⟶ Y) (s : A _⦋0⦌ → X _⦋0⦌) (hs : ∀ a, f.app _ (s a) = b.app _ a) :
    ∃! g : A ⟶ X, (∀ a, g.app _ a = s a) ∧ g ≫ f = b := by
  have hv {Z : SSet.{u}} {K L : SimplexCategory} (θ : K ⟶ L) (i : Fin (K.len + 1))
      (z : Z.obj (op L)) : Z.map (⦋0⦌.const K i).op (Z.map θ.op z) =
        Z.map (⦋0⦌.const L (θ.toOrderHom i)).op z :=
    (ConcreteCategory.congr_hom (Z.map_comp θ.op (⦋0⦌.const K i).op) z).symm
  have h K (a : A.obj (op K)) := hf K (fun i => s (A.map (⦋0⦌.const K i).op a)) (b.app _ a)
    fun i => (hs _).trans (NatTrans.naturality_apply b _ a)
  choose g hg hu using h
  refine ⟨⟨fun K => ↾(g K.unop), fun K L θ => ?_⟩, ⟨fun a => ?_, ?_⟩, fun g' hg' => ?_⟩
  · ext a
    refine (hu L.unop (A.map θ a) _ ⟨fun i => ?_, ?_⟩).symm
    · refine (hv θ.unop i _).trans (((hg K.unop a).1 _).trans (congrArg s ?_))
      exact (hv θ.unop i a).symm
    · refine (NatTrans.naturality_apply f θ _).trans ?_
      refine (congrArg (Y.map θ) (hg K.unop a).2).trans ?_
      exact (NatTrans.naturality_apply b θ a).symm
  · have h1 := (hg ⦋0⦌ a).1 0
    rwa [SimplexCategory.const_eq_id, op_id, X.map_id, A.map_id] at h1
  · ext K a
    exact (hg K.unop a).2
  · ext K a
    refine hu K.unop a _ ⟨fun i => ?_, ?_⟩
    · exact (NatTrans.naturality_apply g' _ a).symm.trans (hg'.1 _)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hg'.2 K) a

/-- A map for which a simplex with lifts of its vertices has exactly one lift is a weak homotopy
equivalence if the identity of the target is homotopic to a map whose vertices lift. -/
theorem isWeakEquivalence_of_vertices
    (hf : ∀ (K : SimplexCategory) (x : Fin (K.len + 1) → X _⦋0⦌) (y : Y.obj (op K)),
      (∀ i, f.app _ (x i) = Y.map (⦋0⦌.const K i).op y) →
        ∃! z, (∀ i, X.map (⦋0⦌.const K i).op z = x i) ∧ f.app _ z = y)
    (H : Y ⊗ Δ[1] ⟶ Y) (h₀ : SSet.ι₀ ≫ H = 𝟙 Y)
    (h₁ : ∀ y : Y _⦋0⦌, ∃ x, f.app _ x = (SSet.ι₁ ≫ H).app _ y) : IsWeakEquivalence f := by
  choose s hs using h₁
  obtain ⟨g, ⟨hg, hgf⟩, -⟩ := existsUnique_lift_of_vertices hf (SSet.ι₁ ≫ H) s hs
  -- the homotopy from the identity of the source, on the vertices
  let t : (X ⊗ Δ[1] : SSet.{u}) _⦋0⦌ → X _⦋0⦌ := fun z =>
    if SSet.stdSimplex.asOrderHom z.2 0 = 0 then z.1 else s (f.app _ z.1)
  have ht z : f.app _ (t z) = (f ▷ Δ[1] ≫ H).app _ z := by
    obtain ⟨x, e⟩ := z
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective e
    match i with
    | 0 =>
      have h : t (x, SSet.stdSimplex.obj₀Equiv.symm 0) = x := if_pos rfl
      rw [h]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) (f.app _ x)).symm
    | 1 =>
      have h : t (x, SSet.stdSimplex.obj₀Equiv.symm 1) = s (f.app _ x) := if_neg one_ne_zero
      rw [h]
      exact hs _
  obtain ⟨K, ⟨hK, hKf⟩, -⟩ := existsUnique_lift_of_vertices hf (f ▷ Δ[1] ≫ H) t ht
  have hK₀ : SSet.ι₀ ≫ K = 𝟙 X := by
    refine (existsUnique_lift_of_vertices hf f id fun _ => rfl).unique ⟨fun a => ?_, ?_⟩
      ⟨fun _ => rfl, Category.id_comp _⟩
    · exact (hK _).trans (if_pos rfl)
    · rw [Category.assoc, hKf]
      exact congrArg (f ≫ ·) h₀
  have hK₁ : SSet.ι₁ ≫ K = f ≫ g := by
    refine (existsUnique_lift_of_vertices hf (f ≫ SSet.ι₁ ≫ H) (fun a => s (f.app _ a))
      fun a => hs _).unique ⟨fun a => ?_, ?_⟩ ⟨fun a => hg _, ?_⟩
    · exact (hK _).trans (if_neg one_ne_zero)
    · rw [Category.assoc, hKf]
      rfl
    · rw [Category.assoc, hgf]
  exact isWeakEquivalence_of_homotopyInverse f g
    (HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk K hK₀ hK₁)).symm
    ((HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk H h₀ hgf.symm)).symm)

end HigherCat
