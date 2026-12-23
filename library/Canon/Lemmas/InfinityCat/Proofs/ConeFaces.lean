import Canon.Lemmas.InfinityCat.Proofs.ColimitConeCocone
import Canon.Lemmas.InfinityCat.KanExtension.JoinHorn

/-!
# Maps on joins from their faces

Maps on the faces of the join with a triangle that agree at the vertices give a map on its rim,
and so a colimit cone extends two cones to the join with the interval and three such maps to the
join with the triangle.  Two maps with a common cone at the vertex `0` and a triangle on their
edges give the map between their other cones.

## Main results

* `InfinityCat.NerveCone.exists_rim_two`: the map on the rim.
* `InfinityCat.NerveCone.IsColimitOver.exists_interval`: extension of two cones.
* `InfinityCat.NerveCone.IsColimitOver.exists_triangle_faces`: extension of three faces.
* `InfinityCat.NerveCone.exists_interval_of_triangle`: the map between the other cones.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{v} K] {X S : SSet.{max u v}}

/-- The cone at a vertex of the join with the interval. -/
abbrev endCone (j : Fin 2) : nerve (Join K (Fin 1)) ⟶ nerve (Join K (Fin 2)) :=
  nerveMap (mapVertices K (endVertex j).toOrderHom)

/-- The face opposite a vertex of the join with a triangle. -/
abbrev faceJoin (i : Fin 3) : nerve (Join K (Fin 2)) ⟶ nerve (Join K (Fin 3)) :=
  nerveMap (mapVertices K (Fin.succAboveOrderEmb i).toOrderHom)

/-- The cone at the vertex `0` is the first end. -/
theorem nerveMap_inclZero_eq_endCone : nerveMap (inclZero K 1) = endCone (K := K) 0 := by
  refine congrArg nerveMap (CategoryTheory.Functor.hext (fun z ↦ ?_) fun a b g ↦ ?_)
  · rcases z with a | b <;> rfl
  · cases g <;> rfl

/-- Maps of vertices compose. -/
theorem mapVertices_comp {L M N : ℕ} (f : Fin (L + 1) →o Fin (M + 1))
    (g : Fin (M + 1) →o Fin (N + 1)) :
    nerveMap (mapVertices K f) ≫ nerveMap (mapVertices K g) =
      nerveMap (mapVertices K (g.comp f)) := by
  refine Eq.trans (SSet.hom_ext fun _ ↦ rfl :
    _ = nerveMap (mapVertices K f ⋙ mapVertices K g)) (congrArg nerveMap ?_)
  exact CategoryTheory.Functor.hext
    (fun z ↦ by rcases z with a | b <;> rfl) fun a b h ↦ by cases h <;> rfl

/-- A chain in the rim lies on a face. -/
theorem exists_mem_range_of_mem_rim {r : ℕ} {d : SimplexCategoryᵒᵖ}
    {x : (nerve (Join K (Fin (r + 2)))).obj d} (hx : x ∈ (rim K (r + 1)).obj d) :
    ∃ i : Fin (r + 2), x ∈ (Subcomplex.range
      (nerveMap (mapVertices K (Fin.succAboveOrderEmb i).toOrderHom))).obj d := by
  obtain ⟨l, hl⟩ := hx
  exact ⟨l, exists_comp_mapVertices_eq (Fin.succAboveOrderEmb l) x fun i m hm ↦
    Fin.exists_succAbove_eq fun e ↦ hl i (e ▸ hm)⟩

/-- A chain on a face lies in the rim. -/
theorem faceJoin_mem_rim (i : Fin 3) {d : SimplexCategoryᵒᵖ}
    (y : (nerve (Join K (Fin 2))).obj d) : (faceJoin i).app d y ∈ (rim K 2).obj d := by
  refine ⟨i, fun n e ↦ ?_⟩
  change (mapVertices K _).obj ((y : ComposableArrows _ d.unop.len).obj n) = _ at e
  rcases hy : (y : ComposableArrows (Join K (Fin 2)) d.unop.len).obj n with a | b <;> rw [hy] at e
  · exact nomatch e
  · exact Fin.succAbove_ne i b (Join.right.inj e)

/-- A chain at a vertex lies in the rim of the interval. -/
theorem endCone_mem_rim (j : Fin 2) {d : SimplexCategoryᵒᵖ}
    (y : (nerve (Join K (Fin 1))).obj d) : (endCone j).app d y ∈ (rim K 1).obj d := by
  refine ⟨j.rev, fun n e ↦ ?_⟩
  change (mapVertices K _).obj ((y : ComposableArrows _ d.unop.len).obj n) = _ at e
  rcases hy : (y : ComposableArrows (Join K (Fin 1)) d.unop.len).obj n with a | b <;> rw [hy] at e
  · exact nomatch e
  · have e' := Join.right.inj e
    change j = j.rev at e'
    clear e hy
    revert e'
    revert j
    decide

/-- Maps on the rim of the interval are determined by the two cones. -/
theorem rim_one_ext {f g : (rim K 1 : SSet.{max u v}) ⟶ X}
    (h : ∀ (j : Fin 2) d y hy, f.app d ⟨(endCone j).app d y, hy⟩ =
      g.app d ⟨(endCone j).app d y, hy⟩) : f = g := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨l, y, rfl⟩ := exists_mem_range_of_mem_rim hx
  have key : ∀ l : Fin 2, Fin.succAboveOrderEmb l = endVertex l.rev := fun l ↦
    DFunLike.ext _ _ (by revert l; decide)
  revert hx
  rw [key l]
  exact fun hx ↦ h l.rev d y hx

/-- Maps on the rim of the triangle are determined by the three faces. -/
theorem rim_two_ext {f g : (rim K 2 : SSet.{max u v}) ⟶ X}
    (h : ∀ (i : Fin 3) d y hy, f.app d ⟨(faceJoin i).app d y, hy⟩ =
      g.app d ⟨(faceJoin i).app d y, hy⟩) : f = g := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨i, y, rfl⟩ := exists_mem_range_of_mem_rim hx
  exact h i d y hx

private theorem exists_common_vertex :
    ∀ i i' : Fin 3, i ≠ i' → ∃ j j' : Fin 2, i.succAbove j = i'.succAbove j' := by decide

private theorem eq_common_vertex : ∀ (i i' : Fin 3) (j j' b : Fin 2), i ≠ i' →
    i.succAbove j = i'.succAbove j' → (∃ b', i.succAbove b = i'.succAbove b') → b = j := by decide

/-- **Three faces that agree at the vertices give a map on the rim of the triangle.** -/
theorem exists_rim_two (Q : Fin 3 → (nerve (Join K (Fin 2)) ⟶ X))
    (h : ∀ (i i' : Fin 3) (j j' : Fin 2), i ≠ i' → i.succAbove j = i'.succAbove j' →
      endCone j ≫ Q i = endCone j' ≫ Q i') :
    ∃ f : (rim K 2 : SSet.{max u v}) ⟶ X, ∀ (i : Fin 3) d y hy,
      f.app d ⟨(faceJoin i).app d y, hy⟩ = (Q i).app d y := by
  have : ∀ i, Mono (faceJoin (K := K) i) := fun i ↦
    have := fun d ↦ (mono_iff_injective _).2
      (nerveMap_mapVertices_injective (K := K) (Fin.succAboveOrderEmb i) d)
    NatTrans.mono_of_mono_app _
  let g (i : Fin 3) : (Subcomplex.range (faceJoin (K := K) i) : SSet.{max u v}) ⟶ X :=
    inv (Subcomplex.toRange (faceJoin i)) ≫ Q i
  have hg : ∀ i d y hy, (g i).app d ⟨(faceJoin i).app d y, hy⟩ = (Q i).app d y := fun i d y hy ↦
    congrArg (fun φ : nerve (Join K (Fin 2)) ⟶ X ↦ φ.app d y)
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange (faceJoin i)) (Q i))
  have agree : ∀ i i' : Fin 3, i ≠ i' → ∀ d x
      (hx : x ∈ (Subcomplex.range (faceJoin (K := K) i)).obj d)
      (hx' : x ∈ (Subcomplex.range (faceJoin (K := K) i')).obj d),
        (g i).app d ⟨x, hx⟩ = (g i').app d ⟨x, hx'⟩ := by
    intro i i' hii d x hx hx'
    obtain ⟨j, j', hjj⟩ := exists_common_vertex i i' hii
    obtain ⟨y, hy⟩ := id hx
    obtain ⟨y', hy'⟩ := id hx'
    subst hy
    have honly : ∀ (b : Fin 2), (∃ b', i.succAbove b = i'.succAbove b') → b = j :=
      fun b hb ↦ eq_common_vertex i i' j j' b hii hjj hb
    have honly' : ∀ (b : Fin 2), (∃ b', i'.succAbove b = i.succAbove b') → b = j' :=
      fun b hb ↦ eq_common_vertex i' i j' j b hii.symm hjj.symm hb
    have hobj : ∀ n : Fin (d.unop.len + 1),
        (mapVertices K (Fin.succAboveOrderEmb i').toOrderHom).obj
            ((y' : ComposableArrows (Join K (Fin 2)) d.unop.len).obj n) =
          (mapVertices K (Fin.succAboveOrderEmb i).toOrderHom).obj
            ((y : ComposableArrows (Join K (Fin 2)) d.unop.len).obj n) :=
      fun n ↦ Functor.congr_obj hy' n
    obtain ⟨z, hz⟩ := exists_comp_mapVertices_eq (endVertex j) y fun n b hb ↦ ⟨0, by
      refine (honly b ?_).symm
      have e := hobj n
      rw [hb] at e
      rcases hc : (y' : ComposableArrows (Join K (Fin 2)) d.unop.len).obj n with a | b' <;>
        rw [hc] at e
      · exact nomatch e
      · exact ⟨b', (Join.right.inj e).symm⟩⟩
    obtain ⟨z', hz'⟩ := exists_comp_mapVertices_eq (endVertex j') y' fun n b hb ↦ ⟨0, by
      refine (honly' b ?_).symm
      have e := hobj n
      rw [hb] at e
      rcases hc : (y : ComposableArrows (Join K (Fin 2)) d.unop.len).obj n with a | b' <;>
        rw [hc] at e
      · exact nomatch e
      · exact ⟨b', Join.right.inj e⟩⟩
    subst hz hz'
    obtain rfl : z' = z := by
      have hc : endCone (K := K) j' ≫ faceJoin i' = endCone j ≫ faceJoin i := by
        refine (mapVertices_comp _ _).trans (Eq.trans ?_ (mapVertices_comp _ _).symm)
        exact congrArg (fun f ↦ nerveMap (mapVertices K f))
          (OrderHom.ext _ _ (funext fun _ ↦ hjj.symm))
      exact nerveMap_mapVertices_injective (K := K) (endVertex j') d
        (nerveMap_mapVertices_injective (K := K) (Fin.succAboveOrderEmb i') d
          (hy'.trans (congrArg (fun φ : nerve (Join K (Fin 1)) ⟶ nerve (Join K (Fin 3)) ↦
            φ.app d z) hc).symm))
    refine (hg i d _ hx).trans ((congrArg (fun φ ↦ φ.app d z') (h i i' j j' hii hjj)).trans ?_)
    exact (hg i' d _ ⟨_, rfl⟩).symm.trans (congrArg ((g i').app d) (Subtype.ext hy'))
  let r : Fin 3 → (nerve (Join K (Fin 3))).Subcomplex := fun i ↦
    Subcomplex.range (faceJoin (K := K) i)
  obtain ⟨g', hg₁, hg₀⟩ := exists_glue (r 1) (r 0) (r 1 ⊔ r 0) le_rfl (g 1) (g 0)
    (agree 1 0 (by decide))
  obtain ⟨f, hf₂, hf'⟩ := exists_glue (r 2) (r 1 ⊔ r 0) (rim K 2) (fun d x hx ↦ by
      obtain ⟨i, hi⟩ := exists_mem_range_of_mem_rim hx
      match i with
      | 0 => exact Or.inr (Or.inr hi)
      | 1 => exact Or.inr (Or.inl hi)
      | 2 => exact Or.inl hi)
    (g 2) g' fun d x hx hx' ↦ by
      rcases hx' with hx' | hx'
      · exact (agree 2 1 (by decide) d x hx hx').trans (hg₁ d x (Or.inl hx') hx').symm
      · exact (agree 2 0 (by decide) d x hx hx').trans (hg₀ d x (Or.inr hx') hx').symm
  refine ⟨f, fun i d y hy ↦ ?_⟩
  match i with
  | 0 => exact (hf' d _ hy (Or.inr ⟨y, rfl⟩)).trans ((hg₀ d _ _ ⟨y, rfl⟩).trans (hg 0 d y _))
  | 1 => exact (hf' d _ hy (Or.inl ⟨y, rfl⟩)).trans ((hg₁ d _ _ ⟨y, rfl⟩).trans (hg 1 d y _))
  | 2 => exact (hf₂ d _ hy ⟨y, rfl⟩).trans (hg 2 d y _)

variable {p : X ⟶ S}

/-- **A colimit cone extends to every cone on its diagram** over given images. -/
theorem IsColimitOver.exists_interval {F : nerve (Join K (Fin 1)) ⟶ X} (hF : IsColimitOver p F)
    (F' : nerve (Join K (Fin 1)) ⟶ X)
    (h : nerveMap (Join.inclLeft K (Fin 1)) ≫ F = nerveMap (Join.inclLeft K (Fin 1)) ≫ F')
    (w : nerve (Join K (Fin 2)) ⟶ S) (h₀ : endCone 0 ≫ w = F ≫ p)
    (h₁ : endCone 1 ≫ w = F' ≫ p) :
    ∃ G : nerve (Join K (Fin 2)) ⟶ X, endCone 0 ≫ G = F ∧ endCone 1 ≫ G = F' ∧ G ≫ p = w := by
  obtain ⟨f, hf⟩ := exists_rim_one F F' h
  have hfp : f ≫ p = (rim K 1).ι ≫ w := rim_one_ext fun j d y hy ↦
    (congrArg (p.app d) (hf j d y hy)).trans (by
      match j with
      | 0 => exact (congrArg (fun φ ↦ φ.app d y) h₀).symm
      | 1 => exact (congrArg (fun φ ↦ φ.app d y) h₁).symm)
  have hmem := fun d y ↦ endCone_mem_rim (K := K) (0 : Fin 2) (d := d) y
  obtain ⟨G, hG, hGp⟩ := hF 0 f w hfp (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    (congrArg (f.app d) (Subtype.ext (congrArg (fun φ ↦ φ.app d y)
      (nerveMap_inclZero_eq_endCone (K := K))) : (toRim 0).app d y = ⟨_, hmem d y⟩)).trans
      (hf 0 d y (hmem d y)))
  have hGj : ∀ j : Fin 2, endCone j ≫ G = ![F, F'] j := fun j ↦ SSet.hom_ext fun d ↦
    ConcreteCategory.hom_ext _ _ fun y ↦
      (congrArg (fun ψ ↦ ψ.app d ⟨_, endCone_mem_rim j y⟩) hG).trans (hf j d y _)
  exact ⟨G, hGj 0, hGj 1, hGp⟩

/-- **A colimit cone extends three faces** that agree at the vertices. -/
theorem IsColimitOver.exists_triangle_faces {F : nerve (Join K (Fin 1)) ⟶ X}
    (hF : IsColimitOver p F) (Q : Fin 3 → (nerve (Join K (Fin 2)) ⟶ X))
    (h : ∀ (i i' : Fin 3) (j j' : Fin 2), i ≠ i' → i.succAbove j = i'.succAbove j' →
      endCone j ≫ Q i = endCone j' ≫ Q i')
    (h₀ : endCone 0 ≫ Q 2 = F) (w : nerve (Join K (Fin 3)) ⟶ S)
    (hw : ∀ i, faceJoin i ≫ w = Q i ≫ p) :
    ∃ G : nerve (Join K (Fin 3)) ⟶ X, (∀ i, faceJoin i ≫ G = Q i) ∧ G ≫ p = w := by
  obtain ⟨f, hf⟩ := exists_rim_two Q h
  have hfp : f ≫ p = (rim K 2).ι ≫ w := rim_two_ext fun i d y hy ↦
    (congrArg (p.app d) (hf i d y hy)).trans (congrArg (fun φ ↦ φ.app d y) (hw i)).symm
  have hzero : nerveMap (inclZero K 2) = endCone (K := K) 0 ≫ faceJoin 2 := by
    refine Eq.trans ?_ (mapVertices_comp _ _).symm
    refine congrArg nerveMap (CategoryTheory.Functor.hext (fun z ↦ ?_) fun a b g ↦ ?_)
    · rcases z with a | b <;> rfl
    · cases g <;> rfl
  obtain ⟨G, hG, hGp⟩ := hF 1 f w hfp (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    (congrArg (f.app d) (Subtype.ext (congrArg (fun φ ↦ φ.app d y) hzero) :
      (toRim 1).app d y = ⟨_, faceJoin_mem_rim 2 ((endCone 0).app d y)⟩)).trans
      ((hf 2 d _ _).trans (congrArg (fun φ ↦ φ.app d y) h₀)))
  exact ⟨G, fun i ↦ SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    (congrArg (fun ψ ↦ ψ.app d ⟨_, faceJoin_mem_rim i y⟩) hG).trans (hf i d y _), hGp⟩

/-- **Two maps with one cone at the vertex `0` and a triangle on their edges give a map between
their other cones.** -/
theorem exists_interval_of_triangle [Quasicategory X] (P₂ P₁ : nerve (Join K (Fin 2)) ⟶ X)
    (σ : Δ[2] ⟶ X) (h₀ : endCone 0 ≫ P₂ = endCone 0 ≫ P₁)
    (h₂ : rightSimplex K 1 ≫ P₂ = stdSimplex.δ 2 ≫ σ)
    (h₁ : rightSimplex K 1 ≫ P₁ = stdSimplex.δ 1 ≫ σ) :
    ∃ P₀ : nerve (Join K (Fin 2)) ⟶ X, endCone 0 ≫ P₀ = endCone 1 ≫ P₂ ∧
      endCone 1 ≫ P₀ = endCone 1 ≫ P₁ ∧ rightSimplex K 1 ≫ P₀ = stdSimplex.δ 0 ≫ σ := by
  obtain ⟨G, hG₂, hG₁, hσ⟩ := exists_join_horn P₂ P₁ σ
    (by rw [nerveMap_inclZero_eq_endCone]; exact h₀) h₂ h₁
  have swap : ∀ (i i' : Fin 3) (j j' : Fin 2), i.succAbove j = i'.succAbove j' →
      endCone (K := K) j ≫ faceJoin i = endCone j' ≫ faceJoin i' := fun i i' j j' hj ↦ by
    refine (mapVertices_comp _ _).trans (Eq.trans ?_ (mapVertices_comp _ _).symm)
    exact congrArg (fun f ↦ nerveMap (mapVertices K f)) (OrderHom.ext _ _ (funext fun _ ↦ hj))
  refine ⟨faceJoin 0 ≫ G, ?_, ?_, ?_⟩
  · rw [← Category.assoc, swap 0 2 0 1 (by decide), Category.assoc, hG₂]
  · rw [← Category.assoc, swap 0 1 1 1 (by decide), Category.assoc, hG₁]
  · rw [← hσ, ← Category.assoc, ← Category.assoc, ← map_rightSimplex_comp]
    rfl

end InfinityCat.NerveCone
