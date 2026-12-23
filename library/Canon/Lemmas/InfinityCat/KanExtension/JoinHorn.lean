import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdge
import Canon.Lemmas.InfinityCat.KanExtension.JoinChains
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Completing two cones with a common part and a triangle

Two maps on the nerve of `K ⋆ [1]` with the same cone at the vertex `0` and a triangle on their
two edges come from one map on the nerve of `K ⋆ [2]`: the chains on two vertices with `0` and the
chains of vertices are closed under inserting the vertex `0` after the objects of `K`, so their
inclusion is inner anodyne (compare Lurie, *Higher topos theory*, Proposition 2.1.2.1).

## Main results

* `InfinityCat.NerveCone.exists_join_horn`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.Reflective

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{v} K]

/-- The image of a map of vertices consists of the chains with vertices in its image. -/
theorem mem_range_mapVertices_iff {M N d : ℕ} (f : Fin (M + 1) ↪o Fin (N + 1))
    (x : ComposableArrows (Join K (Fin (N + 1))) d) :
    (x : (nerve (Join K (Fin (N + 1)))) _⦋d⦌) ∈
        (Subcomplex.range (nerveMap (mapVertices K f.toOrderHom))).obj (op ⦋d⦌) ↔
      ∀ i l, x.obj i = .right l → l ∈ Set.range f := by
  refine ⟨?_, fun h ↦ exists_comp_mapVertices_eq f x h⟩
  rintro ⟨y, rfl⟩ i l hl
  rcases hy : (y : ComposableArrows (Join K (Fin (M + 1))) d).obj i with k | j
  · exact absurd ((congrArg (mapVertices K f.toOrderHom).obj hy).symm.trans hl) nofun
  · exact ⟨j, Join.right.inj ((congrArg (mapVertices K f.toOrderHom).obj hy).symm.trans hl)⟩

/-- A chain of vertices is a simplex of the simplex of vertices. -/
theorem exists_rightSimplex_eq {N d : ℕ} (x : ComposableArrows (Join K (Fin (N + 1))) d)
    (h : ∀ i, ∃ l, x.obj i = .right l) :
    ∃ s, (rightSimplex K N).app (op ⦋d⦌) s = x := by
  choose l hl using h
  obtain ⟨y, rfl⟩ := exists_comp_eq (Join.inclRight K (Fin (N + 1))) x fun i ↦
    ⟨l i, (hl i).symm⟩
  exact ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨y.obj, fun _ _ h ↦
    leOfHom (y.map (homOfLE h))⟩), CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
      heq_of_eq (ULift.down_injective (Subsingleton.elim _ _))⟩

/-- The simplices of vertices are injective on simplices. -/
theorem rightSimplex_injective (N : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((rightSimplex K N).app d) :=
  fun _ _ h ↦ stdSimplex.ext _ _ fun i ↦ Join.right.inj (Functor.congr_obj h i)

/-- The two vertices `0` and `1`, or `0` and `2`, of a triangle. -/
private theorem eq_zero_of_mem_range {l : Fin 3}
    (h₁ : l ∈ Set.range (Fin.succAboveOrderEmb (2 : Fin 3)))
    (h₂ : l ∈ Set.range (Fin.succAboveOrderEmb (1 : Fin 3))) : l = 0 := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hb (by decide)

variable {X : SSet.{max u v}}

/-- **Two cones with a common part and a triangle on their edges are faces of one map.** -/
theorem exists_join_horn [Quasicategory X] (P₂ P₁ : nerve (Join K (Fin 2)) ⟶ X) (σ : Δ[2] ⟶ X)
    (h₀ : nerveMap (inclZero K 1) ≫ P₂ = nerveMap (inclZero K 1) ≫ P₁)
    (h₂ : rightSimplex K 1 ≫ P₂ = stdSimplex.δ 2 ≫ σ)
    (h₁ : rightSimplex K 1 ≫ P₁ = stdSimplex.δ 1 ≫ σ) :
    ∃ G : nerve (Join K (Fin 3)) ⟶ X,
      nerveMap (mapVertices K (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom) ≫ G = P₂ ∧
        nerveMap (mapVertices K (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom) ≫ G = P₁ ∧
          rightSimplex K 2 ≫ G = σ := by
  let e : Fin 3 → Fin (1 + 1) ↪o Fin (2 + 1) := fun i ↦ Fin.succAboveOrderEmb i
  let φ : Fin 3 → (nerve (Join K (Fin 2)) ⟶ nerve (Join K (Fin 3))) := fun i ↦
    nerveMap (mapVertices K (e i).toOrderHom)
  let ρ := rightSimplex K 2
  have hφ : ∀ i d, Function.Injective ((φ i).app d) := fun i ↦
    nerveMap_mapVertices_injective (e i)
  -- agreement with the triangle
  have hagree : ∀ (i : Fin 3) (P : nerve (Join K (Fin 2)) ⟶ X),
      rightSimplex K 1 ≫ P = stdSimplex.δ i ≫ σ → ∀ (d : ℕ) x s,
        (φ i).app (op ⦋d⦌) x = ρ.app _ s → P.app _ x = σ.app _ s := by
    intro i P hP d x s h
    obtain ⟨t, rfl⟩ := exists_rightSimplex_eq (x : ComposableArrows _ d) fun j ↦ by
      have e := Functor.congr_obj h j
      rcases hj : (x : ComposableArrows (Join K (Fin 2)) d).obj j with k | l
      · exact absurd ((congrArg (mapVertices K _).obj hj).symm.trans e) nofun
      · exact ⟨l, rfl⟩
    have hs : (stdSimplex.δ.{max u v} i).app _ t = s := rightSimplex_injective 2 _
      ((congrArg (fun ξ : (Δ[1] : SSet.{max u v}) ⟶ _ ↦ ξ.app _ t)
        (map_rightSimplex_comp (K := K) (e i).toOrderHom)).trans h)
    rw [← hs]
    exact congrArg (fun ξ : (Δ[1] : SSet.{max u v}) ⟶ X ↦ ξ.app _ t) hP
  -- the triangle and the second cone
  let A₀ := Subcomplex.range ρ
  have : Mono ρ :=
    have := fun d ↦ (mono_iff_injective _).2 (rightSimplex_injective (K := K) 2 d)
    NatTrans.mono_of_mono_app _
  obtain ⟨F, hF₀, hF₁, -⟩ := exists_glue_family A₀ (fun _ : PUnit.{1} ↦ φ 1)
    (inv (Subcomplex.toRange ρ) ≫ σ) (fun _ ↦ P₁) (Limits.terminal.from X)
    (Limits.terminal.from _) (Limits.terminal.hom_ext _ _) (fun _ ↦ Limits.terminal.hom_ext _ _)
    (fun _ ⟨⟨d⟩⟩ x ⟨s, hs⟩ ↦ (hagree 1 P₁ h₁ d x s hs.symm).trans
      ((congrArg (fun ξ ↦ ξ.app _ s) (IsIso.hom_inv_id_assoc (Subcomplex.toRange ρ) σ)).symm.trans
        (congrArg ((inv (Subcomplex.toRange ρ) ≫ σ).app _) (Subtype.ext hs))))
    (fun _ _ d x x' _ h ↦ by rw [hφ 1 d h])
  let A : (nerve (Join K (Fin 3))).Subcomplex :=
    A₀ ⊔ ⨆ _ : PUnit.{1}, Subcomplex.range (φ 1)
  have hA : ∀ {d : ℕ} (x : ComposableArrows (Join K (Fin 3)) d),
      (x : (nerve (Join K (Fin 3))) _⦋d⦌) ∈ A.obj (op ⦋d⦌) ↔
        (∀ i, ∃ l, x.obj i = .right l) ∨ ∀ i l, x.obj i = .right l → l ∈ Set.range (e 1) := by
    intro d x
    rw [← mem_range_mapVertices_iff]
    simp only [A, iSup_const]
    refine or_congr ⟨?_, fun h ↦ exists_rightSimplex_eq x h⟩ Iff.rfl
    rintro ⟨s, rfl⟩ i
    exact ⟨_, rfl⟩
  have hR : IsReflectClosed (hasReflections_isVertex K 2) (A ⊔ Subcomplex.range (φ 2)) ⊤ :=
    { le := le_top
      mem_of_forall := fun x _ h ↦ Or.inl ((hA x).2 (Or.inl fun i ↦ by
        rcases hi : x.obj i with k | l
        · exact (hi ▸ h i : isVertex K 2 (.left k)).elim
        · exact ⟨l, rfl⟩))
      mem_of_last := fun {d} x _ hl ↦ Or.inr ((mem_range_mapVertices_iff (e 2) x).2 fun i l hi ↦ by
        have m := x.map (homOfLE (Fin.le_last i))
        rcases hd : x.obj (Fin.last d) with k | l'
        · rw [hi, hd] at m
          exact (Join.false_of_right_to_left m).elim
        · exact absurd (hd ▸ trivial) hl)
      mem_ambient_of_face := fun _ _ _ _ ↦ trivial
      mem_of_face := fun {d} y b ⟨hl, hb⟩ hf ↦ by
        have hy : y.obj b.succ = .right 0 := (congrArg Comma.right hb).trans
          (eq_zero_of_isReflection hl.1
            ((hasReflections_isVertex K 2).isReflection _ hl.1))
        have key : ∀ i : Fin 3, i ≠ 0 →
            (∀ j l, y.obj (b.succ.succAbove j) = .right l → l ∈ Set.range (e i)) →
              ∀ j l, y.obj j = .right l → l ∈ Set.range (e i) := by
          intro i hi h j l hjl
          rcases Fin.eq_self_or_eq_succAbove b.succ j with rfl | ⟨j, rfl⟩
          · exact ⟨0, (Fin.succAbove_ne_zero_zero hi).trans (Join.right.inj (hy.symm.trans hjl))⟩
          · exact h j l hjl
        rcases hf with hf | hf
        · rcases (hA _).1 hf with hf | hf
          · obtain ⟨l, hl'⟩ := hf b
            change y.obj (b.succ.succAbove b) = _ at hl'
            rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ] at hl'
            exact absurd (hl' ▸ trivial) hl.1
          · exact Or.inl ((hA y).2 (Or.inr (key 1 (by decide) hf)))
        · exact Or.inr ((mem_range_mapVertices_iff (e 2) y).2
            (key 2 (by decide) ((mem_range_mapVertices_iff (e 2) _).1 hf))) }
  obtain ⟨G, -, hGA, hG₂⟩ := exists_lift (T := ⊤) (φ 2) hR (hφ 2) F P₂
    (Limits.terminal.from X) (Limits.terminal.from _) (Limits.terminal.hom_ext _ _)
    (Limits.terminal.hom_ext _ _) fun ⟨⟨d⟩⟩ x hx ↦ by
      have hFeq : ∀ y (hy : y ∈ A.obj (op ⦋d⦌)) y' (hy' : y' ∈ A.obj (op ⦋d⦌)), y = y' →
          F.app (op ⦋d⦌) ⟨y, hy⟩ = F.app (op ⦋d⦌) ⟨y', hy'⟩ := by
        rintro y hy _ hy' rfl
        rfl
      rcases hx with ⟨s, hs⟩ | hx
      · refine (hagree 2 P₂ h₂ d x s hs.symm).trans ?_
        refine ((congrArg (fun ξ ↦ ξ.app _ s)
          (IsIso.hom_inv_id_assoc (Subcomplex.toRange ρ) σ)).symm.trans ?_)
        refine Eq.trans ?_ (hFeq _ (Or.inl ⟨s, rfl⟩) _ _ hs)
        exact (congrArg (fun ξ ↦ ξ.app _ ⟨_, s, rfl⟩) hF₀).symm
      · simp only [iSup_const] at hx
        obtain ⟨x', hx'⟩ := hx
        have hz : ∀ i l, (x : ComposableArrows (Join K (Fin 2)) d).obj i = .right l → l = 0 := by
          intro i l hl
          have h₂' : ((φ 2).app (op ⦋d⦌) x : ComposableArrows _ d).obj i = .right (e 2 l) :=
            congrArg (mapVertices K (e 2).toOrderHom).obj hl
          have := eq_zero_of_mem_range ⟨l, rfl⟩ ((mem_range_mapVertices_iff (e 1)
            ((φ 2).app (op ⦋d⦌) x : ComposableArrows _ d)).1 ⟨x', hx'⟩ i _ h₂')
          exact (e 2).injective (this.trans rfl)
        let z : ComposableArrows (Join K (Fin 1)) d :=
          (x : ComposableArrows (Join K (Fin 2)) d) ⋙ JoinChains.collapse K 1
        have hxz : z ⋙ inclZero K 1 = x := JoinChains.comp_collapse_inclZero _ hz
        have hzφ : (φ 1).app (op ⦋d⦌) ((nerveMap (inclZero K 1)).app (op ⦋d⦌) z) =
            (φ 2).app (op ⦋d⦌) x := by
          conv_rhs => rw [← hxz]
          exact CategoryTheory.Functor.hext (fun i ↦ by
            change (mapVertices K (e 1).toOrderHom).obj ((inclZero K 1).obj (z.obj i)) =
              (mapVertices K (e 2).toOrderHom).obj ((inclZero K 1).obj (z.obj i))
            rcases z.obj i with k | j
            · rfl
            · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
              rfl) fun i j f ↦ by
            change HEq ((mapVertices K (e 1).toOrderHom).map ((inclZero K 1).map (z.map f)))
              ((mapVertices K (e 2).toOrderHom).map ((inclZero K 1).map (z.map f)))
            generalize z.map f = g
            revert g
            generalize z.obj i = a, z.obj j = c
            intro g
            cases g <;> rfl
        have hz' : (φ 1).app (op ⦋d⦌) ((nerveMap (inclZero K 1)).app (op ⦋d⦌) z) ∈ A.obj (op ⦋d⦌) :=
          Or.inr (le_iSup (fun _ : PUnit.{1} ↦ Subcomplex.range (φ 1)) ⟨⟩ _ ⟨_, rfl⟩)
        refine Eq.trans ?_ (hFeq _ hz' _ _ hzφ)
        refine Eq.trans ?_ (congrArg (fun ξ : nerve (Join K (Fin 2)) ⟶ X ↦
          ξ.app (op ⦋d⦌) ((nerveMap (inclZero K 1)).app (op ⦋d⦌) z)) (hF₁ ⟨⟩)).symm
        conv_lhs => rw [← hxz]
        exact congrArg (fun ξ : nerve (Join K (Fin 1)) ⟶ X ↦ ξ.app (op ⦋d⦌) z) h₀
  refine ⟨Subcomplex.lift (𝟙 _) le_top ≫ G, hG₂, ?_, ?_⟩
  · refine Eq.trans ?_ (hF₁ ⟨⟩)
    rw [← hGA]
    rfl
  · refine Eq.trans ?_ (IsIso.hom_inv_id_assoc (Subcomplex.toRange ρ) σ)
    rw [← hF₀, ← hGA]
    rfl

end InfinityCat.NerveCone
