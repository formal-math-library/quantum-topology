import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Gluing maps along a family of cells

Maps given on a simplicial subset `A` and on the sources of a family of maps `φ i` extend to
the union of `A` and the images, if they agree over `A` and the maps `φ i` are jointly
injective outside `A`.

## Main results

* `InfinityCat.exists_glue_family`
-/

universe u w

open CategoryTheory Simplicial SSet Opposite

namespace InfinityCat

variable {N X S : SSet.{u}} {ι : Type w} {B : ι → SSet.{u}}

/-- Maps on a simplicial subset and on a family of cells that agree over the simplicial subset
glue, if the cells are jointly injective outside it. -/
theorem exists_glue_family (A : N.Subcomplex) (φ : ∀ i, B i ⟶ N) (f : (A : SSet.{u}) ⟶ X)
    (g : ∀ i, B i ⟶ X) (p : X ⟶ S) (v : N ⟶ S) (hf : f ≫ p = A.ι ≫ v)
    (hg : ∀ i, g i ≫ p = φ i ≫ v)
    (hagree : ∀ i d (x : (B i).obj d) (hx : (φ i).app d x ∈ A.obj d),
      (g i).app d x = f.app d ⟨_, hx⟩)
    (hinj : ∀ i i' d (x : (B i).obj d) (x' : (B i').obj d), (φ i).app d x ∉ A.obj d →
      (φ i).app d x = (φ i').app d x' →
        (⟨i, x⟩ : Σ i, (B i).obj d) = ⟨i', x'⟩) :
    ∃ F : ((A ⊔ ⨆ i, Subcomplex.range (φ i) : N.Subcomplex) : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE le_sup_left ≫ F = f ∧
        (∀ i, Subcomplex.lift (φ i) ((le_iSup (fun i ↦ Subcomplex.range (φ i)) i).trans
          le_sup_right) ≫ F = g i) ∧
          F ≫ p = (A ⊔ ⨆ i, Subcomplex.range (φ i)).ι ≫ v := by
  classical
  let T : N.Subcomplex := A ⊔ ⨆ i, Subcomplex.range (φ i)
  have hex : ∀ {d} (c : (T : SSet.{u}).obj d), c.1 ∉ A.obj d →
      ∃ q : Σ i, (B i).obj d, (φ q.1).app d q.2 = c.1 := fun {d} c hc ↦ by
    have h := c.2.resolve_left hc
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
    obtain ⟨i, x, hx⟩ := h
    exact ⟨⟨i, x⟩, hx⟩
  let val : ∀ d, (T : SSet.{u}).obj d → X.obj d := fun d c ↦
    if hc : c.1 ∈ A.obj d then f.app d ⟨_, hc⟩ else
      (g (hex c hc).choose.1).app d (hex c hc).choose.2
  have hval : ∀ {d} (c : (T : SSet.{u}).obj d) (i : ι) (x : (B i).obj d),
      (φ i).app d x = c.1 → val d c = (g i).app d x := fun {d} c i x hx ↦ by
    by_cases hc : c.1 ∈ A.obj d
    · simp only [val, dif_pos hc]
      refine Eq.trans ?_ (hagree i d x (hx ▸ hc)).symm
      exact congrArg (f.app d) (Subtype.ext hx.symm)
    · simp only [val, dif_neg hc]
      have h := hinj _ _ d _ x (by rw [(hex c hc).choose_spec]; exact hc)
        ((hex c hc).choose_spec.trans hx.symm)
      exact congrArg (fun q : Σ i, (B i).obj d ↦ (g q.1).app d q.2) h
  have hvalA : ∀ {d} (c : (T : SSet.{u}).obj d) (hc : c.1 ∈ A.obj d),
      val d c = f.app d ⟨_, hc⟩ := fun c hc ↦ dif_pos hc
  let F : (T : SSet.{u}) ⟶ X :=
    { app := fun d ↦ ↾(val d)
      naturality := fun d d' θ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
        change val d' ((T : SSet.{u}).map θ c) = X.map θ (val d c)
        by_cases hc : c.1 ∈ A.obj d
        · rw [hvalA c hc, hvalA ((T : SSet.{u}).map θ c) (A.map θ hc :)]
          exact NatTrans.naturality_apply f θ ⟨_, hc⟩
        · obtain ⟨⟨i, x⟩, hx⟩ := hex c hc
          rw [hval c i x hx, hval _ i ((B i).map θ x)
            ((NatTrans.naturality_apply (φ i) θ x).trans (congrArg (N.map θ) hx))]
          exact NatTrans.naturality_apply (g i) θ x }
  refine ⟨F, ?_, fun i ↦ ?_, ?_⟩
  · ext d c
    exact hvalA _ c.2
  · ext d x
    exact hval _ i x rfl
  · ext d c
    by_cases hc : c.1 ∈ A.obj d
    · exact (congrArg (p.app d) (hvalA c hc)).trans
        (congrArg (fun ψ : (A : SSet.{u}) ⟶ S ↦ ψ.app d ⟨_, hc⟩) hf)
    · obtain ⟨⟨i, x⟩, hx⟩ := hex c hc
      exact (congrArg (p.app d) (hval c i x hx)).trans
        ((congrArg (fun ψ : B i ⟶ S ↦ ψ.app d x) (hg i)).trans (congrArg (v.app d) hx))

end InfinityCat
