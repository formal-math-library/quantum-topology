import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Extending maps that start at a strongly initial vertex

A strongly initial vertex fills the boundaries of simplices starting at it, so it extends maps
along every inclusion whose new simplices start at it: the extension is built one skeleton at a
time.  As a consequence the full simplicial subset spanned by the strongly initial vertices is
empty or a contractible Kan complex (Joyal).

## Main results

* `InfinityCat.IsStronglyInitial.exists_extension`: the extension.
* `InfinityCat.exists_boundary_extension_stronglyInitial`: boundaries of simplices of positive
  dimension extend in the full simplicial subset of the strongly initial vertices.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X : SSet.{u}}

open relativeCellComplexOfMono in
/-- One step of the extension: a map on a skeleton extends over the next one when every
boundary that it induces on a new cell has a filler. -/
theorem exists_skeleton_step {B : SSet.{u}} {A : B.Subcomplex} {d : ℕ}
    (g : (skeletonOfMono A.ι d : SSet.{u}) ⟶ X)
    (hfill : ∀ c : Cell A.ι d, ∃ τ : Δ[d] ⟶ X,
      ∂Δ[d].ι ≫ τ = c.ιSigmaBoundary ≫ t A.ι d ≫ g) :
    ∃ g' : (skeletonOfMono A.ι (d + 1) : SSet.{u}) ⟶ X, r A.ι d ≫ g' = g := by
  choose τ hτ using hfill
  refine ⟨(isPushout A.ι d).desc g (Limits.Sigma.desc τ) (Limits.Sigma.hom_ext _ _ fun c ↦ ?_),
    (isPushout A.ι d).inl_desc _ _ _⟩
  rw [← hτ c, ← Category.assoc, Cell.ι_l, Category.assoc, Limits.Sigma.ι_desc]

open relativeCellComplexOfMono in
/-- A map on a simplicial subset that contains all vertices extends to the whole simplicial set
when it sends the first vertex of every nondegenerate simplex outside the subset to a strongly
initial vertex. -/
theorem IsStronglyInitial.exists_extension {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    {B : SSet.{u}} (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌))
    (f : (A : SSet.{u}) ⟶ X)
    (hf : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj (op ⦋n + 1⦌) →
      f.app _ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩ = x) :
    ∃ F : B ⟶ X, A.ι ≫ F = f := by
  classical
  have hle : ∀ d, A ≤ skeletonOfMono A.ι d := fun d m b hb ↦
    (skeletonOfMono A.ι).monotone (Nat.zero_le d) m
      (by
        rw [skeletonOfMono_zero]
        exact ⟨⟨b, hb⟩, rfl⟩)
  have step : ∀ (d : ℕ) (g : (skeletonOfMono A.ι d : SSet.{u}) ⟶ X),
      Subcomplex.homOfLE (hle d) ≫ g = f →
        ∃ g' : (skeletonOfMono A.ι (d + 1) : SSet.{u}) ⟶ X, r A.ι d ≫ g' = g := by
    intro d g hg
    refine exists_skeleton_step g fun c ↦ ?_
    obtain _ | n := d
    · exact absurd ⟨⟨c.simplex, hA _⟩, rfl⟩ c.notMem
    · refine hx n _ ?_
      have hc : c.simplex ∉ A.obj (op ⦋n + 1⦌) := fun h ↦ c.notMem ⟨⟨c.simplex, h⟩, rfl⟩
      have hv : (c.ιSigmaBoundary ≫ t A.ι (n + 1)).app _ (boundaryVertex n 0) =
          (Subcomplex.homOfLE (hle (n + 1))).app _
            ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op c.simplex, hA _⟩ := by
        apply Subtype.ext
        have h := congrArg (fun φ : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ B ↦
          φ.app (op ⦋0⦌) (boundaryVertex n 0)) c.ι_t_ι_eq_ι_l_b_ι
        refine h.trans ?_
        rw [Cell.ι_b_ι]
        rfl
      calc (c.ιSigmaBoundary ≫ t A.ι (n + 1) ≫ g).app _ (boundaryVertex n 0)
          = g.app _ ((c.ιSigmaBoundary ≫ t A.ι (n + 1)).app _ (boundaryVertex n 0)) := rfl
        _ = (Subcomplex.homOfLE (hle (n + 1)) ≫ g).app _
              ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op c.simplex, hA _⟩ := by
            rw [hv]; rfl
        _ = x := by rw [hg]; exact hf n c.simplex c.nonDegenerate hc
  have hzero : ∃ g : (skeletonOfMono A.ι 0 : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE (hle 0) ≫ g = f := by
    refine ⟨Subcomplex.homOfLE (show skeletonOfMono A.ι 0 ≤ A by
      rw [skeletonOfMono_zero]
      rintro m _ ⟨a, rfl⟩
      exact a.2) ≫ f, ?_⟩
    rfl
  let G : ∀ d, {g : (skeletonOfMono A.ι d : SSet.{u}) ⟶ X //
      Subcomplex.homOfLE (hle d) ≫ g = f} :=
    Nat.rec ⟨hzero.choose, hzero.choose_spec⟩ fun d g ↦ ⟨(step d g.1 g.2).choose, by
      have h := congrArg (Subcomplex.homOfLE (hle d) ≫ ·) (step d g.1 g.2).choose_spec
      exact h.trans g.2⟩
  have hsucc : ∀ d, r A.ι d ≫ (G (d + 1)).1 = (G d).1 := fun d ↦
    (step d (G d).1 (G d).2).choose_spec
  have hmono : ∀ (d e : ℕ) (h : d ≤ e),
      Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone h) ≫ (G e).1 = (G d).1 := by
    intro d e h
    induction e, h using Nat.le_induction with
    | base => rfl
    | succ e h ih =>
      rw [← ih, ← hsucc e]
      rfl
  have hmem : ∀ (m : SimplexCategoryᵒᵖ) (b : B.obj m),
      b ∈ (skeletonOfMono A.ι (m.unop.len + 1)).obj m := fun m b ↦ by
    obtain ⟨⟨k⟩⟩ := m
    exact (skeletonOfMono_obj_eq_top A.ι (Nat.lt_succ_self k)).symm ▸ Set.mem_univ b
  have key : ∀ (m : SimplexCategoryᵒᵖ) (d : ℕ) (b : B.obj m)
      (hb : b ∈ (skeletonOfMono A.ι d).obj m),
      (G (m.unop.len + 1)).1.app m ⟨b, hmem m b⟩ = (G d).1.app m ⟨b, hb⟩ := by
    intro m d b hb
    rcases le_total d (m.unop.len + 1) with h | h
    · exact congrArg (fun φ ↦ φ.app m ⟨b, hb⟩) (hmono _ _ h)
    · exact (congrArg (fun φ ↦ φ.app m ⟨b, hmem m b⟩) (hmono _ _ h)).symm
  refine ⟨{ app := fun m ↦ ↾fun b ↦ (G (m.unop.len + 1)).1.app m ⟨b, hmem m b⟩
            naturality := fun m m' θ ↦ ?_ }, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    change (G (m'.unop.len + 1)).1.app m' ⟨B.map θ b, hmem m' _⟩ =
      X.map θ ((G (m.unop.len + 1)).1.app m ⟨b, hmem m b⟩)
    rw [key m' (m.unop.len + 1) _ ((skeletonOfMono A.ι _).map θ (hmem m b))]
    exact NatTrans.naturality_apply (G (m.unop.len + 1)).1 θ
      (⟨b, hmem m b⟩ : (skeletonOfMono A.ι (m.unop.len + 1) : SSet.{u}).obj m)
  · ext m a
    exact congrArg (fun φ ↦ φ.app m a) (G (m.unop.len + 1)).2

/-- In the full simplicial subset spanned by the strongly initial vertices, every boundary of a
simplex of positive dimension extends: all vertices of an extension are vertices of the
boundary. -/
theorem exists_boundary_extension_stronglyInitial (X : SSet.{u}) (n : ℕ)
    (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ (fullSubcomplex X {y | IsStronglyInitial y} : SSet.{u})) :
    ∃ τ : Δ[n + 1] ⟶ (fullSubcomplex X {y | IsStronglyInitial y} : SSet.{u}),
      ∂Δ[n + 1].ι ≫ τ = σ := by
  have hv : ∀ b : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌,
      IsStronglyInitial ((σ ≫ Subcomplex.ι _).app _ b) := fun b ↦
    (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ b).2
  obtain ⟨τ, hτ⟩ := hv (boundaryVertex n 0) n (σ ≫ Subcomplex.ι _) rfl
  refine ⟨Subcomplex.lift τ (range_le_fullSubcomplex τ fun b ↦ ?_), ?_⟩
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    have h := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ X ↦
      φ.app (op ⦋0⦌) (boundaryVertex n i)) hτ
    exact h ▸ hv (boundaryVertex n i)
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hτ]

end InfinityCat
