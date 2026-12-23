/-
Filling transports over the boundary of a simplex that agree with a simplex of the nerve.
-/
import Canon.Lemmas.InfinityCat.LeftStraighten.BoundaryFill
import Canon.Lemmas.InfinityCat.LeftStraighten.BoundaryValues

/-!
# Systems over a simplex of the nerve from transports over the boundary

A left family over `S ⊗ ∂Δ[n + 1]` with transports along proper chains that agree with a simplex
`z` of the nerve of left fibrations over `S` extends to a left family over `S ⊗ Δ[n + 1]` with a
system that extends these transports and has the simplex `z`.

## Main results

* `InfinityCat.LeftStraighten.PartialSystem.exists_fill`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open CoherentNerve (Chains)

namespace InfinityCat.LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

namespace out

/-- Both descriptions of the boundary of the chains out of `0` agree. -/
theorem boundary_le_boundaryChains (n : ℕ) :
    out.boundary.{u} (n + 1) ≤ out.boundaryChains n := fun _ I hI =>
  (toCube_mem_boundary_iff I).1 hI

/-- The box lies in the boundary. -/
theorem box_le_boundary (n : ℕ) : out.box.{u} n ≤ out.boundary (n + 1) := fun _ I hI =>
  (toCube_mem_boundary_iff I).2 (hI.imp id fun ⟨c, h₀, _, hc⟩ => ⟨c, h₀, hc⟩)

end out

/-- The part over a boundary contains all vertices. -/
theorem exists_boundary_const (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ) (s : S.obj d) :
    ∃ b, (S ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι).app d b =
      (s, stdSimplex.const (n + 1) i d) := by
  refine ⟨(s, ⟨stdSimplex.const (n + 1) i d, fun h => ?_⟩), rfl⟩
  obtain ⟨v, hv⟩ := exists_ne i
  obtain ⟨l, hl⟩ := h v
  exact hv hl.symm

namespace PartialSystem

variable {e : Family (S ⊗ (∂Δ[n + 1] : SSet.{u}))}
  {z : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 2)))) (SSet.LFib S)}

/-- **Transports over the boundary that agree with a simplex of the nerve** extend to a left
family over the simplex with a system that has this simplex. -/
theorem exists_fill (he : e.IsLeft)
    (p : PartialSystem (S ◁ ∂Δ[n + 1].ι) e fun i => (z.obj ⟨⟨i⟩⟩).obj) (hp : p.Agrees) :
    ∃ (E : Family (S ⊗ Δ[n + 1])) (h : E.pull (S ◁ ∂Δ[n + 1].ι) = e), E.IsLeft ∧
      ∃ τ : System E fun i => (z.obj ⟨⟨i⟩⟩).obj,
        (∀ (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ) (x : (z.obj ⟨⟨i⟩⟩).obj.left.obj d)
          (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d),
          (τ.map i).app d (x, I) = (eqToHom (congrArg Family.total h.symm) ≫
            E.pullMap (S ◁ ∂Δ[n + 1].ι)).app d (p.app i x I hI)) ∧
          System.toNerve (X := fun i => z.obj ⟨⟨i⟩⟩) τ = z := by
  let b : (z.obj ⟨⟨0⟩⟩).obj.left ⊗ (out.boundary (n + 1) : SSet.{u}) ⟶ e.total :=
    (_ ◁ Subcomplex.homOfLE (out.boundary_le_boundaryChains n)) ≫ p.boundaryMap hp
  have hb : b ≫ e.proj ≫ S ◁ ∂Δ[n + 1].ι =
      (z.obj ⟨⟨0⟩⟩).obj.hom ⊗ₘ ((out.boundary (n + 1)).ι ≫ out.maxMap 0) := by
    rw [Category.assoc, p.boundaryMap_proj hp]
    rfl
  have hval : ∀ {d : SimplexCategoryᵒᵖ} (x : (z.obj ⟨⟨0⟩⟩).obj.left.obj d)
      (I : (out.boundary.{u} (n + 1) : SSet.{u}).obj d),
      p.IsBoundaryValue x I.1 (b.app d (x, I)) := fun x I =>
    p.isBoundaryValue_boundaryMap hp x ⟨I.1, out.boundary_le_boundaryChains n _ I.2⟩
  have hbij : ∀ {d : SimplexCategoryᵒᵖ} (t : e.total.obj d),
      t.1.2.1 = stdSimplex.const (n + 1) 0 d →
        ∃! x, ∀ h, b.app d (x, ⟨out.single 0 d, h⟩) = t := fun {d} t ht => by
    obtain ⟨x, hx, huniq⟩ := p.existsUnique 0 t ht
    refine ⟨x, fun h => ((hval x ⟨_, h⟩).1 (out.single_mem_proper 0 d)).trans hx,
      fun x' hx' => huniq x' ?_⟩
    exact ((hval x' ⟨_, (out.toCube_mem_boundary_iff _).2
      (Or.inl (out.single_mem_proper 0 d))⟩).1 (out.single_mem_proper 0 d)).symm.trans (hx' _)
  obtain ⟨E, h, hE, ζ, hζ, hζb⟩ := exists_family_of_boundary e he (z.obj ⟨⟨0⟩⟩).obj.hom b hb hbij
  subst h
  refine ⟨E, rfl, hE, ?_⟩
  have := SSet.mono_whiskerLeft S (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  let pE := p.ofPull exists_boundary_const
  have hζval : ∀ {d : SimplexCategoryᵒᵖ} (x : (z.obj ⟨⟨0⟩⟩).obj.left.obj d)
      (I : (out.boundary.{u} (n + 1) : SSet.{u}).obj d),
      ζ.app d (x, I.1) = (E.pullMap (S ◁ ∂Δ[n + 1].ι)).app d (b.app d (x, I)) := fun {d} x I =>
    congrArg (fun φ : (z.obj ⟨⟨0⟩⟩).obj.left ⊗ (out.boundary (n + 1) : SSet.{u}) ⟶ E.total =>
      φ.app d (x, I)) hζb
  have hL : (z.obj ⟨⟨0⟩⟩).obj.left ◁ (out.box n).ι ≫ ζ = pE.boxMap := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, I, hI⟩ => ?_)
    refine IsBoxValue.unique pE ?_ (pE.isBoxValue_boxMap x ⟨I, hI⟩)
    have hI' := out.box_le_boundary n _ hI
    have hζI := hζval x ⟨I, hI'⟩
    obtain hI | ⟨c, h₀, h₁, hc⟩ := hI
    · exact Or.inl ⟨hI, hζI.trans (congrArg _ ((hval x ⟨I, hI'⟩).1 hI))⟩
    · have hbelow := out.below_mem_proper_of_ne_last (Fin.zero_le c) h₁ I
      have heq := out.ofPath_toPath (Fin.zero_le c) I
      refine Or.inr ⟨c, h₀, hbelow, pathValue z ((out.toPath 0 c (Fin.zero_le c)).app d I) x,
        hc, congrArg ((E.pullMap _).app d) ?_,
        hζI.trans (congrArg _ ((hval x ⟨I, hI'⟩).2 c h₀ hc))⟩
      exact (hp ⟨0⟩ ⟨c⟩ d _ x (heq.symm ▸ hbelow)).trans (p.app_congr x heq _ _)
  refine ⟨pE.extend ζ hζ hL, fun i d x I hI => ?_, ?_⟩
  · exact pE.extend_map_app ζ hζ hL i x I hI
  refine System.toNerve_eq z _ fun a c d s x => ?_
  refine (pE.extend ζ hζ hL).point_eq _ _ _ ?_
  refine (pE.extend_map_app ζ hζ hL c.down (pathValue z s x) _
    (out.single_mem_proper c.down d)).trans ?_
  by_cases hs : (out.ofPath a c).app d s ∈ (out.proper a.down).obj d
  · rw [pE.extend_map_app ζ hζ hL a.down x _ hs]
    exact congrArg ((E.pullMap _).app d) (hp a c d s x hs)
  · obtain ⟨a⟩ := a
    obtain ⟨c⟩ := c
    obtain rfl : a = 0 := by_contra fun ha => hs (out.mem_proper_of_ne_zero ha _)
    have huniv : out.mem ((out.ofPath (ULift.up 0) (ULift.up c)).app d s) (Fin.last _) =
        Finset.univ := not_not.1 hs
    obtain rfl : c = Fin.last (n + 1) := le_antisymm (Fin.le_last c)
      ((out.le_maxHom _ (huniv ▸ Finset.mem_univ (Fin.last (n + 1)))).trans_eq
        (out.maxHom_ofPath s _))
    let I := (out.ofPath (ULift.up 0) (ULift.up (Fin.last (n + 1)))).app d s
    have hc : ∀ j, Fin.last (n + 1) ∈ out.mem I j := fun j =>
      (out.mem_ofPath s j).2 (s.obj j).right
    have h₀ : Fin.last (n + 1) ≠ 0 := (Fin.succ_ne_zero (Fin.last n))
    have hI : I ∈ (out.boundary.{u} (n + 1)).obj d :=
      (out.toCube_mem_boundary_iff I).2 (Or.inr ⟨_, h₀, hc⟩)
    have hpath : (out.toPath 0 (Fin.last (n + 1)) (Fin.zero_le _)).app d I = s :=
      out.ofPath_injective ((out.ofPath_toPath _ I).trans (out.below_last I hc))
    change _ = (pE.extendMap ζ 0).app d (x, I)
    rw [pE.extendMap_zero]
    refine Eq.trans ?_ ((hζval x ⟨I, hI⟩).trans (congrArg _ ((hval x ⟨I, hI⟩).2 _ h₀ hc))).symm
    refine congrArg ((E.pullMap _).app d) ?_
    rw [valueThrough, hpath]
    exact p.app_congr _ (out.above_last I).symm _ _

end PartialSystem

end InfinityCat.LeftStraighten
