/-
Framed bordisms parametrised by open model domains.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Patches
import Canon.Lemmas.Links2.Proofs.HigherBordism.Framed

/-!
# Placed patches and framed bordisms

Patches placed in a grid of moving intervals are parametrisations of framed bordisms by open
domains.  At every parameter they give exactly one official framed bordism: its points are those
of the patches, and its framing is the image of the frames of the domains.

## Main result

* `Published2.Links.HigherBordism.existsUnique_framedTuple`.
-/

open Set CategoryTheory Simplicial Canon.Bordism HigherBord CobordismLow

noncomputable section

namespace Published2.Links.HigherBordism

variable {P : Type*} [TopologicalSpace P] [T2Space P] {n m : ℕ} {k : Fin n → ℕ}
  {A : Patches P n m} {D : MovingGrid P k}

/-- **Placed patches are framed bordisms.**  Let patches be placed in a grid of moving intervals,
and let `s` be a parameter.  Exactly one tuple of disjoint framed bordisms without parameters, that
is one vertex of the official space, has the intervals of the grid at `s` and the following member
for every label `β`: its points are those of the patches with this label, and a tangent vector has
the coordinates `c` in the framing when it is the image under the derivative of the patch of the
combination of its frame with the coefficients `c`. -/
theorem existsUnique_framedTuple (hA : A.IsPlaced D) (s : P) :
    ∃! p : FramedTuple n m k 0,
      (∀ r j x, (p.1.1 r).a j x = D.lo r j s ∧ (p.1.1 r).b j x = D.hi r j s) ∧
      ∀ β, p.1.2 β = {z | ∃ i u, A.label i = β ∧ (u, s) ∈ A.dom i ∧
        A.point i (u, s) = (z.1.1.1, z.1.1.2.1) ∧
        z.1.2 = inclLinear n A.coords (A.deriv i (u, s)
          (∑ j, (z.2.2 : EuclideanSpace ℝ (Fin n)) j • A.frame i (u, s) j))} := by
  refine existsUnique_of_exists_of_unique ?_ fun p p' hp hp' => ?_
  · let g : C(Canon.TopologicalSimplex 0, P) := .const _ s
    let o : Canon.TopologicalSimplex 0 := stdSimplex.vertex (S := ℝ) (0 : Fin 1)
    have ho : ∀ x, stdIncl 0 o = x := fun x =>
      (ExtSimplex.eq_vertex_zero _).trans (ExtSimplex.eq_vertex_zero x).symm
    obtain ⟨p, hp⟩ := (toOfDim_bijective n m k).2 ⟨hA.family g, (hA.framing (a := ⦋0⦌) g :)⟩
    have hF : p.toFamily.pull (stdIncl 0) =
        FramedParamFamily.topologicalEquiv.symm ⟨hA.family g, (hA.framing (a := ⦋0⦌) g :)⟩ := by
      rw [← hp]
      exact (Equiv.symm_apply_apply _ _).symm
    have hpart : ∀ β e x, (e, x) ∈ p.forget.toFamily.part β ↔
        ∃ i u, A.label i = β ∧ (u, s) ∈ A.dom i ∧ A.point i (u, s) = e := fun β e x => by
      rw [← ho x]
      exact (Set.ext_iff.1 (congrArg (fun F => F.1.part β) hF) (e, o)).trans
        (A.mem_piece_iff g (fun i => A.label i = β) (e, o))
    have hvec : ∀ {i u e x} (hq : (e, x) ∈ p.toFamily.1.total), (u, s) ∈ A.dom i →
        A.point i (u, s) = e → ∀ j, p.toFamily.vecAt hq j =
          inclLinear n A.coords (A.deriv i (u, s) (A.frame i (u, s) j)) := fun {i u e x} => by
      rw [← ho x]
      intro hq hu he j
      have hq' : (e, o) ∈ (p.toFamily.pull (stdIncl 0)).1.total := by
        rw [show (p.toFamily.pull (stdIncl 0)).1 = p.toFamily.1.pull (stdIncl 0) from rfl,
          ParamFamily.total_pull]
        exact hq
      have h : (p.toFamily.pull (stdIncl 0)).vecAt hq' j =
          inclLinear n A.coords (A.deriv i (u, s) (A.frame i (u, s) j)) := by
        revert hq'
        rw [hF]
        exact fun hq' => hA.vec_framing (a := ⦋0⦌) g ⟨(e, o), hq'⟩ hu he j
      exact h
    refine ⟨p, fun r j x => ?_, fun β => Set.ext fun z => ?_⟩
    · rw [← ho x]
      exact ⟨DFunLike.congr_fun (congrArg (fun F => F.1.grid.lo r j) hF) o,
        DFunLike.congr_fun (congrArg (fun F => F.1.grid.hi r j) hF) o⟩
    · rw [p.mem_graph_iff]
      constructor
      · rintro ⟨hq, hz⟩
        obtain ⟨i, u, hi, hu, he⟩ := (hpart β _ _).1 hq
        refine ⟨i, u, hi, hu, he, hz.trans ?_⟩
        simp only [map_sum, map_smul]
        exact Finset.sum_congr rfl fun j _ => congrArg _ (hvec _ hu he j)
      · rintro ⟨i, u, hi, hu, he, hz⟩
        refine ⟨(hpart β _ _).2 ⟨i, u, hi, hu, he⟩, hz.trans ?_⟩
        simp only [map_sum, map_smul]
        exact Finset.sum_congr rfl fun j _ => congrArg _ (hvec _ hu he j).symm
  · refine Subtype.ext (Prod.ext (funext fun r => IntSimplex.ext ?_ ?_)
      (funext fun β => (hp.2 β).trans (hp'.2 β).symm))
    · exact funext fun j => funext fun x => (hp.1 r j x).1.trans (hp'.1 r j x).1.symm
    · exact funext fun j => funext fun x => (hp.1 r j x).2.trans (hp'.1 r j x).2.symm

end Published2.Links.HigherBordism
