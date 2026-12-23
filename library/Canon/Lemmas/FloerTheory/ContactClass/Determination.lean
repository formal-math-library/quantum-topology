/-
The contact class is determined at the vertices with a contact diagram and along the moves.
-/
import Canon.HeegaardFloer.ContactClass
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass

/-!
# Determination and assembly of a contact class

A contact class is fixed at a vertex with a contact diagram, so along every composite of moves out
of one, and it vanishes there unless the structure of the vertex is the one class of the
generator.  Conversely a compatible family that carries the classes of the generators, all of one
structure, placed in the summand of that structure, is a contact class.  That a generator has
only one structure is used through a frame of `Y`, which every closed connected oriented
three-manifold has.

## Main results

* `FloerTheory.ContactClass.component_eq_zero_of_ne`: the other structures of a contact diagram.
* `FloerTheory.ContactClass.eq_of_isMoveComposite`, `FloerTheory.ContactClass.eq_of_supported`:
  determination, locally and for classes supported at contact vertices.
* `FloerTheory.ContactClass.eq_or_eq_neg_of_supported`: the same up to sign over the integers.
* `FloerTheory.ContactClass.isContactClass_of`: assembly from one compatible family.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Polynomial DirectSum

noncomputable section

namespace FloerTheory.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {w : Y}
  {α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {s s₀ : (reversedBased o w).SpinClass}

section ModTwo

variable {c c' : totalModule (reversedBased o w) Flavour.hat}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- At a contact vertex a contact class vanishes when the generator belongs to another structure
than that of the vertex. -/
theorem component_eq_zero_of_ne
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hc : IsContactClass o w α c)
    (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator)
    (hx : IsContactDiagram o α n.diagram x) (hx₀ : x ∈ n.diagram.spinGenerators s₀)
    (hne : s ≠ s₀) : (c s).1 n = 0 :=
  (hc.1 s n x hx).2 fun h =>
    hne (SpinClass.eq_of_mem_spinGenerators he n.diagram h hx₀)

/-- Two contact classes have the same component at every vertex with a contact diagram. -/
theorem eq_at_contactVertex (hc : IsContactClass o w α c) (hc' : IsContactClass o w α c')
    (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator)
    (hx : IsContactDiagram o α n.diagram x) : (c s).1 n = (c' s).1 n := by
  by_cases hs : x ∈ n.diagram.spinGenerators s
  · obtain ⟨_, h⟩ := (hc.1 s n x hx).1 hs
    obtain ⟨_, h'⟩ := (hc'.1 s n x hx).1 hs
    exact h.symm.trans h'
  · exact ((hc.1 s n x hx).2 hs).trans ((hc'.1 s n x hx).2 hs).symm

/-- **Determination along the moves**: two contact classes agree at every vertex that a composite
of moves reaches from a vertex with a contact diagram. -/
theorem eq_of_isMoveComposite (hc : IsContactClass o w α c) (hc' : IsContactClass o w α c')
    {n n' : FloerVertex (reversedBased o w) Flavour.hat s}
    {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : IsMoveComposite n n' m)
    (x : n.diagram.Generator) (hx : IsContactDiagram o α n.diagram x) :
    (c s).1 n' = (c' s).1 n' := by
  rw [← (c s).2 n n' m hm, ← (c' s).2 n n' m hm, eq_at_contactVertex hc hc' n x hx]

/-- **Uniqueness of supported classes**: where the projections of the modules are injective, two
contact classes are equal if each structure in which either is not zero has a contact vertex. -/
theorem eq_of_supported
    (hinj : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s),
      Function.Injective fun g : floerModule Flavour.hat s => g.1 n)
    (hc : IsContactClass o w α c) (hc' : IsContactClass o w α c')
    (hsupp : ∀ s, c s ≠ 0 ∨ c' s ≠ 0 → ∃ (n : FloerVertex (reversedBased o w) Flavour.hat s)
      (x : n.diagram.Generator), IsContactDiagram o α n.diagram x) : c = c' := by
  refine DFinsupp.ext fun s => ?_
  by_contra hne
  obtain ⟨n, x, hx⟩ := hsupp s (by
    by_contra h
    push Not at h
    exact hne (h.1.trans h.2.symm))
  exact hne (hinj s n (eq_at_contactVertex hc hc' n x hx))

open scoped Classical in
/-- **Assembly**: a compatible family of one structure with the class of every contact generator,
all of which are of that structure, gives a contact class in the summand of that structure. -/
theorem isContactClass_of (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (g : floerModule Flavour.hat s₀)
    (hz : (¬ ∃ (n : FloerVertex (reversedBased o w) Flavour.hat s₀) (x : n.diagram.Generator),
      IsContactDiagram o α n.diagram x ∧ x ∈ n.diagram.spinGenerators s₀) → ∀ n, g.1 n = 0)
    (hs : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator),
      IsContactDiagram o α n.diagram x → x ∈ n.diagram.spinGenerators s₀)
    (hg : ∀ (n : FloerVertex (reversedBased o w) Flavour.hat s₀) (x : n.diagram.Generator)
      (hx : IsContactDiagram o α n.diagram x),
      IsGeneratorClass (R := ZMod 2) (G := ↥(n.diagram.spinGenerators s₀))
        (c := fun u v => levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower)
          (range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1)
        ⟨x, hs s₀ n x hx⟩ (g.1 n)) :
    IsContactClass o w α
      (DirectSum.of (fun s => floerModule (X := reversedBased o w) Flavour.hat s) s₀ g) := by
  refine ⟨fun s n x hx => ?_, fun s n hne => ?_⟩
  swap
  · by_cases h : s = s₀
    · subst h
      by_contra hv
      refine hne ?_
      show ((DirectSum.of (fun s => floerModule (X := reversedBased o w) Flavour.hat s) s g) s).1
        n = 0
      rw [DirectSum.of_eq_same]
      exact hz hv n
    · refine absurd ?_ hne
      show ((DirectSum.of (fun s => floerModule (X := reversedBased o w) Flavour.hat s) s₀ g) s).1
        n = 0
      rw [DirectSum.of_eq_of_ne _ _ _ h]
      rfl
  by_cases h : s = s₀
  · subst h
    beta_reduce
    rw [DirectSum.of_eq_same]
    exact ⟨fun _ => hg n x hx, fun h => absurd (hs s n x hx) h⟩
  · beta_reduce
    rw [DirectSum.of_eq_of_ne _ _ _ h]
    exact ⟨fun hxs => absurd (SpinClass.eq_of_mem_spinGenerators he n.diagram hxs
      (hs s n x hx)) h, fun _ => rfl⟩

end ModTwo

section Integral

variable {or : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s), n.diagram.Orientations}
  {Ψ : ∀ s (n n' : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology (or s n') n'.path Flavour.hat (n'.diagram.spinGenerators s)}
  {c c' : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s)}

/-- Two integral contact classes agree up to sign at every vertex with a contact diagram. -/
theorem eq_or_eq_neg_at_contactVertex (h : IsIntegralContactClass o w α or Ψ c)
    (h' : IsIntegralContactClass o w α or Ψ c')
    (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator)
    (hx : IsContactDiagram o α n.diagram x) : c s n = c' s n ∨ c s n = -c' s n := by
  by_cases hs : x ∈ n.diagram.spinGenerators s
  · rcases (h.2.2.1 s n x hx).1 hs with ⟨_, e⟩ | ⟨_, e⟩ <;>
      rcases (h'.2.2.1 s n x hx).1 hs with ⟨_, e'⟩ | ⟨_, e'⟩
    · exact Or.inl (e.symm.trans e')
    · exact Or.inr (e.symm.trans e')
    · exact Or.inr (neg_eq_iff_eq_neg.1 (e.symm.trans e'))
    · exact Or.inl (neg_injective (e.symm.trans e'))
  · exact Or.inl (by rw [(h.2.2.1 s n x hx).2 hs, (h'.2.2.1 s n x hx).2 hs])

/-- **Uniqueness up to sign of supported integral classes**: two integral contact classes agree up
to sign at every vertex of every structure that has a contact vertex or in which both vanish. -/
theorem eq_or_eq_neg_of_supported (h : IsIntegralContactClass o w α or Ψ c)
    (h' : IsIntegralContactClass o w α or Ψ c')
    (hsupp : (∀ n, c s n = 0 ∧ c' s n = 0) ∨
      ∃ (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator),
        IsContactDiagram o α n.diagram x)
    (m : FloerVertex (reversedBased o w) Flavour.hat s) :
    c s m = c' s m ∨ c s m = -c' s m := by
  rcases hsupp with hz | ⟨n, x, hx⟩
  · exact Or.inl ((hz m).1.trans (hz m).2.symm)
  have hn : Ψ s n m (c s n) = Ψ s n m (c' s n) ∨ Ψ s n m (c s n) = -Ψ s n m (c' s n) :=
    (eq_or_eq_neg_at_contactVertex h h' n x hx).imp (congrArg (Ψ s n m))
      fun e => (congrArg (Ψ s n m) e).trans (map_neg _ _)
  have ht : Ψ s n m (c s n) = c s m ∨ Ψ s n m (c s n) = -c s m := h.2.1 s n m
  have ht' : Ψ s n m (c' s n) = c' s m ∨ Ψ s n m (c' s n) = -c' s m := h'.2.1 s n m
  rcases ht with e | e <;> rcases ht' with e' | e' <;>
    rcases hn with en | en <;> rw [e, e'] at en <;> simp_all [neg_eq_iff_eq_neg]

end Integral

end FloerTheory.ContactClass

end
