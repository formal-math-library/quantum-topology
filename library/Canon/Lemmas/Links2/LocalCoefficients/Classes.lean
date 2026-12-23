import Canon.Lemmas.Links2.Algebra.HomologyClass
import Canon.Lemmas.Links2.LocalCoefficients.Relative
import Canon.Published2.LocalCoefficients.RelativeCohomology

/-!
# Classes of relative cycles and cocycles with local coefficients

Every relative homology class of a pair is the class of a relative cycle, a chain whose boundary
lies in the subspace, and every relative cohomology class is the class of a relative cocycle.

## Main definitions

* `Published2.LocalCoefficients.relativeCycles L A n` and `relativeCycleClass L A n`.
* `Published2.LocalCoefficients.relativeCocycles L A n` and `relativeCocycleClass L A n`.
-/

universe u v w

open CategoryTheory Published2.Algebra

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  (A : Set X)

/-- The relative cycles of a pair: the chains whose boundary is a chain of the subspace. In degree
zero every chain is one. -/
def relativeCycles : (n : ℕ) → Submodule R (Chain L n)
  | 0 => ⊤
  | n + 1 => (chainsIn L A n).comap (boundary L n)

private theorem mem_relativeCycles_iff {n : ℕ} (c : Chain L n) : c ∈ relativeCycles L A n ↔
    (relativeChainComplex L A).d n ((ComplexShape.down ℕ).next n)
      (Submodule.Quotient.mk (p := chainsIn L A n) c) = 0 := by
  cases n with
  | zero =>
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    exact iff_of_true trivial rfl
  | succ n =>
    rw [show (ComplexShape.down ℕ).next (n + 1) = n by simp, relativeChainComplex_d_mk]
    exact (Submodule.Quotient.mk_eq_zero (chainsIn L A n)).symm

/-- The class of a relative cycle. -/
def relativeCycleClass (n : ℕ) : relativeCycles L A n →ₗ[R] relativeHomology L A n :=
  cycleClass (relativeChainComplex L A) (i := n) rfl ∘ₗ
    ((chainsIn L A n).mkQ ∘ₗ (relativeCycles L A n).subtype).codRestrict _
      fun c => (mem_relativeCycles_iff L A c.1).1 c.2

/-- Every relative homology class is the class of a relative cycle. -/
theorem surjective_relativeCycleClass (n : ℕ) : Function.Surjective (relativeCycleClass L A n) := by
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := surjective_cycleClass (relativeChainComplex L A) (i := n) rfl y
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (chainsIn L A n) x
  exact ⟨⟨c, (mem_relativeCycles_iff L A c).2 hx⟩, rfl⟩

/-- The class of a relative cycle is zero exactly if it is a boundary up to a chain of the
subspace. -/
theorem relativeCycleClass_eq_zero_iff {n : ℕ} (c : relativeCycles L A n) :
    relativeCycleClass L A n c = 0 ↔ ∃ d, boundary L n d - c ∈ chainsIn L A n := by
  refine (cycleClass_eq_zero_iff (relativeChainComplex L A) (k := n + 1) (by simp) rfl _).trans ?_
  refine (Submodule.Quotient.mk_surjective (chainsIn L A (n + 1))).exists.trans
    (exists_congr fun d => ?_)
  exact (Eq.congr_left (relativeChainComplex_d_mk d)).trans (Submodule.Quotient.eq _)

variable {A} in
/-- The differential carries a relative cochain to its coboundary. -/
theorem relativeCochainComplex_d_apply {n : ℕ} (c : relativeCochains L A n) :
    (relativeCochainComplex L A).d n (n + 1) c =
      (⟨coboundary L n c, coboundary_mem_relativeCochains c.2⟩ : relativeCochains L A (n + 1)) := by
  have h : (relativeCochainComplex L A).d n (n + 1) =
      ModuleCat.ofHom ((coboundary L n).restrict fun _ => coboundary_mem_relativeCochains) :=
    CochainComplex.of_d (fun n => ModuleCat.of R (relativeCochains L A n))
      (fun n => ModuleCat.ofHom
        ((coboundary L n).restrict fun _ => coboundary_mem_relativeCochains)) n
  exact ConcreteCategory.congr_hom h c

/-- The relative cocycles of a pair: the relative cochains whose coboundary is zero. -/
def relativeCocycles (n : ℕ) : Submodule R (Cochain L n) :=
  relativeCochains L A n ⊓ LinearMap.ker (coboundary L n)

/-- The class of a relative cocycle. -/
def relativeCocycleClass (n : ℕ) : relativeCocycles L A n →ₗ[R] relativeCohomology L A n :=
  cycleClass (relativeCochainComplex L A) (i := n) (j := n + 1) (by simp) ∘ₗ
    (Submodule.inclusion inf_le_left).codRestrict _
      fun c => (relativeCochainComplex_d_apply L _).trans (Subtype.ext c.2.2)

/-- Every relative cohomology class is the class of a relative cocycle. -/
theorem surjective_relativeCocycleClass (n : ℕ) :
    Function.Surjective (relativeCocycleClass L A n) := by
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ :=
    surjective_cycleClass (relativeCochainComplex L A) (i := n) (j := n + 1) (by simp) y
  exact ⟨⟨x.1, x.2, congrArg Subtype.val ((relativeCochainComplex_d_apply L x).symm.trans hx)⟩, rfl⟩

/-- In degree zero the class of a relative cocycle is zero only if the cocycle is. -/
theorem relativeCocycleClass_zero_eq_zero_iff (c : relativeCocycles L A 0) :
    relativeCocycleClass L A 0 c = 0 ↔ c.1 = 0 := by
  refine (cycleClass_eq_zero_iff (relativeCochainComplex L A) (k := 0) (by simp) (by simp) _).trans ?_
  rw [HomologicalComplex.shape _ _ _ (by simp)]
  refine ⟨fun ⟨_, h⟩ => congrArg Subtype.val h.symm, fun h => ⟨0, Subtype.ext h.symm⟩⟩

/-- In positive degrees the class of a relative cocycle is zero exactly if it is the coboundary of a
relative cochain. -/
theorem relativeCocycleClass_succ_eq_zero_iff {n : ℕ} (c : relativeCocycles L A (n + 1)) :
    relativeCocycleClass L A (n + 1) c = 0 ↔ ∃ e ∈ relativeCochains L A n, coboundary L n e = c := by
  refine (cycleClass_eq_zero_iff (relativeCochainComplex L A) (k := n) (by simp) (by simp) _).trans ?_
  refine ⟨fun ⟨e, h⟩ => ⟨e.1, e.2, ?_⟩, fun ⟨e, he, h⟩ => ⟨(⟨e, he⟩ : relativeCochains L A n), ?_⟩⟩
  · exact congrArg Subtype.val ((relativeCochainComplex_d_apply L e).symm.trans h)
  · exact (relativeCochainComplex_d_apply L _).trans (Subtype.ext h)

end Published2.LocalCoefficients
