/-
State sums for vector spaces in which everything has degree one.
-/
import Canon.DefectTQFT.HQFT.StateSumTheory
import Canon.Lemmas.DefectTQFT.TuraevViro.UnitModel
import Canon.Lemmas.FurtherTheory.DefectTQFT.ColourSystem
import Canon.Lemmas.Links3.HQFT.LoopedThreeSphere
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# State sums for vector spaces in which everything has degree one

Vector spaces, graded by the integers with everything in degree one, have one simple object.  The
state sum of the 3-sphere is `1` if all edges have trivial holonomy.

* `Published3.NeutralLine.line`: the simple object.
* `Published3.NeutralLine.gradedStateSum_one`: the value of the 3-sphere.
-/

namespace Published3.NeutralLine

open CategoryTheory MonoidalCategory TensorCat DefectTQFT groupCohomology

/-- The simple object of the category of vector spaces, in degree one. -/
noncomputable def line (a : Multiplicative ℤ) (_ : Fin (if a = 1 then 1 else 0)) :
    {Y : VecG ℚ (1 : mulCocycles₃ (Multiplicative (ZMod 1)) ℚˣ) // IsSimpleObject ℚ Y} :=
  UnitModel.unitObject ℚ _

/-- There is one simple object. -/
noncomputable def index : Fin 1 ≃ Σ a : Multiplicative ℤ, Fin (if a = 1 then 1 else 0) :=
  Equiv.ofBijective (fun _ => ⟨1, 0, by simp⟩) ⟨fun _ _ _ => Subsingleton.elim _ _, fun j => by
    obtain ⟨a, i, hi⟩ := j
    obtain rfl : a = 1 := by_contra fun h => by simp [h] at hi
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨0, rfl⟩⟩

theorem eq_index (j : Σ a : Multiplicative ℤ, Fin (if a = 1 then 1 else 0)) : j = index 0 :=
  index.symm.injective (Subsingleton.elim _ _)

/-- The simple object and its degree form a system of representatives. -/
theorem isGradedColours : FurtherTheory.IsGradedColours ℚ
    (fun j : Σ a : Multiplicative ℤ, Fin (if a = 1 then 1 else 0) => line j.1 j.2)
    fun a : Multiplicative ℤ => (Finset.univ : Finset (Fin (if a = 1 then 1 else 0))).map
      ⟨Sigma.mk a, sigma_mk_injective⟩ := by
  refine ⟨VecG.isFiniteSemisimpleSpherical.1, fun Y hY => ⟨index 0, ?_, fun j _ => eq_index j⟩,
    VecG.gradingOfHom (1 : Multiplicative (ZMod 1) →* Multiplicative ℤ), fun a j => ?_⟩
  · obtain ⟨g, ⟨e⟩, -⟩ := VecG.existsUnique_iso_single hY
    obtain rfl := Subsingleton.elim g 1
    obtain ⟨e'⟩ := VecG.nonempty_unit_iso_single (k := ℚ)
      (ω := (1 : mulCocycles₃ (Multiplicative (ZMod 1)) ℚˣ))
    exact ⟨e.trans e'.symm⟩
  · obtain rfl := eq_index j
    have : (1 : Multiplicative ℤ) = a ↔ (VecG.gradingOfHom (k := ℚ)
        (ω := (1 : mulCocycles₃ (Multiplicative (ZMod 1)) ℚˣ))
        (1 : Multiplicative (ZMod 1) →* Multiplicative ℤ)).component a (𝟙_ _) :=
      ⟨fun h _ => h, fun h => h PUnit.unit⟩
    refine Iff.trans ?_ this
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hi⟩ => (congrArg Sigma.fst hi).symm, fun h => ⟨⟨0, by simp [← h]⟩, eq_index _⟩⟩

/-- An object is allowed on an edge if and only if the edge has trivial holonomy. -/
theorem mem_allowed_iff {E : Type*} (α : E → Multiplicative ℤ) (e : E)
    (j : Σ a : Multiplicative ℤ, Fin (if a = 1 then 1 else 0)) :
    j ∈ allowed (fun a : Multiplicative ℤ => if a = 1 then 1 else 0) α e ↔ α e = 1 := by
  simp only [allowed, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨i, _⟩ => by_contra fun h => absurd i.2 (by simp [h]),
    fun h => ⟨⟨0, by simp [h]⟩, ?_⟩⟩
  rw [eq_index j]
  exact eq_index _

variable {X : Type*} [TopologicalSpace X] (x : X)

/-- With trivial holonomies the 3-sphere has the state sum `1`. -/
theorem gradedStateSum_one (φ : FundamentalGroup.Concat X x ≃* Multiplicative ℤ)
    (ε : ∀ v, Path ((SphereCobordism.xCobordism x).charMap
      ((LoopedSphere.threeSphere x).T.vertex v)) x)
    (hε : open HQFT in ∀ e, edgeLabel (φ : FundamentalGroup.Concat X x →* Multiplicative ℤ)
      (LoopedSphere.threeSphere x).T (SphereCobordism.xCobordism x).charMap ε e = 1)
    (α₀) (α₁) (c₁) (c₀) :
    (LoopedSphere.threeSphere x).gradedStateSum line φ ε α₀ α₁ c₁ c₀ = 1 := by
  unfold DefectTQFT.CobordismTriangulation.gradedStateSum
  split_ifs with h
  swap
  · exact (h ⟨funext fun e => e.1.1.elim0, funext fun e => e.1.1.elim0⟩).elim
  obtain ⟨rfl, rfl⟩ := h
  refine (congrFun (congrFun (FurtherTheory.fusionStateSum_eq isGradedColours
    (LoopedSphere.threeSphere x).T.complex.toPreAbstractSimplicialComplex ..) c₁) c₀).trans ?_
  have hc (α : SphereCobordism.emptyTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge →
      Multiplicative ℤ) (c : GradedColouring line SphereCobordism.emptyTriangulation α) :
      c = Colouring.reindex (fun j : Σ a : Multiplicative ℤ, Fin (if a = 1 then 1 else 0) =>
        line j.1 j.2) index (A := fun _ => Finset.univ) (fun e _ => e.1.1.elim0)
        ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩ :=
    Sigma.ext (funext fun e => e.1.1.elim0) (Function.hfunext rfl fun t => t.1.1.elim0)
  rw [hc _ c₁, hc _ c₀]
  refine (relativeStateSum_reindex _ index (A := fun _ => Finset.univ) (N := Finset.univ)
    (fun e j => ?_) _ _ (fun j => ?_) ..).trans
      (UnitModel.relativeStateSum_unit ℚ _ _ _ _ _ _ _ _)
  · exact iff_of_true (Finset.mem_univ _) ((mem_allowed_iff _ e _).2 (hε e))
  · exact iff_of_true (Finset.mem_univ _)
      (Finset.mem_map.2 ⟨⟨0, by simp⟩, Finset.mem_univ _, eq_index _⟩)

end Published3.NeutralLine
