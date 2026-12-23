/-
The maps of monopole Floer homology which belong to spin-c structures on bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Values
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Local
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.TensorHomology

/-!
# Maps of bordisms on homology

Isomorphic spin-c structures on a bordism belong to the same map of homology groups.

## Main definitions

* `FurtherProofs.MonopoleKnot.homologyMap`: maps which commute with differentials up to a sign.
* `FurtherProofs.MonopoleKnot.Bordism.Classes X N N'`: classes of isomorphic spin-c structures.
* `FurtherProofs.MonopoleKnot.Values.onHomology`: the map of a class of spin-c structures.

## Main results

* `FurtherProofs.MonopoleKnot.homologyMap_eq_iff`: maps with the same effect on homology.
-/

open scoped Manifold ContDiff
open Set Manifold LinearMap

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Algebra

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {d : Module.End ℤ A} {d' : Module.End ℤ B}
  {f g : A →ₗ[ℤ] B}

/-- A map of chains which commutes with the differentials up to a sign, on homology. -/
def homologyMap (f : A →ₗ[ℤ] B) (h : ∃ ε : ℤˣ, d' ∘ₗ f = ε • f ∘ₗ d) :
    Homology d →ₗ[ℤ] Homology d' :=
  Submodule.mapQ _ _ (f.restrict fun a ha => by
      obtain ⟨ε, h⟩ := h
      simpa [mem_ker.1 ha] using LinearMap.congr_fun h a) <| by
    rintro ⟨-, ha⟩ ⟨b, rfl⟩
    obtain ⟨ε, h⟩ := h
    refine ⟨ε • f b, ?_⟩
    have h1 : d' (f b) = ε • f (d b) := LinearMap.congr_fun h b
    show d' (ε • f b) = f (d b)
    rw [Units.smul_def, map_smul, ← Units.smul_def, h1, smul_smul, Int.units_mul_self, one_smul]

/-- The class of a cycle is carried to that of its image. -/
theorem homologyMap_mk (h : ∃ ε : ℤˣ, d' ∘ₗ f = ε • f ∘ₗ d) {a : A} (ha : a ∈ ker d)
    (ha' : f a ∈ ker d') : homologyMap f h (Submodule.Quotient.mk ⟨a, ha⟩) =
      Submodule.Quotient.mk ⟨f a, ha'⟩ := rfl

theorem homologyMap_eq_iff (hf : ∃ ε : ℤˣ, d' ∘ₗ f = ε • f ∘ₗ d)
    (hg : ∃ ε : ℤˣ, d' ∘ₗ g = ε • g ∘ₗ d) :
    homologyMap f hf = homologyMap g hg ↔ AgreeOnHomology d d' f g := by
  have h0 {f : A →ₗ[ℤ] B} (hf : ∃ ε : ℤˣ, d' ∘ₗ f = ε • f ∘ₗ d) {a : A} (ha : a ∈ ker d) :
      f a ∈ ker d' := by
    obtain ⟨ε, h⟩ := hf
    simpa [mem_ker.1 ha] using LinearMap.congr_fun h a
  have h1 {a : A} (ha : a ∈ ker d) : homologyMap f hf (Submodule.Quotient.mk ⟨a, ha⟩) =
      homologyMap g hg (Submodule.Quotient.mk ⟨a, ha⟩) ↔ f a - g a ∈ LinearMap.range d' := by
    rw [homologyMap_mk hf ha (h0 hf ha), homologyMap_mk hg ha (h0 hg ha), Submodule.Quotient.eq]
    rfl
  refine ⟨fun h a ha => (h1 ha).1 (LinearMap.congr_fun h _), fun h => LinearMap.ext fun x => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (h1 a.2).2 (h a.1 a.2)

end Algebra

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X : Bordism Y Y'}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

namespace Bordism

/-- A bundle on a bordism is identified with itself. -/
private theorem isIdentification_refl {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space 4}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (F : MetricBundle T V) : F.IsIdentification F (.refl X.Space) := by
  rw [← OpenPartialHomeomorph.ofSet_univ_eq_refl]
  exact F.isIdentification_ofSet isOpen_univ

theorem Structure.isEquiv_equivalence :
    Equivalence fun S S' : X.Structure N N' => S.IsEquiv S' where
  refl S := ⟨1, .of_isIdentification (isIdentification_refl S.bundle.plus)⟩
  symm := fun ⟨_, h⟩ => ⟨_, h.symm⟩
  trans := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, by simpa using h.trans h'⟩

variable (X N N') in
/-- Classes of isomorphic spin-c structures. -/
abbrev Classes : Type 1 := Quotient ⟨_, Structure.isEquiv_equivalence (X := X) (N := N) (N' := N')⟩

/-- Isomorphic structures for the same metric. -/
theorem Structure.IsEquiv.agreesAlong {S S' : X.Structure N N'} (h : S.IsEquiv S') :
    S.bundle.AgreesAlong S'.bundle (.refl X.Space) := by
  obtain ⟨A, hA, hA1⟩ := exists_spinTurn (M := X.Space) (R := fun _ => 1) (fun _ => one_mem _)
    fun i j => measurable_const
  obtain ⟨g, hg⟩ := h
  have h1 := isIdentification_stretch_regauge (S := S'.bundle) (G := 1) (A := A) isOpen_univ
    fun x _ => ⟨rfl, congrFun hA x, hA1 x rfl⟩
  rw [OpenPartialHomeomorph.ofSet_univ_eq_refl] at h1
  exact ⟨1, A, _, fun _ => Matrix.PosDef.one, by
    simpa using hg.trans (SpincBundle.IsIso.of_isIdentification h1.1)⟩

end Bordism

namespace Values

variable (V : Values)

theorem agreeOnHomology_of_isEquiv {S S' : X.Structure N N'} (h : S.IsEquiv S') :
    AgreeOnHomology (boundary N) (boundary N') (V.value S) (V.value S') := by
  have hX : X.IsDiffeomorphism X (.refl X.Space) :=
    { toIsPositive := (Bordism.isIdentification_refl
        (MetricBundle.trivial X.frame ℝ)).toIsIdentification.isPositive
      source_eq := rfl
      target_eq := rfl
      exists_incoming := fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩
      exists_outgoing := fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩ }
  obtain ⟨ε, hε⟩ := V.value_isDiffeomorphism hX
  have h1 := hε S S' h.agreesAlong
  have h2 := hε S' S' (Bordism.Structure.isEquiv_equivalence.refl S').agreesAlong
  intro a ha
  simpa using sub_mem (h1 a ha) (h2 a ha)

/-- The map of homology groups of a class of spin-c structures. -/
def onHomology (S : X.Classes N N') : Homology (boundary N) →+ Homology (boundary N') :=
  S.lift (fun S => (homologyMap (V.value S)
    ((V.boundary_comp_value X).imp fun _ h => h S)).toAddMonoidHom) fun _ _ h =>
      congrArg LinearMap.toAddMonoidHom <| (homologyMap_eq_iff _ _).2 <|
        V.agreeOnHomology_of_isEquiv h

end Values

end FurtherProofs.MonopoleKnot
