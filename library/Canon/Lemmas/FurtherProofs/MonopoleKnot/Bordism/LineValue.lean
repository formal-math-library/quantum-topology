/-
Monopole Floer homology depends only on the spin-c structure.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Glue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LineComposite
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LineStructures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Numbers

/-!
# Maps of lines

The product of the line and a slice belongs to the identity.  So the maps of the lines which join
two data of one class in both directions are inverse to each other, and the data have the same
homology.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsLine.agreeOnHomology`: a line from a slice to itself.
* `FurtherProofs.MonopoleKnot.Bordism.IsLine.exists_comp`: two lines which lead back.
* `FurtherProofs.MonopoleKnot.Values.nonempty_homology_equiv`: the homology depends only on the
  class of the data.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y Y' : FramedSlice} {N : Y.FloerData} {N' : Y'.FloerData}

/-- The sign of one map is brought to the other side. -/
private theorem AgreeOnHomology.of_smul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {d : Module.End ℤ A} {d' : Module.End ℤ B} {f g : A →ₗ[ℤ] B} {ε ε' : ℤˣ}
    (h : AgreeOnHomology d d' (ε' • f) (ε • g)) : AgreeOnHomology d d' f ((ε' * ε) • g) := by
  have h1 := h.smul ε'
  rwa [Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
    Units.smul_def, smul_smul, ← Units.val_mul, ← Units.smul_def] at h1

namespace Bordism

/-- **A line from a slice to itself** gives the identity, up to the sign. -/
theorem IsLine.agreeOnHomology {X : Bordism (fun _ : Fin 1 => Y) fun _ : Fin 1 => Y}
    {c : OpenPartialHomeomorph (ℝ × Y.Slice) X.Space}
    (h : X.IsLine (.refl (𝓡 3) Y.Slice ∞) c) (V : Values) : ∃ ε : ℤˣ,
    ∀ {N : Y.FloerData} (S : X.Structure (fun _ => N) fun _ => N),
      AgreeOnHomology (boundary fun _ : Fin 1 => N) (boundary fun _ => N) (V.value S)
        (ε • LinearMap.id) := by
  have hX : (line Y).IsDiffeomorphism X c :=
    { toIsPositive := h.toIsPositive
      source_eq := h.source_eq
      target_eq := h.target_eq
      exists_incoming := fun i => ⟨0, le_rfl, fun p hp => by
        obtain rfl := Subsingleton.elim i 0
        exact (h.incoming p (by linarith)).symm⟩
      exists_outgoing := fun i => ⟨0, le_rfl, fun p hp => by
        obtain rfl := Subsingleton.elim i 0
        exact (h.outgoing p hp).symm⟩ }
  obtain ⟨ε, hε⟩ := V.value_isCylinder (isCylinder_line Y)
  obtain ⟨ε', hε'⟩ := V.value_isDiffeomorphism hX
  refine ⟨ε' * ε, fun {N} S => ?_⟩
  have h1 (c : ℝ) : N.toSliceDatum.spinc.IsIso N.toSliceDatum.spinc (translate Y.Slice c) 1 :=
    .of_isIdentification ((sliceSpinors Y.isLocalFrameOn N.contMDiff_field
      N.field_ne_zero).toMetricBundle.isIdentification_translate c)
  let S₀ : (line Y).Structure (fun _ => N) fun _ => N :=
    { frame := N.toSliceDatum.metric.cylinder
      isIdentification := MetricFrame.isIdentification_refl_iff.2 rfl
      bundle := N.toSliceDatum.spinc
      incoming := fun _ => ⟨N.contMDiff_field, N.field_ne_zero, 1,
        (h1 (-1)).mono (fun _ _ => trivial) fun _ _ => rfl⟩
      outgoing := fun _ => ⟨N.contMDiff_field, N.field_ne_zero, 1,
        (h1 1).mono (fun _ _ => trivial) fun _ _ => rfl⟩ }
  exact ((hε' S₀ S (h.agreesAlong S)).symm.trans (hε S₀)).of_smul

/-- The maps of two lines which lead to a slice and back are inverse to each other, up to the
sign. -/
theorem IsLine.exists_comp {X : Bordism (fun _ : Fin 1 => Y) fun _ : Fin 1 => Y'}
    {f : Y'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.Slice} {c : OpenPartialHomeomorph (ℝ × Y.Slice) X.Space}
    (h : X.IsLine f c) {X' : Bordism (fun _ : Fin 1 => Y') fun _ : Fin 1 => Y}
    {f' : Y.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.Slice} {c' : OpenPartialHomeomorph (ℝ × Y'.Slice) X'.Space}
    (h' : X'.IsLine f' c') (hf : f'.trans f = .refl (𝓡 3) Y.Slice ∞) (V : Values)
    (S : X.Structure (fun _ => N) fun _ => N') (S' : X'.Structure (fun _ => N') fun _ => N) :
    ∃ ε : ℤˣ, AgreeOnHomology (boundary fun _ : Fin 1 => N) (boundary fun _ => N)
      (V.value S' ∘ₗ V.value S) (ε • LinearMap.id) := by
  obtain ⟨Z, j, j', d, hZ, hd⟩ := h.exists_isComposite h'
  rw [hf] at hd
  obtain ⟨ε, hε⟩ := hd.agreeOnHomology V
  obtain ⟨ε', hε'⟩ := V.value_isComposite hZ
  obtain ⟨k, W, -, hne, hsum, h0⟩ := hε' S S'
  have h1 : AgreeOnHomology (boundary fun _ : Fin 1 => N) (boundary fun _ => N)
      (∑ a, V.value (W a)) (ε • LinearMap.id) := by
    obtain _ | _ | k := k
    · obtain ⟨U, hU⟩ := hZ.exists_structure S S'
      exact (h0 U hU fun a => a.elim0).symm.trans (hε U)
    · rw [Fin.sum_univ_one]
      exact hε _
    · exact absurd (hd.isEquiv _ _) (hne (Fin.zero_ne_one (n := k)))
  exact ⟨ε' * ε, (hsum.symm.trans h1).of_smul⟩

end Bordism

/-- Maps of complexes which are inverse to each other on homology, up to the sign. -/
private theorem homologyMap_homologyMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {d : Module.End ℤ A} {d' : Module.End ℤ B} {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] A}
    (hf : ∃ ε : ℤˣ, d' ∘ₗ f = ε • f ∘ₗ d) (hg : ∃ ε : ℤˣ, d ∘ₗ g = ε • g ∘ₗ d') {ε : ℤˣ}
    (h : AgreeOnHomology d d (g ∘ₗ f) (ε • LinearMap.id)) (x : Homology d) :
    homologyMap g hg (homologyMap f hf x) = ε • x := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.eq _).2 (h a ha)

/-- **The homology depends only on the class of the data.** -/
theorem Values.nonempty_homology_equiv (V : Values) {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {o : Manifold.Orientation (𝓡 3) Z} {s : Manifold.VectorFieldClass (𝓡 3) Z}
    {f : Y.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z} {f' : Y'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z}
    (hf : N.toSliceDatum.IsOver o s f) (hf' : N'.toSliceDatum.IsOver o s f') :
    Nonempty (Homology (boundary fun _ : Fin 1 => N) ≃ₗ[ℤ]
      Homology (boundary fun _ : Fin 1 => N')) := by
  obtain ⟨X, c, hX, ⟨S⟩⟩ := Bordism.exists_isLine hf hf'
  obtain ⟨X', c', hX', ⟨S'⟩⟩ := Bordism.exists_isLine hf' hf
  obtain ⟨ε, hε⟩ := hX.exists_comp hX' (by ext; simp) V S S'
  obtain ⟨ε', hε'⟩ := hX'.exists_comp hX (by ext; simp) V S' S
  have h1 := (V.boundary_comp_value X).imp fun _ h => h S
  have h2 := (V.boundary_comp_value X').imp fun _ h => h S'
  refine ⟨.ofBijective (homologyMap (V.value S) h1) ⟨fun x y hxy => ?_, fun y => ?_⟩⟩
  · have h3 := congrArg (homologyMap (V.value S') h2) hxy
    rw [homologyMap_homologyMap h1 h2 hε, homologyMap_homologyMap h1 h2 hε] at h3
    exact smul_left_cancel ε h3
  · refine ⟨ε' • homologyMap (V.value S') h2 y, ?_⟩
    rw [Units.smul_def, map_smul, homologyMap_homologyMap h2 h1 hε', ← Units.smul_def, smul_smul,
      Int.units_mul_self, one_smul]

end FurtherProofs.MonopoleKnot
