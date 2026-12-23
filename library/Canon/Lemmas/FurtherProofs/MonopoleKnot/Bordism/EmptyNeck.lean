/-
Necks without critical points in a cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Composed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.TensorHomology

/-!
# Necks without critical points in a cylinder

The map of a cylinder is the identity.  If some slice of the cylinder has data without critical
points, the map is zero.  So there is no homology.

## Main result

* `FurtherProofs.MonopoleKnot.Values.subsingleton_homology`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **A neck without critical points in the cylinder**: there is no homology. -/
theorem Values.subsingleton_homology (V : Values) {m : ℕ} {Y : Fin m → FramedSlice}
    {K : FramedSlice} {L : Bordism (Fin.cons K Y) (Fin.cons K Y)}
    {R : Bordism (fun _ : Fin 1 => K) fun _ => K} {X C : Bordism Y Y} {c l l' f}
    (hX : X.IsCylinder c) (hC : C.IsClosure L R l l') (hf : X.IsDiffeomorphism C f)
    {N : ∀ i, (Y i).FloerData}
    (hL : ∀ S : SpincStructure L.frame,
      (∀ i, S.bundle.HasField (Y := Y i) (L.incoming i.succ).map (N i).field) →
      ∀ v, S.bundle.HasField (Y := K) (L.outgoing 0).map v ∨
          S.bundle.HasField (Y := K) (L.incoming 0).map v →
        ∃ D : K.FloerData, SmoothEulerStructure.Homologous (𝓡 3) v D.field ∧
          IsEmpty D.CriticalClass) :
    Subsingleton (Homology (boundary N)) := by
  obtain ⟨S⟩ := hX.nonempty_structure N
  obtain ⟨F, hF, -, hF'⟩ := hf.exists_structure N N
  obtain ⟨S', -⟩ := hF' S
  obtain ⟨_, _, hD, -, _, _, hS'⟩ := hC.exists_isComposedOf_of_forall hL S'
  have h3 := V.value_eq_zero hC (.inl hD) hS'
  obtain ⟨ε, hε⟩ := V.value_isCylinder hX
  obtain ⟨ε', hε'⟩ := V.value_isDiffeomorphism hf
  have h4 := hε (F S')
  have h5 := hε' (F S') S' (hF S')
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h6 := add_mem (sub_mem (h5 a ha) (h4 a ha)) (Submodule.smul_mem _ (ε' : ℤ) (h3 a ha))
  have h7 := Submodule.smul_mem _ (ε : ℤ) h6
  refine (Submodule.Quotient.mk_eq_zero _).2 (?_ : a ∈ LinearMap.range (boundary N))
  simpa [Units.smul_def, smul_smul] using h7

end FurtherProofs.MonopoleKnot
