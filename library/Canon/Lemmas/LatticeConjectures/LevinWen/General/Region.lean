import Canon.Lemmas.LatticeConjectures.LevinWen.General.GaugeInterface
import Canon.Lemmas.LatticeConjectures.LevinWen.Gauge

/-!
# The region of a set of faces and its plaquette operators

The region of a set `H` of faces has the vertices at corners of `H`, and the darts of the sides of
`H` are glued. Its plaquette operator at a face lays one string along the face.

## Main definitions

* `LatticeConjectures.LevinWenNet.regionVerts`, `regionDarts`: the region of a set of faces.
* `LatticeConjectures.LevinWenNet.faceLabel`: one label on the corners of one face.
* `LatticeConjectures.LevinWenNet.netPlaquette`: the plaquette operator on states.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq F]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The vertices at the corners of the faces in `H`. -/
def regionVerts (H : Finset F) : Finset V :=
  (Finset.univ.filter fun d => Γ.face d ∈ H).image Γ.vert

/-- The darts of the sides of the faces in `H`. -/
def regionDarts (H : Finset F) : Finset D :=
  Finset.univ.filter fun d => Γ.face d ∈ H ∨ Γ.face (Γ.flip d) ∈ H

/-- The label `s` at the corners of the face `p` and the vacuum at the others. -/
def faceLabel (p : F) (s : M) (d : D) : M :=
  if Γ.face d = p then s else T.one

/-- The plaquette operator `D⁻² ∑_s d_s B_p^s` on the states of a region. -/
noncomputable def netPlaquette [Fintype V] (W : Finset V) (gl : Finset D) (p : F) :
    Matrix (V → State T) (V → State T) ℂ :=
  ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ •
    ∑ s : M, (T.qdim s : ℂ) • loopNet T Γ dir W gl (faceLabel T Γ p s)

omit [DecidableEq D] in
/-- The region of a set of faces is a region. -/
theorem isRegion_of_faces (H : Finset F) :
    IsRegion Γ (regionVerts Γ H) (regionDarts Γ H) where
  flip_mem d hd := by
    simp only [regionDarts, Finset.mem_filter, Finset.mem_univ, true_and, Γ.flip_flip] at hd ⊢
    exact hd.symm
  vert_mem d hd := by
    simp only [regionDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp only [regionVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hd with h | h
    · exact ⟨d, h, rfl⟩
    · exact ⟨Γ.rot.symm d, by rw [← face_flip_eq]; exact h, by
        rw [← vert_rot_eq Γ, Equiv.apply_symm_apply]⟩

omit [DecidableEq D] [DecidableEq V] in
/-- One label on a face is a labelling of strings, whatever is glued. -/
theorem isStringLabelling_faceLabel (gl : Finset D) (p : F) (s : M) :
    IsStringLabelling Γ gl (faceLabel T Γ p s) := fun d _ => by
  rw [faceLabel, faceLabel, face_rot_symm_flip Γ d]

omit [DecidableEq D] [DecidableEq V] in
/-- A dart of the face `p` and the dart turned back from it are glued when `p` is in `H`. -/
theorem mem_regionDarts_of_mem {H : Finset F} {p : F} (hp : p ∈ H) {d : D}
    (hd : Γ.face d = p ∨ Γ.face (Γ.rot.symm d) = p) : d ∈ regionDarts Γ H := by
  simp only [regionDarts, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hd with h | h
  · exact Or.inl (h ▸ hp)
  · exact Or.inr (by rw [face_flip_eq]; exact h ▸ hp)

end LatticeConjectures.LevinWenNet
