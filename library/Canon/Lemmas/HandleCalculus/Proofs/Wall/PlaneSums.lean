/-
Sums with projective planes of both orientations.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.Connected
import Canon.Lemmas.HandleCalculus.Proofs.Stable.SumComm
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Spherical

/-!
# Sums with projective planes

Sums with planes of either orientation exist, are unique up to equivalence, add up and commute
with one another and with sums with a connected closed manifold.  They keep simple connectivity
and the sphericity of all classes, and both go back to the manifold summed.

## Main definitions

* `HandleCalculus.Wall.IsPlanesSum`: a sum with `p` planes and `q` opposite ones.

## Main results

* `HandleCalculus.Wall.exists_planesSum`, `HandleCalculus.Wall.IsPlanesSum.unique`.
* `HandleCalculus.Wall.IsPlanesSum.add`, `HandleCalculus.Wall.IsPlanesSum.stabilisation`.
-/

open Set Function AlgebraicTopology SingularHomology Manifold
open Kirby (ProjectivePlane)
open BordismB (IsInteriorSum IsSphereProductSum IsStabilisation IsProjectivePlaneSum
  IsProjectivePlaneSums projectivePlaneModel connectedSpace_projectivePlaneModel)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The complex orientation of the projective plane. -/
private abbrev oP : Manifold.Orientation (𝓡 4) ProjectivePlane := ProjectivePlane.orientation

/-- `V` is `W` summed with `p` projective planes and `q` opposite ones. -/
def IsPlanesSum (p q : ℕ) (W V : ClosedFour) : Prop :=
  ∃ U, IsProjectivePlaneSums oP p W U ∧ IsProjectivePlaneSums (-oP) q U V

section Single

variable {o : Manifold.Orientation (𝓡 4) ProjectivePlane} {W W' V U T : ClosedFour}

/-- A sum with a plane is an interior sum with its model, and conversely. -/
theorem isProjectivePlaneSum_iff :
    IsProjectivePlaneSum o W V ↔ IsInteriorSum (projectivePlaneModel o) W V :=
  ⟨fun h => let ⟨_, _, _, _, hd⟩ := h.exists_sumData; hd.isInteriorSum,
    fun h => BordismB.isProjectivePlaneSum_of_isInteriorSum h⟩

/-- A sum with a plane depends on the manifold summed up to equivalence. -/
theorem projectivePlaneSum_congr (h : IsProjectivePlaneSum o W V) (hW : W.Equiv W')
    (hV : V.Equiv U) : IsProjectivePlaneSum o W' U :=
  isProjectivePlaneSum_iff.2 (((isProjectivePlaneSum_iff.1 h).of_equiv_left hW).of_equiv_right hV)

/-- A nonempty closed manifold has a positive ball. -/
theorem exists_isBall (W : ClosedFour) [Nonempty W.carrier] : ∃ i, W.IsBall i := by
  obtain ⟨x⟩ := ‹Nonempty W.carrier›
  obtain ⟨V, S, ψ, -, hs⟩ := BordismB.exists_isSphereProductSum W (isInteriorPoint x)
  obtain ⟨i, _, _, _, hd⟩ := hs.exists_euclidean
  exact ⟨i, hd.isBall⟩

/-- One sum with a plane exists: a positive ball of the opposite model reverses. -/
theorem exists_projectivePlaneSum [ConnectedSpace W.carrier] :
    ∃ V, IsProjectivePlaneSum o W V := by
  have := connectedSpace_projectivePlaneModel (-o)
  obtain ⟨i, hi, hii, hip⟩ := exists_isBall W
  obtain ⟨k, hk, hki, hkp⟩ := exists_isBall (projectivePlaneModel (-o))
  let c := (BordismB.projectivePlaneModelDiffeo (-o)).trans
    (BordismB.projectivePlaneModelDiffeo o).symm
  have hc : ∀ x, (projectivePlaneModel (-o)).orientation.PreservesAt
      (-(projectivePlaneModel o).orientation) c x := fun x =>
    ((BordismB.preserves_projectivePlaneModelDiffeo (-o)).diffeomorph_trans
      (Manifold.Orientation.preserves_neg_neg_iff.2
        (BordismB.preserves_projectivePlaneModelDiffeo o).diffeomorph_symm)) x
  obtain ⟨V, j₁, j₂, hV⟩ := BordismB.exists_isSumData (o := BordismB.stdOrientation) hi hii
    (i₂ := c ∘ k) (fun v => IsLocalDiffeomorphAt.comp _ _ (hk v) (c.isLocalDiffeomorph _))
    (c.injective.comp hki) hip fun v => Manifold.Orientation.PreservesAt.comp (hc _) (hkp v)
      (c.contMDiff.mdifferentiableAt (by simp)) ((hk v).contMDiffAt.mdifferentiableAt (by simp))
  exact ⟨V, isProjectivePlaneSum_iff.2 hV.isInteriorSum⟩

/-- Iterated sums depend on the manifold summed up to equivalence. -/
theorem projectivePlaneSums_congr : ∀ {n : ℕ} {W W' V U : ClosedFour},
    IsProjectivePlaneSums o n W V → W.Equiv W' → V.Equiv U → IsProjectivePlaneSums o n W' U
  | 0, _, _, _, _, h, hW, hV => (hW.symm.trans h).trans hV
  | _ + 1, _, _, _, _, ⟨X, hX, hs⟩, hW, hV =>
    ⟨X, projectivePlaneSums_congr hX hW (BordismB.Equiv.refl X),
      projectivePlaneSum_congr hs (BordismB.Equiv.refl X) hV⟩

/-- Iterated sums exist. -/
theorem exists_projectivePlaneSums : ∀ (n : ℕ) (W : ClosedFour) [ConnectedSpace W.carrier],
    ∃ V, IsProjectivePlaneSums o n W V
  | 0, W, _ => ⟨W, BordismB.Equiv.refl W⟩
  | n + 1, W, _ => by
    obtain ⟨X, hX⟩ := exists_projectivePlaneSums n W
    have := hX.connectedSpace
    obtain ⟨V, hV⟩ := exists_projectivePlaneSum (o := o) (W := X)
    exact ⟨V, X, hX, hV⟩

/-- Iterated sums are unique up to equivalence. -/
theorem projectivePlaneSums_unique : ∀ {n : ℕ} {W V V' : ClosedFour} [ConnectedSpace W.carrier],
    IsProjectivePlaneSums o n W V → IsProjectivePlaneSums o n W V' → V.Equiv V'
  | 0, _, _, _, _, h, h' => (BordismB.Equiv.symm h).trans h'
  | _ + 1, _, _, _, _, ⟨X, hX, hs⟩, ⟨X', hX', hs'⟩ => by
    have := hX'.connectedSpace
    have := connectedSpace_projectivePlaneModel o
    exact interiorSum_unique
      ((isProjectivePlaneSum_iff.1 hs).of_equiv_left (projectivePlaneSums_unique hX hX'))
      (isProjectivePlaneSum_iff.1 hs')

/-- Iterated sums add up. -/
theorem projectivePlaneSums_add {m : ℕ} : ∀ {n : ℕ} {W U V : ClosedFour},
    IsProjectivePlaneSums o m W U → IsProjectivePlaneSums o n U V →
      IsProjectivePlaneSums o (m + n) W V
  | 0, _, _, _, h, h' => projectivePlaneSums_congr h (BordismB.Equiv.refl _) h'
  | _ + 1, _, _, _, h, ⟨X, hX, hs⟩ => ⟨X, projectivePlaneSums_add h hX, hs⟩

/-- Sums with planes respect a further interior sum. -/
theorem projectivePlaneSums_interiorSum [ConnectedSpace T.carrier] :
    ∀ {n : ℕ} {W W' V U : ClosedFour} [ConnectedSpace W.carrier],
      IsProjectivePlaneSums o n W V → IsInteriorSum T W W' → IsInteriorSum T V U →
      IsProjectivePlaneSums o n W' U
  | 0, _, _, _, _, _, hV, hW, hU => interiorSum_unique hW (hU.of_equiv_left hV.symm)
  | _ + 1, _, _, _, _, _, ⟨X, hX, hs⟩, hW, hU => by
    have := hX.connectedSpace
    have := connectedSpace_projectivePlaneModel o
    obtain ⟨X', hX', hs'⟩ := interiorSum_comm (isProjectivePlaneSum_iff.1 hs) hU
    exact ⟨X', projectivePlaneSums_interiorSum hX hW hX', isProjectivePlaneSum_iff.2 hs'⟩

/-- Sums with planes of two orientations commute. -/
theorem projectivePlaneSums_comm {o' : Manifold.Orientation (𝓡 4) ProjectivePlane} {b : ℕ} :
    ∀ {c : ℕ} {W W' U V : ClosedFour} [ConnectedSpace W.carrier],
      IsProjectivePlaneSums o b W U → IsProjectivePlaneSums o' c W W' →
      IsProjectivePlaneSums o' c U V → IsProjectivePlaneSums o b W' V
  | 0, _, _, _, _, _, hU, hW, hV => projectivePlaneSums_congr hU hW hV
  | _ + 1, _, _, _, _, _, hU, ⟨X, hX, hs⟩, ⟨Y, hY, ht⟩ => by
    have := hX.connectedSpace
    have := connectedSpace_projectivePlaneModel o'
    exact projectivePlaneSums_interiorSum (projectivePlaneSums_comm hU hX hY)
      (isProjectivePlaneSum_iff.1 hs) (isProjectivePlaneSum_iff.1 ht)

/-- Iterated sums keep simple connectivity. -/
theorem simplyConnectedSpace_projectivePlaneSums :
    ∀ {n : ℕ} {W V : ClosedFour} [SimplyConnectedSpace W.carrier],
      IsProjectivePlaneSums o n W V → SimplyConnectedSpace V.carrier
  | 0, _, _, _, ⟨φ, _⟩ =>
    φ.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  | _ + 1, _, _, _, ⟨_, hX, hs⟩ =>
    have := simplyConnectedSpace_projectivePlaneSums hX
    have := simplyConnectedSpace_projectivePlaneModel o
    simplyConnectedSpace_interiorSum (isProjectivePlaneSum_iff.1 hs)

/-- Iterated sums have spherical classes exactly when the manifold summed has. -/
theorem hasSphericalClasses_projectivePlaneSums :
    ∀ {n : ℕ} {W V : ClosedFour} [SimplyConnectedSpace W.carrier],
      IsProjectivePlaneSums o n W V → (HasSphericalClasses W ↔ HasSphericalClasses V)
  | 0, _, _, _, h => ⟨fun hW => hW.equiv h, fun hV => hV.equiv (BordismB.Equiv.symm h)⟩
  | _ + 1, _, _, _, ⟨_, hX, hs⟩ => by
    have := simplyConnectedSpace_projectivePlaneSums hX
    have := simplyConnectedSpace_projectivePlaneModel o
    refine (hasSphericalClasses_projectivePlaneSums hX).trans
      ⟨fun h => h.sum (hasSphericalClasses_projectivePlaneModel o) (isProjectivePlaneSum_iff.1 hs),
        fun h => (h.of_sum (isProjectivePlaneSum_iff.1 hs)).1⟩

end Single

variable {p q a b : ℕ} {W W' V V' U : ClosedFour}

/-- Sums with planes exist. -/
theorem exists_planesSum (p q : ℕ) (W : ClosedFour) [ConnectedSpace W.carrier] :
    ∃ V, IsPlanesSum p q W V := by
  obtain ⟨U, hU⟩ := exists_projectivePlaneSums (o := oP) p W
  have := hU.connectedSpace
  obtain ⟨V, hV⟩ := exists_projectivePlaneSums (o := -oP) q U
  exact ⟨V, U, hU, hV⟩

namespace IsPlanesSum

/-- Sums with planes depend on the manifolds up to equivalence. -/
theorem congr (h : IsPlanesSum p q W V) (hW : W.Equiv W') (hV : V.Equiv V') :
    IsPlanesSum p q W' V' :=
  let ⟨U, hU, hUV⟩ := h
  ⟨U, projectivePlaneSums_congr hU hW (BordismB.Equiv.refl U),
    projectivePlaneSums_congr hUV (BordismB.Equiv.refl U) hV⟩

/-- Sums with planes are unique up to equivalence. -/
theorem unique [ConnectedSpace W.carrier] (h : IsPlanesSum p q W V) (h' : IsPlanesSum p q W V') :
    V.Equiv V' := by
  obtain ⟨U, hU, hV⟩ := h
  obtain ⟨U', hU', hV'⟩ := h'
  have := hU'.connectedSpace
  exact projectivePlaneSums_unique
    (projectivePlaneSums_congr hV (projectivePlaneSums_unique hU hU') (BordismB.Equiv.refl V)) hV'

/-- Sums with planes are connected. -/
theorem connectedSpace [ConnectedSpace W.carrier] (h : IsPlanesSum p q W V) :
    ConnectedSpace V.carrier :=
  let ⟨_, hU, hV⟩ := h
  have := hU.connectedSpace
  hV.connectedSpace

/-- Sums with planes add up. -/
theorem add [ConnectedSpace W.carrier] (h : IsPlanesSum p q W U) (h' : IsPlanesSum a b U V) :
    IsPlanesSum (p + a) (q + b) W V := by
  obtain ⟨A, hA, hAU⟩ := h
  obtain ⟨B, hB, hBV⟩ := h'
  have := hA.connectedSpace
  obtain ⟨C, hC⟩ := exists_projectivePlaneSums (o := oP) a A
  exact ⟨C, projectivePlaneSums_add hA hC,
    projectivePlaneSums_add (projectivePlaneSums_comm hAU hC hB) hBV⟩

/-- Sums with planes commute with sums with `S² × S²`. -/
theorem sphereProductSum [ConnectedSpace W.carrier] (h : IsPlanesSum p q W V)
    (hW : IsSphereProductSum W W') (hV : IsSphereProductSum V V') : IsPlanesSum p q W' V' := by
  obtain ⟨A, hA, hAV⟩ := h
  have := hA.connectedSpace
  have := hAV.connectedSpace
  obtain ⟨S, ψ, hψ, hs⟩ := hV
  have := connectedSpace_of_sphereProduct ψ
  obtain ⟨S', ψ', hψ', hs'⟩ := hW
  obtain ⟨x, hx⟩ := exists_isInteriorPoint A
  obtain ⟨A', hA'⟩ := BordismB.exists_isSphereProductSum A hx
  obtain ⟨R, φ, hφ, hR⟩ := hA'
  have hg : ∀ {R : ClosedFour} (φ : R.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      R.orientation.Preserves ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2))
        φ → ∀ {X Y : ClosedFour}, IsInteriorSum R X Y → IsInteriorSum S X Y := by
    intro R φ hφ X Y hR
    obtain ⟨o', a₁, a₂, b₁, b₂, hdR⟩ := hR.exists_sumData
    exact (hdR.map_summand (φ.trans ψ.symm) fun x =>
      (hφ.diffeomorph_trans hψ.diffeomorph_symm) x).isInteriorSum
  exact ⟨A', projectivePlaneSums_interiorSum hA (hg ψ' hψ' hs') (hg φ hφ hR),
    projectivePlaneSums_interiorSum hAV (hg φ hφ hR) hs⟩

/-- Sums with planes commute with stabilisations. -/
theorem stabilisation : ∀ {n : ℕ} {W W' V V' : ClosedFour} [ConnectedSpace W.carrier],
    IsPlanesSum p q W V → IsStabilisation n W W' → IsStabilisation n V V' →
      IsPlanesSum p q W' V'
  | 0, _, _, _, _, _, h, hW, hV => h.congr hW hV
  | _ + 1, _, _, _, _, _, h, ⟨X, hX, hs⟩, ⟨Y, hY, ht⟩ => by
    have := hX.connectedSpace
    have hXY := IsPlanesSum.stabilisation h hX hY
    have := hXY.connectedSpace
    exact hXY.sphereProductSum hs ht

/-- Sums with planes keep simple connectivity. -/
theorem simplyConnectedSpace [SimplyConnectedSpace W.carrier] (h : IsPlanesSum p q W V) :
    SimplyConnectedSpace V.carrier :=
  let ⟨_, hU, hV⟩ := h
  have := simplyConnectedSpace_projectivePlaneSums hU
  simplyConnectedSpace_projectivePlaneSums hV

/-- Sums with planes have spherical classes exactly when the manifold summed has. -/
theorem hasSphericalClasses [SimplyConnectedSpace W.carrier] (h : IsPlanesSum p q W V) :
    HasSphericalClasses W ↔ HasSphericalClasses V :=
  let ⟨_, hU, hV⟩ := h
  have := simplyConnectedSpace_projectivePlaneSums hU
  (hasSphericalClasses_projectivePlaneSums hU).trans (hasSphericalClasses_projectivePlaneSums hV)

/-- Sums with the same planes keep forms isometric. -/
theorem formsIsometric [SimplyConnectedSpace W.carrier] [SimplyConnectedSpace W'.carrier]
    (e : FormsIsometric W W') (h : IsPlanesSum p q W V) (h' : IsPlanesSum p q W' V') :
    FormsIsometric V V' :=
  let ⟨_, hU, hV⟩ := h
  let ⟨_, hU', hV'⟩ := h'
  have := simplyConnectedSpace_projectivePlaneSums hU
  have := simplyConnectedSpace_projectivePlaneSums hU'
  (e.projectivePlaneSums hU hU').projectivePlaneSums hV hV'

end IsPlanesSum

end HandleCalculus.Wall
