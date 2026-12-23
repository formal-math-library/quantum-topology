/-
Links of a 3-manifold with their data of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelGround
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.SliceOfBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Track
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.MeridianLink
import Canon.Lemmas.FurtherProofs.SingularModel.Meridian

/-!
# Data of instanton homology of links

Let a ground of bundles be given in a closed 3-manifold.  Each link which is that of the ground near
the region has a bundle.  In the 3-sphere, if the link contains the boundary of a meridian disk of a
link and is the same near this disk, then the bundle is that of a model connection, and there are
data of instanton homology for it.

## Main results

* `FurtherProofs.Orbifold.Ground.exists_isLink_of_closure_subset`: bundles of links.
* `FurtherProofs.Orbifold.Ground.exists_linkSlice`: data of instanton homology.
-/

open scoped Manifold ContDiff
open Set Manifold SingularInstanton Metric

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube OrbifoldSpace SliceType

namespace Ground

section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y} {C : ConeStructure (𝓡 3) Y}

/-- **Bundles of links** whose equations are near the region those of the ground. -/
theorem exists_isLink_of_closure_subset (hC : closure G.region ⊆ G.link.agreeSet C) :
    ∃ (S : MetricFrame (𝓡 3) (ConeManifold C) 3) (F : QuaternionBundle S), G.IsLink F := by
  obtain ⟨S₀, hS₀⟩ := ConeManifold.exists_isPositiveOver (D := C) G.base
  obtain ⟨S, hS, -, h⟩ := hS₀.exists_agreesAt (κ := Unit) (T' := fun _ => G.frame)
    (q := fun _ => G.point) (fun _ _ => G.det_pos) (A := fun _ => G.link.agreeSet C)
    (fun _ => G.link.isOpen_agreeSet C) (fun _ _ h => (h rfl).elim)
    (fun _ x hx => (G.isLocalDiffeomorphAt x).comp (ConeManifold.isLocalDiffeomorphAt_change hx))
    (C := fun _ => closure G.region) (fun _ => isClosed_closure) (fun _ => hC) isOpen_empty
    fun _ _ _ h => h.elim
  obtain ⟨S₁, F, -, hF⟩ := exists_isLink hS (.of_forall fun x hx => h () x (subset_closure hx.2))
  exact ⟨S₁, F, hF⟩

/-- **Slices of links** whose bundles are those of model connections. -/
theorem exists_linkSlice_of_isModelled (hC : closure G.region ⊆ G.link.agreeSet C) {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : ∀ {S : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle S}, G.IsLink F →
      F.IsModelled Γ) : ∃ K : G.LinkSlice FloerSlice, K.link = C := by
  obtain ⟨S, F, hF⟩ := exists_isLink_of_closure_subset hC
  obtain ⟨ζ, T', F', j, U, hF', hs, ht, hj, hU, hFF'⟩ := h hF
  obtain ⟨K, q, hq⟩ := FloerSlice.exists_isIdentification hF' hs ht hj hU hFF'
  exact ⟨⟨C, hC, K, q, hF.isSlice hq⟩, rfl⟩

end

/-- **Slices of all links** which contain the boundary of a meridian disk. -/
theorem exists_linkSlice {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v)
    (hG : ∀ {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {T : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle T}, G.IsLink F →
      ∀ {m : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Form},
      IsSingularModel Γ A → C.zeros = Γ.link.carrier →
      Γ.arc '' Icc 0 1 = D.arcLink.arc '' Icc 0 1 → F.IsModelled Γ)
    {U O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U)
    (hDU : D '' closedBall 0 1 ⊆ U) (hO : IsOpen O) (hGO : closure G.region ⊆ O)
    {L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hL : ∀ x, IsSubmanifoldAt (𝓡 3) L x)
    (hLU : ∀ x ∈ U, x ∈ L ↔ x ∈ D.arcLink.link.carrier)
    (hLO : ∀ x ∈ O, x ∈ L ↔ x ∈ G.link.zeros) :
    ∃ K : G.LinkSlice FloerSlice, K.link.zeros = L := by
  obtain ⟨C, rfl, hC⟩ := exists_coneStructure hL hO hGO hLO
  obtain ⟨m, K', i', t', v', D', hD', hDD'⟩ :=
    exists_meridianDisk_of_isSubmanifoldAt D hU hDU hL hLU
  obtain ⟨A, hA⟩ := SingularModel.exists_isSingularModel D'
  obtain ⟨K, rfl⟩ := exists_linkSlice_of_isModelled hC fun {S F} hF => hG hF hA hD'.symm
    (image_congr fun s _ => hDD' s)
  exact ⟨K, rfl⟩

end Ground

end FurtherProofs.Orbifold
