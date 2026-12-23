import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Checks.Handlebody
import Canon.Lemmas.Manifold.DiffeomorphOfInterior
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Other.Proofs.TQFT.BHMV.Handlebody
import Canon.Published2.Handlebody.Open

/-!
# The open standard handlebodies

The official open handlebody of genus `g` is the interior of a disc with `g` holes times an
interval, in the three-space `ℂ × ℝ`.  The proofs use a disc with larger holes further apart, and
read the two coordinates of the plane as those of `ℝ³`.  A diffeomorphism of the two open discs with
holes that preserves orientation, with heights unchanged, carries the one open handlebody onto the
other.

## Main results

* `Published2.Links.OpenHandlebody.exists_diffeomorph_discWithHoles`: the discs with holes.
* `Published2.Links.OpenHandlebody.exists_diffeomorph`: the open handlebodies.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.OpenHandlebody

open Published2.Handlebody (openHandlebody)
open PlanarDomain (planeOrientation)

/-- The plane with its two coordinates, as the complex plane. -/
def planePoint : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

theorem planePoint_apply (p : EuclideanSpace ℝ (Fin 2)) : planePoint p = ⟨p 0, p 1⟩ := by
  apply Complex.ext <;> simp [planePoint]

/-- The open disc with holes of the proofs, in the coordinates of the plane. -/
def planeDisc (g : ℕ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨planePoint ⁻¹' interior (Canon.discWithHoles g),
    isOpen_interior.preimage planePoint.continuous⟩

/-- The official open disc with holes. -/
def openDisc (g : ℕ) : Opens ℂ := Opens.interior (Manifold3.discWithHoles g)

/-- The open disc with holes of the proofs is a sphere less `g + 1` points. -/
theorem isOfType_planeDisc (g : ℕ) : Surface.IsOfType (planeDisc g) 0 0 (g + 1) := by
  obtain ⟨F, hF⟩ := Bridge.exists_planeHomeomorph_discWithHoles g
  refine (Checks.Handlebody.isOfType_interior_discWithHoles g).of_homeomorph
    ((F.trans planePoint.symm).subtype fun z => ?_)
  have h : F ⁻¹' interior (Canon.discWithHoles g) = interior (Manifold3.discWithHoles g) := by
    rw [F.preimage_interior]
    exact congrArg interior (Set.ext hF)
  show z ∈ interior (Manifold3.discWithHoles g) ↔
    planePoint (planePoint.symm (F z)) ∈ interior (Canon.discWithHoles g)
  rw [planePoint.apply_symm_apply, ← h]
  rfl

/-- The official open disc with `g` holes and that of the proofs are diffeomorphic, by a
diffeomorphism that preserves orientation. -/
theorem exists_diffeomorph_discWithHoles (g : ℕ) :
    ∃ Φ : openDisc g ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ planeDisc g,
      (planeOrientation.restrictOpens (openDisc g)).Preserves
        ((Manifold.Orientation.euclidean 2).restrictOpens (planeDisc g)) Φ :=
  Surface.exists_diffeomorph_of_isOfType_punctured _ _
    (Checks.Handlebody.isOfType_interior_discWithHoles g) (isOfType_planeDisc g)

/-- A point lies in the official open handlebody when it lies over the open disc with holes, at a
height between zero and one. -/
theorem mem_openHandlebody {g : ℕ} {x : ℂ × ℝ} :
    x ∈ openHandlebody g ↔ x.1 ∈ openDisc g ∧ x.2 ∈ Ioo (0 : ℝ) 1 := by
  show x ∈ interior (Manifold3.discWithHoles g ×ˢ Icc (0 : ℝ) 1) ↔ _
  rw [interior_prod_eq, interior_Icc]
  rfl

/-- The same for the open handlebody of the proofs. -/
theorem mem_standardHandlebodyInterior {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ Canon.standardHandlebodyInterior g ↔
      (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) ∈ planeDisc g ∧ p 2 ∈ Ioo (0 : ℝ) 1 := by
  show Canon.spaceToPlaneTimesLine p ∈ interior (Canon.discWithHoles g ×ˢ Icc (0 : ℝ) 1) ↔
    planePoint !₂[p 0, p 1] ∈ interior (Canon.discWithHoles g) ∧ _
  rw [interior_prod_eq, interior_Icc, planePoint_apply]
  rfl

/-- **The open handlebodies.**  The official open handlebody of genus `g` and that of the proofs
are diffeomorphic, by a diffeomorphism that preserves orientation and heights.  The three-space
`ℂ × ℝ` is oriented by a positive basis of the plane and the upward vector. -/
theorem exists_diffeomorph (g : ℕ) :
    ∃ Ψ : openHandlebody g ≃ₘ^∞⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ Canon.standardHandlebodyInterior g,
      ((Skein.thickenedOrientation planeOrientation).restrictOpens (openHandlebody g)).Preserves
          ((Manifold.Orientation.euclidean 3).restrictOpens _) Ψ ∧
        ∀ x, (Ψ x : EuclideanSpace ℝ (Fin 3)) 2 = x.1.2 := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_discWithHoles g
  let s : openHandlebody g → openDisc g × ℝ :=
    fun x => (⟨x.1.1, (mem_openHandlebody.1 x.2).1⟩, x.1.2)
  let t : Canon.standardHandlebodyInterior g → planeDisc g × ℝ :=
    fun y => (⟨!₂[y.1 0, y.1 1], (mem_standardHandlebodyInterior.1 y.2).1⟩, y.1 2)
  have hs : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ s := by
    refine ContMDiff.prodMk (fun x => ?_) (contMDiff_snd.comp contMDiff_subtype_val)
    exact (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
      ((contMDiff_fst.comp contMDiff_subtype_val) x)
  have hsplit : ContMDiff (𝓡 3) (𝓡 2) ∞
      fun p : EuclideanSpace ℝ (Fin 3) => (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) := by
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i
    exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff]
  have ht : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ t := by
    refine ContMDiff.prodMk (fun y => ?_)
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.comp contMDiff_subtype_val)
    exact (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ y).1
      ((hsplit.comp contMDiff_subtype_val) y)
  let j : openDisc g × ℝ → EuclideanSpace ℝ (Fin 3) :=
    Skein.joinEuclidean ∘ Prod.map (Subtype.val ∘ Φ) id
  have hj : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j :=
    Skein.contMDiff_joinEuclidean.comp
      ((contMDiff_subtype_val.comp Φ.contMDiff).prodMap contMDiff_id)
  have hjt : ∀ q : openDisc g × ℝ, (!₂[j q 0, j q 1] : EuclideanSpace ℝ (Fin 2)) = Φ q.1 ∧
      j q 2 = q.2 := fun q => Prod.ext_iff.1 (Skein.split_joinEuclidean (Φ q.1, q.2))
  let Ψ : openHandlebody g ≃ₘ^∞⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ Canon.standardHandlebodyInterior g :=
    { toFun := fun x => ⟨j (s x), mem_standardHandlebodyInterior.2
        ⟨(hjt (s x)).1 ▸ (Φ (s x).1).2, (hjt (s x)).2 ▸ (mem_openHandlebody.1 x.2).2⟩⟩
      invFun := fun y => ⟨(Φ.symm (t y).1, (t y).2), mem_openHandlebody.2
        ⟨(Φ.symm (t y).1).2, (mem_standardHandlebodyInterior.1 y.2).2⟩⟩
      left_inv := fun x => Subtype.ext (Prod.ext
        ((congrArg (fun q => (Φ.symm q : ℂ)) (Subtype.ext (hjt (s x)).1)).trans
          (congrArg Subtype.val (Φ.symm_apply_apply (s x).1))) (hjt (s x)).2)
      right_inv := fun y => Subtype.ext
        ((congrArg (fun q : planeDisc g => Skein.joinEuclidean (q, y.1 2))
          (Φ.apply_symm_apply (t y).1)).trans (Skein.joinEuclidean_split y.1))
      contMDiff_toFun := fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
        ((hj.comp hs) x)
      contMDiff_invFun := fun y => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ y).1
        ((((contMDiff_subtype_val.comp Φ.symm.contMDiff).prodMap contMDiff_id).comp ht) y) }
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hso : ((Skein.thickenedOrientation planeOrientation).restrictOpens
      (openHandlebody g)).Preserves
        ((planeOrientation.restrictOpens (openDisc g)).prod Manifold3.realLine) s :=
    Manifold.Orientation.preserves_of_comp_eq (ψ := id)
      (Manifold.Orientation.restrictOpens_preserves _ _)
      (Skein.preserves_prodMap_realLine (Manifold.Orientation.restrictOpens_preserves _ _)
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable h0))
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable h0)
      (((contMDiff_subtype_val (n := ∞)).mdifferentiable h0).prodMap mdifferentiable_id)
      mdifferentiable_id (hs.mdifferentiable h0) fun _ => rfl
  have hΦd : MDifferentiable 𝓘(ℝ, ℂ) (𝓡 2) (Subtype.val ∘ Φ : openDisc g → _) :=
    (contMDiff_subtype_val.comp Φ.contMDiff).mdifferentiable h0
  have hΦo : (planeOrientation.restrictOpens (openDisc g)).Preserves
      (Manifold.Orientation.euclidean 2) (Subtype.val ∘ Φ) := fun x =>
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.restrictOpens_preserves _ _ (Φ x)) (hΦ x)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable h0 _)
      (Φ.contMDiff.mdifferentiable h0 _)
  have hjo : ((planeOrientation.restrictOpens (openDisc g)).prod Manifold3.realLine).Preserves
      (Manifold.Orientation.euclidean 3) j := fun q =>
    Manifold.Orientation.PreservesAt.comp (Skein.preserves_joinEuclidean _)
      (Skein.preserves_prodMap_realLine hΦo hΦd q)
      (Skein.contMDiff_joinEuclidean.mdifferentiable h0 _)
      ((hΦd.prodMap mdifferentiable_id) q)
  exact ⟨Ψ, Manifold.Orientation.preserves_of_comp_eq hso
    (Manifold.Orientation.restrictOpens_preserves _ _) hjo (hs.mdifferentiable h0)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable h0) (hj.mdifferentiable h0)
    (Ψ.contMDiff.mdifferentiable h0) fun _ => rfl, fun x => (hjt (s x)).2⟩

end Published2.Links.OpenHandlebody
