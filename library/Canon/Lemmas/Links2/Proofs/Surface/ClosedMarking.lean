/-
The marked closed surfaces of the conjugacy problem.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Lemmas.Checks.Surface.ClosedSurfaces
import Canon.Lemmas.Links2.Proofs.CharacterVariety.SurfaceGroup
import Canon.Lemmas.Links2.Proofs.Surface.ConjugacyMulticurve
import Canon.Published2.SurfaceMarking
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Cover

/-!
# Marked closed surfaces

A marked surface of the conjugacy problem, `NormalSurfaces.Conjugacy.MarkedSurface`, is a closed
surface with an isomorphism of the surface group with the fundamental group, in which `x * y` runs
along `x` first.  In the official `Published2.MarkedClosedSurface` the loop `x * y` runs along `y`
first.  The two notions agree: a marking of one kind gives one of the other, which names a loop by
the inverse of its name.

The proofs consider smooth simple closed curves, without direction, and elements of the surface
group up to conjugation and inversion.  Such a curve carries the class of an element exactly when it
carries the conjugacy class of the element or of its inverse in the official sense.

## Main results

* `Published2.Links.ClosedMarking.markedSurfaceEquiv`: the marked surfaces.
* `Published2.Links.ClosedMarking.carries_elementClass_iff`: the classes which a curve carries.
-/

open NormalSurfaces.Conjugacy Topology
open scoped Manifold ContDiff

namespace Published2.Links.ClosedMarking

open Canon.CharacterVariety

variable {G : ℕ}

/-- The isomorphism of the surface group of the proofs with the official one that carries the
standard generators to the standard generators. -/
noncomputable def groupEquiv (G : ℕ) : CharacterRigidity.SurfaceGroup G ≃* SurfaceGroup G :=
  (CharacterVariety.existsUnique_surfaceGroup_equiv G).choose

/-- The isomorphism of the surface groups on the standard generators. -/
theorem groupEquiv_of (i : Fin G) :
    groupEquiv G (PresentedGroup.of (i, 0)) = PresentedGroup.of (Sum.inl i) ∧
      groupEquiv G (PresentedGroup.of (i, 1)) = PresentedGroup.of (Sum.inr i) :=
  (CharacterVariety.existsUnique_surfaceGroup_equiv G).choose_spec.1 i

/-- An official marked closed surface of genus `G` is the closed orientable surface of genus `G`. -/
theorem isOfType (X : MarkedClosedSurface.{0} G) : Surface.IsOfType X.carrier G 0 0 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨⟨b, k⟩, h, -⟩ := Checks.ClosedSurfaces.existsUnique_type X.carrier
  cases b with
  | true =>
    have h : Surface.IsOfType X.carrier k 0 0 := by simpa using h
    obtain ⟨e⟩ := h.nonempty_mulEquiv_surfaceGroup X.basePoint
    exact genus_eq_of_surfaceGroup_mulEquiv
      (e.symm.trans (X.marking.symm.trans (groupEquiv G).symm)) ▸ h
  | false =>
    -- the abelianised group of a non-orientable surface has an element of order two
    have h : Surface.IsNonorientableOfGenus X.carrier k := by simpa using h
    obtain ⟨x, a, ha, hsq⟩ := h.exists_abelianization_sq_eq_one
    obtain ⟨f⟩ := Canon.SurfaceWord.nonempty_addEquiv_abelianization_orientableWord G
    let ψ := ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x X.basePoint).trans
      (X.marking.symm.trans (groupEquiv G).symm)).abelianizationCongr.toAdditive.trans f
    refine absurd (Additive.ofMul.injective (ψ.injective ?_)) ha
    have h2 : 2 • ψ (Additive.ofMul a) = 0 := by
      rw [← map_nsmul, ← ofMul_pow, hsq, ofMul_one, map_zero]
    rw [ofMul_one, map_zero]
    funext i
    simpa using congrFun h2 i

/-- A marked surface of the proofs as an official one, with the same surface and the same base
point. The marking of an element is the inverse of the loop which the proofs give to it. -/
noncomputable abbrev toClosed (M : MarkedSurface G) : MarkedClosedSurface.{0} G where
  two_le := M.two_le
  carrier := M.carrier
  basePoint := M.base
  marking := (groupEquiv G).symm.trans (M.marking.trans (MulEquiv.inv' _).symm)

/-- **Marked closed surfaces.**  The marked surfaces of the conjugacy problem are the official
marked closed surfaces whose points form a type in `Type`. -/
noncomputable def markedSurfaceEquiv (G : ℕ) : MarkedSurface G ≃ MarkedClosedSurface.{0} G where
  toFun := toClosed
  invFun X :=
    { carrier := X.carrier
      base := X.basePoint
      marking := (groupEquiv G).trans (X.marking.trans (MulEquiv.inv' _))
      isOfType := isOfType X
      two_le := X.two_le }
  left_inv M := congrArg (fun m => ({ M with marking := m } : MarkedSurface G))
    (MulEquiv.ext fun x => by simp : _ = M.marking)
  right_inv X := congrArg (fun m => ({ X with marking := m } : MarkedClosedSurface.{0} G))
    (MulEquiv.ext fun x => by simp : _ = X.marking)

variable (M : MarkedSurface G)

/-- The official marking of an element. -/
theorem marking_groupEquiv (x : CharacterRigidity.SurfaceGroup G) :
    (toClosed M).marking (groupEquiv G x) = (M.elt x)⁻¹ := by
  exact congrArg (fun y => (M.elt y)⁻¹) ((groupEquiv G).symm_apply_apply x)

/-- An official marked surface and a curve on it that carries the class of an element. -/
private theorem carries_mk_iff (X : MarkedClosedSurface.{0} G) {η : C(Circle, X.carrier)}
    {w : SurfaceGroup G} : X.Carries η (ConjClasses.mk w) ↔
      IsEmbedding η ∧ w ≠ 1 ∧ FundamentalGroup.RepresentsLoop (X.marking w) η := by
  have h1 : ConjClasses.mk w ≠ 1 ↔ w ≠ 1 := by
    rw [ConjClasses.one_eq_mk_one, Ne, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
  refine ⟨fun h => ⟨h.isEmbedding, h1.1 h.ne_one, h.carrier_eq.subset ConjClasses.mem_carrier_mk⟩,
    fun ⟨hη, hw, hr⟩ => ⟨hη, h1.2 hw, ?_⟩⟩
  ext v
  rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj,
    Set.mem_ofPred_eq, hr.iff_isConj]
  exact ⟨X.marking.toMonoidHom.map_isConj, fun h => by
    simpa using X.marking.symm.toMonoidHom.map_isConj h⟩

variable {M} in
/-- **The classes which a curve carries.**  Let `γ` be a smooth simple closed curve on a marked
surface and `η` the same curve as a map from the circle.  In the sense of the proofs, `γ` carries
the class of an element up to conjugation and inversion exactly when `η` carries the conjugacy class
of the element or of its inverse in the official sense. -/
theorem carries_elementClass_iff {γ : Canon.SimpleClosedCurve (𝓡 2) M.carrier}
    {η : C(Circle, M.carrier)} (hη : ∀ t : ℝ, η (Circle.exp (2 * Real.pi * t)) = γ.toFun t)
    (x : CharacterRigidity.SurfaceGroup G) :
    M.Carries γ (elementClass x) ↔
      (toClosed M).Carries η (ConjClasses.mk (groupEquiv G x)) ∨
        (toClosed M).Carries η (ConjClasses.mk (groupEquiv G x⁻¹)) := by
  have key : ∀ y, (toClosed M).Carries η (ConjClasses.mk (groupEquiv G y⁻¹)) ↔
      y ≠ 1 ∧ Canon.LoopRepresents γ.toFun (M.elt y) := fun y => by
    rw [carries_mk_iff, marking_groupEquiv, M.elt_inv, inv_inv, Ne,
      map_eq_one_iff _ (groupEquiv G).injective, inv_eq_one,
      Topology.loopRepresents_iff_representsLoop hη]
    refine and_iff_right (η.continuous.isClosedEmbedding ?_).isEmbedding
    exact (ConjugacyMulticurve.injective_iff_of_turn hη).2 γ.injective_mod
  have hinv := key x⁻¹
  rw [inv_inv] at hinv
  rw [hinv, key]
  constructor
  · rintro ⟨y, hy, he, hr⟩
    rcases elementClass_eq_iff.1 he with h | h
    · exact .inr ⟨fun h1 => hy (isConj_one_left.1 (h1 ▸ h)), hr.of_isConj (M.isConj_elt_iff.2 h)⟩
    · exact .inl ⟨fun h1 => hy (isConj_one_left.1 (h1 ▸ h)), hr.of_isConj (M.isConj_elt_iff.2 h)⟩
  · rintro (⟨h, hr⟩ | ⟨h, hr⟩)
    exacts [⟨_, h, elementClass_inv x, hr⟩, ⟨_, h, rfl, hr⟩]

end Published2.Links.ClosedMarking
