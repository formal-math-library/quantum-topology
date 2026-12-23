/-
Surfaces can be cut along every finite family of disjoint circles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Surface
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.FurtherNotions.SurfaceGluing.RoundCut
import Canon.Manifold.Orientation.ModelChange

/-!
# Surfaces can be cut along circles

## Main results

* `FurtherNotions.SurfaceGluing.exists_cutPieces`: a closed oriented surface can be cut along every
  finite family of disjoint circles with collars.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (CutSurface nonempty_cutSurface pole side)
open DefectTQFT.RoundSphere (S2)
open FurtherTheory.FRSGluing FurtherNotions.FRSGluing
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

variable {M : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier} {ε : ℝ}

/-- A surface cut along no circle is the surface. -/
def uncut [IsEmpty ι] (f : ι → S2 → M.carrier) (hε : 0 < ε ∧ ε < 1) : CutPieces f ε M where
  finite_index := inferInstance
  width := hε
  collar_oriented i := isEmptyElim i
  collar_injective i := isEmptyElim i
  rest := id
  cap i := isEmptyElim i
  rest_oriented x _ := isOrientedAt_id x
  rest_injOn := Function.injective_id.injOn
  cap_oriented i := isEmptyElim i
  cap_injective i := isEmptyElim i
  overlap _ _ i := isEmptyElim i
  cover y := Or.inl ⟨y, fun h => isEmptyElim (mem_equators_iff.1 h).choose, rfl⟩

/-- **A surface can be cut along every finite family of disjoint circles.** -/
theorem exists_cutPieces [Finite ι] (hε : 0 < ε ∧ ε < 1)
    (ho : ∀ i u, |height u| < ε →
      IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := M) (f i) u)
    (hi : ∀ i j u v, |height u| < ε → |height v| < ε → f i u = f j v → i = j ∧ u = v) :
    ∃ N, Nonempty (CutPieces f ε N) := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · exact ⟨M, ⟨uncut f hε⟩⟩
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let e := OverHalfSpace.diffeomorph 2 M.carrier ∞
  let e' := OverHalfSpace.diffeomorph 2 S2 ∞
  let _ := copiesChartedSpace ι (EuclideanHalfSpace 2) (OverHalfSpace 2 S2)
  have : IsManifold (𝓡∂ 2) ∞ (ι × OverHalfSpace 2 S2) := isManifold_copies
  have : IsManifold (𝓡∂ 2) 1 (ι × OverHalfSpace 2 S2) := isManifold_copies
  let oX := OverHalfSpace.orientation 2 M.orientation
  let oS := OverHalfSpace.orientation 2 (ClosedOrientedManifold.sphere 2).orientation
  let oP : Manifold.Orientation (𝓡∂ 2) (ι × OverHalfSpace 2 S2) :=
    oS.comap Prod.snd contMDiff_snd_copies fun p =>
      (isLocalDiffeomorphAt_snd_copies p).bijective_mfderiv one_ne_zero
  let F : ι × OverHalfSpace 2 S2 → OverHalfSpace 2 M.carrier := fun p => e (f p.1 (e'.symm p.2))
  let h : ι × OverHalfSpace 2 S2 → ℝ := fun p => height (e'.symm p.2)
  have hh : Continuous h := continuous_height.comp (e'.symm.continuous.comp continuous_snd)
  have hF : ∀ p, |h p| < ε →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ F p ∧ oP.PreservesAt oX F p := by
    rintro ⟨i, x⟩ hp
    obtain ⟨u, rfl⟩ := e'.surjective x
    have hu : |height u| < ε := by simpa [h] using hp
    have hl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (f i) u :=
      CutPieces.isLocalDiffeomorphAt_of_isOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := M)
        (((isOpen_lt continuous_height.abs continuous_const).eventually_mem hu).mono
          fun v hv => ho i v hv)
    have he : F =ᶠ[𝓝 (i, e' u)] (e ∘ f i ∘ e'.symm) ∘ Prod.snd := by
      filter_upwards [(continuous_fst.tendsto (i, e' u)).eventually
        ((isOpen_discrete {i}).mem_nhds rfl)] with q hq
      obtain rfl : q.1 = i := hq
      rfl
    have hl' : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (e ∘ f i ∘ e'.symm) (e' u) := by
      refine ((e'.symm.isLocalDiffeomorph (e' u)).comp (𝓡 2) M.carrier ?_).comp (𝓡∂ 2) _
        (e.isLocalDiffeomorph _)
      rwa [e'.symm_apply_apply]
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((isLocalDiffeomorphAt_snd_copies (i, e' u)).comp (𝓡∂ 2) _ hl') he.symm, ?_⟩
    refine Orientation.PreservesAt.congr_of_eventuallyEq ?_ he.symm
    have h1 : oS.PreservesAt (ClosedOrientedManifold.sphere 2).orientation e'.symm (e' u) :=
      ModelChange.preserves_equiv_symm (contMDiffOn_expChart 2 1) (contMDiffOn_expChart_symm 2 1)
        _ _
    have h2 : M.orientation.PreservesAt oX e (f i u) :=
      ModelChange.preserves_equiv (contMDiffOn_expChart 2 1) (contMDiffOn_expChart_symm 2 1) _ _
    have h3 : (ClosedOrientedManifold.sphere 2).orientation.PreservesAt oX (e ∘ f i) u :=
      h2.comp (ho i u hu).2 (e.mdifferentiable (by simp) _) (hl.mdifferentiableAt (by simp))
    have h4 : oS.PreservesAt oX ((e ∘ f i) ∘ e'.symm) (e' u) := by
      refine Orientation.PreservesAt.comp ?_ h1 ?_ (e'.symm.mdifferentiable (by simp) _)
      · rwa [e'.symm_apply_apply]
      · rw [e'.symm_apply_apply]
        exact (e.mdifferentiable (by simp) _).comp u (hl.mdifferentiableAt (by simp))
    exact Orientation.PreservesAt.comp (f := Prod.snd) h4 (Orientation.preserves_comap oS _ _ _ _)
      (hl'.mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_snd_copies (k := ∞) (i, e' u)).mdifferentiableAt (by simp))
  have hinj : InjOn F {p | |h p| < ε} := by
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy hxy
    obtain ⟨rfl, h2⟩ := hi _ _ _ _ hx hy (e.injective hxy)
    exact Prod.ext rfl (e'.symm.injective h2)
  have hne : ∃ p, -ε < h p ∧ h p < 0 := by
    obtain ⟨w, hw⟩ : ∃ w : S2, height w = 0 := by
      refine ⟨DefectTQFT.RoundSphere.ofSpace (1, 0, 0), ?_⟩
      rw [height, spacePoint_ofSpace_of_sqLength (by
        norm_num [DefectTQFT.RoundSphere.sqLength])]
    obtain ⟨v, hv, hv'⟩ := exists_tendsto_of_height_eq_zero hw true
    have h1 := (continuous_height.tendsto w).comp hv
    rw [hw] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (Ioi_mem_nhds (neg_lt_zero.2 hε.1))).exists
    refine ⟨(i₀, e' (v n)), ?_⟩
    have h2 := hv' n
    simp only [h, e'.symm_apply_apply]
    exact ⟨hn, by simpa [side] using h2⟩
  obtain ⟨Y⟩ := nonempty_cutSurface oX oP hε.1 hh hF hinj hne
  have hZ : ∀ {x}, x ∉ equators f → e x ∉ F '' {p | h p = 0} := by
    rintro x hx ⟨⟨i, y⟩, hy, hxy⟩
    exact hx (mem_equators_iff.2 ⟨i, e'.symm y, hy, e.injective hxy⟩)
  have hcap : ∀ {i b u}, u ∈ polarCap ε b → -ε < side b * h (i, e' u) := fun {i b u} hu => by
    show -ε < side b * height (e'.symm (e' u))
    rwa [e'.symm_apply_apply]
  have : BoundarylessManifold (𝓡∂ 2) Y.carrier := ⟨fun y => by
    rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
    · exact ((Y.rest_spec x hx).1.isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint
    · exact ((Y.cap_spec b p hp).1.isInteriorPoint_iff (by simp)).1
        (((isLocalDiffeomorphAt_snd_copies (k := ∞) p).isInteriorPoint_iff (by simp)).2
          BoundarylessManifold.isInteriorPoint)⟩
  let k := OverEuclidean.diffeomorph 2 Y.carrier ∞
  let N : ClosedOrientedManifold 2 :=
    { carrier := OverEuclidean 2 Y.carrier
      orientation := OverEuclidean.orientation 2 Y.orientation }
  refine ⟨N, ⟨{
    finite_index := inferInstance
    width := hε
    collar_oriented := ho
    collar_injective := hi
    rest := fun x => k (Y.rest (e x))
    cap := fun i b u => k (Y.cap b (i, e' u))
    rest_oriented := fun x hx => ?_
    rest_injOn := fun x hx y hy hxy => e.injective
      (Y.rest_injOn (hZ hx) (hZ hy) (k.injective hxy))
    cap_oriented := fun i b u hu => ?_
    cap_injective := fun i j b c u hu v hv huv => by
      obtain ⟨h1, h2⟩ := Y.cap_injective _ _ _ _ (hcap hu) (hcap hv) (k.injective huv)
      exact ⟨congrArg Prod.fst h2, h1, e'.injective (congrArg Prod.snd h2)⟩
    overlap := fun x hx i b u hu => by
      refine (k.injective.eq_iff.trans (Y.overlap _ (hZ hx) b _ (hcap hu))).trans ?_
      simp [h, F]
    cover := fun y => by
      obtain ⟨y, rfl⟩ := k.surjective y
      rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, ⟨i, p⟩, hp, rfl⟩
      · refine Or.inl ⟨e.symm x, fun h0 => hx ?_, congrArg (k ∘ Y.rest) (e.apply_symm_apply x)⟩
        obtain ⟨i, u, hu, hux⟩ := mem_equators_iff.1 h0
        refine ⟨(i, e' u), by simpa [h] using hu, ?_⟩
        simp [F, hux]
      · exact Or.inr ⟨i, b, e'.symm p, hp,
          congrArg (fun p => k (Y.cap b (i, p))) (e'.apply_symm_apply p)⟩ }⟩⟩
  · have h1 := Y.rest_spec _ (hZ hx)
    refine ⟨(k.contMDiff _).comp x (h1.1.contMDiffAt.comp x (e.contMDiff x)), ?_⟩
    have h2 : M.orientation.PreservesAt oX e x :=
      ModelChange.preserves_equiv (contMDiffOn_expChart 2 1) (contMDiffOn_expChart_symm 2 1) _ _
    have h3 : Y.orientation.PreservesAt N.orientation k (Y.rest (e x)) :=
      ModelChange.preserves_equiv (contMDiffOn_halfSpaceInterior 2 1)
        (contMDiffOn_halfSpaceInterior_symm 2 1) _ _
    have h4 : M.orientation.PreservesAt Y.orientation (Y.rest ∘ e) x :=
      h1.2.comp h2 (h1.1.mdifferentiableAt (by simp)) (e.mdifferentiable (by simp) _)
    exact Orientation.PreservesAt.comp (g := k) (f := Y.rest ∘ e) h3 h4
      (k.mdifferentiable (by simp) _)
      ((h1.1.mdifferentiableAt (by simp)).comp x (e.mdifferentiable (by simp) _))
  · have h1 := Y.cap_spec b _ (hcap (i := i) hu)
    have hc := isLocalDiffeomorphAt_copy (I := 𝓡∂ 2) (k := ∞) i (e' u)
    refine ⟨(k.contMDiff _).comp u (h1.1.contMDiffAt.comp u
      (hc.contMDiffAt.comp u (e'.contMDiff u))), ?_⟩
    have h2 : (ClosedOrientedManifold.sphere 2).orientation.PreservesAt oS e' u :=
      ModelChange.preserves_equiv (contMDiffOn_expChart 2 1) (contMDiffOn_expChart_symm 2 1) _ _
    have h3 : Y.orientation.PreservesAt N.orientation k (Y.cap b (i, e' u)) :=
      ModelChange.preserves_equiv (contMDiffOn_halfSpaceInterior 2 1)
        (contMDiffOn_halfSpaceInterior_symm 2 1) _ _
    have h4 : oS.PreservesAt oP (fun x => (i, x)) (e' u) :=
      Orientation.PreservesAt.of_comp_left (g := Prod.snd) (Orientation.preserves_comap oS _ _ _ _)
        (Orientation.preservesAt_id _ _)
        ((isLocalDiffeomorphAt_snd_copies (k := ∞) (i, e' u)).mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))
    have h5 : (ClosedOrientedManifold.sphere 2).orientation.PreservesAt oP (fun u => (i, e' u)) u :=
      h4.comp h2 (hc.mdifferentiableAt (by simp)) (e'.mdifferentiable (by simp) _)
    have hd : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun u => (i, e' u)) u :=
      (hc.mdifferentiableAt (by simp)).comp u (e'.mdifferentiable (by simp) _)
    have h6 : (ClosedOrientedManifold.sphere 2).orientation.PreservesAt Y.orientation
        (fun u => Y.cap b (i, e' u)) u :=
      Orientation.PreservesAt.comp (g := Y.cap b) (f := fun u => (i, e' u)) h1.2 h5
        (h1.1.mdifferentiableAt (by simp)) hd
    have h7 : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun u => Y.cap b (i, e' u)) u :=
      MDifferentiableAt.comp (g := Y.cap b) (f := fun u => (i, e' u)) u
        (h1.1.mdifferentiableAt (by simp)) hd
    exact Orientation.PreservesAt.comp (g := k) (f := fun u => Y.cap b (i, e' u)) h3 h6
      (k.mdifferentiable (by simp) _) h7

section Marked

variable {C : Type u} {E : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {N : ClosedOrientedManifold 2} (K : CutPieces (M := E.surface) f ε N)

/-- The framings at the poles of the hemispheres do not vanish. -/
theorem poleVec_cap_ne_zero (i : ι) (b : Bool) : poleVec (M := N) (K.cap i b) b ≠ 0 := by
  have hl := K.isLocalDiffeomorphAt_cap (i := i) (pole_mem_polarCap K.width.1 b)
  have h0 : poleVec (M := ClosedOrientedManifold.sphere 2) id b ≠ 0 := fun h0 => by
    obtain ⟨m, -, -, -, -, c, -, hv⟩ := hasMark_poleSphere (s := id) (c := id) b
    exact m.vec_ne_zero (hv.trans ((congrArg (c • ·) h0).trans (smul_zero c)))
  intro h
  have h1 := mfderiv_poleVec (M := ClosedOrientedManifold.sphere 2) (N := N) (g := id) (b := b)
    (hl.mdifferentiableAt (by simp)) mdifferentiableAt_id
  exact h0 ((hl.bijective_mfderiv (by simp)).injective
    ((h1.trans h).trans (map_zero _).symm))

variable (hE : ∀ m ∈ E.marks, m.pt ∉ equators f) (positive : Bool → Bool) (colour : ι → Bool → C)
  {L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)} (hL : N.IsLagrangianB L)

/-- The cut surface with its marked points and any Lagrangian subspace. -/
def marked : DecoratedSurface C where
  surface := N
  lagrangian := L
  isLagrangian := hL
  marks := range (fun m : E.marks =>
      { pt := K.rest m.1.pt
        positive := m.1.positive
        vec := mfderiv (𝓡 2) (𝓡 2) K.rest m.1.pt m.1.vec
        vec_ne_zero := fun h => m.1.vec_ne_zero ((K.rest_oriented _
          (hE _ m.2)).2.bijective_mfderiv.injective (h.trans (map_zero _).symm))
        colour := m.1.colour }) ∪
    range fun p : ι × Bool =>
      { pt := K.cap p.1 p.2 (DefectTQFT.RoundSphere.ofSpace (pole p.2))
        positive := positive p.2
        vec := poleVec (M := N) (K.cap p.1 p.2) p.2
        vec_ne_zero := poleVec_cap_ne_zero K p.1 p.2
        colour := colour p.1 p.2 }
  finite_marks := by
    have := E.finite_marks.to_subtype
    have := K.finite_index
    exact (finite_range _).union (finite_range _)
  injOn_pt := by
    have hp := pole_mem_polarCap K.width.1
    have hne : ∀ (m : E.marks) (i : ι) (b : Bool),
        K.rest m.1.pt ≠ K.cap i b (DefectTQFT.RoundSphere.ofSpace (pole b)) := fun m i b =>
      K.rest_ne_cap (hE _ m.2) (by rw [height_pole]; cases b <;> norm_num [side])
    rintro _ (⟨m, rfl⟩ | ⟨p, rfl⟩) _ (⟨m', rfl⟩ | ⟨p', rfl⟩) h
    · rw [Subtype.ext (E.injOn_pt m.2 m'.2 (K.rest_injOn (hE _ m.2) (hE _ m'.2) h))]
    · exact absurd h (hne m _ _)
    · exact absurd h.symm (hne m' _ _)
    · obtain ⟨h1, h2, -⟩ := K.cap_injective _ _ _ _ _ (hp _) _ (hp _) h
      rw [Prod.ext h1 h2]

theorem isMarked_marked :
    CutPieces.IsMarked (E := E) (Γ := marked K hE positive colour hL) K positive colour where
  notMem := hE
  old m h := ⟨_, Or.inl ⟨⟨m, h⟩, rfl⟩, rfl, rfl, rfl, 1, one_pos, (one_smul _ _).symm⟩
  new i b := ⟨_, Or.inr ⟨(i, b), rfl⟩, rfl, rfl, rfl, 1, one_pos, (one_smul _ _).symm⟩
  only := by
    rintro _ (⟨m, rfl⟩ | ⟨p, rfl⟩)
    · exact Or.inl ⟨m.1, m.2, rfl⟩
    · exact Or.inr ⟨p.1, p.2, rfl⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The same cobordism out of the cut surface with another Lagrangian subspace. -/
def relagrange (P : DecoratedCobordism (marked K hE positive colour hL) E)
    {L' : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)} (hL' : N.IsLagrangianB L') :
    DecoratedCobordism (marked K hE positive colour hL') E where
  toBordismB := P.toBordismB
  graph := { P.graph with }
  weight := P.weight

include K hE hL in
/-- **A decorated surface can be cut along circles**, if the underlying surface can. -/
theorem exists_surfaceCut (U : ι → C) : ∃ Γ, Nonempty (SurfaceCut E f ε U Γ) := by
  obtain ⟨P, proj, h⟩ := exists_isCobordism (isMarked_marked K hE (! ·) (fun i _ => U i) hL)
  obtain ⟨β, hβ, -⟩ := id hL
  obtain ⟨β', hβ', hβL⟩ := E.isLagrangian
  have hL' : N.IsLagrangianB (P.toBordismB.pullLagrangian E.lagrangian) :=
    ⟨β, hβ, P.toBordismB.isLagrangianB_pullLagrangian hβ hβ' hβL⟩
  have h' : CutPieces.IsCobordism (E := E) (Γ := marked K hE _ _ hL') K
      (relagrange K hE _ _ _ P hL') proj := { h with }
  exact ⟨_, ⟨.ofPieces _ _ _ (isMarked_marked K hE _ _ hL') h' rfl⟩⟩

end Marked

end FurtherNotions.SurfaceGluing

end
