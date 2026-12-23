/-
Decorated surfaces that are cut twice, and two cuts made one after the other.
-/
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutAlong
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutTwiceExists

/-!
# Cutting a surface twice

A decorated surface that is cut along circles, and then along the rims of the lower hemispheres, is
the disjoint union of the surface that is left by `DefectTQFT.FRS.CapPairs` and of the spheres.  A
surface can be cut twice whenever it can be cut.

## Main results

* `FurtherNotions.SurfaceGluing.CutAlongCircles.exists_diffeomorph_over`: cuts of diffeomorphic
  surfaces are diffeomorphic.
* `DefectTQFT.FRS.CapPairs.exists_diffeomorph_sum`: two cuts made one after the other.
* `DefectTQFT.FRS.CapPairs.exists_diffeomorph`: what is left is unique.
* `DefectTQFT.FRS.CapPairs.exists_iff`: when a surface can be cut twice.
-/

open AlgebraicTopology BordismB CategoryTheory DGGPR Manifold Set
open DefectTQFT.RoundSphere (S2)
open FurtherTheory.FRSGluing (halfTurn_mem_polarCap mem_polarCap_of_abs mem_polarCap_of_nonneg)
open scoped ContDiff

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E E' S S' Γ Γ' M : DecoratedSurface C} {ι : Type} {ε : ℝ} {U U' : ι → C}

namespace FurtherNotions.SurfaceGluing.CutAlongCircles

variable {f : ι → S2 → E.surface.carrier} {f' : ι → S2 → E'.surface.carrier}

/-- What is left of a cut surface keeps its marked points. -/
theorem hasMark_rest (K : CutAlongCircles E f ε U Γ) {x : E.surface.carrier} {s : Bool}
    {v : EuclideanSpace ℝ (Fin 2)} {V : C} (h : HasMark E x s v V) :
    HasMark Γ (K.rest x) s (mfderiv (𝓡 2) (𝓡 2) K.rest x v) V := by
  obtain ⟨m, hm, rfl, rfl, rfl, c, hc, hv⟩ := h
  have h := K.marks_old m hm
  rw [hv] at h
  refine (hasMark_smul_iff hc).1 ?_
  exact (congrArg (fun w => HasMark Γ (K.rest m.pt) m.positive w m.colour)
    (map_smul (mfderiv (𝓡 2) (𝓡 2) K.rest m.pt) c v)).mp h

/-- **Cuts of diffeomorphic surfaces are diffeomorphic**: a diffeomorphism which keeps the
orientation, the marked points, the Lagrangian subspace and the annuli about the circles extends to
one of the surfaces after the cuts. -/
theorem exists_diffeomorph_over (K : CutAlongCircles E f ε U Γ) (K' : CutAlongCircles E' f' ε U Γ')
    (φ : E.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.surface.carrier)
    (ho : E.surface.orientation.Preserves E'.surface.orientation φ)
    (hm : ∀ x s v V, HasMark E' (φ x) s (mfderiv (𝓡 2) (𝓡 2) φ x v) V ↔ HasMark E x s v V)
    (hL : ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨φ, φ.continuous⟩ a ∈ E.lagrangian ↔
      a ∈ E'.lagrangian)
    (hf : ∀ i u, |height u| < ε → φ (f i u) = f' i u) :
    ∃ g : Γ.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Γ'.surface.carrier,
      Γ.surface.orientation.Preserves Γ'.surface.orientation g ∧
      (∀ x ∉ equators f, g (K.rest x) = K'.rest (φ x)) ∧
      (∀ i b, ∀ u ∈ polarCap ε b, g (K.cap i b u) = K'.cap i b u) ∧
      (∀ x s v V, HasMark Γ' (g x) s (mfderiv (𝓡 2) (𝓡 2) g x v) V ↔ HasMark Γ x s v V) ∧
      ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩ a ∈ Γ.lagrangian ↔
        a ∈ Γ'.lagrangian := by
  let P := equivSurfaceCut K
  let P' := equivSurfaceCut K'
  have h₀ : ∀ i u, height u = 0 → φ (f i u) = f' i u := fun i u hu =>
    hf i u ((abs_eq_zero.2 hu).trans_lt K.width.1)
  have h₁ : ∀ i u, height u = 0 → φ.symm (f' i u) = f i u := fun i u hu =>
    φ.symm_apply_eq.2 (h₀ i u hu).symm
  have hM : (pullPieces P.toPieces P'.toPieces φ ho hf).IsMarked (! ·) fun i _ => U i :=
    { notMem := K.marks_notMem
      old := fun m hmm => by
        have h₂ := (hm m.pt m.positive m.vec m.colour).2
          ⟨m, hmm, rfl, rfl, rfl, 1, one_pos, (one_smul _ _).symm⟩
        have h₃ : φ m.pt ∉ equators f' := map_notMem_equators φ.injective h₀ (K.marks_notMem m hmm)
        have h₄ := mfderiv_comp m.pt ((K'.rest_oriented _ h₃).1.mdifferentiableAt (by simp))
          (φ.mdifferentiable (by simp) m.pt)
        exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
          HasMark Γ' (K'.rest (φ m.pt)) m.positive (A m.vec) m.colour) h₄).mpr (hasMark_rest K' h₂)
      new := K'.marks_new
      only := fun m hmm => by
        refine (K'.marks_only m hmm).imp_left ?_
        rintro ⟨m', hm', h⟩
        obtain ⟨x, hx⟩ := φ.surjective m'.pt
        obtain ⟨v, hv⟩ := (φ.mfderivToContinuousLinearEquiv (by simp) x).surjective m'.vec
        obtain ⟨n, hn, rfl, -⟩ := (hm x _ v _).1 ⟨m', hm', hx.symm, rfl, rfl, 1, one_pos,
          hv.symm.trans (one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm⟩
        exact ⟨n, hn, h.trans (congrArg K'.rest hx.symm)⟩ }
  obtain ⟨g, hg, hr, hc, hgm⟩ := exists_diffeomorph_pieces P.isMarked hM
  refine ⟨g, hg, hr, hc, hgm, map_mem_lagrangian_iff g (fun a => ?_) fun a => ?_⟩
  · exact map_mem_lagrangian P P' (φ := ⟨φ, φ.continuous⟩) (h := ⟨g, g.continuous⟩) h₀
      (fun x => map_notMem_equators φ.injective h₀) hr hc fun a => (hL a).2
  · refine map_mem_lagrangian P' P (φ := ⟨φ.symm, φ.symm.continuous⟩)
      (h := ⟨g.symm, g.symm.continuous⟩) h₁ (fun x => map_notMem_equators φ.symm.injective h₁)
      (fun x hx => g.symm_apply_eq.2 ((hr _ (map_notMem_equators φ.symm.injective h₁ hx)).trans
        (congrArg K'.rest (φ.apply_symm_apply x))).symm)
      (fun i b u hu => g.symm_apply_eq.2 (hc i b u hu).symm) fun a ha => (hL _).1 ?_
    have e : (⟨φ.symm, φ.symm.continuous⟩ : C(_, _)).comp ⟨φ, φ.continuous⟩ = .id _ :=
      ContinuousMap.ext φ.symm_apply_apply
    rwa [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, e, singularCohomologyB.map_id]

end FurtherNotions.SurfaceGluing.CutAlongCircles

namespace DefectTQFT.FRS.CapPairs

open FurtherNotions.SurfaceGluing FurtherNotions.SurfaceGluing.CutAlongCircles

/-- **Cutting twice is cutting, and cutting again.**  Let `E` be cut along the circles of `P`, and
the result along the rims of the lower hemispheres, turned by `(x, y, z) ↦ (-x, y, -z)`, in any way.
Then the result is the disjoint union of `S` and the spheres of `P`, up to a diffeomorphism which
matches what is left of `E`, all hemispheres, the marked points and the Lagrangian subspaces. -/
theorem exists_diffeomorph_sum (P : @CapPairs C _ _ _ E ι ε U U' S)
    (K : CutAlongCircles E P.circle ε U M)
    (L : CutAlongCircles M (fun i u => K.cap i false (halfTurn u)) ε U' Γ) :
    ∃ g : Γ.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S.sum P.spheres).surface.carrier,
      Γ.surface.orientation.Preserves (S.sum P.spheres).surface.orientation g ∧
      (∀ x ∉ equators P.circle, g (L.rest (K.rest x)) = Sum.inl (P.rest x)) ∧
      (∀ i, ∀ u ∈ polarCap ε true, g (L.rest (K.cap i true u)) = Sum.inl (P.cap i true u)) ∧
      (∀ i, ∀ u ∈ polarCap ε false, g (L.cap i true (halfTurn u)) = Sum.inl (P.cap i false u)) ∧
      (∀ i u, height u < 0 → g (L.rest (K.cap i false u)) = Sum.inr (P.sphere i u)) ∧
      (∀ i u, -ε < height u → g (L.cap i false (halfTurn u)) = Sum.inr (P.sphere i u)) ∧
      (∀ x s v V, HasMark (S.sum P.spheres) (g x) s (mfderiv (𝓡 2) (𝓡 2) g x v) V ↔
        HasMark Γ x s v V) ∧
      ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩ a ∈ Γ.lagrangian ↔
        a ∈ (S.sum P.spheres).lagrangian := by
  obtain ⟨φ, ho, hr, hc, hm, hL⟩ := K.exists_diffeomorph P.first
  have hf : ∀ i u, |height u| < ε → φ (K.cap i false (halfTurn u)) =
      P.first.cap i false (halfTurn u) := fun i u hu =>
    hc i false _ (halfTurn_mem_polarCap (b := true) (mem_polarCap_of_abs hu))
  obtain ⟨g, hg, hgr, hgc, hgm, hgL⟩ := L.exists_diffeomorph_over P.second φ ho hm hL hf
  have key : ∀ {y z}, φ y = z → z ∉ equators (fun i u => P.first.cap i false (halfTurn u)) →
      g (L.rest y) = P.second.rest z := fun {y z} hy hz => by
    subst hy
    refine hgr y ?_
    rw [← φ.symm_apply_apply y]
    exact map_notMem_equators φ.symm.injective (fun i u hu => φ.symm_apply_eq.2
      (hf i u ((abs_eq_zero.2 hu).trans_lt K.width.1)).symm) hz
  refine ⟨g, hg, fun x hx => ?_, fun i u hu => ?_, fun i u hu => ?_, fun i u hu => ?_,
    fun i u hu => ?_, hgm, hgL⟩
  · exact (key (hr x hx) (P.toTwiceCut.rest_notMem hx)).trans (P.second_rest x hx)
  · exact (key (hc i true u hu) (P.toTwiceCut.upper_notMem hu)).trans (P.second_upper i u hu)
  · exact (hgc i true _ (halfTurn_mem_polarCap hu)).trans (P.second_lower i u hu)
  · have hu' : u ∈ polarCap ε false := mem_polarCap_of_nonneg K.width.1
      (show 0 ≤ side false * height u by simpa [side] using hu.le)
    exact (key (hc i false u hu') (P.toTwiceCut.lower_notMem hu' hu.ne)).trans
      (P.second_south i u hu)
  · have hu' : u ∈ polarCap ε true := by simpa [polarCap, side] using hu
    exact (hgc i false _ (halfTurn_mem_polarCap hu')).trans (P.second_north i u hu)

/-- **What is left is determined by the circles**, up to a diffeomorphism which matches the old
piece, the hemispheres, the marked points and the Lagrangian subspaces. -/
theorem exists_diffeomorph (P : @CapPairs C _ _ _ E ι ε U U' S)
    (P' : @CapPairs C _ _ _ E ι ε U U' S') (h : P.circle = P'.circle) :
    ∃ g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier,
      S.surface.orientation.Preserves S'.surface.orientation g ∧
      (∀ x ∉ equators P.circle, g (P.rest x) = P'.rest x) ∧
      (∀ i b, ∀ u ∈ polarCap ε b, g (P.cap i b u) = P'.cap i b u) ∧
      (∀ x s v V, HasMark S' (g x) s (mfderiv (𝓡 2) (𝓡 2) g x v) V ↔ HasMark S x s v V) ∧
      ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩ a ∈ S.lagrangian ↔
        a ∈ S'.lagrangian := by
  obtain ⟨f, middle, first, spheres, second, rest, cap, sphere, h₁, h₂, h₃, h₄, h₅⟩ := P'
  obtain rfl : P.circle = f := h
  exact exists_diffeomorph_twiceCut P.toTwiceCut
    (toTwiceCut ⟨P.circle, middle, first, spheres, second, rest, cap, sphere, h₁, h₂, h₃, h₄, h₅⟩)

/-- **When a decorated surface can be cut twice**: whenever it can be cut along the circles. -/
theorem exists_iff {f : ι → S2 → E.surface.carrier} :
    (∃ S, ∃ P : @CapPairs C _ _ _ E ι ε U U' S, P.circle = f) ↔
      ∃ Γ, Nonempty (CutAlongCircles E f ε U Γ) := by
  constructor
  · rintro ⟨S, P, rfl⟩
    exact ⟨P.middle, ⟨P.first⟩⟩
  · rintro ⟨Γ, ⟨K⟩⟩
    have := (equivSurfaceCut K).toPieces.finite_index
    obtain ⟨H, sphere, hs⟩ := exists_isSpheres U U'
    obtain ⟨S, T, -⟩ := exists_twiceCut_of_pieces (equivSurfaceCut K).toPieces K.marks_notMem
      Γ.isLagrangian hs
    exact ⟨S, .ofTwiceCut T, rfl⟩

end DefectTQFT.FRS.CapPairs

end
