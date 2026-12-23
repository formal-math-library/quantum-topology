/-
Hypercoverings with a given semi-simplicial variety as a summand.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cover.SmoothCover
import Canon.Lemmas.FurtherNotions.WeightFiltration.RegularSpace.Basic

/-!
# Extensions to hypercoverings

Every truncated semi-simplicial smooth projective variety over a space `T` has an extension that is
a hypercovering of `T`.  Its new points are chosen level by level: they cover the variety of the
families of points of the level before that are to be the faces of a point.

## Main results

* `FurtherNotions.WeightFiltration.RegularSpace.exists_extension`
-/

open FurtherTheory Module Module.Grassmannian Set Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {m : ℕ}

/-- The new points of one level of an extension of `R`, with the set of the families of points of
the whole that are to be the faces of a point of the next level. -/
structure ExtensionLevel (R : SmoothTruncation pointPair m) (p : ℕ) (hp : p < m) where
  /-- The new points. -/
  obj : SmoothProjectiveVariety
  /-- The families that are to be the faces of a point. -/
  matching : Set (Fin (p + 2) → (sum obj (R.obj ⟨p, hp⟩)).points)
  isClosedLocus : IsClosedLocus (fun _ => sum obj (R.obj ⟨p, hp⟩)) matching

namespace ExtensionLevel

variable {R : SmoothTruncation pointPair m} {p : ℕ} (hp : p + 1 < m)

/-- The new points of the level over the level `s`, with their faces. -/
structure Next (s : ExtensionLevel R p (Nat.lt_of_succ_lt hp)) where
  /-- The next level. -/
  next : ExtensionLevel R (p + 1) hp
  /-- The faces of the new points. -/
  face : Fin (p + 2) → next.obj.points → (sum s.obj (R.obj ⟨p, Nat.lt_of_succ_lt hp⟩)).points
  isRegular_face : ∀ i, IsRegularPairMap _ _ (face i)
  mem_matching : ∀ y, y ∈ next.matching ↔ ∀ i j : Fin (p + 2), i ≤ j →
    sumElim (face i) (fun x => sumInr _ _ (R.face p hp i x)) (y j.succ) =
      sumElim (face j) (fun x => sumInr _ _ (R.face p hp j x)) (y i.castSucc)
  face_mem : ∀ x, (fun i => face i x) ∈ s.matching
  exists_face_eq : ∀ y ∈ s.matching, ∃ x, ∀ i, face i x = y i

/-- There are new points over every level. -/
theorem nonempty_next (s : ExtensionLevel R p (Nat.lt_of_succ_lt hp)) : Nonempty (Next hp s) := by
  obtain ⟨S, d, hd, -, hrange⟩ := s.isClosedLocus.exists_cover
  let F (i : Fin (p + 2)) := sumElim (d i) fun x => sumInr s.obj _ (R.face p hp i x)
  have hF i : IsRegularPairMap _ _ (F i) := isRegularPairMap_sumElim (hd i)
    (isRegularPairMap_comp (isRegularPairMap_sumHomeo_inr _ _) (R.isRegular_face p hp i))
  let t : ExtensionLevel R (p + 1) hp :=
    { obj := S
      matching := {y | ∀ i j : Fin (p + 2), i ≤ j → F i (y j.succ) = F j (y i.castSucc)}
      isClosedLocus := by
        convert isClosedLocus_iInter fun i : Fin (p + 2) => isClosedLocus_iInter
          fun j : Fin (p + 2) => isClosedLocus_iInter fun _ : i ≤ j =>
            isClosedLocus_eq (X := fun _ => sum S (R.obj ⟨p + 1, hp⟩)) j.succ i.castSucc (hF i)
              (hF j) using 1
        ext y
        simp only [mem_iInter]
        rfl }
  exact ⟨t, d, hd, fun y => Iff.rfl, fun x => hrange ▸ mem_range_self x, fun y hy => by
    rw [← hrange] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, fun i => rfl⟩⟩

end ExtensionLevel

namespace RegularSpace

variable {T : Type} [TopologicalSpace T] (𝓡 : RegularSpace T)

/-- **Every semi-simplicial variety over `T` is a summand of a hypercovering.** -/
theorem exists_extension {R : SmoothTruncation pointPair m} {η : (levelSpace R).Augmentation T}
    (hη : ∀ h, 𝓡.IsRegular (η.toFun h)) :
    ∃ (E : Extension R) (ε : (levelSpace E.total).Augmentation T), (∀ h, 𝓡.IsRegular (ε.toFun h)) ∧
      ε.IsHypercovering ∧ ε.comp E.incl.levelSpaceHom = η := by
  obtain ⟨S, ε₀, hε₀, hsurj⟩ := 𝓡.exists_surjective
  have hreg h : 𝓡.IsRegular (sumElim ε₀ (η.toFun h)) := 𝓡.isRegular_sumElim hε₀ (hη h)
  let s : ∀ p (hp : p < m), ExtensionLevel R p hp := Nat.rec
    (fun h => ⟨S, {y | sumElim ε₀ (η.toFun h) (y 0) = sumElim ε₀ (η.toFun h) (y 1)},
      𝓡.isClosedLocus_eq 0 1 (hreg h) (hreg h)⟩) fun _ ih hp =>
        (Classical.choice (ExtensionLevel.nonempty_next hp (ih (Nat.lt_of_succ_lt hp)))).next
  let n : ∀ p (hp : p + 1 < m), ExtensionLevel.Next hp (s p (Nat.lt_of_succ_lt hp)) := fun p hp =>
    Classical.choice (ExtensionLevel.nonempty_next hp (s p (Nat.lt_of_succ_lt hp)))
  let E : Extension R :=
    { obj := fun p hp => (s p hp).obj
      face := fun p hp => (n p hp).face
      isRegular_face := fun p hp => (n p hp).isRegular_face
      face_face := fun p hp i j hij x =>
        ((n p (Nat.lt_of_succ_lt hp)).mem_matching _).1 ((n (p + 1) hp).face_mem x) i j hij }
  let ε : (levelSpace E.total).Augmentation T :=
    { toFun := fun h => ⟨sumElim ε₀ (η.toFun h), 𝓡.continuous (hreg h)⟩
      toFun_face := fun h x => by
        obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := sum_cases x
        · exact (congrArg _ (sumElim_inl _ _ x)).trans (((n 0 h).face_mem x).trans
            (congrArg _ (sumElim_inl _ _ x)).symm)
        · have key i : sumElim ε₀ (η.toFun (Nat.lt_of_succ_lt h)) (E.totalFace 0 h i
              (sumInr _ _ x)) = η.toFun (Nat.lt_of_succ_lt h) (R.face 0 h i x) :=
            (congrArg _ (sumElim_inr _ _ x)).trans (sumElim_inr _ _ _)
          exact (key 0).trans ((η.toFun_face h x).trans (key 1).symm) }
  refine ⟨E, ε, hreg, fun p hp y hy => ?_, ?_⟩
  · rcases p with _ | p
    · obtain ⟨x, hx⟩ := hsurj (y 0)
      refine ⟨⟨⟨hp⟩, sumInl _ _ x⟩, fun i => ?_⟩
      obtain rfl : i = 0 := by omega
      exact (sumElim_inl _ _ x).trans hx
    · obtain ⟨x, hx⟩ := (n p hp).exists_face_eq (fun i => ε.proj p (Nat.lt_of_succ_lt hp) (y i)) (by
        rcases p with _ | p
        · exact (hy 0 0 le_rfl).symm
        · exact ((n p (Nat.lt_of_succ_lt hp)).mem_matching _).2 fun i j hij =>
            congrArg (ε.proj p _) (hy i j hij))
      exact ⟨⟨⟨hp⟩, sumInl _ _ x⟩, fun i =>
        congrArg (ε.incl p _) ((sumElim_inl _ _ x).trans (hx i))⟩
  · ext h x
    exact sumElim_inr _ _ x

end RegularSpace

end FurtherNotions.WeightFiltration
