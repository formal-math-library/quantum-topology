/-
Gluing of lasagna diagrams in arbitrary 4-balls.
-/
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Laws

/-!
# Glued diagrams in any 4-ball

## Main results

* `Lasagna.BallDiagram.IsGluing.exists_isReading`: readings of glued diagrams.
* `Lasagna.Theory.of_value_gluing`: the map of a glued diagram is the composite.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {ι₁ ι₂ : Type} {B₁ B : FourBall} {X₁ : ι₁ → LinkInSphere} {X₂ : ι₂ → LinkInSphere}
  {Z Y : LinkInSphere}

/-- **Readings of glued diagrams.**  They can be chosen so that the first is inserted into the
second. -/
theorem BallDiagram.IsGluing.exists_isReading [Finite ι₁] [Finite ι₂] {D₁ : BallDiagram B₁ X₁ Z}
    {D₂ : BallDiagram B (fun i : Option ι₂ => i.elim Z X₂) Y} {D : BallDiagram B (Sum.elim X₁ X₂) Y}
    (h : D₁.IsGluing D₂ D) :
    ∃ (j₁ : B₁.carrier → E4) (k₁ : ∀ i, (X₁ i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
      (k : Z.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (L₁ : ι₁ → SphereLink) (K : SphereLink)
      (E₁ : Diagram L₁ K) (j : B.carrier → E4)
      (k₂ : ∀ i, (X₂ i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
      (k₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (L₂ : ι₂ → SphereLink) (T : SphereLink)
      (E₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T) (E : Diagram (Sum.elim L₁ L₂) T),
      D₁.IsReading j₁ k₁ k E₁ ∧
      D₂.IsReading j (fun i => match i with | none => k | some i => k₂ i) k₀ E₂ ∧
      D.IsReading j (fun i => match i with | .inl i => k₁ i | .inr i => k₂ i) k₀ E ∧
      IsInsertion E₁ E₂.ball E₂.surface E.ball E.surface := by
  obtain ⟨φ, hφ, hφi, hφo, hr, hφout, hout, hl, hrr, hc, hfr, hn⟩ := h
  -- the reading of the first diagram
  obtain ⟨j₁, hj₁⟩ := B₁.exists_isUnitBall'
  obtain ⟨b₁, hb₁⟩ := D₁.exists_ball
  obtain ⟨k₁, k, L₁, K, E₁, h₁, hE₁⟩ := D₁.exists_isReading hj₁ hb₁
  -- the embedding of its ball in the coordinates of the second
  obtain ⟨j, hj⟩ := B.exists_isUnitBall'
  obtain ⟨b, hb⟩ := D₂.exists_ball
  have hjφ : ∀ x, (j ∘ φ) x ∈ ball (0 : E4) 1 := fun x => by
    obtain ⟨p, hp, hpx⟩ : φ x ∈ (b none).image := hb none ▸ hr ▸ mem_range_self x
    obtain ⟨U, -, hcU, -, -, -, hint⟩ := (b none).exists_open'
    exact mem_ball_zero_iff.2 ((hj.isInteriorPoint_iff _).1 (hpx ▸ hint p (hcU hp)))
  obtain ⟨i, hi, hii, hio, hiV, hie⟩ := hj₁.exists_extension (hj.contMDiff.comp hφ)
    (hj.injective.comp hφi) (fun x => (hj.2.2.2.2 (φ x)).comp (hφo x)
      (hj.contMDiff.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))) isOpen_ball hjφ
  have hij : i ∘ j₁ = j ∘ φ := funext hie
  -- the balls of the second diagram and of the glued one
  obtain ⟨c, hc'⟩ : ∃ c : Ball B.orientation, ∀ p ∈ closedBall (0 : E4) 1, j (c.toFun p) = i p :=
    hj.exists_ball ⟨i, univ, isOpen_univ, subset_univ _, hi.contMDiff.contMDiffOn, hii.injOn,
      fun p _ => hio p, fun _ _ => BoundarylessManifold.isInteriorPoint⟩
      (image_subset_iff.2 fun p _ => hiV p)
  have ha : ∀ m, ∃ a : Ball B.orientation, ∀ p ∈ closedBall (0 : E4) 1,
      j (a.toFun p) = i ((E₁.ball m).toFun p) := fun m => by
    obtain ⟨ψ, hψ⟩ := (E₁.ball m).exists_image (o' := Manifold.Orientation.euclidean 4) isOpen_univ
      (subset_univ _) hi.contMDiff.contMDiffOn hii.injOn (fun x _ _ => hio x)
      fun _ _ _ => BoundarylessManifold.isInteriorPoint
    obtain ⟨a, ha⟩ := hj.exists_ball ψ (by
      rw [Ball.image, hψ]
      exact image_subset_iff.2 fun p _ => hiV _)
    exact ⟨a, fun p hp => (ha p hp).trans (congrFun hψ p)⟩
  choose a ha using ha
  obtain ⟨k₂, k₀, L₂, T, E₂, h₂, hE₂⟩ := D₂.exists_isReading hj
    (b := fun m => m.elim c fun m => b (some m)) (by
      rintro (_ | m)
      · refine hj.injective.image_injective ?_
        rw [Option.elim_none, Ball.image, image_image, image_congr hc', ← hj₁.range_eq,
          ← range_comp, ← hr, ← range_comp, hij]
      · exact hb _)
  obtain ⟨k', k₀', L', T', E, h₀, hE⟩ := D.exists_isReading hj
    (b := Sum.elim a fun m => b (some m)) (by
      rintro (m | m)
      · refine hj.injective.image_injective ?_
        rw [Sum.elim_inl, Ball.image, image_image, image_congr (ha m), ← image_image i,
          ← Ball.image, ← h₁.removed, (hl m).1, ← image_comp, hij, image_comp]
      · exact (hb _).trans (hrr m).1.symm)
  have hE₂n : ∀ p ∈ closedBall (0 : E4) 1, (E₂.ball none).toFun p = i p := fun p hp =>
    (hE₂ none p hp).trans (hc' p hp)
  have hE₂s : ∀ m, ∀ p ∈ closedBall (0 : E4) 1,
      (E.ball (.inr m)).toFun p = (E₂.ball (some m)).toFun p := fun m p hp =>
    (hE (.inr m) p hp).trans (hE₂ (some m) p hp).symm
  have hEl : ∀ m, ∀ p ∈ closedBall (0 : E4) 1,
      (E.ball (.inl m)).toFun p = i ((E₁.ball m).toFun p) := fun m p hp =>
    (hE (.inl m) p hp).trans (ha m p hp)
  -- the boundary spheres and links agree
  obtain rfl : k₀' = k₀ := Diffeomorph.ext fun x => Subtype.ext <| by
    rw [← h₀.outer.2.2, ← h₂.outer.2.2, hout]
  obtain rfl : T' = T := h₀.outer.2.1.unique h₂.outer.2.1
  have hk : k₂ none = k := Diffeomorph.ext fun x : Z.sphere.carrier =>
    (E₂.ball none).injective_sphereMap <| calc
      (E₂.ball none).sphereMap (k₂ none x) = j (D₂.inner none x) := ((h₂.inner none).2.2 x).symm
      _ = j (φ (D₁.outer x)) := congrArg j (hφout x).symm
      _ = i (j₁ (D₁.outer x)) := (hie _).symm
      _ = i (k x) := congrArg i (h₁.outer.2.2 x)
      _ = (E₂.ball none).sphereMap (k x) := (hE₂n _ (sphere_subset_closedBall (k x).2)).symm
  have hkl : ∀ m, k' (.inl m) = k₁ m := fun m => Diffeomorph.ext fun x : (X₁ m).sphere.carrier =>
    (E.ball (.inl m)).injective_sphereMap <| calc
      (E.ball (.inl m)).sphereMap (k' (.inl m) x) = j (D.inner (.inl m) x) :=
        ((h₀.inner (.inl m)).2.2 x).symm
      _ = j (φ (D₁.inner m x)) := congrArg j ((hl m).2 x)
      _ = i (j₁ (D₁.inner m x)) := (hie _).symm
      _ = i ((E₁.ball m).sphereMap (k₁ m x)) := congrArg i ((h₁.inner m).2.2 x)
      _ = (E.ball (.inl m)).sphereMap (k₁ m x) :=
        (hEl m _ (sphere_subset_closedBall (k₁ m x).2)).symm
  have hkr : ∀ m, k' (.inr m) = k₂ (some m) := fun m =>
    Diffeomorph.ext fun x : (X₂ m).sphere.carrier => (E.ball (.inr m)).injective_sphereMap <| calc
      (E.ball (.inr m)).sphereMap (k' (.inr m) x) = j (D.inner (.inr m) x) :=
        ((h₀.inner (.inr m)).2.2 x).symm
      _ = j (D₂.inner (some m) x) := congrArg j ((hrr m).2 x)
      _ = (E₂.ball (some m)).sphereMap (k₂ (some m) x) := (h₂.inner (some m)).2.2 x
      _ = (E.ball (.inr m)).sphereMap (k₂ (some m) x) :=
        (hE₂s m _ (sphere_subset_closedBall (k₂ (some m) x).2)).symm
  obtain ⟨k₃, rfl⟩ : ∃ k₃ : ∀ m, (X₂ m).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, k₂ = fun m =>
      match m with | none => k | some m => k₃ m :=
    ⟨fun m => k₂ (some m), funext fun m => by cases m; exacts [hk, rfl]⟩
  obtain rfl : k' = fun m => match m with | .inl m => k₁ m | .inr m => k₃ m :=
    funext fun m => by cases m; exacts [hkl _, hkr _]
  obtain ⟨L₃, rfl⟩ : ∃ L₃ : ι₂ → SphereLink, L₂ = fun m => m.elim K L₃ :=
    ⟨fun m => L₂ (some m), funext fun m => by
      cases m
      exacts [(h₂.inner none).2.1.unique h₁.outer.2.1, rfl]⟩
  obtain rfl : L' = Sum.elim L₁ L₃ := funext fun m => by
    cases m
    exacts [(h₀.inner (.inl _)).2.1.unique (h₁.inner _).2.1,
      (h₀.inner (.inr _)).2.1.unique (h₂.inner (some _)).2.1]
  refine ⟨j₁, k₁, k, L₁, K, E₁, j, k₃, k₀', L₃, T', E₂, E, h₁, h₂, h₀, fun m p hp => ?_, hE₂s, ?_⟩
  · exact (hEl m p hp).trans (hE₂n _ (ball_subset_closedBall
      (E₁.image_subset' m (mem_image_of_mem _ hp)))).symm
  -- the surfaces
  have hF : (E₂.ball none).toFun ∘ j₁ = j ∘ φ := funext fun x =>
    (hE₂n _ (hj₁.mem_closedBall x)).trans (hie x)
  have ht : tangentMap (𝓡 4) (𝓡 4) (E₂.ball none).toFun ∘ tangentMap (𝓡∂ 4) (𝓡 4) j₁ =
      tangentMap (𝓡∂ 4) (𝓡 4) j ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) φ := funext fun v => by
    rw [comp_apply, comp_apply, ← tangentMap_comp_at v
      ((E₂.ball none).mdifferentiableAt_toFun (hj₁.mem_closedBall _))
      (hj₁.contMDiff.mdifferentiableAt (by simp)), hF,
      tangentMap_comp_at v (hj.contMDiff.mdifferentiableAt (by simp))
        (hφ.mdifferentiableAt (by simp))]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h₀.surface.1, ← h₁.surface.1, ← h₂.surface.1, hc, image_union, ← image_comp, ← image_comp,
      hF]
  · rw [← h₀.surface.2.1, ← h₁.surface.2.1, ← h₂.surface.2.1, hfr, image_union, ← image_comp,
      ← image_comp, Prod.map_comp_map, Prod.map_comp_map, ht]
  · rw [← h₀.surface.2.2, ← h₁.surface.2.2, ← h₂.surface.2.2, hn, image_union, ← image_comp,
      ← image_comp, ht]

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- The value of a diagram depends only on the labels as elements of the direct sums. -/
theorem of_evaluate_eq_of_labels {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}
    {T : SphereLink} (D : Diagram L T) {d d' : ι → ℤ × ℤ} {v : ∀ i, A.space (L i) (d i)}
    {v' : ∀ i, A.space (L i) (d' i)}
    (h : ∀ i, DirectSum.of (fun p => A.space (L i) p) (d' i) (v' i) =
      DirectSum.of (fun p => A.space (L i) p) (d i) (v i)) :
    DirectSum.of (fun p => A.space T p) (D.surface.degree N d') (A.evaluate D d' v') =
      DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  refine (A.of_evaluate_eq_of_isCarriedTo D D (f := Diffeomorph.refl _ _ ∞) (e := Equiv.refl _)
    (g := fun _ => Diffeomorph.refl _ _ ∞) ?_ (Manifold.Orientation.preserves_diffeomorph_refl _)
    (by simp [Diffeomorph.coe_refl]) (fun p _ => rfl) fun i =>
      (h i).trans (congrArg _ (A.transport_refl' _ _ _ _ _).symm)).trans
    (by rw [koszulSign_refl, Units.val_one, one_smul])
  exact ⟨by simp [Diffeomorph.coe_refl], by simp [tangentMap_id, Diffeomorph.coe_refl],
    by simp [tangentMap_id, Diffeomorph.coe_refl], fun i => by simp [Diffeomorph.coe_refl],
    fun i p => rfl, fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
    fun i => (L i).isMappedTo_refl⟩

/-- **Glued diagrams.**  The map of a glued diagram is the composite of the maps. -/
theorem of_value_gluing [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂]
    {D₁ : BallDiagram B₁ X₁ Z} {D₂ : BallDiagram B (fun i : Option ι₂ => i.elim Z X₂) Y}
    {D : BallDiagram B (Sum.elim X₁ X₂) Y} (h : D₁.IsGluing D₂ D) (d₁ : ι₁ → ℤ × ℤ)
    (d₂ : ι₂ → ℤ × ℤ) (v₁ : ∀ i, A.space (standardLink (X₁ i)) (d₁ i))
    (v₂ : ∀ i, A.space (standardLink (X₂ i)) (d₂ i)) :
    letI := sumOrder ι₁ ι₂
    letI := optionOrder ι₂
    DirectSum.of (fun q => A.space (standardLink Y) q) (D.surface.degree N (Sum.elim d₁ d₂))
        (A.value D (Sum.elim d₁ d₂) fun i => match i with
          | .inl j => v₁ j
          | .inr j => v₂ j) =
      DirectSum.of (fun q => A.space (standardLink Y) q)
        (D₂.surface.degree N fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂)
        (A.value D₂ (fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂) fun i => match i with
          | none => A.value D₁ d₁ v₁
          | some j => v₂ j) := by
  let := sumOrder ι₁ ι₂
  let := optionOrder ι₂
  obtain ⟨j₁, k₁, k, L₁, K, E₁, j, k₂, k₀, L₂, T, E₂, E, h₁, h₂, h₀, hins⟩ := h.exists_isReading
  refine of_eq_of_apply_eq (fun q => A.coordinate k₀ h₀.outer.1 h₀.outer.2.1 q) ?_
  rw [A.of_coordinate_value h₀, A.of_coordinate_value h₂]
  refine Eq.trans ?_ ((A.evaluate_comp' E₁ E₂ E hins d₁ d₂
    (fun i => A.coordinate (k₁ i) (h₁.inner i).1 (h₁.inner i).2.1 (d₁ i) (v₁ i))
    fun i => A.coordinate (k₂ i) (h₂.inner (some i)).1 (h₂.inner (some i)).2.1 (d₂ i) (v₂ i)).trans
    ?_)
  · refine congrArg _ (congrArg _ (funext fun i => ?_))
    cases i <;> rfl
  · refine A.of_evaluate_eq_of_labels E₂ fun i => ?_
    cases i
    exacts [(A.of_coordinate_value h₁ d₁ v₁).symm, rfl]

end Theory

end Lasagna

end
