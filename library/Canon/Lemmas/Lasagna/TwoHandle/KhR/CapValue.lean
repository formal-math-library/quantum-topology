/-
All caps, and the shell over the reversed cap, have the same value.
-/
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapBall
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapImage
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapSurface
import Canon.Lemmas.Lasagna.TwoHandle.KhR.ShellSphere
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The value of a cap

Let the value of the diagram without balls and without surface span the module of the empty link.
Every cap is carried by a diffeomorphism of the unit ball to a cap with a small standard ball, and
two of these are isotopic, so all caps have the same values.  The flat disc of radius `1/2`
together with the shell over the reversed cap is carried to the small sphere in the same way, so
this shell has the values of the caps too.

## Main results

* `Lasagna.Theory.of_evaluate_cap_eq`: caps have the same values.
* `Lasagna.Theory.exists_deathShell`: the shell over the reversed cap has the values of a cap.
* `Lasagna.Theory.isDot_of_evaluate`: to be a dot it is enough to evaluate right on one cap.
-/

open scoped Manifold ContDiff DirectSum
open Set Metric Function Knot

noncomputable section

namespace Lasagna

universe v w

/-- The diagram without balls and without surface, with the empty type of balls. -/
def Diagram.noBalls : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink where
  ball e := e.elim
  surface := Surface.empty
  disjoint' := fun e => e.elim
  inter_image' e := e.elim
  crosses' e := e.elim
  image_subset' e := e.elim
  carrier_subset' := Set.empty_subset _
  crosses_standard' := ⟨by simp [Surface.empty], fun v hv => hv.elim,
    by simp [OrientedFramedLink.empty]⟩
  boundary_eq' := by simp [Surface.empty]

theorem Diagram.noBalls_carrier : Diagram.noBalls.surface.carrier = ∅ := rfl

/-- Two diagrams with the same balls and without surface are isotopic relative to the boundary. -/
theorem Diagram.isIsotopicRel_of_carrier_eq_empty {ι : Type} [Finite ι] {L : ι → SphereLink}
    {T : SphereLink} {D D' : Diagram L T}
    (hb : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball i).toFun p = (D'.ball i).toFun p)
    (h : D.surface.carrier = ∅) (h' : D'.surface.carrier = ∅) : D.IsIsotopicRel D' := by
  obtain ⟨hf, hn⟩ := Surface.frames_normal_eq_empty h
  obtain ⟨hf', hn'⟩ := Surface.frames_normal_eq_empty h'
  refine ⟨hb, fun _ => Diffeomorph.refl (𝓡 4) _ ∞, fun _ _ => 0, contDiff_snd, fun _ => rfl,
    fun _ _ => ⟨rfl, fun _ => rfl⟩, by simp [h, h'], by simp [hf, hf'], continuousOn_const,
    fun t _ p hp => ?_, fun _ _ _ _ => rfl, by simp [hn, h'], by simp [hn', h']⟩
  rw [hf'] at hp
  exact hp.elim

namespace Theory

open CapChart

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- The value of the diagram without balls, among all bidegrees. -/
def unitClass : ⨁ q, A.space emptySphereLink q :=
  DirectSum.of (fun q => A.space emptySphereLink q)
    (Diagram.noBalls.surface.degree N fun e : Empty => e.elim)
    (A.evaluate Diagram.noBalls (fun e : Empty => e.elim) fun e => e.elim)

/-- Every diagram without balls and without surface has the value `unitClass`. -/
theorem of_evaluate_noBalls
    (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink)
    (hZ : Z.surface.carrier = ∅) :
    DirectSum.of (fun q => A.space emptySphereLink q) (Z.surface.degree N fun e : Empty => e.elim)
      (A.evaluate Z (fun e : Empty => e.elim) fun e => e.elim) = A.unitClass :=
  A.evaluate_isotopic' Diagram.noBalls Z
    (Diagram.isIsotopicRel_of_carrier_eq_empty (fun e => e.elim) Diagram.noBalls_carrier hZ)
    (fun e : Empty => e.elim) fun e => e.elim

/-- The value of the diagram without balls spans the module of the empty link. -/
def UnitSpans : Prop :=
  ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p),
    ∃ c : R, DirectSum.of (fun q => A.space emptySphereLink q) p y = c • A.unitClass

variable {A}

theorem UnitSpans.span (hA : A.UnitSpans) :
    ∀ Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink,
      Z.surface.carrier = ∅ → ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), ∃ c : R,
        DirectSum.of (fun q => A.space emptySphereLink q) p y =
          c • DirectSum.of (fun q => A.space emptySphereLink q)
            (Z.surface.degree N fun e : Empty => e.elim)
            (A.evaluate Z (fun e : Empty => e.elim) fun e => e.elim) := fun Z hZ p y => by
  rw [A.of_evaluate_noBalls Z hZ]
  exact hA p y

/-- A cap has an image with small standard ball and the same values. -/
theorem exists_standard_cap (hA : A.UnitSpans)
    {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink} (hE : E.IsCap) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀,
      ∃ D : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
        (∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = standardBall r p) ∧
        D.surface.carrier = smallSphere \ (D.ball ()).toFun '' ball 0 1 ∧
        ∀ (d : Unit → ℤ × ℤ) (v : ∀ i, A.space roundUnknot (d i)),
          DirectSum.of (fun q => A.space emptySphereLink q) (D.surface.degree N d)
              (A.evaluate D d v) =
            DirectSum.of (fun q => A.space emptySphereLink q) (E.surface.degree N d)
              (A.evaluate E d v) := by
  obtain ⟨L, r₀, hr₀, hL, hF⟩ := exists_straightened (E.ball ()) hE.1 (E.image_subset' ())
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨F, hFb, hFo, hFL, hFS, hFφ⟩ := hF r hr
  obtain ⟨D, hDb, hDc, hDf, hDn⟩ := E.exists_image_emptyOutput F hFb hFo
  have hS : F '' smallSphere = smallSphere :=
    subset_antisymm (image_subset_iff.2 fun x hx => (hFS x).2 hx) fun x hx =>
      ⟨F.symm x, (hFS _).1 (by rwa [F.apply_symm_apply]), F.apply_symm_apply x⟩
  refine ⟨D, fun p hp => ?_, ?_, fun d v => A.of_evaluate_image hA.span Diagram.noBalls
    Diagram.noBalls_carrier E D hFb hFo L hL hFL (fun i p _ => congrFun (hDb i) p)
    hDc.symm hDf hDn d v⟩
  · exact (congrFun (hDb ()) p).trans (hFφ p hp)
  · rw [hDc, hE.2]
    show F '' (smallSphere \ _) = _
    rw [image_sdiff (f := ⇑F) F.injective, hS, hDb, image_comp]

/-- **All caps have the same values.** -/
theorem of_evaluate_cap_eq (hA : A.UnitSpans)
    {E E' : Diagram (fun _ : Unit => roundUnknot) emptySphereLink} (hE : E.IsCap) (hE' : E'.IsCap)
    (d : Unit → ℤ × ℤ) (v : ∀ i, A.space roundUnknot (d i)) :
    DirectSum.of (fun q => A.space emptySphereLink q) (E'.surface.degree N d) (A.evaluate E' d v) =
      DirectSum.of (fun q => A.space emptySphereLink q) (E.surface.degree N d)
        (A.evaluate E d v) := by
  obtain ⟨r₀, hr₀, hD⟩ := exists_standard_cap hA hE
  obtain ⟨r₁, hr₁, hD'⟩ := exists_standard_cap hA hE'
  let r := min 1 (min r₀ r₁)
  have hr : 0 < r := lt_min one_pos (lt_min hr₀ hr₁)
  obtain ⟨D, hb, hc, hv⟩ := hD r ⟨hr, (min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨D', hb', hc', hv'⟩ := hD' r ⟨hr, (min_le_right _ _).trans (min_le_right _ _)⟩
  rw [← hv, ← hv']
  exact A.evaluate_isotopic' D D'
    (isIsotopicRel_of_standard hr (min_le_left _ _) hb hc hb' hc') d v

/-- **The shell over the reversed cap** exists and has the values of the caps. -/
theorem exists_deathShell (hA : A.UnitSpans) :
    ∃ D : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
      D.IsShellOf capCobordism.reverse ∧
      ∀ E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink, E.IsCap →
        ∀ (d : Unit → ℤ × ℤ) (v : ∀ i, A.space roundUnknot (d i)),
          DirectSum.of (fun q => A.space emptySphereLink q) (D.surface.degree N d)
              (A.evaluate D d v) =
            DirectSum.of (fun q => A.space emptySphereLink q) (E.surface.degree N d)
              (A.evaluate E d v) := by
  obtain ⟨U, Ψ, hU, hΨb, hΨo, hΨU, hΨS⟩ := exists_diffeomorph_cappedShell
  obtain ⟨φ, hφ⟩ := (Ball.affine 0 (1 / 2) one_half_pos).exists_image
    (o' := Manifold.Orientation.euclidean 4) isOpen_univ (subset_univ _)
    Ψ.contMDiff.contMDiffOn Ψ.injective.injOn (fun x _ _ => hΨo x)
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  have hφp : ∀ p : E4, φ.toFun p = Ψ ((1 / 2 : ℝ) • p) := fun p => by
    rw [hφ]
    simp [Ball.affine]
  have hhalf : ∀ p : E4, ‖(1 / 2 : ℝ) • p‖ = 1 / 2 * ‖p‖ := fun p => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos one_half_pos]
  have hin : φ.image ⊆ ball 0 1 := by
    have hball : Ψ '' ball 0 1 = ball 0 1 := by
      rw [← interior_closedBall (0 : E4) one_ne_zero]
      exact (Ψ.toHomeomorph.image_interior _).trans (congrArg interior hΨb)
    rintro _ ⟨p, hp, rfl⟩
    rw [hφp, ← hball]
    refine mem_image_of_mem _ (mem_ball_zero_iff.2 ?_)
    rw [hhalf]
    linarith [mem_closedBall_zero_iff.1 hp]
  have hcap : φ.toFun '' closedBall 0 1 ∩ smallSphere = φ.toFun '' flatDisc := by
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      rw [hφp, hΨS] at hx
      have h := (mem_cappedShell_of_le (y := (1 / 2 : ℝ) • p)
        (by rw [hhalf]; linarith [mem_closedBall_zero_iff.1 hp])).1 hx
      exact ⟨p, ⟨mem_closedBall_zero_iff.1 hp, by simpa using h.1, by simpa using h.2⟩, rfl⟩
    · rintro ⟨p, ⟨hp, h2, h3⟩, rfl⟩
      refine ⟨⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩, ?_⟩
      rw [hφp, hΨS]
      exact (mem_cappedShell_of_le (y := (1 / 2 : ℝ) • p) (by rw [hhalf]; linarith)).2
        ⟨by simp [h2], by simp [h3]⟩
  obtain ⟨L, r₀, hr₀, hL, hF⟩ := exists_straightened φ hcap hin
  obtain ⟨C, hC, -⟩ := CapDiagram.exists_cap
  obtain ⟨r₁, hr₁, hC'⟩ := exists_standard_cap hA (E := C) hC
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  obtain ⟨F, hFb, hFo, hFL, hFS, hFφ⟩ := hF r ⟨hr, min_le_left _ _⟩
  obtain ⟨D₀, hb₀, hc₀, hv₀⟩ := hC' r ⟨hr, min_le_right _ _⟩
  let G := (Ψ.trans F).symm
  have hGb : G '' closedBall 0 1 = closedBall 0 1 := by
    have h : (Ψ.trans F) '' closedBall 0 1 = closedBall 0 1 := by
      show (F ∘ Ψ) '' _ = _
      rw [image_comp, hΨb, hFb]
    conv_lhs => rw [← h]
    rw [← image_comp]
    simp [G, Function.comp_def]
  have hGo : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) G :=
    (hΨo.diffeomorph_trans hFo).diffeomorph_symm
  have hGs : ∀ p ∈ sphere (0 : E4) 1, G p = (U.trans L).symm p := fun p hp => by
    have hq : (U.trans L).symm p ∈ sphere (0 : E4) 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.1 hp
    refine (Ψ.trans F).injective (((Ψ.trans F).apply_symm_apply p).trans ?_)
    show p = F (Ψ _)
    rw [hΨU _ hq, hFL _ (by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.1 hq)]
    exact ((U.trans L).apply_symm_apply p).symm
  have hUL : 0 < LinearMap.det ((U.trans L).symm.toLinearEquiv : E4 →ₗ[ℝ] E4) := by
    rw [show ((U.trans L).symm.toLinearEquiv : E4 →ₗ[ℝ] E4) =
      ((U.trans L).toLinearEquiv.symm : E4 →ₗ[ℝ] E4) from rfl, LinearEquiv.det_coe_symm,
      inv_pos, show ((U.trans L).toLinearEquiv : E4 →ₗ[ℝ] E4) =
        (L.toLinearEquiv : E4 →ₗ[ℝ] E4).comp (U.toLinearEquiv : E4 →ₗ[ℝ] E4) from rfl,
      LinearMap.det_comp]
    exact mul_pos hL hU
  obtain ⟨D, hDb, hDc, hDf, hDn⟩ := D₀.exists_image_emptyOutput G hGb hGo
  have hball : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = (1 / 2 : ℝ) • p := fun p hp => by
    rw [congrFun (hDb ()) p, Function.comp_apply, hb₀ p hp]
    refine (Ψ.trans F).injective (((Ψ.trans F).apply_symm_apply _).trans ?_)
    show standardBall r p = F (Ψ _)
    rw [← hφp, hFφ p hp]
    rfl
  refine ⟨D, ⟨hball, ?_⟩, fun E hE d v => ?_⟩
  · rw [hDc, hc₀, LinkCobordism.reverse_surface, image_shellPoint_eq,
      image_sdiff (f := ⇑G) G.injective, ← image_comp, ← hDb,
      image_congr fun p hp => hball p (ball_subset_closedBall hp)]
    have hGS : G '' smallSphere = cappedShell := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [← hΨS, ← hFS]
        exact ((Ψ.trans F).apply_symm_apply y).symm ▸ hy
      · intro hx
        exact ⟨F (Ψ x), (hFS _).2 ((hΨS x).2 hx), (Ψ.trans F).symm_apply_apply x⟩
    rw [hGS]
    ext x
    simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun h => not_lt.1 fun hlt => h ⟨(2 : ℝ) • x, ?_, ?_⟩,
      fun h => ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      linarith
    · rw [smul_smul]
      norm_num
    · rintro ⟨p, hp, rfl⟩
      rw [hhalf] at h
      linarith [mem_ball_zero_iff.1 hp]
  · rw [A.of_evaluate_image hA.span Diagram.noBalls Diagram.noBalls_carrier D₀ D hGb hGo
      (U.trans L).symm hUL hGs (fun i p _ => congrFun (hDb i) p) hDc.symm hDf hDn d v, hv₀]
    exact of_evaluate_cap_eq hA hE hC d v

/-- A class which one cap sends to the value of the empty diagram is a dot. -/
theorem isDot_of_evaluate (hA : A.UnitSpans) {x : A.space roundUnknot (0, (N : ℤ) - 1)}
    {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink} (hE : E.IsCap)
    (hx : DirectSum.of (fun p => A.space emptySphereLink p)
        (E.surface.degree N fun _ => (0, (N : ℤ) - 1))
        (A.evaluate E (fun _ => (0, (N : ℤ) - 1)) fun _ => x) = A.unitClass) : A.IsDot x :=
  fun _ hE' Z hZ => (of_evaluate_cap_eq hA hE hE' _ _).trans (hx.trans
    (A.of_evaluate_noBalls Z hZ).symm)

end Theory

end Lasagna

end
