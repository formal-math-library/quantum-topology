/-
Heights on the cusp triangulations from maps to the circle.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.LoopClass
import Canon.Lemmas.FurtherProofs.StokesIntegrality.LevelFlux

/-!
# Level curves of a map to the circle

Lifts of a map of the cusps to the circle on the truncation triangles differ on a glued side by one
multiple of `2 π`.  So their values at the corners are heights, and if the map has no lift to the
real line, then some level curve of these heights has a class different from zero.
-/

noncomputable section

open Equiv Finset TuraevViro TuraevViro.GluedTetrahedra SpineCalculus SpineCalculus.Peripheral

namespace FurtherProofs.StokesIntegrality

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The lifts of `ℓ` on the triangles. -/
def IsTriangleLift (ℓ : C(T.truncationSurface, Circle)) (G : T.Tet → ∀ a, C(trianglePoints a, ℝ)) :
    Prop :=
  ∀ t a x hx, Circle.exp (G t a x) = ℓ ⟨surfaceMap T ⟨(t, a), x⟩, hx⟩

variable {ℓ : C(T.truncationSurface, Circle)} {G : T.Tet → ∀ a, C(trianglePoints a, ℝ)}

/-- The lifts on the two readings of a glued side differ by a constant multiple of `2 π`. -/
theorem IsTriangleLift.exists_shift (hI : ∀ t a, T.ideal t a) (hG : IsTriangleLift ℓ G) (t : T.Tet)
    {a b : Fin 4} (hab : a ≠ b) : ∃ m : ℤ, ∀ (x : trianglePoints a)
      (y : trianglePoints (T.gluingPerm t b a)), x.1 b = 0 →
        y.1 = x.1 ∘ (T.gluingPerm t b).symm →
          G (T.neighbourSide t b).1 (T.gluingPerm t b a) y = G t a x + m * (2 * Real.pi) := by
  set g := T.gluingPerm t b
  let A : Set (Fin 4 → ℝ) := {x | x ∈ trianglePoints a ∧ x b = 0}
  have hA : Convex ℝ A := (convex_trianglePoints a).inter
    fun x (hx : x b = 0) y (hy : y b = 0) s r _ _ _ => show (s • x + r • y) b = 0 by simp [hx, hy]
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 hA.isPreconnected
  have hmap : ∀ x : A, x.1 ∘ g.symm ∈ trianglePoints (g a) := fun x =>
    ⟨⟨fun c => x.2.1.1.1 _, (Equiv.sum_comp g.symm x.1).trans x.2.1.1.2⟩, by simpa using x.2.1.2⟩
  let θ : C(A, ℝ) := (G t a).comp ⟨fun x => ⟨x.1, x.2.1⟩, by fun_prop⟩
  let θ' : C(A, ℝ) := (G (T.neighbourSide t b).1 (g a)).comp
    ⟨fun x => ⟨x.1 ∘ g.symm, hmap x⟩, by
      refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
      exact (continuous_apply (g.symm c)).comp continuous_subtype_val⟩
  have hθ : ∀ x, Circle.exp (θ' x) = Circle.exp (θ x) := fun x => by
    have e := surfaceMap_gluing t b a ⟨x.1, x.2.1⟩ ⟨_, hmap x⟩ x.2.2 rfl
    exact (hG _ _ _ (surfaceMap_mem _ (hI _ _))).trans ((congrArg ℓ (Subtype.ext e.symm)).trans
      (hG _ _ _ (surfaceMap_mem _ (hI _ _))).symm)
  obtain ⟨x₀⟩ : Nonempty A := ⟨⟨(midDot a b).1, (midDot a b).2, midDot_apply_apex hab.symm⟩⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hθ x₀)
  refine ⟨m, fun x y hx hy => ?_⟩
  have h := sub_eq_sub_of_lifts θ' θ hθ x₀ ⟨x.1, x.2, hx⟩
  obtain rfl : y = ⟨_, hmap ⟨x.1, x.2, hx⟩⟩ := Subtype.ext hy
  have h1 : θ' ⟨x.1, x.2, hx⟩ = θ ⟨x.1, x.2, hx⟩ + m * (2 * Real.pi) := by linarith
  exact h1

/-- The functions `G` change across the sides as the heights do. -/
def CornerHeight.Fits (H : CornerHeight T) (G : T.Tet → ∀ a, C(trianglePoints a, ℝ)) : Prop :=
  ∀ t a b (x : trianglePoints a) t' a' (y : trianglePoints a'), a ≠ b → x.1 b = 0 →
    t' = (T.neighbourSide t b).1 → a' = T.gluingPerm t b a →
      y.1 = x.1 ∘ (T.gluingPerm t b).symm →
        G t' a' y = G t a x + H.shift t a b * (2 * Real.pi)

/-- **Heights of a map to the circle**: the values of its lifts at the corners in turns, moved by
one angle `θ` so that none is an integer. -/
theorem IsTriangleLift.exists_fits (hI : ∀ t a, T.ideal t a) (hG : IsTriangleLift ℓ G) :
    ∃ H : CornerHeight T, H.Fits G ∧
      ∃ θ : ℝ, ∀ t a c, H.val t a c = (G t a (cornerDot a c) - θ) / (2 * Real.pi) := by
  classical
  have hpi := Real.two_pi_pos.ne'
  have hs : ∀ t a b, ∃ m : ℤ, a ≠ b → ∀ (x : trianglePoints a)
      (y : trianglePoints (T.gluingPerm t b a)), x.1 b = 0 →
        y.1 = x.1 ∘ (T.gluingPerm t b).symm →
          G (T.neighbourSide t b).1 (T.gluingPerm t b a) y = G t a x + m * (2 * Real.pi) :=
    fun t a b => by
      by_cases hab : a = b
      · exact ⟨0, fun h => absurd hab h⟩
      · exact (hG.exists_shift hI t hab).imp fun m hm _ => hm
  choose m hm using hs
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ ∉ Set.range fun p : T.Tet × Fin 4 × Fin 4 × ℤ =>
      G p.1 p.2.1 (cornerDot p.2.1 p.2.2.1) - p.2.2.2 * (2 * Real.pi) := by
    by_contra! h
    exact Cardinal.not_countable_real ((Set.countable_range _).mono fun θ _ => h θ)
  refine ⟨⟨fun t a c => (G t a (cornerDot a c) - θ) / (2 * Real.pi), m, fun t a c k hk => ?_,
    fun t a b c hab hcb hca => ?_⟩, fun t a b x _ _ y hab hx ht ha hy => ?_, θ, fun _ _ _ => rfl⟩
  · refine hθ ⟨(t, a, c, k), ?_⟩
    dsimp only
    rw [hk]
    field_simp
    ring
  · rw [hm t a b hab (cornerDot a c) (cornerDot _ _)
      (cornerDot_apply_other hca hab.symm hcb.symm) (cornerDot_map (T.gluingPerm t b) a c)]
    field_simp
    ring
  · subst ht ha
    exact hm t a b hab x y hx hy

/-- If the integral parts of the heights, corrected at the vertices, are constant on the triangles,
then the map lifts to the real line. -/
theorem IsTriangleLift.exists_lift (hI : ∀ t a, T.ideal t a) (hG : IsTriangleLift ℓ G)
    {H : CornerHeight T} (hH : H.Fits G)
    (u : T.CuspVertex → ℤ)
    (hu : ∀ t (σ : Perm (Fin 4)), Perm.sign σ = 1 →
      ⌊H.val t (σ 0) (σ 3)⌋ - ⌊H.val t (σ 0) (σ 2)⌋ = T.sideFlux (T.vertexWeight u) t (σ 0) (σ 1)) :
    ∃ F : C(T.truncationSurface, ℝ), ∀ y, Circle.exp (F y) = ℓ y := by
  have := t2Space T
  let W : T.Tet → Fin 4 → Fin 4 → ℤ := fun t a c => ⌊H.val t a c⌋ + T.vertexWeight u t a c
  have hW : ∀ t a c d, c ≠ a → d ≠ a → W t a c = W t a d := by
    intro t a c d hc hd
    rcases eq_or_ne c d with rfl | hcd
    · rfl
    have key : ∀ a c d : Fin 4, c ≠ a → d ≠ a → c ≠ d → ∃ σ : Perm (Fin 4), Perm.sign σ = 1 ∧
        σ 0 = a ∧ (σ 2 = c ∧ σ 3 = d ∨ σ 2 = d ∧ σ 3 = c) := by decide +kernel
    obtain ⟨σ, hσ, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := key a c d hc hd hcd
    all_goals
      have h := hu t σ hσ
      rw [sideFlux_eq _ _ _ hσ] at h
      simp only [W]
      omega
  let c₀ : Fin 4 → Fin 4 := fun a => if a = 0 then 1 else 0
  have hc₀ : ∀ a, c₀ a ≠ a := by decide
  have hglue : ∀ t a b, a ≠ b → W (T.neighbourSide t b).1 (T.gluingPerm t b a)
      (c₀ (T.gluingPerm t b a)) = W t a (c₀ a) + H.shift t a b := by
    intro t a b hab
    obtain ⟨c, hcb, hca⟩ : ∃ c, c ≠ b ∧ c ≠ a := by revert a b; decide
    rw [hW _ _ _ (T.gluingPerm t b c) (hc₀ _) ((T.gluingPerm t b).injective.ne hca),
      hW t a _ c (hc₀ a) hca]
    simp only [W]
    rw [H.glue t a b c hab hcb hca, Int.floor_add_intCast, vertexWeight_of_ne u t hca.symm,
      vertexWeight_of_ne u _ ((T.gluingPerm t b).injective.ne hca.symm),
      ← vertexAt_gluingPerm t b a c hab hcb hca.symm]
    ring
  let F₀ : C(SurfacePoint T, ℝ) := ⟨fun p => G p.1.1 p.1.2 p.2 -
    W p.1.1 p.1.2 (c₀ p.1.2) * (2 * Real.pi), continuous_sigma fun z =>
      (G z.1 z.2).continuous.sub
        (continuous_const (y := (W z.1 z.2 (c₀ z.2) : ℝ) * (2 * Real.pi)))⟩
  have hF₀ : ∀ p q, surfaceMap T p = surfaceMap T q → F₀ p = F₀ q := fun p q h => by
    refine eq_of_surfaceMap_eq F₀ (fun f a x y ha hx hy => ?_) h
    have ht : (T.side (f, true)).1 =
        (T.neighbourSide (T.side (f, false)).1 (T.side (f, false)).2).1 := by
      rw [neighbourSide_side_false]
    have hg := T.gluingPerm_side_false f
    have h1 := hH _ a _ x _ _ y ha hx ht (by rw [hg]) (by rw [hg, hy])
    have h2 := hglue (T.side (f, false)).1 a _ ha
    rw [← ht, hg] at h2
    show G _ _ x - _ = G _ _ y - _
    rw [h1, h2]
    push_cast
    ring
  let q : C(SurfacePoint T, T.truncationSurface) :=
    ⟨fun p => ⟨surfaceMap T p, surfaceMap_mem p (hI _ _)⟩, (surfaceMap T).continuous.subtype_mk _⟩
  have hq : Function.Surjective q := fun y => by
    obtain ⟨p, hp⟩ := (range_surfaceMap hI).symm.subset y.2
    exact ⟨p, Subtype.ext hp⟩
  have hquot : Topology.IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous hq
  obtain ⟨F, hF⟩ : ∃ F : C(T.truncationSurface, ℝ), F.comp q = F₀ :=
    ⟨hquot.lift F₀ fun p p' h => hF₀ p p' (congrArg Subtype.val h), hquot.lift_comp F₀ _⟩
  refine ⟨F, fun y => ?_⟩
  obtain ⟨p, rfl⟩ := hq y
  rw [show F (q p) = F₀ p from congrArg (fun f : C(SurfacePoint T, ℝ) => f p) hF]
  show Circle.exp (G p.1.1 p.1.2 p.2 - _) = _
  rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, Circle.exp_add, Circle.exp_int_mul_two_pi,
    mul_one]
  exact hG _ _ _ _

/-- **A map to the circle without a lift has a level curve of nonzero class.** -/
theorem IsTriangleLift.exists_loopClass_ne_zero (hT : T.IsOrientedIdeal) (hG : IsTriangleLift ℓ G)
    {H : CornerHeight T} (hH : H.Fits G)
    (hℓ : ¬∃ F : C(T.truncationSurface, ℝ), ∀ y, Circle.exp (F y) = ℓ y) :
    ∃ x : H.LevelStep, loopClass (CornerHeight.loop hT x) ≠ 0 := by
  by_contra! h
  have := Fintype.ofFinite H.LevelStep
  have hmem := sum_mem_of_forall_orbit T.peripheralBoundaries (CornerHeight.next_injective hT)
    CornerHeight.stepFlux fun x => by
      rw [← CornerHeight.loopFlux_loop]
      exact AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 (h x))
  obtain ⟨u, hu⟩ := hmem
  refine hℓ (hG.exists_lift hT.1 hH u fun t σ hσ => ?_)
  rw [← CornerHeight.sum_stepFlux H t σ hσ]
  refine Eq.symm ((congrFun (congrFun (congrFun hu t) (σ 0)) (σ 1)).trans ?_)
  simp only [Finset.sum_apply]

end FurtherProofs.StokesIntegrality

end
