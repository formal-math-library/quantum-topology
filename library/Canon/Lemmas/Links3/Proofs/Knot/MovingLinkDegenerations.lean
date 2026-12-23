/-
A moving link over a surface has no degenerations exactly when it is in general position.
-/
import Canon.Lemmas.Links3.Proofs.Knot.MovingSurfaceLink

/-!
# Degenerations of a moving link over a surface

The proof that a moving link over a surface can be put in general position excludes a list of
degenerations, which are read in the coordinates of the surface at the points of a set `S`.  If
these coordinates cover the surface, a moving link without degenerations is in general position.
The converse holds when coordinates at different points of `S` have no common values, for instance
when `S` is a single point: then points with the same coordinates are equal.

## Main result

* `Published3.Links.MovingSurfaceLink.isInGeneralPosition_iff_isNondegenerate`
-/

noncomputable section

open Canon Set
open scoped Manifold ContDiff

namespace Published3.Links.MovingSurfaceLink

section Events

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {ι : Type*}
  {c : MovingCurves J F ι} {t : ℝ}

/-- Two multiples of one vector are dependent. -/
theorem not_linearIndependent_smul (a b : ℝ) (v : E) : ¬LinearIndependent ℝ ![a • v, b • v] := by
  intro h
  have h₁ := LinearIndependent.pair_iff.1 h b (-a) (by module)
  have h₂ := h.ne_zero 0
  simp_all

/-- A vector and a multiple of it are dependent, in either order. -/
theorem not_linearIndependent_of_eq_smul {u v : E} {r : ℝ} (h : u = r • v) :
    ¬LinearIndependent ℝ ![u, v] ∧ ¬LinearIndependent ℝ ![v, u] := by
  have h₁ := not_linearIndependent_smul r 1 v
  have h₂ := not_linearIndependent_smul 1 r v
  rw [one_smul, ← h] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The curves are generic or pass through one singular moment. -/
def IsSimpleAt (c : MovingCurves J F ι) (t : ℝ) : Prop :=
  c.IsGenericAt t ∨ (∃ x, c.IsCuspAt t x) ∨ (∃ x y, c.IsTangencyAt t x y) ∨
    ∃ x y z, c.IsTripleAt t x y z

theorem IsSimpleAt.isCuspAt (h : IsSimpleAt c t) {x : c.Point} (hx : c.partialDeriv 0 1 t x = 0) :
    c.IsCuspAt t x := by
  obtain h | ⟨y, h⟩ | ⟨y, z, h⟩ | ⟨y, z, w, h⟩ := h
  · exact absurd hx (h.tangent_ne_zero x)
  · rwa [(h.tangent_eq_zero_iff x).1 hx]
  · exact absurd hx (h.tangent_ne_zero x)
  · exact absurd hx (h.tangent_ne_zero x)

theorem IsSimpleAt.exists_isTangencyAt (h : IsSimpleAt c t) {x y : c.Point} (hne : x ≠ y)
    (hp : c.pos t x = c.pos t y)
    (hd : ¬LinearIndependent ℝ ![c.partialDeriv 0 1 t x, c.partialDeriv 0 1 t y]) :
    ∃ x' y', c.IsTangencyAt t x' y' ∧ s(x, y) = s(x', y') := by
  obtain h | ⟨z, h⟩ | ⟨z, w, h⟩ | ⟨z, w, u, h⟩ := h
  · exact absurd (h.transversal x y hne hp) hd
  · exact absurd (h.transversal x y hne hp) hd
  · exact ⟨z, w, h, by_contra fun h' => hd (h.transversal x y hne hp h')⟩
  · exact absurd (h.transversal x y hne hp) hd

theorem IsSimpleAt.exists_isTripleAt (h : IsSimpleAt c t) {x y z : c.Point} (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) (pxy : c.pos t x = c.pos t y) (pyz : c.pos t y = c.pos t z) :
    ∃ x' y' z', c.IsTripleAt t x' y' z' ∧ ∀ u v w, u ≠ v → v ≠ w → u ≠ w → c.pos t u = c.pos t v →
      c.pos t v = c.pos t w → ({u, v, w} : Set c.Point) = {x', y', z'} := by
  have key (h' : c.HasNoTriplePoint t) : False := by
    obtain h' | h' | h' := h' x y z pxy pyz
    exacts [hxy h', hyz h', hxz h']
  obtain h | ⟨u, h⟩ | ⟨u, v, h⟩ | ⟨u, v, w, h⟩ := h
  · exact (key h.hasNoTriplePoint).elim
  · exact (key h.hasNoTriplePoint).elim
  · exact (key h.hasNoTriplePoint).elim
  · exact ⟨u, v, w, h, h.unique⟩

end Events

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas I J hM o p} {G : SurfaceFamily A} {S : Set F} {τ : ℝ}

/-- The coordinates of the surface at different points of `S` have no common values. -/
def HasDisjointCoordinates (A : FibreAtlas I J hM o p) (S : Set F) : Prop :=
  ∀ c ∈ S, ∀ c' ∈ S, ∀ x ∈ A.base c, ∀ x' ∈ A.base c',
    surfaceCoord I A.model c x = surfaceCoord I A.model c' x' → c = c'

/-- In coordinates at one point the derivatives of the motion are those of the jets, up to a linear
and a bilinear map. -/
theorem exists_transition (G : SurfaceFamily A) (hτ : τ ∈ Icc (0 : ℝ) 1) (c x : F) :
    ∃ (L : ℝ × ℝ →L[ℝ] E) (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] E), x ∈ A.base c →
      ∀ a : Fin G.numComponents × ℝ, G.shadow a.1 (τ, a.2) = x →
        let k := planeJet (G.plane c a.1) (τ, a.2)
        let D := fun m n => (curves G).partialDeriv m n τ (point G a)
        D 0 1 = L (k 1) ∧ D 0 2 = B (k 1) (k 1) + L (k 2) ∧ (k 1 = 0 → D 0 3 = L (k 3)) ∧
          D 1 0 = L (k 4) ∧ D 1 1 = B (k 4) (k 1) + L (k 5) := by
  by_cases h : x ∈ A.base c ∧ ∃ a : Fin G.numComponents × ℝ, G.shadow a.1 (τ, a.2) = x
  · obtain ⟨hx, a, rfl⟩ := h
    obtain ⟨L, B, h⟩ := G.exists_jet_transition hτ hx (A.mem_base (G.shadow a.1 (τ, a.2)))
    refine ⟨(A.model.symm : ℝ × ℝ →L[ℝ] E) ∘L L,
      (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) E (A.model.symm : ℝ × ℝ →L[ℝ] E)) ∘L B,
      fun _ b hb => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h b hb
    have key {u : E} {v w : ℝ × ℝ} (hu : A.model u = v) (hv : v = w) : u = A.model.symm w :=
      (A.model.eq_symm_apply).2 (hu.trans hv)
    refine ⟨key (model_partialDeriv_param hb 1) h₁, ?_,
      fun h0 => key (model_partialDeriv_param hb 3) (h₃ h0), key (model_partialDeriv_time hb) h₄,
      ?_⟩
    · exact (key (model_partialDeriv_param hb 2) h₂).trans (map_add _ _ _)
    · exact (key (model_partialDeriv_mixed hb) h₅).trans (map_add _ _ _)
  · exact ⟨0, 0, fun hx a ha => (h ⟨hx, a, ha⟩).elim⟩

/-- A degeneration is excluded if no points of the moving curves have it. -/
theorem avoids_of_points (hS : HasDisjointCoordinates A S) {k r m : ℕ}
    (Q : CurveFamily.Equations k r m)
    (h : ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ (x : Fin k → (curves G).Point) (j : Fin k → Fin 6 → ℝ × ℝ)
      (L : Fin k → ℝ × ℝ →L[ℝ] E) (B : Fin k → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] E),
      Function.Injective x →
      (∀ l, (curves G).partialDeriv 0 1 τ (x l) = L l (j l 1) ∧
        (curves G).partialDeriv 0 2 τ (x l) = B l (j l 1) (j l 1) + L l (j l 2) ∧
        (j l 1 = 0 → (curves G).partialDeriv 0 3 τ (x l) = L l (j l 3)) ∧
        (curves G).partialDeriv 1 0 τ (x l) = L l (j l 4) ∧
        (curves G).partialDeriv 1 1 τ (x l) = B l (j l 4) (j l 1) + L l (j l 5)) →
      (∀ l l', j l 0 - j l' 0 = 0 →
        (curves G).pos τ (x l) = (curves G).pos τ (x l') ∧ L l = L l' ∧ B l = B l') →
      ∀ μ, ¬∀ e, Q μ e j = 0) : G.Avoids S Q := by
  intro τ hτ pts hne μ c hc
  choose L B hL using exists_transition G (Ioo_subset_Icc_self hτ)
  refine h τ hτ (fun l => point G (pts l)) _ (fun l => L (c l) (G.shadow (pts l).1 (τ, (pts l).2)))
    (fun l => B (c l) (G.shadow (pts l).1 (τ, (pts l).2))) (fun l l' hll => ?_)
    (fun l => hL _ _ (hc l).2 _ rfl) (fun l l' hll => ?_) μ
  · by_contra hne'
    obtain h' | h' := lt_or_gt_of_ne hne'
    · exact hne _ _ h' (point_eq_iff.1 hll)
    · exact hne _ _ h' (point_eq_iff.1 hll.symm)
  · have h₂ : surfaceCoord I A.model (c l) (G.shadow (pts l).1 (τ, (pts l).2)) =
        surfaceCoord I A.model (c l') (G.shadow (pts l').1 (τ, (pts l').2)) := sub_eq_zero.1 hll
    have h₃ := hS _ (hc l).1 _ (hc l').1 _ (hc l).2 _ (hc l').2 h₂
    have h₄ : G.shadow (pts l).1 (τ, (pts l).2) = G.shadow (pts l').1 (τ, (pts l').2) := by
      rw [← A.coordPoint_surfaceCoord (hc l).2, h₂, h₃, A.coordPoint_surfaceCoord (hc l').2]
    simp only [pos_point, h₄, h₃, and_self]

/-- **General position excludes the degenerations**: if at every time the projection is generic or
has one singular moment, then none of them occurs in coordinates without common values. -/
theorem isNondegenerate_of_isSimpleAt (hS : HasDisjointCoordinates A S)
    (h : ∀ τ ∈ Ioo (0 : ℝ) 1, IsSimpleAt (curves G) τ) : G.IsNondegenerate S := by
  -- velocities that are proportional in the coordinates are proportional
  have key {τ : ℝ} {x y : (curves G).Point} {L L' : ℝ × ℝ →L[ℝ] E} {u v : ℝ × ℝ} {r : ℝ}
      (hx : (curves G).partialDeriv 0 1 τ x = L u) (hy : (curves G).partialDeriv 0 1 τ y = L' v)
      (hL : L = L') (huv : u - r • v = 0) :
      (curves G).partialDeriv 0 1 τ x = r • (curves G).partialDeriv 0 1 τ y := by
    rw [hx, hy, hL, sub_eq_zero.1 huv, map_smul]
  exact {
    flatCusp := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      have e₀ : j 0 1 = 0 := e 0
      have e₁ : j 0 2 = 0 := e 1
      obtain ⟨d₁, d₂, -⟩ := hD 0
      have hc := (h τ hτ).isCuspAt (d₁.trans (by simp [e₀]))
      exact hc.semicubical.ne_zero 0 (d₂.trans (by simp [e₀, e₁]))
    degenerateCusp := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      have e₀ : j 0 1 = 0 := e 0
      have e₁ : j 0 3 = μ 0 • j 0 2 := sub_eq_zero.1 (e 1)
      obtain ⟨d₁, d₂, d₃, -⟩ := hD 0
      have hc := (h τ hτ).isCuspAt (d₁.trans (by simp [e₀]))
      exact (not_linearIndependent_of_eq_smul (r := μ 0)
        ((d₃ e₀).trans (by simp [d₂, e₀, e₁]))).2 hc.semicubical
    slowCusp := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      have e₀ : j 0 1 = 0 := e 0
      have e₁ : j 0 5 = μ 0 • j 0 2 := sub_eq_zero.1 (e 1)
      obtain ⟨d₁, d₂, -, -, d₅⟩ := hD 0
      have hc := (h τ hτ).isCuspAt (d₁.trans (by simp [e₀]))
      exact (not_linearIndependent_of_eq_smul (r := μ 0) (d₅.trans (by simp [d₂, e₀, e₁]))).2
        hc.unfolds
    cuspOnBranch := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      have e₀ : j 0 1 = 0 := e 0
      have h₀ : (curves G).partialDeriv 0 1 τ (x 0) = 0 := (hD 0).1.trans (by simp [e₀])
      exact (((h τ hτ).isCuspAt h₀).transversal _ _ (hx.ne zero_ne_one)
        (hP 1 0 (e 1)).1.symm).ne_zero 0 h₀
    twoCusps := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      have e₀ : j 0 1 = 0 := e 0
      have e₁ : j 1 1 = 0 := e 1
      have hc := (h τ hτ).isCuspAt ((hD 0).1.trans (by simp [e₀]))
      exact hx.ne one_ne_zero ((hc.tangent_eq_zero_iff _).1 ((hD 1).1.trans (by simp [e₁])))
    cuspWithTangency := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      have e₀ : j 0 1 = 0 := e 0
      have hc := (h τ hτ).isCuspAt ((hD 0).1.trans (by simp [e₀]))
      obtain ⟨hp, hL, -⟩ := hP 1 2 (e 1)
      exact (not_linearIndependent_of_eq_smul (key (hD 1).1 (hD 2).1 hL (e 2))).1
        (hc.transversal _ _ (hx.ne (by decide)) hp)
    cuspWithTriple := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      have e₀ : j 0 1 = 0 := e 0
      have hc := (h τ hτ).isCuspAt ((hD 0).1.trans (by simp [e₀]))
      obtain h' | h' | h' := hc.hasNoTriplePoint _ _ _ (hP 2 1 (e 1)).1 (hP 3 1 (e 2)).1.symm
      exacts [hx.ne (by decide) h', hx.ne (by decide) h', hx.ne (by decide) h']
    osculation := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      obtain ⟨hp, hL, hB⟩ := hP 0 1 (e 0)
      have h₁ := key (hD 0).1 (hD 1).1 hL (e 1)
      have h₂ : (curves G).partialDeriv 0 2 τ (x 0) =
          μ 0 ^ 2 • (curves G).partialDeriv 0 2 τ (x 1) +
            μ 1 • (curves G).partialDeriv 0 1 τ (x 1) := by
        have e₂ : j 0 2 - μ 0 ^ 2 • j 1 2 - μ 1 • j 1 1 = 0 := e 2
        have e₁ : j 0 1 - μ 0 • j 1 1 = 0 := e 1
        rw [(hD 0).2.1, (hD 1).2.1, (hD 1).1, hL, hB, sub_eq_zero.1 e₁,
          sub_eq_iff_eq_add.1 (sub_eq_zero.1 e₂)]
        simp only [map_add, map_smul, _root_.smul_apply]
        module
      obtain ⟨y, z, ht, hyz⟩ := (h τ hτ).exists_isTangencyAt (hx.ne (by decide)) hp
        (not_linearIndependent_of_eq_smul h₁).1
      obtain ⟨r, hr, hs⟩ := ht.simple
      have h₀ := ht.tangent_ne_zero (x 1)
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hyz
      · have h₃ : r * μ 0 = 1 := smul_left_injective ℝ h₀ (by
          simp only [mul_smul, one_smul]
          rw [← h₁, ← hr])
        refine (not_linearIndependent_of_eq_smul (r := r ^ 2 * μ 1 * r) ?_).2 hs
        rw [mul_smul, ← hr, h₂, smul_add, smul_smul, ← mul_pow, h₃]
        module
      · obtain rfl : r = μ 0 := smul_left_injective ℝ h₀ (hr.symm.trans h₁)
        exact (not_linearIndependent_of_eq_smul (r := -μ 1) (by rw [h₂]; module)).2 hs
    slowTangency := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      obtain ⟨hp, hL, hB⟩ := hP 0 1 (e 0)
      have h₁ := key (hD 0).1 (hD 1).1 hL (e 1)
      have h₂ : (curves G).partialDeriv 1 0 τ (x 0) - (curves G).partialDeriv 1 0 τ (x 1) =
          μ 1 • (curves G).partialDeriv 0 1 τ (x 1) := by
        have e₂ : j 0 4 - j 1 4 - μ 1 • j 1 1 = 0 := e 2
        rw [(hD 0).2.2.2.1, (hD 1).2.2.2.1, (hD 1).1, hL, ← map_sub, sub_eq_zero.1 e₂, map_smul]
      obtain ⟨y, z, ht, hyz⟩ := (h τ hτ).exists_isTangencyAt (hx.ne (by decide)) hp
        (not_linearIndependent_of_eq_smul h₁).1
      have hs := ht.passes
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hyz
      · rw [h₁, h₂] at hs
        exact not_linearIndependent_smul _ _ _ hs
      · rw [← neg_sub, h₂] at hs
        exact (not_linearIndependent_of_eq_smul (neg_smul _ _).symm).2 hs
    tangencyOnBranch := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      obtain ⟨hp, hL, -⟩ := hP 0 1 (e 0)
      obtain ⟨y, z, ht, -⟩ := (h τ hτ).exists_isTangencyAt (hx.ne (by decide)) hp
        (not_linearIndependent_of_eq_smul (key (hD 0).1 (hD 1).1 hL (e 1))).1
      obtain h' | h' | h' := ht.hasNoTriplePoint _ _ _ hp (hP 2 1 (e 2)).1.symm
      exacts [hx.ne (by decide) h', hx.ne (by decide) h', hx.ne (by decide) h']
    twoTangencies := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      obtain ⟨hp, hL, -⟩ := hP 0 1 (e 0)
      obtain ⟨hp', hL', -⟩ := hP 2 3 (e 2)
      obtain ⟨y, z, ht, hyz⟩ := (h τ hτ).exists_isTangencyAt (hx.ne (by decide)) hp
        (not_linearIndependent_of_eq_smul (key (hD 0).1 (hD 1).1 hL (e 1))).1
      refine (not_linearIndependent_of_eq_smul (key (hD 2).1 (hD 3).1 hL' (e 3))).1
        (ht.transversal _ _ (hx.ne (by decide)) hp' fun h' => ?_)
      rw [← hyz, Sym2.eq_iff] at h'
      obtain ⟨h', -⟩ | ⟨h', -⟩ := h'
      exacts [hx.ne (by decide) h', hx.ne (by decide) h']
    tangencyWithTriple := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      obtain ⟨hp, hL, -⟩ := hP 0 1 (e 0)
      obtain ⟨y, z, ht, -⟩ := (h τ hτ).exists_isTangencyAt (hx.ne (by decide)) hp
        (not_linearIndependent_of_eq_smul (key (hD 0).1 (hD 1).1 hL (e 1))).1
      obtain h' | h' | h' := ht.hasNoTriplePoint _ _ _ (hP 3 2 (e 2)).1 (hP 4 2 (e 3)).1.symm
      exacts [hx.ne (by decide) h', hx.ne (by decide) h', hx.ne (by decide) h']
    quadruplePoint := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      have p₁ := (hP 1 0 (e 0)).1
      obtain ⟨u, v, w, -, ht⟩ := (h τ hτ).exists_isTripleAt (hx.ne (by decide : (1 : Fin 4) ≠ 0))
        (hx.ne (by decide : (0 : Fin 4) ≠ 2)) (hx.ne (by decide)) p₁ (hP 2 0 (e 1)).1.symm
      have h' : x 3 ∈ ({x 1, x 0, x 2} : Set (curves G).Point) := by
        rw [ht _ _ _ (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide)) p₁
          (hP 2 0 (e 1)).1.symm, ← ht (x 1) (x 0) (x 3) (hx.ne (by decide)) (hx.ne (by decide))
          (hx.ne (by decide)) p₁ (hP 3 0 (e 2)).1.symm]
        simp
      simp [hx.eq_iff] at h'
    twoTriples := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      have p₁ := (hP 1 0 (e 0)).1
      obtain ⟨u, v, w, -, ht⟩ := (h τ hτ).exists_isTripleAt (hx.ne (by decide : (1 : Fin 6) ≠ 0))
        (hx.ne (by decide : (0 : Fin 6) ≠ 2)) (hx.ne (by decide)) p₁ (hP 2 0 (e 1)).1.symm
      have h' : x 3 ∈ ({x 1, x 0, x 2} : Set (curves G).Point) := by
        rw [ht _ _ _ (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide)) p₁
          (hP 2 0 (e 1)).1.symm, ← ht (x 4) (x 3) (x 5) (hx.ne (by decide)) (hx.ne (by decide))
          (hx.ne (by decide)) (hP 4 3 (e 2)).1 (hP 5 3 (e 3)).1.symm]
        simp
      simp [hx.eq_iff] at h'
    slowTriple := avoids_of_points hS _ fun τ hτ x j L B hx hD hP μ e => by
      obtain ⟨p₁, L₁, -⟩ := hP 1 0 (e 0)
      obtain ⟨p₂, L₂, -⟩ := hP 2 0 (e 1)
      obtain ⟨u, v, w, ht, hu⟩ := (h τ hτ).exists_isTripleAt (hx.ne (by decide : (1 : Fin 3) ≠ 0))
        (hx.ne (by decide : (0 : Fin 3) ≠ 2)) (hx.ne (by decide)) p₁ p₂.symm
      obtain ⟨s, hs, hs'⟩ := ht.passes (L 0 (j 0 4 + μ 0 • j 0 1))
      rw [← hu (x 1) (x 0) (x 2) (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide)) p₁
        p₂.symm] at hs
      have h₁ : ∀ l, L l = L 0 → j l 4 + μ l • j l 1 = j 0 4 + μ 0 • j 0 1 → s ≠ x l := by
        rintro l hl e' rfl
        refine (not_linearIndependent_of_eq_smul (r := -μ l) ?_).2 hs'
        rw [← e', (hD l).2.2.2.1, (hD l).1, hl, map_add, map_smul]
        module
      obtain h' | h' | h' := hs
      exacts [h₁ 1 L₁ (sub_eq_zero.1 (e 2)) h', h₁ 0 rfl rfl h', h₁ 2 L₂ (sub_eq_zero.1 (e 3)) h'] }

/-- **A moving link without degenerations is a motion in general position.**  Let the coordinates of
the surface at the points of `S` cover the surface, and let those at different points have no common
values.  Then the projection of a moving link is in general position exactly when it is generic at
the times `0` and `1` and none of the degenerations occurs between them. -/
theorem isInGeneralPosition_iff_isNondegenerate (hS : ∀ x, ∃ c ∈ S, x ∈ A.base c)
    (hS' : HasDisjointCoordinates A S) : (curves G).IsInGeneralPosition ↔
      (curves G).IsGenericAt 0 ∧ (curves G).IsGenericAt 1 ∧ G.IsNondegenerate S := by
  constructor
  · intro h
    refine ⟨(h 0 (by simp)).resolve_right (by simp), (h 1 (by simp)).resolve_right (by simp),
      isNondegenerate_of_isSimpleAt hS' fun τ hτ => ?_⟩
    exact (h τ (Ioo_subset_Icc_self hτ)).imp_right And.right
  · rintro ⟨h₀, h₁, h⟩
    rw [isInGeneralPosition_iff]
    rw [isGenericAt_iff] at h₀ h₁
    intro τ hτ
    obtain rfl | h0 := hτ.1.eq_or_lt
    · exact .inl h₀
    obtain rfl | h1 := hτ.2.eq_or_lt
    · exact .inl h₁
    exact (h.isGenericAt_or_event hS ⟨h0, h1⟩).imp_right fun h' => ⟨⟨h0, h1⟩, h'⟩

end Published3.Links.MovingSurfaceLink
