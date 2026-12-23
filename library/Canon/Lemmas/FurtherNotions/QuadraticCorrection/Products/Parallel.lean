/-
The core of a handle against a disc in the boundary.
-/
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.Discs
import Canon.Lemmas.FurtherNotions.SpinSurface.HandleParts

/-!
# Discs in the boundary of a 2-handlebody

A handle of a 2-handlebody with a collar of its attaching region in the 3-sphere is contractible.
So the core of the handle, closed by the cone on the core of the tube, has for a two-cocycle the
value of every disc of the boundary near the handle with a parallel as rim, closed by the cone on
the parallel.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_collarMap`: the handles with their collars.
* `FurtherNotions.QuadraticCorrection.capValue_eq_sub_discValue`: the value of the closed core.
-/

open Set Metric AlgebraicTopology Topology
open FloerTheory.NegativeDefinite FloerTheory.NegativeDefinite.SpinC
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

/-- The bidisc with a collar of radius `a` along the solid torus `S¹ × D²`. -/
def collaredBidisc (a : ℝ) : Set (ℂ × ℂ) :=
  closedBall 0 1 ×ˢ closedBall 0 1 ∪ sphere 0 1 ×ˢ closedBall 0 a

theorem norm_real_mul_le (s : unitInterval) (w : ℂ) : ‖((s : ℝ) : ℂ) * w‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
  exact mul_le_of_le_one_left (norm_nonneg w) s.2.2

/-- The bidisc with its collar is contractible. -/
instance (a : ℝ) : ContractibleSpace ↥(collaredBidisc a) := by
  have hmem : ∀ x : unitInterval × ↥(collaredBidisc a),
      ((x.2 : ℂ × ℂ).1, ((x.1 : ℝ) : ℂ) * (x.2 : ℂ × ℂ).2) ∈ collaredBidisc a := fun x =>
    x.2.2.imp (fun h => ⟨h.1, mem_closedBall_zero_iff.2
      ((norm_real_mul_le _ _).trans (mem_closedBall_zero_iff.1 h.2))⟩)
      fun h => ⟨h.1, mem_closedBall_zero_iff.2
        ((norm_real_mul_le _ _).trans (mem_closedBall_zero_iff.1 h.2))⟩
  let p : C(↥(collaredBidisc a), closedBall (0 : ℂ) 1) :=
    ⟨fun q => ⟨(q : ℂ × ℂ).1, q.2.elim (fun h => h.1) fun h => sphere_subset_closedBall h.1⟩,
      by fun_prop⟩
  let ι : C(closedBall (0 : ℂ) 1, ↥(collaredBidisc a)) :=
    ⟨fun z => ⟨(z, 0), Or.inl ⟨z.2, mem_closedBall_self zero_le_one⟩⟩, by fun_prop⟩
  exact ContinuousMap.HomotopyEquiv.contractibleSpace (Y := closedBall (0 : ℂ) 1)
    ⟨p, ι, ⟨{ toFun := fun x => ⟨_, hmem x⟩
              continuous_toFun := by fun_prop
              map_zero_left := fun q => Subtype.ext (Prod.ext rfl (by simp [ι]))
              map_one_left := fun q => Subtype.ext (Prod.ext rfl (by simp)) }⟩, .refl _⟩

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W]

/-- Two points of the tubes over unit complex numbers agree only if they are equal. -/
theorem eq_of_apply_arg_eq (T : Knot.Tube L) {i j : Fin m} {q q' : ℂ × ℂ} (hq : ‖q.1‖ = 1)
    (hq' : ‖q'.1‖ = 1) (e : T i (Complex.arg q.1, q.2) = T j (Complex.arg q'.1, q'.2)) :
    i = j ∧ q = q' := by
  obtain ⟨hij, hw, k, hk⟩ := T.injective e
  refine ⟨hij, Prod.ext (Complex.ext_norm_arg (hq.trans hq'.symm) ?_) hw⟩
  have h := Complex.arg_mem_Ioc q.1
  have h' := Complex.arg_mem_Ioc q'.1
  have hπ := Real.pi_pos
  have h1 : (k : ℝ) < 1 := by
    by_contra hn
    nlinarith [h.2, h'.1, not_lt.1 hn]
  have h2 : (-1 : ℝ) < k := by
    by_contra hn
    nlinarith [h.1, h'.2, not_lt.1 hn]
  have hk0 : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact sub_eq_zero.1 hk

variable [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **Handles with collars.**  The handles of a 2-handlebody and the collars of their attaching
regions in the 3-sphere are disjoint copies of the bidisc with a collar. -/
theorem exists_collarMap (h : Lasagna.IsHandleMaps oW T b η) (a : ℝ) :
    ∃ κ : Fin m → C(↥(collaredBidisc a), W),
      (∀ i (q : ↥(collaredBidisc a)), ‖(q : ℂ × ℂ).2‖ ≤ 1 → κ i q = η i q) ∧
      (∀ i (q : ↥(collaredBidisc a)), ‖(q : ℂ × ℂ).1‖ = 1 →
        κ i q = b (T i (Complex.arg (q : ℂ × ℂ).1, (q : ℂ × ℂ).2))) ∧
      ∀ i j q q', κ i q = κ j q' → i = j ∧ q = q' := by
  have hS : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (x : EuclideanSpace ℝ (Fin 4)) ∈ closedBall 0 1 := fun x => sphere_subset_closedBall x.2
  let f : Fin m → ℂ × ℂ → W := fun i q =>
    if ‖q.2‖ ≤ 1 then η i q else b (T i (Complex.arg q.1, q.2))
  have hη : ∀ i q, ‖q.2‖ ≤ 1 → f i q = η i q := fun i q hq => if_pos hq
  have hb : ∀ i q, ‖q.1‖ = 1 → f i q = b (T i (Complex.arg q.1, q.2)) := fun i q hq => by
    by_cases hq2 : ‖q.2‖ ≤ 1
    · exact (hη i q hq2).trans ((h.ball_eq_handle_iff (mem_closedBall_zero_iff.1 (hS _))
        ⟨mem_closedBall_zero_iff.2 hq.le, mem_closedBall_zero_iff.2 hq2⟩).2 ⟨hq, rfl⟩).symm
    · exact if_neg hq2
  have hc : ∀ i, ContinuousOn (f i) (collaredBidisc a) := fun i => by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_closedBall.prod isClosed_closedBall)
      (isClosed_sphere.prod isClosed_closedBall)
    · exact (h.continuousOn_handle i).congr fun q hq => hη i q (mem_closedBall_zero_iff.1 hq.2)
    · refine ContinuousOn.congr (f := fun q => b (T i (Complex.arg q.1, q.2))) ?_ fun q hq =>
        hb i q (mem_sphere_zero_iff_norm.1 hq.1)
      refine h.continuousOn_ball.comp (continuous_subtype_val.comp_continuousOn
        ((SpinSurface.continuousOn_apply_arg T i).mono fun q hq => ?_)) fun q _ => hS _
      exact ne_zero_of_mem_unit_sphere ⟨q.1, hq.1⟩
  refine ⟨fun i => ⟨(collaredBidisc a).domRestrict (f i), (hc i).domRestrict⟩, fun i q => hη i q,
    fun i q => hb i q, fun i j q q' e => ?_⟩
  have e : f i q = f j q' := e
  suffices i = j ∧ (q : ℂ × ℂ) = q' from ⟨this.1, Subtype.ext this.2⟩
  have key : ∀ {i j} {q q' : ℂ × ℂ}, q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 →
      ‖q'.1‖ = 1 → f i q = f j q' → i = j ∧ q = q' := fun {i j q q'} hq hq' e => by
    rw [hη i q (mem_closedBall_zero_iff.1 hq.2), hb j q' hq'] at e
    obtain ⟨h1, h2⟩ := (h.ball_eq_handle_iff (mem_closedBall_zero_iff.1 (hS _)) hq).1 e.symm
    exact eq_of_apply_arg_eq T h1 hq' (Subtype.ext h2.symm)
  rcases q.2 with hq | hq <;> rcases q'.2 with hq' | hq'
  · rw [hη i q (mem_closedBall_zero_iff.1 hq.2), hη j q' (mem_closedBall_zero_iff.1 hq'.2)] at e
    exact (h.handle_eq_handle_iff hq hq').1 e
  · exact key hq (mem_sphere_zero_iff_norm.1 hq'.1) e
  · exact (key hq' (mem_sphere_zero_iff_norm.1 hq.1) e.symm).imp Eq.symm Eq.symm
  · have h1 := mem_sphere_zero_iff_norm.1 hq.1
    have h2 := mem_sphere_zero_iff_norm.1 hq'.1
    rw [hb i q h1, hb j q' h2] at e
    exact eq_of_apply_arg_eq T h1 h2 (Subtype.ext (h.injOn_ball (hS _) (hS _) e))

/-- A disc of the boundary with a parallel as rim which meets the 3-sphere only in the tubes lies
in the handle with its collar. -/
theorem exists_comp_collarMap_eq (h : Lasagna.IsHandleMaps oW T b η) {a : ℝ}
    {κ : Fin m → C(↥(collaredBidisc a), W)}
    (hκη : ∀ i (q : ↥(collaredBidisc a)), ‖(q : ℂ × ℂ).2‖ ≤ 1 → κ i q = η i q)
    (hκb : ∀ i (q : ↥(collaredBidisc a)), ‖(q : ℂ × ℂ).1‖ = 1 →
      κ i q = b (T i (Complex.arg (q : ℂ × ℂ).1, (q : ℂ × ℂ).2)))
    (hκ : ∀ i j q q', κ i q = κ j q' → i = j ∧ q = q') {i : Fin m}
    {D : C(closedBall (0 : ℂ) 1, W)} (hrim : ∃ c q, D c = κ i q)
    (hbd : ∀ c, D c ∈ (𝓡∂ 4).boundary W)
    (hoff : ∀ c, ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ (k : Fin m) (t : ℝ) (w : ℂ), ‖w‖ ≤ a → T k (t, w) ≠ p) → D c ≠ b p) :
    ∃ D' : C(closedBall (0 : ℂ) 1, ↥(collaredBidisc a)), (κ i).comp D' = D := by
  have := h.t2Space
  have : CompactSpace ↥(collaredBidisc a) := isCompact_iff_compactSpace.1
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).union
      ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)))
  -- every point lies in some handle or collar
  have hcover : ∀ c, ∃ k, D c ∈ range (κ k) := fun c => by
    rcases SpinSurface.ball_or_handle_of_isHandleMaps h (D c) with ⟨x, hx, e⟩ | ⟨k, q, hq, e⟩
    · rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hx1 | hx1
      · refine ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((IsLocalDiffeomorphAt.isInteriorPoint_iff (n := ∞) (by simp)
            (h.isLocalDiffeomorphAt_ball hx1)).1 BoundarylessManifold.isInteriorPoint) ?_).elim
        rw [e]
        exact hbd c
      · by_contra hn
        refine hoff c ⟨x, mem_sphere_zero_iff_norm.2 hx1⟩ (fun k t w hw hp => hn ⟨k, ?_⟩) e.symm
        refine ⟨⟨(Circle.exp t, w), Or.inr ⟨(Circle.exp t).2, mem_closedBall_zero_iff.2 hw⟩⟩, ?_⟩
        rw [hκb k _ (Circle.norm_coe _), T.apply_arg_exp, hp, ← e]
    · exact ⟨k, ⟨q, Or.inl hq⟩, (hκη k _ (mem_closedBall_zero_iff.1 hq.2)).trans e⟩
  have hcl : ∀ k, IsClosed (D ⁻¹' range (κ k)) := fun k =>
    (isCompact_range (map_continuous _)).isClosed.preimage (map_continuous D)
  have huniv : D ⁻¹' range (κ i) = univ := by
    refine IsClopen.eq_univ ⟨hcl i, ?_⟩ ?_
    · have e : D ⁻¹' range (κ i) = (⋃ k, ⋃ _ : k ≠ i, D ⁻¹' range (κ k))ᶜ := by
        ext c
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        constructor
        · rintro ⟨q, hq⟩ k hk ⟨q', hq'⟩
          exact hk (hκ k i q' q (hq'.trans hq.symm)).1
        · intro hc
          obtain ⟨k, hk⟩ := hcover c
          by_cases hki : k = i
          · exact hki ▸ hk
          · exact (hc k hki hk).elim
      rw [e]
      exact (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
        hcl k).isOpen_compl
    · obtain ⟨c, q, e⟩ := hrim
      exact ⟨c, q, e.symm⟩
  have hemb : IsEmbedding (κ i) := ((map_continuous (κ i)).isClosedEmbedding fun q q' e =>
    (hκ i i q q' e).2).isEmbedding
  choose D' hD' using fun c => (huniv.symm ▸ mem_univ c : c ∈ D ⁻¹' range (κ i))
  exact ⟨⟨D', hemb.continuous_iff.2 ((map_continuous D).congr fun c => (hD' c).symm)⟩,
    ContinuousMap.ext hD'⟩

variable {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {R G : Type*} [CommRing R] [AddCommGroup G]
  [Module R G]

/-- **The value of the closed core.**  For a two-cocycle the core of a handle closed by the cone
on the core of the tube has the value of a disc `D` of the boundary closed by the cone on its rim,
when the rim is the parallel of radius `a` and `D` meets the 3-sphere only in the tubes of this
radius. -/
theorem capValue_eq_sub_discValue (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    {y : singularCochain W G 2} (hy : singularCoboundary R W G 2 y = 0) (i : Fin m) {a : ℝ}
    (ha : 0 ≤ a) {D : C(closedBall (0 : ℂ) 1, W)}
    (hrim : ∀ z : Circle, D (discRim z) = b (T i (Complex.arg (z : ℂ), a)))
    (hbd : ∀ c, D c ∈ (𝓡∂ 4).boundary W)
    (hoff : ∀ c, ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ (k : Fin m) (t : ℝ) (w : ℂ), ‖w‖ ≤ a → T k (t, w) ≠ p) → D c ≠ b p) :
    capValue φ y i = discValue y ((ballMap φ).comp (coneDisc T i a)) - discValue y D := by
  have h := SpinSurface.isHandleMaps hW
  obtain ⟨κ, hκη, hκb, hκ⟩ := exists_collarMap h a
  have hl : ∀ p : unitInterval × Circle,
      ((p.2 : ℂ), ((p.1 : ℝ) : ℂ) * (a : ℂ)) ∈ collaredBidisc a := fun p =>
    Or.inr ⟨p.2.2, mem_closedBall_zero_iff.2 ((norm_real_mul_le _ _).trans
      (by rw [Complex.norm_real, Real.norm_of_nonneg ha]))⟩
  let l : C(unitInterval × Circle, ↥(collaredBidisc a)) := ⟨fun p => ⟨_, hl p⟩, by fun_prop⟩
  have hκl : ∀ p, κ i (l p) = b (T i (Complex.arg (p.2 : ℂ), ((p.1 : ℝ) : ℂ) * (a : ℂ))) :=
    fun p => hκb i _ (Circle.norm_coe _)
  obtain ⟨D', rfl⟩ := exists_comp_collarMap_eq h hκη hκb hκ (i := i) (D := D)
    ⟨discRim 1, l (1, 1), by rw [hrim, hκl]; simp⟩ hbd hoff
  obtain ⟨K, hK⟩ := exists_coboundary_eq R (y := singularCochainMap R G 2 (κ i) y)
    (by rw [← singularCochainMap_singularCoboundary, hy, map_zero])
  -- the cones on the parallels
  let H : C(unitInterval × closedBall (0 : ℂ) 1, W) := (ballMap φ).comp ((coneFamily T i).comp
    ⟨fun p => (((p.1 : ℝ) : ℂ) * (a : ℂ), p.2), by fun_prop⟩)
  have key := discValue_sub_eq_of_homotopy R hy hK H l fun r z => by
    rw [hκl]
    refine (hW.1 _).symm.trans (congrArg b ?_)
    show ‖(z : ℂ)‖ • _ = _
    rw [Circle.norm_coe, one_smul]
    rfl
  have hval : ∀ E : C(closedBall (0 : ℂ) 1, ↥(collaredBidisc a)),
      discValue y ((κ i).comp E) = loopValue K (E.comp discRim) := fun E => by
    rw [← discValue_map R, ← hK, discValue_coboundary]
  let E : C(closedBall (0 : ℂ) 1, ↥(collaredBidisc a)) :=
    ⟨fun c => ⟨(c, 0), Or.inl ⟨c.2, mem_closedBall_self zero_le_one⟩⟩, by fun_prop⟩
  have hE : coreDisc φ i ⟨0, mem_closedBall_self zero_le_one⟩ = (κ i).comp E :=
    ContinuousMap.ext fun c => (hW.2.1 i _).symm.trans (hκη i (E c) (by simp [E])).symm
  have h0 : l.comp (annulusRim 0) = E.comp discRim :=
    ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (by
      show (((0 : unitInterval) : ℝ) : ℂ) * (a : ℂ) = 0
      simp))
  have h1 : l.comp (annulusRim 1) = D'.comp discRim := ContinuousMap.ext fun z =>
    (hκ i i _ _ ((hκl (1, z)).trans (by
      rw [← ContinuousMap.comp_apply, ← ContinuousMap.comp_assoc, ContinuousMap.comp_apply, hrim]
      simp))).2
  have hH : ∀ (r : unitInterval) (w : ℂ), ((r : ℝ) : ℂ) * (a : ℂ) = w →
      H.comp ⟨fun c => (r, c), by fun_prop⟩ = (ballMap φ).comp (coneDisc T i w) := by
    rintro r _ rfl
    rfl
  rwa [h0, h1, ← hval, ← hval, ← hE, hH 0 0 (by simp), hH 1 a (by simp)] at key

end FurtherNotions.QuadraticCorrection

end
