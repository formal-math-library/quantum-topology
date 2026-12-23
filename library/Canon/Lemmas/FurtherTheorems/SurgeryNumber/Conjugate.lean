import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.EulerStructure.NormalGluing
import Canon.Lemmas.FurtherTheorems.SurgeryNumber.ChernClass
import Canon.Lemmas.FurtherTheorems.SurgeryNumber.ConjugatePiece

/-!
# The conjugate of a structure glued over a rational surgery

A spinᶜ structure of a rational surgery on a knot is glued from one of the exterior and one of the
new solid torus.  Its conjugate is glued from the conjugates, whose Chern classes are the negatives.

## Main results

* `FurtherTheorems.SurgeryNumber.exists_conj_fillingTube`
-/

open FurtherTheory.ChargeChern Manifold3.IsChargeStructure Set Knot.Tube SmoothEulerStructure
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.SurgeryNumber

/-- The Chern class depends on the class of the field alone. -/
theorem hasChernClassOn_congr {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {C : Set (ℝ × ℝ × ℝ → M)} {R : Set M} {u v : ∀ x : M, TangentSpace (𝓡 3) x}
    (huv : HomologousOn C R u v) {l : Knot.Link (𝓡 3) M 1} {W : Knot.Tube l}
    (h : HasChernClassOn C R W u) : HasChernClassOn C R W v := by
  obtain ⟨ū, ⟨u', hu, hop⟩, p, q, h₁, h₂, h₃⟩ := h
  exact ⟨ū, ⟨u', huv.symm.trans hu, hop⟩, p, q, h₁, h₂, h₃.trans huv⟩

/-- A field in normal form on a collar of a boundary torus, doubled, is in normal form on the chart
across the torus. -/
theorem smul_seam {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) {β : ℝ} (hβ : β = 1 ∨ β = -1) (i : Fin n)
    {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : ∀ q : ℝ × ℝ × ℝ, q.2.2 ∈ Icc (0 : ℝ) 1 → u (T i (polarMap 1 (β / 2) q)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap 1 (β / 2) q)) q (0, 0, -1))
    {p : ℝ × ℝ × ℝ} (hp : β * (1 - 2 * p.2.2) ∈ Icc (0 : ℝ) 1) :
    (2 : ℝ) • u (seam T i p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p (0, 0, β) := by
  have e : polarMap (3 / 2) (-1) p = polarMap 1 (β / 2) (p.1, p.2.1, β * (1 - 2 * p.2.2)) := by
    refine Prod.ext rfl ?_
    show ((3 / 2 + -1 * p.2.2 : ℝ) : ℂ) * _ = ((1 + β / 2 * (β * (1 - 2 * p.2.2)) : ℝ) : ℂ) * _
    congr 2
    rcases hβ with rfl | rfl <;> ring
  have h := hu (p.1, p.2.1, β * (1 - 2 * p.2.2)) hp
  rw [T.mfderiv_comp_polarMap, fderiv_polarMap, ← e] at h
  rw [Knot.SphereTube.seam_eq_polar]
  dsimp only
  rw [h, T.mfderiv_comp_polarMap, fderiv_polarMap]
  refine (T.smul_mfderiv_apply i _ _ _).trans (congrArg _ (Prod.ext (by simp) ?_))
  simp
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The opposite of a glued field** is glued from the opposites of its parts. -/
theorem homologous_neg_of_isGluedField [T2Space M] [CompactSpace M]
    [TopologicalSpace.MetrizableSpace M] [PathConnectedSpace M] {n : ℕ} {C : Knot.Link (𝓡 3) M n}
    {V : Knot.Tube C} {a a' b c : Option (Fin n) → ∀ x : M, TangentSpace (𝓡 3) x}
    (ha : ∀ i, HomologousOn (tubeCollar V 0 i) (tubePiece V i) (a i) (a' i))
    (hab : ∀ i, IsOppositeOn (tubeCollar V 0 i) (tubePiece V i) (a' i) (b i))
    (hb : ∀ i, HomologousOn (tubeCollar V 0 i) (tubePiece V i) (b i) (c i))
    {u₀ u₁ G v₀ v₁ H : ∀ x : M, TangentSpace (𝓡 3) x} (hgl : IsGluedField V u₀ u₁ G)
    (hG : IsRelativeVectorField (𝓡 3) G) (hu₀ : ∀ x ∈ V.exterior, a none x = u₀ x)
    (hu₁ : ∀ j, a (some j) = u₁) (hgl' : IsGluedField V v₀ v₁ H)
    (hH : IsRelativeVectorField (𝓡 3) H) (hv₀ : ∀ x ∈ V.exterior, c none x = v₀ x)
    (hv₁ : ∀ j, c (some j) = v₁) : Homologous (𝓡 3) H fun x => -G x := by
  have hw := isWall_tube V V.isPreconnected_exterior 0
  have hturn := hw.continuous_turn.comp (Continuous.prodMk_right 0)
  obtain ⟨g₁, hg₁, -⟩ := hw.exists_isCut (fun i => (ha i).1) isOpen_univ (subset_univ _)
  obtain ⟨g₂, hg₂, -⟩ := hw.exists_isCut (fun i => (ha i).2.1) isOpen_univ (subset_univ _)
  obtain ⟨g₃, hg₃, -⟩ := hw.exists_isCut (fun i => (hb i).1) isOpen_univ (subset_univ _)
  obtain ⟨g₄, hg₄, -⟩ := hw.exists_isCut (fun i => (hb i).2.1) isOpen_univ (subset_univ _)
  have h₁ := homologous_glue_of_isGluedField hgl hG hu₀ hu₁ (by simp) hg₁
    (isRelativeVectorField_glue hw.toIsPieces hg₁ (isPieceField_of_isRelativeOn fun i => (ha i).1)
      hturn)
  have h₂ := homologous_glue_of_isGluedField hgl' hH hv₀ hv₁ (by simp) hg₄
    (isRelativeVectorField_glue hw.toIsPieces hg₄ (isPieceField_of_isRelativeOn fun i => (hb i).2.1)
      hturn)
  exact ((h₂.trans (hw.homologous_glue hb hg₃ hg₄).symm).trans
    (hw.homologous_glue_neg (fun i => (ha i).2.1) (fun i => (hb i).1) hab hg₂ hg₃)).trans
      (h₁.trans (hw.homologous_glue ha hg₁ hg₂)).neg.symm

variable {o : Manifold.Orientation (𝓡 3) M}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Knot.Tube K}
  {m : ℤ} {r : ℕ} {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {C : Knot.Link (𝓡 3) M 1} {V : Knot.Tube C} {x y : ℤ}

/-- **The opposite on the exterior**, carried to the surgery, is an opposite there up to homology:
the two parallels through which they turn are not opposite.  A field in normal form is carried to
one. -/
theorem exists_isOppositeOn_carried
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U (fun _ => m) (fun _ => r) o ψ)
    (hd : r * x - m * y = 1)
    (h : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I))))
    {u u' ū v v' : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y}
    (hu : HomologousOn (range fun i => collar U i 1) U.exterior u u')
    (hop : IsOppositeOn (range fun i => collar U i 1) U.exterior u' ū)
    (hv : HomologousOn (range fun i => collar U i 1) U.exterior ū v)
    (hvv : IsOppositeOn (range fun i => collar U i 1) U.exterior v v') :
    (∀ i (q : ℝ × ℝ × ℝ), q.2.2 ∈ Icc (0 : ℝ) 1 →
      carried ψ K.complement v (V i (polarMap 1 (1 / 2) q)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => V i (polarMap 1 (1 / 2) q)) q (0, 0, -1)) ∧
    ∃ w : ∀ x : M, TangentSpace (𝓡 3) x,
      HomologousOn (range (turnedCollar V 0)) V.exterior (carried ψ K.complement u)
        (carried ψ K.complement u') ∧
      IsOppositeOn (range (turnedCollar V 0)) V.exterior (carried ψ K.complement u') w ∧
      HomologousOn (range (turnedCollar V 0)) V.exterior w (carried ψ K.complement v) := by
  have := hψ.1
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hemb := isOpenEmbeddingOn_of_isSurgeryMap hψ
  have hc := isCollarImage_fillingTube hd h
  have hR := U.exterior_subset_coe_complement
  have hRc := U.isPreconnected_exterior
  have hE := image_exterior_fillingTube hψ hd h
  have hd' : (r : ℝ) * x - m * y = 1 := by exact_mod_cast hd
  have hdet : -(m : ℝ) * y - ((r : ℤ) : ℝ) * -x ≠ 0 := by
    have : -(m : ℝ) * y - ((r : ℤ) : ℝ) * -x = 1 := by push_cast; linarith
    rw [this]
    exact one_ne_zero
  have hu' := hE ▸ hemb.homologousOn_carried hc hR hRc hu
  have hv' := hE ▸ hemb.homologousOn_carried hc hR hRc hv
  have hop' := hE ▸ hemb.isOppositeOn_carried hc hR hop
  refine ⟨fun i q hq => (((isOppositeOn_planeCollar_iff V hdet).1
    (hemb.isOppositeOn_carried hc hR hvv)).1 i q hq).1, ?_⟩
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, -(m : ℝ) + t * (0 - -m) ≠ 0 ∨ -(x : ℝ) + t * (-1 - -x) ≠ 0 := by
    intro t ht
    by_contra! h0
    have h1 : 1 - t + r * t = 0 := by linear_combination -(1 - t) * hd' - r * h0.2 + y * h0.1
    obtain rfl : t = 1 := by linarith [ht.2, mul_nonneg r.cast_nonneg ht.1]
    linarith [h0.2]
  obtain ⟨w, hw, hw'⟩ := exists_isOppositeOn_planeCollar V (b' := 1) (d' := 0) hdet (by norm_num)
    hne hu'.2.1 hv'.1 hop'
  rw [← planeCollar_eq_turnedCollar]
  exact ⟨w, homologousOn_planeCollar V hdet (by norm_num) hu', hw,
    homologousOn_planeCollar V hdet (by norm_num) (hw'.symm.trans hv')⟩

/-- **The conjugate of a glued structure** is glued from structures of the exterior and of the solid
torus with the opposite Chern classes. -/
theorem exists_conj_fillingTube [TopologicalSpace.MetrizableSpace M]
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U (fun _ => m) (fun _ => r) o ψ)
    (hd : r * x - m * y = 1)
    (h : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I)))) {k : ℤ}
    {u : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y}
    (hu : IsChargeField U (fun _ => k) u) {u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu₀ : ∀ y ∈ U.exterior, u₀ (ψ y) = mfderiv (𝓡 3) (𝓡 3) ψ y (u y))
    {l : Knot.Link (𝓡 3) M 1} {W : Knot.Tube l}
    (hu₁ : HasChernClassOn {innerCollar V 0} (solidTorus V 0) W u₁) (hgl : IsGluedField V u₀ u₁ G)
    (hG : IsRelativeVectorField (𝓡 3) G) :
    ∃ (v : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
      (v₀ v₁ H : ∀ x : M, TangentSpace (𝓡 3) x) (hH : IsRelativeVectorField (𝓡 3) H)
      (W' : Knot.Tube l.reverse),
      IsChargeField U (fun _ => -k) v ∧
      (∀ y ∈ U.exterior, v₀ (ψ y) = mfderiv (𝓡 3) (𝓡 3) ψ y (v y)) ∧
      HasChernClassOn {innerCollar V 0} (solidTorus V 0) W' v₁ ∧ IsGluedField V v₀ v₁ H ∧
      SmoothEulerStructure.mk H hH = (SmoothEulerStructure.mk G hG).conj := by
  have := hψ.1
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨hcpt, -⟩ := hψ.compactSpace_and_metrizableSpace
  have hpc : PathConnectedSpace M := hψ.isOrientedDehnSurgery.pathConnectedSpace
  have hemb := isOpenEmbeddingOn_of_isSurgeryMap hψ
  obtain ⟨c, T, hc, hlk⟩ := hu
  -- the opposite on the exterior
  obtain ⟨e', ē, f, f', T', he, hop, hf, hop', hcl⟩ := exists_hasChernClassOn_reverse U (Or.inl rfl)
    (R := U.exterior) (fun p => by
      rw [U.apply_mem_exterior_iff, depth]
      constructor <;> intro <;> linarith)
    (fun q hq => by
      rw [U.interior_exterior]
      exact not_not.2 (U.apply_mem_closedTube_iff.2
        (norm_eq_one_of_collar U (Or.inl rfl) hq rfl).le))
    (range_unique (f := fun i => collar U i 1) ▸ hc)
  -- the opposite on the solid torus
  have hS : V.closedTube = solidTorus V 0 := iSup_unique (solidTorus V)
  obtain ⟨z', z₁, g, g', W', hz, hopz, hg, hopz', hclz⟩ := exists_hasChernClassOn_reverse V
    (Or.inr rfl) (R := solidTorus V 0) (fun p => by
      rw [← hS, V.apply_mem_closedTube_iff, depth]
      constructor <;> intro <;> linarith)
    (fun q hq => by
      rw [← hS, V.interior_closedTube]
      exact fun hm => (V.apply_mem_openTube_iff.1 hm).ne
        (norm_eq_one_of_collar V (Or.inr rfl) hq rfl)) hu₁
  have hU := range_unique (f := fun i => collar U i 1)
  -- the opposite of the exterior in the surgery
  obtain ⟨hnf, w, hw₁, hw₂, hw₃⟩ := exists_isOppositeOn_carried hψ hd h (hU.symm ▸ he)
    (hU.symm ▸ hop) (hU.symm ▸ hf) (hU.symm ▸ hop')
  have hf₂ := homologousOn_smul hf.2.1 (two_pos (α := ℝ))
  have hw₄ := homologousOn_smul hw₃.2.1 (two_pos (α := ℝ))
  have hg₂ := homologousOn_smul hg.2.1 (two_pos (α := ℝ))
  -- the glued field
  obtain ⟨H, hH, hglH⟩ := V.exists_isGluedField_of_normal hw₄.2.1.1 (hS ▸ hg₂.2.1.1) hw₄.2.1.2.1
    (hS ▸ hg₂.2.1.2.1)
    (fun i p hp => smul_seam V (Or.inl rfl) i (hnf i) ⟨by linarith [hp.2], by linarith [hp.1]⟩)
    (fun i p hp => smul_seam V (Or.inr rfl) i (fun q hq => by
      have := (hopz'.1 _ rfl q hq).1
      rw [Knot.SphereTube.collar_eq_polar] at this
      rwa [Subsingleton.elim i 0]) ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  refine ⟨fun y => (2 : ℝ) • f y, _, _, H, hH, W', ⟨c.reverse, T', ?_, fun j => ?_⟩,
    fun y hy => ?_, hasChernClassOn_congr hg₂ hclz, hglH, ?_⟩
  · rw [hU]
    exact hasChernClassOn_congr hf₂ hcl
  · obtain ⟨P, hP0, hP1, hP⟩ := hlk j
    refine ⟨P.reorient ![true, false], fun t => hP0 _, fun t => hP1 _, ?_⟩
    rw [P.sphereLinkingNumber_reorient_of_ne (by decide), hP]
  · exact (congrArg ((2 : ℝ) • ·)
      (hemb.carried_apply f (U.exterior_subset_coe_complement hy))).trans
        ((mfderiv (𝓡 3) (𝓡 3) ψ y).map_smul 2 (f y)).symm
  · rw [conj_mk_eq_mk_neg hG]
    refine Quotient.sound (homologous_neg_of_isGluedField (V := V)
      (a := fun i => i.elim (carried ψ K.complement u) fun _ => u₁)
      (a' := fun i => i.elim (carried ψ K.complement e') fun _ => z')
      (b := fun i => i.elim w fun _ => z₁)
      (c := fun i => i.elim (fun x => (2 : ℝ) • carried ψ K.complement f x)
        fun _ x => (2 : ℝ) • g x) ?_ ?_ ?_ hgl hG (fun x hx => ?_) (fun _ => rfl) hglH hH
      (fun _ _ => rfl) fun _ => rfl)
    · rintro (_ | j)
      · exact hw₁
      · obtain rfl := Subsingleton.elim j 0
        exact hz
    · rintro (_ | j)
      · exact hw₂
      · obtain rfl := Subsingleton.elim j 0
        exact hopz
    · rintro (_ | j)
      · exact hw₃.trans hw₄
      · obtain rfl := Subsingleton.elim j 0
        exact hg.trans hg₂
    · rw [← image_exterior_fillingTube hψ hd h] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact (hemb.carried_apply u (U.exterior_subset_coe_complement hy)).trans (hu₀ y hy).symm

end FurtherTheorems.SurgeryNumber
