/-
The exterior of a fibre of a Seifert fibration of the 3-sphere is Seifert fibred.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Shell
import Canon.Lemmas.Knot.Cable.GroupPieces
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Lemmas.Manifold3.TorusKnotSurgery.EquivariantTube
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibredGluing

/-!
# Seifert fibred knot exteriors

If the fibres of a Seifert fibration that meet an open solid torus are its circles of constant disc
coordinate, then the complement of the solid torus is Seifert fibred by the fibres that it contains.
Near the boundary torus these are the circles of a half-open annulus times the circle.  The torus
knots have tubes of this kind.

## Main results

* `FurtherTheorems.GraphKnot.isOrientableManifold_exterior`
* `FurtherTheorems.GraphKnot.nonempty_seifertFibration_compl_image`: a fibred solid torus is removed.
* `FurtherTheorems.GraphKnot.exists_seifertFibration_tube`: the fibration near a torus knot.
* `FurtherTheorems.GraphKnot.nonempty_seifertFibration_exterior_torusKnot`
-/

open Set Topology Metric Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphKnot

/-- The exterior of a tube of a knot in an oriented 3-manifold is an orientable 3-manifold. -/
theorem isOrientableManifold_exterior {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [IsManifold (𝓡 3) ∞ M]
    [SecondCountableTopology M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)
    (o : Manifold.Orientation (𝓡 3) M) : IsOrientableManifold ↥T.exterior := by
  have : SecondCountableTopology (GaugeAnalysis.KnotExterior.Shell T) :=
    inferInstanceAs (SecondCountableTopology ↥T.exterior)
  have h : IsManifold (𝓡∂ 3) 1 (GaugeAnalysis.KnotExterior.Shell T) :=
    IsManifold.of_le (n := ∞) (by simp)
  show IsOrientableManifold (GaugeAnalysis.KnotExterior.Shell T)
  exact ⟨inferInstance, inferInstance, inferInstance, h,
    ⟨o.comap GaugeAnalysis.KnotExterior.Shell.val
      (GaugeAnalysis.KnotExterior.Shell.contMDiff_val.of_le (by simp))
      GaugeAnalysis.KnotExterior.Shell.bijective_mfderiv_val⟩⟩

/-- The image of a closed solid torus is closed. -/
theorem isClosed_image_norm_snd_le {X : Type*} [TopologicalSpace X] [T2Space X] {φ : Circle × ℂ → X}
    (hφ : Continuous φ) (r : ℝ) : IsClosed (φ '' {x | ‖x.2‖ ≤ r}) := by
  have h : {x : Circle × ℂ | ‖x.2‖ ≤ r} = univ ×ˢ closedBall 0 r := by
    ext x
    simp
  exact ((h ▸ isCompact_univ.prod (isCompact_closedBall 0 r)).image hφ).isClosed

/-- The half-open annulus. -/
private def collar : Set (Circle × Icc (0 : ℝ) 1) := {p | (p.2 : ℝ) < 1}

private theorem isOpen_collar : IsOpen collar :=
  isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const

/-- The half-open annulus between the circles of radius `1` and `2`. -/
private def ring (p : collar) : ℂ := ((1 + (p.1.2 : ℝ) : ℝ) : ℂ) * (p.1.1 : ℂ)

private theorem norm_ring (p : collar) : ‖ring p‖ = 1 + (p.1.2 : ℝ) := by
  rw [ring, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [p.1.2.2.1])]

private theorem isEmbedding_ring : IsEmbedding ring := by
  have h : IsEmbedding fun p : Circle × Icc (0 : ℝ) 1 =>
      ((1 + (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ) := by
    refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
    rintro ⟨u, s⟩ ⟨v, t⟩ h
    have hn : ∀ (u : Circle) (s : Icc (0 : ℝ) 1), ‖((1 + (s : ℝ) : ℝ) : ℂ) * (u : ℂ)‖ = 1 + s :=
      fun u s => by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [s.2.1])]
    have h1 : (1 : ℝ) + s = 1 + t := (hn u s).symm.trans ((congrArg norm h).trans (hn v t))
    have h2 : s = t := Subtype.ext (by linarith)
    subst h2
    have h3 : ((1 + (s : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [s.2.1])
    exact Prod.ext (Circle.ext (mul_left_cancel₀ h3 h)) rfl
  exact h.comp IsEmbedding.subtypeVal

private theorem range_ring : range ring = {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ < 2} := by
  ext w
  constructor
  · rintro ⟨p, rfl⟩
    have h : (p.1.2 : ℝ) < 1 := p.2
    exact ⟨by rw [norm_ring]; linarith [p.1.2.2.1], by rw [norm_ring]; linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(Circle.exp (Complex.arg w), ⟨‖w‖ - 1, by linarith, by linarith⟩), by
      show ‖w‖ - 1 < 1
      linarith⟩, ?_⟩
    show ((1 + (‖w‖ - 1) : ℝ) : ℂ) * (Circle.exp (Complex.arg w) : ℂ) = w
    rw [add_sub_cancel, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- **Drilling along a fibre.**  Let the fibres of a Seifert fibration that meet an open solid torus
`φ` be its circles of constant disc coordinate.  Then the complement of the open unit discs times
the circle is Seifert fibred. -/
theorem nonempty_seifertFibration_compl_image {X : Type*} [TopologicalSpace X]
    (S : SeifertFibration X) {φ : Circle × ℂ → X} (hφ : IsOpenEmbedding φ)
    (hS : ∀ x y, S.fibres.r (φ x) y ↔ ∃ u, φ (u, x.2) = y)
    (hE : IsOrientableManifold ↥(φ '' {x | ‖x.2‖ < 1})ᶜ) :
    Nonempty (SeifertFibration ↥(φ '' {x | ‖x.2‖ < 1})ᶜ) := by
  have := S.t2Space
  have hnot : ∀ {x : Circle × ℂ}, φ x ∈ (φ '' {x | ‖x.2‖ < 1})ᶜ ↔ 1 ≤ ‖x.2‖ := fun {x} => by
    rw [mem_compl_iff, hφ.injective.mem_set_image, mem_ofPred_eq, not_lt]
  let V : Set X := φ '' {x | ‖x.2‖ ≤ 1}
  have hV : IsClosed V := isClosed_image_norm_snd_le hφ.continuous 1
  have hsat : ∀ {x y}, x ∈ V → S.fibres.r x y → y ∈ V := by
    rintro _ y ⟨x, hx, rfl⟩ h
    obtain ⟨u, rfl⟩ := (hS x y).1 h
    exact ⟨(u, x.2), hx, rfl⟩
  refine ⟨SeifertFibration.ofLocalModels hE (Setoid.comap Subtype.val S.fibres) fun x => ?_⟩
  by_cases hx : (x : X) ∈ V
  · obtain ⟨⟨a, w⟩, hw, hxw⟩ := hx
    have hw' : 1 ≤ ‖w‖ := hnot.1 (hxw ▸ x.2)
    let j : collar × Circle → ↥(φ '' {x | ‖x.2‖ < 1})ᶜ := fun y =>
      ⟨φ (y.2, ring y.1), hnot.2 (by
        show 1 ≤ ‖ring y.1‖
        rw [norm_ring]
        linarith [y.1.1.2.2.1])⟩
    have hj : IsOpenEmbedding j := by
      refine ⟨IsEmbedding.of_comp (by
          refine Continuous.subtype_mk (hφ.continuous.comp ?_) _
          exact continuous_snd.prodMk (isEmbedding_ring.continuous.comp continuous_fst))
        continuous_subtype_val
        (hφ.isEmbedding.comp ((IsEmbedding.id.prodMap isEmbedding_ring).comp
          (Homeomorph.prodComm _ _).isEmbedding)), ?_⟩
      convert ((hφ.isOpenMap _ (isOpen_univ.prod
        (isOpen_ball (x := (0 : ℂ)) (ε := 2)))).preimage continuous_subtype_val :
          IsOpen (Subtype.val ⁻¹' _ : Set ↥(φ '' {x | ‖x.2‖ < 1})ᶜ)) using 1
      ext y
      constructor
      · rintro ⟨⟨q, v⟩, rfl⟩
        have hq : (q.1.2 : ℝ) < 1 := q.2
        exact ⟨(v, ring q), ⟨mem_univ _, mem_ball_zero_iff.2 (by
          show ‖ring q‖ < 2
          rw [norm_ring]
          linarith)⟩, rfl⟩
      · rintro ⟨⟨b, v⟩, ⟨-, hv⟩, hy⟩
        obtain ⟨q, hq⟩ : v ∈ range ring := range_ring ▸
          ⟨hnot.1 (hy ▸ y.2), mem_ball_zero_iff.1 hv⟩
        exact ⟨(q, b), Subtype.ext (by simpa [j, hq] using hy)⟩
    have hF := ThickenedTorus.hasDiscNhds_annulus.of_isOpen isOpen_collar
    have hO := ThickenedTorus.isOrientableManifold.prod_circle_of_isOpen isOpen_collar
    obtain ⟨p, rfl⟩ : w ∈ range ring := range_ring ▸ ⟨hw', lt_of_le_of_lt hw one_lt_two⟩
    have hjx : j (p, a) = x := Subtype.ext hxw
    rw [← hjx]
    refine NormalSurfaces.TorusFamily.exists_nhds_of_isOpenEmbedding hj (fun b c => ?_)
      (fun b y h => ?_) ((SeifertFibration.prodCircle hF hO).exists_nhds (p, a))
    · show b.1 = c.1 ↔ S.fibres.r (φ (b.2, ring b.1)) (φ (c.2, ring c.1))
      rw [hS]
      refine ⟨fun h => ⟨c.2, by rw [h]⟩, fun ⟨d, hd⟩ => ?_⟩
      exact isEmbedding_ring.injective (congrArg Prod.snd (hφ.injective hd))
    · obtain ⟨d, hd⟩ := (hS (b.2, ring b.1) _).1 h
      exact ⟨(b.1, d), Subtype.ext hd⟩
  · have hsub : Vᶜ ⊆ (φ '' {x | ‖x.2‖ < 1})ᶜ :=
      compl_subset_compl.2 (image_mono fun x (h : ‖x.2‖ < 1) => h.le)
    have hj : IsOpenEmbedding (inclusion hsub) := by
      refine ⟨IsEmbedding.inclusion hsub, ?_⟩
      rw [range_inclusion]
      exact hV.isOpen_compl.preimage continuous_subtype_val
    exact NormalSurfaces.TorusFamily.exists_nhds_of_isOpenEmbedding hj (u := ⟨x, hx⟩)
      (fun b c => Iff.rfl) (fun b y h => ⟨⟨y, fun hy => b.2 (hsat hy (S.fibres.symm h))⟩, rfl⟩)
      (exists_nhds_restrict S.exists_nhds _ hV.isOpen_compl
        (fun b hb c h hc => hb (hsat hc (S.fibres.symm h))) ⟨x, hx⟩)

open TorusKnotSurgery WeightedAction Knot.TorusKnotTube

variable {p q : ℤ}

/-- The 3-sphere has a Seifert fibration whose fibres near the torus knot `T(p, q)` are the circles
of constant disc coordinate of the untwisted tube. -/
theorem exists_seifertFibration_tube (hpq : Int.gcd p q = 1) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ S : SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ x y,
      S.fibres.r ((tube p q hpq 0).solidMap x) y ↔ ∃ a, (tube p q hpq 0).solidMap (a, x.2) = y := by
  have hc : IsCoprime q p := (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm
  obtain ⟨S, hS⟩ := exists_seifertFibration_sphere hc hq hp
  refine ⟨S, fun ⟨a, w⟩ y => ((hS _ y).trans (orbitMap_eq_iff hc hq hp).symm).trans ?_⟩
  show orbitMap q p (tube p q hpq 0 0 (Complex.arg (a : ℂ), w)) = _ ↔ _
  rw [orbitMap_tube hpq hp hq]
  constructor
  · intro hy
    obtain ⟨s, rfl⟩ := exists_tube_eq_of_orbitMap_eq hpq hp hq hy.symm
    exact ⟨Circle.exp s, (tube p q hpq 0).solidMap_exp s w⟩
  · rintro ⟨b, rfl⟩
    exact (orbitMap_tube hpq hp hq _ w).symm

/-- The exterior of a torus knot is Seifert fibred: the untwisted tube consists of fibres of the
fibration of the sphere of which the knot is a fibre. -/
theorem nonempty_seifertFibration_exterior_torusKnot (hpq : Int.gcd p q = 1) (hp : p ≠ 0)
    (hq : q ≠ 0) : Nonempty (SeifertFibration ↥(tube p q hpq 0).exterior) := by
  obtain ⟨S, hS⟩ := exists_seifertFibration_tube hpq hp hq
  have h : (tube p q hpq 0).exterior = ((tube p q hpq 0).solidMap '' {x | ‖x.2‖ < 1})ᶜ :=
    congrArg compl (tube p q hpq 0).image_apply_arg_unitTube.symm
  have hE := isOrientableManifold_exterior (tube p q hpq 0) (Manifold.sphereOrientation 3)
  rw [h] at hE ⊢
  exact nonempty_seifertFibration_compl_image S (tube p q hpq 0).isOpenEmbedding_solidMap hS hE

end FurtherTheorems.GraphKnot

end
