/-
Automorphisms of connections which are reducible off the tori of an excision.
-/
import Canon.Lemmas.Analysis.BoundedIdentity
import Canon.Lemmas.FurtherProofs.Excision.CollaredBundle
import Canon.Lemmas.FurtherProofs.Excision.CutBoxes
import Canon.Lemmas.FurtherProofs.Excision.IrreducibleRegion
import Canon.Lemmas.FurtherProofs.Excision.OddFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwoSides
import Canon.Lemmas.FurtherProofs.Orbifold.Official.UnitLift
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.TorusBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ParallelInner

/-!
# Connections which are reducible off the tori

Let a connection over the manifold of an excision have a parallel section over a component off some
of the tori.  At each of these tori the sections of the two sides agree up to the sign, since the
bundle is odd there.  So conjugation with the section is an automorphism of the connection over the
whole component.

## Main results

* `FarTopology.Excision.TorusExcision.exists_section_of_sides`: the sections near one torus.
* `FarTopology.Excision.TorusExcision.exists_carry_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open FurtherProofs FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

attribute [local instance] plainSpace

variable {X X' : TwistedLink} (D : TorusExcision X X') (p : PositiveAtlas X.orientation X.link)
  (hp : ∀ i, Convex ℝ (p.atlas.domain i)) (g : BifoldMetric p.atlas)
  (c : MarkedConnection p.atlas univ X.curve)

/-- **Parallel sections on the two sides of a torus** agree there up to the sign. -/
theorem TorusExcision.exists_section_of_sides {k : Fin 2}
    {a : X.Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g p.isOriented hp c.isConnection).IsConnection a) {φ : X.Y → ℍ[ℝ]}
    (hφ : ∀ s t, t ≠ 0 → (quaternionBundle g p.isOriented hp c.isConnection).IsSmoothAt φ
      (D.collar k (s, t)) ∧ ‖φ (D.collar k (s, t))‖ = 1 ∧ (φ (D.collar k (s, t))).re = 0 ∧
        (quaternionBundle g p.isOriented hp c.isConnection).covForm a φ (D.collar k (s, t)) = 0) :
    ∃ f : X.Y → ℍ[ℝ], ∀ s, ∀ᶠ y in 𝓝 (D.collar k (s, 0)),
      (quaternionBundle g p.isOriented hp c.isConnection).IsSmoothAt f y ∧ ‖f y‖ = 1 ∧
      (f y).re = 0 ∧ (quaternionBundle g p.isOriented hp c.isConnection).covForm a f y = 0 ∧
      (y ∉ (range fun s => D.collar k (s, 0)) → φ y = f y ∨ φ y = -f y) := by
  obtain ⟨o, rfl⟩ : ∃ o : Bool, (if o then 0 else 1) = k := ⟨k = 0, by fin_cases k <;> simp⟩
  obtain ⟨μ, O, r, hF, hFo⟩ := exists_isUnitLift g p.isOriented hp isOpen_univ X.isClosed_link c
  rw [inter_univ] at hFo
  obtain ⟨T, G, hT, hG, -, ho, -⟩ := exists_torusBundle D.feet
  obtain ⟨σ, hσ, hσ', hσ₁, hσ₂⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_eq_id
  let κ (x : ℝ) : ℝ := 1 / 2 * σ x
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.mul hσ
  have hκ' (x : ℝ) : 0 < deriv κ x := by
    rw [deriv_const_mul_field]
    exact mul_pos one_half_pos (hσ' x)
  have hκ₁ (x : ℝ) : |κ x| < 1 := by
    have := hσ₂ x
    rw [abs_mul, abs_of_pos one_half_pos]
    linarith
  have hκ₀ : κ 0 = 0 := by simp [κ, hσ₁ 0]
  obtain ⟨u, hu, hDu⟩ := D.isCollarPair.exists_isPair (p := p) hκ hκ'
  -- the bundle in the collar
  have hG' (x) (hx : x ∉ D.feet) (q) : (plainQuaternions G).IsSmoothAt (fun _ => q) x :=
    (isPlain_plainBundle G.toMetricBundle).isBelow.isSmoothAt_comp_iff.1 (hG x hx q)
  obtain ⟨f₀, hf₀⟩ := D.exists_isConjugation g hp hT hG' ho hF hFo o
  obtain ⟨-, U, hU, hmul, -⟩ := (hf₀ κ hκ hκ' hκ₁ (u o) (hu.source_eq o) (hDu o)).1
  have hpos := isPositive_collar g hp hT D.isCollarPair hκ hκ' (hDu o)
  obtain ⟨R, b, hR, -⟩ := QuaternionBundle.exists_isBundleMap hpos hmul hU
  have hκ_ne {t : ℝ} (ht : t ≠ 0) : κ t ≠ 0 := fun h =>
    ht ((strictMono_of_deriv_pos hκ').injective (h.trans hκ₀.symm))
  obtain ⟨f, hf, h1 | ⟨f', hf'⟩⟩ := hR.exists_section_of_sides (Y := Bifold p.atlas) (φ := φ) hpos
    (hu.source_eq o) ha fun q hq => hDu o q ▸ hφ _ _ (hκ_ne hq)
  · refine ⟨f, fun s => ?_⟩
    have h2 : D.collar (if o then 0 else 1) (s, 0) ∈ (u o).target := by
      have h3 := (u o).map_source (hu.mem_source o (0, s))
      rwa [hDu, hκ₀] at h3
    filter_upwards [(u o).open_target.mem_nhds h2] with y hy
    obtain ⟨q, rfl⟩ : ∃ q, u o q = y := ⟨_, (u o).right_inv hy⟩
    obtain ⟨h3, h4, h5⟩ := hf _ hy
    obtain ⟨h6, h7⟩ := h1 q
    refine ⟨h3, h4, h5, h6, fun h8 => h7 fun h9 => h8 ?_⟩
    exact ⟨q.2, by rw [hDu, h9, hκ₀]⟩
  · have hκe : Topology.IsOpenEmbedding κ := by
      obtain ⟨e, he, h2, -⟩ := exists_openPartialHomeomorph_of_deriv_pos hκ hκ'
      exact h2 ▸ e.isOpenEmbedding he
    obtain ⟨S, hS, hSK, H, hH, hodd⟩ := D.exists_parallel_torus (if o then 0 else 1) hκe
    obtain ⟨y, hy, h2⟩ := exists_not_linearIndependent_of_odd g p.isOriented hp X.isClosed_link
      (u o).open_target (hS.trans (range_subset_iff.2 fun q => by
        have h2 := (u o).map_source (hu.mem_source o (q.2, q.1))
        rwa [hDu] at h2)) hSK hH hodd (fun y hy => ⟨(hf y hy).1, (hf y hy).2.2⟩) fun y hy =>
          ⟨(hf' y hy).1, (hf' y hy).2.1⟩
    exact (h2 (hf' y hy).2.2).elim

/-- **Reducible connections** off tori which do not separate have automorphisms. -/
theorem TorusExcision.exists_carry_eq {J : Set (Fin 2)} {T : Set X.Y}
    (hT : T = ⋃ k ∈ J, range fun p => D.collar k (p, 0)) {x : X.Y}
    (hx : IsPreconnected (connectedComponent x \ T)) {a : X.Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g p.isOriented hp c.isConnection).IsConnection a)
    (h : ¬(quaternionBundle g p.isOriented hp c.isConnection).IsIrreducibleOver
      ((X.link ∪ X.curve ∪ T)ᶜ ∩ connectedComponent x) a) :
    ∃ u ∈ (quaternionBundle g p.isOriented hp c.isConnection).innerOver (Tᶜ : Set X.Y), u x ≠ 1 ∧
      ∃ b, ∃ h : (quaternionBundle g p.isOriented hp c.isConnection).IsTurn
        (quaternionBundle g p.isOriented hp c.isConnection) u b, h.carry a = a := by
  classical
  set C := connectedComponent x with hC'
  have : LocallyConnectedSpace X.Y :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have hC : IsClopen C := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hTc : IsClosed T := by
    rw [hT]
    refine J.toFinite.isClosed_biUnion fun k _ => (isCompact_range ?_).isClosed
    exact (D.isCollarPair.1 k).1.continuous.comp (by fun_prop)
  have hP : IsOpen (C \ T) := hC.isOpen.sdiff hTc
  -- the section off the tori
  simp only [QuaternionBundle.IsIrreducibleOver, not_forall] at h
  obtain ⟨f, hf, x₀, hx₀, h0⟩ := h
  obtain ⟨φ, hφ⟩ := QuaternionBundle.exists_covForm_eq_zero_of_isSlight ha
    (isSlight_of_isLinkLocus p.atlas X.isLinkLocus) (U := C \ T) hP hx (f := f) (x := x₀)
      (fun y hy => hf y ⟨fun h => h.elim hy.2 hy.1.2, hy.1.1⟩)
        ⟨⟨hx₀.2, fun h => hx₀.1 (.inr h)⟩, fun h => hx₀.1 (.inl h)⟩ h0
  -- the sections near the tori
  have h1 (k) : ∃ f : X.Y → ℍ[ℝ], k ∈ J → (∃ s, D.collar k (s, 0) ∈ C) →
      ∀ s, ∀ᶠ y in 𝓝 (D.collar k (s, 0)),
        (quaternionBundle g p.isOriented hp c.isConnection).IsSmoothAt f y ∧ ‖f y‖ = 1 ∧
        (f y).re = 0 ∧ (quaternionBundle g p.isOriented hp c.isConnection).covForm a f y = 0 ∧
        (y ∉ (range fun s => D.collar k (s, 0)) → φ y = f y ∨ φ y = -f y) := by
    by_cases hk : k ∈ J ∧ ∃ s, D.collar k (s, 0) ∈ C
    · obtain ⟨hk, s₀, hs₀⟩ := hk
      have h1 : range (D.collar k) ⊆ C := by
        rw [hC', connectedComponent_eq hs₀]
        exact (isPreconnected_range (D.isCollarPair.1 k).1.continuous).subset_connectedComponent
          (mem_range_self _)
      have h2 (s t) (ht : t ≠ 0) : D.collar k (s, t) ∈ C \ T :=
        ⟨h1 (mem_range_self _), fun h => D.isCollarPair.notMem_coreTori k s ht (by
          obtain ⟨i, -, h3⟩ := mem_iUnion₂.1 (hT.subset h)
          exact mem_iUnion.2 ⟨i, h3⟩)⟩
      obtain ⟨f, hf⟩ := D.exists_section_of_sides p hp g c ha fun s t ht => hφ _ (h2 s t ht)
      exact ⟨f, fun _ _ => hf⟩
    · exact ⟨0, fun h1 h2 => (hk ⟨h1, h2⟩).elim⟩
  choose ψ hψ using h1
  let i (y : X.Y) : Fin 2 := if y ∈ range (D.collar 1) then 1 else 0
  have hi (k q) : i (D.collar k q) = k := by
    fin_cases k
    exacts [if_neg (disjoint_left.1 D.isCollarPair.2 (mem_range_self q)), if_pos (mem_range_self q)]
  refine QuaternionBundle.exists_mem_innerOver_carry_eq
    (F := quaternionBundle g p.isOriented hp c.isConnection) (a := a) (R := Tᶜ) hC
    (v := fun y => if y ∈ T then ψ (i y) y else φ y) (fun y hy => ?_) (fun y hy => ?_)
      mem_connectedComponent
  · by_cases h1 : y ∈ T
    · obtain ⟨k, hk, s, rfl⟩ := mem_iUnion₂.1 (hT.subset h1)
      refine ⟨ψ k, ?_⟩
      filter_upwards [hψ k hk ⟨s, hy⟩ s, (D.isCollarPair.1 k).1.isOpen_range.mem_nhds
        (mem_range_self _)] with z ⟨h2, h3, h4, h5, h6⟩ ⟨q, hq⟩
      refine ⟨h2, h3, h4, h5, ?_⟩
      split_ifs with h7
      · exact .inl (by rw [← hq, hi])
      · exact h6 fun h8 => h7 (hT ▸ mem_biUnion hk h8)
    · refine ⟨φ, ?_⟩
      filter_upwards [hP.mem_nhds ⟨hy, h1⟩] with z hz
      obtain ⟨h2, h3, h4, h5⟩ := hφ z hz
      exact ⟨h2, h3, h4, h5, .inl (if_neg hz.2)⟩
  · refine (hφ y hy).1.congr_of_eventuallyEq ?_
    filter_upwards [hP.mem_nhds hy] with z hz using if_neg hz.2

end FarTopology.Excision
