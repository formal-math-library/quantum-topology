/-
Closed braids cut along a half-plane.
-/
import Canon.Lemmas.Checks.GeometricBraid.WordLoop
import Canon.Lemmas.Checks.Knot.GeometricBraidClasses

/-!
# Cutting a closed braid along a half-plane

A closed braid about the vertical axis meets every half-plane bounded by the axis in the same number
of points.  While the half-plane makes a full turn from the angle `0`, these points run through a
loop of configurations: the braid that one gets by cutting the closed braid along the half-plane at
the angle `0`.  The braids that the closed braid represents are the classes of this loop, one for
every way from the base point `{1, …, n}` to its beginning.

## Main results

* `Knot.Link.exists_representsBraid_iff_cut`: the braids that a link represents are those obtained
  by cutting it.
-/

open Function Set Real MulOpposite unitInterval UnorderedConfigurationSpace
open scoped Manifold ContDiff

namespace Braid

open ClosedBraid

variable {C : Type*} {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)} {d : C → ℕ} {Θ : C → ℝ → ℝ}

/-- The points of closed curves in the half-plane at an angle.  The half-plane is read as the upper
half-plane: the real part is the height and the imaginary part the distance from the axis. -/
def halfPlanePoints (γ : C → ℝ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : Set ℂ :=
  {p | 0 < p.im ∧ ∃ c s, γ c s = !₂[p.im * cos θ, p.im * sin θ, p.re]}

/-- The points in a half-plane are those of the strands. -/
theorem IsAngle.halfPlanePoints_eq (h : IsAngle γ d Θ) (hper : ∀ c, Periodic (γ c) (2 * π))
    (θ : ℝ) : halfPlanePoints γ θ =
      range fun a => (⟨strandHeight γ d Θ a θ, strandRadius γ d Θ a θ⟩ : ℂ) := by
  ext p
  constructor
  · rintro ⟨hp, c, s, hs⟩
    have hs' : γ c s = cyl (p.im, p.re) θ := hs
    have hr : axisDist (γ c s) = p.im := by rw [hs', axisDist_cyl hp.le]
    have h0 := h.coord_zero c s
    have h1 := h.coord_one c s
    rw [hr, hs] at h0 h1
    obtain ⟨l, hl⟩ := exists_int_of_cos_eq_of_sin_eq (mul_left_cancel₀ hp.ne' h0).symm
      (mul_left_cancel₀ hp.ne' h1).symm
    have hd := h.winding_pos c
    have hk0 : 0 ≤ l % d c := Int.emod_nonneg _ (by omega)
    have hk1 : l % d c < d c := Int.emod_lt_of_pos _ (by omega)
    let k : Fin (d c) := ⟨(l % d c).toNat, by omega⟩
    have hk : ((k : ℕ) : ℤ) = l - d c * (l / d c) := by
      show (((l % d c).toNat : ℕ) : ℤ) = _
      rw [Int.toNat_of_nonneg hk0, Int.emod_def]
    have hkr : ((k : ℕ) : ℝ) = l - d c * ((l / d c : ℤ) : ℝ) := by exact_mod_cast hk
    have hparam : strandParam d Θ ⟨c, k⟩ θ = s + ((-(l / d c) : ℤ) : ℝ) * (2 * π) := by
      refine (h.strictMono c).injective ((h.apply_strandParam ⟨c, k⟩ θ).trans ?_)
      rw [h.add_int_mul]
      show θ + 2 * π * ((k : ℕ) : ℝ) = _
      rw [hkr]
      push_cast
      linear_combination -hl
    have hpt : γ c (strandParam d Θ ⟨c, k⟩ θ) = γ c s := by
      rw [hparam]
      exact (hper c).int_mul _ _
    refine ⟨⟨c, k⟩, Complex.ext ?_ ?_⟩
    · show γ c (strandParam d Θ ⟨c, k⟩ θ) 2 = p.re
      rw [hpt, hs]
      rfl
    · show axisDist (γ c (strandParam d Θ ⟨c, k⟩ θ)) = p.im
      rw [hpt, hr]
  · rintro ⟨a, rfl⟩
    exact ⟨h.strandRadius_pos a θ, a.1, strandParam d Θ a θ, h.apply_strandParam_eq a θ⟩

/-- The points of a closed braid of a word in a half-plane are those of the strands of the word. -/
theorem IsClosedBraid.halfPlanePoints_eq {m n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : IsClosedBraid w L) (θ : ℝ) :
    halfPlanePoints (fun i => L i) θ =
      range fun k => (⟨(strandPos w k θ).2, (strandPos w k θ).1⟩ : ℂ) := by
  obtain ⟨f, h⟩ := h
  obtain _ | n := n
  · ext p
    constructor
    · rintro ⟨-, i, -⟩
      exact (f i).elim0
    · rintro ⟨k, -⟩
      exact k.elim0
  · obtain ⟨hΘ, hR, hZ⟩ := h.isAngle_and_strands
    rw [hΘ.halfPlanePoints_eq fun i => L.periodic i, hR, hZ]
    exact (cycleSlotEquiv (strandPerm w) f h.1).surjective.range_comp
      fun k => (⟨(strandPos w k θ).2, (strandPos w k θ).1⟩ : ℂ)

/-- The half-planes of a continuous family of closed braids: strands that depend continuously on
the member of the family and on the angle. -/
theorem exists_strand_family {m : ℕ} {Γ : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2) (hw : ∀ u, IsWinding (Γ u)) :
    ∃ (N : ℕ) (ζ : Fin N → ℝ × ℝ → ℂ), (∀ k, Continuous (ζ k)) ∧ (∀ x, Injective (ζ · x)) ∧
      ∀ u θ, halfPlanePoints (Γ u) θ = range (ζ · (u, θ)) := by
  obtain ⟨d, Θ, hΘc, hΘ⟩ := exists_isAngle_family hΓ hw
  let e : (Σ c, Fin (d c)) ≃ Fin (∑ c, d c) := finSigmaFinEquiv
  have hc : ∀ a, Continuous fun x : ℝ × ℝ => Γ x.1 a.1 (strandParam d (fun c => Θ c x.1) a x.2) :=
    fun a => (hΓ a.1).comp (continuous_fst.prodMk (continuous_strandParam_family hΘc hΘ a))
  refine ⟨_, fun k x => ⟨strandHeight (Γ x.1) d (fun c => Θ c x.1) (e.symm k) x.2,
    strandRadius (Γ x.1) d (fun c => Θ c x.1) (e.symm k) x.2⟩, fun k => ?_, fun x k l h => ?_,
    fun u θ => ?_⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hc (e.symm k))).prodMk
        (continuous_axisDist.comp (hc (e.symm k))))
  · obtain ⟨h2, h1⟩ := Complex.ext_iff.1 h
    exact e.symm.injective ((hΘ x.1).strand_injective (hw x.1).injective x.2 h1 h2)
  · rw [(hΘ u).halfPlanePoints_eq (hw u).periodic]
    exact (e.symm.surjective.range_comp fun a => (⟨strandHeight (Γ u) d (fun c => Θ c u) a θ,
      strandRadius (Γ u) d (fun c => Θ c u) a θ⟩ : ℂ)).symm

/-- In a full turn a half-plane comes back. -/
theorem halfPlanePoints_two_pi (γ : C → ℝ → EuclideanSpace ℝ (Fin 3)) :
    halfPlanePoints γ (2 * π) = halfPlanePoints γ 0 := by
  simp [halfPlanePoints]

/-- A quarter turn of the plane with a translation, reached from the identity at `u = 0`. -/
noncomputable def quarterTurn (n : ℕ) (u : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((π / 2 * u : ℝ) * Complex.I) * z + u * (n + 1)

/-- The quarter turn brings the strands of a word to the loop of the word. -/
theorem quarterTurn_one_pagePos (n : ℕ) (p : ℂ) :
    quarterTurn n 1 ⟨(pagePos n p).2, (pagePos n p).1⟩ = Checks.GeometricBraid.place p := by
  have h : Complex.exp ((π / 2 * 1 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    rw [mul_one, Complex.exp_pi_div_two_mul_I]
  rw [quarterTurn, h]
  apply Complex.ext <;> simp [pagePos, Checks.GeometricBraid.place]
  ring

open Checks.GeometricBraid in
/-- The points of a closed braid of a word in the half-planes run through the loop of the word. -/
theorem IsClosedBraid.points_wordLoop {m n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : IsClosedBraid w L) (t : I) :
    points (wordLoop w t) = quarterTurn n 1 '' halfPlanePoints (fun i => L i) (2 * π * t) := by
  have key : ∀ t : I, t ≠ 1 → points (wordLoop w t) =
      quarterTurn n 1 '' halfPlanePoints (fun i => L i) (2 * π * t) := fun t ht => by
    have h1 : 2 * π * (t : ℝ) / (2 * π) = t := by field_simp
    have h2 : ⌊(t : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨t.2.1, lt_of_le_of_ne t.2.2 fun e =>
      ht (Subtype.ext e)⟩
    rw [h.halfPlanePoints_eq, ← range_comp]
    refine congrArg range (funext fun k => ?_)
    show place (strand w k (w.length * t)) =
      quarterTurn n 1 ⟨(strandPos w k _).2, (strandPos w k _).1⟩
    rw [strandPos, quarterTurn_one_pagePos, h1, h2, Int.fract, h2]
    simp
  by_cases ht : t = 1
  · rw [ht, (wordLoop w).target, ← (wordLoop w).source, key 0 zero_ne_one]
    simp only [Icc.coe_zero, Icc.coe_one, mul_zero, mul_one]
    rw [halfPlanePoints_two_pi]
  · exact key t ht

/-- The map is injective at every time. -/
theorem quarterTurn_injective (n : ℕ) (u : ℝ) : Injective (quarterTurn n u) := fun _ _ h =>
  mul_left_cancel₀ (Complex.exp_ne_zero _) (add_right_cancel h)

/-- A homotopy of closed paths conjugates their classes by the track of the base point. -/
theorem exists_homotopic_conj {X : Type*} [TopologicalSpace X] {a b : X} (G : C(I × I, X))
    (p : Path a a) (q : Path b b) (h0 : ∀ t, G (0, t) = p t) (h1 : ∀ t, G (1, t) = q t)
    (h : ∀ u, G (u, 1) = G (u, 0)) : ∃ r : Path b a, q.Homotopic ((r.trans p).trans r.symm) := by
  obtain rfl : G (0, 0) = a := (h0 0).trans p.source
  obtain rfl : G (1, 0) = b := (h1 0).trans q.source
  let r : Path (G (0, 0)) (G (1, 0)) := ⟨⟨fun u => G (u, 0), by fun_prop⟩, rfl, rfl⟩
  let F : p.toContinuousMap.Homotopy q.toContinuousMap := ⟨G, h0, h1⟩
  have hs : (p.trans r).Homotopic (r.trans q) := by
    have key := (Path.Homotopic.map_trans_evalAt F (Path.mk (.id I) rfl rfl)).pathCast
      (x₂ := G (0, 0)) (x₃ := G (1, 0)) p.source.symm q.target.symm
    convert key using 1
    · refine Path.ext (funext fun t => ?_)
      change p.trans r t = ((Path.mk (.id I) rfl rfl).map _).trans (F.evalAt _) t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rfl
      · exact (h _).symm
    · refine Path.ext (funext fun t => ?_)
      change r.trans q t = (F.evalAt _).trans ((Path.mk (.id I) rfl rfl).map _) t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
  refine ⟨r.symm, ?_⟩
  rw [← Path.Homotopic.Quotient.eq] at hs ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.symm_symm] at hs ⊢
  rw [Path.Homotopic.Quotient.trans_assoc, hs, ← Path.Homotopic.Quotient.trans_assoc]
  simp

end Braid

namespace Knot.Link

open Braid Checks.GeometricBraid

variable {m n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The points of a link that represents a braid in the half-planes run through a loop whose class
is that of a word of the braid. -/
theorem RepresentsBraid.exists_loop {β : BraidGroup n} (h : L.RepresentsBraid β) :
    ∃ (w : List (Fin (n - 1) × Bool)) (c : UnorderedConfigurationSpace (Fin n) ℂ) (γ : Path c c)
      (δ : Path (planeBase n) c), BraidGroup.mk n (FreeGroup.mk w) = β ∧
        (∀ t : I, points (γ t) = halfPlanePoints (fun i => L i) (2 * π * t)) ∧
        (wordLoop w).Homotopic ((δ.trans γ).trans δ.symm) := by
  obtain ⟨w, C, τ, F, hw, hC, hF, h0, h1, hb⟩ := h
  obtain ⟨N, ζ, hζ, hi, hL⟩ := exists_strand_family (Γ := fun u i => F u i)
    (fun i => (hF i).continuous) fun u => by
      obtain ⟨M, hM⟩ := IsBraided.exists_isWinding_interp (hb u)
      simpa using hM M le_rfl 0 0 ⟨le_rfl, zero_le_one⟩
  have hz : ∀ θ, halfPlanePoints (fun i => F 0 i) θ = halfPlanePoints (fun i => L i) θ := by
    rw [h0]
    exact fun θ => Set.ext fun p => and_congr_right fun _ => τ.exists_congr_left.trans
      (exists_congr fun i => by simp [Link.reindex])
  obtain rfl : N = n := by
    have e := hC.points_wordLoop 0
    rw [(wordLoop w).source, ← h1, Icc.coe_zero, mul_zero, hL, ← range_comp] at e
    have e1 := Nat.card_range_of_injective ((quarterTurn_injective n 1).comp (hi (1, 0)))
    have e2 := Nat.card_range_of_injective (orderedBase n).2
    rw [Nat.card_fin] at e1 e2
    exact e1.symm.trans ((congrArg (fun S : Set ℂ => Nat.card S) e).symm.trans e2)
  let G : C(I × I, UnorderedConfigurationSpace (Fin N) ℂ) :=
    ⟨fun x => UnorderedConfigurationSpace.mk ⟨fun k => quarterTurn N x.1 (ζ k (x.1, 2 * π * x.2)),
      (quarterTurn_injective N x.1).comp (hi (x.1, 2 * π * x.2))⟩,
      continuous_mk.comp (continuous_tuple fun k => by
        have := hζ k
        show Continuous fun x : I × I => Complex.exp ((π / 2 * x.1 : ℝ) * Complex.I) *
          ζ k (x.1, 2 * π * x.2) + (x.1 : ℝ) * ((N : ℂ) + 1)
        fun_prop)⟩
  have hG : ∀ u t, points (G (u, t)) =
      quarterTurn N u '' halfPlanePoints (fun i => F u i) (2 * π * t) := fun u t => by
    rw [hL, ← range_comp]
    rfl
  have hp : ∀ u, G (u, 1) = G (u, 0) := fun u => points_injective (by
    rw [hG, hG, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero, halfPlanePoints_two_pi])
  obtain ⟨δ, hδ⟩ := exists_homotopic_conj G
    ⟨⟨fun t => G (0, t), by fun_prop⟩, rfl, hp 0⟩ (wordLoop w) (fun t => rfl)
    (fun t => points_injective (by rw [hG, hC.points_wordLoop, ← h1]; rfl)) hp
  refine ⟨w, _, _, δ, hw, fun t => ?_, hδ⟩
  show points (G (0, t)) = _
  rw [hG, Icc.coe_zero, hz]
  convert image_id _ using 2
  funext z
  simp [quarterTurn]

/-- **Cutting a closed braid along a half-plane.** A link represents the braid `β` on `n` strands if
and only if it is a closed braid about the axis and `β` is obtained by cutting it along the
half-plane at the angle `0`.  While the half-plane makes a full turn, its points on the link form a
loop `γ` in the space of sets of `n` points of the plane, and `β` is the class of `γ` carried to the
base point `{1, …, n}` along some path `δ`.

Each half-plane is read as the upper half-plane: real part the height, imaginary part the distance
from the axis.  The generator `σ i` is the counterclockwise half turn of the points `i + 1` and
`i + 2`. -/
theorem exists_representsBraid_iff_cut (n : ℕ) :
    ∃ Φ : BraidGroup n ≃* ConfigBraidGroup n, (∀ i, Φ (BraidGroup.σ i) = halfTwistClass i) ∧
      ∀ {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (β : BraidGroup n),
        L.RepresentsBraid β ↔ L.IsClosedBraidAboutAxis ∧
          ∃ (c : UnorderedConfigurationSpace (Fin n) ℂ) (γ : Path c c) (δ : Path (planeBase n) c),
            (∀ t : I, points (γ t) = {p : ℂ | 0 < p.im ∧
              ∃ i s, L i s = !₂[p.im * cos (2 * π * t), p.im * sin (2 * π * t), p.re]}) ∧
            Φ β = op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              ((δ.trans γ).trans δ.symm))) := by
  obtain ⟨φ, hφ, hw⟩ := exists_hom_wordLoop n
  refine ⟨MulEquiv.ofBijective φ hφ, fun i => ?_, fun {m} L β => ⟨fun h => ?_, ?_⟩⟩
  · exact (hw [(i, true)]).trans (congrArg (fun x => op (FundamentalGroup.fromPath x))
      (Path.Homotopic.Quotient.eq.2 (homotopic_wordLoop_true i)))
  · obtain ⟨w, c, γ, δ, rfl, hγ, hδ⟩ := h.exists_loop
    exact ⟨(isClosedBraidAboutAxis_and_totalTurn h).1, c, γ, δ, hγ, (hw w).trans
      (congrArg (fun x => op (FundamentalGroup.fromPath x)) (Path.Homotopic.Quotient.eq.2 hδ))⟩
  · rintro ⟨hL, c, γ, δ, hγ, hβ⟩
    obtain ⟨N, v, C, hC, F, hF, h0, h1, hb⟩ := IsBraided.exists_isClosedBraid_joinedThrough hL
    have h' : L.RepresentsBraid (BraidGroup.mk N (FreeGroup.mk v)) :=
      ⟨v, C, 1, F, rfl, hC, hF, h0, h1, hb⟩
    obtain ⟨w, c', γ', δ', hv, hγ', hδ'⟩ := h'.exists_loop
    have hpts : ∀ t, points (γ' t) = points (γ t) := fun t => (hγ' t).trans (hγ t).symm
    obtain rfl : N = n := by
      have e := hpts 0
      obtain ⟨a, ha⟩ := mk_surjective (γ 0)
      obtain ⟨a', ha'⟩ := mk_surjective (γ' 0)
      rw [← ha, ← ha', points_mk, points_mk] at e
      have e1 := Nat.card_range_of_injective a.2
      have e2 := Nat.card_range_of_injective a'.2
      rw [Nat.card_fin] at e1 e2
      exact e2.symm.trans ((congrArg (fun S : Set ℂ => Nat.card S) e).trans e1)
    obtain rfl : c' = c := γ'.source.symm.trans ((points_injective (hpts 0)).trans γ.source)
    obtain rfl : γ' = γ := Path.ext (funext fun t => points_injective (hpts t))
    obtain ⟨g, hg⟩ := hφ.2 (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (δ.trans δ'.symm))))
    refine (representsBraid_iff_isConj h').2 (isConj_iff.2 ⟨g, hφ.1 ?_⟩)
    rw [map_mul, map_inv, map_mul, mul_inv_eq_iff_eq_mul, ← hv, hw, hg,
      Path.Homotopic.Quotient.eq.2 hδ']
    refine Eq.trans ?_ (congrArg (· * _) hβ).symm
    refine congrArg (fun x => op (FundamentalGroup.fromPath x)) (?_ : Path.Homotopic.Quotient.trans
      (.mk (δ.trans δ'.symm)) (.mk ((δ'.trans γ').trans δ'.symm)) = Path.Homotopic.Quotient.trans
        (.mk ((δ.trans γ').trans δ.symm)) (.mk (δ.trans δ'.symm)))
    have cancel : ∀ {x y z : UnorderedConfigurationSpace (Fin N) ℂ}
        (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y z),
        a.symm.trans (a.trans b) = b := fun a b => by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, cancel]

end Knot.Link
