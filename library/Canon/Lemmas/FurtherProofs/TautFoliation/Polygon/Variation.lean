/-
The disc of a polygon has a family of variations.
-/
import Canon.Lemmas.FloerAnalysis.NICE.RegularModel
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.MovingFamily

/-!
# The family of variations of the disc of a polygon

## Main results

* `FurtherProofs.TautFoliation.PolygonModel.exists_isVariationFamily`: a disc of a polygon at the
  product structure that is smooth up to the edges and converges exponentially at the ends has a
  family of variations.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric Complex Filter SymmetricProductSpace
open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.NICE
open scoped Manifold ContDiff Topology Real

variable {n d : ℕ}

/-- The side of the other kind that ends at an even corner. -/
theorem PolygonAngles.exists_previous (K : PolygonAngles n) :
    ∃ ρ : Fin n ≃ Fin n, ∀ k : Fin n,
      circlePoint (K.θ (2 * (ρ k : ℕ) + 1 + 1)) = circlePoint (K.θ (2 * k)) := by
  have hn := K.pos
  set g : Fin n → Fin n := fun k => ⟨if (k : ℕ) = 0 then n - 1 else k - 1, by
    have := k.2
    split_ifs <;> omega⟩ with hg
  have hinj : Function.Injective g := fun k l h => by
    have h1 := Fin.mk.inj h
    have hk := k.2
    have hl := l.2
    refine Fin.ext ?_
    split_ifs at h1 <;> omega
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), fun k => ?_⟩
  rw [Equiv.ofBijective_apply]
  by_cases hk : (k : ℕ) = 0
  · have h1 : 2 * (g k : ℕ) + 1 + 1 = 0 + 2 * n := by
      simp only [hg, if_pos hk]
      omega
    rw [h1, K.add_turn, circlePoint_add_two_pi, hk]
  · have h1 : 2 * (g k : ℕ) + 1 + 1 = 2 * k := by
      simp only [hg, if_neg hk]
      omega
    rw [h1]

namespace HasSides

variable {S : Type*} {e : ℂ → S} {K : PolygonAngles n} {a : Fin d → Set S} {i : Fin n → Fin d}

/-- Near a point of a side there are no other sides. -/
theorem eventually_eq (h : HasSides e K a i) (hd : Pairwise (Function.onFun Disjoint a)) {ζ : ℂ}
    {k : Fin n} (hk : ζ ∈ arc (K.θ (2 * k)) (K.θ (2 * k + 1))) :
    ∀ᶠ ξ in 𝓝 ζ, ∀ l : Fin n, ξ ∈ arc (K.θ (2 * l)) (K.θ (2 * l + 1)) → l = k := by
  have hE : IsClosed (⋃ l ∈ {l : Fin n | l ≠ k}, arc (K.θ (2 * l)) (K.θ (2 * l + 1))) :=
    (Set.toFinite _).isClosed_biUnion fun l _ => isClosed_arc _ _
  have hζ : ζ ∉ ⋃ l ∈ {l : Fin n | l ≠ k}, arc (K.θ (2 * l)) (K.θ (2 * l + 1)) := fun hmem => by
    obtain ⟨l, hl, hζl⟩ := mem_iUnion₂.1 hmem
    exact hl (h.injective (eq_of_mem_of_mem hd (h.side l ζ hζl) (h.side k ζ hk)))
  filter_upwards [hE.isOpen_compl.mem_nhds hζ] with ξ hξ l hl
  by_contra hne
  exact hξ (mem_iUnion₂.2 ⟨l, hne, hl⟩)

end HasSides

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {ca cb : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

/-- **The disc of a polygon has a family of variations.** -/
theorem PolygonModel.exists_isVariationFamily (hca : IsCurveFamily ca) (hcb : IsCurveFamily cb)
    (M : PolygonModel n (range ∘ ca) (range ∘ cb) x y) {p : ℂ → ℂ}
    (hp : IsDiscMap M.angles.total M.angles.rotate.total p)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z : closedBall (0 : ℂ) 1,
      points (u z) = (M.angles.pencil (p z)).roots.map M.chart.param + M.rest)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) :
    ∃ W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d,
      IsVariationFamily (torus (range ∘ ca)) (torus (range ∘ cb)) x y u W := by
  classical
  set K := M.angles
  set C := M.chart
  set i := M.i
  have hi : Function.Injective i := M.sides.injective
  obtain ⟨a, c₀, ha, hc₀, hP, htop⟩ := hp.exists_eq_stripAutomorphism K.total_lt K.total_lt'
  obtain ⟨de, Λ, hfam⟩ := K.exists_isMovingFamily hi ha hc₀ htop
  set I : Finset (Fin d) := Finset.univ.map ⟨i, hi⟩ with hIdef
  have hI : ∀ {T : Type _} (g : Fin n → T) (g₀ : Fin d → T),
      I.val.map (Function.extend i g g₀) = Finset.univ.val.map g := fun g g₀ => by
    rw [hIdef, Finset.map_val, Multiset.map_map]
    exact congrArg (Multiset.map · _) (Function.extend_comp hi g g₀)
  have hIk : ∀ {k}, k ∈ I → ∃ l, i l = k := fun h => by simpa [hIdef] using h
  obtain ⟨ρ, hρ⟩ := K.exists_previous
  have hle : ∀ k : ℕ, K.θ k ≤ K.θ (k + 1) := fun k => (K.strictMono (Nat.lt_succ_self k)).le
  -- the moving points at given angles
  set pts : (Fin n → ℝ) → Fin d → ℂ := fun s =>
    Function.extend i (fun k => circlePoint (s k)) fun _ => 0 with hpts
  have hptsi : ∀ s k, pts s (i k) = circlePoint (s k) := fun s k => hi.extend_apply _ _ k
  have hnorm : ∀ s, ∀ k ∈ I, ‖pts s k‖ ≤ 1 := fun s k hk => by
    obtain ⟨l, rfl⟩ := hIk hk
    rw [hptsi]
    exact (norm_circlePoint _).le
  have hinj : ∀ s, (Function.Injective fun k => circlePoint (s k)) → InjOn (pts s) I :=
    fun s hs k hk l hl h => by
      obtain ⟨k, rfl⟩ := hIk hk
      obtain ⟨l, rfl⟩ := hIk hl
      rw [hptsi, hptsi] at h
      rw [hs h]
  obtain ⟨c, perm, hc, hR, hcmem, hperm⟩ := exists_constants (x := x) hca.disjoint hcb.disjoint
    M.mem_torus M.mem_torus' (I := I) (p := C.param ∘ pts fun k => K.θ (2 * k))
    (j := Function.extend i (fun k => M.j (ρ k)) id) (fun k hk => by
      obtain ⟨l, rfl⟩ := hIk hk
      simp only [Function.comp_apply, hptsi, hi.extend_apply]
      refine ⟨M.sides.side l _ ⟨_, left_mem_Icc.2 (hle _), rfl⟩, ?_⟩
      rw [← hρ l]
      exact M.sides'.side (ρ l) _ ⟨_, right_mem_Icc.2 (hle _), rfl⟩)
    (R := M.rest) (by rw [M.points_eq, ← Multiset.map_map, hI, K.roots_poly])
  -- the roots of the coefficients
  have he := K.isTupleMap_of_isDiscMap hp
  have hroots : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 →
      (monicPolynomial fun m : Fin n => (K.pencil (stripAutomorphism a c₀ ζ)).coeff m).roots =
        (monicPolynomial fun m : Fin n => (K.pencil (p (stripMap ζ))).coeff m).roots :=
    fun ζ hζ => by rw [hP ζ hζ.1 hζ.2]
  have hperm' : ∀ l, perm (i l) = M.j (ρ l) := fun l => by
    rw [hperm (i l) (by simp [hIdef]), hi.extend_apply]
  refine FloerAnalysis.NICE.exists_isVariationFamily hca hcb C (by simp [hIdef]) hfam hc
    (fun k hk => M.rest_notMem _ (hR ▸ Multiset.mem_map_of_mem c (Finset.mem_compl.2 hk)))
    hcmem ?_ (hnorm fun k => K.θ (2 * k)) (hinj _ (K.injective_circlePoint fun k =>
      left_mem_Icc.2 (hle _))) ?_ (hnorm fun k => K.θ (2 * k + 1)) (hinj _
      (K.injective_circlePoint fun k => right_mem_Icc.2 (hle _))) ?_ (fun q hq => ?_) hsm hends
  · rintro ζ (hζ | hζ)
    · obtain ⟨s, hs, hr⟩ := he.left _ (norm_stripMap_of_re_eq_zero hζ)
        (re_stripMap_neg_of_re_eq_zero hζ).le
      refine ⟨pts (s ∘ ρ), hinj _ ((K.rotate.injective_circlePoint hs).comp ρ.injective), ?_,
        fun k hk => ?_⟩
      · rw [hroots ζ (by simp [hζ]), hr, hI, ← Multiset.map_univ_val_equiv ρ, Multiset.map_map]
        simp
      · obtain ⟨l, rfl⟩ := hIk hk
        rw [hptsi, hperm']
        have h1 : ∀ᶠ w : ℂ × ℂ in 𝓝 (ζ, circlePoint ((s ∘ ρ) l)), w.1.re ≠ 1 :=
          (Complex.continuous_re.comp continuous_fst).continuousAt.eventually_ne (by simp [hζ])
        filter_upwards [h1, continuous_snd.continuousAt.eventually (M.sides'.eventually_eq
          hcb.disjoint ⟨_, hs (ρ l), rfl⟩)] with w hw1 hw2 hw _
        refine ⟨fun h0 => ?_, fun h => absurd h hw1⟩
        obtain ⟨t, ht, htr⟩ := he.left _ (norm_stripMap_of_re_eq_zero h0)
          (re_stripMap_neg_of_re_eq_zero h0).le
        rw [hroots w.1 (by simp [h0]), htr] at hw
        obtain ⟨m, -, hm⟩ := Multiset.mem_map.1 hw
        have hmem : w.2 ∈ arc (K.rotate.θ (2 * m)) (K.rotate.θ (2 * m + 1)) := ⟨t m, ht m, hm⟩
        exact hw2 m hmem ▸ M.sides'.side m _ hmem
    · obtain ⟨s, hs, hr⟩ := he.right _ (norm_stripMap_of_re_eq_one hζ)
        (re_stripMap_pos_of_re_eq_one hζ).le
      refine ⟨pts s, hinj _ (K.injective_circlePoint hs), ?_, fun k hk => ?_⟩
      · rw [hroots ζ (by simp [hζ]), hr, hI]
      · obtain ⟨l, rfl⟩ := hIk hk
        rw [hptsi]
        have h1 : ∀ᶠ w : ℂ × ℂ in 𝓝 (ζ, circlePoint (s l)), w.1.re ≠ 0 :=
          (Complex.continuous_re.comp continuous_fst).continuousAt.eventually_ne (by simp [hζ])
        filter_upwards [h1, continuous_snd.continuousAt.eventually (M.sides.eventually_eq
          hca.disjoint ⟨_, hs l, rfl⟩)] with w hw1 hw2 hw _
        refine ⟨fun h => absurd h hw1, fun h0 => ?_⟩
        obtain ⟨t, ht, htr⟩ := he.right _ (norm_stripMap_of_re_eq_one h0)
          (re_stripMap_pos_of_re_eq_one h0).le
        rw [hroots w.1 (by simp [h0]), htr] at hw
        obtain ⟨m, -, hm⟩ := Multiset.mem_map.1 hw
        have hmem : w.2 ∈ arc (K.θ (2 * m)) (K.θ (2 * m + 1)) := ⟨t m, ht m, hm⟩
        exact hw2 m hmem ▸ M.sides.side m _ hmem
  · apply SymmetricProductSpace.ext
    rw [points_mk_piecewise, M.points_eq, ← hR, hI, K.roots_poly]
  · apply SymmetricProductSpace.ext
    rw [points_mk_piecewise, M.points_eq', ← hR, hI, K.rotate.roots_poly]
    rfl
  · obtain ⟨h, hs⟩ := stripForm_eq_apply u hq
    have hq1 : (planePoint q).re ∈ Icc (0 : ℝ) 1 := by simpa [planePoint] using hq.1
    rw [hs, hu, hroots _ hq1, K.monicPolynomial_pencil, hR]

end FurtherProofs.TautFoliation
