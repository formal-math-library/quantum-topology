/-
The crossings of the discs and triangles of low index with the divisor of a point.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Discs
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.GivenPoint
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.FiniteTriangles
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.OldClasses

/-!
# Crossings of discs and triangles of low index

On a triple with one basepoint let the domains of low index between selected generators be bounded.
For regular paths there are then finitely many discs of index one up to translation between them,
and for a regular family over the triangle finitely many triangles of index at most zero.  So off a
finite set every point is met by them in finitely many tuples, of distinct points and without a
further marked point.

## Main results

* `FurtherProofs.NeckTriangles.finite_disc_of_hasLowDomainBound`: finitely many discs.
* `FurtherProofs.NeckTriangles.finite_setOf_isLowTriangle`: finitely many triangles.
* `FurtherProofs.NeckTriangles.exists_finite_triangle_crossings`: the tuples of triangles.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
  FurtherTheory.FloerNaturality

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

/-- **Finitely many discs of index one** join two generators between which the domains of low index
are bounded. -/
theorem finite_disc_of_hasLowDomainBound {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {G : Set D.Generator} {N : ℕ} {J : D.target.Path D.d}
    (hreg : IsLowRegular p univ J) (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) (hk : D.k = 1)
    (hN : HasLowDomainBound D G N) {x y : D.Generator} (hx : x ∈ G) (hy : y ∈ G) :
    Finite (Disc D.lower D.upper J x y) := by
  obtain ⟨J₀, ⟨hBf, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hBf.fin_param
  have hoff := A.mem_offCurves_of_range_eq hw
  refine finite_univ_iff.1 (((finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin l => N)).biUnion
    fun k _ => finite_coe_iff.1 (hreg.finite_disc_of_exponent hp hp' hJ hk
      (fun _ _ _ _ => mem_univ _) hw (mem_univ x) y k)).subset fun t _ => ?_)
  obtain ⟨u, hu, -⟩ := t.2.2
  obtain ⟨f, hf, hf0⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu
  refine mem_biUnion (x := exponent D.lower D.upper w t.1.1) (fun i => ?_) rfl
  rw [exponent_apply hoff ((hf _ (hoff i) _).2 rfl)]
  have := hN x hx y hy t.1.1 f 1 0 t.1.2 hf (by simp) (fun q hq => by simpa using hf0 q hq) _
    (hoff i)
  exact Int.toNat_le.2 (by simpa using this)

section Triangles

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {V : ∀ i j, Set (D.Generator i j)}
  {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- All generators, for a regular path. -/
theorem hasPositiveIndexOn_univ (hp : 2 < p) (hp' : p ≠ ⊤) {i j : Fin 3} {hij : i ≠ j}
    {P : D.PathOn} (h : Δ.IsRegularPath p i j hij P) :
    HasPositiveIndexOn D P (univ : Set (D.Generator i j)) where
  mem_iff _ := iff_of_true (mem_univ _) (mem_univ _)
  one_le _ φ w hw hne μ hμ := h.hasPositiveIndex hp hp' _ _ φ w hw hne μ hμ

/-- **Finitely many triangles of index at most zero** join selected generators between which the
domains of low index are bounded. -/
theorem finite_setOf_isLowTriangle (hk : D.k = 1) {N : ℕ} (hN : HasLowTriangleBound D V N)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : ∀ i j (h : i < j), Δ.IsRegularPath p i j h.ne (J i j))
    (hK : Δ.IsRegularFamily p J 0 1 2 K) :
    {u | IsLowTriangle K (V 0 1) (V 1 2) (V 0 2) 0 u}.Finite := by
  have h01 := hJ 0 1 (by decide)
  have h12 := hJ 1 2 (by decide)
  have h02 := hJ 0 2 (by decide)
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have m₀ : Fin D.k := Fin.cast hk.symm 0
  have : Finite (D.Generator 0 1) := (D.pair 0 1 (by decide)).finite_generator
  have : Finite (D.Generator 1 2) := (D.pair 1 2 (by decide)).finite_generator
  have : Finite (D.Generator 0 2) := (D.pair 0 2 (by decide)).finite_generator
  obtain ⟨hreg, T, hT, hfam⟩ := hK
  have hnonneg : ∀ {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2}
      {ψ : D.TriClass x y v}, ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∀ μ,
      IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) ψ μ → 0 ≤ μ :=
    fun u hu μ hμ => Δ.index_nonneg_of_mem (J := ⟨K, hfam⟩) (by decide) (by decide) (by decide)
      h01.path h12.path h02.path (Δ.hasTriangleFredholmIndex (by decide) (by decide) (by decide)
        h01.path h12.path h02.path hp hp' T) hμ hreg hu
  have hfin := fun (x : D.Generator 0 1) (y : D.Generator 1 2) (v : D.Generator 0 2) =>
    FurtherProofs.FloerNaturality.finite_rigidTriangles_of_le (M := N) m₀ (by decide) (by decide)
      (by decide) hp hp' (J₀ := ![J 0 1, J 1 2, J 0 2])
      (Fin.forall_fin_succ.2 ⟨h01.path, Fin.forall_fin_two.2 ⟨h12.path, h02.path⟩⟩) hfam
      (hasPositiveIndexOn_univ hp hp' h01) (hasPositiveIndexOn_univ hp hp' h12)
      (hasPositiveIndexOn_univ hp hp' h02)
      (fun x _ y _ v _ ψ _ u hu μ hμ => ⟨hnonneg u hu μ hμ, fun _ => hreg x.1 y.1 v.1 ψ u hu⟩)
      (mem_univ x) (mem_univ y) (mem_univ v)
  refine (finite_iUnion fun x => finite_iUnion fun y => finite_iUnion fun v =>
    hfin x y v).subset ?_
  rintro u ⟨x, hx, y, hy, v, hv, ψ, μ, hμ, hμ0, hu⟩
  obtain rfl : μ = 0 := le_antisymm hμ0 (hnonneg u hu μ hμ)
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  refine mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨v, ψ, hμ, fun z hz k hkz => ?_, hu⟩⟩⟩
  have hoff := Δ.marked_finite_and_off.2 z hz
  have hfp : ∀ q ∉ circleUnion D, IsTriangleMultiplicity q ψ (f q) := fun q hq =>
    hf q (D.notMem_circle hq 0) (D.notMem_circle hq 1) (D.notMem_circle hq 2)
  rw [(existsUnique_isTriangleMultiplicity (D.notMem_circle hoff 0) (D.notMem_circle hoff 1)
    (D.notMem_circle hoff 2) ψ).unique hkz (hfp z hoff)]
  simpa using hN x hx y hy v hv ψ f 0 0 hf hμ (by simp) (fun q hq => by
    simpa using (Δ.multiplicity_nonneg_of_triangle hfam hu hq (hfp q hq)).1) z hoff

/-- **Crossing tuples of triangles at given points.**  Off a finite set, finitely many triangles of
a family meet the divisor of a point off the circles in finitely many tuples, at times away from the
boundary, of distinct points and without a marked point. -/
theorem exists_finite_triangle_crossings {Jab Jbc Jac : D.PathOn} {T : ℝ}
    (hfam : IsTriangleFamily (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {M : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hM : M.Finite)
    (hMK : ∀ u ∈ M, ∃ (x : D.Generator 0 1) (y : D.Generator 1 2) (v : D.Generator 0 2)
      (ψ : D.TriClass x y v), u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :
    ∃ F : Set D.Surface, F.Finite ∧ ∀ p ∉ F, p ∉ circleUnion D →
      (∀ x : SymmetricProductSpace D.Surface D.d, p ∈ points x → x ∈ Δ.nearDiagonal) →
      ∃ X : Finset (SymmetricProductSpace D.Surface D.d),
        (∀ ξ ∈ X, p ∈ points ξ ∧ (points ξ).Nodup ∧ ∀ a ∈ points ξ, a ∉ Δ.marked) ∧
        (∀ u ∈ M, ∀ z, p ∈ points (u z) → u z ∈ X) ∧
        ∃ R < (1 : ℝ), ∀ u ∈ M, ∀ z, p ∈ points (u z) → ‖(z : ℂ)‖ ≤ R := by
  classical
  obtain ⟨hV, hdiag, hdiv, -⟩ := Δ.data_conditions
  obtain ⟨hBf, hBoff⟩ := Δ.marked_finite_and_off
  have hext : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) z,
      diskExtension u (z : closedBall (0 : ℂ) 1) = u z := fun u z => dif_pos z.2
  -- the times at which a triangle meets a divisor
  have hcr : ∀ u ∈ M, ∀ q ∉ circleUnion D,
      (∀ x : SymmetricProductSpace D.Surface D.d, q ∈ points x → x ∈ Δ.nearDiagonal) →
      {z | q ∈ points (u z)}.Finite ∧ ∀ z, q ∈ points (u z) → ‖(z : ℂ)‖ < 1 :=
    fun u hu q hq hqV => by
      obtain ⟨x, y, v, ψ, hψ⟩ := hMK u hu
      obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (D.notMem_circle hq 0)
        (D.notMem_circle hq 1) (D.notMem_circle hq 2) ψ
      have hint : ∀ z, q ∈ points (u z) → ‖(z : ℂ)‖ < 1 := fun z hz =>
        (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 => (triangle_boundary_off
          (D.notMem_circle hq 0) (D.notMem_circle hq 1) (D.notMem_circle hq 2) hψ.1).1 z h1 hz
      refine ⟨((Δ.finite_and_ncard_le_of_triangle hfam hψ hq (fun t ⟨k, hk⟩ =>
        hqV _ (mem_points_mk.2 ⟨k, hk⟩)) hn).1.preimage Subtype.val_injective.injOn).subset
          fun z hz => ⟨mem_ball_zero_iff.2 (hint z hz), ?_⟩, hint⟩
      rwa [hext]
  -- the times at which it meets the diagonal
  have hdg : ∀ u ∈ M, {z | ¬ (points (u z)).Nodup}.Finite := fun u hu => by
    obtain ⟨x, y, v, ψ, hψ⟩ := hMK u hu
    have hhol := Δ.isHolomorphicIn_of_triangle hfam hψ
    have hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (points (u z)).Nodup := fun z hz => by
      have hoff : ∀ i, u z ∈ torus (range ∘ D.curve i) → (points (u z)).Nodup := fun i h =>
        nodup_points_of_notMem hdiag fun h' =>
          disjoint_left.1 (Δ.disjoint_closure i) (subset_closure h') h
      rcases le_total 0 (z : ℂ).re with hr | hr
      · exact hoff 0 (hψ.1.2.2.2.1 z hz hr)
      · rcases le_total (z : ℂ).im 0 with hi | hi
        · exact hoff 1 (hψ.1.2.2.2.2.1 z hz hr hi)
        · exact hoff 2 (hψ.1.2.2.2.2.2 z hz hr hi)
    refine ((finite_diagonalPreimage_of_nodup_sphere hV hdiag (u := u) (fun z hz => ?_)
      hhol.contMDiffOn hhol.equation).preimage Subtype.val_injective.injOn).subset fun z hz =>
        ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 => hz (hbd z h1)), ?_⟩
    · rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
      exact hbd _ hz
    · rwa [hext]
  refine ⟨⋃ u ∈ M, (⋃ z ∈ {z | ¬ (points (u z)).Nodup}, {q | q ∈ points (u z)}) ∪
      ⋃ b ∈ Δ.marked, ⋃ z ∈ {z | b ∈ points (u z)}, {q | q ∈ points (u z)},
    hM.biUnion fun u hu => ((hdg u hu).biUnion fun z _ => Multiset.finite_toSet _).union
      (hBf.biUnion fun b hb => (hcr u hu b (hBoff b hb) fun x hx => ?_).1.biUnion fun z _ =>
        Multiset.finite_toSet _), fun p hp hpoff hpV => ?_⟩
  · obtain ⟨t, rfl⟩ := mk_surjective x
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    exact hdiv ⟨t, ⟨k, hb⟩, rfl⟩
  have hZ : (⋃ u ∈ M, {z | p ∈ points (u z)}).Finite :=
    hM.biUnion fun u hu => (hcr u hu p hpoff hpV).1
  have hX : (⋃ u ∈ M, u '' {z | p ∈ points (u z)}).Finite :=
    hM.biUnion fun u hu => (hcr u hu p hpoff hpV).1.image u
  obtain ⟨R, hR, hRZ⟩ : ∃ R < (1 : ℝ), ∀ z ∈ ⋃ u ∈ M, {z | p ∈ points (u z)}, ‖(z : ℂ)‖ ≤ R := by
    have h1 : ∀ᶠ R in 𝓝[<] (1 : ℝ), ∀ z ∈ ⋃ u ∈ M, {z | p ∈ points (u z)}, ‖(z : ℂ)‖ ≤ R :=
      (eventually_all_finite hZ).2 fun z hz => by
        obtain ⟨u, hu, hpz⟩ := mem_iUnion₂.1 hz
        filter_upwards [Ioo_mem_nhdsLT ((hcr u hu p hpoff hpV).2 z hpz)] with R hR using hR.1.le
    obtain ⟨R, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨R, h3, h2⟩
  refine ⟨hX.toFinset, fun ξ hξ => ?_, fun u hu z hz => hX.mem_toFinset.2
    (mem_biUnion hu ⟨z, hz, rfl⟩), R, hR, fun u hu z hz => hRZ z (mem_biUnion hu hz)⟩
  obtain ⟨u, hu, z, hz, rfl⟩ := mem_iUnion₂.1 (hX.mem_toFinset.1 hξ)
  refine ⟨hz, ?_, fun a ha haB => hp (mem_biUnion hu (Or.inr
    (mem_biUnion haB (mem_biUnion (x := z) ha hz))))⟩
  by_contra hnd
  exact hp (mem_biUnion hu (Or.inl (mem_biUnion (x := z) hnd hz)))

end Triangles

end FurtherProofs.NeckTriangles

end
