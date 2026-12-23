/-
Triangles of exhausting families of the least index converge.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.TurnIndex
import Canon.Lemmas.FloerAnalysis.TRI.DiscLimit
import Canon.Lemmas.FurtherProofs.FloerNaturality.AsymptoticEnds.Assembly

/-!
# Compactness for triangles of exhausting families

Let families over the triangle equal one family `J` of the data on exhausting parts of the triangle
without its vertices and tend to the paths at the vertices.  With one basepoint, where discs of
these paths have positive index and triangles of `J` of bounded multiplicity have index at least
`μ₀`, triangles of the families of bounded multiplicity and index at most `μ₀` have a subsequence
that converges to a triangle of `J`.

## Main results

* `FurtherProofs.FloerNaturality.tendsto_of_tendsto_strip`: uniform convergence.
* `FurtherProofs.FloerNaturality.IsExhaustingSequence.exists_subseq_tendsto`: the compactness.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology NNReal ENNReal
open FurtherTheory.FloerNaturality (HasPositiveIndexOn IsPositiveTriangle
  isPositiveTriangle_of_isHolomorphicIn exists_composite_class multiplicity_le_of_limit)

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The three ends of the triangle in the charts of the strip. -/
def IsTriangleEnd (r : ℂ) (σ : ℝ) : Prop :=
  r = 1 ∧ (σ = 1 ∨ σ = -1) ∨ r = -I ∧ σ = -1

/-- **Uniform convergence.**  Maps of the disc with the values of `U` at the vertices that converge
to `U` locally uniformly off the puncture of the strip and are uniformly near these values at the
three ends converge uniformly. -/
theorem tendsto_of_tendsto_strip {X W : Type*} [TopologicalSpace X] [MetricSpace W]
    {e : X → W} (he : Topology.IsEmbedding e) {f : ℕ → C(closedBall (0 : ℂ) 1, X)}
    {U : C(closedBall (0 : ℂ) 1, X)}
    (hlim : TendstoLocallyUniformlyOn (fun n p => e (cornerForm 1 (diskExtension (f n)) p))
      (fun p => e (cornerForm 1 (diskExtension U) p)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ {0}))
    (hend : ∀ (r : ℂ) (σ : ℝ), IsTriangleEnd r σ → ∀ z : closedBall (0 : ℂ) 1,
      (z : ℂ) = r * (σ * I) → (∀ n, f n z = U z) ∧ ∀ δ > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
        ∀ t, R ≤ σ * t → ∀ s ∈ Icc (0 : ℝ) 1,
          dist (e (cornerForm r (diskExtension (f n)) (s, t))) (e (U z)) < δ) :
    Tendsto f atTop (𝓝 U) := by
  let : MetricSpace X := he.comapMetricSpace e
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  refine tendstoUniformly_of_trivial_chains (fun K hK hKd => ?_) fun r σ hσ hr => ?_
  · have hne : ∀ z ∈ K, (z : ℂ) ≠ -I ∧ (z : ℂ) ≠ -1 ∧ (z : ℂ) ≠ I := fun z hz =>
      ⟨fun h => disjoint_left.1 hKd hz (Or.inl h),
        fun h => disjoint_left.1 hKd hz (Or.inr (Or.inl h)),
        fun h => disjoint_left.1 hKd hz (Or.inr (Or.inr h))⟩
    have hinv : ∀ z ∈ K, stripMap (((stripInv (z : ℂ)).re : ℂ) + (stripInv (z : ℂ)).im * I) = z :=
      fun z hz => by
        rw [re_add_im, stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 z.2) (hne z hz).1
          (hne z hz).2.2]
    have hmaps : MapsTo (fun z : closedBall (0 : ℂ) 1 => ((stripInv z).re, (stripInv z).im)) K
        (Icc (0 : ℝ) 1 ×ˢ univ \ {0}) := fun z hz =>
      ⟨⟨re_stripInv_mem (mem_closedBall_zero_iff.1 z.2) (hne z hz).1 (hne z hz).2.2,
        mem_univ _⟩, fun h => (hne z hz).2.1 (by
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 h)
          rw [← hinv z hz, show (stripInv z).re = 0 from h1, show (stripInv z).im = 0 from h2]
          simp [stripMap_zero_eq])⟩
    have h := hlim.comp _ hmaps (continuousOn_stripInv_coord.mono fun z hz hv =>
      hv.elim (hne z hz).1 (hne z hz).2.2)
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 h) ε hε] with n hn z hz
    have hz' := hn z hz
    simp only [Function.comp_apply, cornerForm, discChart, one_mul, hinv z hz,
      StripDisc.diskExtension_apply z.2] at hz'
    exact hz'
  · have hE : IsTriangleEnd r σ := hr.imp (fun h => ⟨h, hσ⟩) id
    obtain ⟨h1, h2⟩ := hend r σ hE (endVertex r σ hσ) rfl
    refine ⟨h1, fun δ hδ => ?_⟩
    obtain ⟨R, hR⟩ := h2 δ hδ
    refine ⟨R, hR.mono fun n hn s t ht => ?_⟩
    have h := hn (σ * t) (by rcases hσ with rfl | rfl <;> linarith) s s.2
    have heq : cornerForm (r : ℂ) (diskExtension (f n)) (s, σ * t) = f n (endPoint r σ (s, t)) :=
      StripDisc.diskExtension_apply (endPoint r σ (s, t)).2
    rw [heq] at h
    exact h.le

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : ℕ → D.TriClass x y v}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

namespace IsExhaustingSequence

variable (H : IsExhaustingSequence Δ J F ψ u) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  (hstd : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ p ∈ Δ.nearDiagonal, ∀ w : Fin D.d → ℂ,
    F n z p w = Complex.I • w)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  (H₁ : HasAsymptotics Δ e i j 1 (-1) F u fun (_ : Unit) z => Jab z.1)
  (H₂ : HasAsymptotics Δ e j l (-I) (-1) F u fun (_ : Unit) z => Jbc z.1)
  (H₃ : HasAsymptotics Δ e i l 1 1 F u fun (_ : Unit) z => Jac z.1)
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : HasPositiveIndexOn D Jab A) (hB : HasPositiveIndexOn D Jbc B)
  (hC : HasPositiveIndexOn D Jac C) {M : ℕ} {μ₀ : ℤ}
  (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ c : D.TriClass x y v,
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c).Nonempty →
    (∀ p ∈ Δ.marked, ∀ k, IsTriangleMultiplicity p c k → k ≤ (M : ℤ)) → ∀ μ,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ → μ₀ ≤ μ)
  (hx : x ∈ A) (hy : y ∈ B) (hv : v ∈ C)
  (hμ : ∀ n, ∃ μ ≤ μ₀,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (ψ n) μ)
  (hM : ∀ n, ∀ p ∈ Δ.marked, ∀ k, IsTriangleMultiplicity p (ψ n) k → k ≤ (M : ℤ))

include H hij hjl hil hab hbc hac hfam hstd he H₁ H₂ H₃ hA hB hC h0 hx hy hv hμ hM in
/-- **No breaking.**  With one basepoint, triangles of exhausting families of the least index have a
subsequence that converges off the vertices to a triangle of `J` of this index with the same
corners, and is as near to them as wanted at the vertices. -/
theorem exists_unbroken_limit [Subsingleton (Fin D.k)] (m₀ : Fin D.k) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ₀ ∧
      (∀ p ∈ Δ.marked, ∀ k, IsTriangleMultiplicity p c k → k ≤ (M : ℤ)) ∧
      ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c,
        TendstoLocallyUniformlyOn
          (fun n p => e (cornerForm 1 (diskExtension (u (φ n))) p))
          (fun p => e (cornerForm 1 (diskExtension U) p)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ {0}) ∧
        ∀ (r : ℂ) (σ : ℝ), IsTriangleEnd r σ → ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = r * (σ * I) →
          ∃ R : ℝ, ∀ᶠ n in atTop, ∀ t, R ≤ σ * t → ∀ s ∈ Icc (0 : ℝ) 1,
            dist (e (cornerForm r (diskExtension (u (φ n))) (s, t))) (e (U z)) < ρ₀ := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  by_contra hG
  obtain ⟨h, hh⟩ := MultiDiagram.exists_turn_maps hij hjl hil m₀
  obtain ⟨φ, x', y', v', c₀, U, B₀, L₁, L₂, L₃, hφ, hU, hcore⟩ :=
    H.exists_breaking hij hjl hil hfam he h H₁ H₂ H₃ hρ₀
  have hpos : ∀ n, IsPositiveTriangle Δ (ψ (φ n)) (u (φ n)) := fun n => by
    obtain ⟨hW, hq, hsm, heq⟩ := H.mem (φ n)
    rw [← hq]
    exact isPositiveTriangle_of_isHolomorphicIn hW
      ⟨hsm, fun z hz hzV => (heq z hz).trans (hstd _ z hz _ hzV _)⟩
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  -- the chains have positive index
  have hch₁ := L₁.isDiscChain hab
  have hch₂ := L₂.isDiscChain hbc
  have hch₃ := L₃.isDiscChain hac
  have hx' : x' ∈ A := hch₁.last ▸ (hA.mem_iff_of_isDiscChain hch₁ _).2 hx
  have hy' : y' ∈ B := hch₂.last ▸ (hB.mem_iff_of_isDiscChain hch₂ _).2 hy
  have hv' : v' ∈ C := (hC.mem_iff_of_isDiscChain hch₃ _).1 (hch₃.last.symm ▸ hv)
  have h₁ := hA.isIndexChain hij hch₁ hx
  have h₂ := hB.isIndexChain hjl hch₂ hy
  have h₃ := hC.isIndexChain hil hch₃ hv'
  let M₁ := L₁.toVertexBreaking (h₁.mono zero_le_one)
  let M₂ := L₂.toVertexBreaking (h₂.mono zero_le_one)
  let M₃ := L₃.toVertexBreaking (h₃.mono zero_le_one)
  -- the index of the limit triangle is not smaller, so nothing else is left
  have hmult : ∀ p ∈ Δ.marked, ∀ k, IsTriangleMultiplicity p c₀ k → k ≤ (M : ℤ) :=
    fun p hp k hk => multiplicity_le_of_limit hfam hemb hpos hU hcore M₁ M₂ M₃ hp
      (fun n => hM _ p hp) hk
  obtain ⟨ν₀, hν₀, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) c₀
  have hν₀μ := h0 _ hx' _ hy' _ hv' _ ⟨U, hU⟩ hmult _ hν₀
  obtain ⟨k, c, ⟨μc, hμc, hle⟩, ⟨n, a, hn, ha, hcount⟩, uc, huc, rfl, hturn⟩ :=
    exists_composite_class hij hjl hil hfam hemb hpos (fun n m => hM _ _ (Δ.w_mem m)) hU
      ⟨ν₀, hν₀, le_rfl⟩ hcore M₁ M₂ M₃ h₁ h₂ h₃
  obtain ⟨μ, hμ0, hμk⟩ := hμ (φ k)
  obtain ⟨huk, hψk, -, -⟩ := H.mem (φ k)
  rw [← hψk] at hμk ha
  have hindex := hh x y v uc (u (φ k)) huc huk μc μ (n m₀) (a m₀) hμc hμk (hn m₀) (ha m₀) hturn
  rw [Fintype.sum_subsingleton _ m₀, Fintype.sum_subsingleton _ m₀] at hcount
  have hsum : ∀ {m : ℕ} (B : Fin m → Set (ℝ × ℝ)), (0 : ℤ) ≤ ∑ k, ((B k).ncard : ℤ) :=
    fun B => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hs₁ := hsum L₁.points
  have hs₂ := hsum L₂.points
  have hs₃ := hsum L₃.points
  replace hle : ν₀ + ∑ k : Fin L₁.length, (1 : ℤ) + ∑ k : Fin L₂.length, (1 : ℤ) +
    ∑ k : Fin L₃.length, (1 : ℤ) ≤ μc := hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
  replace hcount : n m₀ + (B₀.ncard + ∑ k, ((L₁.points k).ncard : ℤ) +
    ∑ k, ((L₂.points k).ncard : ℤ) + ∑ k, ((L₃.points k).ncard : ℤ)) ≤ a m₀ := hcount
  have hzero : ∀ {m : ℕ} {B : Fin m → Set (ℝ × ℝ)}, (∀ k, (B k).Finite) →
      ∑ k, ((B k).ncard : ℤ) = 0 → ∀ k, B k = ∅ := fun {m B} hB h k =>
    (ncard_eq_zero (hB k)).1 (by exact_mod_cast
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).1 h k (Finset.mem_univ k))
  have hp₁ := hzero L₁.windows.finite (by omega)
  have hp₂ := hzero L₂.windows.finite (by omega)
  have hp₃ := hzero L₃.windows.finite (by omega)
  obtain rfl : B₀ = ∅ := (ncard_eq_zero hcore.finite).1 (by omega)
  have hl₁ : L₁.length = 0 := by omega
  have hl₂ : L₂.length = 0 := by omega
  have hl₃ : L₃.length = 0 := by omega
  refine hG ?_
  obtain rfl : ν₀ = μ₀ := by omega
  obtain rfl : x' = x := L₁.last.symm.trans ((congrArg L₁.corner (Fin.ext hl₁)).trans L₁.first)
  obtain rfl : y' = y := L₂.last.symm.trans ((congrArg L₂.corner (Fin.ext hl₂)).trans L₂.first)
  obtain rfl : v' = v := L₃.first.symm.trans
    ((congrArg L₃.corner (Fin.ext hl₃.symm)).trans L₃.last)
  have hlim := hcore.tendsto
  rw [empty_union] at hlim
  refine ⟨φ, hφ, c₀, hν₀, hmult, U, hU, hlim, fun r σ hrσ z hz => ?_⟩
  obtain ⟨hUx, hUy, hUv, -⟩ := hU.choose
  rcases hrσ with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · rw [hUv z (by rw [hz]; push_cast; ring)]
    exact L₃.eventually_dist_lt hρ₀ hl₃ hp₃
  · rw [hUx z (by rw [hz]; push_cast; ring)]
    exact L₁.eventually_dist_lt hρ₀ hl₁ hp₁
  · rw [hUy z (by rw [hz]; push_cast; linear_combination I_mul_I)]
    exact L₂.eventually_dist_lt hρ₀ hl₂ hp₂

include H hij hjl hil hab hbc hac hfam hstd he H₁ H₂ H₃ hA hB hC h0 hx hy hv hμ hM in
/-- **Compactness for exhausting families.**  With one basepoint, where discs of the paths at the
vertices have positive index and triangles of `J` of multiplicities at most `M` at the marked points
have index at least `μ₀`, triangles of exhausting families of these multiplicities and of index at
most `μ₀` have a subsequence of one class of this index that converges to a triangle of `J`. -/
theorem exists_subseq_tendsto [Subsingleton (Fin D.k)] (m₀ : Fin D.k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ₀ ∧
      (∀ p ∈ Δ.marked, ∀ k, IsTriangleMultiplicity p c k → k ≤ (M : ℤ)) ∧ (∀ n, ψ (φ n) = c) ∧
      ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c, Tendsto (fun n => u (φ n)) atTop (𝓝 U) := by
  obtain ⟨φ, hφ, c, hc, hcM, U, hU, hlim, -⟩ := H.exists_unbroken_limit hij hjl hil hab hbc hac
    hfam hstd he H₁ H₂ H₃ hA hB hC h0 hx hy hv hμ hM m₀ one_pos
  -- triangles with the same corners agree at the vertices
  have hvert : ∀ {r : ℂ} {σ : ℝ}, IsTriangleEnd r σ → ∀ {z : closedBall (0 : ℂ) 1},
      (z : ℂ) = r * (σ * I) →
      ∀ {f g : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 f →
      IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 g → f z = g z := by
    rintro r σ (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) z hz f g hf hg
    · have hz' : (z : ℂ) = I := by rw [hz]; push_cast; ring
      rw [hf.2.2.1 z hz', hg.2.2.1 z hz']
    · have hz' : (z : ℂ) = -I := by rw [hz]; push_cast; ring
      rw [hf.1 z hz', hg.1 z hz']
    · have hz' : (z : ℂ) = -1 := by rw [hz]; push_cast; linear_combination I_mul_I
      rw [hf.2.1 z hz', hg.2.1 z hz']
  have ht : Tendsto (fun n => u (φ n)) atTop (𝓝 U) := by
    refine tendsto_of_tendsto_strip (he i j hij).isClosedEmbedding.isEmbedding hlim
      fun r σ hrσ z hz => ⟨fun n => hvert hrσ hz (H.mem _).choose hU.choose, fun δ hδ => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨χ, hχ, hfar⟩ := extraction_forall_of_frequently fun k : ℕ => hno k
    have hφχ := (hφ.comp hχ).tendsto_atTop
    obtain ⟨θ, hθ, c', -, -, U', hU', -, hend⟩ := (H.comp_tendsto hφχ).exists_unbroken_limit hij hjl
      hil hab hbc hac hfam (fun n => hstd _) he (H₁.comp_tendsto hφχ) (H₂.comp_tendsto hφχ)
      (H₃.comp_tendsto hφχ) hA hB hC h0 hx hy hv (fun n => hμ _) (fun n => hM _)
      m₀ hδ
    obtain ⟨R, hR⟩ := hend r σ hrσ z hz
    obtain ⟨n, hn, hRn⟩ := (hR.and ((tendsto_natCast_atTop_atTop.comp
      hθ.tendsto_atTop).eventually_ge_atTop R)).exists
    obtain ⟨t, ht, s, hs, hd⟩ := hfar (θ n)
    rw [hvert hrσ hz hU.choose hU'.choose] at hd
    exact hd.not_gt (hn t (hRn.trans ht) s hs)
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ht.eventually
    (eventually_triangleClass_eq hNc hNo hNd hU.choose))
  refine ⟨fun n => φ (n + n₀), hφ.comp (strictMono_id.add_const n₀), c, hc, hcM, fun n => ?_, U,
    hU, ht.comp (tendsto_add_atTop_nat n₀)⟩
  obtain ⟨hW, hq, -⟩ := H.mem (φ (n + n₀))
  exact hq.symm.trans ((hn₀ _ (Nat.le_add_left _ _) hW).symm.trans hU.choose_spec.1)

end IsExhaustingSequence

end FurtherProofs.FloerNaturality
