/-
The class left by a sequence of triangles that bubbles.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Bubbling
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Chains
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.WindowCount

/-!
# The composite of bubbling

Let maps of the triangle that meet divisors as holomorphic triangles do converge, off points of
concentration, to a holomorphic triangle and, in windows at the three vertices, to discs, some of
which form chains of non-negative index to the vertices.  The composite of the limit triangle and
the chains is a class of the given corners whose multiplicities at the basepoints and the points of
concentration sum to no more than the multiplicities of the maps, and along which given maps to the
circle turn as along one of them.

Nothing is assumed about the equation that the maps solve, so the complex structures of the sequence
may vary, and with them the surface.

## Main definitions

* `FurtherTheory.FloerNaturality.VertexBreaking`: windows at a vertex with a chain to the vertex.

## Main results

* `FurtherTheory.FloerNaturality.exists_composite_class`: the composite.
* `FurtherTheory.FloerNaturality.exists_deficit_class`: the composite with a point of concentration.
* `FurtherTheory.FloerNaturality.multiplicity_le_of_limit`: the multiplicities of the limit.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

open FamilySpace (Family)
open MultiAnalyticData (MeetsNear)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- Windows of the maps `u` at a vertex with limit discs, some of which form a chain from `x₀` to
`x₁` of non-negative index along which the maps `h` to the circle turn as towards the vertex. -/
structure VertexBreaking {κ : Type*} (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {W : Type*} [NormedAddCommGroup W] (e : SymmetricProductSpace D.Surface D.d → W) {a b : Fin N}
    (r : ℂ) (σ : ℝ) (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (x₀ x₁ : D.Generator a b) where
  /-- The number of windows. -/
  size : ℕ
  /-- Their times. -/
  time : ℕ → Fin size → ℝ
  /-- Their points of concentration. -/
  points : Fin size → Set (ℝ × ℝ)
  /-- The sources of the limit discs. -/
  source : Fin size → SymmetricProductSpace D.Surface D.d
  /-- Their targets. -/
  target : Fin size → SymmetricProductSpace D.Surface D.d
  /-- The limit discs. -/
  disc : Fin size → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  /-- The length of the chain. -/
  length : ℕ
  /-- The places of the discs of the chain. -/
  place : Fin length → Fin size
  /-- The generators of the chain. -/
  corner : Fin (length + 1) → D.Generator a b
  /-- They are windows. -/
  windows : Δ.IsEndWindows (range D.w) e a b r σ u time points source target disc
  /-- The discs form a chain of non-negative index. -/
  chain : IsNonnegChain x₀ x₁ disc place corner
  /-- The maps `h` turn towards the vertex as along the chain. -/
  turns : Bubble.HasEndTurns h r σ u (disc ∘ place)

variable {Δ}

/-- The windows of a sequence of holomorphic triangles, where discs have positive index. -/
def vertexBreakingOfEndBreaking {κ : Type*}
    {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N} (hab : a ≠ b)
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (h1 : D.HasPositiveIndex a b P) {r : ℂ} {σ : ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {x₀ x₁ : D.Generator a b} (L : Δ.EndBreaking (range D.w) h e P r σ u x₀ x₁) :
    VertexBreaking Δ h e r σ u x₀ x₁ :=
  { L with chain := (isIndexChain_of_isDiscChain hab h1 L.chain).mono zero_le_one }

/-- The windows of a subsequence. -/
def VertexBreaking.compSubseq {κ : Type*}
    {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N} {r : ℂ} {σ : ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {x₀ x₁ : D.Generator a b} (L : VertexBreaking Δ h e r σ u x₀ x₁) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) : VertexBreaking Δ h e r σ (fun k => u (χ k)) x₀ x₁ :=
  { L with
    time := fun k => L.time (χ k)
    windows := L.windows.comp_subseq hχ
    turns := L.turns.comp_tendsto hχ.tendsto_atTop }

/-- The corners of the discs of the chain. -/
theorem VertexBreaking.apply_ends {κ : Type*}
    {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N} {r : ℂ} {σ : ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {x₀ x₁ : D.Generator a b} (L : VertexBreaking Δ h e r σ u x₀ x₁) (k : Fin L.length) :
    (L.disc ∘ L.place) k StripPath.bottomPoint = (L.corner k.castSucc).1 ∧
      (L.disc ∘ L.place) k StripPath.topPoint = (L.corner k.succ).1 := by
  obtain ⟨hw, -⟩ := L.chain.index k
  exact ⟨hw.1 _ rfl, hw.2.1 _ rfl⟩

variable {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  {W : Type*} [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W}
  (he : Topology.IsEmbedding e) {x x' : D.Generator i j} {y y' : D.Generator j l}
  {v v' : D.Generator i l} {ψ : ℕ → D.TriClass x y v}
  {f : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hf : ∀ n, IsPositiveTriangle Δ (ψ n) (f n)) {b : ℕ}
  (hb : ∀ n m k, IsTriangleMultiplicity (D.w m) (ψ n) k → k ≤ (b : ℤ))
  {c₀ : D.TriClass x' y' v'} {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀) {μ₀ : ℤ} (hc₀ : D.IndexAtLeast c₀ μ₀)
  {B₀ : Set (ℝ × ℝ)} (hK₀ : Δ.IsBubbledCore (range D.w) e f U B₀)

include hij hjl hil hfam he hf hb hU hc₀ hK₀ in
/-- **The composite of a limit.**  Maps that meet divisors as triangles do, with bounded
multiplicities, a limit triangle and chains at the vertices leave a class of their corners whose
index is at least that of the limit triangle and the bounds along the chains, whose multiplicities
and the points of concentration sum to no more than the multiplicities of one of the maps and along
which given maps to the circle turn as along it. -/
theorem exists_composite_class {κ : Type*} [Finite κ]
    {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)}
    (M₁ : VertexBreaking Δ h e 1 (-1) f x x') (M₂ : VertexBreaking Δ h e (-I) (-1) f y y')
    (M₃ : VertexBreaking Δ h e 1 1 f v' v) {ν₁ : Fin M₁.length → ℤ} {ν₂ : Fin M₂.length → ℤ}
    {ν₃ : Fin M₃.length → ℤ} (h₁ : IsIndexChain x x' M₁.disc M₁.place M₁.corner ν₁)
    (h₂ : IsIndexChain y y' M₂.disc M₂.place M₂.corner ν₂)
    (h₃ : IsIndexChain v' v M₃.disc M₃.place M₃.corner ν₃) :
    ∃ k, ∃ c : D.TriClass x y v,
      D.IndexAtLeast c (μ₀ + ∑ a, ν₁ a + ∑ a, ν₂ a + ∑ a, ν₃ a) ∧ (∃ n a : Fin D.k → ℤ,
      (∀ m, IsTriangleMultiplicity (D.w m) c (n m)) ∧
      (∀ m, IsTriangleMultiplicity (D.w m) (ψ k) (a m)) ∧
      ∑ m, n m + (B₀.ncard + ∑ k, ((M₁.points k).ncard : ℤ) + ∑ k, ((M₂.points k).ncard : ℤ) +
        ∑ k, ((M₃.points k).ncard : ℤ)) ≤ ∑ m, a m) ∧
      ∃ (uc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (huc : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 uc), Quot.mk _ ⟨uc, huc⟩ = c ∧
        ∀ a (Θc Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θc z) = h a (uc z)) →
          (∀ z, Circle.exp (Θ z) = h a (f k z)) → ∀ z z' : closedBall (0 : ℂ) 1,
          (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) → (z' : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
          Θ z' - Θ z = Θc z' - Θc z := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hoff : ∀ m a k, D.w m ∉ (range ∘ D.curve a) k := fun m a => D.w_notMem_circle' m a
  -- along a subsequence the multiplicities of the maps are constant
  choose a ha _ using fun n m => existsUnique_isTriangleMultiplicity (hoff m i) (hoff m j)
    (hoff m l) (ψ n)
  have hmarked : ∀ m, D.w m ∈ divisorPoints Δ := fun m => by
    obtain ⟨G, -, hwG, hGoff, -, hGV, -⟩ := Δ.exists_nhds_marked (Δ.w_mem m)
    exact ⟨hGoff _ hwG, hGV _ hwG⟩
  have hnn : ∀ n m, 0 ≤ a n m := fun n m =>
    (Nat.cast_nonneg _).trans ((hf n).count _ (hmarked m) _ (ha n m)).2
  have hfin : (range a).Finite :=
    (Set.Finite.pi' fun _ : Fin D.k => finite_Icc (0 : ℤ) b).subset <| range_subset_iff.2
      fun k m => ⟨hnn _ m, hb _ m _ (ha _ m)⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ∃ᶠ k in atTop, a k = a₀ := by
    by_contra hno
    push Not at hno
    obtain ⟨k, hk⟩ := ((eventually_all_finite hfin).2 fun c _ => hno c).exists
    exact hk _ (mem_range_self k) rfl
  obtain ⟨φ, hφ, hφa⟩ := extraction_of_frequently_atTop ha₀
  let L₁ := M₁.compSubseq hφ
  let L₂ := M₂.compSubseq hφ
  let L₃ := M₃.compSubseq hφ
  have h₁ : IsIndexChain x x' L₁.disc L₁.place L₁.corner ν₁ := h₁
  have h₂ : IsIndexChain y y' L₂.disc L₂.place L₂.corner ν₂ := h₂
  have h₃ : IsIndexChain v' v L₃.disc L₃.place L₃.corner ν₃ := h₃
  have hmeet₀ : ∀ z ∈ B₀, ∃ w₀ ∈ range D.w,
      Δ.MeetsNear w₀ (fun k => cornerForm 1 (diskExtension (f (φ k)))) z := fun z hz =>
    (hK₀.meets z hz).imp fun _ h => ⟨h.1, MeetsNear.comp_tendsto Δ h.2 hφ.tendsto_atTop⟩
  have hlim₀ : TendstoLocallyUniformlyOn (fun k z => e (cornerForm 1 (diskExtension (f (φ k))) z))
      (fun z => e (cornerForm 1 (diskExtension U) z)) atTop
      (Icc (0 : ℝ) 1 ×ˢ univ \ (B₀ ∪ {0})) := fun V hV z hz =>
    (hK₀.tendsto V hV z hz).imp fun _ ht => ⟨ht.1, hφ.tendsto_atTop.eventually ht.2⟩
  choose n₀ hn₀ _ using fun m => existsUnique_isTriangleMultiplicity (hoff m i) (hoff m j)
    (hoff m l) c₀
  choose n₁ hn₁ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m i) (hoff m j)
    (Quot.mk _ ⟨L₁.disc k, L₁.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (L₁.source k) (L₁.target k))
  choose n₂ hn₂ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m j) (hoff m l)
    (Quot.mk _ ⟨L₂.disc k, L₂.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (L₂.source k) (L₂.target k))
  choose n₃ hn₃ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m i) (hoff m l)
    (Quot.mk _ ⟨L₃.disc k, L₃.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (L₃.source k) (L₃.target k))
  -- the points near which the region of a basepoint is met cover all
  have hcover : ∀ {h : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {B : Set (ℝ × ℝ)},
      B.Finite → (∀ z ∈ B, ∃ w₀ ∈ range D.w, Δ.MeetsNear w₀ h z) →
      (B.ncard : ℤ) ≤ ∑ m, ({z ∈ B | Δ.MeetsNear (D.w m) h z}.ncard : ℤ) := fun {h B} hB hc => by
    refine le_trans (Int.ofNat_le.2 ((ncard_le_ncard (t := ⋃ m ∈ (Finset.univ : Finset (Fin D.k)),
      {z ∈ B | Δ.MeetsNear (D.w m) h z}) (fun z hz => ?_)
      (hB.subset (iUnion₂_subset fun _ _ _ hz => hz.1))).trans
        (Finset.set_ncard_biUnion_le _ _))) (le_of_eq (Nat.cast_sum _ _))
    obtain ⟨-, ⟨m, rfl⟩, hm⟩ := hc z hz
    exact mem_iUnion₂.2 ⟨m, Finset.mem_univ m, hz, hm⟩
  -- the count at each basepoint, summed
  have hcount := fun m => add_sum_le_of_positive Δ hfam he.isInducing (Δ.w_mem m)
    (fun k => hf (φ k)) (b := (a₀ m).toNat)
    (fun k => ⟨a (φ k) m, by rw [hφa k]; exact Int.self_le_toNat _, ha _ m⟩) hU (hn₀ m)
    hK₀.finite hK₀.subset hlim₀ L₁.windows L₂.windows L₃.windows (hn₁ m) (hn₂ m) (hn₃ m)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun m (_ : m ∈ Finset.univ) => hcount m
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun m k => (({z ∈ L₁.points k | Δ.MeetsNear (D.w m) _ z}).ncard : ℤ)),
    Finset.sum_comm (f := fun m k => (({z ∈ L₂.points k | Δ.MeetsNear (D.w m) _ z}).ncard : ℤ)),
    Finset.sum_comm (f := fun m k => (({z ∈ L₃.points k | Δ.MeetsNear (D.w m) _ z}).ncard : ℤ))]
    at hsum
  have hB₀ := hcover hK₀.finite hmeet₀
  have hB₁ := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    hcover (L₁.windows.finite k) (L₁.windows.meets k)
  have hB₂ := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    hcover (L₂.windows.finite k) (L₂.windows.meets k)
  have hB₃ := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    hcover (L₃.windows.finite k) (L₃.windows.meets k)
  -- the turns of the limit and of the discs of the chains
  have hUW := hU.choose
  have hUc := hU.choose_spec.1
  let pm : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  have hturn : ∀ (g : C(closedBall (0 : ℂ) 1, Circle)),
      ∃ τ : ℝ × ℝ, ∀ Θ : C(closedBall (0 : ℂ) 1, ℝ), (∀ z, Circle.exp (Θ z) = g z) →
        (Θ pm - Θ StripPath.bottomPoint, Θ StripPath.topPoint - Θ StripPath.bottomPoint) = τ := by
    intro g
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    obtain ⟨Λ, hΛ⟩ := Bubble.exists_angle_closedBall g
    refine ⟨(Λ pm - Λ StripPath.bottomPoint, Λ StripPath.topPoint - Λ StripPath.bottomPoint),
      fun Θ hΘ => ?_⟩
    have heq := Bubble.sub_eq_sub_of_exp_eq Θ.continuous Λ.continuous
      (fun z => (hΘ z).trans (hΛ z).symm)
    exact Prod.ext
      (show Θ pm - Θ StripPath.bottomPoint = Λ pm - Λ StripPath.bottomPoint by
        linarith [heq pm StripPath.bottomPoint])
      (show _ = Λ StripPath.topPoint - Λ StripPath.bottomPoint by
        linarith [heq StripPath.topPoint StripPath.bottomPoint])
  choose t₀ ht₀ using fun o => hturn ((h o).comp U)
  have hT₀ : HasTurns h c₀ t₀ := ⟨U, hUW, hUc, fun o Θ hΘ z hz => by
    rw [show z = pm from Subtype.ext hz]
    exact ht₀ o Θ hΘ⟩
  choose f₁ hf₁ using fun k o => Bubble.exists_forall_turn_eq ((h o).comp (L₁.disc k))
  choose f₂ hf₂ using fun k o => Bubble.exists_forall_turn_eq ((h o).comp (L₂.disc k))
  choose f₃ hf₃ using fun k o => Bubble.exists_forall_turn_eq ((h o).comp (L₃.disc k))
  obtain ⟨c₁, hc₁, hm₁, hT₁⟩ := h₁.exists_spliceFirst hij hjl hil hoff L₁.windows.whitney
    hn₁ hc₀ hn₀ hf₁ hT₀
  obtain ⟨c₂, hc₂, hm₂, hT₂⟩ := h₂.exists_spliceSecond hij hjl hil hoff L₂.windows.whitney
    hn₂ hc₁ hm₁ hf₂ hT₁
  obtain ⟨c₃, hc₃, hm₃, uc, huc, hcq, hT₃⟩ := h₃.exists_spliceThird hij hjl hil hoff
    L₃.windows.whitney hn₃ hc₂ hm₂ hf₃ hT₂
  -- late in the sequence the maps turn between the vertices as the composite does
  have hvtx : ∀ k, f (φ k) StripPath.bottomPoint = x.1 ∧ f (φ k) pm = y.1 ∧
      f (φ k) StripPath.topPoint = v.1 := fun k => by
    obtain ⟨hw, -⟩ := (hf (φ k)).whitney
    exact ⟨hw.1 _ rfl, hw.2.1 _ rfl, hw.2.2.1 _ rfl⟩
  have hlim := Bubble.tendstoLocallyUniformlyOn_ball_of_strip hlim₀
  have hF : ((fun p : ℝ × ℝ => stripMap (p.1 + p.2 * I)) '' B₀).Finite := hK₀.finite.image _
  have hV₁ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ U V = (L₁.corner 0).1 ∧ (∀ n, f (φ n) V = (L₁.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ U V = (L₁.corner (Fin.last _)).1 ∧
          ∀ n, f (φ n) V = (L₁.corner 0).1 := fun V hV => by
    obtain rfl : V = StripPath.bottomPoint := Subtype.ext (hV.trans (by
      show (1 : ℂ) * ((-1 : ℝ) * I) = -I
      simp))
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₁.chain.last]; exact hUW.1 _ rfl
    · rw [L₁.chain.first]; exact (hvtx n).1
  have hV₂ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = -I * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ U V = (L₂.corner 0).1 ∧ (∀ n, f (φ n) V = (L₂.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ U V = (L₂.corner (Fin.last _)).1 ∧
          ∀ n, f (φ n) V = (L₂.corner 0).1 := fun V hV => by
    obtain rfl : V = pm := Subtype.ext (hV.trans (by
      show -I * ((-1 : ℝ) * I) = -1
      simp))
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₂.chain.last]; exact hUW.2.1 _ rfl
    · rw [L₂.chain.first]; exact (hvtx n).2.1
  have hV₃ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((1 : ℝ) * I) →
      (1 : ℝ) = 1 ∧ U V = (L₃.corner 0).1 ∧ (∀ n, f (φ n) V = (L₃.corner (Fin.last _)).1) ∨
        (1 : ℝ) = -1 ∧ U V = (L₃.corner (Fin.last _)).1 ∧
          ∀ n, f (φ n) V = (L₃.corner 0).1 := fun V hV => by
    obtain rfl : V = StripPath.topPoint := Subtype.ext (hV.trans (by
      show (1 : ℂ) * ((1 : ℝ) * I) = I
      simp))
    refine Or.inl ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₃.chain.first]; exact hUW.2.2.1 _ rfl
    · rw [L₃.chain.last]; exact (hvtx n).2.2
  have h12 := fun o => L₁.turns.eventually_end_eq he L₂.turns norm_one (by simp) (Or.inr rfl)
    (Or.inr rfl) (p := fun k => (L₁.corner k).1) (p' := fun k => (L₂.corner k).1) L₁.apply_ends
    L₂.apply_ends hV₁ hV₂ hF hlim o
  have h13 := fun o => L₁.turns.eventually_end_eq he L₃.turns norm_one norm_one (Or.inr rfl)
    (Or.inl rfl) (p := fun k => (L₁.corner k).1) (p' := fun k => (L₃.corner k).1) L₁.apply_ends
    L₃.apply_ends hV₁ hV₃ hF hlim o
  obtain ⟨k, hk⟩ := (eventually_all.2 fun o => (h12 o).and (h13 o)).exists
  have hsum' : ∀ o (Θc Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θc z) = h o (uc z)) →
      (∀ z, Circle.exp (Θ z) = h o (f (φ k) z)) →
      Θ pm - Θc pm = Θ StripPath.bottomPoint - Θc StripPath.bottomPoint ∧
      Θ StripPath.topPoint - Θc StripPath.topPoint =
        Θ StripPath.bottomPoint - Θc StripPath.bottomPoint := by
    intro o Θc Θ hΘc hΘ
    obtain ⟨h12', h13'⟩ := hk o
    obtain ⟨ΘU, hΘU⟩ := Bubble.exists_angle_closedBall ((h o).comp U)
    choose Θ₁ hΘ₁ using fun a => Bubble.exists_angle_closedBall ((h o).comp (L₁.disc (L₁.place a)))
    choose Θ₂ hΘ₂ using fun a => Bubble.exists_angle_closedBall ((h o).comp (L₂.disc (L₂.place a)))
    choose Θ₃ hΘ₃ using fun a => Bubble.exists_angle_closedBall ((h o).comp (L₃.disc (L₃.place a)))
    have e12 := h12' Θ ΘU hΘ hΘU Θ₁ hΘ₁ Θ₂ hΘ₂ StripPath.bottomPoint pm
      (show (-I : ℂ) = 1 * ((-1 : ℝ) * I) by simp) (show (-1 : ℂ) = -I * ((-1 : ℝ) * I) by simp)
    have e13 := h13' Θ ΘU hΘ hΘU Θ₁ hΘ₁ Θ₃ hΘ₃ StripPath.bottomPoint StripPath.topPoint
      (show (-I : ℂ) = 1 * ((-1 : ℝ) * I) by simp) (show (I : ℂ) = 1 * ((1 : ℝ) * I) by simp)
    have hc := Prod.ext_iff.1 (hT₃ o Θc hΘc pm rfl)
    have hU₀ := Prod.ext_iff.1 (ht₀ o ΘU hΘU)
    simp only [hf₁ _ o _ (hΘ₁ _), hf₂ _ o _ (hΘ₂ _)] at e12
    simp only [hf₁ _ o _ (hΘ₁ _), hf₃ _ o _ (hΘ₃ _)] at e13
    constructor <;> linarith [hc.1, hc.2, hU₀.1, hU₀.2]
  refine ⟨φ k, c₃, hc₃, ⟨_, a (φ k), hm₃, ha (φ k), ?_⟩, uc, huc, hcq,
    fun o Θc Θ hΘc hΘ z z' hz hz' => ?_⟩
  swap
  · obtain ⟨h12', h13'⟩ := hsum' o Θc Θ hΘc hΘ
    have hcases : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
        Θ z - Θc z = Θ StripPath.bottomPoint - Θc StripPath.bottomPoint := fun z hz => by
      rcases hz with hz | hz | hz
      · rw [show z = StripPath.bottomPoint from Subtype.ext hz]
      · rw [show z = pm from Subtype.ext hz, h12']
      · rw [show z = StripPath.topPoint from Subtype.ext hz, h13']
    linarith [hcases z hz, hcases z' hz']
  have ha0 : ∀ m, ((a₀ m).toNat : ℤ) = a (φ k) m := fun m => by
    rw [hφa k]
    exact Int.toNat_of_nonneg (hφa k ▸ hnn _ _)
  simp only [ha0] at hsum
  have hle : ∀ {m' L : ℕ} {ι : Fin L → Fin m'}, Function.Injective ι →
      ∀ {n : Fin D.k → Fin m' → ℤ}, (∀ m k, 0 ≤ n m k) →
      ∑ m, ∑ k, n m (ι k) ≤ ∑ m, ∑ k, n m k := fun {_ _ ι} hι {n} hn =>
    Finset.sum_le_sum fun m _ => by
      rw [← Finset.sum_image (f := n m) (fun a _ b _ h => hι h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hn m k
  change _ + (B₀.ncard + ∑ k, ((L₁.points k).ncard : ℤ) + ∑ k, ((L₂.points k).ncard : ℤ) +
    ∑ k, ((L₃.points k).ncard : ℤ)) ≤ _
  simp only [Finset.sum_add_distrib]
  linarith [hle L₁.chain.injective fun m k => Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m)
      (L₁.windows.whitney k) (L₁.windows.holo k) (hn₁ m k),
    hle L₂.chain.injective fun m k => Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m)
      (L₂.windows.whitney k) (L₂.windows.holo k) (hn₂ m k),
    hle L₃.chain.injective fun m k => Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m)
      (L₃.windows.whitney k) (L₃.windows.holo k) (hn₃ m k)]

include hij hjl hil hfam he hf hb hU hc₀ hK₀ in
/-- **The composite of bubbling.**  Maps that meet divisors as triangles do, with bounded
multiplicities, a limit triangle, chains at the vertices and a point of concentration, leave a class
of their corners whose index is at least that of the limit triangle, whose multiplicities sum to
less than those of one of the maps and along which given maps to the circle turn as along it. -/
theorem exists_deficit_class {κ : Type*} [Finite κ]
    {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)}
    (M₁ : VertexBreaking Δ h e 1 (-1) f x x') (M₂ : VertexBreaking Δ h e (-I) (-1) f y y')
    (M₃ : VertexBreaking Δ h e 1 1 f v' v)
    (hconc : B₀.Nonempty ∨ (∃ k, (M₁.points k).Nonempty) ∨ (∃ k, (M₂.points k).Nonempty) ∨
      ∃ k, (M₃.points k).Nonempty) :
    ∃ k, ∃ c : D.TriClass x y v, D.IndexAtLeast c μ₀ ∧ (∃ n a : Fin D.k → ℤ,
      (∀ m, IsTriangleMultiplicity (D.w m) c (n m)) ∧
      (∀ m, IsTriangleMultiplicity (D.w m) (ψ k) (a m)) ∧ ∑ m, n m + 1 ≤ ∑ m, a m) ∧
      ∃ (uc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (huc : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 uc), Quot.mk _ ⟨uc, huc⟩ = c ∧
        ∀ a (Θc Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θc z) = h a (uc z)) →
          (∀ z, Circle.exp (Θ z) = h a (f k z)) → ∀ z z' : closedBall (0 : ℂ) 1,
          (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) → (z' : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
          Θ z' - Θ z = Θc z' - Θc z := by
  obtain ⟨k, c, hc, ⟨n, a, hn, ha, hle⟩, hturn⟩ := exists_composite_class hij hjl hil hfam he hf hb
    hU hc₀ hK₀ M₁ M₂ M₃ M₁.chain M₂.chain M₃.chain
  refine ⟨k, c, by simpa using hc, ⟨n, a, hn, ha, le_trans ?_ hle⟩, hturn⟩
  have hpos : ∀ {m : ℕ} {B : Fin m → Set (ℝ × ℝ)}, (∀ k, (B k).Finite) →
      (∃ k, (B k).Nonempty) → (1 : ℤ) ≤ ∑ k, ((B k).ncard : ℤ) := by
    rintro m B hB ⟨k, hk⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ((B k).ncard : ℤ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ k))
    exact_mod_cast (ncard_pos (hB k)).2 hk
  have h0 : ∀ {m : ℕ} (B : Fin m → Set (ℝ × ℝ)), (0 : ℤ) ≤ ∑ k, ((B k).ncard : ℤ) :=
    fun B => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have := h0 M₁.points
  have := h0 M₂.points
  have := h0 M₃.points
  rcases hconc with h | h | h | h
  · have : (1 : ℤ) ≤ B₀.ncard := by exact_mod_cast (ncard_pos hK₀.finite).2 h
    linarith
  all_goals have := Nat.cast_nonneg (α := ℤ) B₀.ncard
  · linarith [hpos M₁.windows.finite h]
  · linarith [hpos M₂.windows.finite h]
  · linarith [hpos M₃.windows.finite h]

include hfam he hf hU hK₀ in
/-- **The multiplicities of the limit.**  The limit triangle has at a marked point at most the
multiplicity that bounds those of the maps. -/
theorem multiplicity_le_of_limit {κ : Type*}
    {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)}
    (M₁ : VertexBreaking Δ h e 1 (-1) f x x') (M₂ : VertexBreaking Δ h e (-I) (-1) f y y')
    (M₃ : VertexBreaking Δ h e 1 1 f v' v) {p : D.Surface} (hp : p ∈ Δ.marked) {b : ℕ}
    (hb : ∀ n k, IsTriangleMultiplicity p (ψ n) k → k ≤ (b : ℤ)) {k : ℤ}
    (hk : IsTriangleMultiplicity p c₀ k) : k ≤ b := by
  have hoff := D.notMem_circle (Δ.marked_finite_and_off.2 p hp)
  choose n₁ hn₁ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff j)
    (Quot.mk _ ⟨M₁.disc k, M₁.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (M₁.source k) (M₁.target k))
  choose n₂ hn₂ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff j) (hoff l)
    (Quot.mk _ ⟨M₂.disc k, M₂.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (M₂.source k) (M₂.target k))
  choose n₃ hn₃ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff l)
    (Quot.mk _ ⟨M₃.disc k, M₃.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (M₃.source k) (M₃.target k))
  have hcount := add_sum_le_of_positive Δ hfam he.isInducing hp hf (b := b)
    (fun k => (exists_isTriangleMultiplicity (hoff i) (hoff j) (hoff l) (ψ k)).imp
      fun a ha => ⟨hb k a ha, ha⟩) hU hk hK₀.finite hK₀.subset hK₀.tendsto M₁.windows M₂.windows
    M₃.windows hn₁ hn₂ hn₃
  have hnn : ∀ {m : ℕ} (f : Fin m → ℤ) (g : Fin m → ℕ), (∀ a, 0 ≤ f a) →
      0 ≤ ∑ a, (f a + (g a : ℤ)) := fun f g hf =>
    Finset.sum_nonneg fun a _ => add_nonneg (hf a) (Nat.cast_nonneg _)
  have h₁ := hnn n₁ (fun a => {z ∈ M₁.points a | Δ.MeetsNear p (fun k => Bubble.shiftTime
    (cornerForm 1 (diskExtension (f k))) (M₁.time k a)) z}.ncard) fun a =>
      Δ.multiplicity_nonneg_of_holomorphicIn hp (M₁.windows.whitney a) (M₁.windows.holo a) (hn₁ a)
  have h₂ := hnn n₂ (fun a => {z ∈ M₂.points a | Δ.MeetsNear p (fun k => Bubble.shiftTime
    (cornerForm (-I) (diskExtension (f k))) (M₂.time k a)) z}.ncard) fun a =>
      Δ.multiplicity_nonneg_of_holomorphicIn hp (M₂.windows.whitney a) (M₂.windows.holo a) (hn₂ a)
  have h₃ := hnn n₃ (fun a => {z ∈ M₃.points a | Δ.MeetsNear p (fun k => Bubble.shiftTime
    (cornerForm 1 (diskExtension (f k))) (M₃.time k a)) z}.ncard) fun a =>
      Δ.multiplicity_nonneg_of_holomorphicIn hp (M₃.windows.whitney a) (M₃.windows.holo a) (hn₃ a)
  linarith [Nat.cast_nonneg (α := ℤ) {z ∈ B₀ | Δ.MeetsNear p
    (fun k => cornerForm 1 (diskExtension (f k))) z}.ncard]

end FurtherTheory.FloerNaturality
