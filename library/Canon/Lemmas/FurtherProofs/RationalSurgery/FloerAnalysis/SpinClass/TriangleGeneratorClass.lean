/-
A tuple joined by a triangle to one with a class has that class.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.BallChangeExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TriangleClassOfCoordinates

/-!
# The class along a Whitney triangle

Let two diagrams on one surface share the first circles, the second circles of each being graphs
in coordinates which carry the turns of lifts, and let a Whitney triangle join a tuple of the
first diagram, chosen common points of the second circles and a tuple of the second diagram.  Its
windings jump across the three families by its edges, so the second tuple has the class of the
first (Ozsváth and Szabó, Holomorphic disks, §8.3).

## Main results

* `FloerAnalysis.SpinClass.exists_isGeneratorSpinClass_of_triangle`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function PoleDegree EulerVect FloerAnalysis.Isotopy HeegaardFloer
  HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [PreconnectedSpace S] {ι : S → M} {a c c' : Fin g → Circle → S} {z : S}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {H₁ H₂ : Set M}

/-- Two tuples with one point on each of a family of disjoint circles and the same image in the
symmetric product are equal. -/
private theorem eq_of_mk_eq {S : Type*} [TopologicalSpace S] {d : ℕ} {c : Fin d → Circle → S}
    (hc : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {p q : Fin d → S}
    (hp : ∀ k, p k ∈ range (c k)) (hq : ∀ k, q k ∈ range (c k))
    (h : SymmetricProductSpace.mk p = SymmetricProductSpace.mk q) : p = q := by
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 h.symm
  have hπk : ∀ k, π k = k := fun k => by
    by_contra hne
    exact disjoint_left.1 (hc hne) (hq (π k)) ((show p k = q (π k) from congrFun hπ k) ▸ hp k)
  exact funext fun k => (congrFun hπ k).trans (congrArg q (hπk k))

/-- **A triangle keeps the class**, in coordinates carrying the turns. -/
theorem exists_isGeneratorSpinClass_of_triangle
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = H₁ ∩ H₂)
    (ha : CurveFamily.IsCurveFamily a) (hc : CurveFamily.IsCurveFamily c)
    (hc' : CurveFamily.IsCurveFamily c') (hxc : CurveFamily.Crosses a c)
    (hxc' : CurveFamily.Crosses a c')
    (hasm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hcc : ∀ i j, (range (c i) ∩ range (c' j)).Finite)
    {Γ Γ' : Fin g → ℝ × ℝ → S} {b b' : Fin g → Circle → S} {f' : Fin g → ℝ → ℝ}
    (hb : GraphCoordinates Γ (fun _ _ => 0) b) (hbr : ∀ i, range (b i) = range (c i))
    (hb' : GraphCoordinates Γ' f' b') (hbr' : ∀ i, range (b' i) = range (c' i))
    {P : Set S} (hP : IsCompact P) (hzP : z ∉ P)
    (hPΓ : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → Γ i p ∈ P)
    (hPΓ' : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → Γ' i p ∈ P)
    {q₀ : Fin g → S} (hcarry : CarriesTurns ι Γ Γ' f' P q₀)
    (hq₀ : ∀ k, q₀ k ∈ range (c k) ∩ range (c' k))
    (hno : ∀ i j k p, p ∈ range (a i) → p ∈ range (c j) → p ∉ range (c' k))
    (hza : ∀ i, z ∉ range (a i)) {x y : SymmetricProductSpace S g}
    (hT : Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ c)) (torus (range ∘ c'))
      x (SymmetricProductSpace.mk q₀) y))
    (hw' : ∃ w, IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c' j) w)
    {p : Fin g → S} (hp : SymmetricProductSpace.mk p = x)
    {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hx : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c j) (ι z) (ι ∘ p) s) :
    ∃ q, SymmetricProductSpace.mk q = y ∧
      IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c' j) (ι z) (ι ∘ q) s := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep hT.some
  obtain ⟨f, -, hconst, ⟨s₀, t₀, hs₀, ht₀, hja⟩, ⟨u₁, t₁, hu₁, ht₁, hjc⟩,
    ⟨s₂, u₂, hs₂, hu₂, hjs⟩⟩ := HS.exists_isTriangleDomain ha hc hc' hu
  obtain ⟨w', hw'⟩ := hw'
  set x₀ := fun k => a k (Circle.exp (s₀ k))
  set y₀ := fun k => a k (Circle.exp (t₀ k))
  -- the three numberings
  have hu₁e : ∀ k, c k (Circle.exp (u₁ k)) = q₀ k := congrFun
    (eq_of_mk_eq hc.disjoint (fun k => mem_range_self _) (fun k => (hq₀ k).1) hu₁)
  have hu₂e : ∀ k, c' k (Circle.exp (u₂ k)) = q₀ k := congrFun
    (eq_of_mk_eq hc'.disjoint (fun k => mem_range_self _) (fun k => (hq₀ k).2) hu₂)
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p x₀).1 (hp.trans hs₀.symm)
  obtain ⟨πx, hπx⟩ := (SymmetricProductSpace.mk_eq_mk_iff x₀ _).1 (hs₀.trans ht₁.symm)
  obtain ⟨πy, hπy⟩ := (SymmetricProductSpace.mk_eq_mk_iff y₀ _).1 (ht₀.trans hs₂.symm)
  have hx₀ := isGeneratorSpinClass_comp_perm π hx
  rw [show (ι ∘ p) ∘ π = ι ∘ x₀ by rw [hπ]; rfl, SpinBalls.isGeneratorSpinClass_iff] at hx₀
  obtain ⟨w, hw, v, hv, hball, rfl⟩ := hx₀
  -- the basepoint is off the circles
  have hzc' : ∀ j, z ∉ range (c' j) := by
    intro j hj
    obtain ⟨θ, hθ⟩ := (hbr' j).ge hj
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = θ := ⟨_, Circle.exp_arg θ⟩
    rw [hb'.apply_exp] at hθ
    exact hzP (hθ ▸ hPΓ' j _ ((hb'.bound j t).trans (by norm_num)))
  have hzι : ∀ {b : Circle → S}, z ∉ range b → ι z ∉ range (ι ∘ b) := by
    rintro b h ⟨θ, hθ⟩
    exact h ⟨θ, hemb.injective hθ⟩
  obtain ⟨v', hv', hball'⟩ := exists_isBallChange hw' hH (x := ι ∘ y₀)
    (Equiv.refl _) πy.symm (fun k => ⟨_, rfl⟩)
    (fun k => ⟨Circle.exp (s₂ (πy.symm k)), congrArg ι
      ((congrFun hπy (πy.symm k)).trans (congrArg y₀ (πy.apply_symm_apply k)))⟩)
    (hrange.le (mem_range_self z)) (fun i => hzι (hza i)) fun j => hzι (hzc' j)
  refine ⟨y₀, ht₀, SpinBalls.isGeneratorSpinClass_iff.2 ⟨w', hw', v', hv', hball', ?_⟩⟩
  have hfin : ∀ {b : Fin g → Circle → S}, CurveFamily.IsCurveFamily b →
      CurveFamily.Crosses a b → ∀ i j, (range (a i) ∩ range (b j)).Finite := fun {b} hbf hx i j =>
    (finite_curves_inter ha hbf hx).subset (inter_subset_inter
      (subset_iUnion (fun i => range (a i)) i) (subset_iUnion (fun j => range (b j)) j))
  have hcl : ∀ {b : Fin g → Circle → S}, CurveFamily.IsCurveFamily b →
      IsClosed (⋃ i, range (b i)) := fun hbf => isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hbf.continuous i)).isClosed
  refine (mk_eq_mk_of_triangle_coordinates he hH hι hemb hdι hrange ha hc hc' hasm (hfin hc hxc)
    (hfin hc' hxc') hcc hw hw' hb hbr hb' hbr' hP hzP hPΓ hPΓ' hcarry hno hza
    (f := f) (fun q hq => ?_) πx πy (fun _ => rfl) (fun _ => rfl) hu₁e
    (fun k => congrFun hπx k) (fun k => congrFun hπy k) hu₂e
    (fun k θ h1 h2 => hja k θ ?_) (fun k θ h1 h2 => hjc k θ ?_)
    (fun k θ h1 h2 => hjs k θ ?_) hv hv' hball hball').symm
  · have hopen : IsOpen ((univ \ ((⋃ i, range (a i)) ∪ ⋃ j, range (c j))) \
        ⋃ j, range (c' j)) :=
      (isOpen_univ.sdiff ((hcl ha).union (hcl hc))).sdiff (hcl hc')
    have hq' : q ∈ (univ \ ((⋃ i, range (a i)) ∪ ⋃ j, range (c j))) \ ⋃ j, range (c' j) :=
      ⟨⟨mem_univ _, fun h => hq (h.imp_right Or.inl)⟩, fun h => hq (Or.inr (Or.inr h))⟩
    filter_upwards [hopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hq')] with r hr
    exact hconst q hq' r hr
  all_goals
    rintro (h | h) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exacts [h1 j hj, h2 j hj, h1 j hj, h2 j hj, h1 j hj, h2 j hj]

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
