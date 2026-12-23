/-
Good surfaces have adapted diagrams with crossed edges.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.Extension
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SlabPair
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.Slices
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.Transverse
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.VerticalArcs
import Canon.Bridge.Proofs.Sutured.NonemptySurface
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.SlabAdapted
import Canon.Lemmas.Sutured.DiagramOfField.Assembly

/-!
# Adapted diagrams of good surfaces

A good surface can be given vertical slices and then a slab.  The pair of the slab extends to a
gradient-like field with two heights of zeros, which is made transverse off the slab and so
gives a diagram, adapted to a shift of the surface.

## Main results

* `FarFloer.Sutured.exists_slabField`: the field of a slab on the whole manifold.
* `FarFloer.Sutured.exists_adapted`: the adapted diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured Sutured.EndFlow

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}

/-- A zero of the field of a slab in the closed slab with a standard form of index one is on the
side `-c`, and one of index two is on the side `c`. -/
theorem exists_side_of_standardZero (hs : S.IsSlab c g w V a h X U Z) {q : M}
    (hq : q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}) {k : ℕ} (hk : k = 1 ∨ k = 2)
    (hz : HasStandardZero w q k) :
    ∃ z ∈ Z, k = 1 ∧ q = S.tube (z, -c) ∨ k = 2 ∧ q = S.tube (z, c) := by
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  obtain ⟨y, rfl⟩ := hι.range_eq.ge hz.1
  have hk3 : k ≤ 3 := by rcases hk with rfl | rfl <;> norm_num
  have hl := hz.isLinearZero_pullField hι hk3 (v := w) (Eventually.of_forall fun _ => rfl)
  have h0 : w (ι y) = 0 :=
    (hι.pullField_eq_zero_iff w y).1 (pullField_eq_zero_of_isLinearZero hl)
  obtain ⟨z, hzZ, s, hsc, hze⟩ := (hs.zero_iff _ (hs.mem_open hq)).1 h0
  obtain ⟨h1, -, h2, -⟩ := hs.standardZero hzZ
  have key : ∀ {k' : ℕ}, k' ≤ 3 → HasStandardZero w (ι y) k' → k = k' := fun hk' h =>
    hl.unique (h.isLinearZero_pullField hι hk' (v := w) (Eventually.of_forall fun _ => rfl))
  refine ⟨z, hzZ, ?_⟩
  rcases (abs_eq hs.pos.le).1 hsc with rfl | rfl
  · exact Or.inr ⟨key (by norm_num) (hze ▸ h2), hze.symm⟩
  · exact Or.inl ⟨key (by norm_num) (hze ▸ h1), hze.symm⟩

/-- **The field of a slab on the manifold.**  The pair of a slab about a surface in a balanced
manifold is that of a balanced diagram on the slab, whose zeros are at two heights. -/
theorem exists_slabField (hγ : γ.IsBalanced) (hs : S.IsSlab c g w V a h X U Z) :
    ∃ (D : BalancedDiagram γ) (α β : ℝ), α < 0 ∧ 0 < β ∧
      (∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) ∧
      ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β := by
  have hc := hs.pos
  set K := S.tube '' {p | p.2 ∈ Icc (-c) c}
  have hK : IsClosed K := DecomposingSurface.isClosed_tube_image isClosed_Icc subset_rfl
  have hinvK : ∀ {v : ∀ q : M, TangentSpace (𝓡∂ 3) q},
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M)) →
      (∀ q ∈ K, v q = w q) → ∀ ρ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ρ →
      ∀ (cu : ℝ → M) (J : Set ℝ), IsOpen J → IsPreconnected J →
      IsMIntegralCurveOn cu (fun q => ρ q • v q) J → ∀ t ∈ J, cu t ∈ K → ∀ s ∈ J, cu s ∈ K :=
    fun hv hvw ρ hρ cu J _ hJc hcu t ht htK =>
      hs.invariant hv hvw ρ hρ cu J hJc hcu t ht (Icc (-c) c) (Or.inl rfl) htK
  have hfin : {q | q ∈ U ∧ w q = 0}.Finite := by
    refine ((hs.finite.prod (Set.toFinite ({-c, c} : Set ℝ))).image S.tube).subset ?_
    rintro q ⟨hqU, h0⟩
    obtain ⟨z, hz, s, hsc, rfl⟩ := (hs.zero_iff q hqU).1 h0
    refine ⟨(z, s), ⟨hz, ?_⟩, rfl⟩
    rcases (abs_eq hc.le).1 hsc with rfl | rfl <;> simp
  have hzero : ∀ q ∈ U, w q = 0 → q ∈ K ∧ (HasStandardZero w q 1 ∧ g q = -(2 * c / 3) ∨
      HasStandardZero w q 2 ∧ g q = 2 * c / 3) := by
    intro q hqU h0
    obtain ⟨z, hz, s, hsc, rfl⟩ := (hs.zero_iff q hqU).1 h0
    obtain ⟨h1, h1g, h2, h2g⟩ := hs.standardZero hz
    refine ⟨⟨(z, s), abs_le.1 hsc.le, rfl⟩, ?_⟩
    rcases (abs_eq hc.le).1 hsc with rfl | rfl
    · exact Or.inr ⟨h2, h2g⟩
    · exact Or.inl ⟨h1, h1g⟩
  obtain ⟨d, v, f, al, bu, α, β, hgl, hα, hβ, hfa, hfb, hvw, hbd⟩ :=
    hγ.exists_isGradientLike_eqOn (g := g) (w₀ := w) (U := U) (K := K) (α := -(2 * c / 3))
      (β := 2 * c / 3) (by linarith) (by linarith) hs.contMDiff_height hs.contMDiff_field hs.isOpen
      hs.boundary_subset hK (fun q hq => hs.mem_open hq) hs.eq_rMinus hs.eq_rPlus hs.eq_suture
      hs.mem_Icc hs.mem_Ioo hs.isBoundaryVector hs.mfderiv_ne_zero hs.increases hfin hzero
      (hinvK hs.contMDiff_field fun _ _ => rfl)
      (fun p hp h1 => by
        obtain ⟨z, hz, ⟨-, rfl⟩ | ⟨h, -⟩⟩ := exists_side_of_standardZero hs hp (Or.inl rfl) h1
        · exact hs.exists_forward_trap hz
        · norm_num at h)
      (fun p hp h2 => by
        obtain ⟨z, hz, ⟨h, -⟩ | ⟨-, rfl⟩⟩ := exists_side_of_standardZero hs hp (Or.inr rfl) h2
        · norm_num at h
        · exact hs.exists_backward_trap hz)
  obtain ⟨v', hgl', hv'K, -, htr⟩ := Sutured.exists_transverse_off hγ hgl hα hβ hfa
    hfb hK (hinvK hgl.1 hvw)
    (fun i j c₁ c₂ h1 h2 hd1 hd2 he hcK hv =>
      hs.transverse_traces hγ hgl hvw i j c₁ c₂ h1 h2 hd1 hd2 he hcK hv)
  obtain ⟨D, -, hDv, hDf⟩ :=
    hgl'.exists_balancedDiagram hγ.tori_eq_empty hγ.2.2 hα hβ hfa hfb htr
  refine ⟨D, α, β, hα.2, hβ.1, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hDv, hv'K q hq, hvw q hq]
  · rw [hDv] at hq
    rw [hDf]
    rcases (hgl'.2.2.2.1 q).1 hq with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [Or.inl (hfa i), Or.inr (hfb j)]

/-- **A good surface has an adapted diagram**, with crossed edges, for some good surface with the
same decomposition and outer structures. -/
theorem exists_adapted (hγ : γ.IsBalanced) [Nonempty M] (hS : S.IsGood) {M' : Type}
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
    [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
    {γ' : SuturedManifold o'} (hdec : S.IsDecomposition γ') :
    ∃ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface) (S₁ : DecomposingSurface γ),
      Nonempty D.Surface ∧ D.IsAdaptedTo C S₁ ∧ D.CrossesEdges C ∧ S₁.IsGood ∧
      S₁.IsDecomposition γ' ∧ ∀ s, S₁.IsOuter s ↔ S.IsOuter s := by
  have hT := hγ.tori_eq_empty
  obtain ⟨T₁, hT₁, hv₁, hd₁, ho₁⟩ := DecomposingSurface.exists_hasVerticalArcs hT hS hdec
  obtain ⟨T₂, c₀, hc₀, hv₂, hT₂, -, hd₂, ho₂⟩ :=
    DecomposingSurface.exists_hasVerticalSlices hT hT₁ hv₁ hd₁
  obtain ⟨c, g, w, V, a, h, X, U, Z, -, hs⟩ :=
    DecomposingSurface.exists_isSlab hT hT₂ hc₀ hv₂
  obtain ⟨D, α, β, hα, hβ, heq, hlev⟩ := exists_slabField hγ hs
  obtain ⟨C, S₁, ha, hcr, hg, ho, hd⟩ := exists_slabAdapted hγ hT₂ hs heq hlev hα hβ
  exact ⟨D, C, S₁, D.nonempty_surface hγ, ha, hcr, hg, hd.2 hd₂,
    fun s => (ho s).trans ((ho₂ s).trans (ho₁ s))⟩

end FarFloer.Sutured
