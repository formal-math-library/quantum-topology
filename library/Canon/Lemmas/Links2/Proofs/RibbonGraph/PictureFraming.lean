/-
The framings of the pictures of a ribbon graph given by curves and squares.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.PictureFamily
import Canon.Lemmas.Links2.Proofs.RibbonGraph.FramingHomotopy

/-!
# Pictures of one graph differ by a homotopy of the framing

## Main results

* `Published2.Links.RibbonGraph.exists_field`: a continuous vector field along the cores of a
  drawn graph with given values.
* `Published2.Links.RibbonGraph.cores_eq_of_isPictureOf`: the cores of a picture.
* `Published2.Links.RibbonGraph.isFramingHomotopic_of_isPictureOf`: two pictures of one graph.
-/

universe v u

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour)
open RibbonGraphB (InManifold sigma_tangent_ext)
open RibbonSkein.OtherBridge
open GraphsIn (IsFramingHomotopic continuousOn_range)

section Field

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **A vector field along the cores** of a drawn ribbon graph, with given values. -/
theorem exists_field [T2Space M] (P : InManifold.Drawing C o)
    {f : Fin P.diagram.graph.ribbons → ℝ → ℝ × ℝ × ℝ} (hf : ∀ r, Continuous (f r))
    (hper : ∀ r, P.diagram.graph.annular r = true → Periodic (f r) 1) :
    ∃ n : ∀ x : M, TangentSpace I x,
      ContinuousOn (fun x => (⟨x, n x⟩ : TangentBundle I M)) (Sigma.fst '' P.graph.strands) ∧
        ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, n (P.chart (P.diagram.strand r s)) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s) (f r s) := by
  classical
  have hmem : ∀ (r : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      P.diagram.strand r s ∈ P.nhd := fun r s hs =>
    P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
  let σ : Fin P.diagram.graph.ribbons × Icc (0 : ℝ) 1 → M := fun p =>
    P.chart (P.diagram.strand p.1 p.2)
  let μ : Fin P.diagram.graph.ribbons × Icc (0 : ℝ) 1 → E := fun p =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand p.1 p.2) (f p.1 p.2)
  have hσ : Continuous σ := by
    refine continuous_prod_of_discrete_left.2 fun r => ?_
    exact P.continuousOn_chart.comp_continuous
      ((P.diagram.strand_contDiff r).continuous.comp continuous_subtype_val) fun s => hmem r s s.2
  have hν : Continuous fun p => (⟨σ p, μ p⟩ : TangentBundle I M) := by
    refine continuous_prod_of_discrete_left.2 fun r => ?_
    have h1 := P.contMDiffOn_chart.continuousOn_tangentMapWithin (by simp)
      P.isOpen_nhd.uniqueMDiffOn
    have h2 : Continuous fun s : Icc (0 : ℝ) 1 => (⟨P.diagram.strand r s, f r s⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).symm.continuous.comp
        (((P.diagram.strand_contDiff r).continuous.comp continuous_subtype_val).prodMk
          ((hf r).comp continuous_subtype_val))
    refine (h1.comp_continuous h2 fun s => hmem r s s.2).congr fun s => ?_
    exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] E =>
      (⟨P.chart (P.diagram.strand r s), L (f r s)⟩ : TangentBundle I M))
      (mfderivWithin_of_isOpen P.isOpen_nhd (hmem r s s.2))
  have hfib : ∀ p q, σ p = σ q → μ p = μ q := by
    rintro ⟨r, s⟩ ⟨r', s'⟩ h
    have hp := P.injOn_chart (hmem r s s.2) (hmem r' s' s'.2) h
    obtain ⟨rfl, hs⟩ := P.diagram.strand_injective r r' s s' s.2 s'.2 hp
    have hfs : f r s = f r s' := by
      rcases hs with hs | ⟨hr, hs⟩
      exacts [congrArg (f r) hs, periodic_eq_of_abs_sub (hper r hr) hs]
    simp only [μ]
    rw [hp, hfs]
  let n : M → E := fun x => if h : ∃ p, σ p = x then μ h.choose else 0
  have hn : ∀ p, n (σ p) = μ p := fun p => by
    have h : ∃ q, σ q = σ p := ⟨p, rfl⟩
    simp only [n, dif_pos h]
    exact hfib _ _ h.choose_spec
  refine ⟨n, (continuousOn_range hσ (g := fun x => (⟨x, n x⟩ : TangentBundle I M)) ?_).mono ?_,
    fun r s hs => hn (r, ⟨s, hs⟩)⟩
  · refine hν.congr fun p => ?_
    simp only [Function.comp, hn]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := P.mem_strands_graph_iff.1 hz
    exact ⟨(r, ⟨s, hs⟩), rfl⟩

end Field

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
  {A A' : InManifold V o}

/-- **The cores of a picture** are the curves of the graph. -/
theorem cores_eq_of_isPictureOf (hA : IsPictureOf S A) :
    cores A = {c | ∃ e, ∃ t ∈ S.1.domain e, ∃ r > (0 : ℝ),
      c = ⟨S.1.curve e t, r • S.1.velocity e t, S.1.strandColour e⟩} := by
  ext ⟨x, τ, X⟩
  constructor
  · rintro ⟨ν, hν⟩
    obtain ⟨e, t, ht, r, hr, hx, hτ, hX, -⟩ := hA.exists_strand _ hν
    obtain rfl : x = S.1.curve e t := hx
    obtain rfl : τ = r • S.1.velocity e t := hτ
    obtain rfl : X = S.1.strandColour e := hX
    exact ⟨e, t, ht, r, hr, rfl⟩
  · rintro ⟨e, t, ht, r, hr, h⟩
    rw [h]
    exact hA.strand_mem e t ht r hr

/-- **Two pictures of one graph** differ by a homotopy of the framing. -/
theorem isFramingHomotopic_of_isPictureOf [T2Space M] (hφ : IsUprightIn φ S)
    (hA : IsPictureOf S A) (hA' : IsPictureOf S A') : IsFramingHomotopic A A' := by
  obtain ⟨L, rfl⟩ := exists_lift_graph_eq hφ hA
  obtain ⟨L', rfl⟩ := exists_lift_graph_eq hφ hA'
  have hper : ∀ K : Lift φ S, ∀ r, (L.drawing hφ).diagram.graph.annular r = true →
      Periodic (K.framing ((ribbonIndex S).symm r)) 1 := fun K r hr =>
    ((K.diagram hφ).annular_periodic r hr).2
  obtain ⟨n, hn, hnL⟩ := exists_field (L.drawing hφ)
    (f := fun r => L.framing ((ribbonIndex S).symm r)) (fun r => (L.framing_contDiff _).continuous)
    (hper L)
  obtain ⟨n', hn', hnL'⟩ := exists_field (L.drawing hφ)
    (f := fun r => L'.framing ((ribbonIndex S).symm r))
    (fun r => (L'.framing_contDiff _).continuous) (hper L')
  -- the mixture of the two fields frames the mixture of the two pictures
  have key : ∀ (K : Lift φ S) (m : ∀ x : M, TangentSpace (𝓡 3) x),
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (m (φ.chart (L.strand ((ribbonIndex S).symm r) s)) :
        EuclideanSpace ℝ (Fin 3)) = φ.push (L.strand ((ribbonIndex S).symm r) s)
          (K.framing ((ribbonIndex S).symm r) s)) → IsFramedBy (K.drawing hφ).graph m := by
    rintro K m hm ⟨x, τ, X⟩ ⟨ν, hν⟩
    obtain ⟨r, s, hs, a, ha, b, hb, c, hz⟩ := (K.drawing hφ).mem_strands_graph_iff.1 hν
    have hs' := Icc_subset_domain ((ribbonIndex S).symm r) hs
    have hx : x = φ.chart (K.strand ((ribbonIndex S).symm r) s) := congrArg Sigma.fst hz
    refine (K.drawing hφ).mem_strands_graph_iff.2 ⟨r, s, hs, a, ha, 1, one_pos, 0,
      sigma_tangent_ext hx (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · exact congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V =>
        (z.2.1 : EuclideanSpace ℝ (Fin 3))) hz
    · subst hx
      rw [one_smul, zero_smul, add_zero]
      have hKL : K.strand ((ribbonIndex S).symm r) s = L.strand ((ribbonIndex S).symm r) s :=
        (K.strand_eq _ s hs').trans (L.strand_eq _ s hs').symm
      have h := hm r s hs
      rw [← hKL] at h
      exact h
    · exact congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V =>
        z.2.2.2) hz
  have hcores : ∀ K : Lift φ S, (K.drawing hφ).graph.coupons = (L.drawing hφ).graph.coupons ∧
      cores (K.drawing hφ).graph = cores (L.drawing hφ).graph := fun K =>
    ⟨(K.isPictureOf hφ).coupons_eq.trans (L.isPictureOf hφ).coupons_eq.symm,
      (cores_eq_of_isPictureOf (K.isPictureOf hφ)).trans
        (cores_eq_of_isPictureOf (L.isPictureOf hφ)).symm⟩
  refine isFramingHomotopic_iff.2 ⟨(hcores L').1, (hcores L').2,
    fun t x => (1 - t) • n x + t • n' x, ?_, ?_, ?_, fun t ht =>
      ⟨((L.mix L' ht).drawing hφ).graph, (hcores _).1, (hcores _).2, key _ _ fun r s hs => ?_⟩⟩
  · exact Manifold.continuousOn_tangent_smul_add_smul (p := fun p : ℝ × M => p.2)
      (hn.comp continuous_snd.continuousOn fun p hp => hp.2)
      (hn'.comp continuous_snd.continuousOn fun p hp => hp.2) (by fun_prop) (by fun_prop)
  · simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact key L n hnL
  · simp only [sub_self, one_smul, zero_smul, zero_add]
    exact key L' n' hnL'
  · refine (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 3) => (1 - t) • v + t • w) (hnL r s hs)
      (hnL' r s hs)).trans ?_
    exact ((congrArg₂ (· + ·) ((φ.push _).map_smul _ _) ((φ.push _).map_smul _ _)).symm.trans
      ((φ.push _).map_add _ _).symm)

end Published2.Links.RibbonGraph

end
