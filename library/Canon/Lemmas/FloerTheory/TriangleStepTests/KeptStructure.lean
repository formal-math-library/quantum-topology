/-
The triangles of a change of circles join generators with one structure.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerTheory.TriangleEdges.StepTriple
import Canon.Lemmas.FloerTheory.TriangleStepTests.StepCircles
import Canon.Lemmas.FloerAnalysis.HS.EdgeGluing
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.FloerAnalysis.SpinClass.TriangleGeneratorClass
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.LoopMeasures
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.TorsionTurns

/-!
# The structures along the triangles of a step

A triangle of the triple of a change of circles that has a torsion generator of the two equivalent
families in its corner joins generators with one `Spin^c` structure, because the turns of lifts pass
from the one family to the other there.  So the triangle maps for the single structures are the
parts of one map of the whole groups.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, §8.

## Main results

* `FloerTheory.TriangleStepTests.eq_of_triangle_upper`: for a change of the upper circles.
* `FloerTheory.TriangleStepTests.eq_of_triangle_lower`: for a change of the lower circles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric HeegaardFloer HeegaardFloer.IsGeneratorSpinClass FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.SpinClass FurtherProofs.FloerNaturality

noncomputable section

namespace FloerTheory.TriangleStepTests

section Bands

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- Disjoint smoothly embedded circles are the cores of positive bands in any open set. -/
theorem exists_isBandFamily [SigmaCompactSpace S] {c : Fin d → Circle → S}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hd : Pairwise fun k l => Disjoint (range (c k)) (range (c l))) {U : Set S} (hU : IsOpen U)
    (hcU : ∀ k, range (c k) ⊆ U) :
    ∃ G, Sutured.CountedSpinc.IsBandFamily' c G ∧ ∀ k (p : ℝ × ℝ), |p.2| < 1 → G k p ∈ U := by
  have hf := Diag.isCurveFamily_of_isSmoothEmbedding hc hd
  obtain ⟨G, h₁, h₂, h₃, h₄, h₅⟩ := Sutured.CountedSpinc.exists_positive_bands hf
    (fun k => (hc k).contMDiff) (fun k s => by
      rw [RegionIndex.curveVelocity_comp_exp (hf.contMDiff k)]
      exact hf.velocity_ne_zero k _) hU hcU
  exact ⟨G, ⟨h₁, h₂, h₃, h₅⟩, h₄⟩

end Bands

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {H₁ H₂ : Set M}

/-- The numberings do not matter: the same sets of circles and of points give the same class. -/
theorem isGeneratorSpinClass_of_range_eq {g g' : ℕ} {α β : Fin g → Circle → M}
    {α' β' : Fin g' → Circle → M} {z : M} {x : Fin g → M} {x' : Fin g' → M}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (σ τ π : Fin g' ≃ Fin g)
    (hα : ∀ i, range (α' i) = range (α (σ i))) (hβ : ∀ j, range (β' j) = range (β (τ j)))
    (hx : ∀ k, x' k = x (π k)) (h : IsGeneratorSpinClass H₁ H₂ α β z x s) :
    IsGeneratorSpinClass H₁ H₂ α' β' z x' s := by
  have := Manifold.metrizableSpace (𝓡 3) M
  exact SmoothEulerStructure.conj_conj_of_boundaryless s ▸ (h.conjugate (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) fun _ => rfl).conjugate σ τ π hα hβ
    hx

variable {N : ℕ} {T : MultiDiagram N} {i j l : Fin N} {ι : T.Surface → M}

/-- A triangle through a torsion corner keeps the structure. -/
theorem isGeneratorSpinClass_of_torsion
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = H₁ ∩ H₂)
    (hk : T.k = 1) (m : Fin T.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hspan : windingSpan (range (range ∘ T.curve j)) = windingSpan (range (range ∘ T.curve l)))
    {y : T.Generator j l}
    (hy : IsTorsionGenerator (range ∘ T.curve j) (range ∘ T.curve l) (T.w m) y)
    {p q : Fin T.d → T.Surface}
    (hT : Nonempty (TriangleClass (torus (range ∘ T.curve i)) (torus (range ∘ T.curve j))
      (torus (range ∘ T.curve l)) (SymmetricProductSpace.mk p) y (SymmetricProductSpace.mk q)))
    {s t : Manifold.VectorFieldClass (𝓡 3) M}
    (hp : IsGeneratorSpinClass H₁ H₂ (fun n => ι ∘ T.curve i n) (fun n => ι ∘ T.curve j n)
      (ι (T.w m)) (ι ∘ p) s)
    (hq : IsGeneratorSpinClass H₁ H₂ (fun n => ι ∘ T.curve i n) (fun n => ι ∘ T.curve l n)
      (ι (T.w m)) (ι ∘ q) t) :
    IsGeneratorSpinClass H₁ H₂ (fun n => ι ∘ T.curve i n) (fun n => ι ∘ T.curve l n)
      (ι (T.w m)) (ι ∘ q) s := by
  have hfam := T.isCurveFamily_curve
  have hsm : ∀ n k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => T.curve n k (Circle.exp θ) :=
    fun n k => (T.curve_isSmoothEmbedding n k).contMDiff.comp contMDiff_circleExp
  have hw : ∀ n k, T.w m ∉ range (T.curve n k) := T.notMem_circle (T.w_notMem_familySet m)
  have hS : _root_.Surface.IsOfType T.Surface T.d 0 0 := by
    have h := T.isOfType
    rwa [show T.genus = T.d by have := T.d_add_one; omega] at h
  -- the numbering of the corner
  obtain ⟨⟨_, ⟨y₀, hy₀, rfl⟩, y₁, hy₁, e₁⟩, rfl⟩ : ∃ y', y' = y := ⟨y, rfl⟩
  obtain ⟨κ, hκ⟩ := (SymmetricProductSpace.mk_eq_mk_iff y₁ y₀).1 e₁
  have hy₂ : ∀ k, y₀ k ∈ range (T.curve l (κ k)) := fun k => hκ ▸ hy₁ (κ k)
  -- bands off a disc about the basepoint
  set z := T.w m
  have hcl : ∀ n, IsClosed (⋃ k, range (T.curve n k)) := fun n => isClosed_iUnion_of_finite
    fun k => (isCompact_range ((hfam n).continuous k)).isClosed
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    ((chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ z))
    (((chartAt ℂ z).continuousAt_symm (mem_chart_target ℂ z)).preimage_mem_nhds (by
      rw [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
      exact ((hcl j).union (hcl l)).isOpen_compl.mem_nhds fun h =>
        h.elim (fun h => (mem_iUnion.1 h).elim (hw j)) fun h => (mem_iUnion.1 h).elim (hw l))))
  set Dz : Set T.Surface := (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r
  have hDz : IsClosed Dz := ((isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ z).continuousOn_symm.mono fun u hu => (hrt hu).1)).isClosed
  have hDo : ∀ u ∈ Dz, u ∉ (⋃ k, range (T.curve j k)) ∪ ⋃ k, range (T.curve l k) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hrt hu).2
  obtain ⟨Γ, hΓ, hΓU⟩ := exists_isBandFamily (T.curve_isSmoothEmbedding j) (T.curve_disjoint j)
    hDz.isOpen_compl fun k u hu h => hDo u h (Or.inl (mem_iUnion.2 ⟨k, hu⟩))
  obtain ⟨Γ', hΓ', hΓU'⟩ := exists_isBandFamily (T.curve_isSmoothEmbedding l) (T.curve_disjoint l)
    hDz.isOpen_compl fun k u hu h => hDo u h (Or.inr (mem_iUnion.2 ⟨k, hu⟩))
  have hcross := fun {n n'} (h : n ≠ n') => (T.transverse n n' h : CurveFamily.Crosses _ _)
  have hemb' : ∀ n k, Topology.IsEmbedding (T.curve n k) := fun n k =>
    (T.curve_isSmoothEmbedding n k).isEmbedding
  have hcarry := carriesTurns_of_balanced (κ := κ) hι (hfam j) (hfam l) (hcross hjl) (hsm j) (hsm l)
    hΓ hΓ' hy₀ hy₂ hr (fun u hu => (hrt hu).1) (fun k u hu => ⟨hΓU k u hu, hΓU' k u hu⟩)
    (fun k => exists_hasBalancedDomain_first hS T.d_pos (hfam j) (hfam l) (hcross hjl) (hsm j)
      (hsm l) (hw j) (hw l) hy (hemb' j) (hemb' l) hspan _)
    fun k => exists_hasBalancedDomain_second hS T.d_pos (hfam j) (hfam l) (hcross hjl) (hsm j)
      (hsm l) (hw j) (hw l) hy (hemb' j) (hemb' l) hspan _
  -- the second and third family numbered by the corner
  set P : Set T.Surface := ((chartAt ℂ z).symm '' ball (chartAt ℂ z z) r)ᶜ
  have hPc : IsCompact P := ((chartAt ℂ z).symm.isOpen_image_of_subset_source isOpen_ball
    fun u hu => (hrt (ball_subset_closedBall hu)).1).isClosed_compl.isCompact
  have hsubP : ∀ {G : ℝ × ℝ → T.Surface}, (∀ u : ℝ × ℝ, |u.2| < 1 → G u ∈ Dzᶜ) →
      ∀ u : ℝ × ℝ, |u.2| ≤ 1 / 2 → G u ∈ P := fun h u hu h' =>
    h u (hu.trans_lt (by norm_num)) (image_mono ball_subset_closedBall h')
  have hfκ : CurveFamily.IsCurveFamily (T.curve l ∘ κ) :=
    ⟨fun k => (hfam l).injective _, fun k k' h => (hfam l).disjoint (κ.injective.ne h),
      fun k => (hfam l).contMDiff _, fun k => (hfam l).velocity_ne_zero _⟩
  have hgraph : ∀ {c : Fin T.d → Circle → T.Surface} {G : Fin T.d → ℝ × ℝ → T.Surface},
      CurveFamily.IsCurveFamily c → (∀ k, IsBand (G k)) →
      (∀ k u, G k (u, 0) = c k (Circle.exp u)) → GraphCoordinates G (fun _ _ => 0) c :=
    fun hc hG h0 => ⟨hG, hc, fun _ => differentiable_const _, fun _ _ => rfl,
      fun _ _ => by norm_num, fun k u => (h0 k u).symm⟩
  obtain ⟨w, hw', -⟩ := isGeneratorSpinClass_of_range_eq (Equiv.refl _) κ (Equiv.refl _)
    (α' := fun n => ι ∘ T.curve i n) (β' := fun n => ι ∘ (T.curve l ∘ κ) n) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hq
  obtain ⟨q', hq', hs⟩ := exists_isGeneratorSpinClass_of_triangle (q₀ := y₀)
    (y := SymmetricProductSpace.mk q) he hH hι hemb hdι hrange (hfam i) (hfam j) hfκ (hcross hij)
    (fun n n' => hcross hil n (κ n')) (hsm i) (fun n n' =>
      (finite_curves_inter (hfam j) (hfam l) (hcross hjl)).subset (inter_subset_inter
        (subset_iUnion (fun n => range (T.curve j n)) n)
        (subset_iUnion (fun n => range (T.curve l n)) (κ n'))))
    (hgraph (hfam j) hΓ.isBand hΓ.core) (fun _ => rfl)
    (hgraph hfκ (fun k => hΓ'.isBand (κ k)) fun k => hΓ'.core (κ k)) (fun _ => rfl)
    hPc (fun h => h ⟨_, mem_ball_self hr, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)⟩)
    (fun k => hsubP (hΓU k)) (fun k => hsubP (hΓU' (κ k))) hcarry (fun k => ⟨hy₀ k, hy₂ k⟩)
    (fun n n' k u h₁ h₂ h₃ => (eq_empty_iff_forall_notMem.1
      (T.no_triple_point i j l hij hjl hil n n' (κ k))) u ⟨⟨h₁, h₂⟩, h₃⟩) (hw i)
    (by rwa [← comp_assoc, torus_comp_perm]) ⟨w, hw'⟩ rfl hp
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q' q).1 hq'
  exact isGeneratorSpinClass_of_range_eq (Equiv.refl _) κ.symm π (fun _ => rfl)
    (fun k => by simp) (fun k => by simp [hπ]) hs

section Steps

variable {X : BasedThreeManifold} {f : Flavour} {s t t' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- Families of disjoint circles with the same sets are matched by a bijection. -/
theorem exists_equiv_of_range_eq {S : Type*} {m n : ℕ} {c : Fin m → Circle → S}
    {c' : Fin n → Circle → S} (hc : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hc' : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)))
    (h : (range fun i => range (c i)) = range (range ∘ c')) :
    ∃ τ : Fin n ≃ Fin m, ∀ j, range (c' j) = range (c (τ j)) := by
  have key : ∀ {k : ℕ} {b : Fin k → Circle → S},
      (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) →
        Injective fun i => range (b i) := fun {k b} hb i j hij => by
    by_contra hne
    exact (range_nonempty (b i)).ne_empty ((hb hne).eq_bot_of_le (le_of_eq hij))
  refine ⟨((Equiv.ofInjective _ (key hc')).trans (Equiv.setCongr h.symm)).trans
    (Equiv.ofInjective _ (key hc)).symm, fun j => ?_⟩
  have := (Equiv.apply_ofInjective_symm (key hc)
    (((Equiv.ofInjective _ (key hc')).trans (Equiv.setCongr h.symm)) j)).symm
  exact this

/-- Circles that are disjoint in the manifold are disjoint on the surface. -/
theorem pairwise_disjoint_of_inclusion {n : ℕ} {c : Fin n → Circle → D.Surface}
    (h : Pairwise fun i j => Disjoint (range (D.inclusion ∘ c i)) (range (D.inclusion ∘ c j))) :
    Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := fun i j hij => by
  have h : Disjoint (range (D.inclusion ∘ c i)) (range (D.inclusion ∘ c j)) := h hij
  rwa [range_comp, range_comp,
    disjoint_image_iff D.isDiagram.complexStructure.isEmbedding.injective] at h

/-- A generator of the second diagram has the structures that its points have on the first surface,
with the circles that are carried to those of the second diagram. -/
theorem mem_spinGenerators_iff_of_carries {e : D.Surface ≃ₜ D'.Surface}
    (hι : D'.inclusion ∘ e = D.inclusion ∧ e D.basepoint = D'.basepoint)
    (hbody : D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody)
    {a b : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (ha : (range fun i => range (e ∘ a i)) = range (range ∘ D'.lower))
    (hb : (range fun i => range (e ∘ b i)) = range (range ∘ D'.upper))
    {p : Fin (D.genus + 1 - 1) → D.Surface} {y : D'.Generator}
    (hy : Carries e (SymmetricProductSpace.mk p) y.1) :
    y ∈ D'.spinGenerators t ↔ IsGeneratorSpinClass D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ a i) (fun i => D.inclusion ∘ b i) (D.inclusion D.basepoint)
      (D.inclusion ∘ p) t := by
  have hinj := D.isDiagram.complexStructure.isEmbedding.injective
  have hp' := D'.isDiagram.isPointed
  have hdis : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
        Pairwise fun i j => Disjoint (range (D.inclusion ∘ c i)) (range (D.inclusion ∘ c j)) :=
    fun {c} h i j hij => by
      show Disjoint (range (D.inclusion ∘ c i)) (range (D.inclusion ∘ c j))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective hinj (h hij)
  obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (hdis had) hp'.lower_disjoint
    (range_inclusion_circles hι.1 ha).symm
  obtain ⟨σ, hσ⟩ := exists_equiv_of_range_eq (hdis hbd) hp'.upper_disjoint
    (range_inclusion_circles hι.1 hb).symm
  obtain ⟨p₀, ρ, h₀, hρ⟩ := hy
  obtain ⟨π₀, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p₀ p).1 h₀
  have hz : D'.inclusion D'.basepoint = D.inclusion D.basepoint := by
    rw [← hι.2, ← hι.1, comp_apply]
  rw [← hbody.1, ← hbody.2, ← hz]
  constructor
  · rintro ⟨p', hp', h⟩
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' _).1 (hp'.trans hρ.symm)
    refine isGeneratorSpinClass_of_range_eq τ.symm σ.symm (π₀.trans (ρ.symm.trans π))
      (fun i => ?_) (fun i => ?_) (fun k => ?_) h
    · simpa using (hτ (τ.symm i)).symm
    · simpa using (hσ (σ.symm i)).symm
    · have := congrFun hπ (ρ.symm (π₀ k))
      simp only [comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply] at this ⊢
      rw [← this, ← hι.1, comp_apply]
  · intro h
    refine ⟨_, hρ, isGeneratorSpinClass_of_range_eq τ σ (ρ.trans π₀.symm) hτ hσ (fun k => ?_) h⟩
    simp [← hι.1]

variable {e : Fin 3 → (x : X.carrier) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- **The triangles of a change of the upper circles** join generators with one structure, when a
torsion generator of the two equivalent families is in the corner. -/
theorem eq_of_triangle_upper (σ : UpperTriangleStep f s D J D' J') {x : D.Generator}
    {q : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third))} {v : D.SymProduct}
    {y : D'.Generator}
    (hq : IsTorsionGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint q)
    (hv : Carries σ.surfaceEquiv v y.1)
    (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (torus (range ∘ σ.third)) x.1 q.1 v)
    (hx : x ∈ D.spinGenerators t) (hy : y ∈ D'.spinGenerators t') : t = t' := by
  have hC := D.isDiagram.complexStructure
  have hld := pairwise_disjoint_of_inclusion D.isDiagram.isPointed.lower_disjoint
  obtain ⟨p, hp, hpt⟩ := hx
  obtain ⟨r, rfl⟩ := SymmetricProductSpace.mk_surjective v
  have hiff := fun t => mem_spinGenerators_iff_of_carries (t := t) σ.inclusion_eq σ.bodies_eq hld
    σ.third_disjoint σ.lower_eq σ.upper_eq hv
  refine eq_of_mem_spinGenerators he D' ((hiff t).2 ?_) hy
  have hq' := (hiff t').1 hy
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with h0 | hd
  · have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => by have := i.isLt; omega⟩
    rwa [Subsingleton.elim r p, Subsingleton.elim σ.third D.upper]
  · exact isGeneratorSpinClass_of_torsion (T := FloerTheory.TriangleEdges.triple σ.toTripleData hd)
      (i := 0) (j := 1) (l := 2) he D.isDiagram.isPointed.isHeegaardSplitting.union_eq_univ
      hC.contMDiff hC.isEmbedding hC.injective_mfderiv hC.range_eq rfl 0 (by decide) (by decide)
      (by decide)
      (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent) (y := q) hq
      (p := p) (q := r) (by rw [hp]; exact ⟨ψ⟩) hpt hq'

/-- **The triangles of a change of the lower circles** join generators with one structure, when a
torsion generator of the two equivalent families is in the corner. -/
theorem eq_of_triangle_lower (σ : LowerTriangleStep f s D J D' J') {x : D.Generator}
    {q : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower))} {v : D.SymProduct}
    {y : D'.Generator}
    (hq : IsTorsionGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint q)
    (hv : Carries σ.surfaceEquiv v y.1)
    (ψ : TriangleClass (torus (range ∘ σ.third)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) q.1 x.1 v)
    (hx : x ∈ D.spinGenerators t) (hy : y ∈ D'.spinGenerators t') : t = t' := by
  have hC := D.isDiagram.complexStructure
  have hud := pairwise_disjoint_of_inclusion D.isDiagram.isPointed.upper_disjoint
  obtain ⟨p, hp, hpt⟩ := hx
  obtain ⟨r, rfl⟩ := SymmetricProductSpace.mk_surjective v
  have hiff := fun t => mem_spinGenerators_iff_of_carries (t := t) σ.inclusion_eq σ.bodies_eq
    σ.third_disjoint hud σ.lower_eq σ.upper_eq hv
  refine eq_of_mem_spinGenerators he D' ((hiff t).2 ?_) hy
  have hq' := (hiff t').1 hy
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with h0 | hd
  · have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => by have := i.isLt; omega⟩
    rwa [Subsingleton.elim r p, Subsingleton.elim σ.third D.lower]
  · have := Manifold.metrizableSpace (𝓡 3) X.carrier
    have hswap : ∀ {α β : Fin (D.genus + 1 - 1) → Circle → X.carrier} {H₁ H₂ : Set X.carrier}
        {z : X.carrier} {w : Fin (D.genus + 1 - 1) → X.carrier}
        {c : Manifold.VectorFieldClass (𝓡 3) X.carrier}, IsGeneratorSpinClass H₁ H₂ α β z w c →
          IsGeneratorSpinClass H₂ H₁ β α z w (SmoothEulerStructure.conj c) := fun h =>
      h.conjugate (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
        fun _ => rfl
    let T := FloerTheory.TriangleEdges.triple σ.toTripleData hd
    let q' : T.Generator 0 2 := ⟨q.1, q.2.2, q.2.1⟩
    have hq₂ : IsTorsionGenerator (range ∘ T.curve 0) (range ∘ T.curve 2) (T.w 0) q' :=
      fun φ μ n hμ hn => hq (Duality.classEquiv φ) μ n
        ((Duality.hasClassMaslovIndex_classEquiv_iff
          (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (T.isCurveFamily_curve 0)
          (T.isCurveFamily_curve 2) (T.transverse 0 2 (by decide)) φ μ).2 hμ)
        ((Duality.hasClassMultiplicity_classEquiv_iff φ n).2 hn)
    obtain ⟨u, -⟩ := Quot.exists_rep ψ
    have h := isGeneratorSpinClass_of_torsion (T := T) (i := 1) (j := 0) (l := 2) he
      ((union_comm _ _).trans D.isDiagram.isPointed.isHeegaardSplitting.union_eq_univ)
      hC.contMDiff hC.isEmbedding hC.injective_mfderiv (hC.range_eq.trans (inter_comm _ _)) rfl 0
      (by decide) (by decide) (by decide)
      (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent) hq₂
      (p := p) (q := r) (by
        rw [hp]
        exact ⟨rotateClass (rotateClass (Quot.mk _ ⟨_, HS.isWhitneyTriangle_comp_conjDisk u.2⟩))⟩)
      (hswap hpt) (hswap hq')
    exact SmoothEulerStructure.conj_conj_of_boundaryless t ▸ hswap h

end Steps

end FloerTheory.TriangleStepTests
