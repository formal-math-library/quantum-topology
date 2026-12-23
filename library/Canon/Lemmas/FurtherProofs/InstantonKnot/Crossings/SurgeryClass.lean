/-
Classes of maps to the circle on a manifold obtained by surgery on a knot.
-/
import Canon.Lemmas.Clasper.DualSurgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass

/-!
# Classes of maps to the circle after surgery

Two maps of a 3-manifold to the circle have one class if they have one class off a solid torus about
a knot and the manifold is obtained by gluing the solid torus in anew.

## Main results

* `FurtherProofs.InstantonKnot.SameClassOn.union_range`: classes extend over a piece.
* `FurtherProofs.InstantonKnot.sameClassOn_univ_of_isFramedSurgery`: the surgered manifold.
-/

open scoped Manifold ContDiff Topology
open Set Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Classes extend over a piece.**  The piece is covered by a simply connected space, in which the
part over the set where the classes agree is connected. -/
theorem SameClassOn.union_range {E Z : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] [TopologicalSpace Z] {A : Set Z} {θ η : Z → ℂ}
    (h : SameClassOn A θ η) (hA : IsOpen A) (hθ : Continuous θ) (hθ1 : ∀ z, ‖θ z‖ = 1)
    (hη : Continuous η) (hη1 : ∀ z, ‖η z‖ = 1) {π : E → Z} (hπ : Continuous π) (hπo : IsOpenMap π)
    (hc : IsConnected (π ⁻¹' A))
    (hD : ∀ p q, π p = π q → ∃ D : E → E, Continuous D ∧ (∀ r, π (D r) = π r) ∧ D p = q) :
    SameClassOn (A ∪ range π) θ η := by
  classical
  obtain ⟨a, ha, e⟩ := h
  obtain ⟨p₀, hp₀⟩ := hc.nonempty
  have h0 (z : Z) : θ z ≠ 0 := norm_ne_zero_iff.1 (by rw [hθ1]; exact one_ne_zero)
  let X : C(Z, Circle) := ⟨fun z => ⟨η z / θ z, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, hθ1, hη1, div_one])⟩, (hη.div₀ hθ h0).subtype_mk _⟩
  have hX {z : Z} {t : ℝ} : X z = Circle.exp t ↔ η z = θ z * Complex.exp (t * Complex.I) := by
    rw [← Circle.coe_inj, Circle.coe_exp, mul_comm (θ z)]
    exact div_eq_iff (h0 z)
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (X.comp ⟨π, hπ⟩) p₀ (a (π p₀)) (hX.2 (e _ hp₀)).symm
  have hLX (p : E) : Circle.exp (L p) = X (π p) := congrFun hL p
  have hLA : EqOn L (a ∘ π) (π ⁻¹' A) := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn
    hc.isPreconnected L.continuous.continuousOn (ha.comp hπ.continuousOn fun p hp => hp)
    (fun p hp => (hLX p).trans (hX.2 (e _ hp))) hp₀ hL0
  have hLf : Function.FactorsThrough L π := fun p q hpq => by
    obtain ⟨D, hDc, hDπ, rfl⟩ := hD p q hpq
    have h1 : (fun q => L (D q)) = L := Circle.isCoveringMap_exp.eq_of_comp_eq
      (L.continuous.comp hDc) L.continuous (funext fun q => by
        show Circle.exp (L (D q)) = Circle.exp (L q)
        rw [hLX, hLX, hDπ]) p₀ (by
          rw [hLA hp₀, hLA (by rw [mem_preimage, hDπ]; exact hp₀)]
          exact congrArg a (hDπ p₀))
    exact (congrFun h1 p).symm
  let c : Z → ℝ := fun z => if z ∈ A then a z else Function.extend π L 0 z
  have hcA (z : Z) (hz : z ∈ A) : c z = a z := if_pos hz
  have hcπ (p : E) : c (π p) = L p := by
    by_cases hp : π p ∈ A
    · exact (hcA _ hp).trans (hLA hp).symm
    · exact (if_neg hp).trans (hLf.extend_apply 0 p)
  refine ⟨c, ?_, ?_⟩
  · rintro z (hz | ⟨p, rfl⟩) <;> refine ContinuousAt.continuousWithinAt ?_
    · exact (ha.continuousAt (hA.mem_nhds hz)).congr
        (Filter.eventually_of_mem (hA.mem_nhds hz) fun z hz => (hcA z hz).symm)
    · refine Filter.Tendsto.mono_left (Filter.tendsto_map'_iff.2 ?_) (hπo.nhds_le p)
      rw [hcπ]
      exact (L.continuous.tendsto p).congr fun p => (hcπ p).symm
  · rintro z (hz | ⟨p, rfl⟩)
    · rw [hcA z hz, e z hz]
    · exact hX.1 (by rw [hcπ, hLX])

/-- Classes on the image of an open set under an open injective map. -/
theorem SameClassOn.image {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {s : Set Y}
    {f : Y → Z} {θ η : Z → ℂ} (h : SameClassOn s (θ ∘ f) (η ∘ f)) (hf : InjOn f s) (hs : IsOpen s)
    (ho : ∀ U ⊆ s, IsOpen U → IsOpen (f '' U)) : SameClassOn (f '' s) θ η := by
  obtain ⟨a, ha, e⟩ := h
  have hi : Function.Injective fun y : s => f y := fun y y' h => Subtype.ext (hf y.2 y'.2 h)
  have hc (y : s) : Function.extend (fun y : s => f y) (fun y => a y) 0 (f y) = a y :=
    hi.extend_apply _ _ y
  refine ⟨Function.extend (fun y : s => f y) (fun y => a y) 0, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hle : 𝓝 (f y) ≤ (𝓝 y).map f := fun V hV => by
      refine Filter.mem_of_superset ((ho (s ∩ interior (f ⁻¹' V)) inter_subset_left
        (hs.inter isOpen_interior)).mem_nhds ⟨y, ⟨hy, mem_interior_iff_mem_nhds.2 hV⟩, rfl⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (interior_subset hz.2 : z ∈ f ⁻¹' V)
    refine ContinuousAt.continuousWithinAt ((Filter.tendsto_map'_iff.2 ?_).mono_left hle)
    rw [hc ⟨y, hy⟩]
    exact (ha.continuousAt (hs.mem_nhds hy)).tendsto.congr'
      (Filter.eventually_of_mem (hs.mem_nhds hy) fun z hz => (hc ⟨z, hz⟩).symm)
  · rintro _ ⟨y, hy, rfl⟩
    rw [hc ⟨y, hy⟩]
    exact e y hy

variable {Y Z : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {o : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **Two maps of the surgered manifold to the circle have one class** if they have one class off
the solid torus. -/
theorem sameClassOn_univ_of_isFramedSurgery {K : Link (𝓡 3) Y 1} (T : Tube K) {f : Y → Z}
    {ν : ℝ × ℂ → Z} (h : Clasper.IsFramedSurgery o (fun _ : Unit => T 0) oZ f fun _ => ν)
    {θ θ' : Z → ℂ} (hθ : Continuous θ) (hθ1 : ∀ z, ‖θ z‖ = 1) (hθ' : Continuous θ')
    (hθ'1 : ∀ z, ‖θ' z‖ = 1) (hs : SameClassOn (solidTorus (T 0))ᶜ (θ ∘ f) (θ' ∘ f)) :
    SameClassOn univ θ θ' := by
  have hcore (p : ℝ × ℂ) :
      T 0 p ∈ (Clasper.GraphClasper.tubeCores fun _ : Unit => T 0)ᶜ ↔ p.2 ≠ 0 := by
    refine not_congr ⟨fun hp => ?_, fun hp => mem_iUnion.2 ⟨(), p.1, by rw [← hp]⟩⟩
    obtain ⟨_, t, ht⟩ := mem_iUnion.1 hp
    exact (T.injective ht).2.1.symm
  have htorus (p : ℝ × ℂ) : T 0 p ∈ (solidTorus (T 0))ᶜ ↔ 1 < ‖p.2‖ := by
    rw [← not_le]
    refine not_congr ⟨fun ⟨q, hq, e⟩ => ?_, fun hp => ⟨p, by simpa using hp, rfl⟩⟩
    rw [← (T.injective e).2.1]
    simpa using hq
  have hsub : (solidTorus (T 0))ᶜ ⊆ (Clasper.GraphClasper.tubeCores fun _ : Unit => T 0)ᶜ := by
    refine compl_subset_compl.2 fun y hy => ?_
    obtain ⟨_, t, rfl⟩ := mem_iUnion.1 hy
    exact ⟨(t, 0), by simp, rfl⟩
  have hS : IsOpen (solidTorus (T 0))ᶜ := by
    have h1 : solidTorus (T 0) = T.closedTube :=
      Subset.antisymm (subset_iUnion (fun i => T i '' (univ ×ˢ Metric.closedBall 0 1)) 0)
        (iUnion_subset fun i => by rw [Subsingleton.elim i 0]; rfl)
    exact h1 ▸ T.isCompact_closedTube.isClosed.isOpen_compl
  have hinj := h.2.2.1
  have h1 := hs.image (hinj.mono hsub) hS fun U hU ho => h.isOpen_image ho (hU.trans hsub)
  -- the solid torus less its core
  have hE (p : ℝ × ℂ) : T 0 (p.1, Complex.exp p.2) ∈
      (Clasper.GraphClasper.tubeCores fun _ : Unit => T 0)ᶜ := (hcore _).2 (Complex.exp_ne_zero _)
  have h2 := h1.union_range (h.isOpen_image hS hsub) hθ hθ1 hθ' hθ'1
    (π := fun p : ℝ × ℂ => f (T 0 (p.1, Complex.exp p.2)))
    (h.2.1.continuousOn.comp_continuous ((T.continuous 0).comp (by fun_prop)) hE)
    (fun U hU => by
      have h2 := h.isOpen_image (T.isOpenMap 0 _
        ((IsOpenMap.id.prodMap Complex.isOpenMap_exp) U hU)) (by
          rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
          exact hE p)
      rwa [← image_comp, ← image_comp] at h2)
    (by
      have h2 : (fun p : ℝ × ℂ => f (T 0 (p.1, Complex.exp p.2))) ⁻¹'
          (f '' (solidTorus (T 0))ᶜ) = univ ×ˢ {z | 0 < z.re} := Set.ext fun p => by
        rw [mem_preimage, hinj.mem_image_iff hsub (hE p), htorus, Complex.norm_exp]
        simp
      exact h2 ▸ isConnected_univ.prod ((convex_halfSpace_re_gt 0).isConnected ⟨1, by simp⟩))
    fun p q e => by
      obtain ⟨-, e1, k, e2⟩ := T.injective (hinj (hE p) (hE q) e)
      refine ⟨fun r => (r.1 + (q.1 - p.1), r.2 + (q.2 - p.2)), by fun_prop, fun r => ?_, by simp⟩
      have e3 : q.1 - p.1 = ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linarith
      show f (T 0 (r.1 + (q.1 - p.1), Complex.exp (r.2 + (q.2 - p.2)))) = _
      rw [e3, T.apply_add_int_mul, Complex.exp_add, Complex.exp_sub, e1,
        div_self (Complex.exp_ne_zero _), mul_one]
  have hA : f '' (solidTorus (T 0))ᶜ ∪ range (fun p : ℝ × ℂ => f (T 0 (p.1, Complex.exp p.2))) =
      (Clasper.GraphClasper.tubeCores fun _ : Unit => ν)ᶜ := by
    rw [← h.image_compl_tubeCores_eq]
    refine Subset.antisymm (union_subset (image_mono hsub) ?_) ?_
    · rintro _ ⟨p, rfl⟩
      exact mem_image_of_mem f (hE p)
    · rintro _ ⟨y, hy, rfl⟩
      by_cases hyT : y ∈ solidTorus (T 0)
      · obtain ⟨p, -, rfl⟩ := hyT
        exact .inr ⟨(p.1, Complex.log p.2), by simp only [Complex.exp_log ((hcore p).1 hy)]⟩
      · exact .inl ⟨y, hyT, rfl⟩
  -- the new solid torus
  let B := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  have hB (w : ℂ) : B w ∈ Metric.ball (0 : ℂ) 1 := B.map_source (mem_univ w)
  have hBc : Continuous B := continuousOn_univ.1 B.continuousOn
  have hB0 : B 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
  have hν (p q : ℝ × ℂ) : ν (p.1, B p.2) = ν (q.1, B q.2) ↔
      p.2 = q.2 ∧ Complex.exp (p.1 * Complex.I) = Complex.exp (q.1 * Complex.I) := by
    rw [h.2.2.2.2.2.2.1 () () _ ⟨mem_univ _, hB p.2⟩ _ ⟨mem_univ _, hB q.2⟩]
    simp [B.injOn.eq_iff (mem_univ p.2) (mem_univ q.2)]
  have hν0 (p : ℝ × ℂ) : ν (p.1, B p.2) ∈ (Clasper.GraphClasper.tubeCores fun _ : Unit => ν)ᶜ ↔
      p.2 ≠ 0 := by
    refine not_congr ⟨fun hp => ?_, fun hp => mem_iUnion.2 ⟨(), p.1, by rw [hp, hB0]⟩⟩
    obtain ⟨_, t, ht⟩ := mem_iUnion.1 hp
    exact ((hν (t, 0) p).1 (by rw [hB0]; exact ht)).1.symm
  have hAo : IsOpen (Clasper.GraphClasper.tubeCores fun _ : Unit => ν)ᶜ :=
    h.image_compl_tubeCores_eq ▸ h.isOpen_image h.1.isCompact_tubeCores.isClosed.isOpen_compl .rfl
  refine ((hA ▸ h2).union_range hAo hθ hθ1 hθ' hθ'1 (π := fun p : ℝ × ℂ => ν (p.1, B p.2))
    ((h.2.2.2.2.1 ()).continuousOn.comp_continuous (continuous_fst.prodMk (hBc.comp continuous_snd))
      fun p => ⟨mem_univ _, hB p.2⟩) (fun U hU => ?_) ?_ fun p q e => ?_).mono
        fun z _ => or_iff_not_imp_left.2 fun hz => ?_
  · have h3 := h.isOpen_image_newTube ()
      (((OpenPartialHomeomorph.refl ℝ).prod B).isOpen_image_of_subset_source hU fun p _ =>
        ⟨mem_univ _, mem_univ _⟩) (by
      rintro _ ⟨p, -, rfl⟩
      exact ⟨mem_univ _, hB p.2⟩)
    rwa [← image_comp] at h3
  · have h3 : (fun p : ℝ × ℂ => ν (p.1, B p.2)) ⁻¹'
        (Clasper.GraphClasper.tubeCores fun _ : Unit => ν)ᶜ = univ ×ˢ {0}ᶜ := by
      ext p
      rw [mem_preimage, hν0]
      simp
    exact h3 ▸ isConnected_univ.prod (isConnected_compl_singleton_of_one_lt_rank (by simp) 0)
  · obtain ⟨e1, e2⟩ := (hν p q).1 e
    refine ⟨fun r => (r.1 + (q.1 - p.1), r.2), by fun_prop, fun r => (hν _ _).2 ⟨rfl, ?_⟩,
      Prod.ext (by simp) e1⟩
    push_cast
    rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, e2, div_self (Complex.exp_ne_zero _),
      mul_one]
  · obtain ⟨_, t, rfl⟩ := mem_iUnion.1 (not_not.1 hz)
    exact ⟨(t, 0), by simp [hB0]⟩

end FurtherProofs.InstantonKnot
