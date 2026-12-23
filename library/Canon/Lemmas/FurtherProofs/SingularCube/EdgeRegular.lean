/-
The equations of the edges of a cube of resolutions are regular.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OtherCoordinates
import Canon.Lemmas.FurtherProofs.SingularCube.PairMember
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyRegular
import Canon.Lemmas.FurtherProofs.SingularSigns.RegularSolutions
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticTerms

/-!
# The equations of the edges

Along an edge of a cube of resolutions there is one piece, which does not move.  The cobordism is
that of the edge, whose data are regular.

## Main result

* `FurtherProofs.SingularCube.PairMember.isRegularTo`: **the edges are regular**.
-/

open Set SingularInstanton TranslationFamily
open scoped Manifold Quaternion Topology
open Metric (sphere)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {v u : P.Crossing → Fin 2} {K₁ K₀ : FloerSlice} {S₁ : VertexSlice X K₁ v}
  {S₀ : VertexSlice X K₀ u} {h : u < v} {f : (P.Crossing → ℝ) → ℝ → Form → ℝ}
  {χ ψ : P.Crossing → ℍ[ℝ] → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit)}
  {Q : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}

private theorem movedTime_zero {N : ℕ} (B : Fin N → Set ℍ[ℝ]) (K : Finset (Fin N)) (t : ℝ)
    (x : ℍ[ℝ]) : movedTime B K 0 t x = t := by
  simp [movedTime]

/-- The surface of pieces which do not move. -/
theorem movedSurface_zero :
    movedSurface (pieceBall X) (differing v u) (pairSurface X h) 0 = pairSurface X h := by
  simp only [movedSurface, movedTime_zero]
  rfl

/-- The slices of pieces which do not move. -/
theorem pairSlices_zero : pairSlices X h 0 = (X.cobordism v u h.le).complement :=
  funext fun t => congrArg (sliceComplement · _ t) movedSurface_zero

/-- The metric of pieces which do not move. -/
theorem pairMetrics_zero : pairMetrics X h 0 = (X.cobordism v u h.le).metric := by
  funext t x
  simp only [movedGram, movedTime_zero]

/-- The model connection of pieces which do not move. -/
theorem movedModel_zero : movedModel X h ψ 0 = (X.cobordism v u h.le).model := by
  have h1 : displacement ψ 0 = fun _ => 0 := funext fun x => by simp [displacement]
  rw [movedModel, h1]
  funext t
  refine Prod.ext ?_ ?_
  · simp [slide]
  · funext k z
    simp [slide, SingularInstanton.frameDeriv]

private theorem lastTime_eq (hvu : (differing v u).card = 1) : lastTime (differing v u) 0 = 0 := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hvu
  rw [hi, lastTime_singleton]
  rfl

/-- One piece does not move. -/
private theorem subsingleton_parameterSpace (hvu : (differing v u).card = 1) :
    Subsingleton (parameterSpace (differing v u)) := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hvu
  refine subsingleton_of_forall_eq 0 fun τ => Subtype.ext (funext fun j => ?_)
  have h1 (j) (hj : j ≠ i) : τ.1 j = 0 := τ.2.1 j (by simp [hi, hj])
  by_cases hj : j = i
  · subst hj
    have h2 := τ.2.2
    rwa [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => h1 k hk] at h2
  · exact h1 j hj

section Perturbation

variable {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)]
  {T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {F' : QuaternionBundle T'} {R : Gram4}

/-- The perturbation of the cobordism of an edge. -/
theorem isPathTermOf_perturbation (h : u < v)
    {Z : F'.Cobordism (fun _ : Fin 1 => S₁.datum) fun _ : Fin 1 => S₀.datum}
    (hC : IsCobordism (X.cobordism v u h.le).complement (X.cobordism v u h.le).metric
      (X.cobordism v u h.le).model R F' fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (q.1, toQuaternion q.2))
    (h₁ : QuaternionBundle.Ends.IsReadAt Z (.inl 0) (X.cobordism v u h.le).complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      (X.ball v).arcLink.complement S₁.matrix S₁.point 0)
    (h₀ : QuaternionBundle.Ends.IsReadAt Z (.inr 0) (X.cobordism v u h.le).complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      (X.ball u).arcLink.complement S₀.matrix S₀.point 1)
    (hf : ∀ t, ∀ B ∈ sliceConnections
      (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) X.model v u 0 t,
        pairTerms X v u f 0 t B = (X.cobordism v u h.le).perturbation t B) {S : Perturbation F'}
    (hS : IsPathTermOf F' (X.cobordism v u h.le).complement R (X.cobordism v u h.le).model
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (pairTerms X v u f 0) S.toFun) :
    IsPathTermOf F' (X.cobordism v u h.le).complement R (X.cobordism v u h.le).model
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (X.cobordism v u h.le).perturbation
      S.toFun := by
  rintro A a ha hA ⟨t, y⟩ hx
  have hN (k : Fin 1 ⊕ Fin 1) : CompactSpace (Cover (𝓡 3)
      (Sum.elim (fun _ : Fin 1 => S₁.datum) (fun _ : Fin 1 => S₀.datum) k).Slice) := by
    rcases k with k | k
    · exact S₁.compactSpace
    · exact S₀.compactSpace
  by_cases hB : (A t).2 ∈ sliceConnections (fun s => (X.ball s).arcLink.complement)
      (fun s => (X.aux s).metric) X.model v u 0 t
  · rw [hS A a ha hA _ hx]
    simp only [InstantonKnot.readValue, hf _ _ hB]
  -- the remaining times are those where the perturbations are switched on
  obtain ⟨hs, hB⟩ := Classical.not_imp.1 hB
  obtain ⟨i, hi⟩ := differing_nonempty h
  have h1 : t = 0 ∨ t = 1 := by
    rcases hs i hi with ht | ht
    · refine .inl (ht.antisymm (not_lt.1 fun ht' => hB ?_))
      rw [sliceVertex_of_le (τ := 0) fun j _ => ht'.le]
      have h2 := (h₁.slice_eq_toForm S₁.isCarriedFrom.isSphere (fun t ht y hy i =>
        ((X.cobordism v u h.le).model_ends.1 _ (by simpa using ht.le) y hy).2 i) ha hA
          (t := t) (by simpa using ht')).1
      rwa [add_zero] at h2
    · have ht : 1 ≤ t := by simpa using ht
      refine .inr (le_antisymm (not_lt.1 fun ht' => hB ?_) ht)
      rw [sliceVertex_of_lt (τ := 0) fun j _ => one_pos.trans ht']
      have h2 := (h₀.slice_eq_toForm S₀.isCarriedFrom.isSphere (fun t ht y hy i =>
        ((X.cobordism v u h.le).model_ends.2 _ (by simpa using ht.le) y hy).2 i) ha hA
          (t := t - 1) (by simpa using ht')).1
      rwa [sub_add_cancel] at h2
  have h2 (B : Form) : (X.cobordism v u h.le).perturbation t B = 0 := by
    have h3 : endCutoff 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h4 : endBump 0 = 0 := by
      rw [endBump, Real.smoothTransition.zero_of_nonpos (by norm_num), zero_mul]
    have h5 (G : Gram) : starTwo G (0 : Form) = 0 := by
      funext k y
      simp [starTwo]
    rcases h1 with rfl | rfl <;> simp [endPerturbation, h3, h4, h5]
  have h3 : S.toFun a (t, y) = 0 := by
    let j (s : ℝ) : ConeManifold D := (s, y)
    have hj : Continuous j := continuous_id.prodMk continuous_const
    have h4 : (𝓝[Ioo 0 1] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      rcases h1 with rfl | rfl <;> simp
    have h5 : ∀ᶠ s in 𝓝[Ioo 0 1] t, ‖S.toFun a (j s)‖ = 0 := by
      have h6 : ∀ᶠ s in 𝓝 t, toQuaternion y ∈ (X.cobordism v u h.le).complement s := by
        have h7 : ‖toQuaternion y‖ = 1 := hC.norm_eq_one (t, y)
        have h8 : Continuous fun s : ℝ => (s, toQuaternion y) := by fun_prop
        simpa [h7] using h8.continuousAt.eventually (hC.isReading.isOpen.mem_nhds (x := (t, _))
          (by simpa [h7] using hx))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h6] with s hs h6
      have h7 : ¬IsStatic (differing v u) 0 s := fun h7 => by
        rcases h7 i hi with h7 | h7
        · exact hs.1.not_ge h7
        · exact hs.2.not_ge (by simpa using h7)
      rw [hS A a ha hA (j s) h6, norm_eq_zero]
      refine PiLp.ext (Fin.cases rfl fun i => ?_)
      simp [InstantonKnot.readValue, j, staticPerturbation, h7]
    exact norm_eq_zero.1 (tendsto_nhds_unique ((((S.isSmooth ha).continuous_norm.comp hj).tendsto
      t).mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (h5.mono fun _ h => h.symm)))
  refine h3.trans (PiLp.ext (Fin.cases rfl fun i => ?_))
  simp [InstantonKnot.readValue, h2]

end Perturbation

namespace PairMember

variable (m : PairMember S₁ S₀ h f χ ψ W Q 0)

/-- The orbifold for pieces which do not move is that of the cobordism. -/
theorem isCobordism_zero : IsCobordism (X.cobordism v u h.le).complement
    (X.cobordism v u h.le).metric (X.cobordism v u h.le).model m.matrix m.bundle
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2) := by
  have h1 := m.isCobordism
  rwa [ZeroMemClass.coe_zero, pairSlices_zero, pairMetrics_zero, movedModel_zero] at h1

/-- The first end of the orbifold of an edge. -/
theorem isReadAt₁_zero (hvu : (differing v u).card = 1) :
    QuaternionBundle.Ends.IsReadAt m.ends (.inl 0) (X.cobordism v u h.le).complement m.matrix
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      (X.ball v).arcLink.complement S₁.matrix S₁.point 0 := by
  have h1 := m.isReadAt₁
  rwa [ZeroMemClass.coe_zero, pairSlices_zero, neg_zero, lastTime_eq hvu, neg_zero] at h1

/-- The second end of the orbifold of an edge. -/
theorem isReadAt₀_zero (hvu : (differing v u).card = 1) :
    QuaternionBundle.Ends.IsReadAt m.ends (.inr 0) (X.cobordism v u h.le).complement m.matrix
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      (X.ball u).arcLink.complement S₀.matrix S₀.point 1 := by
  have h1 := m.isReadAt₀
  rwa [ZeroMemClass.coe_zero, pairSlices_zero, lastTime_eq hvu, zero_add] at h1

include m in
/-- **The edges are regular.** -/
theorem isRegularTo (hvu : (differing v u).card = 1) (hf : ∀ t, ∀ B ∈ sliceConnections
      (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) X.model v u 0 t,
        pairTerms X v u f 0 t B = (X.cobordism v u h.le).perturbation t B) (x) :
    (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1 := by
  let _ := m.measurableSpace
  have := m.borelSpace
  have := S₁.compactSpace
  have := S₀.compactSpace
  have := subsingleton_parameterSpace hvu
  have := (pieceTimes h.le).symm.injective.subsingleton
  have hC := m.isCobordism_zero
  have hk₁ := m.isReadAt₁_zero hvu
  have hk₀ := m.isReadAt₀_zero hvu
  have h₁ := S₁.isCarriedFrom
  have h₀ := S₀.isCarriedFrom
  have hQ := m.isFamilyReading
  have hD := m.isStructureOf
  have hP := hQ.isPathTermOf m.isCobordism
  rw [ZeroMemClass.coe_zero, movedSurface_zero, pairMetrics_zero] at hD
  rw [ZeroMemClass.coe_zero, pairSlices_zero, movedModel_zero] at hP
  -- the family has one parameter
  let e : Unit ≃L[ℝ] Times (changes (embed (raise _ v)) (embed (raise _ u))) :=
    (0 : Unit ≃ₗ[ℝ] Times (changes (embed (raise _ v)) (embed (raise _ u)))).toContinuousLinearEquiv
  have he : e () = pieceTimes h.le 0 := Subsingleton.elim _ _
  obtain ⟨T₁, -, hT₁⟩ := h₁.isSphere.exists_sliceTerm_of_isTame S₁.mem_regular
    (X.cobordism_isTame v u h.le).1
  obtain ⟨T₀, -, hT₀⟩ := h₀.isSphere.exists_sliceTerm_of_isTame S₀.mem_regular
    (X.cobordism_isTame v u h.le).2
  obtain ⟨S, -, hS, -⟩ := m.family.exists_perturbation (e ())
  rw [← he, ← hS] at hP
  replace hP := isPathTermOf_perturbation h hC hk₁ hk₀ hf hP
  rw [hS] at hP
  have h2 (y) := SingularInstanton.CobordismData.isRegularTo (X.cobordism_isRegular v u h.le)
    hD hC h₁.isSphere h₀.isSphere hk₁ hk₀ h₁.isTermOf h₀.isTermOf
    (h₁.isSphere.isTermOf hT₁) (h₀.isSphere.isTermOf hT₀) (Q := m.family.comp e.contDiff)
    ((congrArg m.family.metric he).trans hQ.metric_eq) (m.isCylindrical.comp e.contDiff) hP
    (fun A A' hA hA' z hz => by
      have h3 := hQ.term_congr m.isCobordism hA hA' hz
      rwa [← he] at h3) y 1
  have hx : x = limits (N := fun _ : Unit => K₁) (N' := fun _ : Unit => K₀)
      (fun _ => S₁.classes (S₁.classes.symm (x (.inl ()))))
      fun _ => S₀.classes (S₀.classes.symm (x (.inr ()))) := by
    funext k
    rcases k with k | k
    · exact (S₁.classes.apply_symm_apply _).symm
    · exact (S₀.classes.apply_symm_apply _).symm
  rw [hx]
  exact m.iso.isRegularTo_iff.2 (.of_change e (.refl ℝ Unit)
    ((h2 _).mono fun z hz => (m.field_mem_iff _ _ _).1 hz))

end PairMember

end FurtherProofs.SingularCube
