/-
The numbers of solutions over two four-orbifolds which differ at their conical points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ChangedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CoveredPunctures
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.LateData

/-!
# The numbers of solutions do not depend on the cones

A homeomorphism between two four-orbifolds with conical points may be an isomorphism of orbifolds
outside these points only.  The bundles over both of them fall into classes: those of a class are
isomorphic outside the points.  Without the points the solutions on two bundles of one class have
homotopic numbers.  Each of these numbers is the sum over all bundles of the class over one of the
four-orbifolds, so the numbers of solutions on all bundles are homotopic, too.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.exists_orbitBoundary_eq_of_isCovered`
-/

open scoped Manifold Quaternion Topology
open Set TopologicalSpace Filter

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open OrbifoldSpace QuaternionBundle.Ends

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁]
  [OrbifoldSpace I₁ M₁] [T2Space M₁] [SigmaCompactSpace M₁] [MeasurableSpace M₁] [BorelSpace M₁]
  {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁} {κ ι : Type} [Fintype κ] [Fintype ι]
  {N : κ → ModTwoSlice} {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}
  {N₀ : ModTwoSlice} {ν : ℕ} {j : OpenPartialHomeomorph M₁ M} {C : Set M} {C₁ : Set M₁} {R : ℝ}
  {P : Family F Unit} {P₁ : Family F₁ Unit} {W : F.Ends (fun k => (N k).datum) ε}
  {W₁ : F₁.Ends (fun k => (N k).datum) ε} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ} {O : Opens M} {q₁ : ι → M₁}
  {c₁ : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M₁} {r₁ : ι → ℝ} {O₁ : Opens M₁}
  {β β₁ : Type} [Fintype β] [Fintype β₁] {T₂ : β → MetricFrame I M 4}
  {F₂ : ∀ i, QuaternionBundle (T₂ i)} {hF : ∀ i, (F₂ i).IsRelative F C}
  {T₃ : β₁ → MetricFrame I₁ M₁ 4} {F₃ : ∀ i, QuaternionBundle (T₃ i)}
  {hF₁ : ∀ i, (F₃ i).IsRelative F₁ C₁} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Sums over classes**: if the sums over all classes are boundaries, then so is the whole sum. -/
private theorem exists_orbitBoundary_eq_sum {κ X : Type*} [Fintype κ] {N : κ → ModTwoSlice}
    {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ} [Fintype X]
    (S : Setoid X) {n : X → (∀ k, (N k).datum.Orbit (G k)) → ZMod 2}
    (h : open scoped Classical in
      ∀ x, ∃ f, ∀ s, ∑ y with S y x, n y s = orbitBoundary G ε f s) :
    ∃ f, ∀ s, ∑ x, n x s = orbitBoundary G ε f s := by
  classical
  have := Fintype.ofFinite (Quotient S)
  choose f hf using h
  refine ⟨fun s => ∑ x : Quotient S, f x.out s, fun s => ?_⟩
  rw [orbitBoundary_sum, ← Finset.sum_fiberwise Finset.univ (Quotient.mk S)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hf, Finset.filter_congr fun y _ => Quotient.mk_eq_iff_out (y := x)]

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [Fintype κ] [Fintype ι] in
/-- Each bundle is isomorphic to itself outside the conical points. -/
private theorem IsConical.areIsomorphicBy_refl (h : IsConical F W G N₀ q c r O C ν)
    {T₂ : MetricFrame I M 4} {F₂ : QuaternionBundle T₂} (h₂ : F₂.IsRelative F C) :
    (h₂.ends W h.mem).AreIsomorphicBy (h₂.ends W h.mem) G (.ofSet O O.isOpen) :=
  .refl O.isOpen (R := 0) fun k t y hk => (h.mem_iff _).2 fun l hl => h.notMem l
    (hl ▸ h.mem _ (hk.trans_eq (W.time_map k (p := (t, y)) hk).symm))

/-- The bundles which are isomorphic to a given one outside the conical points. -/
private theorem IsConical.exists_orbitBoundary_eq_aux
    [SimplyConnectedSpace (Cover (𝓡 3) N₀.datum.Slice)] {s₀ : Finset (Move (𝓡 3) N₀.datum.Slice)}
    (hs₀ : IsUniformized (univ : Set (Cover (𝓡 3) N₀.datum.Slice)) s₀)
    (h : IsConical F W G N₀ q c r O C ν) (h₁ : IsConical F₁ W₁ G N₀ q₁ c₁ r₁ O₁ C₁ ν)
    (hν : 1 < ν) (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
    (hG : ∀ k, (N k).datum.IsDetected (G k))
    (hFc : ∀ i l, (F₂ i).IsConeAt N₀.datum (q l) (c l) (r l))
    (hFc₁ : ∀ i l, (F₃ i).IsConeAt N₀.datum (q₁ l) (c₁ l) (r₁ l))
    -- the data
    (hR : 0 < R) (hP : IsRegularDatum P W G C) (hP1 : P.metric () = 1)
    (hPs : W.IsSlicewise G (P.term ())) (hPR : P.IsWithin {x | R ≤ W.time x})
    (hPl : W.IsLate (P.term ()) R) (hP₁ : IsRegularDatum P₁ W₁ G C₁)
    (hP₁1 : P₁.metric () = 1) (hPs₁ : W₁.IsSlicewise G (P₁.term ()))
    (hPR₁ : P₁.IsWithin {x | R ≤ W₁.time x}) (hPl₁ : W₁.IsLate (P₁.term ()) R)
    (hF' : AreAllBundles W G P h.isClosed h.mem hP.isRegularBelow.isWithin hF)
    (hF₁' : AreAllBundles W₁ G P₁ h₁.isClosed h₁.mem hP₁.isRegularBelow.isWithin hF₁)
    -- the map
    (hs : j.source = O₁) (ht : j.target = O)
    (hq : ∀ i, Tendsto j (𝓝[O₁] (q₁ i)) (𝓝 (q i))) (hC : ∀ x ∈ j.source, x ∈ C₁ → j x ∈ C)
    (hp : T₁.IsPositive T j) (hU : F₁.toMetricBundle.IsCovered F.toMetricBundle j U)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hj : ∀ k t y, 0 < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) ∧
      U ((W₁.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ]) (i₀ : β) :
    open scoped Classical in
    ∃ f, ∀ s, ((∑ i with ((hF i).ends W h.mem).AreIsomorphicBy ((hF i₀).ends W h.mem) G
        (.ofSet O O.isOpen), (F₂ i).orbitNumber (((hF i).ends W h.mem).symmetries G)
          (((hF i).carryFamily h.isClosed hP.isRegularBelow.isWithin).problem fun _ _ => ())
            {z | z.2 ∈ ((hF i).ends W h.mem).withOrbits G s} 1 : ℤ) : ZMod 2) +
      (∑ i with ((hF₁ i).ends W₁ h₁.mem).AreIsomorphicBy ((hF i₀).ends W h.mem) G j,
        (F₃ i).orbitNumber (((hF₁ i).ends W₁ h₁.mem).symmetries G)
          (((hF₁ i).carryFamily h₁.isClosed hP₁.isRegularBelow.isWithin).problem fun _ _ => ())
            {z | z.2 ∈ ((hF₁ i).ends W₁ h₁.mem).withOrbits G s} 1 : ℤ) = orbitBoundary G ε f s := by
  classical
  -- without the points
  obtain ⟨K, T', F', W', a, p, -, hCK, ha, h1⟩ := W.exists_puncture_of_isRelative h.injective
    (fun i => h.isConeAt i) h.mem_iff (K := univ) (fun _ => univ_mem) h.isClosed h.mem h.notMem
  choose T₂' F₂' hF₂' p₂ using fun i => h1 (hF i) (hFc i)
  replace p₂ := fun i => (p₂ i).some
  obtain ⟨K₁, T₁', F₁', W₁', a₁, p₁, hK₁, hCK₁, ha₁, h2⟩ := W₁.exists_puncture_of_isRelative
    h₁.injective (fun i => h₁.isConeAt i) h₁.mem_iff (K := {x | x ∈ O₁ → ∀ y, a y = j x →
      y ∈ ⋃ i, (W'.endAt (.inr i)).map.target}) (fun i => by
        filter_upwards [eventually_nhdsWithin_iff.1
          ((hq i).eventually (p.eventually_exists_map_eq i 0))] with x hx hxO y hy
        obtain ⟨s, z, hs, rfl⟩ := hx hxO y hy
        exact mem_iUnion.2 ⟨i, (W'.endAt (.inr i)).map.map_source
          (((W'.endAt (.inr i)).mem_source_map (s, z)).2 (hs.trans_eq (one_mul s).symm))⟩)
            h₁.isClosed h₁.mem h₁.notMem
  choose T₃' F₃' hF₃' p₃ using fun i => h2 (hF₁ i) (hFc₁ i)
  replace p₃ := fun i => (p₃ i).some
  -- the bundle over the other four-orbifold
  have hO : O = (range q)ᶜ := ext fun x => by simp [h.mem_iff, eq_comm]
  have hO₁ : O₁ = (range q₁)ᶜ := ext fun x => by simp [h₁.mem_iff, eq_comm]
  obtain ⟨T₄', F₄', V, hF₄', hgp, hV, hVm, hVj⟩ := p.exists_isCovered p₁ (hs.trans hO₁)
    (ht.trans hO) hp hU hmul h.isClosed h.mem hC (fun x hx hxj => hK₁ hx (hs.le hxj)) hj (hF₂' i₀)
  obtain ⟨T₄, F₄, hF₄, ⟨p₄⟩⟩ := p₁.exists_isRelative_of h₁.isClosed h₁.mem hF₄'
  -- data which begin late
  have hν' := one_pos.trans hν
  have := sigmaCompactSpace_quotient I O
  have := sigmaCompactSpace_quotient I₁ O₁
  choose Q hQ hQr hQf using fun i => h.exists_isRegularDatum_outer hν' ha hCK hR hP hP1
    hPs hPR hPl (hF i) (hF₂' i) (p₂ i)
  choose Q₁ hQ₁ hQr₁ hQf₁ using fun i => h₁.exists_isRegularDatum_outer hν' ha₁ hCK₁
    hR hP₁ hP₁1 hPs₁ hPR₁ hPl₁ (hF₁ i) (hF₃' i) (p₃ i)
  obtain ⟨Q₀, hQ₀, hQr₀, hQf₀⟩ := h₁.exists_isRegularDatum_outer hν' ha₁ hCK₁
    hR hP₁ hP₁1 hPs₁ hPR₁ hPl₁ hF₄ hF₄' p₄
  obtain ⟨t, -⟩ := p.exists_pull_mem_withLimits fun _ => h.isLink.term_eq_zero
  obtain ⟨hgs, hgt, hga⟩ := p.source_and_target_trans p₁ (hs.trans hO₁) (ht.trans hO)
  obtain ⟨f, hf⟩ := exists_orbitBoundary_eq_outerNumber_of_isCovered
    (W := (hF₂' i₀).ends W' (p.mem_outer h.mem)) (W₁ := hF₄'.ends W₁' (p₁.mem_outer h₁.mem)) hs₀
      h.isLink hν h.hasIndexStep h₁.hasIndexStep h.isSharp h₁.isSharp h.hasSignChart h₁.hasSignChart
        h.not_isClopenOnStrata h₁.not_isClopenOnStrata
          (fun S hS hne => (h.exists_time_pos_outer p ha).1 S hS hne)
          (h.exists_time_pos_outer p ha).2 (h₁.exists_time_pos_outer p₁ ha₁).2 h.isSymmetryGroup hG
          hN hN₀ hgs hgt hgp hV hVm hVj (fun i => p.exists_trans_map_inr_eq p₁ (hs.trans hO₁)
            (ht.trans hO) (hs ▸ hq i)) (hQr i₀) hQr₀ fun i => N₀.datum.orbit _ (t i)
  -- the bundles with isomorphic restrictions
  have hG' (k) := (h.isSymmetryGroup k).isUniformGroup.le_automorphisms
  have ht₁ : a₁.target = j.source := p₁.target_eq.trans (hs.trans hO₁).symm
  have ha' : .ofSet O O.isOpen ≈ a.symm.trans a :=
    ⟨(hO.trans p.target_eq.symm).trans a.symm_trans_self.1.symm,
      fun x hx => (a.right_inv (p.target_eq ▸ hO ▸ hx)).symm⟩
  have h4 : (hF₄.ends W₁ h₁.mem).AreIsomorphicBy ((hF i₀).ends W h.mem) G j := by
    refine (p₄.areIsomorphicBy (p₂ i₀) hV hVm (R := 0) fun k t ht => ⟨fun y => ⟨hgs ▸ mem_univ _,
      (hVj k t y ht).1⟩, ?_⟩).of_eqOnSource ?_
    · exact (congrArg (· ∈ G k) (funext fun y => (hVj k t y ht).2)).mpr (one_mem (G k))
    · exact ⟨ext fun x => ⟨fun hx => ⟨⟨ht₁.ge hx, hgs ▸ mem_univ _⟩, p.source_eq ▸ mem_univ _⟩,
        fun hx => ht₁.le hx.1.1⟩, fun x hx => (congrArg j (a₁.right_inv (ht₁.ge hx)).symm).trans
          (hga _).symm⟩
  refine ⟨f, fun s => ?_⟩
  rw [← hf s, h.outerNumber_eq_sum hP.isCylindrical hPs _ hF' hCK hQ
    (fun i => (hQr i).isCylindrical) (hQ i₀) (hQr i₀).isCylindrical (hQf i₀) s,
    h₁.outerNumber_eq_sum hP₁.isCylindrical hPs₁ _ hF₁' hCK₁ hQ₁
      (fun i => (hQr₁ i).isCylindrical) hQ₀ hQr₀.isCylindrical hQf₀ s]
  have hT (i) : (T₂' i).IsIdentification (T₂' i₀) (.refl O) := by
    simpa using (hF₂' i).isIdentification_frame.trans (hF₂' i₀).isIdentification_frame.symm
  have hT₁ (i) : (T₃' i).IsIdentification T₄' (.refl O₁) := by
    simpa using (hF₃' i).isIdentification_frame.trans hF₄'.isIdentification_frame.symm
  congr 2
  · refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rw [(p₂ i).areIsomorphic_iff (p₂ i₀) (hT i) (fun _ => rfl) hG']
    exact ⟨fun h => h.of_eqOnSource (Setoid.symm ha'), fun h => h.of_eqOnSource ha'⟩
  · refine (congrArg Int.cast ?_).trans (Int.cast_sum _ _)
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rw [(p₃ i).areIsomorphic_iff p₄ (hT₁ i) (fun _ => rfl) hG']
    refine ⟨fun h => (h.trans h4.symm).of_eqOnSource ?_, fun h => (h.trans h4).of_eqOnSource ?_⟩
    · exact ⟨a₁.symm_trans_self.1.trans (ht₁.trans j.self_trans_symm.1.symm), fun x hx =>
        (a₁.right_inv hx.1).trans (j.left_inv (ht₁.le hx.1)).symm⟩
    · have h5 (x) (hx : x ∈ j.source) : a₁ (a₁.symm x) = x := a₁.right_inv (ht₁.ge hx)
      exact ⟨ext fun x => ⟨fun hx => ⟨⟨ht₁.ge hx, p₁.source_eq ▸ mem_univ _⟩,
        show a₁ (a₁.symm x) ∈ _ from (h5 x hx).symm ▸ hx⟩, fun hx => ht₁.le hx.1.1⟩,
          fun x hx => congrArg j (h5 x hx).symm⟩

variable {hF₁ : ∀ i, (F₃ i).IsRelative F₁ (j ⁻¹' C)}

/-- **The cones do not matter**: if a homeomorphism between two four-orbifolds is an isomorphism
outside their conical points, then the numbers of solutions on all bundles over them are
homotopic. -/
theorem IsConical.exists_orbitBoundary_eq_of_isCovered
    [SimplyConnectedSpace (Cover (𝓡 3) N₀.datum.Slice)] {s₀ : Finset (Move (𝓡 3) N₀.datum.Slice)}
    (hs₀ : IsUniformized (univ : Set (Cover (𝓡 3) N₀.datum.Slice)) s₀)
    (h : IsConical F W G N₀ q c r O C ν) (h₁ : IsConical F₁ W₁ G N₀ q₁ c₁ r₁ O₁ (j ⁻¹' C) ν)
    (hν : 1 < ν) (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
    (hG : ∀ k, (N k).datum.IsDetected (G k))
    (hFc : ∀ i l, (F₂ i).IsConeAt N₀.datum (q l) (c l) (r l))
    (hFc₁ : ∀ i l, (F₃ i).IsConeAt N₀.datum (q₁ l) (c₁ l) (r₁ l))
    -- the data
    (hR : 0 < R) (hP : IsRegularDatum P W G C) (hP1 : P.metric () = 1)
    (hPs : W.IsSlicewise G (P.term ())) (hPR : P.IsWithin {x | R ≤ W.time x})
    (hPl : W.IsLate (P.term ()) R) (hP₁ : IsRegularDatum P₁ W₁ G (j ⁻¹' C))
    (hP₁1 : P₁.metric () = 1) (hPs₁ : W₁.IsSlicewise G (P₁.term ()))
    (hPR₁ : P₁.IsWithin {x | R ≤ W₁.time x}) (hPl₁ : W₁.IsLate (P₁.term ()) R)
    (hF' : AreAllBundles W G P h.isClosed h.mem hP.isRegularBelow.isWithin hF)
    (hF₁' : AreAllBundles W₁ G P₁ h₁.isClosed h₁.mem hP₁.isRegularBelow.isWithin hF₁)
    -- the map
    (hs : j.source = univ) (ht : j.target = univ) (hq : ∀ i, j (q₁ i) = q i)
    (hp : T₁.IsPositive T (j.restrOpen O₁ O₁.isOpen))
    (hU : F₁.toMetricBundle.IsCovered F.toMetricBundle (j.restrOpen O₁ O₁.isOpen) U)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hj : ∀ k t y, 0 < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) ∧
      U ((W₁.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ]) :
    ∃ f, ∀ s, (totalNumber W G P h.isClosed h.mem hP.isRegularBelow.isWithin hF s : ZMod 2) +
      totalNumber W₁ G P₁ h₁.isClosed h₁.mem hP₁.isRegularBelow.isWithin hF₁ s =
        orbitBoundary G ε f s := by
  classical
  set e := j.restrOpen O₁ O₁.isOpen
  have hl (x : M₁) : j.symm (j x) = x := j.left_inv (hs ▸ mem_univ x)
  have hr (x : M) : j (j.symm x) = x := j.right_inv (ht ▸ mem_univ x)
  have he : e.source = O₁ := by simp [e, hs]
  have he' : e.target = O := by
    ext x
    have h2 (i) : j.symm x = q₁ i ↔ x = q i :=
      ⟨fun h => by rw [← hq, ← h, hr], fun h => by rw [h, ← hq, hl]⟩
    simp [e, ht, h.mem_iff, h₁.mem_iff, h2]
  have hO (x : M₁) (hx : x ∈ O₁) : e x ∈ O := he'.le (e.map_source (he.ge hx))
  have hO₁ (x : M) (hx : x ∈ O) : e.symm x ∈ O₁ := he.le (e.map_target (he'.ge hx))
  have hes (x : M₁) : e.symm (e x) = x := hl x
  have her (x : M) : e (e.symm x) = x := hr x
  have hq₁ (i) : Tendsto e (𝓝[O₁] (q₁ i)) (𝓝 (q i)) := by
    rw [← hq i]
    exact (j.continuousAt (hs ▸ mem_univ (q₁ i))).tendsto.mono_left nhdsWithin_le_nhds
  have hq₂ (i) : Tendsto e.symm (𝓝[O] (q i)) (𝓝 (q₁ i)) := by
    rw [← hl (q₁ i), hq i]
    exact (j.continuousAt_symm (ht ▸ mem_univ (q i))).tendsto.mono_left nhdsWithin_le_nhds
  have hj' (k t y) (hk : 0 < ε k * t) :
      e.symm ((W.endAt k).map (t, y)) = (W₁.endAt k).map (t, y) ∧
        (U (e.symm ((W.endAt k).map (t, y)))).symm = .refl ℝ ℍ[ℝ] := by
    rw [← (hj k t y hk).1, show e.symm (j _) = _ from hl _, (hj k t y hk).2]
    exact ⟨rfl, rfl⟩
  let S : Setoid (β ⊕ β₁) := {
    r := fun x y => x.elim
      (fun i => y.elim
        (fun l => ((hF i).ends W h.mem).AreIsomorphicBy ((hF l).ends W h.mem) G (.ofSet O O.isOpen))
        fun l => ((hF i).ends W h.mem).AreIsomorphicBy ((hF₁ l).ends W₁ h₁.mem) G e.symm)
      fun i => y.elim
        (fun l => ((hF₁ i).ends W₁ h₁.mem).AreIsomorphicBy ((hF l).ends W h.mem) G e)
        fun l => ((hF₁ i).ends W₁ h₁.mem).AreIsomorphicBy ((hF₁ l).ends W₁ h₁.mem) G
          (.ofSet O₁ O₁.isOpen)
    iseqv := by
      refine ⟨?_, ?_, ?_⟩
      · exact fun i => i.rec (fun i => h.areIsomorphicBy_refl (hF i))
          fun i => h₁.areIsomorphicBy_refl (hF₁ i)
      · rintro (i | i) (l | l) hil <;> exact hil.symm
      · rintro (i | i) (k | k) (l | l) hik hkl <;> exact (hik.trans hkl).of_eqOnSource
          ⟨by ext; simp +contextual [he, he', hO, hO₁], fun _ _ => by simp [hes, her]⟩ }
  obtain ⟨f, hf⟩ := exists_orbitBoundary_eq_sum (G := G) (ε := ε) S (n := fun x s => x.elim
    (fun i => ((F₂ i).orbitNumber (((hF i).ends W h.mem).symmetries G)
      (((hF i).carryFamily h.isClosed hP.isRegularBelow.isWithin).problem fun _ _ => ())
        {z | z.2 ∈ ((hF i).ends W h.mem).withOrbits G s} 1 : ℤ))
    fun i => ((F₃ i).orbitNumber (((hF₁ i).ends W₁ h₁.mem).symmetries G)
      (((hF₁ i).carryFamily h₁.isClosed hP₁.isRegularBelow.isWithin).problem fun _ _ => ())
        {z | z.2 ∈ ((hF₁ i).ends W₁ h₁.mem).withOrbits G s} 1 : ℤ)) (by
      rintro (i | i)
      · obtain ⟨f, hf⟩ := h.exists_orbitBoundary_eq_aux hs₀ h₁ hν hN hN₀ hG hFc hFc₁ hR hP hP1 hPs
          hPR hPl hP₁ hP₁1 hPs₁ hPR₁ hPl₁ hF' hF₁' he he' hq₁ (fun x _ hx => hx) hp hU hmul hj i
        refine ⟨f, fun s => ?_⟩
        rw [← hf s, Finset.sum_filter, Fintype.sum_sum_type, Int.cast_sum, Int.cast_sum,
          Finset.sum_filter, Finset.sum_filter]
        rfl
      · obtain ⟨f, hf⟩ := h₁.exists_orbitBoundary_eq_aux hs₀ h hν hN hN₀ hG hFc₁ hFc hR hP₁ hP₁1
          hPs₁ hPR₁ hPl₁ hP hP1 hPs hPR hPl hF₁' hF' (j := e.symm) he' he hq₂
            (fun x _ hx => (congrArg (· ∈ C) (hr x)).mpr hx) hp.symm hU.symm
              (fun x a b => (U (e.symm x)).injective (by simp [hmul])) hj' i
        refine ⟨f, fun s => ?_⟩
        rw [← hf s, Finset.sum_filter, Fintype.sum_sum_type, Int.cast_sum, Int.cast_sum,
          Finset.sum_filter, Finset.sum_filter, add_comm]
        rfl)
  refine ⟨f, fun s => ?_⟩
  rw [← hf, Fintype.sum_sum_type, totalNumber, totalNumber, Int.cast_sum, Int.cast_sum]
  rfl

end FurtherProofs.Orbifold.ModTwoSlice
