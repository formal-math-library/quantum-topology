/-
The maps of data and of paths which are joined in long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.DifferentialSquare
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UniversalSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.EndOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.PathMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.LateReflection

/-!
# Joined data and joined paths

Two bordisms, each with one end on each side, are the halves of a bordism with a longer and longer
neck.  Data on the halves are joined to data on the whole.  Late in the sequence the map of the
joined data is the composite of the maps of the halves, up to a sign which belongs to the neck.  If
a path is joined with fixed data, the same holds for the map of the path.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.eventually_exists_isJoinedAt`: joined families exist.
* `FurtherProofs.InstantonKnot.Bordism.eventually_chainMap_eq`: **the map of joined data**.
* `FurtherProofs.InstantonKnot.Bordism.eventually_isPathMap_left`,
  `FurtherProofs.InstantonKnot.Bordism.eventually_isPathMap_right`: **the maps of joined paths**.
* `FurtherProofs.InstantonKnot.Bordism.eventually_exists_isPathMap_image`: a reflection of the
  whole makes the composite homotopic to zero.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V''] {D : V →ₗ[ℂ] V} {D' : V' →ₗ[ℂ] V'} {D'' : V'' →ₗ[ℂ] V''}

/-- A chain map after a homotopy. -/
private theorem comp_homotopy {C : V' →ₗ[ℂ] V''} (h : D'' ∘ₗ C = C ∘ₗ D') (a G : V →ₗ[ℂ] V')
    (c : ℂ) : c • C ∘ₗ (a + D' ∘ₗ G - G ∘ₗ D) =
      c • C ∘ₗ a + D'' ∘ₗ (c • C ∘ₗ G) - (c • C ∘ₗ G) ∘ₗ D := by
  rw [LinearMap.comp_sub, LinearMap.comp_add, smul_sub, smul_add, LinearMap.comp_smul,
    ← LinearMap.comp_assoc G C D'', h, LinearMap.smul_comp, LinearMap.comp_assoc,
    LinearMap.comp_assoc]

/-- A homotopy after a chain map. -/
private theorem homotopy_comp {C : V →ₗ[ℂ] V'} (h : D' ∘ₗ C = C ∘ₗ D) (a G : V' →ₗ[ℂ] V'')
    (c : ℂ) : c • (a + D'' ∘ₗ G - G ∘ₗ D') ∘ₗ C =
      c • a ∘ₗ C + D'' ∘ₗ (c • G ∘ₗ C) - (c • G ∘ₗ C) ∘ₗ D := by
  rw [LinearMap.sub_comp, LinearMap.add_comp, smul_sub, smul_add, LinearMap.comp_smul,
    LinearMap.comp_assoc C D', h, LinearMap.smul_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Q : Perturbation F}

/-- **The numbers of solutions in other coordinates of the parameters.** -/
private theorem number_eq_basisSign_mul {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends N ε} {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    (σ : W.SignSystem Q r d o₀) {Λ Λ' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
    {P : Family F Λ} (hP : P.IsOver W Q) (e : Λ' ≃L[ℝ] Λ) (U : Set Λ)
    (x : ∀ k, (N k).CriticalClass) :
    σ.number (hP.comp e.contDiff) (e ⁻¹' U) x = basisSign e * σ.number hP U x := by
  have h1 := Family.Signs.IsInvariant.number_change e (.refl ℝ Unit)
    ((σ.isCoherent hP).isInvariant x)
    (F.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const) U
  rw [basisSign_refl, mul_one] at h1
  have h2 : (σ.signs (hP.comp e.contDiff) x).sgn (Ψ := Unit) = ((σ.signs hP x).change e).sgn := by
    classical
    exact funext₂ fun z L => dite_congr rfl (fun hz => σ.sign_eq (hP.comp e.contDiff) hP
      (P.agreesAt_comp e.contDiff z.1) x hz _) fun _ => rfl
  exact (congrArg _ h2).trans h1

namespace Bordism

open QuaternionBundle.Ends

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {X : LongNeck T' s T'' s' T r}
  {N K N' : FloerSlice}
  {W' : F'.Ends (slice (fun _ : Unit => N) fun _ : Unit => K) (endSign Unit Unit)}
  {W'' : F''.Ends (slice (fun _ : Unit => K) fun _ : Unit => N') (endSign Unit Unit)}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N') (endSign Unit Unit)}
  {V' : F'.Ends (Sum.elim (fun _ : Unit => K.datum) fun _ : Unit => N.datum)
    (Sum.elim (fun _ => 1) fun _ => -1)}
  {V'' : F''.Ends (Sum.elim (fun _ : Unit => K.datum) fun _ : Unit => N'.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {V : F.Ends (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => N'.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {Q' : Perturbation F'} {Q'' : Perturbation F''} {o₀ : ∀ N : FloerSlice, N.datum.Signs}
  {n m n₁ m₁ n₂ m₂ : Unit → ℕ} {σ : SignSystem W Q o₀ n m} {σ' : SignSystem W' Q' o₀ n₁ m₁}
  {σ'' : SignSystem W'' Q'' o₀ n₂ m₂} {hX : X.JoinsEnds F V' V''} {hX' : X.HasOuterEnds V' V'' V}
  {S : Slab r} {ι : Type*} {l : Filter ι} {a : ι → ℝ} {ha : ∀ i, 0 ≤ a i} {ρ ρ₀ ρ₁ : ℝ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

section Families

variable (hV : V.IsReindexed W (Equiv.refl _)) (hV' : V'.IsReindexed W' (Equiv.sumComm Unit Unit))
  (hV'' : V''.IsReindexed W'' (Equiv.refl _)) (hl : Tendsto a l atTop) (hρ₀ : 0 < ρ₀)
  (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
  (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁)
include hV hV' hV'' hl hρ₀ hQ hQl hQ₁

/-- **Joined families** exist in all late necks. -/
theorem eventually_exists_isJoinedAt {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] (hρ : 0 < ρ) (hQ' : (1, Q'.toFun) ∈ W'.lateData ρ)
    (hQ'' : (1, Q''.toFun) ∈ W''.lateData ρ) {P' : Family F' Λ'} {P'' : Family F'' Λ''}
    (hP' : P'.IsIn W' Q' (W'.cylindricalData ρ)) (hP'' : P''.IsIn W'' Q'' (W''.cylindricalData ρ)) :
    ∀ᶠ i in l, ∃ P : Family F (Λ' × Λ''), P.IsIn W Q (W.cylindricalData ρ) ∧
      ∀ m, (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) P) m
        P' m.1 P'' m.2 := by
  have h' := hV'.isCylindrical hP'.toIsCylindrical
  have h'' := hV''.isCylindrical hP''.toIsCylindrical
  obtain ⟨c, hc, h1, h2⟩ := ((eventually_gt_atTop 0).and (h'.eventually.and h''.eventually)).exists
  obtain ⟨t, ht⟩ := (V'.late hc.le).isEndSystem.exists_isEndTime (.inl : Unit → Unit ⊕ Unit)
  obtain ⟨t', ht'⟩ := (V''.late hc.le).isEndSystem.exists_isEndTime (.inl : Unit → Unit ⊕ Unit)
  filter_upwards [hl.eventually_ge_atTop (2 * (c + 2 - r))] with i hi
  obtain ⟨P, _, Y, -, h3, -, h4, -, -, -, -, h5⟩ := hX.exists_joined hX' S hρ₀
    (fun x hx => (hQ x hx).trans_eq (by rw [hV.time_eq])) (hV.time_eq ▸ hQl)
      (hV.isSliceTermAfter_iff.2 hQ₁) hc ht ht' h1 h2
    (fun l x hx => eq_one_of_mem_cylindricalData (hP'.mem l) (hV'.time_eq ▸ hx))
    (fun l x hx => eq_one_of_mem_cylindricalData (hP''.mem l) (hV''.time_eq ▸ hx)) (ha i)
      (by linarith)
  have h6 : P'.IsIn V' Q' (V'.cylindricalData ρ) :=
    ⟨hV'.isOver_iff.2 hP'.toIsOver, (hV'.cylindricalData_eq ρ).symm ▸ hP'.mem⟩
  have h7 : P''.IsIn V'' Q'' (V''.cylindricalData ρ) :=
    ⟨hV''.isOver_iff.2 hP''.toIsOver, (hV''.cylindricalData_eq ρ).symm ▸ hP''.mem⟩
  exact ⟨P, ⟨hV.isOver_iff.1 h3, fun l => (hV.cylindricalData_eq ρ).subset
    (h4 ρ (h6.isSlicedAfter hρ (hV'.isLate_iff.2 hQ'.2.2))
      (h7.isSlicedAfter hρ (hV''.isLate_iff.2 hQ''.2.2)) l)⟩, fun m => (h5 _ _).2 m.1 m.2⟩

end Families

variable {hV : V.IsReindexed W (Equiv.refl _)} {hV' : V'.IsReindexed W' (Equiv.sumComm Unit Unit)}
  {hV'' : V''.IsReindexed W'' (Equiv.refl _)} {χ : ι → ℤ}
  (hχ : LongNeck.IsNeckSign hX hX' S l ha (incomingFirst σ hV) (outgoingFirst σ' hV')
    (incomingFirst σ'' hV'') χ) (hl : Tendsto a l atTop) (hE : finrank ℝ E = 4)
  (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hρ₀ : 0 < ρ₀)
  (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
  (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁)
include hχ hl hE hE₁ hE₂ hM hL hR hρ₀ hQ hQl hQ₁

/-- The map of joined families, with parameters in any coordinates. -/
private theorem eventually_chainMap_eq_of_equiv {Λ Λ' Λ'' : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
    (e : (Λ' × Λ'') ≃L[ℝ] Λ) (he : basisSign e = productSign Λ' Λ'') {P' : Family F' Λ'}
    {P'' : Family F'' Λ''} (hP' : P'.IsIn W' Q' (W'.cylindricalData ρ))
    (hP'' : P''.IsIn W'' Q'' (W''.cylindricalData ρ)) {U' : Set Λ'} {U'' : Set Λ''}
    (hU' : P'.IsRegularOver W' (fun _ _ => ()) U' 0)
    (hU'' : P''.IsRegularOver W'' (fun _ _ => ()) U'' 0) :
    ∀ᶠ i in l, ∀ (P : Family F Λ) (hP : P.IsOver W Q),
      (∀ m, (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) P) (e m)
        P' m.1 P'' m.2) → (∀ x, (P.problem fun _ _ => ()).IsRegularTo
          {z | z.2 ∈ W.withLimits x ∧ e.symm z.1 ∈ closure U' ×ˢ closure U''} 0) ∧
        (Entries.chainMap fun x y =>
            (σ.number hP (e.symm ⁻¹' (U' ×ˢ U'')) (limits x y) : ℂ)) = (χ i : ℂ) •
          (Entries.chainMap fun x y => (σ''.number hP''.toIsOver U'' (limits x y) : ℂ)) ∘ₗ
            Entries.chainMap fun x y => (σ'.number hP'.toIsOver U' (limits x y) : ℂ) := by
  have h1 := hχ.eventually_number_eq hl hρ₀ (fun x hx => (hQ x hx).trans_eq (by rw [hV.time_eq]))
    (hV.time_eq ▸ hQl) (hV.isSliceTermAfter_iff.2 hQ₁) (fun _ => K.isMorse) (fun _ => N.isMorse)
    (fun _ => N'.isMorse) (hV'.time_eq ▸ hL) (hV''.time_eq ▸ hR) (hV.time_eq ▸ hM) hE₁ hE₂ hE
    (by simp) (hV'.isOver_iff.2 hP'.toIsOver) (hV''.isOver_iff.2 hP''.toIsOver)
    (fun l x hx => eq_one_of_mem_cylindricalData (hP'.mem l) (hV'.time_eq ▸ hx))
    (fun l x hx => eq_one_of_mem_cylindricalData (hP''.mem l) (hV''.time_eq ▸ hx))
    (hV'.isRegularOver hU') (hV''.isRegularOver hU'')
  refine h1.mono fun i h2 P hP hj => ?_
  have h3 := h2 (P.comp e.contDiff) (hV.isOver_iff.2 (hP.comp e.contDiff)) fun l' l'' => by
    obtain ⟨c, hc, hcr, h3, h4⟩ := hj (l', l'')
    exact ⟨c, hc, hcr, ⟨h3.metric_eq, h3.term_eq⟩, ⟨h4.metric_eq, h4.term_eq⟩⟩
  refine ⟨fun x => .of_change e (.refl ℝ Unit) ((h3 (fun k => x (.inl k))
    fun k => x (.inr k)).1.mono fun z hz => ⟨(hV.withLimits_eq (Sum.rec (fun _ => .rfl)
      fun _ => .rfl)).superset hz.1, by simpa using hz.2⟩), ?_⟩
  refine Eq.trans (congrArg Entries.chainMap (funext₂ fun x y => ?_))
    ((Entries.chainMap_smul (fun x y => ∑ u : K.Generator,
      (σ'.number hP'.toIsOver U' (limits x fun _ => u) : ℂ) *
        σ''.number hP''.toIsOver U'' (limits (fun _ => u) y)) (χ i)).trans
          (congrArg _ (AdmissibleFloer.mapOfMatrix_comp _ _).symm))
  have h4 := number_eq_basisSign_mul σ hP e (e.symm ⁻¹' (U' ×ˢ U'')) (limits x y)
  rw [← preimage_comp, e.symm_comp_self, preimage_id, he] at h4
  have h5 := congrArg (productSign Λ' Λ'' * ·) ((h3 (fun k => N.classEquiv.symm (x k))
    fun k => N'.classEquiv.symm (y k)).2.symm.trans ((hV.number_signSystem _ _ _ σ _ _
      (x := limits x y) (Sum.rec (fun _ => .rfl) fun _ => .rfl)).trans h4))
  simp only [← mul_assoc, productSign_mul_self, one_mul] at h5
  refine (congrArg Int.cast (h5.symm.trans (congrArg (χ i * ·) ((finsum_comp_equiv
    (K.classEquiv.symm.trans (Equiv.funUnique Unit _).symm)).symm.trans
      (finsum_eq_sum_of_fintype _))))).trans ?_
  rw [Int.cast_mul, Int.cast_sum]
  refine congrArg ((χ i : ℂ) * ·) (Finset.sum_congr rfl fun u _ => (Int.cast_mul _ _).trans
    (congrArg₂ (· * ·) (congrArg Int.cast ?_) (congrArg Int.cast ?_)))
  · exact hV'.number_signSystem _ _ _ σ' _ _ (Sum.rec (fun _ => .rfl) fun _ => .rfl)
  · exact hV''.number_signSystem _ _ _ σ'' _ _ (Sum.rec (fun _ => .rfl) fun _ => .rfl)

/-- **The map of joined data** is the composite of the maps of the halves, up to the sign of the
neck. -/
theorem eventually_chainMap_eq {c' : Family F' Unit}
    (hc' : c'.IsRegularIn W' Q' (W'.cylindricalData ρ) 0) {c'' : Family F'' Unit}
    (hc'' : c''.IsRegularIn W'' Q'' (W''.cylindricalData ρ) 0) :
    ∀ᶠ i in l, ∀ (c : Family F Unit) (hc : c.IsIn W Q 𝒟),
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) c) () c' () c'' () →
      c.IsRegularIn W Q 𝒟 0 ∧
        (Entries.chainMap fun x y => (σ.number hc.toIsOver univ (limits x y) : ℂ)) = (χ i : ℂ) •
          (Entries.chainMap fun x y => (σ''.number hc''.toIsOver univ (limits x y) : ℂ)) ∘ₗ
            Entries.chainMap fun x y => (σ'.number hc'.toIsOver univ (limits x y) : ℂ) := by
  refine (eventually_chainMap_eq_of_equiv hχ hl hE hE₁ hE₂ hM hL hR hρ₀ hQ hQl hQ₁
    (.prodUnique ℝ Unit Unit) basisSign_prodUnique hc'.toIsIn hc''.toIsIn
    (hc'.isRegularOver le_rfl isOpen_univ isClosed_closure.isCompact fun x z _ _ => by simp)
    (hc''.isRegularOver le_rfl isOpen_univ isClosed_closure.isCompact
      fun x z _ _ => by simp)).mono fun i h c hc hj => ?_
  obtain ⟨h1, h2⟩ := h c hc.toIsOver fun _ => hj
  exact ⟨⟨hc, fun x => (h1 x).mono fun z hz => ⟨hz, by simp⟩⟩, by simpa using h2⟩

variable (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
include ho₀

/-- **Composites are homotopic to zero**, up to the factor two, if the joined bordism has a
reflection which is the identity on the ends.  The homotopy is a path from the joined data to late
data, there and back, and a path between these and their image. -/
theorem eventually_exists_isPathMap_image (h𝒟 : W.IsLateClosed 𝒟 ρ₀)
    (hQ₀ : (1, Q.toFun) ∈ W.lateData ρ₀) {C : Set M} (hC : IsCompact C)
    (hC0 : ∀ x ∈ C, W.time x ≤ 0) {j : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hj : F.IsSymmetry (fun _ : ℝ => j) (fun _ => U) C) (hs : (hj.isEquivalence 0 hC).HasSign (-1))
    {c' : Family F' Unit} (hc' : c'.IsRegularIn W' Q' (W'.cylindricalData ρ) 0)
    {c'' : Family F'' Unit} (hc'' : c''.IsRegularIn W'' Q'' (W''.cylindricalData ρ) 0) :
    ∀ᶠ i in l, ∀ c : Family F Unit, c.IsIn W Q 𝒟 →
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) c) () c' () c'' () →
      ∃ (s t : Family F Unit) (u v : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ),
        (s.IsRegularIn W Q (W.lateData ρ₀) 0 ∧ t.IsRegularIn W Q (W.lateData ρ₀) 0 ∧
          (t.metric (), t.term ()) = hj.image (s.metric (), s.term ())) ∧
        IsPathMap σ 𝒟 c s u ∧ IsPathMap σ 𝒟 s t v ∧
          N'.orientation.differential ∘ₗ (v + 2 • u) + (v + 2 • u) ∘ₗ N.orientation.differential =
            (χ i * (-2 * homotopySign Unit) : ℂ) •
              (Entries.chainMap fun x y => (σ''.number hc''.toIsOver univ (limits x y) : ℂ)) ∘ₗ
                Entries.chainMap fun x y => (σ'.number hc'.toIsOver univ (limits x y) : ℂ) := by
  refine (eventually_chainMap_eq (𝒟 := 𝒟) hχ hl hE hE₁ hE₂ hM hL hR hρ₀ hQ hQl hQ₁ hc' hc'').mono
    fun i h c hc hcj => ?_
  obtain ⟨h1, h2⟩ := h c hc hcj
  obtain ⟨s, t, u, v, h3, h4, h5, h6⟩ := exists_isPathMap_image σ ho₀ hE hM h𝒟 hρ₀ hQ₀ hQ hC hC0 hj
    hs h1
  refine ⟨s, t, u, v, h3, h4, h5, h6.trans ((congrArg _ h2).trans ?_)⟩
  rw [smul_smul, mul_comm]

variable (hρ : 0 < ρ) (hQ' : (1, Q'.toFun) ∈ W'.lateData ρ)
  (hQ'' : (1, Q''.toFun) ∈ W''.lateData ρ) (h : ComparisonLaws σ 𝒟)
  (hc𝒟 : W.cylindricalData ρ ⊆ 𝒟)
  (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
include hρ hQ' hQ'' h hc𝒟 h𝒟

omit ho₀ in
/-- The map of a path which is joined from families on the halves. -/
private theorem eventually_isPathMap {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
    (e : (Λ' × Λ'') ≃L[ℝ] Unit × ℝ) (he : basisSign e = productSign Λ' Λ'') {P' : Family F' Λ'}
    {P'' : Family F'' Λ''} (hP' : P'.IsIn W' Q' (W'.cylindricalData ρ))
    (hP'' : P''.IsIn W'' Q'' (W''.cylindricalData ρ)) {U' : Set Λ'} {U'' : Set Λ''}
    (hU' : P'.IsRegularOver W' (fun _ _ => ()) U' 0)
    (hU'' : P''.IsRegularOver W'' (fun _ _ => ()) U'' 0)
    (hU : ∀ t, |t| ≤ 1 → e.symm ((), t) ∈ U' ×ˢ U'') {p' q' : Family F' Unit}
    {p'' q'' : Family F'' Unit} (hp' : p'.IsRegularIn W' Q' (W'.cylindricalData ρ) 0)
    (hq' : q'.IsRegularIn W' Q' (W'.cylindricalData ρ) 0)
    (hp'' : p''.IsRegularIn W'' Q'' (W''.cylindricalData ρ) 0)
    (hq'' : q''.IsRegularIn W'' Q'' (W''.cylindricalData ρ) 0)
    (hp : ∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), P'.AgreesAt (e.symm m).1 p' () ∧
      P''.AgreesAt (e.symm m).2 p'' ())
    (hq : ∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), P'.AgreesAt (e.symm m).1 q' () ∧
      P''.AgreesAt (e.symm m).2 q'' ()) :
    ∀ᶠ i in l, ∀ p q : Family F Unit, p.IsIn W Q 𝒟 → q.IsIn W Q 𝒟 →
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) p) () p' () p'' () →
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) q) () q' () q'' () →
      p.IsRegularIn W Q 𝒟 0 ∧ q.IsRegularIn W Q 𝒟 0 ∧ IsPathMap σ 𝒟 p q ((χ i : ℂ) •
        (Entries.chainMap fun x y => (σ''.number hP''.toIsOver U'' (limits x y) : ℂ)) ∘ₗ
          Entries.chainMap fun x y => (σ'.number hP'.toIsOver U' (limits x y) : ℂ)) := by
  filter_upwards [eventually_chainMap_eq hχ hl hE hE₁ hE₂ hM hL hR hρ₀ hQ hQl hQ₁ hp' hp'',
    eventually_chainMap_eq hχ hl hE hE₁ hE₂ hM hL hR hρ₀ hQ hQl hQ₁ hq' hq'',
    eventually_chainMap_eq_of_equiv hχ hl hE hE₁ hE₂ hM hL hR hρ₀ hQ hQl hQ₁ e he hP' hP'' hU' hU'',
    eventually_exists_isJoinedAt hV hV' hV'' (hX := hX) (hX' := hX') (S := S) (ha := ha) hl hρ₀ hQ
      hQl hQ₁ hρ hQ' hQ'' hP' hP'']
    with i h1 h2 h3 ⟨P, hP, hPj⟩ p q hp₀ hq₀ hpj hqj
  have h4 (m) : (hX.lengthened S (ha i)).IsJoinedAt
      (hX.longerFrames hX' S (ha i) (P.comp e.symm.contDiff)) m P' (e.symm m).1
        P'' (e.symm m).2 := by
    obtain ⟨c, hc, hcr, h4, h5⟩ := hPj (e.symm m)
    exact ⟨c, hc, hcr, ⟨h4.metric_eq, h4.term_eq⟩, ⟨h5.metric_eq, h5.term_eq⟩⟩
  obtain ⟨h5, h6⟩ := h3 (P.comp e.symm.contDiff) (hP.toIsOver.comp _) fun m => by
    simpa using h4 (e m)
  have h7 := hX.joinsEnds_lengthened S (ha i)
  have h8 {m} {d : Family F Unit} {d' : Family F' Unit} {d'' : Family F'' Unit}
      (hd : (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) d) () d' () d'' ())
      (hm : P'.AgreesAt (e.symm m).1 d' () ∧ P''.AgreesAt (e.symm m).2 d'' ()) :
      (P.comp e.symm.contDiff).CoincidesAt m d () := by
    obtain ⟨c, hc, hcr, h9, h10⟩ := hd
    exact .of_stretch ((h4 m).coincidesAt h7.isIdentification_left h7.isIdentification_right
      ⟨c, hc, hcr, h9.congr hm.1.symm.coincidesAt, h10.congr hm.2.symm.coincidesAt⟩)
  refine ⟨(h1 p hp₀ hpj).1, (h2 q hq₀ hqj).1, h6 ▸ h.isPathMap h𝒟 (h1 p hp₀ hpj).1 (h2 q hq₀ hqj).1
    (⟨hP.toIsOver.comp _, fun m => hc𝒟 (hP.mem _)⟩ : (P.comp e.symm.contDiff).IsIn W Q 𝒟)
    (fun t ht => (hp t ht).mono fun m => h8 hpj) (fun t ht => (hq t ht).mono fun m => h8 hqj) hU
    fun x => (h5 x).mono fun z hz => ⟨hz.1, subset_closure hz.2.1, subset_closure hz.2.2⟩⟩

/-- **A path on the left half**, joined with fixed data on the right half. -/
theorem eventually_isPathMap_left {p q : Family F' Unit}
    {f : (N.Generator →₀ ℂ) →ₗ[ℂ] K.Generator →₀ ℂ}
    (hf : IsPathMap σ' (W'.cylindricalData ρ) p q f) {c : Family F'' Unit}
    (hc : c.IsRegularIn W'' Q'' (W''.cylindricalData ρ) 0) :
    ∀ᶠ i in l, ∀ p' q' : Family F Unit, p'.IsIn W Q 𝒟 → q'.IsIn W Q 𝒟 →
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) p') () p () c () →
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) q') () q () c () →
      p'.IsRegularIn W Q 𝒟 0 ∧ q'.IsRegularIn W Q 𝒟 0 ∧ IsPathMap σ 𝒟 p' q' ((χ i : ℂ) •
        (Entries.chainMap fun x y => (σ''.number hc.toIsOver univ (limits x y) : ℂ)) ∘ₗ f) := by
  obtain ⟨a, ha', G, rfl⟩ := hf
  obtain ⟨P', hP', U', p₁, q₁, ⟨hp₁, hpp₁, hp⟩, ⟨hq₁, hqq₁, hq⟩, hU, hU', rfl⟩ :=
    ha'.exists_isRegularOver
  refine (eventually_isPathMap hχ hl hE hE₁ hE₂ hM hL hR hρ₀ hQ hQl hQ₁ hρ hQ' hQ'' h hc𝒟 h𝒟
    (.prodUnique ℝ (Unit × ℝ) Unit) basisSign_prodUnique hP' hc.toIsIn hU'
    (hc.isRegularOver le_rfl isOpen_univ isClosed_closure.isCompact fun x z _ _ => by simp)
    (fun t ht => ⟨hU t ht, trivial⟩) hp₁ hq₁ hc hc
    (fun t ht => (hp t ht).mono fun m hm => ⟨hm, rfl, rfl⟩) fun t ht => (hq t ht).mono
      fun m hm => ⟨hm, rfl, rfl⟩).mono fun i h1 p' q' hp' hq' hpj hqj => ?_
  obtain ⟨h2, h3, h4⟩ := h1 p' q' hp' hq' (hpj.congr_left hpp₁.coincidesAt)
    (hqj.congr_left hqq₁.coincidesAt)
  refine ⟨h2, h3, ?_⟩
  rw [comp_homotopy (D := N.orientation.differential) ((comparisonLaws_of_isLateClosed σ'' ho₀ hE₂
    hR (isLateClosed_cylindricalData hρ) hρ hQ'').comp_chainMap
      (fun N => (ho₀ N).differential_mul_self) hc)]
  exact h4.add_sub _

/-- **A path on the right half**, joined with fixed data on the left half. -/
theorem eventually_isPathMap_right {c : Family F' Unit}
    (hc : c.IsRegularIn W' Q' (W'.cylindricalData ρ) 0) {p q : Family F'' Unit}
    {f : (K.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ}
    (hf : IsPathMap σ'' (W''.cylindricalData ρ) p q f) :
    ∀ᶠ i in l, ∀ p' q' : Family F Unit, p'.IsIn W Q 𝒟 → q'.IsIn W Q 𝒟 →
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) p') () c () p () →
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) q') () c () q () →
      p'.IsRegularIn W Q 𝒟 0 ∧ q'.IsRegularIn W Q 𝒟 0 ∧ IsPathMap σ 𝒟 p' q' ((χ i : ℂ) • f ∘ₗ
        Entries.chainMap fun x y => (σ'.number hc.toIsOver univ (limits x y) : ℂ)) := by
  obtain ⟨a, ha', G, rfl⟩ := hf
  obtain ⟨P'', hP'', U'', p₁, q₁, ⟨hp₁, hpp₁, hp⟩, ⟨hq₁, hqq₁, hq⟩, hU, hU'', rfl⟩ :=
    ha'.exists_isRegularOver
  refine (eventually_isPathMap hχ hl hE hE₁ hE₂ hM hL hR hρ₀ hQ hQl hQ₁ hρ hQ' hQ'' h hc𝒟 h𝒟
    (.uniqueProd ℝ (Unit × ℝ) Unit) basisSign_uniqueProd hc.toIsIn hP''
    (hc.isRegularOver le_rfl isOpen_univ isClosed_closure.isCompact fun x z _ _ => by simp) hU''
    (fun t ht => ⟨trivial, hU t ht⟩) hc hc hp₁ hq₁
    (fun t ht => (hp t ht).mono fun m hm => ⟨⟨rfl, rfl⟩, hm⟩) fun t ht => (hq t ht).mono
      fun m hm => ⟨⟨rfl, rfl⟩, hm⟩).mono fun i h1 p' q' hp' hq' hpj hqj => ?_
  have h2 {d : Family F Unit} {e e₁ : Family F'' Unit} (he : e.AgreesAt () e₁ ())
      (hd : (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) d) () c () e ()) :
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) d) () c () e₁ () := by
    obtain ⟨r, hr, hr', h2, h3⟩ := hd
    exact ⟨r, hr, hr', h2, h3.congr he.coincidesAt⟩
  obtain ⟨h3, h4, h5⟩ := h1 p' q' hp' hq' (h2 hpp₁ hpj) (h2 hqq₁ hqj)
  refine ⟨h3, h4, ?_⟩
  rw [homotopy_comp (D'' := N'.orientation.differential) ((comparisonLaws_of_isLateClosed σ' ho₀ hE₁
    hL (isLateClosed_cylindricalData hρ) hρ hQ').comp_chainMap
      (fun N => (ho₀ N).differential_mul_self) hc)]
  exact h5.add_sub _

end Bordism

end FurtherProofs.InstantonKnot
