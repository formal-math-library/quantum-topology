/-
Families of equations between two vertices of a cube of resolutions, on an isometric orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.IsometricFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.SliceGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Rebase
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.FormerFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.KeptComponents
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.FormSigns
import Canon.Lemmas.FurtherProofs.SingularCube.VertexSlice

/-!
# Families of equations between two vertices

The passage between two vertices of a cube of resolutions is isometric to another orbifold with
ends.  The bundle there is that of the singular connections of the two vertices at the ends.  Then
each family of metrics and perturbations on the passage is isomorphic to a family on the other
orbifold, with its limits and its orientations.

## Main definition

* `FurtherProofs.SingularCube.CarriesForms`: the orientations which belong to two-forms
  correspond.

## Main result

* `FurtherProofs.SingularCube.exists_vertexFamily`: **the family**.
-/

open scoped Manifold NNReal Quaternion Topology
open Set Filter Manifold MeasureTheory SingularInstanton
open FurtherProofs.InstantonKnot (ImaginaryForm IsThin Orientation carried fieldForm formMap
  isInvertible_carried productMatrix)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

/-- Operators which are carried over twice. -/
private theorem carried_trans {X Y X' Y' X'' Y'' U W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup X'']
    [NormedSpace ℝ X''] [NormedAddCommGroup Y''] [NormedSpace ℝ Y''] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] (a : X ≃L[ℝ] X') (a' : X' ≃L[ℝ] X'')
    (b : Y ≃L[ℝ] Y') (b' : Y' ≃L[ℝ] Y'') (S : X × U →L[ℝ] Y × W) :
    carried (a.trans a') (b.trans b') S = carried a' b' (carried a b S) := rfl

/-- Operators which are carried over by isomorphisms which commute. -/
private theorem carried_comm {X Y X' Y' U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : X ≃L[ℝ] X'} {b : Y ≃L[ℝ] Y'} {c : X ≃L[ℝ] X}
    {d : Y ≃L[ℝ] Y} {c' : X' ≃L[ℝ] X'} {d' : Y' ≃L[ℝ] Y'} (hc : ∀ x, c' (a x) = a (c x))
    (hd : ∀ y, d' (b y) = b (d y)) (S : X × U →L[ℝ] Y × W) :
    carried a b (carried c d S) = carried c' d' (carried a b S) := by
  have h1 : c.trans a = a.trans c' := ContinuousLinearEquiv.ext (funext fun x => (hc x).symm)
  have h2 : d.trans b = b.trans d' := ContinuousLinearEquiv.ext (funext fun y => (hd y).symm)
  exact congrArg₂ (fun a b => carried a b S) h1 h2

/-- Orientations which an isomorphism of the bundles carries to invariant ones are invariant. -/
private theorem isInvariant_of_carriesSigns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} {B : QuaternionBundle N.frame}
    {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {h : B.IsTurn N.bundle U b} {P : SliceTerm B}
    {hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A}
    {o : N.Signs} {o' : (N.withBundle B P).Signs} (ho : h.CarriesSigns hP o o')
    (ho' : ∀ x, (o' x).IsInvariant) (x) : (o x).IsInvariant := by
  obtain ⟨s, t, rfl⟩ : ∃ s t, x = SliceDatum.limits s t :=
    ⟨x (.inl 0), x (.inr 0), funext fun k => by
      rcases k with k | k
      · rw [Subsingleton.elim k 0]
        rfl
      · rw [Subsingleton.elim k 0]
        rfl⟩
  rintro g z ⟨w, hw⟩ hz hz' p q L hL hi
  obtain rfl : w = _ := hz'
  have hI := h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
    fun _ _ => rfl
  obtain ⟨g', hg⟩ := h.cylinder.exists_boundedGaugeGroup g
  have h1 := h.cylinder.gaugeTransform_carry (QuaternionBundle.inv_mem_gaugeGroup g.1.2)
    (v := fun x => (g'.1.1 x)⁻¹) (fun x => by
      rw [hg, InstantonKnot.map_inv_of_map_mul (h.cylinder.symm_mul x)]) z.1.2
  have h2 := carried_comm (a := hI.transfer.jets) (b := hI.transfer.values ())
    (c := QuaternionBundle.conjugateJets g) (c' := QuaternionBundle.conjugateJets g')
    (d := (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv)
    (d' := (QuaternionBundle.conjugateLp g'.1).toContinuousLinearEquiv)
    (hI.transfer.conjugateJets_jets h.cylinder.symm_mul hg h.cylinder.toForm_variation)
    (hI.transfer.conjugateLp_values h.cylinder.symm_mul hg fun _ _ => rfl) L
  have h4 (w : N.frame.cylinder.FieldSpace {z : Unit × (ℝ × N.Slice → FormSpace) |
      z.2 ∈ N.cylinder.withLimits (SliceDatum.limits s t)}) :=
    (h.carry_mem_withLimits_limits hP).2 w.2
  have h5 := ho s t z ⟨(z.1.1, h.cylinder.carry z.1.2), h4 z⟩ hz rfl hL hi
  have h6 := ho s t ⟨_, hw⟩ ⟨(z.1.1, h.cylinder.carry _), h4 ⟨_, hw⟩⟩
    (QuaternionBundle.isField_gaugeTransform g⁻¹ hz) rfl (Orientation.corner_carried_eq
      (a := QuaternionBundle.conjugateJets g)
      (b := (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv)
      ((N.family Unit).fieldOperator_gaugeTransform g z.1) hL) (isInvertible_carried hi)
  have h7 := ho' (SliceDatum.limits (h.classes hP s) (h.classes hP t)) g'
    ⟨(z.1.1, h.cylinder.carry z.1.2), h4 z⟩ ⟨(z.1.1, h.cylinder.carry _), h4 ⟨_, hw⟩⟩
    (h.cylinder.isField_carry.2 hz) (Prod.ext rfl h1.symm) (Orientation.corner_carried_eq
      (a := hI.transfer.jets) (b := hI.transfer.values ()) (hI.fieldOperator_carry z.1) hL)
      (isInvertible_carried hi)
  have h8 := congrArg ((o' _).sign ⟨(z.1.1, h.cylinder.carry _), h4 ⟨_, hw⟩⟩) h2
  exact (one_mul _).symm.trans (h6.symm.trans (h8.trans (h7.trans (h5.trans (one_mul _)))))

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends S ε}
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Q : Family F Λ} {l₀ : Λ}
  (hG : ∀ x, 0 < W.time x → (Q.metric l₀).toFun x = 1)

/-- Cylindrical families in the frames of the metric for one parameter. -/
private theorem isCylindricalAfter_rebase {c : ℝ} (hc : 0 ≤ c) (hQ : Q.IsCylindricalAfter W c)
    (hs : ∀ l x, IsStraight (((Q.rebase l₀).metric l).toFun x)) :
    (Q.rebase l₀).IsCylindricalAfter (W.stretch le_rfl hG) c := by
  have ht : (W.stretch le_rfl hG).time = W.time := funext fun x => sub_zero _
  have h1 (x : M) (hx : x ∉ Q.core) := Q.metric_eq_one l₀ hx
  refine ⟨hs, fun hx => ht ▸ hQ.time_le hx, fun k => ?_,
    ht ▸ hQ.isLocalOver.stretch Q.isCompact_core h1,
    fun m => ht ▸ (hQ.isLocalOver_localTerm m).stretch Q.isCompact_core h1⟩
  have h2 := W.isSliceTermAfter_stretch le_rfl hG (hQ.isSliceTermAfter k)
  rwa [sub_zero, max_eq_left hc] at h2

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Terms which live on a set, in the frames of another metric. -/
private theorem livesOn_rebase {C : Set M} {τ : (M → FormSpace) → M → FormSpace}
    (h : F.LivesOn C τ) {G : T.Stretch} :
    (F.stretch G).LivesOn C fun A => τ (G.inv.components A) := by
  have h1 {A : M → FormSpace} (hA : (F.stretch G).IsConnection A) :
      F.IsConnection (G.inv.components A) :=
    (F.isConnection_components G).1 ((G.components_components_inv A).symm ▸ hA)
  refine ⟨fun hA hx => h.eq_zero (h1 hA) hx, fun {A B} hA hB hAB => h.congr (h1 hA) (h1 hB)
    fun x hx => ?_⟩
  exact PiLp.ext fun i => by rw [G.inv.components_apply, G.inv.components_apply, hAB hx]

variable [J.Boundaryless]

/-- The family in the frames of its metric for one parameter has the same solutions, limits and
orientations, and these belong to the two-form with the same components. -/
private theorem exists_isomorphism_rebase [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ Λ]
    (hQ : Q.IsCylindrical W)
    (hQ' : (Q.rebase l₀).IsCylindrical (W.stretch le_rfl hG)) :
    ∃ e : ((Q.rebase l₀).problem fun _ _ => ()).Isomorphism (Q.problem fun _ _ => ()),
      (∀ A x, e.field A ∈ W.withLimits x ↔ A ∈ (W.stretch le_rfl hG).withLimits x) ∧
      ∀ {r : κ → ℕ} {d : ∀ k, (S k).CriticalClass → ZMod 2} {o₀ : ∀ k, (S k).Signs}
        {σ : ∀ x, Q.Signs (W.withLimits x)}, W.IsCoherent r d o₀ Q σ →
        ∃ σ' : ∀ x, (Q.rebase l₀).Signs ((W.stretch le_rfl hG).withLimits x),
          (W.stretch le_rfl hG).IsCoherent r d o₀ (Q.rebase l₀) σ' ∧
          (∀ x (z) (z'), z'.1 = e.pairs z.1 → ∀ {p q : ℕ}
            (L : (F.stretch (Q.metric l₀)).imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
              Lp (ImaginaryForm 4) 2 (T.stretch (Q.metric l₀)).volume × (Fin q → ℝ)),
            (σ x).sign z' (carried e.jets (e.values z.1.1) L) = (σ' x).sign z L) ∧
          ∀ {D : ∀ k, (S k).NormalSigns} {w : F.TwoForm} {w' : (F.stretch (Q.metric l₀)).TwoForm}
            {C : Set M} {c : ℝ≥0}, w'.toFun = w.toFun → (∀ k, (D k).Gives (d k) (o₀ k)) →
            W.IsAtEnds (fun k => (D k).unitForm) w → T.IsRoughTwoForm C c w.toFun →
            (∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ C))) →
            (∀ k, (S k).term.IsRegular) → (∀ j k, ε j = ε k → r j = r k → j = k) →
            W.IsOrientedBy D r w σ → (W.stretch le_rfl hG).IsOrientedBy D r w' σ' := by
  have hK := W.isEndSystem.isCompact_le 0
  have h0 (x : M) (hx : x ∉ {x | W.time x ≤ 0}) : (Q.metric l₀).toFun x = 1 := hG x (not_le.1 hx)
  have hI : (F.isEquivalence_stretch hK h0).IsImage (Q.problem fun _ _ => ())
    ((Q.rebase l₀).problem fun _ _ => ()) := Q.isImage_stretch hK h0
  have hj (k : κ) (t : ℝ) (y : (S k).Slice) (_ : 0 < ε k * t) : OpenPartialHomeomorph.refl M
      (((W.stretch le_rfl hG).endAt k).map (t, y)) = (W.endAt k).map (t, y) := by
    refine (W.stretch_map le_rfl hG k (t, y)).trans ?_
    rw [mul_zero, add_zero]
  have hl (l l' : Λ) (x : M) (hx : lift (I := I) x ∈ regular) :
      (F.isEquivalence_stretch hK h0).turn ((Q.rebase l₀).metric l) (Q.metric l) x =
        (F.isEquivalence_stretch hK h0).turn ((Q.rebase l₀).metric l') (Q.metric l') x :=
    (Q.turn_stretch hK h0 l hx).trans (Q.turn_stretch hK h0 l' hx).symm
  let e₁ := (hI.transfer Q.continuous_metric (Q.rebase l₀).continuous_metric).isomorphism
  refine ⟨e₁.symm, fun A x => ?_, fun {r d o₀ σ} hσ => ?_⟩
  · have h1 := (F.isEquivalence_stretch hK h0).carry_mem_withLimits (W := W)
      (W' := W.stretch le_rfl hG) hj (x := x) (A := e₁.symm.field A)
    have h2 : (F.isEquivalence_stretch hK h0).carry (e₁.symm.field A) = A :=
      e₁.field.apply_symm_apply A
    rw [h2] at h1
    exact h1.symm
  · have hm := hI.isMatching_symm (W := W) (W' := W.stretch le_rfl hG) hj hl 0
    refine ⟨hm.signs σ, hm.isCoherent_signs hσ, fun x z z' hz p q L => ?_,
      fun {D w w' C c} hw hD hwW hwC hC hN hr hσw => ?_⟩
    · have h1 : carried e₁.symm.jets (e₁.symm.values z.1.1) L = carried
          (hI.transfer Q.continuous_metric (Q.rebase l₀).continuous_metric).jets.symm
          ((hI.transfer Q.continuous_metric (Q.rebase l₀).continuous_metric).values 0).symm L := by
        rw [← hI.values_eq hl z.1.1 0]
        rfl
      exact congrArg₂ (fun z L => (σ x).sign z L) (Subtype.ext hz) h1
    · exact hσ.isOrientedBy_inFrames hw hG hN hr hD hwW hwC hC hQ ⟨hQ'.1, hQ'.2, hQ'.3⟩ rfl hσw hj
        hl

end Frames

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {v u : P.Crossing → Fin 2} {K₁ K₀ : FloerSlice} {S₁ : VertexSlice X K₁ v}
  {S₀ : VertexSlice X K₀ u}

/-- The critical points of the singular connections are non-degenerate. -/
private theorem isRegular_term {K : FloerSlice} (S : VertexSlice X K u) : S.term.IsRegular :=
  S.isTurn.isBundleMap.isRegular (fun _ A' _ hA' hAA' => (congrArg K.datum.term.function
    (funext fun x => (hAA' x).trans (S.isTurn.carry_apply A' x).symm)).trans
      (S.isCarriedFrom.function_eq A' hA')) K.isRegular

/-- The isomorphism of the bundles of a slice, followed by a gauge transformation. -/
private theorem exists_isTurn (S : VertexSlice X K₀ u) {g : K₀.Space → ℍ[ℝ]}
    (hg : g ∈ S.bundle.gaugeGroup) :
    ∃ (U : K₀.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : K₀.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      (h : K₀.bundle.IsTurn S.bundle U b) (hP : ∀ A, S.bundle.IsConnection A →
        K₀.datum.term.function (h.carry A) = S.term.function A),
      (∀ y q, U y q = g y * S.turn y q * (g y)⁻¹) ∧
      h.classes (N := S.datum) (P := K₀.datum.term) hP = S.classes ∧
      h.CarriesSigns (N := S.datum) (P := K₀.datum.term) hP S.signs K₀.signs ∧
      ∀ {D : S.datum.NormalSigns} {D' : K₀.datum.NormalSigns},
        S.isTurn.CarriesNormalSigns (N := S.datum) (P := K₀.datum.term) S.isCarriedFrom.function_eq
          D D' → h.CarriesNormalSigns (N := S.datum) (P := K₀.datum.term) hP D D' := by
  choose V hV using fun y => exists_forall_eq_mul_mul_inv (hg.2 y)
  have hU (y : K₀.Space) (q : ℍ[ℝ]) : (S.turn y).trans (V y) q = g y * S.turn y q * (g y)⁻¹ :=
    hV y _
  have hs := S.isCarriedFrom.carriesSigns
  obtain ⟨b, h, hP, hc, h1, h2⟩ := S.isTurn.exists_mul_gauge (N := S.datum) (P := K₀.datum.term)
    S.isCarriedFrom.function_eq hg hU
  exact ⟨_, b, h, hP, hU, h1, h2 _ _ (isInvariant_of_carriesSigns hs
    (QuaternionBundle.Ends.IsCoherent.isInvariant K₀.isCoherent)) hs,
      fun hD => hD.of_gauge (isRegular_term S) h hP hg hU hc⟩

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N] [T2Space N]
  [SigmaCompactSpace N] [OrbifoldSpace I' N] [MeasurableSpace N] [BorelSpace N]
  {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}

variable (S₁ S₀) in
/-- Orientations `σ` over a passage which belong to a two-form correspond to orientations `σ'` over
an orbifold with the singular connections of the vertices at its ends, which belong to a two-form
there.  The two-forms correspond along the map `j` in frames which differ by `B`. -/
def CarriesForms (W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit))
    (Z : F'.Cobordism (fun _ : Fin 1 => S₁.datum) fun _ : Fin 1 => S₀.datum) (j : M → N)
    (B : M → Matrix (Fin 4) (Fin 4) ℝ) {Q : Family F Λ} {Q' : Family F' Λ}
    (σ : ∀ x, Q.Signs (W.withLimits x))
    (σ' : ∀ x, Q'.Signs (QuaternionBundle.Ends.withLimits Z x)) : Prop :=
  ∀ {D₁ : S₁.datum.NormalSigns} {D₀ : S₀.datum.NormalSigns} {D₁' : K₁.datum.NormalSigns}
    {D₀' : K₀.datum.NormalSigns} {w : F.TwoForm} {w' : F'.TwoForm} {C : Set M} {c : ℝ≥0},
    D₁.Gives (fun s => K₁.degree (S₁.classes s)) S₁.signs →
    D₀.Gives (fun s => K₀.degree (S₀.classes s)) S₀.signs →
    K₁.HasNormalSigns D₁' → K₀.HasNormalSigns D₀' →
    S₁.isTurn.CarriesNormalSigns (N := S₁.datum) (P := K₁.datum.term) S₁.isCarriedFrom.function_eq
      D₁ D₁' →
    S₀.isTurn.CarriesNormalSigns (N := S₀.datum) (P := K₀.datum.term) S₀.isCarriedFrom.function_eq
      D₀ D₀' →
    W.IsAtEnds (fun k => (Passage.wallSigns D₁' D₀' k).unitForm) w →
    QuaternionBundle.Ends.IsAtEnds Z (fun | .inl _ => D₁.unitForm | .inr _ => D₀.unitForm) w' →
    T.IsRoughTwoForm C c w.toFun →
    (∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ C))) →
    (∀ᵐ x ∂T.volume, productMatrix (fieldForm (w.toFun x)) * B x =
      B x * productMatrix (fieldForm (w'.toFun (j x)))) →
    W.IsOrientedBy (Passage.wallSigns D₁' D₀') (fun _ => 0) w σ →
    QuaternionBundle.Ends.IsOrientedBy Z (LongNeck.bothSigns (fun _ => D₁) fun _ => D₀) (fun _ => 0)
      w' σ'

/-- Families between two vertices on an isometric orbifold. -/
private theorem exists_family_of_isIsometry
    (W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit))
    (Z : F'.Cobordism (fun _ : Fin 1 => S₁.datum) fun _ : Fin 1 => S₀.datum) {a c r : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) {Q : Family F Λ} (hQ : Q.IsCylindricalAfter W c) {j : M ≃ₜ N}
    (hj : T.IsIsometry T' j.toOpenPartialHomeomorph) {C O : Set M} (hC : IsCompact C)
    (hjC : T.IsIdentification T' (j.toOpenPartialHomeomorph.restr Cᶜ))
    (hj₁ : ∀ t y, t < 0 → j ((W.endAt (.inl ())).map (t, y)) = (Z.endAt (.inl 0)).map (t - a, y))
    (hj₀ : ∀ t y, 0 < t → j ((W.endAt (.inr ())).map (t, y)) = (Z.endAt (.inr 0)).map (t + a, y))
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F.toMetricBundle.IsCovered F'.toMetricBundle j.toOpenPartialHomeomorph U)
    (hU₁ : ∀ t y, t < -r → lift ((W.endAt (.inl ())).map (t, y)) ∈ (regular : Set (Cover I M)) →
      U ((W.endAt (.inl ())).map (t, y)) = S₁.turn y)
    {g : K₀.Space → ℍ[ℝ]} (hg : g ∈ S₀.bundle.gaugeGroup)
    (hU₀ : ∀ t y, r < t → lift ((W.endAt (.inr ())).map (t, y)) ∈ (regular : Set (Cover I M)) →
      ∀ q, U ((W.endAt (.inr ())).map (t, y)) q = g y * S₀.turn y q * (g y)⁻¹)
    (hO : IsOpen O) (hCO : C ⊆ O) (hCW : ∀ x ∈ C, W.time x ≤ 0)
    (hQf : F.LivesOn Oᶜ Q.fixedTerm.toFun) (hQt : ∀ l, F.LivesOn Oᶜ (Q.term l))
    (hQO : ∀ x ∈ O, ∀ l, (Q.metric l).toFun x = 1) {l₀ : Λ} (hl₀ : ∀ x, (Q.metric l₀).toFun x = 1) :
    ∃ (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (B : M → Matrix (Fin 4) (Fin 4) ℝ) (b : M → FormSpace)
      (Q' : Family F' Λ) (e : (Q'.problem fun _ _ => ()).Isomorphism (Q.problem fun _ _ => ())),
      F.IsBundleMap F' j.toOpenPartialHomeomorph V B b ∧
      (∀ x ∉ C, B x = 1) ∧ (∀ x, lift x ∈ (regular : Set (Cover I M)) → V x = U x) ∧
      Q'.IsCylindrical Z ∧ (∀ l x, (Q'.metric l).toFun (j x) = (Q.metric l).toFun x) ∧
      (∀ A x, e.field A x = formMap (B x) ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j x)) + b x) ∧
      (∀ l A, F'.IsConnection A → ∀ x, Q.term l (e.field A) x =
        formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q'.term l A (j x))) ∧
      (∀ (A) (x₁ : S₁.datum.CriticalClass) (x₀ : S₀.datum.CriticalClass),
        e.field A ∈ W.withLimits (limits (fun _ => S₁.classes x₁) fun _ => S₀.classes x₀) ↔
          A ∈ Z.between (fun _ => x₁) fun _ => x₀) ∧
      ∀ {σ : ∀ x, Q.Signs (W.withLimits x)},
        W.IsCoherent (Sum.elim (fun _ => 0) fun _ => 0)
          (fun e => (Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) e).degree)
          (fun e => (Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) e).signs) Q σ →
        ∃ σ' : ∀ x, Q'.Signs (QuaternionBundle.Ends.withLimits Z x),
          QuaternionBundle.Ends.IsCoherent Z (Sum.elim (fun _ => 0) fun _ => 0) (fun
            | .inl _ => fun s => K₁.degree (S₁.classes s)
            | .inr _ => fun s => K₀.degree (S₀.classes s)) (fun
            | .inl _ => S₁.signs
            | .inr _ => S₀.signs) Q' σ' ∧
          (∀ x₁ x₀, e.IsTurned (σ' fun
            | .inl _ => x₁
            | .inr _ => x₀) (σ (limits (fun _ => S₁.classes x₁) fun _ => S₀.classes x₀)) 1) ∧
          CarriesForms S₁ S₀ W Z j B σ σ' := by
  obtain ⟨U₀, b₀, h₀, hP₀, hU₀', hc₀, hs₀, hn₀⟩ := exists_isTurn S₀ hg
  -- the slices of the two ends
  let S : Fin 1 ⊕ Fin 1 → SliceDatum (𝓡 3) := Sum.elim (fun _ => S₁.datum) fun _ => S₀.datum
  let B : ∀ k, QuaternionBundle (S k).frame := Sum.rec (fun _ => K₁.bundle) fun _ => K₀.bundle
  let P₀ : ∀ k, SliceTerm (B k) := Sum.rec (fun _ => K₁.datum.term) fun _ => K₀.datum.term
  let V : ∀ k, (S k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := Sum.rec (fun _ => S₁.turn) fun _ => U₀
  let b : ∀ k, (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := Sum.rec (fun _ => S₁.form) fun _ => b₀
  have hV : ∀ k, (B k).IsTurn (S k).bundle (V k) (b k) := Sum.rec (fun _ => S₁.isTurn) fun _ => h₀
  have hPV : ∀ k A, (S k).bundle.IsConnection A →
      (P₀ k).function ((hV k).carry A) = (S k).term.function A :=
    Sum.rec (fun _ => S₁.isCarriedFrom.function_eq) fun _ => hP₀
  let ε : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => -1) fun _ => 1
  let β : Fin 1 ⊕ Fin 1 ≃ Unit ⊕ Unit := (Equiv.ofUnique _ _).sumCongr (Equiv.ofUnique _ _)
  obtain ⟨W₂, hW₂⟩ := W.exists_isReindexed
    (N' := fun k => (S k).withBundle (B k) (P₀ k)) (ε' := ε) β
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hm₁ (t : ℝ) (y : K₁.Space) :
      (W₂.endAt (.inl 0)).map (t, y) = (W.endAt (.inl ())).map (t, y) :=
    congrArg (fun e : F.EndAt K₁.datum (-1) => e.map (t, y)) (eq_of_heq (hW₂.endAt_heq (.inl 0)))
  have hm₀ (t : ℝ) (y : K₀.Space) :
      (W₂.endAt (.inr 0)).map (t, y) = (W.endAt (.inr ())).map (t, y) :=
    congrArg (fun e : F.EndAt K₀.datum 1 => e.map (t, y)) (eq_of_heq (hW₂.endAt_heq (.inr 0)))
  have hjW : ∀ k t y, 0 < ε k * t → j ((W₂.endAt k).map (t, y)) =
      ((QuaternionBundle.Ends.late Z ha).endAt k).map (t, y) := by
    rintro (k | k) t y ht
    · obtain rfl := Subsingleton.elim 0 k
      exact (congrArg j (hm₁ t y)).trans ((hj₁ t y (neg_pos.1 (ht.trans_eq (neg_one_mul t)))).trans
        (congrArg (fun t => (Z.endAt (.inl 0)).map (t, y)) (show t - a = t + -1 * a by ring)))
    · obtain rfl := Subsingleton.elim 0 k
      exact (congrArg j (hm₀ t y)).trans ((hj₀ t y (ht.trans_eq (one_mul t))).trans
        (congrArg (fun t => (Z.endAt (.inr 0)).map (t, y)) (show t + a = t + 1 * a by ring)))
  have hUV : ∀ k t y, max r 0 < ε k * t →
      lift ((W₂.endAt k).map (t, y)) ∈ (regular : Set (Cover I M)) →
        U ((W₂.endAt k).map (t, y)) = V k y := by
    have hr {x x' : M} (h : x = x') (hx : lift x ∈ (regular : Set (Cover I M))) :
        lift x' ∈ (regular : Set (Cover I M)) := h ▸ hx
    rintro (k | k) t y ht hx
    · obtain rfl := Subsingleton.elim 0 k
      have h1 : r < -t := (max_lt_iff.1 (ht.trans_eq (neg_one_mul t))).1
      exact (congrArg U (hm₁ t y)).trans (hU₁ t y (lt_neg.1 h1) (hr (hm₁ t y) hx))
    · obtain rfl := Subsingleton.elim 0 k
      have h1 : r < t := (max_lt_iff.1 (ht.trans_eq (one_mul t))).1
      exact (congrArg U (hm₀ t y)).trans (LinearIsometryEquiv.ext fun q =>
        (hU₀ t y h1 (hr (hm₀ t y) hx) q).trans (hU₀' y q).symm)
  have hCt (x : M) (hx : x ∈ C) : x ∉ Oᶜ ∧ W₂.time x ≤ 0 :=
    ⟨not_not.2 (hCO hx), hW₂.time_eq ▸ hCW x hx⟩
  obtain ⟨V', D, d, Q', e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_isomorphicFamily W₂ (QuaternionBundle.Ends.late Z ha) hV hPV hC hj hjC hmul hU hjW
      (le_max_right r 0) hUV hc (hW₂.isCylindricalAfter hQ) hO.isClosed_compl hCt hQf hQt
        fun x hx => mem_of_superset (hO.mem_nhds (hCO hx)) hQO
  have hx (x₁ : S₁.datum.CriticalClass) (x₀ : S₀.datum.CriticalClass) (k : Fin 1 ⊕ Fin 1) :
      HEq ((hV k).classes (hPV k) ((fun
          | .inl _ => x₁
          | .inr _ => x₀ : ∀ k, (S k).CriticalClass) k))
        (limits (fun _ : Unit => S₁.classes x₁) (fun _ : Unit => S₀.classes x₀) (β k)) := by
    rcases k with k | k
    · exact HEq.rfl
    · exact heq_of_eq (congrArg (fun e => e x₀) hc₀)
  refine ⟨V', D, d, Q', e, h1, h2, h3, h4.of_late ha, h5, h6, h7, fun A x₁ x₀ => ?_,
    fun {σ} hσ => ?_⟩
  · rw [← hW₂.withLimits_eq (hx x₁ x₀)]
    refine (h8 A _).trans ?_
    rw [(QuaternionBundle.Ends.isShift_late Z ha).withLimits_eq]
    exact iff_of_eq (congrArg (A ∈ QuaternionBundle.Ends.withLimits Z ·)
      (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  · let δ : ∀ k, (S k).CriticalClass → ZMod 2 := fun
      | .inl _ => fun s => K₁.degree (S₁.classes s)
      | .inr _ => fun s => K₀.degree (S₀.classes s)
    let o : ∀ k, (S k).Signs := fun
      | .inl _ => S₁.signs
      | .inr _ => S₀.signs
    let o' : ∀ k, ((S k).withBundle (B k) (P₀ k)).Signs := Sum.rec (fun _ => K₁.signs) fun _ =>
      K₀.signs
    have ho : ∀ k, (hV k).CarriesSigns (hPV k) (o k) (o' k) :=
      Sum.rec (fun _ => S₁.isCarriedFrom.carriesSigns) fun _ => hs₀
    have hδ : ∀ k, HEq (fun s => δ k (((hV k).classes (hPV k)).symm s))
        ((Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) (β k)).degree) := by
      rintro (k | k)
      · exact heq_of_eq (funext fun s => congrArg K₁.degree (S₁.classes.apply_symm_apply s))
      · refine heq_of_eq (funext fun s => congrArg K₀.degree ?_)
        exact (DFunLike.congr_fun hc₀.symm _).trans ((h₀.classes hP₀).apply_symm_apply s)
    have h10 := hW₂.isCoherent (r' := Sum.elim (fun _ => 0) fun _ => 0) (o₀' := o')
      (Sum.rec (fun _ => rfl) fun _ => rfl) hδ (Sum.rec (fun _ => .rfl) fun _ => .rfl) hσ
    obtain ⟨σ₂, hσ₂, hσ₂', hσ₃⟩ := h9 ho h10
    refine ⟨(QuaternionBundle.Ends.isShift_late Z ha).symm.signs σ₂, ?_, fun x₁ x₀ => ?_,
      fun {D₁ D₀ D₁' D₀' w w' _ _} hD₁ hD₀ _ _ hDD₁ hDD₀ hw hw' _ _ hww' hσw => ?_⟩
    · have h11 := hσ₂.of_late ha
      exact h11
    · intro z z' hz hzz' p q L hL hi
      let x : ∀ k, (S k).CriticalClass := fun
        | .inl _ => x₁
        | .inr _ => x₀
      have h11 := ((QuaternionBundle.Ends.isShift_late Z ha).withLimits_eq x).superset z.2
      have h12 := hσ₂' x ⟨z.1, h11⟩ ⟨e.pairs z.1, (h8 _ x).2 h11⟩ hz rfl hL hi
      have key {y y' : ∀ k, (slice (fun _ : Unit => K₁) (fun _ : Unit => K₀) k).CriticalClass}
          (hy : y = y') {w w'} (hw : w.1 = w'.1) :
          (σ y).sign w (carried e.jets (e.values z.1.1) L) =
            (σ y').sign w' (carried e.jets (e.values z.1.1) L) := by
        subst hy
        exact congrArg (fun w => (σ y).sign w _) (Subtype.ext hw)
      exact (key (hW₂.limits_eq (hx x₁ x₀)).symm hzz').trans h12
    · let s : ∀ k, (S k).NormalSigns := Sum.rec (fun _ => D₁) fun _ => D₀
      let s' : ∀ k, ((S k).withBundle (B k) (P₀ k)).NormalSigns :=
        Sum.rec (fun _ => D₁') fun _ => D₀'
      have hw₂ : (QuaternionBundle.Ends.late Z ha).IsAtEnds (fun k => (s k).unitForm) w' := by
        obtain ⟨R, hR⟩ := (QuaternionBundle.Ends.isShift_late Z ha).isAtEnds hw'
        exact ⟨R, Sum.rec (fun k => hR (.inl k)) fun k => hR (.inr k)⟩
      have h11 := hσ₃ (s := s) (s' := s') (w := w) (Sum.rec (fun _ => hD₁) fun _ => hD₀)
        (Sum.rec (fun _ => hDD₁) fun _ => hn₀ hDD₀) hw₂ hl₀ hww'
        (Sum.rec (fun _ => isRegular_term S₁) fun _ => isRegular_term S₀)
        (by rintro (j | j) (k | k) <;> norm_num [ε, Subsingleton.elim j k])
        (hW₂.isOrientedBy (Sum.rec (fun _ => .rfl) fun _ => .rfl)
          (Sum.rec (fun _ => rfl) fun _ => rfl) hσw)
      have h12 := (QuaternionBundle.Ends.isShift_late Z ha).symm.isOrientedBy h11
      have h13 : s = LongNeck.bothSigns (fun _ => D₁) fun _ => D₀ :=
        funext (Sum.rec (fun _ => rfl) fun _ => rfl)
      have h14 : (Sum.elim (fun _ => 0) fun _ => 0 : Fin 1 ⊕ Fin 1 → ℕ) = fun _ => 0 :=
        funext (Sum.rec (fun _ => rfl) fun _ => rfl)
      exact h13 ▸ h14 ▸ h12

/-- **Families between two vertices** on an isometric orbifold, whose ends begin earlier by the time
`a`, with the bundles of singular connections at the ends.  The isometry is that to the metric of
the family for the parameter `l₀`. -/
theorem exists_vertexFamily
    (W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit))
    (Z : F'.Cobordism (fun _ : Fin 1 => S₁.datum) fun _ : Fin 1 => S₀.datum) {a c r : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) {Q : Family F Λ} (hQ : Q.IsCylindricalAfter W c) (l₀ : Λ)
    (hQW : ∀ l x, 0 < W.time x → (Q.metric l).toFun x = 1)
    (hs : ∀ l x, IsStraight (((Q.rebase l₀).metric l).toFun x)) {j : M ≃ₜ N}
    (hj : (T.stretch (Q.metric l₀)).IsIsometry T' j.toOpenPartialHomeomorph) {C O : Set M}
    (hC : IsCompact C) (hjC : (T.stretch (Q.metric l₀)).IsIdentification T'
      (j.toOpenPartialHomeomorph.restr Cᶜ))
    (hj₁ : ∀ t y, t < 0 → j ((W.endAt (.inl ())).map (t, y)) = (Z.endAt (.inl 0)).map (t - a, y))
    (hj₀ : ∀ t y, 0 < t → j ((W.endAt (.inr ())).map (t, y)) = (Z.endAt (.inr 0)).map (t + a, y))
    -- the isomorphism of the bundles
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : (F.stretch (Q.metric l₀)).IsCovered F'.toMetricBundle j.toOpenPartialHomeomorph U)
    (hU₁ : ∀ t y, t < -r → lift ((W.endAt (.inl ())).map (t, y)) ∈ (regular : Set (Cover I M)) →
      U ((W.endAt (.inl ())).map (t, y)) = S₁.turn y)
    {g : K₀.Space → ℍ[ℝ]} (hg : g ∈ S₀.bundle.gaugeGroup)
    (hU₀ : ∀ t y, r < t → lift ((W.endAt (.inr ())).map (t, y)) ∈ (regular : Set (Cover I M)) →
      ∀ q, U ((W.endAt (.inr ())).map (t, y)) q = g y * S₀.turn y q * (g y)⁻¹)
    -- the terms
    (hO : IsOpen O) (hCO : C ⊆ O) (hCW : ∀ x ∈ C, W.time x ≤ 0)
    (hQf : F.LivesOn Oᶜ Q.fixedTerm.toFun) (hQt : ∀ l, F.LivesOn Oᶜ (Q.term l))
    (hQO : ∀ x ∈ O, ∀ l, (Q.metric l).toFun x = 1) :
    ∃ (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (B : M → Matrix (Fin 4) (Fin 4) ℝ) (b : M → FormSpace)
      (Q' : Family F' Λ) (e : (Q'.problem fun _ _ => ()).Isomorphism (Q.problem fun _ _ => ())),
      (F.stretch (Q.metric l₀)).IsBundleMap F' j.toOpenPartialHomeomorph V B b ∧
      (∀ x ∉ C, B x = 1) ∧ (∀ x, lift x ∈ (regular : Set (Cover I M)) → V x = U x) ∧
      Q'.IsCylindrical Z ∧
      (∀ l x, (Q'.metric l).toFun (j x) = ((Q.rebase l₀).metric l).toFun x) ∧
      (∀ l A, F'.IsConnection A → ∀ x, (Q.rebase l₀).term l (fun y =>
          formMap (B y) ((V y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j y)) + b y) x =
        formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q'.term l A (j x))) ∧
      (∀ (A) (x₁ : S₁.datum.CriticalClass) (x₀ : S₀.datum.CriticalClass),
        e.field A ∈ W.withLimits (limits (fun _ => S₁.classes x₁) fun _ => S₀.classes x₀) ↔
          A ∈ Z.between (fun _ => x₁) fun _ => x₀) ∧
      ∀ {σ : ∀ x, Q.Signs (W.withLimits x)},
        W.IsCoherent (Sum.elim (fun _ => 0) fun _ => 0)
          (fun e => (Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) e).degree)
          (fun e => (Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) e).signs) Q σ →
        ∃ σ' : ∀ x, Q'.Signs (QuaternionBundle.Ends.withLimits Z x),
          QuaternionBundle.Ends.IsCoherent Z (Sum.elim (fun _ => 0) fun _ => 0) (fun
            | .inl _ => fun s => K₁.degree (S₁.classes s)
            | .inr _ => fun s => K₀.degree (S₀.classes s)) (fun
            | .inl _ => S₁.signs
            | .inr _ => S₀.signs) Q' σ' ∧
          (∀ x₁ x₀, e.IsTurned (σ' fun
            | .inl _ => x₁
            | .inr _ => x₀) (σ (limits (fun _ => S₁.classes x₁) fun _ => S₀.classes x₀)) 1) ∧
          CarriesForms S₁ S₀ W Z j B σ σ' := by
  have hQ' := isCylindricalAfter_rebase (hQW l₀) hc hQ hs
  obtain ⟨e₀, he₀, hσ₀⟩ := exists_isomorphism_rebase (hQW l₀) hQ.isCylindrical hQ'.isCylindrical
  have hm (k : Unit ⊕ Unit) (p : ℝ × (slice (fun _ : Unit => K₁) (fun _ : Unit => K₀) k).Slice) :
      ((W.stretch le_rfl (hQW l₀)).endAt k).map p = (W.endAt k).map p := by
    refine (W.stretch_map le_rfl (hQW l₀) k p).trans ?_
    rw [mul_zero, add_zero]
  obtain ⟨V, B, b, Q', e₁, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_family_of_isIsometry
    (W.stretch le_rfl (hQW l₀)) Z ha hc hQ' hj hC hjC
    (fun t y ht => (congrArg j (hm _ _)).trans (hj₁ t y ht))
    (fun t y ht => (congrArg j (hm _ _)).trans (hj₀ t y ht)) hmul hU
    (fun t y ht hx => by rw [hm] at hx ⊢; exact hU₁ t y ht hx) hg
    (fun t y ht hx => by rw [hm] at hx ⊢; exact hU₀ t y ht hx) hO hCO
    (fun x hx => (sub_zero (W.time x)).trans_le (hCW x hx)) (livesOn_rebase hQf)
    (fun l => livesOn_rebase (hQt l)) (fun x hx l =>
      MetricFrame.Stretch.relative_toFun_eq_one _ _ ((hQO x hx l).trans (hQO x hx l₀).symm))
    (Q.rebase_metric_self (l₀ := l₀))
  refine ⟨V, B, b, Q', e₁.trans e₀, h1, h2, h3, h4, h5, fun l A hA x => ?_,
    fun A x₁ x₀ => (he₀ _ _).trans (h8 A x₁ x₀), fun {σ} hσ => ?_⟩
  · exact (congrFun (congrArg ((Q.rebase l₀).term l) (funext fun y => (h6 A y).symm)) x).trans
      (h7 l A hA x)
  · obtain ⟨σ₁, hσ₁, hσ₁', hσf⟩ := hσ₀ hσ
    obtain ⟨σ₂, hσ₂, hσ₂', hσf'⟩ := h9 hσ₁
    refine ⟨σ₂, hσ₂, fun x₁ x₀ z z' hz hzz' p q L hL hi => ?_,
      fun {D₁ D₀ D₁' D₀' w w' S c'} hD₁ hD₀ hD₁' hD₀' hDD₁ hDD₀ hw hw' hwS hS hww' hσw => ?_⟩
    · have h10 : e₀.field (e₁.field z.1.2) ∈
          W.withLimits (limits (fun _ => S₁.classes x₁) fun _ => S₀.classes x₀) := by
        have h10 := z'.2
        rwa [hzz'] at h10
      have h11 := hσ₂' x₁ x₀ z ⟨e₁.pairs z.1, (he₀ _ _).1 h10⟩ hz rfl hL hi
      have h12 := hσ₁' _ ⟨e₁.pairs z.1, (he₀ _ _).1 h10⟩ z' hzz'
        (carried e₁.jets (e₁.values z.1.1) L)
      exact (congrArg ((σ _).sign z') (carried_trans e₁.jets e₀.jets (e₁.values z.1.1)
        (e₀.values z.1.1) L)).trans (h12.trans h11)
    · have hK := W.isEndSystem.isCompact_le 0
      have h0 (x : M) (hx : x ∉ {x | W.time x ≤ 0}) := hQW l₀ x (not_le.1 hx)
      obtain ⟨v, hv⟩ := QuaternionBundle.TwoForm.exists_stretch hwS hS hK h0
      obtain ⟨c₁, hc₁⟩ := hwS.exists_stretch w.norm_eq_one hK h0
      have h10 : (Sum.elim (fun _ => 0) fun _ => 0 : Unit ⊕ Unit → ℕ) = fun _ => 0 :=
        funext (Sum.rec (fun _ => rfl) fun _ => rfl)
      have h11 := hσf (D := Passage.wallSigns D₁' D₀') hv (Sum.rec (fun _ => hD₁') fun _ => hD₀') hw
        hwS hS (Sum.rec (fun _ => K₁.isRegular) fun _ => K₀.isRegular)
        (by rintro (_ | _) (_ | _) <;> norm_num [endSign]) (h10 ▸ hσw)
      have h12 : ∀ᵐ x ∂T.volume, productMatrix (fieldForm (v.toFun x)) * B x =
          B x * productMatrix (fieldForm (w'.toFun (j x))) := hv ▸ hww'
      exact hσf' hD₁ hD₀ hD₁' hD₀' hDD₁ hDD₀ (hw.inFrames hv (hQW l₀)) hw' (hv ▸ hc₁)
        (MetricFrame.isThin_stretch hS hK h0) (((F.isEquivalence_stretch hK h0).ae_iff _).2 h12)
        (h10 ▸ h11)

end FurtherProofs.SingularCube
