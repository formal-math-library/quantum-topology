import Canon.Lemmas.Anyon.MeasurementOnly.RowExchange
import Canon.Lemmas.Anyon.MeasurementOnly.Simulability
import Canon.Lemmas.Links.Proofs.Anyon.ProtocolCarries

/-!
# Operations simulated by measurements

The charges of computational anyons on a line are measured together with those of prepared pairs.
An operation is simulated when some adaptive protocol of such measurements carries it out up to a
phase. This is said in two ways: by the probabilities and the final states of the protocol, started
in every unit state of the anyons, for any layout of the pairs on the line, and by identities
between morphisms, for pairs in front of the anyons. The two agree, for all unitary operations, and
so they agree for braids.

## Main results

* `Published.Links.MeasurementSimulation.isMeasurementSimulable_iff`: unitary operations.
* `Published.Links.MeasurementSimulation.simulatesBraid_iff`: braids.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon

namespace Published.Links.MeasurementSimulation

open TensorCat.Measurement (strands Frame Pairwise Carried Carries Simulable pairStrands prep
  atFirst pairFirst)

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism between products of charges, read between the products of the same strands. -/
def toStrands {l m : List C} (g : chargeTensor l ⟶ chargeTensor m) : strands l ⟶ strands m :=
  eqToHom (chargeTensor_eq_strands l).symm ≫ g ≫ eqToHom (chargeTensor_eq_strands m)

/-- The transport respects composition. -/
theorem toStrands_comp {l m n : List C} (f : chargeTensor l ⟶ chargeTensor m)
    (g : chargeTensor m ⟶ chargeTensor n) :
    toStrands (f ≫ g) = toStrands f ≫ toStrands g := by
  simp [toStrands]

/-- The transport fixes identities. -/
theorem toStrands_id (l : List C) : toStrands (𝟙 (chargeTensor l)) = 𝟙 (strands l) := by
  simp [toStrands]

/-- The transport commutes with a further strand in front. -/
theorem toStrands_whiskerLeft (a : C) {l m : List C} (f : chargeTensor l ⟶ chargeTensor m) :
    toStrands (l := a :: l) (m := a :: m) (a ◁ f) = a ◁ toStrands f := by
  simp [toStrands, whiskerLeft_eqToHom, chargeTensor]

/-- Creating a pair in front is natural in equalities of tails. -/
theorem eqToHom_pairFirst_eqToHom {a c X Y : C} (u : 𝟙_ C ⟶ a ⊗ c) (h : X = Y) :
    eqToHom h.symm ≫ pairFirst u X ≫ eqToHom (congrArg (fun W => a ⊗ c ⊗ W) h) =
      pairFirst u Y := by
  subst h
  simp

/-- The transport commutes with a pair created in front. -/
theorem toStrands_pairFirst {a c : C} (u : 𝟙_ C ⟶ a ⊗ c) (l : List C) :
    toStrands (l := l) (m := a :: c :: l) (pairFirst u (chargeTensor l)) =
      pairFirst u (strands l) :=
  eqToHom_pairFirst_eqToHom u (chargeTensor_eq_strands l)

variable [BraidedCategory C]

/-- A strand slides over prepared pairs: some crossings carry the pairs created behind the strand
`x` to the pairs created in front of it. -/
theorem exists_frame_whiskerLeft_prep (x : C) (m : List C) :
    ∀ ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b)),
      ∃ f : strands (x :: pairStrands ps m) ⟶ strands (pairStrands ps (x :: m)),
        Frame (x :: pairStrands ps m) (pairStrands ps (x :: m)) f ∧
          x ◁ prep ps m ≫ f = prep ps (x :: m)
  | [] => ⟨𝟙 _, Frame.id _, by simp [prep]⟩
  | ⟨a, c, u⟩ :: ps => by
    obtain ⟨f, hf, he⟩ := exists_frame_whiskerLeft_prep x m ps
    refine ⟨atFirst (β_ x a).hom (c ⊗ strands (pairStrands ps m)) ≫
      (a ◁ atFirst (β_ x c).hom (strands (pairStrands ps m))) ≫ a ◁ c ◁ f,
      (Frame.cross x a (c :: pairStrands ps m)).comp
        (((Frame.cross x c (pairStrands ps m)).cons a).comp ((hf.cons c).cons a)), ?_⟩
    calc x ◁ (prep ps m ≫ pairFirst u (strands (pairStrands ps m))) ≫ _
        = x ◁ prep ps m ≫ (x ◁ pairFirst u (strands (pairStrands ps m)) ≫
            atFirst (β_ x a).hom (c ⊗ strands (pairStrands ps m)) ≫
              a ◁ atFirst (β_ x c).hom (strands (pairStrands ps m))) ≫ a ◁ c ◁ f := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (x ◁ prep ps m ≫ f) ≫ pairFirst u _ := by
          rw [TensorCat.Measurement.slide_braiding, Category.assoc,
            TensorCat.Measurement.pairFirst_naturality]
      _ = _ := by rw [he]; rfl

end Strands

section Charges

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

omit [IsFusion ℂ C] [IsCStarFusion C] in
/-- The transport commutes with the adjoint. -/
theorem dagger_toStrands {l m : List C} (f : chargeTensor l ⟶ chargeTensor m) :
    dagger (toStrands f) = toStrands (dagger f) := by
  simp [toStrands, dagger_comp, DaggerCategory.dagger_eqToHom]

omit [DaggerCategory C] [IsCStarFusion C] in
/-- Creating a pair in front is linear in the state of the pair. -/
theorem pairFirst_smul {a c : C} (r : ℂ) (u : 𝟙_ C ⟶ a ⊗ c) (X : C) :
    pairFirst (r • u) X = r • pairFirst u X := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  simp [pairFirst, MonoidalLinear.smul_whiskerRight]

variable [BraidedCategory C]

/-- The standard measurement of two neighbours is a pairwise measurement of the strands. -/
theorem pairwise_adjacentProj : ∀ (i : ℕ) (l : List C), i + 1 < l.length →
    Pairwise (fun a c (z : SimpleClass C) => chargeProj z (a ⊗ c)) l
      fun z => toStrands (adjacentProj z i l)
  | 0, a :: c :: l, _ => by
    have h := Pairwise.head (P := fun a c (z : SimpleClass C) => chargeProj z (a ⊗ c)) a c l
    convert h using 2
    exact atFirst_eqToHom (chargeProj _ (a ⊗ c)) (chargeTensor_eq_strands l).symm
  | 0, [_], h | 0, [], h | _ + 1, [], h => absurd h (by simp)
  | i + 1, a :: l, h => by
    have ih := (pairwise_adjacentProj i l (by simpa using h)).cons a
    convert ih using 2
    exact toStrands_whiskerLeft a _

variable [IsUnitaryBraidedFusion C]

/-- The measurement along a curve is a pairwise measurement of the strands. -/
theorem pairwise_curveProj {N : ℕ} (γ : PairCurve N) (x : Fin N → C) :
    Pairwise (fun a c (z : SimpleClass C) => chargeProj z (a ⊗ c)) (List.ofFn x)
      fun z => toStrands (curveProj z γ x) := by
  have hA : Acts γ.1 ⟨List.ofFn fun i => x (Braid.BraidGroup.toPerm N γ.1 i), List.length_ofFn⟩
      ⟨List.ofFn x, List.length_ofFn⟩ (braidMor γ.1 _ x fun _ => rfl) :=
    fun u φ => lineAction_mk γ.1 _ x (fun _ => rfl) φ
  have h := (pairwise_adjacentProj γ.2.val
    (List.ofFn fun i => x (Braid.BraidGroup.toPerm N γ.1 i))
    (by have := γ.2.isLt; simp; omega)).frame hA.frame
  convert h using 2
  rw [curveProj, toStrands_comp, toStrands_comp, ← dagger_braidMor γ.1 _ x (fun _ => rfl),
    ← dagger_toStrands]
  rfl

/-- Some crossings carry the preparation of a layout to the preparation of its pairs in front of its
computational anyons, up to a phase. -/
theorem exists_frame_prepare : ∀ l : List (Slot C), ∃ (qs : List (PairData C)) (c : ℂ)
    (f : strands (allCharges l) ⟶
      strands (pairStrands (qs.map PairData.state) (computationalCharges l))),
    (qs.map fun q => q.1) = ancillaryCharges l ∧ ‖c‖ = 1 ∧
      Frame (allCharges l) (pairStrands (qs.map PairData.state) (computationalCharges l)) f ∧
        toStrands (prepare l) ≫ f = c • prep (qs.map PairData.state) (computationalCharges l)
  | [] => ⟨[], 1, 𝟙 _, rfl, norm_one, Frame.id _, by
      rw [one_smul]
      exact (Category.comp_id _).trans (toStrands_id [])⟩
  | .anyon (x := x) _ :: l => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    obtain ⟨qs, c, f, hqs, hc, hf, he⟩ := exists_frame_prepare l
    obtain ⟨g, hg, hge⟩ := exists_frame_whiskerLeft_prep x (computationalCharges l)
      (qs.map PairData.state)
    refine ⟨qs, c, x ◁ f ≫ g, hqs, hc, (hf.cons x).comp hg, ?_⟩
    calc toStrands (l := x :: computationalCharges l) (m := x :: allCharges l) (x ◁ prepare l) ≫
          x ◁ f ≫ g = x ◁ (toStrands (prepare l) ≫ f) ≫ g := by
          rw [toStrands_whiskerLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by rw [he, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hge]; rfl
  | .pair (x := x) hx p :: l => by
    obtain ⟨qs, c, f, hqs, hc, hf, he⟩ := exists_frame_prepare l
    refine ⟨⟨x, hx, p⟩ :: qs, c, x ◁ p.dual ◁ f, congrArg (x :: ·) hqs, hc, (hf.cons _).cons _, ?_⟩
    calc toStrands (l := computationalCharges l) (m := x :: p.dual :: allCharges l)
            (prepare l ≫ pairFirst p.unitPair (chargeTensor (allCharges l))) ≫ x ◁ p.dual ◁ f
        = (toStrands (prepare l) ≫ f) ≫ pairFirst p.unitPair _ := by
          refine (congrArg (· ≫ x ◁ p.dual ◁ f) ((toStrands_comp (n := x :: p.dual :: allCharges l)
            (prepare l) (pairFirst p.unitPair _)).trans
              (congrArg (toStrands (prepare l) ≫ ·) (toStrands_pairFirst p.unitPair _)))).trans ?_
          rw [Category.assoc, Category.assoc, TensorCat.Measurement.pairFirst_naturality]
      _ = _ := by rw [he, Linear.smul_comp]; rfl
  | .pairDualFirst (x := x) hx p :: l => by
    obtain ⟨qs, c, f, hqs, hc, hf, he⟩ := exists_frame_prepare l
    have hu : (p.unitPair' ≫ (β_ p.dual x).hom) ≫ dagger (p.unitPair' ≫ (β_ p.dual x).hom) =
        𝟙 (𝟙_ C) := by
      rw [dagger_comp, IsUnitaryBraidedFusion.dagger_braiding, Category.assoc,
        Iso.hom_inv_id_assoc, p.unitPair'_isometry]
    obtain ⟨d, hd, hdu⟩ := TensorCat.Measurement.exists_phase_smul_of_isometry p.exactPairing
      p.unitPair_isometry hu
    refine ⟨⟨x, hx, p⟩ :: qs, c * d, atFirst (β_ p.dual x).hom (strands (allCharges l)) ≫
      x ◁ p.dual ◁ f, congrArg (x :: ·) hqs, by rw [norm_mul, hc, hd, one_mul],
      (Frame.cross p.dual x (allCharges l)).comp ((hf.cons _).cons _), ?_⟩
    calc toStrands (l := computationalCharges l) (m := p.dual :: x :: allCharges l)
            (prepare l ≫ pairFirst p.unitPair' (chargeTensor (allCharges l))) ≫
              atFirst (β_ p.dual x).hom (strands (allCharges l)) ≫ x ◁ p.dual ◁ f
        = (toStrands (prepare l) ≫ f) ≫ pairFirst (p.unitPair' ≫ (β_ p.dual x).hom) _ := by
          refine (congrArg (· ≫ atFirst (β_ p.dual x).hom (strands (allCharges l)) ≫
            x ◁ p.dual ◁ f) ((toStrands_comp (n := p.dual :: x :: allCharges l)
              (prepare l) (pairFirst p.unitPair' _)).trans
              (congrArg (toStrands (prepare l) ≫ ·) (toStrands_pairFirst p.unitPair' _)))).trans ?_
          rw [Category.assoc, Category.assoc, TensorCat.Measurement.pairFirst_naturality,
            TensorCat.Measurement.pairFirst_atFirst_assoc]
      _ = _ := by
        rw [he, hdu, Linear.smul_comp, pairFirst_smul, Linear.comp_smul, smul_smul]
        rfl

/-- The preparation of a layout, read between the strands: some crossings carry it to the
preparation of pairs in front of the computational anyons, up to a phase. -/
theorem exists_frame_layoutPreparation {n : ℕ} {b : Fin n → C} (l : List (Slot C))
    (h : computationalCharges l = List.ofFn b) : ∃ (qs : List (PairData C)) (c : ℂ)
    (f : strands (List.ofFn (allCharges l).get) ⟶
      strands (pairStrands (qs.map PairData.state) (List.ofFn b))),
    (qs.map fun q => q.1) = ancillaryCharges l ∧ ‖c‖ = 1 ∧ Frame _ _ f ∧
      toStrands (layoutPreparation b l h) ≫ f = c • prep (qs.map PairData.state) (List.ofFn b) := by
  suffices key : ∀ {m L : List C} (hm : computationalCharges l = m) (hL : allCharges l = L),
      ∃ (qs : List (PairData C)) (c : ℂ)
        (f : strands L ⟶ strands (pairStrands (qs.map PairData.state) m)),
        (qs.map fun q => q.1) = ancillaryCharges l ∧ ‖c‖ = 1 ∧ Frame _ _ f ∧
          toStrands (eqToHom (congrArg chargeTensor hm.symm) ≫ prepare l ≫
            eqToHom (congrArg chargeTensor hL)) ≫ f = c • prep (qs.map PairData.state) m from
    key h (List.ofFn_get (allCharges l)).symm
  intro m L hm hL
  subst hm hL
  simpa using exists_frame_prepare l

variable [Fintype (SimpleClass C)] {n : ℕ} {b : Fin n → C} {U : chargeObj b ⟶ chargeObj b}

/-- An operation that measurements alone can simulate is simulated beside prepared pairs. -/
theorem exists_simulable_of_isMeasurementSimulable (hU : U ≫ dagger U = 𝟙 _)
    (h : IsMeasurementSimulable b U) :
    ∃ qs : List (PairData C), qs ≠ [] ∧ (∀ q ∈ qs, q.1 ∈ Set.range b) ∧
      Simulable (fun a c (z : SimpleClass C) => chargeProj z (a ⊗ c)) (qs.map PairData.state)
        (List.ofFn b) (toStrands U) := by
  obtain ⟨l, hl, hne, hrange, P, θ, hB, hP⟩ := h
  obtain ⟨qs, c, f, hqs, hc, hf, he⟩ := exists_frame_layoutPreparation l hl
  have hE := layoutPreparation_comp_dagger l hl
  have hF : (U ≫ layoutPreparation b l hl) ≫ dagger (U ≫ layoutPreparation b l hl) = 𝟙 _ := by
    rw [dagger_comp, Category.assoc, reassoc_of% hE, hU]
  have hcar := ProtocolCarries.carries_of_forall_state
    (isMeasurement_curveProj (allCharges l).get) hE hF hB fun ψ hψ => (hP ψ hψ).2
  have hcarried : Carried (fun a c (z : SimpleClass C) => chargeProj z (a ⊗ c))
      (List.ofFn (allCharges l).get)
      (layoutPreparation b l hl ≫ eqToHom (chargeTensor_eq_strands _))
      ((U ≫ layoutPreparation b l hl) ≫ eqToHom (chargeTensor_eq_strands _)) :=
    ⟨_, hcar.map (fun γ => ⟨_, pairwise_curveProj γ (allCharges l).get⟩)
      (eqToHom (chargeTensor_eq_strands _))
      (by rw [DaggerCategory.dagger_eqToHom, eqToHom_trans, eqToHom_refl])
      fun γ z => by simp [toStrands]⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hsim := ((hcarried.frame hf).precomp (eqToHom (chargeTensor_eq_strands (List.ofFn b)).symm)
    (by rw [DaggerCategory.dagger_eqToHom, eqToHom_trans, eqToHom_refl])).smul c⁻¹
      (inv_ne_zero hc0)
  refine ⟨qs, ?_, ?_, ?_⟩
  · rintro rfl
    exact hne hqs.symm
  · intro q hq
    exact hrange _ (hqs ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
  · have h1 : eqToHom (chargeTensor_eq_strands (List.ofFn b)).symm ≫
        (layoutPreparation b l hl ≫ eqToHom (chargeTensor_eq_strands _)) ≫ f =
        c • prep (qs.map PairData.state) (List.ofFn b) := by
      rw [← he]
      simp only [toStrands, Category.assoc]
    have h2 : eqToHom (chargeTensor_eq_strands (List.ofFn b)).symm ≫
        ((U ≫ layoutPreparation b l hl) ≫ eqToHom (chargeTensor_eq_strands _)) ≫ f =
        c • toStrands U ≫ prep (qs.map PairData.state) (List.ofFn b) := by
      rw [← Linear.comp_smul, ← he]
      simp [toStrands]
    rw [h1, h2, smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_smul, inv_mul_cancel₀ hc0,
      one_smul] at hsim
    exact hsim

/-- An operation simulated beside prepared pairs can be simulated by measurements alone. -/
theorem isMeasurementSimulable_of_simulable (hb : ∀ i, Simple (b i)) (hU : U ≫ dagger U = 𝟙 _)
    {qs : List (PairData C)} (hne : qs ≠ []) (hqs : ∀ q ∈ qs, q.1 ∈ Set.range b)
    (h : Simulable (fun a c (z : SimpleClass C) => chargeProj z (a ⊗ c)) (qs.map PairData.state)
      (List.ofFn b) (toStrands U)) : IsMeasurementSimulable b U := by
  have hs : ∀ x ∈ List.ofFn b, Simple x := fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hb i
  obtain ⟨l, hl, hall, hanc, hprep⟩ : ∃ (l : List (Slot C))
      (hl : computationalCharges l = List.ofFn b)
      (hall : allCharges l = pairStrands (qs.map PairData.state) (List.ofFn b)),
      ancillaryCharges l = (qs.map fun q => q.1) ∧
        prepare l = eqToHom ((congrArg chargeTensor hl).trans (chargeTensor_eq_strands _)) ≫
          prep (qs.map PairData.state) (List.ofFn b) ≫
            eqToHom ((chargeTensor_eq_strands _).symm.trans (congrArg chargeTensor hall.symm)) :=
    ⟨_, computationalCharges_pairs _ hs qs, allCharges_pairs _ hs qs,
      ancillaryCharges_pairs _ hs qs, prepare_pairs _ hs qs⟩
  refine ⟨l, hl, fun h0 => hne (List.map_eq_nil_iff.1 (hanc.symm.trans h0)), fun x hx => ?_, ?_⟩
  · rw [hanc] at hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact hqs q hq
  have hL : pairStrands (qs.map PairData.state) (List.ofFn b) = List.ofFn (allCharges l).get :=
    hall.symm.trans (List.ofFn_get _).symm
  obtain ⟨next, hc⟩ := exists_carries_curveProj (allCharges l).get hL h
  have hc' := hc.precomp (eqToHom (chargeTensor_eq_strands (List.ofFn b)))
    (by rw [DaggerCategory.dagger_eqToHom, eqToHom_trans, eqToHom_refl])
  have hE := layoutPreparation_comp_dagger l hl
  have hF : (U ≫ layoutPreparation b l hl) ≫ dagger (U ≫ layoutPreparation b l hl) = 𝟙 _ := by
    rw [dagger_comp, Category.assoc, reassoc_of% hE, hU]
  have hc'' : Carries (fun γ z => curveProj z γ (allCharges l).get) next
      (layoutPreparation b l hl) (U ≫ layoutPreparation b l hl) := by
    rw [layoutPreparation, hprep]
    simpa [toStrands] using hc'
  obtain ⟨B, θ, hθ⟩ := exists_phase_of_carries_total (p := ⟨next⟩) hc''
    (fun γ z => ⟨dagger_curveProj z γ _, curveProj_comp_self z γ _⟩) hE hF
  exact ⟨⟨next⟩, θ,
    lt_of_le_of_lt (b := (B : ENNReal)) (iSup_le fun ψ => (hθ ψ.1 ψ.2).2.1) ENNReal.coe_lt_top,
    fun ψ hψ => ⟨(hθ ψ hψ).1, (hθ ψ hψ).2.2⟩⟩

/-- **Operations simulated by measurements.** For a unitary operation `U` on computational anyons
of simple charges `b`, the predicate `Anyon.IsMeasurementSimulable b U` holds if and only if `U` is
simulated, in the sense of `TensorCat.Measurement.Simulable`, beside some prepared pairs `(x, x̄)`,
at least one, of computational charges `x`. -/
theorem isMeasurementSimulable_iff (hb : ∀ i, Simple (b i)) (hU : U ≫ dagger U = 𝟙 _) :
    IsMeasurementSimulable b U ↔
      ∃ qs : List (PairData C), qs ≠ [] ∧ (∀ q ∈ qs, q.1 ∈ Set.range b) ∧
        Simulable (fun a c (z : SimpleClass C) => chargeProj z (a ⊗ c)) (qs.map PairData.state)
          (List.ofFn b) (toStrands U) :=
  ⟨exists_simulable_of_isMeasurementSimulable hU,
    fun ⟨_, hne, hqs, h⟩ => isMeasurementSimulable_of_simulable hb hU hne hqs h⟩

/-- **Braids simulated by measurements.** Let `b` be the simple charges of anyons on a line. A braid
`g` satisfies `Anyon.SimulatesBraid` for the charge projections and some prepared pairs `(x, x̄)`,
at least one, of charges `x` in `b`, if and only if `g` preserves the charges and the operation
`Anyon.braidMor g b b` by which it acts satisfies `Anyon.IsMeasurementSimulable`. -/
theorem simulatesBraid_iff (hb : ∀ i, Simple (b i)) (g : Braid.BraidGroup n) :
    (∃ qs : List (PairData C), qs ≠ [] ∧ (∀ q ∈ qs, q.1 ∈ Set.range b) ∧
      SimulatesBraid (fun a c (z : SimpleClass C) => chargeProj z (a ⊗ c))
        (qs.map PairData.state) ⟨List.ofFn b, List.length_ofFn⟩ g) ↔
      ∃ h : ∀ i, b (Braid.BraidGroup.toPerm n g i) = b i,
        IsMeasurementSimulable b (braidMor g b b h) := by
  constructor
  · rintro ⟨qs, hne, hqs, V, hA, hF, hV⟩
    obtain ⟨h, hg⟩ := Acts.braidMor (x := b) (y := b) hA
    refine ⟨h, hg ▸ isMeasurementSimulable_of_simulable hb ?_ hne hqs ?_⟩
    · simp only [ofStrands, dagger_comp, DaggerCategory.dagger_eqToHom, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hF.unitary.1, eqToHom_trans, eqToHom_refl]
    · simpa [toStrands, ofStrands] using hV
  · rintro ⟨h, hM⟩
    have hA : Acts g ⟨List.ofFn b, List.length_ofFn⟩ ⟨List.ofFn b, List.length_ofFn⟩
        (braidMor g b b h) := fun u φ => lineAction_mk g b b h φ
    have h' : ∀ i, b (Braid.BraidGroup.toPerm n g⁻¹ i) = b i := fun i => by
      obtain ⟨j, rfl⟩ := (Braid.BraidGroup.toPerm n g).surjective i
      simpa [map_inv] using (h j).symm
    obtain ⟨qs, hne, hqs, hS⟩ := exists_simulable_of_isMeasurementSimulable
      (by rw [dagger_braidMor g b b h h', braidMor_comp_inv]) hM
    exact ⟨qs, hne, hqs, _, by simpa [toStrands, ofStrands] using hA, hA.frame, hS⟩

end Charges

end Published.Links.MeasurementSimulation
