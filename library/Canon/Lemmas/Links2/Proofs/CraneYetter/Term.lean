import Canon.Bridge.Proofs.CraneYetter.Moves.FacetSum
import Canon.Lemmas.CraneYetter.SymbolHom
import Canon.Lemmas.Links2.Proofs.CraneYetter.FifteenJ
import Canon.Published2.CraneYetter.FifteenJ

/-!
# The network of a positive simplex on frame vectors

`CraneYetter.Bridge.posTerm` is the scalar of the network of a 4-simplex on vectors of frames of the
spaces of morphisms of its tetrahedra.  A frame is a family of vectors with dual vectors that
expands every morphism; it may have more members than a basis.  The scalar is the official 15j
symbol `Published2.CraneYetter.fifteenJ` of a state whose basis vectors are the vectors of the
frames, and there are bases with such a state whenever the scalar is not zero.

## Main definitions

* `Published2.Links.CraneYetter.placedFrame`: the frame of a basis.
* `Published2.Links.CraneYetter.fusionBasis`: the basis of the official fusion space.

## Main results

* `Published2.Links.CraneYetter.posTerm_eq_fifteenJ_of_eq`: frames whose vectors belong to bases.
* `Published2.Links.CraneYetter.posTerm_eq_fifteenJ`: the frames made of bases.
* `Published2.Links.CraneYetter.exists_fifteenJ_eq_posTerm`: all frames.
-/

universe w v u i

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex TensorCat Module
open _root_.CraneYetter _root_.CraneYetter.Bridge Canon.StateSum

namespace Published2.Links.CraneYetter

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]

section Frame

variable {X Y X' Y' : C} {κ : Type*} [Fintype κ] {M : ℕ}

open Classical in
/-- The frame of a basis and its dual basis for the trace, with the vectors at the places `e` among
`M` places and zeros at the others. -/
noncomputable def placedFrame (b : Basis κ k (X ⟶ Y)) (e : κ ↪ Fin M) : Frame k X Y (Fin M) where
  vec := Function.extend e b 0
  dual := Function.extend e (traceDual b) 0
  expand h := by
    conv_rhs => rw [← sum_traceScalar_smul b h]
    symm
    refine Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun i => ?_
    · have hz : Function.extend e b 0 i = 0 :=
        Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi ⟨j, hj⟩
      rw [hz, smul_zero]
    · rw [e.injective.extend_apply, e.injective.extend_apply]

open Classical in
/-- The dual vectors of a basis moved by isomorphisms, in the official sense, are the moved vectors
of the dual basis. -/
theorem dualVector_map (b : Basis κ k (X ⟶ Y)) (f : X ≅ X') (g : Y ≅ Y') (i : κ) :
    IsInvariantValue.dualVector k (otherTwist C) (b.map (Linear.homCongr k f g)) i =
      Linear.homCongr k g f (traceDual b i) := by
  have htr (u : Y' ⟶ X') (j : κ) :
      endScalar k (ribbonTrace (otherTwist C) (b.map (Linear.homCongr k f g) j ≫ u)) =
        traceScalar k X (b j ≫ (Linear.homCongr k g f).symm u) := by
    rw [← catTrace_eq_ribbonTrace (fun _ => rfl), ← TensorCat.otherEndScalar_eq k]
    change traceScalar k X' _ = _
    rw [Basis.map_apply, Linear.homCongr_apply, Linear.homCongr_symm_apply, Category.assoc,
      Category.assoc, traceScalar_comp_comm]
    simp
  have hdual (j : κ) : traceScalar k X (b j ≫ traceDual b i) = if j = i then 1 else 0 := by
    rw [← homTracePairing_apply, traceDual, Canon.pairing_pairingDualBasis]
  have hu : ∃! u : Y' ⟶ X', ∀ j, endScalar k (ribbonTrace (otherTwist C)
      (b.map (Linear.homCongr k f g) j ≫ u)) = if j = i then 1 else 0 := by
    refine ⟨Linear.homCongr k g f (traceDual b i), fun j => ?_, fun u hu => ?_⟩
    · rw [htr, LinearEquiv.symm_apply_apply, hdual]
    · have h (j : κ) := (htr u j).symm.trans (hu j)
      rw [← LinearEquiv.symm_apply_eq,
        ← sum_traceScalar_smul_dual b ((Linear.homCongr k g f).symm u)]
      simp [h]
  unfold IsInvariantValue.dualVector
  rw [dif_pos hu]
  exact hu.unique hu.choose_spec.1 fun j => by rw [htr, LinearEquiv.symm_apply_apply, hdual]

end Frame

variable {ι : Type i} (J : ι → C) {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  {κ : ι → ι → ι → ι → Type*}

/-- A basis of the maps from the objects of the faces `acd`, `abc` of a tetrahedron `abcd` to those
of `bcd`, `abd` as a basis of its official fusion space, in which the two factors stand in the
opposite order. -/
noncomputable def fusionBasis
    (b : K.OrdTetrahedron → ∀ x y z w, Basis (κ x y z w) k (J x ⊗ J y ⟶ J z ⊗ J w))
    (l : K.OrdTriangle → ι) (τ : K.OrdTetrahedron) :
    Basis (κ (l τ.face1) (l τ.face3) (l τ.face0) (l τ.face2)) k
      (IsInvariantValue.FusionSpace J l τ) :=
  (b τ _ _ _ _).map (Linear.homCongr k (β_ (J (l τ.face3)) (J (l τ.face1))).symm
    (β_ (J (l τ.face2)) (J (l τ.face0))).symm)

/-- The network of a positive 4-simplex `σ` on vectors of any frames `E` is the official 15j symbol
of `σ`, with the orientation of the vertex order, of a state whose basis vectors at the faces `4`,
`2`, `0` are these vectors between two braidings, and whose dual basis vectors at the faces `3`, `1`
are the dual vectors of the frames between two braidings. -/
theorem posTerm_eq_fifteenJ_of_eq {M : ℕ} (E : K.OrdTetrahedron → FrameFamily k J M)
    (x : K.OrdTetrahedron → Fin M) {κ : (K.OrdTriangle → ι) → K.OrdTetrahedron → Type*}
    (B : ∀ l τ, Basis (κ l τ) k (IsInvariantValue.FusionSpace J l τ)) (l : K.OrdTriangle → ι)
    (s : ∀ τ, κ l τ) (σ : K.OrdFourSimplex)
    (hv : ∀ τ, τ = σ.face4 ∨ τ = σ.face2 ∨ τ = σ.face0 → B l τ (s τ) =
      (β_ _ _).hom ≫ (E τ (l τ.face1) (l τ.face3) (l τ.face0) (l τ.face2)).vec (x τ) ≫ (β_ _ _).inv)
    (hd : ∀ τ, τ = σ.face3 ∨ τ = σ.face1 →
      IsInvariantValue.dualVector k (otherTwist C) (B l τ) (s τ) = (β_ _ _).hom ≫
        (E τ (l τ.face1) (l τ.face3) (l τ.face0) (l τ.face2)).dual (x τ) ≫ (β_ _ _).inv) :
    let face : Fin 5 → K.OrdTetrahedron := ![σ.face0, σ.face1, σ.face2, σ.face3, σ.face4]
    posTerm (fun i => E (face i))
        (l σ.face4.face3) (l σ.face4.face2) (l σ.face3.face2) (l σ.face4.face1) (l σ.face3.face1)
        (l σ.face2.face1) (l σ.face4.face0) (l σ.face3.face0) (l σ.face2.face0) (l σ.face1.face0)
        (fun i => x (face i)) =
      Published2.CraneYetter.fifteenJ k (otherTwist C) J B l s σ 1 := by
  intro face
  let v (τ : K.OrdTetrahedron) :=
    (E τ (l τ.face1) (l τ.face3) (l τ.face0) (l τ.face2)).vec (x τ)
  let d (τ : K.OrdTetrahedron) :=
    (E τ (l τ.face1) (l τ.face3) (l τ.face0) (l τ.face2)).dual (x τ)
  refine (fifteenJPos_eq_network (v σ.face4) (v σ.face2) (v σ.face0) (d σ.face3)
    (d σ.face1)).trans ?_
  unfold Published2.CraneYetter.fifteenJ IsInvariantValue.symbol
  rw [if_pos rfl, hv _ (.inl rfl), hv _ (.inr (.inl rfl)), hv _ (.inr (.inr rfl))]
  exact congrArg₂ (fun x y => endScalar k (fifteenJ.network (otherTwist C) _ _ _ (xᘁ) (yᘁ)))
    (hd _ (.inl rfl)).symm (hd _ (.inr rfl)).symm

/-- The network of a positive 4-simplex `σ` on frame vectors is the official 15j symbol of `σ` with
the orientation of the vertex order, for the frames made of bases: for bases `b` of the morphisms of
every tetrahedron, every labelling `l` of the triangles and every choice `s` of basis vectors. -/
theorem posTerm_eq_fifteenJ [∀ x y z w, Fintype (κ x y z w)] {M : ℕ}
    (b : K.OrdTetrahedron → ∀ x y z w, Basis (κ x y z w) k (J x ⊗ J y ⟶ J z ⊗ J w))
    (e : ∀ x y z w, κ x y z w ↪ Fin M) (l : K.OrdTriangle → ι)
    (s : ∀ τ : K.OrdTetrahedron, κ (l τ.face1) (l τ.face3) (l τ.face0) (l τ.face2))
    (σ : K.OrdFourSimplex) :
    let face : Fin 5 → K.OrdTetrahedron := ![σ.face0, σ.face1, σ.face2, σ.face3, σ.face4]
    posTerm (fun i x y z w => placedFrame (b (face i) x y z w) (e x y z w))
        (l σ.face4.face3) (l σ.face4.face2) (l σ.face3.face2) (l σ.face4.face1) (l σ.face3.face1)
        (l σ.face2.face1) (l σ.face4.face0) (l σ.face3.face0) (l σ.face2.face0) (l σ.face1.face0)
        (fun i => e _ _ _ _ (s (face i))) =
      Published2.CraneYetter.fifteenJ k (otherTwist C) J (fusionBasis J b) l s σ 1 := by
  classical
  refine posTerm_eq_fifteenJ_of_eq J (fun τ x y z w => placedFrame (b τ x y z w) (e x y z w))
    (fun τ => e _ _ _ _ (s τ)) (fusionBasis J b) l s σ (fun τ _ => ?_) fun τ _ => ?_
  · have h : (placedFrame (b τ (l τ.face1) (l τ.face3) (l τ.face0) (l τ.face2))
        (e _ _ _ _)).vec (e _ _ _ _ (s τ)) = b τ _ _ _ _ (s τ) :=
      (e _ _ _ _).injective.extend_apply _ _ _
    rw [h]
    exact (Linear.homCongr_apply k _ _ _).trans (Category.assoc _ _ _)
  · have h : (placedFrame (b τ (l τ.face1) (l τ.face3) (l τ.face0) (l τ.face2))
        (e _ _ _ _)).dual (e _ _ _ _ (s τ)) = traceDual (b τ _ _ _ _) (s τ) :=
      (e _ _ _ _).injective.extend_apply _ _ _
    rw [h]
    exact (dualVector_map _ _ _ _).trans
      ((Linear.homCongr_apply k _ _ _).trans (Category.assoc _ _ _))

/-- In a finite-dimensional space every nonzero vector stands at a given place of some basis. -/
theorem exists_basis_apply_eq {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
    {μ : Type*} (b : Basis μ k W) (i : μ) {w : W} (hw : w ≠ 0) : ∃ b' : Basis μ k W, b' i = w := by
  let p := LinearEquiv.toSpanNonzeroSingleton k W (b i) (b.ne_zero i)
  obtain ⟨f, hf⟩ := Submodule.exists_linearEquiv_restrict_eq
    (p.symm.trans (LinearEquiv.toSpanNonzeroSingleton k W w hw))
  refine ⟨b.map f, ?_⟩
  have h := hf (p 1)
  rw [LinearEquiv.trans_apply, p.symm_apply_apply] at h
  simpa [p] using h.symm

/-- The network of a positive 4-simplex `σ` on vectors of any frames is zero or an official 15j
symbol of `σ`: when it is not zero, a state `s` with the same labels `l` of the triangles has it as
its 15j symbol in suitable bases. -/
theorem exists_fifteenJ_eq_posTerm {M : ℕ} (E : K.OrdTetrahedron → FrameFamily k J M)
    (x : K.OrdTetrahedron → Fin M) {κ : (K.OrdTriangle → ι) → K.OrdTetrahedron → Type*}
    (B₀ : ∀ l τ, Basis (κ l τ) k (IsInvariantValue.FusionSpace J l τ)) (l : K.OrdTriangle → ι)
    (s : ∀ τ, κ l τ) (σ : K.OrdFourSimplex) :
    let face : Fin 5 → K.OrdTetrahedron := ![σ.face0, σ.face1, σ.face2, σ.face3, σ.face4]
    let a := posTerm (fun i => E (face i))
        (l σ.face4.face3) (l σ.face4.face2) (l σ.face3.face2) (l σ.face4.face1) (l σ.face3.face1)
        (l σ.face2.face1) (l σ.face4.face0) (l σ.face3.face0) (l σ.face2.face0) (l σ.face1.face0)
        (fun i => x (face i))
    a ≠ 0 → ∃ B : ∀ l τ, Basis (κ l τ) k (IsInvariantValue.FusionSpace J l τ),
      Published2.CraneYetter.fifteenJ k (otherTwist C) J B l s σ 1 = a := by
  classical
  intro face a ha
  let v (τ : K.OrdTetrahedron) :=
    (E τ (l τ.face1) (l τ.face3) (l τ.face0) (l τ.face2)).vec (x τ)
  let d (τ : K.OrdTetrahedron) :=
    (E τ (l τ.face1) (l τ.face3) (l τ.face0) (l τ.face2)).dual (x τ)
  have hv (τ) (hτ : τ = σ.face4 ∨ τ = σ.face2 ∨ τ = σ.face0) : v τ ≠ 0 := fun h => ha <| by
    obtain rfl | rfl | rfl := hτ
    · exact (congrArg (fun g => fifteenJPos k g (v σ.face2) (v σ.face0) (d σ.face3) (d σ.face1))
        h).trans (fifteenJPos_linear 0 _ _ _ _).1.map_zero
    · exact (congrArg (fun g => fifteenJPos k (v σ.face4) g (v σ.face0) (d σ.face3) (d σ.face1))
        h).trans (fifteenJPos_linear _ 0 _ _ _).2.1.map_zero
    · exact (congrArg (fun g => fifteenJPos k (v σ.face4) (v σ.face2) g (d σ.face3) (d σ.face1))
        h).trans (fifteenJPos_linear _ _ 0 _ _).2.2.1.map_zero
  have hd (τ) (hτ : τ = σ.face3 ∨ τ = σ.face1) : d τ ≠ 0 := fun h => ha <| by
    obtain rfl | rfl := hτ
    · exact (congrArg (fun g => fifteenJPos k (v σ.face4) (v σ.face2) (v σ.face0) g (d σ.face1))
        h).trans (fifteenJPos_linear _ _ _ 0 _).2.2.2.1.map_zero
    · exact (congrArg (fun g => fifteenJPos k (v σ.face4) (v σ.face2) (v σ.face0) (d σ.face3) g)
        h).trans (fifteenJPos_linear _ _ _ _ 0).2.2.2.2.map_zero
  have hb (τ) : ∃ b : Basis (κ l τ) k (IsInvariantValue.FusionSpace J l τ),
      (τ = σ.face4 ∨ τ = σ.face2 ∨ τ = σ.face0 → b (s τ) = (β_ _ _).hom ≫ v τ ≫ (β_ _ _).inv) ∧
      (τ = σ.face3 ∨ τ = σ.face1 → IsInvariantValue.dualVector k (otherTwist C) b (s τ) =
        (β_ _ _).hom ≫ d τ ≫ (β_ _ _).inv) := by
    let e := Linear.homCongr k (β_ (J (l τ.face3)) (J (l τ.face1))).symm
      (β_ (J (l τ.face2)) (J (l τ.face0))).symm
    let b := (B₀ l τ).map e.symm
    by_cases hτ : τ = σ.face3 ∨ τ = σ.face1
    · have := Module.Finite.finite_basis b
      have := Fintype.ofFinite (κ l τ)
      obtain ⟨c, hc⟩ := exists_basis_apply_eq (traceDual b) (s τ) (hd τ hτ)
      refine ⟨(traceDual c).map e, fun h => ?_, fun _ => ?_⟩
      · have := OrdFourSimplex.faces_ne σ
        grind
      · have h : traceDual (traceDual c) (s τ) = d τ := by
          rw [← hc]
          refine (Canon.eq_pairingDualBasis _ _ _ _ _ fun i => ?_).symm
          rw [homTracePairing_apply, traceScalar_comp_comm, ← homTracePairing_apply, traceDual,
            Canon.pairing_pairingDualBasis]
          simp only [eq_comm]
        rw [← h]
        exact (dualVector_map _ _ _ _).trans
          ((Linear.homCongr_apply k _ _ _).trans (Category.assoc _ _ _))
    · by_cases hτ' : τ = σ.face4 ∨ τ = σ.face2 ∨ τ = σ.face0
      · obtain ⟨c, hc⟩ := exists_basis_apply_eq b (s τ) (hv τ hτ')
        refine ⟨c.map e, fun _ => ?_, fun h => absurd h hτ⟩
        rw [Basis.map_apply, hc]
        exact (Linear.homCongr_apply k _ _ _).trans (Category.assoc _ _ _)
      · exact ⟨B₀ l τ, fun h => absurd h hτ', fun h => absurd h hτ⟩
  choose B hB using hb
  refine ⟨Function.update B₀ l B, (posTerm_eq_fifteenJ_of_eq J E x _ l s σ ?_ ?_).symm⟩
  · intro τ hτ
    rw [Function.update_self]
    exact (hB τ).1 hτ
  · intro τ hτ
    rw [Function.update_self]
    exact (hB τ).2 hτ

end Published2.Links.CraneYetter
