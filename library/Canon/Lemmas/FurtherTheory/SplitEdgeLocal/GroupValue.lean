import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.EntrySum
import Canon.Lemmas.FurtherNotions.LevinWen.WholeLinks
import Canon.Lemmas.StringNet.LoopColourVecG
import Canon.Lemmas.StringNet.VecGWeights
import Canon.Lemmas.TensorCat.VecG.UnitarySpherical

/-!
# The plaquette amplitude of a group

For the graded vector spaces of a finite group with trivial cocycle all `F`-symbols are `1`, and
the amplitude of a loop around a plaquette, the `F`-symbol form of `B_p`, reduces to `1 / |G|`
times the number of group elements that carry the old labels to the new ones.

## Main results

* `FurtherTheory.StringNet.loopAmplitude_vecG`: this value of the amplitude.
-/

universe t

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorCat.VecG DaggerCategory
  TensorNetwork StateSum _root_.StringNet
open scoped Classical

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
/-- The chosen simple objects are lines. -/
theorem isLine_out (i : SimpleClass (TrivialVecG ℂ G)) : IsLine i.out := by
  have h := scalarDim_simpleClass_out _ i
  rw [scalarDim_eq] at h
  exact_mod_cast h

omit [Finite G] in
/-- The inner product of two vectors of a line. -/
theorem daggerInner_eq_entrySum {W : TrivialVecG ℂ G} (hW : IsLine W) (u v : 𝟙_ (TrivialVecG ℂ G) ⟶
    W) :
    daggerInner u v = entrySum u * star (entrySum v) := by
  have hs : u ≫ dagger v = entrySum (u ≫ dagger v) • 𝟙 (𝟙_ (TrivialVecG ℂ G)) := by
    apply VecG.hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_smul_apply, mat_id_apply_self, mul_one]
    change _ = ∑ i : PUnit, ∑ j : PUnit, mat (u ≫ dagger v) i j
    rw [Fintype.sum_unique, Fintype.sum_unique]
  rw [daggerInner, hs, endScalar_smul_id ℂ (id_unit_ne_zero _), entrySum_comp _ _ hW]
  congr 1
  change ∑ i : W.ι, ∑ j : PUnit, star (mat v j i) = star (∑ j : PUnit, ∑ i : W.ι, mat v j i)
  rw [Finset.sum_comm]
  simp [star_sum]

/-- A member of the trace basis and its dual have reciprocal entries. -/
theorem entrySum_traceBasis_mul {X Y : TrivialVecG ℂ G} (hX : IsLine X) (hY : IsLine Y)
    (h1 : Module.finrank ℂ (X ⟶ Y) = 1) (s : Fin (Module.finrank ℂ (X ⟶ Y))) :
    entrySum (traceBasis ℂ X Y s) * entrySum (traceDualBasis ℂ X Y s) = 1 := by
  have hd := isDualPair_traceBasis ℂ X Y
  have : Subsingleton (Fin (Module.finrank ℂ (X ⟶ Y))) := by rw [h1]; infer_instance
  have hsum : ∀ x : X ⟶ Y, tracePairing (scalarTraceForm ℂ) X Y x (traceDualBasis ℂ X Y s) •
      traceBasis ℂ X Y s = x := fun x => by
    have := hd.1 x
    rwa [Fintype.sum_subsingleton _ s] at this
  have hb : traceBasis ℂ X Y s ≠ 0 := fun h0 => by
    have : Subsingleton (X ⟶ Y) := ⟨fun x y => by rw [← hsum x, ← hsum y, h0, smul_zero, smul_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  have hp := hsum (traceBasis ℂ X Y s)
  have htr : tracePairing (scalarTraceForm ℂ) X Y (traceBasis ℂ X Y s) (traceDualBasis ℂ X Y s) =
      1 := smul_left_injective ℂ hb (hp.trans (one_smul ℂ _).symm)
  rw [tracePairing_apply, scalarTraceForm_apply ℂ (IsFusion.unit_end (k := ℂ) (C := (TrivialVecG ℂ
      G))),
    scalarTrace_eq] at htr
  rw [← entrySum_comp _ _ hY, ← htr]
  obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hX
  simp [entrySum, Matrix.trace, Fintype.sum_eq_single j fun x hx => absurd (hj x) hx]

variable {D V E F : Type t} [Fintype D] {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- The loop of degree `g` around `p` carries the labels `l` to the labels `l'`. -/
def Merges (o : Orientation Γ.dual) (p : F) (g : G) (l l' : E → SimpleClass (TrivialVecG ℂ G)) :
    Prop :=
  ∀ e, classDeg ℂ _ (l' e) =
    (if Γ.dual.vert (posDart Γ.dual o e) = p then g else 1)⁻¹ * classDeg ℂ _ (l e) *
      (if Γ.dual.vert ((Γ.dual.rot⁻¹ * Γ.dual.flip) (posDart Γ.dual o e)) = p then g else 1)

omit [Finite G] in
/-- The space of a merged strand is a line exactly when the degrees match. -/
theorem finrank_loopColour_hom (p : F) (i : SimpleClass (TrivialVecG ℂ G)) (l l' : E → SimpleClass
    (TrivialVecG ℂ G)) (e : E) :
    Module.finrank ℂ (loopColour o (loopAt p i.out) (fun e => (l e).out) e ⟶ (l' e).out) =
      if classDeg ℂ _ (l' e) =
        (if Γ.dual.vert (posDart Γ.dual o e) = p then classDeg ℂ _ i else 1)⁻¹ *
          classDeg ℂ _ (l e) *
          (if Γ.dual.vert ((Γ.dual.rot⁻¹ * Γ.dual.flip) (posDart Γ.dual o e)) = p
            then classDeg ℂ _ i else 1)
      then 1 else 0 := by
  obtain ⟨a⟩ := nonempty_loopColour_iso_single o (loopAt p i.out) (fun e => (l e).out)
    (fun w => if w = p then classDeg ℂ _ i else 1) (fun e => classDeg ℂ _ (l e))
    (fun w => by
      by_cases h : w = p
      · rw [loopAt_of_eq h, if_pos h]
        exact nonempty_out_iso_single_classDeg i
      · rw [loopAt_of_ne h, if_neg h]
        exact nonempty_unit_iso_single)
    (fun e => nonempty_out_iso_single_classDeg (l e)) e
  obtain ⟨b⟩ := nonempty_out_iso_single_classDeg (l' e)
  rw [(Linear.homCongr ℂ a b).finrank_eq, finrank_single_hom_single]
  exact if_congr eq_comm rfl rfl

omit [Finite G] in
/-- The colours of a loop of a line are lines. -/
theorem isLine_loopAt (p : F) {A : TrivialVecG ℂ G} (hA : IsLine A) (w : F) : IsLine (loopAt p A w)
    := by
  by_cases h : w = p
  · rw [loopAt_of_eq h]; exact hA
  · rw [loopAt_of_ne h]; exact isLine_unit

variable [Fintype V] [Fintype E] [Fintype F]

omit [Fintype E] [Fintype F] in
/-- The product over the boundary of a plaquette of the values of a looped vertex: the dual
bases cancel in pairs. -/
theorem prod_entrySum_loopedVertex (p : F) (i : SimpleClass (TrivialVecG ℂ G)) (l l' : E →
    SimpleClass (TrivialVecG ℂ G))
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)
    (h1 : ∀ e, Module.finrank ℂ
      (loopColour o (loopAt p i.out) (fun e => (l e).out) e ⟶ (l' e).out) = 1)
    (s : ∀ e, Fin (Module.finrank ℂ
      (loopColour o (loopAt p i.out) (fun e => (l e).out) e ⟶ (l' e).out)))
    (ψ : ∀ v : {v // PlaquetteHasVertex Γ p v},
      𝟙_ (TrivialVecG ℂ G) ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l
          e).out) v.1) :
    ∏ v, entrySum (loopedVertex Γ o first p i.out l l' hl s v.1 (ψ v)) = ∏ v, entrySum (ψ v) := by
  have hlc : ∀ e, IsLine (loopColour o (loopAt p i.out) (fun e => (l e).out) e) :=
    IsLine.loopColour (isLine_loopAt p (isLine_out i)) fun e => isLine_out (l e)
  let m := fun e => linkChange Γ p e (fun he => farIso i.out l l' hl he) (s e)
  let f : D → ℂ := fun d =>
    if o.1 d = true then entrySum (m (Γ.edge d)).1 else entrySum (m (Γ.edge d)).2
  have hv : ∀ v, entrySum (loopedVertex Γ o first p i.out l l' hl s v.1 (ψ v)) =
      entrySum (ψ v) * ∏ d ∈ Finset.univ.filter (fun d => Γ.dual.face d = v.1), f d := by
    intro v
    have key : ∀ (b : Bool) {X Y : TrivialVecG ℂ G} (β : X ⟶ Y) (γ : Y ⟶ X),
        entrySum (signedMap b β γ) = if b = true then entrySum β else entrySum γ := by
      intro b X Y β γ
      cases b
      · exact entrySum_rightAdjointMate γ
      · rfl
    refine (entrySum_comp _ _ (isLine_listObj _ (fun d => (hlc _).signed _) _)).trans
      (congrArg₂ (· * ·) (entrySum_cornerVertex _ (isLine_loopAt p (isLine_out i))
        (fun e => isLine_out (l e)) _ _) ((entrySum_listMap _ _).trans ?_))
    refine ((List.prod_toFinset _ (nodup_walk Γ.dual _)).symm).trans ?_
    refine Finset.prod_congr ?_ fun d _ => key _ _ _
    ext d
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_walk_base_iff Γ.dual dual_face_first v.1 d
  simp only [hv, Finset.prod_mul_distrib]
  suffices h : ∏ v : {v // PlaquetteHasVertex Γ p v},
      ∏ d ∈ Finset.univ.filter (fun d => Γ.dual.face d = v.1), f d = 1 by rw [h, mul_one]
  rw [← Finset.prod_subtype (Finset.univ.filter (PlaquetteHasVertex Γ p)) (fun v => by simp)
    (fun v => ∏ d ∈ Finset.univ.filter (fun d => Γ.dual.face d = v), f d),
    ← Finset.prod_biUnion (fun v _ w _ hvw => Finset.disjoint_filter.2 fun d _ h h' =>
      hvw (h.symm.trans h'))]
  have hfar : ∀ d, ¬ PlaquetteHasLink Γ p (Γ.edge d) → f d = 1 := fun d hd => by
    have hX := isLine_out (l (Γ.edge d))
    have hu : IsLine (unitDual (TrivialVecG ℂ G)) := isLine_unit.rightDual
    have hh : entrySum (farIso (o := o) i.out l l' hl hd).hom = 1 := by
      simp (maxDischargeDepth := 6) [farIso, entrySum_comp, entrySum_eqToHom, entrySum_unitLegIso,
        IsLine.tensor, isLine_unit, hu, hX, hlc]
    have hi := entrySum_iso_inv _ (hlc _) (isLine_out (l' (Γ.edge d))) hh
    simp only [f, m, linkChange, dif_neg hd, hh, hi, ite_self]
  rw [← Finset.prod_filter_of_ne (p := fun d => PlaquetteHasLink Γ p (Γ.edge d))
    fun d _ hd => by_contra fun hn => hd (hfar d hn)]
  refine Finset.prod_involution (fun d _ => Γ.flip d) (fun d hd => ?_)
    (fun d _ _ h => by simpa using (o.2 d).symm.trans (congrArg o.1 h)) (fun d hd => ?_) fun d _ =>
        Γ.flip_flip d
  · let A : E → ℂ := fun e => entrySum (m e).1
    let A' : E → ℂ := fun e => entrySum (m e).2
    have hf : ∀ d, f d = if o.1 d = true then A (Γ.edge d) else A' (Γ.edge d) := fun _ => rfl
    have hval : ∀ e, PlaquetteHasLink Γ p e → A e * A' e = 1 := fun e he => by
      have := entrySum_traceBasis_mul (hlc e) (isLine_out (l' e)) (h1 e) (s e)
      simpa only [A, A', m, linkChange, dif_pos he] using this
    have hee : Γ.edge (Γ.flip d) = Γ.edge d := Γ.edge_flip_eq d
    have ho : o.1 (Γ.flip d) = !o.1 d := o.2 d
    rw [hf, hf, hee, ho]
    have h := hval _ (Finset.mem_filter.1 hd).2
    cases o.1 d
    · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
      exact (mul_comm _ _).trans h
    · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
      exact h
  · simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hd ⊢
    have he : PlaquetteHasLink Γ p (Γ.edge (Γ.flip d)) := (Γ.edge_flip_eq d).symm ▸ hd.2
    refine ⟨⟨_, ?_, rfl⟩, he⟩
    change PlaquetteHasVertex Γ p (Γ.vert (Γ.flip (Γ.flip d)))
    rw [Γ.flip_flip]
    exact plaquetteHasVertex_of_plaquetteHasLink d hd.2

omit [Fintype F] in
/-- **The amplitude of a loop for a group**: the `F`-symbol form of the plaquette operator with
all symbols equal to `1`. -/
theorem loopAmplitude_vecG [IsUnitarySphericalFusion (TrivialVecG ℂ G)] (p : F) (l l' : E →
    SimpleClass (TrivialVecG ℂ G))
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)
    (ψ : ∀ v : {v // PlaquetteHasVertex Γ p v},
      𝟙_ (TrivialVecG ℂ G) ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l
          e).out) v.1)
    (χ : ∀ v : {v // PlaquetteHasVertex Γ p v},
      𝟙_ (TrivialVecG ℂ G) ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l'
          e).out) v.1) :
    loopAmplitude Γ o first p l l' hl ψ χ =
      (Nat.card G : ℂ)⁻¹ * ((Nat.card {g : G // Merges o p g l l'} : ℂ) *
        ∏ v, entrySum (ψ v) * star (entrySum (χ v))) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (SimpleClass (TrivialVecG ℂ G)) := Fintype.ofEquiv G (simpleClassEquiv ℂ _)
  have hterm : ∀ i : SimpleClass (TrivialVecG ℂ G),
      ∑ s : ∀ e, Fin (Module.finrank ℂ
          (loopColour o (loopAt p i.out) (fun e => (l e).out) e ⟶ (l' e).out)),
        ∏ v : {v // PlaquetteHasVertex Γ p v},
          daggerInner (loopedVertex Γ o first p i.out l l' hl s v.1 (ψ v)) (χ v) =
      if Merges o p (classDeg ℂ _ i) l l' then ∏ v, entrySum (ψ v) * star (entrySum (χ v))
      else 0 := by
    intro i
    split_ifs with hm
    · have h1 : ∀ e, Module.finrank ℂ
          (loopColour o (loopAt p i.out) (fun e => (l e).out) e ⟶ (l' e).out) = 1 := fun e =>
        (finrank_loopColour_hom p i l l' e).trans (if_pos (hm e))
      have hs : ∀ s, ∏ v : {v // PlaquetteHasVertex Γ p v},
          daggerInner (loopedVertex Γ o first p i.out l l' hl s v.1 (ψ v)) (χ v) =
            ∏ v, entrySum (ψ v) * star (entrySum (χ v)) := fun s => by
        simp only [daggerInner_eq_entrySum (isLine_listObj _ (fun d => (isLine_out _).signed _) _),
          Finset.prod_mul_distrib, prod_entrySum_loopedVertex p i l l' hl h1 s ψ]
      rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi]
      simp [h1]
    · obtain ⟨e, he⟩ := not_forall.1 hm
      have : IsEmpty (∀ e, Fin (Module.finrank ℂ
          (loopColour o (loopAt p i.out) (fun e => (l e).out) e ⟶ (l' e).out))) :=
        isEmpty_pi.2 ⟨e, by rw [finrank_loopColour_hom p i l l' e, if_neg he]; infer_instance⟩
      exact Finset.sum_of_isEmpty _
  unfold loopAmplitude
  rw [finsum_eq_sum_of_fintype]
  simp only [hterm, scalarDim_simpleClass_out, Complex.one_re, Real.sqrt_one, Complex.ofReal_one,
    one_mul, mul_one, Finset.prod_const_one]
  rw [← (simpleClassEquiv ℂ _).sum_comp]
  simp only [classDeg_simpleClassEquiv, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  simp [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype, scalarDim_simpleClass_out,
    ← Fintype.card_congr (simpleClassEquiv ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ))]

end FurtherTheory.StringNet
