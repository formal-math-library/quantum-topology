/-
The modules of the block of a cap with no black strand on the right.
-/
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxSeries
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxUnique
import Canon.Lemmas.GradedModule.Linear
import Canon.Lemmas.GradedModule.SimpleQuotient

/-!
# The modules of the block of a cap off the top are sums of shifts of the box

A finite-dimensional graded module of the block of a cap that the triples with a black strand on
the right of both red strands kill is a finite sum of shifts of the module `L` of the box, one for
each element of a homogeneous basis of its part at the box. So `L` has only scalar endomorphisms
and no maps to its other shifts, and such a module with only scalar endomorphisms is a shift of
`L`. This is the step of the proof of Webster's Proposition 7.11 that recognises `L`.

## Main results

* `FloerLinks.Webster.exists_bijective_sum_boxObj`: the sum of shifts.
* `FloerLinks.Webster.exists_retraction_boxObj`: maps from and to a shift.
* `FloerLinks.Webster.hom_boxObj_shift_eq_zero`, `FloerLinks.Webster.exists_smul_id_boxObj`
* `FloerLinks.Webster.nonempty_iso_boxObj_of_end`: the recognition of a shift of `L`.
-/

noncomputable section

universe u v

open CategoryTheory QuantumGroup KLR KLR.CupCap FoamCat.Webster

namespace FloerLinks.Webster

section Graded

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜]

/-- The fixed vectors of an idempotent of degree `0` in a finite-dimensional graded module have a
homogeneous basis. -/
theorem exists_homogeneous_fixed_basis (M : GradedModuleCatB 𝒜)
    (hfin : Module.Finite k (RestrictScalars k A M.carrier)) {e : A} (he : e * e = e)
    (he0 : e ∈ 𝒜 0) :
    ∃ (m : ℕ) (n : Fin m → ℤ) (v : Fin m → M.carrier),
      (∀ i, v i ∈ M.deg (n i) ∧ e • v i = v i) ∧
      (∀ r : Fin m → k, ∑ i, algebraMap k A (r i) • v i = 0 → r = 0) ∧
      ∀ x : M.carrier, ∃ r : Fin m → k, e • x = ∑ i, algebraMap k A (r i) • v i := by
  classical
  let _ : Module k M.carrier := Module.compHom M.carrier (algebraMap k A)
  have : Module.Finite k M.carrier := (Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv k A M.carrier with map_smul' := fun _ _ => rfl } :
      RestrictScalars k A M.carrier ≃ₗ[k] M.carrier)).1 hfin
  let H : Set M.carrier := {x | (∃ n, x ∈ M.deg n) ∧ e • x = x}
  obtain ⟨B, hBH, hspan, hind⟩ := exists_linearIndependent k H
  have : Fintype B := hind.setFinite.fintype
  let e' := Fintype.equivFin B
  let v : Fin (Fintype.card B) → M.carrier := fun i => (e'.symm i).1
  have hv : ∀ i, v i ∈ H := fun i => hBH (e'.symm i).2
  choose n hn using fun i => (hv i).1
  have hrange : Set.range v = B := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (e'.symm i).2, fun hx => ⟨e' ⟨x, hx⟩, by simp [v]⟩⟩
  refine ⟨_, n, v, fun i => ⟨hn i, (hv i).2⟩, fun r hr => funext
    (Fintype.linearIndependent_iff.1 (hind.comp _ e'.symm.injective) r hr), fun x => ?_⟩
  have hx : e • x ∈ Submodule.span k H := by
    induction x using GradedModule.induction_of_isInternal M.isInternal with
    | zero => rw [smul_zero]; exact zero_mem _
    | homogeneous l x hx =>
      exact Submodule.subset_span ⟨⟨0 + l, M.smul_mem he0 hx⟩, by rw [smul_smul, he]⟩
    | add x y hx hy => rw [smul_add]; exact add_mem hx hy
  rw [← hspan, ← hrange] at hx
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hx
  exact ⟨r, hr.symm⟩

/-- A bijective sum of maps of given degrees from one module splits off a shift of it. -/
theorem exists_retraction_shift {L M : GradedModuleCatB 𝒜} {m : ℕ} (a : Fin (m + 1) → ℤ)
    (g : Fin (m + 1) → L.carrier →ₗ[A] M.carrier)
    (hg : ∀ i j x, x ∈ L.deg j → g i x ∈ M.deg (j + a i))
    (hbij : Function.Bijective fun c : Fin (m + 1) → L.carrier => ∑ i, g i (c i)) :
    ∃ (f : L.shift (a 0) ⟶ M) (h : M ⟶ L.shift (a 0)), f ≫ h = 𝟙 _ := by
  classical
  let f : ∀ i, L.shift (a i) ⟶ M := fun i => GradedModuleCatB.ofLinearMap (M := L.shift (a i))
    (g i) fun j x hx => by
      have h := hg i (j - a i) x hx
      rwa [sub_add_cancel] at h
  let Φ : (Fin (m + 1) → L.carrier) →ₗ[A] M.carrier :=
    ∑ i, (g i).comp (LinearMap.proj i)
  have hΦ : ∀ c, Φ c = ∑ i, g i (c i) := fun c => by simp [Φ]
  let E := LinearEquiv.ofBijective Φ (by rwa [show ⇑Φ = _ from funext hΦ])
  refine ⟨f 0, GradedModuleCatB.ofLinearMap (N := L.shift (a 0))
    ((LinearMap.proj 0).comp E.symm.toLinearMap) fun j x hx => ?_, ?_⟩
  · let c : Fin (m + 1) → L.carrier := fun i =>
      GradedModule.component (L.shift (a i)).isInternal j (E.symm x i)
    have h : c = E.symm x := by
      refine E.injective ?_
      rw [E.apply_symm_apply]
      refine (hΦ c).trans ?_
      show ∑ i, (f i).1 (c i) = x
      rw [Finset.sum_congr rfl fun i _ =>
        (GradedModuleCatB.component_hom_apply (f i) j (E.symm x i)).symm, ← map_sum]
      rw [show ∑ i, (f i).1 (E.symm x i) = x from (hΦ _).symm.trans (E.apply_symm_apply x)]
      exact GradedModule.component_of_mem M.isInternal hx
    show E.symm x 0 ∈ (L.shift (a 0)).deg j
    rw [← h]
    exact GradedModule.component_mem _ _ _
  · refine GradedModuleCatB.hom_ext_apply fun (x : L.carrier) => ?_
    show E.symm (g 0 x) 0 = x
    have h : g 0 x = E (Pi.single 0 x) := by
      refine Eq.symm ((hΦ _).trans ((Fintype.sum_eq_single 0 fun i hi => ?_).trans ?_))
      · rw [Pi.single_eq_of_ne hi, map_zero]
      · rw [Pi.single_eq_same]
    rw [h, E.symm_apply_apply, Pi.single_eq_same]

variable {L : GradedModuleCatB 𝒜} {e : A} {gen : L.carrier} {d : ℤ}
  (hgen : gen ∈ L.deg d) (hfix : e • gen = gen) (hspan : ∀ x : L.carrier, ∃ z : A, z • gen = x)
  (hline : ∀ x : L.carrier, ∃ r : k, e • x = algebraMap k A r • gen)

include hgen hfix hspan hline

/-- A module generated at a homogeneous vector with a line as fixed part has no maps to its
other shifts. -/
theorem hom_shift_eq_zero_of_line {a : ℤ} (ha : a ≠ 0) (f : L ⟶ L.shift a) : f = 0 := by
  refine GradedModuleCatB.hom_ext_apply fun x => ?_
  obtain ⟨z, rfl⟩ := hspan x
  set y : L.carrier := f.1 gen with hy
  obtain ⟨r, hr⟩ := hline y
  have hby : e • y = y := (f.1.map_smul e gen).symm.trans (congrArg f.1 hfix)
  rw [hby] at hr
  have hdeg : y ∈ L.deg (d - a) := GradedModuleCatB.hom_mem_deg f hgen
  have hdeg' : y ∈ L.deg d := by
    rw [hr]
    have h := L.smul_mem (SetLike.algebraMap_mem_graded 𝒜 r) hgen
    rwa [zero_add] at h
  have hy0 : y = 0 := by
    rw [← GradedModule.component_of_mem L.isInternal hdeg']
    exact GradedModule.component_of_mem_ne _ hdeg (by omega)
  show (f.1 (z • gen) : L.carrier) = 0
  exact (f.1.map_smul z gen).trans ((congrArg (fun t : L.carrier => z • t) hy0).trans (smul_zero z))

omit hgen in
/-- A module generated at a vector with a line as fixed part has only scalar endomorphisms. -/
theorem exists_smul_id_of_line (f : L ⟶ L) : ∃ r : k, r • 𝟙 L = f := by
  obtain ⟨r, hr⟩ := hline (f.1 gen)
  rw [← f.1.map_smul, hfix] at hr
  refine ⟨r, GradedModuleCatB.hom_ext_apply fun x => ?_⟩
  obtain ⟨z, rfl⟩ := hspan x
  show algebraMap k A r • (z • gen) = f.1 (z • gen)
  rw [f.1.map_smul, hr, GradedModuleCatB.smul_algebraMap_smul]

omit hgen hfix hspan hline in
/-- A shift of a module that is not zero has a nonzero identity. -/
theorem id_shift_ne_zero {P : ObjectProperty (GradedModuleCatB 𝒜)} (X : P.FullSubcategory)
    {a : ℤ} (hX : X.obj = L.shift a) (hne : gen ≠ 0) : 𝟙 X ≠ 0 := by
  intro h
  obtain ⟨X, hP⟩ := X
  subst hX
  refine hne ?_
  exact congrArg (fun φ : (⟨L.shift a, hP⟩ : P.FullSubcategory) ⟶ ⟨L.shift a, hP⟩ =>
    (φ.hom.1 gen : L.carrier)) h

omit hgen in
/-- The same in a full subcategory of graded modules. -/
theorem exists_smul_id_of_line_fullSubcategory {P : ObjectProperty (GradedModuleCatB 𝒜)}
    (hP : P L) (f : (⟨L, hP⟩ : P.FullSubcategory) ⟶ ⟨L, hP⟩) :
    ∃ r : k, r • 𝟙 (⟨L, hP⟩ : P.FullSubcategory) = f := by
  obtain ⟨r, hr⟩ := exists_smul_id_of_line hfix hspan hline f.hom
  exact ⟨r, ObjectProperty.hom_ext _ hr⟩

end Graded

/-- A retraction of objects of a full subcategory, from one of the underlying objects. -/
theorem exists_retraction_fullSubcategory {𝒞 : Type*} [Category 𝒞] {P : ObjectProperty 𝒞}
    (X Y : P.FullSubcategory) (h : ∃ (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ X.obj), f ≫ g = 𝟙 X.obj) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X := by
  obtain ⟨f, g, hfg⟩ := h
  exact ⟨ObjectProperty.homMk f, ObjectProperty.homMk g, ObjectProperty.hom_ext _ hfg⟩

/-- A retract of an object with only scalar endomorphisms is isomorphic to it, if it is not
zero. -/
theorem nonempty_iso_of_retraction {k : Type*} [Field k] {𝒞 : Type*} [Category 𝒞]
    [Preadditive 𝒞] [Linear k 𝒞] {X Y : 𝒞} (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X)
    (hX : 𝟙 X ≠ 0) (hend : ∀ φ : Y ⟶ Y, ∃ r : k, r • 𝟙 Y = φ) : Nonempty (Y ≅ X) := by
  obtain ⟨r, hr⟩ := hend (g ≫ f)
  refine ⟨⟨g, f, ?_, hfg⟩⟩
  have h : f ≫ (g ≫ f) = f := by rw [← Category.assoc, hfg, Category.id_comp]
  rw [← hr, Linear.comp_smul, Category.comp_id] at h
  have hf : f ≠ 0 := fun h0 => hX (by rw [← hfg, h0, Limits.zero_comp])
  have h2 : (r - 1) • f = 0 := by rw [sub_smul, one_smul, h, sub_self]
  rw [← hr, sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hf), one_smul]

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) {k : Type v}
  [Field k] (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I)
  (lam : I → ℕ)

/-- The shift `L(a)` of the module of the box. -/
abbrev boxShifted (a : ℤ) : Mod C Q D ![lam, dualWeight C w lam] (content C w lam) :=
  (gradingShift C Q D ![lam, dualWeight C w lam] (content C w lam) a).obj (boxObj C D Q w lam)

/-- The generator of the module of the box. -/
abbrev boxGen : (boxObj C D Q w lam).obj.carrier :=
  ofVector (boxClass C D Q w lam (boxElt C Q w lam))

omit [Fintype I] [DecidableEq I] in
/-- The generator has degree `-D σ`. -/
theorem boxGen_mem_deg :
    boxGen C D Q w lam ∈ (boxObj C D Q w lam).obj.deg (-((D : ℤ) * boxShift C w lam)) :=
  (mem_pairObj_deg C D Q w lam (dualWeight C w lam)).2 ⟨boxElt C Q w lam, by
    rw [neg_add_cancel]
    exact boxIdem_mem_grading C Q D w lam (dualWeight C w lam), rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- Every element of the module is a multiple of the generator. -/
theorem exists_smul_boxGen (x : (boxObj C D Q w lam).obj.carrier) :
    ∃ z : Block C Q w lam (dualWeight C w lam), z • boxGen C D Q w lam = x := by
  obtain ⟨z, rfl⟩ := pairClass_surjective C D Q w lam (dualWeight C w lam) x
  exact ⟨z, (smul_pairClass C D Q w lam (dualWeight C w lam) z _).trans
    (congrArg ofVector (boxClass_mul_boxElt C D Q w lam z))⟩

omit [Fintype I] [DecidableEq I] in
/-- A homogeneous element fixed by the box idempotent, in a module killed off the top, is the
image of the generator under a map of its degree on the module of the box. -/
theorem exists_linearMap_boxGen {M : Mod C Q D ![lam, dualWeight C w lam] (content C w lam)}
    (hM : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) < Multiset.card (content C w lam) →
        ∀ x : M.obj.carrier, TensorProductAlgebra.idem Q _ s • x = 0)
    {n : ℤ} {v : M.obj.carrier} (hv : v ∈ M.obj.deg n) (hbv : boxElt C Q w lam • v = v) :
    ∃ g : (boxObj C D Q w lam).obj.carrier →ₗ[Block C Q w lam (dualWeight C w lam)] M.obj.carrier,
      g (boxGen C D Q w lam) = v ∧ ∀ j x, x ∈ (boxObj C D Q w lam).obj.deg j →
        g x ∈ M.obj.deg (j + (n + D * boxShift C w lam)) := by
  let R := Block C Q w lam (dualWeight C w lam)
  have hmul : ∀ (a b : R) (m : M.obj.carrier), (a * b) • m = a • b • m :=
    (Module.toDistribMulAction (R := R) (M := M.obj.carrier)).toMulAction.mul_smul
  refine ⟨Submodule.liftQ _ (LinearMap.toSpanSingleton R M.obj.carrier v)
    (Submodule.span_le.2 fun z hz => ?_), hbv, fun j x hx => ?_⟩
  · show (show R from z) • v = 0
    rcases hz with rfl | ⟨s, hs, m, y, -, rfl⟩
    · show (1 - boxElt C Q w lam) • v = 0
      rw [sub_smul, one_smul, hbv, sub_self]
    · show (TensorProductAlgebra.idem Q _ s * y * boxElt C Q w lam) • v = 0
      rw [hmul, hmul]
      exact hM s hs _
  · obtain ⟨z, hz, e⟩ := (mem_pairObj_deg C D Q w lam (dualWeight C w lam)).1 hx
    rw [← show ofVector (boxClass C D Q w lam z) = x from e]
    show z • v ∈ M.obj.deg _
    have h := M.obj.smul_mem hz hv
    rwa [show j + D * boxShift C w lam + n = j + (n + D * boxShift C w lam) by ring] at h

variable (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
include hC hw

/-- The part at the box is the line of the generator. -/
theorem exists_boxElt_smul_eq (x : (boxObj C D Q w lam).obj.carrier) :
    ∃ r : k, boxElt C Q w lam • x = algebraMap k (Block C Q w lam (dualWeight C w lam)) r •
      boxGen C D Q w lam := by
  obtain ⟨z, rfl⟩ := pairClass_surjective C D Q w lam (dualWeight C w lam) x
  obtain ⟨t, t0, t1, tl, hsplit⟩ := exists_boxTriple C Q w lam
  obtain ⟨r, hr⟩ := exists_boxIdem_mul_eq_smul C Q w lam hC hw t0 t1 tl hsplit z
  refine ⟨r, (smul_pairClass C D Q w lam (dualWeight C w lam) _ z).trans (Eq.trans ?_
    (smul_pairClass C D Q w lam (dualWeight C w lam) _ _).symm)⟩
  show ofVector (boxClass C D Q w lam (boxElt C Q w lam * z)) = _
  rw [← boxClass_mul_boxElt, hr, Algebra.smul_def]

omit [Fintype I] [DecidableEq I] hC hw in
/-- The box idempotent fixes the generator. -/
theorem boxElt_smul_boxGen : boxElt C Q w lam • boxGen C D Q w lam = boxGen C D Q w lam :=
  (smul_pairClass C D Q w lam (dualWeight C w lam) _ _).trans (congrArg (fun z => ofVector (boxClass C D Q w lam z))
    (boxElt_mul_self C Q w lam))

/-- **A module killed off the top is a finite sum of shifts of the module of the box.** -/
theorem exists_bijective_sum_boxObj
    {M : Mod C Q D ![lam, dualWeight C w lam] (content C w lam)}
    (hM : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) < Multiset.card (content C w lam) →
        ∀ x : M.obj.carrier, TensorProductAlgebra.idem Q _ s • x = 0) :
    ∃ (m : ℕ) (a : Fin m → ℤ) (g : Fin m → (boxObj C D Q w lam).obj.carrier
        →ₗ[Block C Q w lam (dualWeight C w lam)] M.obj.carrier),
      (∀ i j x, x ∈ (boxObj C D Q w lam).obj.deg j → g i x ∈ M.obj.deg (j + a i)) ∧
      Function.Bijective fun c : Fin m → (boxObj C D Q w lam).obj.carrier => ∑ i, g i (c i) := by
  classical
  let R := Block C Q w lam (dualWeight C w lam)
  obtain ⟨m, n, v, hv, hindv, hspanv⟩ := exists_homogeneous_fixed_basis (k := k)
    (𝒜 := TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, dualWeight C w lam]
      (content C w lam)) M.obj M.property
    (boxElt_mul_self C Q w lam) (boxIdem_mem_grading C Q D w lam (dualWeight C w lam))
  choose g hg hgd using fun i => exists_linearMap_boxGen C D Q w lam hM (hv i).1 (hv i).2
  refine ⟨m, fun i => n i + D * boxShift C w lam, g, hgd, ?_⟩
  let Φ : (Fin m → (boxObj C D Q w lam).obj.carrier) →ₗ[R] M.obj.carrier :=
    ∑ i, (g i).comp (LinearMap.proj i)
  have hΦ : ∀ c, Φ c = ∑ i, g i (c i) := fun c => by simp [Φ]
  rw [show (fun c => ∑ i, g i (c i)) = ⇑Φ from (funext hΦ).symm]
  refine bijective_of_boxElt C Q w lam hC hw
    (M := Fin m → (boxObj C D Q w lam).obj.carrier) (N := M.obj.carrier)
    (fun s hs c => funext fun i => idem_smul_boxObj_eq_zero C D Q w lam hC hw hs (c i)) hM Φ
    (fun c hc => ?_) fun x => ?_
  · choose r hr using fun i => exists_boxElt_smul_eq C D Q w lam hC hw (c i)
    have h0 : ∑ i, algebraMap k R (r i) • v i = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((hΦ _).symm.trans hc)
      show _ = g i (boxElt C Q w lam • c i)
      rw [hr i, map_smul, hg i]
    funext i
    show boxElt C Q w lam • c i = 0
    rw [hr i, hindv r h0, Pi.zero_apply, map_zero, zero_smul]
  · obtain ⟨r, hr⟩ := hspanv x
    refine ⟨fun i => algebraMap k R (r i) • boxGen C D Q w lam, (hΦ _).trans ?_⟩
    rw [hr]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hg i]

/-- **A nonzero module killed off the top has a shift of the module of the box as a retract.** -/
theorem exists_retraction_boxObj
    {M : Mod C Q D ![lam, dualWeight C w lam] (content C w lam)}
    (hM : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) < Multiset.card (content C w lam) →
        ∀ x : M.obj.carrier, TensorProductAlgebra.idem Q _ s • x = 0)
    (hne : ∃ x : M.obj.carrier, x ≠ 0) :
    ∃ (a : ℤ) (f : boxShifted C D Q w lam a ⟶ M) (g : M ⟶ boxShifted C D Q w lam a),
      f ≫ g = 𝟙 _ := by
  obtain ⟨m, a, g, hg, hbij⟩ := exists_bijective_sum_boxObj C D Q w lam hC hw hM
  obtain ⟨x₀, hx₀⟩ := hne
  rcases m with _ | m
  · obtain ⟨c, hc⟩ := hbij.2 x₀
    exact absurd (hc.symm.trans (by simp)) hx₀
  exact ⟨a 0, exists_retraction_fullSubcategory (boxShifted C D Q w lam (a 0)) M
    (exists_retraction_shift a g hg hbij)⟩

/-- The module of the box has no maps to its other shifts. -/
theorem hom_boxObj_shift_eq_zero {a : ℤ} (ha : a ≠ 0)
    (f : boxObj C D Q w lam ⟶ boxShifted C D Q w lam a) : f = 0 :=
  ObjectProperty.hom_ext _ (hom_shift_eq_zero_of_line (boxGen_mem_deg C D Q w lam)
    (boxElt_smul_boxGen C D Q w lam) (exists_smul_boxGen C D Q w lam)
    (exists_boxElt_smul_eq C D Q w lam hC hw) ha f.hom)

/-- The module of the box has only scalar endomorphisms. -/
theorem exists_smul_id_boxObj (f : boxObj C D Q w lam ⟶ boxObj C D Q w lam) :
    ∃ r : k, r • 𝟙 (boxObj C D Q w lam) = f :=
  exists_smul_id_of_line_fullSubcategory (boxElt_smul_boxGen C D Q w lam)
    (exists_smul_boxGen C D Q w lam) (exists_boxElt_smul_eq C D Q w lam hC hw)
    (boxObj C D Q w lam).property f

/-- **A nonzero module killed off the top with only scalar endomorphisms is a shift of the
module of the box.** -/
theorem nonempty_iso_boxObj_of_end
    {M : Mod C Q D ![lam, dualWeight C w lam] (content C w lam)}
    (hM : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) < Multiset.card (content C w lam) →
        ∀ x : M.obj.carrier, TensorProductAlgebra.idem Q _ s • x = 0)
    (hne : ∃ x : M.obj.carrier, x ≠ 0) (hend : ∀ g : M ⟶ M, ∃ r : k, r • 𝟙 M = g) :
    ∃ a, Nonempty (M ≅ boxShifted C D Q w lam a) := by
  obtain ⟨a, f, g, hfg⟩ := exists_retraction_boxObj C D Q w lam hC hw hM hne
  exact ⟨a, nonempty_iso_of_retraction f g hfg
    (id_shift_ne_zero (L := (boxObj C D Q w lam).obj) (gen := boxGen C D Q w lam) (a := a)
      (boxShifted C D Q w lam a) rfl (boxClass_boxElt_ne_zero C D Q w lam hC hw)) hend⟩

end FloerLinks.Webster

end
