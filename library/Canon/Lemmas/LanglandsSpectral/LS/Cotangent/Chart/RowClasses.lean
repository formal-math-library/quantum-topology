import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SplitRows

/-!
# Rows of lifts over a split square-zero extension

A lift `(E, δE)` of a torsor with connection `(T, δ)` to a split extension by `V` has a row of
`T` tensored with `V` for every section `c : T → E` of the retraction: `δE` is the connection for
which `c` is horizontal, changed by the row.  These rows exist, two of them differ by a derivative,
and lifts with one row are isomorphic.  They are natural in maps of modules and in restrictions of
charts, and so are the automorphisms of rows.

## Main definitions

* `LanglandsSpectral.IsRowOfLift`

## Main results

* `LanglandsSpectral.exists_isRowOfLift`, `LanglandsSpectral.exists_lift_isRowOfLift`
* `LanglandsSpectral.IsRowOfLift.add`, `LanglandsSpectral.IsRowOfLift.exists_add_eq`
* `LanglandsSpectral.isRestriction_twistRow_splitRows_iff`: automorphisms.
* `LanglandsSpectral.IsRowOfLift.exists_hom`, `LanglandsSpectral.IsRowOfLift.map`,
  `LanglandsSpectral.IsRowOfLift.restrict`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections (baseDerivation_map)

universe u

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

namespace HopfAlgebra.AffineTorsor.Hom

open LanglandsSpectral (twistRow)

variable {k H B B' B₁ B₁' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing B₁] [Algebra k B₁] [CommRing B₁']
  [Algebra k B₁'] [Algebra.FiniteType k H] {n : ℕ} {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {π : B' →ₐ[k] B} {E : AffineTorsor k H B'} {T : AffineTorsor k H B} (q : Hom π E T)
  {π₁ : B₁' →ₐ[k] B₁} {E₁ : AffineTorsor k H B₁'} {T₁ : AffineTorsor k H B₁} (q₁ : Hom π₁ E₁ T₁)

/-- **Automorphisms of rows are natural.** -/
theorem map_twistRow (hI : q.ker ^ 2 = ⊥) (hI₁ : q₁.ker ^ 2 = ⊥) {ψ : B' →ₐ[k] B₁'}
    (φ : Hom ψ E E₁) {v : E.rows (fun i l ↦ antipode k (d l i))} (hv : q.mapRows v = 0)
    (hv₁ : q₁.mapRows (φ.mapRows v) = 0) (a : E.A) :
    φ.toAlgHom ((twistRow hb q hI v hv).toAlgHom a) =
      (twistRow hb q₁ hI₁ (φ.mapRows v) hv₁).toAlgHom (φ.toAlgHom a) := by
  rw [twistRow_apply, twistRow_apply, map_add, φ.apply_rowDerivation]

end HopfAlgebra.AffineTorsor.Hom

namespace LanglandsSpectral

variable {k H R R' R'' S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R''] [CommRing S]
  [Algebra k S] {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  {ι : R →ₐ[k] R'} {p : R' →ₐ[k] R} {z : V →+ R'}
  {T : AffineTorsor k H (R ⊗[k] S)} {E E₂ : AffineTorsor k H (R' ⊗[k] S)}

namespace IsSplitExtension

variable (hz : IsSplitExtension ι p z)
include hz

/-- The retraction of the charts is surjective. -/
theorem surjective_map :
    Function.Surjective (Algebra.TensorProduct.map p (AlgHom.id k S)) :=
  fun x ↦ ⟨Algebra.TensorProduct.map ι (AlgHom.id k S) x, by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r s => simp [hz.retract]⟩

/-- The extension of the charts has square zero. -/
theorem ker_map_sq :
    RingHom.ker (Algebra.TensorProduct.map p (AlgHom.id k S)).toRingHom ^ 2 = ⊥ := by
  let I : Ideal (R' ⊗[k] S) := Ideal.span (Set.range fun v ↦ z v ⊗ₜ[k] (1 : S))
  have hx : ∀ x, x - Algebra.TensorProduct.map ι (AlgHom.id k S)
      (Algebra.TensorProduct.map p (AlgHom.id k S) x) ∈ I := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact I.add_mem hx hy
    | tmul r s =>
      obtain ⟨v, hv⟩ := hz.exists_eq r
      have e : r ⊗ₜ[k] s - ι (p r) ⊗ₜ[k] s = (z v ⊗ₜ[k] (1 : S)) * ((1 : R') ⊗ₜ[k] s) := by
        conv_lhs => rw [hv, add_tmul]
        simp [hz.retract, hz.map_zero]
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, e]
      exact I.mul_mem_right _ (Ideal.subset_span ⟨v, rfl⟩)
  have hle : RingHom.ker (Algebra.TensorProduct.map p (AlgHom.id k S)).toRingHom ≤ I := fun x h ↦ by
    simpa [show Algebra.TensorProduct.map p (AlgHom.id k S) x = 0 from h] using hx x
  refine eq_bot_iff.2 ((Ideal.pow_right_mono hle 2).trans ?_)
  rw [pow_two, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  simp [hz.mul_eq_zero]

/-- The kernel of a retraction of torsors has square zero. -/
theorem ker_sq (q : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E T) :
    q.ker ^ 2 = ⊥ :=
  q.ker_sq_eq_bot hz.surjective_map hz.ker_map_sq

end IsSplitExtension

variable (hz : IsSplitExtension ι p z)
  (q : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E T) {n : ℕ}

/-- The rows of tensors do not depend on the section. -/
theorem splitRows_congr {m : Fin n → Fin n → H}
    (c c' : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E)
    (h : ∀ a, q.toAlgHom (c'.toAlgHom a) = q.toAlgHom (c.toAlgHom a)) (t : T.rows m ⊗[R] V) :
    splitRows hz c' t = splitRows hz c t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v =>
    refine Subtype.ext (funext fun i ↦ ?_)
    show (z v ⊗ₜ[k] (1 : S)) • c'.toAlgHom ((x : Fin n → T.A) i) =
      (z v ⊗ₜ[k] (1 : S)) • c.toAlgHom ((x : Fin n → T.A) i)
    rw [Algebra.smul_def, Algebra.smul_def, ← sub_eq_zero, ← mul_sub]
    refine Ideal.mem_bot.1 (hz.ker_sq q ▸ (pow_two q.ker).symm ▸ Ideal.mul_mem_mul ?_ ?_)
    · exact (q.map_algebraMap _).trans (by simp [hz.map_zero])
    · exact (RingHom.sub_mem_ker_iff _).2 (h _)

/-- A map over the identity between two sections carries the rows of tensors to each other. -/
theorem mapRows_splitRows_of_apply {m : Fin n → Fin n → H}
    (f : AffineTorsor.Hom (AlgHom.id k (R' ⊗[k] S)) E E₂)
    (c : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E)
    (c₂ : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E₂)
    (h : ∀ a, f.toAlgHom (c.toAlgHom a) = c₂.toAlgHom a) (t : T.rows m ⊗[R] V) :
    f.mapRows (splitRows hz c t) = splitRows hz c₂ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v =>
    rw [splitRows_tmul, f.mapRows_smul, splitRows_tmul, AlgHom.id_apply]
    exact congrArg (_ • ·) (Subtype.ext (funext fun i ↦ h _))

variable [Algebra.FiniteType k H] {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The lift has the row `t`. -/
def IsRowOfLift (δ : Derivation k T.A T.A) (δE : Derivation k E.A E.A)
    (t : T.rows (fun i l ↦ antipode k (d l i)) ⊗[R] V) : Prop :=
  ∃ c : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E,
    (∀ a, q.toAlgHom (c.toAlgHom a) = a) ∧
      c.IsRestriction 1 δ (δE - E.rowDerivation hb (splitRows hz c t))

variable {D : Derivation k S S} {δ : Derivation k T.A T.A} {δE : Derivation k E.A E.A}
  {t : T.rows (fun i l ↦ antipode k (d l i)) ⊗[R] V}

include hb in
/-- Connections minus rows are connections. -/
theorem isConnectionOver_sub_row (hE : E.IsConnectionOver (baseDerivation R' D) δE)
    (v : E.rows (fun i l ↦ antipode k (d l i))) :
    E.IsConnectionOver (baseDerivation R' D) (δE - E.rowDerivation hb v) := by
  rw [sub_eq_add_neg, ← map_neg]
  exact hE.add_row hb (-v)

/-- A section whose connection is changed by a row gives the row. -/
theorem isRowOfLift_add_row
    (c : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E)
    (hqc : ∀ a, q.toAlgHom (c.toAlgHom a) = a) (hc : c.IsRestriction 1 δ δE)
    (t : T.rows (fun i l ↦ antipode k (d l i)) ⊗[R] V) :
    IsRowOfLift hz q hb δ (δE + E.rowDerivation hb (splitRows hz c t)) t :=
  ⟨c, hqc, by rwa [add_sub_cancel_right]⟩

/-- A lift with row zero has a horizontal section. -/
theorem IsRowOfLift.exists_horizontal
    (h : IsRowOfLift hz q hb δ δE (0 : T.rows (fun i l ↦ antipode k (d l i)) ⊗[R] V)) :
    ∃ c : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E,
      (∀ a, q.toAlgHom (c.toAlgHom a) = a) ∧ c.IsRestriction 1 δ δE := by
  obtain ⟨c, hqc, hc⟩ := h
  rw [map_zero, map_zero, sub_zero] at hc
  exact ⟨c, hqc, hc⟩

/-- **Every row is that of a lift.** -/
theorem exists_lift_isRowOfLift (hδ : T.IsConnectionOver (baseDerivation R D) δ)
    (t : T.rows (fun i l ↦ antipode k (d l i)) ⊗[R] V) :
    ∃ (E : AffineTorsor k H (R' ⊗[k] S))
      (q : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E T)
      (δE : Derivation k E.A E.A), E.IsConnectionOver (baseDerivation R' D) δE ∧
        q.IsRestriction 1 δE δ ∧ IsRowOfLift hz q hb δ δE t := by
  let c := T.baseChangeHom (Algebra.TensorProduct.map ι (AlgHom.id k S))
  have hid : ∀ x, AlgHom.id k (R ⊗[k] S) x = Algebra.TensorProduct.map p (AlgHom.id k S)
      (Algebra.TensorProduct.map ι (AlgHom.id k S) x) := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, ← hx, ← hy]
    | tmul r s => simp [hz.retract]
  let q := c.extend hid (AffineTorsor.Hom.id T)
  have hqc : ∀ a, q.toAlgHom (c.toAlgHom a) = a := c.extend_apply hid _
  obtain ⟨δ₀, h₁, h₂, h₃⟩ := c.exists_derivation δ hδ.isEquivariant hδ.apply_algebraMap
    (baseDerivation R' D) (baseDerivation_map D ι)
  have h₀ : (T.baseChange _).IsConnectionOver (baseDerivation R' D) δ₀ := ⟨h₁, h₂⟩
  have hc : c.IsRestriction 1 δ δ₀ := h₃
  have hq : q.IsRestriction 1 δ₀ δ := fun x ↦ by
    induction x using c.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | mul x a =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, q.map_algebraMap,
        h₀.apply_algebraMap, hδ.apply_algebraMap, hc a, map_one, one_mul, hqc,
        baseDerivation_map, one_mul]
  exact ⟨_, q, _, h₀.add_row hb _, hq.add_row hb (mapRows_splitRows_eq_zero hz c q t),
    isRowOfLift_add_row hz q hb c hqc hc t⟩

/-- Two sections give an automorphism over the retraction. -/
theorem exists_extend_isRestriction {t t₂ : T.rows (fun i l ↦ antipode k (d l i)) ⊗[R] V}
    {q₂ : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E₂ T}
    {δ₂ : Derivation k E₂.A E₂.A} (hE : E.IsConnectionOver (baseDerivation R' D) δE)
    (hE₂ : E₂.IsConnectionOver (baseDerivation R' D) δ₂)
    (c : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E)
    (hqc : ∀ a, q.toAlgHom (c.toAlgHom a) = a)
    (hc : c.IsRestriction 1 δ (δE - E.rowDerivation hb (splitRows hz c t)))
    (c₂ : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E₂)
    (hqc₂ : ∀ a, q₂.toAlgHom (c₂.toAlgHom a) = a)
    (hc₂ : c₂.IsRestriction 1 δ (δ₂ - E₂.rowDerivation hb (splitRows hz c₂ t₂))) :
    ∃ f : AffineTorsor.Hom (AlgHom.id k (R' ⊗[k] S)) E E₂,
      (∀ a, f.toAlgHom (c.toAlgHom a) = c₂.toAlgHom a) ∧
        (∀ a, q₂.toAlgHom (f.toAlgHom a) = q.toAlgHom a) ∧
          f.IsRestriction 1 (δE - E.rowDerivation hb (splitRows hz c t))
            (δ₂ - E₂.rowDerivation hb (splitRows hz c₂ t₂)) := by
  let f := c.extend (χ := AlgHom.id k _) (fun _ ↦ rfl) c₂
  have hf : ∀ a, f.toAlgHom (c.toAlgHom a) = c₂.toAlgHom a := c.extend_apply _ _
  refine ⟨f, hf, fun x ↦ ?_, HopfAlgebra.AffineTorsor.Hom.IsRestriction.extend
    (f := AffineTorsor.Hom.id T) hf (isConnectionOver_sub_row hb hE _)
    (isConnectionOver_sub_row hb hE₂ _) hc hc₂ fun a ↦ by simp⟩
  induction x using c.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x a => simp [hf, hqc, hqc₂, f.map_algebraMap, q.map_algebraMap, q₂.map_algebraMap]

/-- **Rows that correspond give a map of lifts** along a map of extensions; in particular lifts
with one row are isomorphic. -/
theorem IsRowOfLift.exists_hom {ι' : R →ₐ[k] R''} {p' : R'' →ₐ[k] R} {z' : V' →+ R''}
    {hz' : IsSplitExtension ι' p' z'} {E' : AffineTorsor k H (R'' ⊗[k] S)}
    {q' : AffineTorsor.Hom (Algebra.TensorProduct.map p' (AlgHom.id k S)) E' T}
    {δ' : Derivation k E'.A E'.A} {g : R' →ₐ[k] R''} (hι : ∀ r, g (ι r) = ι' r)
    (hp : ∀ r, p' (g r) = p r) (f : V →ₗ[R] V') (hg : ∀ v, g (z v) = z' (f v))
    (hE : E.IsConnectionOver (baseDerivation R' D) δE)
    (hE' : E'.IsConnectionOver (baseDerivation R'' D) δ') (h : IsRowOfLift hz q hb δ δE t)
    (h' : IsRowOfLift hz' q' hb δ δ' (f.lTensor (T.rows (fun i l ↦ antipode k (d l i))) t)) :
    ∃ φ : AffineTorsor.Hom (Algebra.TensorProduct.map g (AlgHom.id k S)) E E',
      (∀ a, q'.toAlgHom (φ.toAlgHom a) = q.toAlgHom a) ∧ φ.IsRestriction 1 δE δ' := by
  obtain ⟨c, hqc, hc⟩ := h
  obtain ⟨c', hqc', hc'⟩ := h'
  have hmap : ∀ x, Algebra.TensorProduct.map ι' (AlgHom.id k S) x =
      Algebra.TensorProduct.map g (AlgHom.id k S)
        (Algebra.TensorProduct.map ι (AlgHom.id k S) x) := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r s => simp [hι]
  have hmap' : ∀ x, Algebra.TensorProduct.map p' (AlgHom.id k S)
      (Algebra.TensorProduct.map g (AlgHom.id k S) x) =
        Algebra.TensorProduct.map p (AlgHom.id k S) x := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r s => simp [hp]
  let φ := c.extend hmap c'
  have hφ : ∀ a, φ.toAlgHom (c.toAlgHom a) = c'.toAlgHom a := c.extend_apply _ _
  have hrow := mapRows_splitRows hz c hz' c' f hg φ hφ t
  have hgen : ∀ a, δ' (c'.toAlgHom a) = φ.toAlgHom (δE (c.toAlgHom a)) := fun a ↦ by
    have e := hc a
    have e' := hc' a
    rw [Derivation.sub_apply, map_one, one_mul, sub_eq_iff_eq_add] at e e'
    rw [e, map_add, φ.apply_rowDerivation, hrow, hφ, hφ, e']
  refine ⟨φ, fun x ↦ ?_, fun x ↦ ?_⟩
  · induction x using c.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x a =>
      rw [map_mul, map_mul, map_mul, φ.map_algebraMap, q'.map_algebraMap, q.map_algebraMap, hφ,
        hqc, hqc', hmap']
  · rw [map_one, one_mul]
    induction x using c.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x a =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, φ.map_algebraMap, hφ, hgen,
        hE.apply_algebraMap, hE'.apply_algebraMap, baseDerivation_map, one_mul]

/-- Changing the section changes the row by a derivative. -/
theorem IsRowOfLift.add (hδ : T.IsConnectionOver (baseDerivation R D) δ)
    (hE : E.IsConnectionOver (baseDerivation R' D) δE) (h : IsRowOfLift hz q hb δ δE t)
    (ε : T.rows (fun i l ↦ antipode k (d l i)) ⊗[R] V) :
    IsRowOfLift hz q hb δ δE (t + (rowsDerivativeLinear hδ).rTensor V ε) := by
  obtain ⟨c, hqc, hc⟩ := h
  have hδc := isConnectionOver_sub_row hb hE (splitRows hz c t)
  have hI := hz.ker_sq q
  let u := twistRow hb q hI (splitRows hz c ε) (mapRows_splitRows_eq_zero hz c q ε)
  let c' := u.comp c (χ := Algebra.TensorProduct.map ι (AlgHom.id k S)) fun _ ↦ rfl
  have hqc' : ∀ a, q.toAlgHom (c'.toAlgHom a) = a := fun a ↦
    (q.apply_twistRow hb hI (mapRows_splitRows_eq_zero hz c q ε) (c.toAlgHom a)).trans (hqc a)
  refine ⟨c', hqc', fun a ↦ ?_⟩
  rw [splitRows_congr hz q c c' fun a ↦ (hqc' a).trans (hqc a).symm, (splitRows hz c).map_add]
  set w := splitRows hz c ((rowsDerivativeLinear hδ).rTensor V ε)
  have hw : rowsDerivative _ hδc.isEquivariant (splitRows hz c ε) = w :=
    rowsDerivative_splitRows hz c hδ hδc hc ε
  have hu : u.IsRestriction 1
      (δE - E.rowDerivation hb (splitRows hz c t) + E.rowDerivation hb 0)
      (δE - E.rowDerivation hb (splitRows hz c t) + E.rowDerivation hb (-w)) :=
    (hδc.isRestriction_twistRow_iff hb q hI (map_zero _)
      (by rw [map_neg, mapRows_splitRows_eq_zero hz c q, neg_zero]) _).2
      (by rw [hw, neg_add_cancel])
  have e := hu (c.toAlgHom a)
  rw [Derivation.add_apply (D1 := δE - _) (D2 := E.rowDerivation hb 0), map_zero,
    Derivation.zero_apply, add_zero] at e
  have hcomp : c'.toAlgHom = u.toAlgHom.comp c.toAlgHom := rfl
  rw [hcomp, AlgHom.comp_apply, AlgHom.comp_apply, map_one, one_mul]
  rw [map_one, one_mul, hc a, map_one, one_mul] at e
  rw [← e]
  simp only [Derivation.sub_apply, Derivation.add_apply, map_add, map_neg, Derivation.neg_apply]
  abel

/-- **Two rows of one lift differ by a derivative.** -/
theorem IsRowOfLift.exists_add_eq (hm : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (hδ : T.IsConnectionOver (baseDerivation R D) δ)
    (hE : E.IsConnectionOver (baseDerivation R' D) δE) (h : IsRowOfLift hz q hb δ δE t)
    {t' : T.rows (fun i l ↦ antipode k (d l i)) ⊗[R] V} (h' : IsRowOfLift hz q hb δ δE t') :
    ∃ ε, t + (rowsDerivativeLinear hδ).rTensor V ε = t' := by
  obtain ⟨c, hqc, hc⟩ := h
  obtain ⟨c', hqc', hc'⟩ := h'
  obtain ⟨f, -, hfq, hfr⟩ := exists_extend_isRestriction hz q hb hE hE c hqc hc c' hqc' hc'
  have hδc := isConnectionOver_sub_row hb hE (splitRows hz c t)
  have hI := hz.ker_sq q
  obtain ⟨w, hw, rfl⟩ := q.exists_twistRow_eq hb hI f hfq
  obtain ⟨ε, rfl⟩ := exists_splitRows_eq hz c hm q hqc hw
  rw [splitRows_congr hz q c c' fun a ↦ (hqc' a).trans (hqc a).symm] at hfr
  have e := (hδc.isRestriction_twistRow_iff hb q hI (r := 0)
    (r' := splitRows hz c t - splitRows hz c t') (map_zero _)
    (by rw [map_sub, mapRows_splitRows_eq_zero hz c q, mapRows_splitRows_eq_zero hz c q, sub_zero])
    hw).1 (by
      rw [map_zero, add_zero, show δE - E.rowDerivation hb (splitRows hz c t) +
        E.rowDerivation hb (splitRows hz c t - splitRows hz c t') =
          δE - E.rowDerivation hb (splitRows hz c t') by rw [map_sub]; abel]
      exact hfr)
  rw [rowsDerivative_splitRows hz c hδ hδc hc, ← map_sub, ← map_add] at e
  refine ⟨ε, ?_⟩
  have := splitRows_injective hz c hm ((map_zero _).trans e)
  exact sub_eq_zero.1 ((add_sub_right_comm t _ t').trans this.symm)

include hb in
/-- **Every lift has a row.** -/
theorem exists_isRowOfLift [Algebra.Smooth k H]
    (hm : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (hδ : T.IsConnectionOver (baseDerivation R D) δ)
    (hE : E.IsConnectionOver (baseDerivation R' D) δE) (hq : q.IsRestriction 1 δE δ) :
    ∃ t, IsRowOfLift hz q hb δ δE t := by
  obtain ⟨E₀, q₀, δ₀, h₀, hq₀, c, hqc, hc⟩ := exists_lift_isRowOfLift hz hb (V := V) hδ 0
  rw [map_zero, map_zero, sub_zero] at hc
  obtain ⟨v, hv, f, hfq, hfr⟩ := h₀.exists_row_lift hb q₀ hz.surjective_map hz.ker_map_sq hq₀
    q hE hq
  obtain ⟨t, rfl⟩ := exists_splitRows_eq hz c hm q₀ hqc hv
  let c' := f.comp c (χ := Algebra.TensorProduct.map ι (AlgHom.id k S)) fun _ ↦ rfl
  have hqc' : ∀ a, q.toAlgHom (c'.toAlgHom a) = a := fun a ↦ (hfq _).trans (hqc a)
  have hrow := mapRows_splitRows_of_apply hz f c c' (fun _ ↦ rfl) t
  refine ⟨t, c', hqc', fun a ↦ ?_⟩
  have e := hfr (c.toAlgHom a)
  rw [map_one, one_mul, Derivation.add_apply, map_add, f.apply_rowDerivation, hrow, hc a,
    map_one, one_mul] at e
  have hcomp : ∀ x, c'.toAlgHom x = f.toAlgHom (c.toAlgHom x) := fun _ ↦ rfl
  rw [Derivation.sub_apply, map_one, one_mul, hcomp, hcomp, e, add_sub_cancel_right]

/-- **The automorphisms of a lift with a horizontal section** are those of the rows killed by
the derivative. -/
theorem isRestriction_twistRow_splitRows_iff
    (hm : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (hδ : T.IsConnectionOver (baseDerivation R D) δ)
    (hE : E.IsConnectionOver (baseDerivation R' D) δE)
    (c : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E)
    (hc : c.IsRestriction 1 δ δE) (ε : T.rows (fun i l ↦ antipode k (d l i)) ⊗[R] V) :
    (twistRow hb q (hz.ker_sq q) (splitRows hz c ε)
        (mapRows_splitRows_eq_zero hz c q ε)).IsRestriction 1 δE δE ↔
      (rowsDerivativeLinear hδ).rTensor V ε = 0 := by
  have h := hE.isRestriction_twistRow_iff hb q (hz.ker_sq q) (map_zero _) (map_zero _)
    (mapRows_splitRows_eq_zero hz c q ε)
  rw [map_zero, add_zero] at h
  rw [h, zero_add, rowsDerivative_splitRows hz c hδ hE hc, eq_comm]
  exact ⟨fun e ↦ splitRows_injective hz c hm (e.trans (map_zero _).symm),
    fun e ↦ by rw [e, map_zero]⟩

/-- **Rows are natural in maps of modules.** -/
theorem IsRowOfLift.map {ι' : R →ₐ[k] R''} {p' : R'' →ₐ[k] R} {z' : V' →+ R''}
    {hz' : IsSplitExtension ι' p' z'} {E' : AffineTorsor k H (R'' ⊗[k] S)}
    {q' : AffineTorsor.Hom (Algebra.TensorProduct.map p' (AlgHom.id k S)) E' T}
    {g : R' →ₐ[k] R''} (hι : ∀ r, g (ι r) = ι' r) (f : V →ₗ[R] V') (hg : ∀ v, g (z v) = z' (f v))
    {δ' : Derivation k E'.A E'.A}
    (φ : AffineTorsor.Hom (Algebra.TensorProduct.map g (AlgHom.id k S)) E E')
    (hqφ : ∀ a, q'.toAlgHom (φ.toAlgHom a) = q.toAlgHom a) (hφ : φ.IsRestriction 1 δE δ')
    (h : IsRowOfLift hz q hb δ δE t) :
    IsRowOfLift hz' q' hb δ δ' (f.lTensor (T.rows (fun i l ↦ antipode k (d l i))) t) := by
  obtain ⟨c, hqc, hc⟩ := h
  let c' := φ.comp c (χ := Algebra.TensorProduct.map ι' (AlgHom.id k S)) fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r s => simp [hι]
  refine ⟨c', fun a ↦ by simp [c', hqφ, hqc], fun a ↦ ?_⟩
  rw [← mapRows_splitRows hz c hz' c' f hg φ fun a ↦ rfl]
  simp only [c', AffineTorsor.Hom.comp_toAlgHom, AlgHom.comp_apply, Derivation.sub_apply,
    ← φ.apply_rowDerivation, hφ _, map_one, one_mul]
  rw [← map_sub, ← Derivation.sub_apply]
  exact congrArg φ.toAlgHom ((hc a).trans (by simp))

/-- **Rows are natural in charts**, with the ratio of the fields as factor. -/
theorem IsRowOfLift.restrict {S' : Type u} [CommRing S'] [Algebra k S'] {h : S →ₐ[k] S'}
    {T' : AffineTorsor k H (R ⊗[k] S')} {E' : AffineTorsor k H (R' ⊗[k] S')}
    {q' : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S')) E' T'}
    {δ₁ : Derivation k T'.A T'.A} {δ' : Derivation k E'.A E'.A} {D' : Derivation k S' S'} {e : S'}
    (hT' : T'.IsConnectionOver (baseDerivation R D') δ₁)
    (hE' : E'.IsConnectionOver (baseDerivation R' D') δ')
    (F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) h) T T')
    (G : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R') h) E E')
    (hqG : ∀ a, q'.toAlgHom (G.toAlgHom a) = F.toAlgHom (q.toAlgHom a))
    (hF : F.IsRestriction ((1 : R) ⊗ₜ e) δ δ₁) (hG : G.IsRestriction ((1 : R') ⊗ₜ e) δE δ')
    (ρ : T.rows (fun i l ↦ antipode k (d l i)) →ₗ[R] T'.rows (fun i l ↦ antipode k (d l i)))
    (hρ : ∀ x, ρ x = ((1 : R) ⊗ₜ[k] e) • F.mapRows x) (ht : IsRowOfLift hz q hb δ δE t) :
    IsRowOfLift hz q' hb δ₁ δ' (ρ.rTensor V t) := by
  obtain ⟨c, hqc, hc⟩ := ht
  have hmap : ∀ x, (Algebra.TensorProduct.map (AlgHom.id k R') h).comp
      (Algebra.TensorProduct.map ι (AlgHom.id k S)) x =
        Algebra.TensorProduct.map ι (AlgHom.id k S')
          (Algebra.TensorProduct.map (AlgHom.id k R) h x) := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r s => simp
  let Gc := G.comp c (χ := (Algebra.TensorProduct.map (AlgHom.id k R') h).comp
    (Algebra.TensorProduct.map ι (AlgHom.id k S))) fun _ ↦ rfl
  let c' := F.extend hmap Gc
  have hc' : ∀ a, c'.toAlgHom (F.toAlgHom a) = G.toAlgHom (c.toAlgHom a) := F.extend_apply _ _
  refine ⟨c', fun x ↦ ?_, fun x ↦ ?_⟩
  · induction x using F.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x a =>
      rw [map_mul, map_mul, c'.map_algebraMap, q'.map_algebraMap, hc', hqG, hqc]
      congr 2
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r s => simp [hz.retract]
  · have hrow : ((1 : R') ⊗ₜ[k] e) • G.mapRows (splitRows hz c t) =
        splitRows hz c' (ρ.rTensor V t) :=
      mapRows_splitRows_restrict hz c c' F G (fun a ↦ (hc' a).symm) ρ e hρ t
    have hgen : ∀ a, (δ' - E'.rowDerivation hb (splitRows hz c' (ρ.rTensor V t)))
        (c'.toAlgHom (F.toAlgHom a)) = c'.toAlgHom (δ₁ (F.toAlgHom a)) := fun a ↦ by
      have e₁ : δE (c.toAlgHom a) - E.rowDerivation hb (splitRows hz c t) (c.toAlgHom a) =
          c.toAlgHom (δ a) := (hc a).trans (by simp)
      have he : Algebra.TensorProduct.map ι (AlgHom.id k S') ((1 : R) ⊗ₜ[k] e) =
          (1 : R') ⊗ₜ[k] e := by simp
      rw [hc', hF a, map_mul c'.toAlgHom, c'.map_algebraMap, hc', he, ← e₁, map_sub, mul_sub,
        G.apply_rowDerivation, ← HopfAlgebra.AffineTorsor.rowDerivation_smul, hrow,
          Derivation.sub_apply, hG]
    rw [map_one, one_mul]
    have hδ' := isConnectionOver_sub_row hb hE' (splitRows hz c' (ρ.rTensor V t))
    induction x using F.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x a =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, c'.map_algebraMap, hgen,
        hδ'.apply_algebraMap, hT'.apply_algebraMap, baseDerivation_map, one_mul]

end LanglandsSpectral

end
