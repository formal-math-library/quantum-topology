/-
The differentials on an assembled map with values in a pulled back line bundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyNodes
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblySections
import Canon.Lemmas.GromovWitten.FixedMaps.CoverPoles
import Canon.Lemmas.GromovWitten.FixedMaps.LineFormResidues
import Canon.Lemmas.GromovWitten.FixedMaps.LineParts
import Canon.Lemmas.GromovWitten.FixedMaps.PoleForms

/-!
# Differentials on an assembled map

Let `f` be a stable map that is put together from stable curves and covers.  A regular differential
of its curve with values in the pull back of `O(l)` is given by its restrictions to the parts.

## Main definitions

* `GromovWitten.FixedMaps.IsAssembly.vertexForm`: the restriction to the curve of a vertex.
* `GromovWitten.FixedMaps.IsAssembly.formPolynomial`: the restriction to a cover.
* `GromovWitten.FixedMaps.IsAssembly.formCoordinates`: all of them together.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.injective_formCoordinates`
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier} {l : ℤ}

variable (f j) in
/-- The branches of the nodes and the ends of the covers. -/
def endSet : Set f.curve.carrier :=
  branches f.curve.node ∪ range fun s : Fin e × Bool => j s.1 (endPoint s.2)

theorem finite_endSet : (endSet f j).Finite :=
  ((finite_range _).union (finite_range _)).union (finite_range _)

/-- The residues at two points that are glued are opposite. -/
theorem exists_opposite_residues {g n d : ℕ} {f : StableMap g n d}
    {θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ} (hθ : θ ∈ lineForms f.curve.node f.toFun l)
    {x y : f.curve.carrier} (h : s(x, y) ∈ f.curve.nodePairs) {b : Bool}
    (hb : f.toFun x ≠ framePole b) :
    ∃ r, HasSimpleResidue (θ b) x r ∧ HasSimpleResidue (θ b) y (-r) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
  · subst h1 h2
    exact hθ.2.2 b k hb
  · subst h1 h2
    obtain ⟨r, h3, h4⟩ := hθ.2.2 b k (f.toFun_node k ▸ hb)
    exact ⟨-r, h4, by rwa [neg_neg]⟩

variable (Γ m) in
/-- Two ends of covers **meet at a point**, the first one in the order of the slots. -/
def IsCrossing (s t : Fin e × Bool) : Prop :=
  IsPoint Γ m (slotVertex Γ m (.inl s)) ∧
    slots Γ m (slotVertex Γ m (.inl s)) = [.inl s, .inl t]

variable (Γ m) in
/-- The points at which two covers meet. -/
abbrev Crossing : Type :=
  {p : (Fin e × Bool) × (Fin e × Bool) // IsCrossing Γ m p.1 p.2}

theorem IsCrossing.ne {s t : Fin e × Bool} (h : IsCrossing Γ m s t) : s ≠ t := fun hst => by
  have h1 := nodup_slots (Γ := Γ) (m := m) (v := slotVertex Γ m (.inl s))
  rw [h.2, hst] at h1
  simp at h1

theorem IsCrossing.slotVertex_eq {s t : Fin e × Bool} (h : IsCrossing Γ m s t) :
    slotVertex Γ m (.inl t) = slotVertex Γ m (.inl s) :=
  mem_slots.1 (by rw [h.2]; simp)

/-- An end meets one other end at most. -/
theorem IsCrossing.eq {s t t' : Fin e × Bool} (h : IsCrossing Γ m s t) (h' : IsCrossing Γ m s t') :
    t = t' := by
  have h1 := h.2.symm.trans h'.2
  simpa using h1

/-- The order of the two ends at a point is determined. -/
theorem IsCrossing.not_isCrossing {s t t' : Fin e × Bool} (h : IsCrossing Γ m s t) :
    ¬ IsCrossing Γ m t' s := fun h' => by
  have h1 := h.2.symm.trans ((congrArg (slots Γ m) h'.slotVertex_eq).trans h'.2)
  simp only [List.cons.injEq, Sum.inl.injEq, and_true] at h1
  exact h'.ne h1.1.symm

/-- Two ends at a point meet there. -/
theorem isCrossing_or {s t : Fin e × Bool} (hst : s ≠ t)
    (h : slotVertex Γ m (.inl s) = slotVertex Γ m (.inl t))
    (hs : IsPoint Γ m (slotVertex Γ m (.inl s))) : IsCrossing Γ m s t ∨ IsCrossing Γ m t s := by
  have h1 : Sum.inl s ∈ slots Γ m (slotVertex Γ m (.inl s)) := mem_slots.2 rfl
  have h2 : Sum.inl t ∈ slots Γ m (slotVertex Γ m (.inl s)) := mem_slots.2 h.symm
  have h3 : (slots Γ m (slotVertex Γ m (.inl s))).length ≤ 2 := le_of_add_le_right hs
  rw [IsCrossing, IsCrossing, ← h]
  match hL : slots Γ m (slotVertex Γ m (.inl s)) with
  | [] => simp [hL] at h1
  | [x] =>
    rw [hL, List.mem_singleton] at h1 h2
    exact absurd (Sum.inl_injective (h1.trans h2.symm)) hst
  | [x, y] =>
    rw [hL] at h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp_all
  | x :: y :: z :: L => simp [hL] at h3

/-- A polynomial is determined by its values off `0`. -/
theorem eq_of_eval_div {p q : Polynomial ℂ} (h : ∀ z ≠ 0, p.eval z / z = q.eval z / z) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q <| (finite_singleton (0 : ℂ)).infinite_compl.mono
    fun z hz => (div_left_inj' hz).1 (h z hz)

namespace IsAssembly

theorem mem_endSet_curve (hA : IsAssembly Γ m C f i j) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) :
    i v ⁻¹' endSet f j = branches (C v).node ∪ (C v).mark '' endMarks Γ m v (N v) := by
  ext x
  rw [mem_preimage, endSet, mem_union, hA.mem_branches_curve hv, or_iff_left]
  rintro ⟨s, hs⟩
  exact hA.curve_ne_cover hv x _ _ hs.symm

theorem mem_endSet_cover (hA : IsAssembly Γ m C f i j) (k : Fin e) :
    j k ⁻¹' endSet f j = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  ext z
  constructor
  · rintro (h | ⟨s, hs⟩)
    · obtain ⟨s, rfl⟩ := hA.exists_eq_endPoint h
      cases s <;> simp [endPoint]
    · rw [← (hA.cover_injective hs).2]
      obtain ⟨k', s⟩ := s
      cases s <;> simp [endPoint]
  · rintro (rfl | rfl)
    exacts [.inr ⟨(k, false), rfl⟩, .inr ⟨(k, true), rfl⟩]

theorem exists_toFun_eq_framePole (hA : IsAssembly Γ m C f i j) {y : f.curve.carrier}
    (hy : y ∈ endSet f j) : ∃ b, f.toFun y = framePole b := by
  obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 y
  · exact ⟨_, ((hA.curve v v.2).2.2 x).trans (framePole_not _).symm⟩
  · have hz : z ∈ j k ⁻¹' endSet f j := hy
    rw [hA.mem_endSet_cover] at hz
    obtain rfl | rfl := hz
    · exact ⟨_, (hA.toFun_endPoint (k, false)).trans (framePole_not _).symm⟩
    · exact ⟨_, (hA.toFun_endPoint (k, true)).trans (framePole_not _).symm⟩

/-- **The restriction to a cover** of the first coefficient of a differential is `p(z) dz / z` for a
polynomial `p`, which gives also the residues at the ends. -/
theorem exists_formPolynomial (hA : IsAssembly Γ m C f i j)
    {θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ} (hθ : θ ∈ lineForms f.curve.node f.toFun l)
    (k : Fin e) : ∃ p : Polynomial ℂ,
      (∀ z ≠ 0, pullForm (j k) (θ false) ⟨chartZero, chartZero_mem_atlas⟩ z = p.eval z / z) ∧
      (∀ r : ℕ, l * (Γ.degree k : ℕ) < r → p.coeff r = 0) ∧
      HasSimpleResidue (θ false) (j k ((0 : ℂ) : OnePoint ℂ)) (p.coeff 0) ∧
      (∀ r : ℕ, r = l * (Γ.degree k : ℕ) → HasSimpleResidue (θ true) (j k ∞) (-p.coeff r)) ∧
      (p = 0 → HasSimpleResidue (θ true) (j k ∞) 0) := by
  obtain ⟨h1, h2, h3⟩ := hA.cover k
  have hc := f.mdifferentiable.continuous
  have hr : ∀ b y, ∃ r, f.toFun y ≠ framePole b → HasSimpleResidue (θ b) y r := fun b y => by
    by_cases hy : f.toFun y = framePole b
    · exact ⟨0, fun h => (h hy).elim⟩
    · obtain ⟨r, hr, -⟩ := exists_hasSimpleResidue_of_mem_lineForms hc f.toFun_node hθ hy
      exact ⟨r, fun _ => hr⟩
  choose α hα using hr
  obtain ⟨θ', hθ', heq⟩ := exists_hasLinePoles_of_mem_lineForms hθ finite_endSet hc
    subset_union_left (fun x hx => hA.exists_toFun_eq_framePole hx) fun b x _ hb => hα b x hb
  have hσ := hθ'.pullForm finite_endSet.isClosed hc h2 h1
  rw [hA.mem_endSet_cover, show f.toFun ∘ j k = OnePoint.map fun z : ℂ => z ^ (Γ.degree k : ℕ) from
    funext h3] at hσ
  obtain ⟨p, hp, hp1, hp2, hp3⟩ := hσ.exists_polynomial (Γ.degree_pos k).ne'
  have hr : HasSimpleResidue (θ true) (j k ∞) (α true (j k ∞)) :=
    hα true _ ((hA.toFun_endPoint (k, true)).trans_ne (endPoint_ne_framePole _))
  refine ⟨p, fun z hz => ?_, hp1, ?_, fun r h => ?_, fun h => ?_⟩
  · rw [← hp z hz]
    refine pullForm_congr fun e' he' => (heq false e' _ (e'.1.map_source he') ?_).symm
    rw [e'.1.left_inv he', ← mem_preimage, hA.mem_endSet_cover]
    exact not_or.2 ⟨fun h => hz (OnePoint.coe_injective h), OnePoint.coe_ne_infty z⟩
  · rw [hp2]
    exact hα false _ ((hA.toFun_endPoint (k, false)).trans_ne (endPoint_ne_framePole _))
  · rwa [hp3 r h, neg_neg]
  · have h1 := hσ.hasSimpleResidue true ∞ (.inr rfl) fun h =>
      OnePoint.infty_ne_coe _ ((map_pow_eq_framePole_iff (Γ.degree_pos k).ne').1 h)
    have h2 := hσ.eq_zero fun z hz => by rw [hp z hz, h, Polynomial.eval_zero, zero_div]
    rw [show pullForm (j k) (θ' true) = 0 from congrFun h2 true] at h1
    rwa [h1.unique (s := 0) (by simp [HasSimpleResidue])] at hr

/-- **The restriction to a cover**, as the polynomial `p` for which the first coefficient is
`p(z) dz / z`. -/
def formPolynomial (hA : IsAssembly Γ m C f i j) (l : ℤ) (k : Fin e) :
    lineForms f.curve.node f.toFun l →ₗ[ℂ] Polynomial ℂ where
  toFun θ := (hA.exists_formPolynomial θ.2 k).choose
  map_add' θ η := eq_of_eval_div fun z hz => by
    rw [← (hA.exists_formPolynomial (θ + η).2 k).choose_spec.1 z hz, Polynomial.eval_add, add_div,
      ← (hA.exists_formPolynomial θ.2 k).choose_spec.1 z hz,
      ← (hA.exists_formPolynomial η.2 k).choose_spec.1 z hz]
    exact congrFun (congrFun (map_add (pullForm (j k)) _ _) _) z
  map_smul' c θ := eq_of_eval_div fun z hz => by
    rw [← (hA.exists_formPolynomial (c • θ).2 k).choose_spec.1 z hz, RingHom.id_apply,
      Polynomial.eval_smul, smul_eq_mul, mul_div_assoc,
      ← (hA.exists_formPolynomial θ.2 k).choose_spec.1 z hz]
    exact congrFun (congrFun (map_smul (pullForm (j k)) _ _) _) z

theorem formPolynomial_eq_iff (hA : IsAssembly Γ m C f i j)
    (θ : lineForms f.curve.node f.toFun l) (k : Fin e) {p : Polynomial ℂ} :
    hA.formPolynomial l k θ = p ↔ ∀ z ≠ 0,
      pullForm (j k) ((θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) false)
        ⟨chartZero, chartZero_mem_atlas⟩ z = p.eval z / z := by
  have h := (hA.exists_formPolynomial θ.2 k).choose_spec.1
  exact ⟨fun h' => h' ▸ h, fun h' => eq_of_eval_div fun z hz => (h z hz).symm.trans (h' z hz)⟩

theorem coeff_formPolynomial_eq_zero (hA : IsAssembly Γ m C f i j)
    (θ : lineForms f.curve.node f.toFun l) (k : Fin e) {r : ℕ} (hr : l * (Γ.degree k : ℕ) < r) :
    (hA.formPolynomial l k θ).coeff r = 0 :=
  (hA.exists_formPolynomial θ.2 k).choose_spec.2.1 r hr

/-- A frame that is defined at the end of a cover. -/
theorem toFun_endPoint_ne (hA : IsAssembly Γ m C f i j) (s : Fin e × Bool) :
    f.toFun (j s.1 (endPoint s.2)) ≠ framePole s.2 :=
  (hA.toFun_endPoint s).trans_ne (endPoint_ne_framePole _)

/-- **The residue at the end of a cover**, in the frame that is defined there. -/
def endResidue (hA : IsAssembly Γ m C f i j) (l : ℤ) (s : Fin e × Bool) :
    lineForms f.curve.node f.toFun l →ₗ[ℂ] ℂ where
  toFun θ := (exists_hasSimpleResidue_of_mem_lineForms f.mdifferentiable.continuous f.toFun_node θ.2
    (hA.toFun_endPoint_ne s)).choose
  map_add' θ η := by
    have h (θ : lineForms f.curve.node f.toFun l) := (exists_hasSimpleResidue_of_mem_lineForms
      f.mdifferentiable.continuous f.toFun_node θ.2 (hA.toFun_endPoint_ne s)).choose_spec.1
    exact (h (θ + η)).unique (((h θ).add (h η)).congr fun z => by simp [mul_add])
  map_smul' c θ := by
    have h (θ : lineForms f.curve.node f.toFun l) := (exists_hasSimpleResidue_of_mem_lineForms
      f.mdifferentiable.continuous f.toFun_node θ.2 (hA.toFun_endPoint_ne s)).choose_spec.1
    exact (h (c • θ)).unique (((h θ).const_mul c).congr fun z => by simp [mul_left_comm])

theorem hasSimpleResidue_endResidue (hA : IsAssembly Γ m C f i j)
    (θ : lineForms f.curve.node f.toFun l) (s : Fin e × Bool) :
    HasSimpleResidue ((θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) s.2) (j s.1 (endPoint s.2))
      (hA.endResidue l s θ) :=
  (exists_hasSimpleResidue_of_mem_lineForms f.mdifferentiable.continuous f.toFun_node θ.2
    (hA.toFun_endPoint_ne s)).choose_spec.1

theorem endResidue_eq_zero (hA : IsAssembly Γ m C f i j) (θ : lineForms f.curve.node f.toFun l)
    {s : Fin e × Bool} (hs : j s.1 (endPoint s.2) ∉ branches f.curve.node) :
    hA.endResidue l s θ = 0 :=
  (exists_hasSimpleResidue_of_mem_lineForms f.mdifferentiable.continuous f.toFun_node θ.2
    (hA.toFun_endPoint_ne s)).choose_spec.2 hs

/-- The first coefficient on a cover is the residue over `0`. -/
theorem coeff_zero_formPolynomial (hA : IsAssembly Γ m C f i j)
    (θ : lineForms f.curve.node f.toFun l) (k : Fin e) :
    (hA.formPolynomial l k θ).coeff 0 = hA.endResidue l (k, false) θ :=
  (hA.exists_formPolynomial θ.2 k).choose_spec.2.2.1.unique
    (hA.hasSimpleResidue_endResidue θ (k, false))

/-- The last coefficient on a cover is minus the residue over `∞`. -/
theorem coeff_last_formPolynomial (hA : IsAssembly Γ m C f i j)
    (θ : lineForms f.curve.node f.toFun l) (k : Fin e) {r : ℕ} (hr : r = l * (Γ.degree k : ℕ)) :
    (hA.formPolynomial l k θ).coeff r = -hA.endResidue l (k, true) θ :=
  neg_eq_iff_eq_neg.1 (((hA.exists_formPolynomial θ.2 k).choose_spec.2.2.2.1 r hr).unique
    (hA.hasSimpleResidue_endResidue θ (k, true)))

/-- A line bundle of negative degree has no residues at the ends of the covers. -/
theorem endResidue_eq_zero_of_neg (hA : IsAssembly Γ m C f i j)
    (θ : lineForms f.curve.node f.toFun l) (hl : l < 0) (s : Fin e × Bool) :
    hA.endResidue l s θ = 0 := by
  obtain ⟨k, s⟩ := s
  have h : hA.formPolynomial l k θ = 0 := Polynomial.ext fun r =>
    hA.coeff_formPolynomial_eq_zero θ k ((mul_neg_of_neg_of_pos hl
      (Int.natCast_pos.2 (Γ.degree_pos k))).trans_le (Int.natCast_nonneg r))
  cases s
  · rw [← coeff_zero_formPolynomial, h, Polynomial.coeff_zero]
  · exact (hA.hasSimpleResidue_endResidue θ (k, true)).unique
      ((hA.exists_formPolynomial θ.2 k).choose_spec.2.2.2.2 h)

/-- **The restriction to the curve of a vertex**, in the frame that is defined there. -/
def vertexForm (hA : IsAssembly Γ m C f i j) (l : ℤ) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) :
    lineForms f.curve.node f.toFun l →ₗ[ℂ]
      poleForms (C v).node ((C v).mark '' endMarks Γ m v (N v)) :=
  (pullForm (i v) ∘ₗ LinearMap.proj v.isRight ∘ₗ Submodule.subtype _).codRestrict _ fun θ => by
    obtain ⟨h1, h2, h3⟩ := hA.curve v hv
    have := nonempty_carrier (C v)
    have hc := f.mdifferentiable.continuous
    have hb : ∀ x, f.toFun (i v x) ≠ framePole v.isRight := fun x =>
      (h3 x).trans_ne (endPoint_ne_framePole _)
    refine ⟨?_, fun k => ?_, fun x _ => ?_⟩
    · have h := pullForm_mem_formsOn h2 h1
        (isClosed_formPoles f.curve.node hc v.isRight).isOpen_compl (θ.2.1 v.isRight)
      have hset : i v ⁻¹' (formPoles f.curve.node f.toFun v.isRight)ᶜ =
          (branches (C v).node ∪ (C v).mark '' endMarks Γ m v (N v))ᶜ := ext fun x =>
        not_congr ((or_iff_left (hb x)).trans (hA.mem_branches_curve hv))
      exact hset ▸ h
    · have hk : s(i v ((C v).node k).1, i v ((C v).node k).2) ∈ f.curve.nodePairs :=
        (hA.mem_nodePairs _).2 (.inl ⟨v, hv, _, ⟨k, rfl⟩, rfl⟩)
      exact (exists_opposite_residues θ.2 hk (hb _)).imp fun r h =>
        ⟨h.1.pullForm h2 h1 (θ.2.1 _), h.2.pullForm h2 h1 (θ.2.1 _)⟩
    · exact (exists_hasSimpleResidue_of_mem_lineForms hc f.toFun_node θ.2 (hb x)).imp fun r h =>
        h.1.pullForm h2 h1 (θ.2.1 _)

theorem coe_vertexForm (hA : IsAssembly Γ m C f i j) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    (θ : lineForms f.curve.node f.toFun l) :
    (hA.vertexForm l hv θ : atlas ℂ (C v).carrier → ℂ → ℂ) =
      pullForm (i v) ((θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) v.isRight) :=
  rfl

/-- The residues at a point where two covers meet are opposite. -/
theorem endResidue_crossing (hA : IsAssembly Γ m C f i j) (θ : lineForms f.curve.node f.toFun l)
    {s t : Fin e × Bool} (h : IsCrossing Γ m s t) :
    hA.endResidue l t θ = -hA.endResidue l s θ := by
  have hst : s.2 = t.2 := by
    rw [← isRight_slotVertex (Γ := Γ) (m := m) s, ← isRight_slotVertex (Γ := Γ) (m := m) t,
      h.slotVertex_eq]
  obtain ⟨r, h1, h2⟩ := exists_opposite_residues θ.2 ((hA.mem_nodePairs _).2
    (.inr (.inr ⟨s, t, h.ne, h.slotVertex_eq.symm, h.1, rfl⟩))) (hA.toFun_endPoint_ne s)
  rw [(hA.hasSimpleResidue_endResidue θ s).unique h1]
  rw [hst] at h2
  exact (hA.hasSimpleResidue_endResidue θ t).unique h2

/-- The residue on the curve of a vertex at a marked point where a cover ends. -/
theorem hasSimpleResidue_vertexForm (hA : IsAssembly Γ m C f i j)
    (θ : lineForms f.curve.node f.toFun l) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    {x : Fin (N v)} {s : Fin e × Bool} (hs : (slots Γ m v)[(x : ℕ)]? = some (.inl s)) :
    HasSimpleResidue (hA.vertexForm l hv θ : atlas ℂ (C v).carrier → ℂ → ℂ) ((C v).mark x)
      (-hA.endResidue l s θ) := by
  obtain ⟨h1, h2, h3⟩ := hA.curve v hv
  have := nonempty_carrier (C v)
  have hsv : v.isRight = s.2 := by
    rw [← isRight_slotVertex (Γ := Γ) (m := m) s, slotVertex_of_getElem? hs]
  obtain ⟨r, h4, h5⟩ := exists_opposite_residues θ.2 ((hA.mem_nodePairs _).2
    (.inr (.inl ⟨v, x, s, hv, hs, rfl⟩))) ((h3 _).trans_ne (endPoint_ne_framePole _))
  rw [hsv] at h5
  rw [(hA.hasSimpleResidue_endResidue θ s).unique h5, neg_neg]
  exact h4.pullForm h2 h1 (θ.2.1 _)

/-- **The coordinates of a differential**: its restrictions to the curves of the vertices, its
residues at the points where two covers meet, and its inner coefficients on the covers. -/
def formCoordinates (hA : IsAssembly Γ m C f i j) (l : ℤ) : lineForms f.curve.node f.toFun l →ₗ[ℂ]
    (∀ v : {v // ¬ IsPoint Γ m v}, poleForms (C v).node ((C v).mark '' endMarks Γ m v (N v))) ×
      (Crossing Γ m → ℂ) × ∀ k, Finset.Ioo (0 : ℤ) (l * (Γ.degree k : ℕ)) → ℂ :=
  (LinearMap.pi fun v => hA.vertexForm l v.2).prod
    ((LinearMap.pi fun p => hA.endResidue l p.1.1).prod (LinearMap.pi fun k => LinearMap.pi fun r =>
      Polynomial.lcoeff ℂ (r : ℤ).toNat ∘ₗ hA.formPolynomial l k))

/-- **The coordinates determine a differential.** -/
theorem injective_formCoordinates (hA : IsAssembly Γ m C f i j) :
    Injective (hA.formCoordinates l) := by
  refine (injective_iff_map_eq_zero _).2 fun θ hθ => ?_
  have hv : ∀ v (hv : ¬ IsPoint Γ m v), hA.vertexForm l hv θ = 0 := fun v hv =>
    congrFun (congrArg Prod.fst hθ) ⟨v, hv⟩
  have hp : ∀ s t, IsCrossing Γ m s t → hA.endResidue l s θ = 0 := fun s t h =>
    congrFun (congrArg (fun q => q.2.1) hθ) ⟨(s, t), h⟩
  have hq : ∀ k (r : ℕ), 0 < r → r < l * (Γ.degree k : ℕ) → (hA.formPolynomial l k θ).coeff r = 0 :=
    fun k r h0 h1 => congrFun (congrFun (congrArg (fun q => q.2.2) hθ) k)
      ⟨(r : ℤ), Finset.mem_Ioo.2 ⟨by exact_mod_cast h0, h1⟩⟩
  have hend : ∀ s, hA.endResidue l s θ = 0 := fun s => by
    by_cases hs : IsPoint Γ m (slotVertex Γ m (.inl s))
    · by_cases ht : ∃ t, s ≠ t ∧ slotVertex Γ m (.inl s) = slotVertex Γ m (.inl t)
      · obtain ⟨t, hst, hvt⟩ := ht
        obtain h | h := isCrossing_or hst hvt hs
        · exact hp s t h
        · rw [hA.endResidue_crossing θ h, hp t s h, neg_zero]
      · exact hA.endResidue_eq_zero θ fun h => (hA.mem_branches_cover.1 h).elim (· hs) ht
    · obtain ⟨x, hx, hsx⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inl s)
      rw [hA.length_slots _ hs] at hx
      have h1 := hA.hasSimpleResidue_vertexForm θ hs (x := ⟨x, hx⟩) hsx
      rw [hv] at h1
      refine neg_eq_zero.1 (h1.unique ?_)
      simp [HasSimpleResidue]
  have hpoly : ∀ k, hA.formPolynomial l k θ = 0 := fun k => Polynomial.ext fun r => by
    rw [Polynomial.coeff_zero]
    obtain rfl | h0 := r.eq_zero_or_pos
    · rw [hA.coeff_zero_formPolynomial, hend]
    · obtain h1 | h1 | h1 := lt_trichotomy (r : ℤ) (l * (Γ.degree k : ℕ))
      · exact hq k r h0 h1
      · rw [hA.coeff_last_formPolynomial θ k h1, hend, neg_zero]
      · exact hA.coeff_formPolynomial_eq_zero θ k h1
  refine Subtype.ext (eq_zero_off_finite_of_mem_lineForms f.mdifferentiable.continuous θ.2
    (finite_endSet (j := j)) fun b e z hz hzS => ?_)
  have hmul {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
      {i : X → f.curve.carrier} (h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (h2 : IsOpenEmbedding i) {x : X}
      (hx : i x = e.1.symm z) {e' : atlas ℂ X} (he' : x ∈ e'.1.source) {b : Bool}
      (h : pullForm i ((θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) b) e' (e'.1 x) = 0) :
      (θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) b e z = 0 := by
    obtain ⟨D, hD, h3⟩ := exists_pullForm_apply h2 h1 (e := e') (e' := e) he'
      (hx ▸ e.1.map_target hz)
    have h4 := (h3 (θ.2.1 b)).symm.trans h
    rw [hx, e.1.right_inv hz] at h4
    exact (mul_eq_zero.1 h4).resolve_right hD
  obtain ⟨⟨v, x⟩ | ⟨k, w⟩, hy⟩ := hA.bijective.2 (e.1.symm z)
  · obtain ⟨h1, h2, h3⟩ := hA.curve v v.2
    by_cases hb : v.1.isRight = b
    · subst hb
      refine hmul h1 h2 hy (e' := ⟨_, chart_mem_atlas ℂ x⟩) (mem_chart_source ℂ x) ?_
      rw [← hA.coe_vertexForm v.2, hv]
      rfl
    · refine (θ.2.1 b e e).2.1 fun h => h.2 (.inr ?_)
      rw [mem_preimage, ← hy, mem_singleton_iff]
      refine (h3 x).trans ((framePole_not _).symm.trans (congrArg _ ?_))
      cases b <;> simpa using hb
  · obtain ⟨h1, h2, h3⟩ := hA.cover k
    have hw : w ∉ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)) := by
      rw [← hA.mem_endSet_cover k]
      exact fun h => hzS (hy ▸ h)
    obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hw (.inr h)
    have hc : c ≠ 0 := fun h => hw (.inl (congrArg _ h))
    have h0 : (θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) false e z = 0 := by
      refine hmul h1 h2 hy (e' := ⟨chartZero, chartZero_mem_atlas⟩)
        (by rw [chartZero_source]; exact ⟨c, rfl⟩) ?_
      rw [show chartZero (c : OnePoint ℂ) = c from chartZero_coe c,
        (hA.formPolynomial_eq_iff θ k).1 (hpoly k) c hc, Polynomial.eval_zero, zero_div]
    have h4 := θ.2.2.1 e z hz (c ^ (Γ.degree k : ℕ)) (pow_ne_zero _ hc) (by
      rw [← hy]
      exact h3 c)
    cases b
    · exact h0
    · rw [h0, zero_eq_mul] at h4
      exact h4.resolve_left (zpow_ne_zero _ (pow_ne_zero _ hc))

end IsAssembly

end GromovWitten.FixedMaps
