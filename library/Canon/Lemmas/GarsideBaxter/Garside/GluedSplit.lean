import Canon.Lemmas.GarsideBaxter.Garside.GermGroup
import Canon.Lemmas.GarsideBaxter.Garside.GluedLength
import Canon.Lemmas.GarsideBaxter.Garside.SplitInterval

/-!
# The split interval of a completed germ

When the completed germ has meets, its group with the old and the factored elements is a split
interval.

* `GarsideBaxter.GarsideGerm.lenInt`: the integral length on the group of a Garside germ.
* `GarsideBaxter.PreGerm.Horizontal.gluedSplit`: the split interval.
* `GarsideBaxter.PreGerm.Horizontal.degHom`: the old length on the group.
* `GarsideBaxter.PreGerm.Horizontal.oldGen`: the old elements in the group, with
  `oldGen_mul`, `oldGen_injective` and `oldGen_mul_iff`.
-/

namespace GarsideBaxter

namespace GarsideGerm

variable {P : Type*} (G : GarsideGerm P)

/-- The length as a homomorphism on the group. -/
def lenGroup : G.Group →* Multiplicative ℤ :=
  G.lift (fun a => Multiplicative.ofAdd (G.len a : ℤ)) fun a b c h => by
    simp [G.len_add h, ofAdd_add]

/-- The integral length on the group. -/
def lenInt (g : G.Group) : ℤ := (G.lenGroup g).toAdd

/-- The length of a generator. -/
@[simp] theorem lenInt_gen (a : P) : G.lenInt (G.gen a) = G.len a := by
  simp [lenInt, lenGroup]

/-- The integral length is additive. -/
theorem lenInt_mul (g h : G.Group) : G.lenInt (g * h) = G.lenInt g + G.lenInt h := by
  simp [lenInt]

end GarsideGerm

namespace PreGerm

namespace Horizontal

variable {P : Type*} {G : PreGerm P} {ι : Type*} [Fintype ι] [Nonempty ι] {H : G.Horizontal ι}
  (hmeet : ∀ p q : H.Glued, ∃ d, (∃ x, H.GluedMul d x p) ∧ (∃ y, H.GluedMul d y q) ∧
    ∀ e, (∃ x, H.GluedMul e x p) → (∃ y, H.GluedMul e y q) → ∃ z, H.GluedMul e z d)

/-- The group of the completed germ. -/
abbrev GluedGroup := (H.gluedGerm hmeet).Group

/-- An old element in the group of the completed germ. -/
noncomputable def oldGen (a : P) : GluedGroup hmeet := (H.gluedGerm hmeet).gen (Sum.inl a)

/-- A factored element in the group of the completed germ. -/
noncomputable def factorGen (f : H.Factor) : GluedGroup hmeet :=
  (H.gluedGerm hmeet).gen (H.ofFactor f)

/-- Old products hold in the group. -/
theorem oldGen_mul {a b c : P} (h : G.IsMul a b c) :
    oldGen hmeet a * oldGen hmeet b = oldGen hmeet c :=
  (H.gluedGerm hmeet).gen_mul_gen (gluedMul_inl_iff.2 ⟨c, rfl, h⟩)

/-- The old elements embed. -/
theorem oldGen_injective : Function.Injective (oldGen hmeet) := fun _ _ h =>
  Sum.inl_injective (GarsideGerm.gen_injective h)

/-- The factored elements embed. -/
theorem factorGen_injective : Function.Injective (factorGen hmeet) := fun _ _ h =>
  ofFactor_injective (GarsideGerm.gen_injective h)

/-- A product of old elements is an old element exactly when it is an old product. -/
theorem oldGen_mul_iff {a b c : P} :
    oldGen hmeet a * oldGen hmeet b = oldGen hmeet c ↔ G.IsMul a b c := by
  refine ⟨fun h => ?_, oldGen_mul hmeet⟩
  obtain ⟨c', h1, h2⟩ := gluedMul_inl_iff.1 (GarsideGerm.gen_mul_gen_iff.1 h)
  rwa [Sum.inl_injective h1]

/-- The old element `1`. -/
theorem oldGen_one : oldGen hmeet G.one = 1 := (H.gluedGerm hmeet).gen_one

/-- A componentwise product holds in the group. -/
theorem factorGen_mul {f g h : H.Factor} (e : H.FMul f g h) :
    factorGen hmeet f * factorGen hmeet g = factorGen hmeet h :=
  (H.gluedGerm hmeet).gen_mul_gen (gluedMul_of_fMul e)

/-- A product of factored elements in the group is componentwise. -/
theorem exists_fMul_of_factorGen_mul {f g : H.Factor} {r : H.Glued}
    (h : factorGen hmeet f * factorGen hmeet g = (H.gluedGerm hmeet).gen r) :
    ∃ k, r = H.ofFactor k ∧ H.FMul f g k :=
  gluedMul_ofFactor_iff.1 (GarsideGerm.gen_mul_gen_iff.1 h)

/-- The trivial factored element. -/
theorem factorGen_one : factorGen hmeet (fun _ => false, ⟨G.one, H.one_mem⟩) = 1 := by
  rw [factorGen, ofFactor_false]
  exact oldGen_one hmeet

/-- A factored element is trivial when its components are. -/
theorem factorGen_eq_one_iff {f : H.Factor} :
    factorGen hmeet f = 1 ↔ ∀ i, H.coord i f = (false, G.one) := by
  constructor
  · intro h i
    rw [factorGen_injective hmeet (h.trans (factorGen_one hmeet).symm)]
    exact Prod.ext rfl (comp_one i)
  · intro h
    rw [coord_ext (f := f) (g := (fun _ => false, ⟨G.one, H.one_mem⟩))
      fun i => (h i).trans (Prod.ext rfl (comp_one i).symm), factorGen_one]

omit [Fintype ι] [Nonempty ι] in
/-- The neutral element of a doubled component. -/
theorem dMul_one_left (x : Bool × P) : DMul G (false, G.one) x x := by
  obtain ⟨_ | _, a⟩ := x
  · exact ⟨rfl, G.one_isMul a⟩
  · exact ⟨rfl, conj_one.symm ▸ G.isMul_one a⟩

omit [Fintype ι] [Nonempty ι] in
/-- The neutral element of a doubled component, on the right. -/
theorem dMul_one_right (x : Bool × P) : DMul G x (false, G.one) x := by
  obtain ⟨_ | _, a⟩ := x
  · exact ⟨rfl, G.isMul_one a⟩
  · exact ⟨rfl, G.one_isMul a⟩

omit [Fintype ι] [Nonempty ι] in
/-- The factored element with one component of a given one, and the rest. -/
theorem exists_compFactor (i : ι) (f : H.Factor) :
    ∃ g r : H.Factor, H.coord i g = H.coord i f ∧
      (∀ j, j ≠ i → H.coord j g = (false, G.one)) ∧ H.FMul g r f := by
  classical
  obtain ⟨g, hg⟩ := exists_coord (H := H)
    (fun j => if j = i then H.coord j f else (false, G.one)) fun j => by
      by_cases h : j = i <;> simp only [h, if_true, if_false]
      · exact fixed_coord i f
      · exact fixed_one j
  obtain ⟨r, hr⟩ := exists_coord (H := H)
    (fun j => if j = i then (false, G.one) else H.coord j f) fun j => by
      by_cases h : j = i <;> simp only [h, if_true, if_false]
      · exact fixed_one i
      · exact fixed_coord j f
  refine ⟨g, r, by simpa using hg i, fun j hj => by simpa [hj] using hg j, fun j => ?_⟩
  rw [hg j, hr j]
  by_cases h : j = i <;> simp only [h, if_true, if_false]
  · exact dMul_one_right _
  · exact dMul_one_left _

variable (H) in
/-- The component of a factored element as a factored element. -/
noncomputable def compFactor (i : ι) (f : H.Factor) : H.Factor :=
  (exists_compFactor (H := H) i f).choose

omit [Fintype ι] [Nonempty ι] in
/-- The coordinates of a component. -/
theorem coord_compFactor (i : ι) (f : H.Factor) :
    H.coord i (H.compFactor i f) = H.coord i f ∧
      ∀ j, j ≠ i → H.coord j (H.compFactor i f) = (false, G.one) := by
  obtain ⟨r, h1, h2, -⟩ := (exists_compFactor (H := H) i f).choose_spec
  exact ⟨h1, h2⟩

variable (H) in
/-- The component map of the group: that of a factored element, extended by `1`. -/
noncomputable def compGroup (i : ι) : GluedGroup hmeet → GluedGroup hmeet :=
  Function.extend (factorGen hmeet) (fun f => factorGen hmeet (H.compFactor i f)) fun _ => 1

variable (H) in
/-- The degree on the group: that of a factored element, extended by `0`. -/
noncomputable def degGroup (i : ι) : GluedGroup hmeet → ℤ :=
  Function.extend (factorGen hmeet) (fun f => if f.1 i then 1 else 0) fun _ => 0

/-- The component map on a factored element. -/
theorem compGroup_factorGen (i : ι) (f : H.Factor) :
    H.compGroup hmeet i (factorGen hmeet f) = factorGen hmeet (H.compFactor i f) :=
  (factorGen_injective hmeet).extend_apply _ _ _

/-- The degree of a factored element. -/
theorem degGroup_factorGen (i : ι) (f : H.Factor) :
    H.degGroup hmeet i (factorGen hmeet f) = if f.1 i then 1 else 0 :=
  (factorGen_injective hmeet).extend_apply _ _ _

/-- A component is trivial when its coordinate is. -/
theorem compGroup_eq_one_iff (i : ι) (f : H.Factor) :
    H.compGroup hmeet i (factorGen hmeet f) = 1 ↔ H.coord i f = (false, G.one) := by
  rw [compGroup_factorGen, factorGen_eq_one_iff]
  refine ⟨fun h => (coord_compFactor i f).1.symm.trans (h i), fun h j => ?_⟩
  by_cases hj : j = i
  · subst hj; rw [(coord_compFactor j f).1, h]
  · exact (coord_compFactor i f).2 j hj

/-- The split interval of the completed germ. -/
noncomputable def gluedSplit : SplitInterval (GluedGroup hmeet) ι where
  top := (H.gluedGerm hmeet).delta
  simples := Set.range (H.gluedGerm hmeet).gen
  wPart := Set.range (oldGen hmeet)
  fPart := Set.range (factorGen hmeet)
  len := (H.gluedGerm hmeet).lenInt
  comp := H.compGroup hmeet
  deg := H.degGroup hmeet
  mem_simples_iff := by
    intro x
    rw [← GarsideGerm.pos_eq_closure]
    exact GarsideGerm.mem_range_gen_iff
  mem_simples_iff' := by
    intro x
    rw [← GarsideGerm.pos_eq_closure]
    exact GarsideGerm.mem_range_gen_iff_right
  len_mul := (H.gluedGerm hmeet).lenInt_mul
  len_pos := by
    rintro _ ⟨p, rfl⟩ hp
    rw [GarsideGerm.lenInt_gen, Int.natCast_pos]
    refine Nat.pos_of_ne_zero fun h => hp ?_
    rw [(H.gluedGerm hmeet).eq_one h, GarsideGerm.gen_one]
  exists_greatest := by
    intro v hv
    rw [← GarsideGerm.pos_eq_closure] at hv
    obtain ⟨s, hs, hmax⟩ := GarsideGerm.exists_greatest_right hv
    rw [← GarsideGerm.pos_eq_closure]
    refine ⟨_, ⟨s, rfl⟩, hs, ?_⟩
    rintro _ ⟨x, rfl⟩ hx
    obtain ⟨y, hy⟩ := hmax x hx
    rw [← (H.gluedGerm hmeet).gen_mul_gen hy, mul_inv_cancel_right]
    exact GarsideGerm.gen_mem_pos y
  wPart_subset := Set.range_subset_iff.2 fun a => ⟨_, rfl⟩
  fPart_subset := Set.range_subset_iff.2 fun f => ⟨_, rfl⟩
  simples_subset := by
    rintro _ ⟨a | f, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨f.1, by rw [factorGen, inr_eq_ofFactor]⟩
  one_mem_wPart := ⟨G.one, oldGen_one hmeet⟩
  one_mem_fPart := ⟨_, factorGen_one hmeet⟩
  top_mem_wPart := ⟨G.top, rfl⟩
  top_mem_fPart := ⟨(fun _ => true, ⟨G.one, H.one_mem⟩), by
    rw [factorGen, ofFactor_true, lc_one]; rfl⟩
  mul_mem_wPart := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨r, hr⟩
    obtain ⟨c, rfl, -⟩ := gluedMul_inl_iff.1 (GarsideGerm.gen_mul_gen_iff.1 hr.symm)
    exact ⟨c, hr⟩
  left_mem_wPart := by
    rintro _ _ ⟨p, rfl⟩ ⟨b, rfl⟩ ⟨c, hc⟩
    obtain ⟨a, rfl, -⟩ := gluedMul_inl_right_iff.1 (GarsideGerm.gen_mul_gen_iff.1 hc.symm)
    exact ⟨a, rfl⟩
  right_mem_wPart := by
    rintro _ _ ⟨a, rfl⟩ ⟨q, rfl⟩ ⟨c, hc⟩
    obtain ⟨b, rfl, -⟩ := gluedMul_inl_inl_right_iff.1 (GarsideGerm.gen_mul_gen_iff.1 hc.symm)
    exact ⟨b, rfl⟩
  mul_mem_fPart := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ ⟨r, hr⟩
    obtain ⟨k, rfl, -⟩ := exists_fMul_of_factorGen_mul hmeet hr.symm
    exact ⟨k, hr⟩
  left_mem_fPart := by
    rintro _ _ ⟨p, rfl⟩ ⟨g, rfl⟩ ⟨k, hk⟩
    obtain ⟨f, rfl, -⟩ := gluedMul_ofFactor_right_iff.1 (GarsideGerm.gen_mul_gen_iff.1 hk.symm)
    exact ⟨f, rfl⟩
  right_mem_fPart := by
    rintro _ _ ⟨f, rfl⟩ ⟨q, rfl⟩ ⟨k, hk⟩
    obtain ⟨g, rfl, -⟩ :=
      gluedMul_ofFactor_ofFactor_right_iff.1 (GarsideGerm.gen_mul_gen_iff.1 hk.symm)
    exact ⟨g, rfl⟩
  comp_mem := by
    rintro i _ ⟨f, rfl⟩
    exact ⟨_, (compGroup_factorGen hmeet i f).symm⟩
  comp_comp := by
    rintro i _ ⟨f, rfl⟩
    rw [compGroup_factorGen, compGroup_factorGen]
    refine congrArg (factorGen hmeet) (coord_ext fun j => ?_)
    by_cases hj : j = i
    · subst hj; exact (coord_compFactor j _).1
    · rw [(coord_compFactor i _).2 j hj, (coord_compFactor i f).2 j hj]
  comp_comp_of_ne := by
    rintro i j hij _ ⟨f, rfl⟩
    rw [compGroup_factorGen, compGroup_eq_one_iff]
    exact (coord_compFactor i f).2 j (Ne.symm hij)
  comp_mul := by
    rintro i _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ ⟨k, hk⟩
    obtain ⟨k', hk', e⟩ := exists_fMul_of_factorGen_mul hmeet hk.symm
    obtain rfl := ofFactor_injective hk'
    rw [← hk, compGroup_factorGen, compGroup_factorGen, compGroup_factorGen]
    refine (factorGen_mul hmeet fun j => ?_).symm
    by_cases hj : j = i
    · subst hj
      rw [(coord_compFactor j f).1, (coord_compFactor j g).1, (coord_compFactor j k).1]
      exact e j
    · rw [(coord_compFactor i f).2 j hj, (coord_compFactor i g).2 j hj,
        (coord_compFactor i k).2 j hj]
      exact dMul_one_left _
  comp_inv_mul_mem := by
    rintro i _ ⟨f, rfl⟩
    obtain ⟨r, -, -, e⟩ := (exists_compFactor (H := H) i f).choose_spec
    rw [compGroup_factorGen]
    exact ⟨r, by rw [← factorGen_mul hmeet (show H.FMul (H.compFactor i f) r f from e),
      inv_mul_cancel_left]⟩
  eq_one_of_comp := by
    rintro _ ⟨f, rfl⟩ h
    exact (factorGen_eq_one_iff hmeet).2 fun i => (compGroup_eq_one_iff hmeet i f).1 (h i)
  commute_of_disjoint := by
    classical
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ h
    simp only [compGroup_eq_one_iff] at h
    obtain ⟨k, hk⟩ := exists_coord (H := H)
      (fun j => if H.coord j f = (false, G.one) then H.coord j g else H.coord j f) fun j => by
        by_cases hj : H.coord j f = (false, G.one) <;> simp only [hj, if_true, if_false] <;>
          exact fixed_coord j _
    have e1 : H.FMul f g k := fun j => by
      rw [hk j]
      by_cases hj : H.coord j f = (false, G.one)
      · rw [if_pos hj, hj]; exact dMul_one_left _
      · rw [if_neg hj, (h j).resolve_left hj]; exact dMul_one_right _
    have e2 : H.FMul g f k := fun j => by
      rw [hk j]
      by_cases hj : H.coord j f = (false, G.one)
      · rw [if_pos hj, hj]; exact dMul_one_right _
      · rw [if_neg hj, (h j).resolve_left hj]; exact dMul_one_left _
    exact ⟨(factorGen_mul hmeet e1).trans (factorGen_mul hmeet e2).symm,
      ⟨k, (factorGen_mul hmeet e1).symm⟩⟩
  deg_mul := by
    rintro i _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ ⟨k, hk⟩
    obtain ⟨k', hk', e⟩ := exists_fMul_of_factorGen_mul hmeet hk.symm
    obtain rfl := ofFactor_injective hk'
    rw [← hk, degGroup_factorGen, degGroup_factorGen, degGroup_factorGen]
    obtain ⟨h1, h2⟩ := e.deg i
    rw [h2]
    cases hf : f.1 i <;> cases hg : g.1 i <;> simp_all
  deg_eq_zero := by
    rintro i _ ⟨f, rfl⟩ h
    rw [compGroup_eq_one_iff] at h
    rw [degGroup_factorGen, show f.1 i = false from congrArg Prod.fst h]
    rfl
  deg_nonneg := by
    rintro i _ ⟨f, rfl⟩
    rw [degGroup_factorGen]
    split <;> decide
  deg_le_one := by
    rintro i _ ⟨f, rfl⟩
    rw [degGroup_factorGen]
    split <;> decide
  mem_wPart_iff := by
    rintro _ ⟨f, rfl⟩
    constructor
    · rintro ⟨a, ha⟩ i j
      have hd : IsDiag f :=
        isDiag_of_eq_inl (x := a) (GarsideGerm.gen_injective (G := H.gluedGerm hmeet) ha)
      rw [degGroup_factorGen, degGroup_factorGen, hd i j]
    · intro h
      have hd : IsDiag f := fun i j => by
        have := h i j
        rw [degGroup_factorGen, degGroup_factorGen] at this
        cases hi : f.1 i <;> cases hj : f.1 j <;> simp_all
      exact ⟨H.diagValue f, by rw [factorGen, ofFactor, dif_pos hd]; rfl⟩

open scoped Classical in
variable (H) in
/-- The degree of a completed element that extends the old length: a component of degree one
counts negatively, and the first component carries the length of the top. -/
noncomputable def factorDeg (f : H.Factor) : ℤ :=
  ∑ i, ((if f.1 i then -1 else 1) * (G.len (H.comp i (f.2 : P)) : ℤ) +
    if f.1 i ∧ i = Classical.arbitrary ι then (G.len G.top : ℤ) else 0)

variable (H) in
/-- The old length, extended to the completed germ. -/
noncomputable def gluedDeg : H.Glued → ℤ :=
  Sum.elim (fun x => (G.len x : ℤ)) fun f => H.factorDeg f.1

/-- The extended length of a factored element. -/
theorem gluedDeg_ofFactor (f : H.Factor) : H.gluedDeg (H.ofFactor f) = H.factorDeg f := by
  by_cases hd : IsDiag f
  · have hf : H.ofFactor f = Sum.inl (H.diagValue f) := by rw [ofFactor, dif_pos hd]
    rw [hf]
    obtain ⟨σ, a⟩ := f
    have hsum := congrArg ((↑) : ℕ → ℤ) (len_eq_sum (H := H) a.2)
    push_cast at hsum
    obtain ⟨hσ, ha⟩ | ⟨hσ, ha⟩ := ofFactor_eq_inl.1 hf <;> dsimp only at hσ ha <;> subst hσ <;>
      rw [← ha] <;> simp only [gluedDeg, Sum.elim_inl, factorDeg]
    · simp [hsum]
    · have h2 := G.len_add (G.lc_mul (a : P))
      rw [Finset.sum_add_distrib, Finset.sum_eq_single (Classical.arbitrary ι)
        (fun j _ hj => if_neg fun h => hj h.2) (fun h => absurd (Finset.mem_univ _) h),
        if_pos (And.intro (Eq.refl true) (Eq.refl (Classical.arbitrary ι)))]
      simp [Finset.sum_neg_distrib, ← hsum, h2]
  · rw [ofFactor_of_not_isDiag hd, gluedDeg, Sum.elim_inr]

omit [Fintype ι] [Nonempty ι] in
/-- The signed lengths in a doubled product. -/
theorem DMul.signed_len {d d' d'' : Bool} {a b c : P} (h : DMul G (d, a) (d', b) (d'', c)) :
    ((if d'' then -1 else 1) * (G.len c : ℤ)) =
      (if d then -1 else 1) * (G.len a : ℤ) + (if d' then -1 else 1) * (G.len b : ℤ) := by
  cases d <;> cases d' <;> simp only [DMul] at h <;> obtain ⟨rfl, h⟩ := h <;>
    have := G.len_add h <;> (try simp only [len_conj] at this) <;> simp <;> omega

variable (H) in
/-- The old length as a homomorphism on the group of the completed germ. -/
noncomputable def degHom : GluedGroup hmeet →* Multiplicative ℤ :=
  (H.gluedGerm hmeet).lift (fun p => Multiplicative.ofAdd (H.gluedDeg p)) (by
    rintro p q r (⟨a, b, c, rfl, rfl, rfl, e⟩ | ⟨f, g, h, rfl, rfl, rfl, e⟩)
    · simp [gluedDeg, G.len_add e, ofAdd_add]
    · simp only [gluedDeg_ofFactor, ← ofAdd_add, factorDeg, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      have h1 := DMul.signed_len (d := f.1 i) (d' := g.1 i) (d'' := h.1 i) (e i)
      obtain ⟨h2, h3⟩ := e.deg i
      generalize G.len (H.comp i (f.2 : P)) = x at h1 ⊢
      generalize G.len (H.comp i (g.2 : P)) = y at h1 ⊢
      generalize G.len (H.comp i (h.2 : P)) = z at h1 ⊢
      generalize f.1 i = σ at h1 h2 h3 ⊢
      generalize g.1 i = τ at h1 h2 h3 ⊢
      generalize h.1 i = υ at h1 h3 ⊢
      subst h3
      by_cases hi : i = Classical.arbitrary ι <;> cases σ <;> cases τ <;>
        simp [hi] at h1 h2 ⊢ <;> omega)

/-- The extended length of an old element. -/
theorem degHom_oldGen (a : P) : (H.degHom hmeet (oldGen hmeet a)).toAdd = G.len a := by
  simp [degHom, oldGen, gluedDeg]

/-- The old part of the split interval is the image of the old elements. -/
theorem gluedSplit_wPart : (gluedSplit hmeet).wPart = Set.range (oldGen hmeet) := rfl

end Horizontal

end PreGerm

end GarsideBaxter
