import Canon.Lemmas.FurtherNotions.FredholmK.Copies
import Canon.Lemmas.FurtherNotions.FredholmK.Group

/-!
# Half-infinite chains

Copies of a twisted graded Hilbert bundle at the sites of a half-line of cells, each with two sites
of opposite gradation, and the Fredholm families on them that consist of an operator at each site,
hoppings within the cells and hoppings between neighbouring cells.  This is the chain of Su,
Schrieffer and Heeger, with coefficients that square to one together.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.chain`: the bundle of a chain.
* `FurtherNotions.TwistedHilbertBundle.Hopping`: the coefficients.
* `FurtherNotions.TwistedHilbertBundle.Hopping.operator`: the Fredholm family.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace

namespace FurtherNotions

/-- The sites of a half-line of cells with two sites each. -/
abbrev Site := ℕ × Bool

/-- The other site of the same cell. -/
def Site.mate (i : Site) : Site := (i.1, !i.2)

/-- The site joined to a site of a neighbouring cell.  The first site of all is alone. -/
def Site.link : Site → Site
  | (n, true) => (n + 1, false)
  | (0, false) => (0, false)
  | (n + 1, false) => (n, true)

/-- The sites without the first one, as the sites of a chain again.  The neighbours `(n, true)` and
`(n + 1, false)` of different cells make up the new cell `n`.  Each keeps its second entry, and with
it the gradation, so the two sites of a new cell stand in the reverse of their old order. -/
def Site.shift : Site → Site
  | (n, true) => (n, true)
  | (n, false) => (n + 1, false)

/-- The inverse of the shift, away from the first site. -/
def Site.unshift (i : Site) : Site := (bif i.2 then i.1 else i.1 - 1, i.2)

lemma Site.unshift_shift (i : Site) : i.shift.unshift = i := by
  rcases i with ⟨n, _ | _⟩ <;> rfl

lemma Site.shift_ne (i : Site) : i.shift ≠ (0, false) := by
  rcases i with ⟨n, _ | _⟩ <;> simp [shift]

lemma Site.shift_unshift {i : Site} (hi : i ≠ (0, false)) : i.unshift.shift = i := by
  rcases i with ⟨_ | n, _ | _⟩
  · exact absurd rfl hi
  all_goals rfl

lemma Site.involutive_mate : Function.Involutive Site.mate := fun i => by simp [mate]

lemma Site.involutive_link : Function.Involutive Site.link := by
  rintro ⟨_ | n, _ | _⟩ <;> rfl

variable {τ : EquivariantTwist}

namespace TwistedHilbertBundle

/-- The gradation of a chain. -/
def chainGrading (H : TwistedHilbertBundle τ) (x : τ.space) :
    Copies Site H.fiber →L[ℂ] Copies Site H.fiber :=
  (Copies.mapC (H.grading x)).comp (Copies.mulSign fun i => bif i.2 then -1 else 1)

lemma chainGrading_apply (H : TwistedHilbertBundle τ) (x : τ.space) (f : Copies Site H.fiber)
    (i : Site) : H.chainGrading x f i = bif i.2 then -H.grading x (f i) else H.grading x (f i) := by
  show H.grading x (((bif i.2 then -1 else 1 : SignType) : ℂ) • f i) = _
  cases i.2 <;> simp

lemma continuous_chainGrading (H : TwistedHilbertBundle τ) : Continuous H.chainGrading :=
  (Copies.continuous_mapC.comp H.grading.continuous).clm_comp continuous_const

/-- The copies of a bundle at the sites of a chain, the gradation being reversed at every second
site. -/
def chain (H : TwistedHilbertBundle τ) : TwistedHilbertBundle τ where
  fiber := Copies Site H.fiber
  op e := ⟨fun x => Copies.map (H.op e x), Copies.continuous_map.comp (H.op e).continuous⟩
  op_mul e e' x f := Copies.ext fun i => H.op_mul e e' x (f i)
  op_inl z x f := Copies.ext fun i => H.op_inl z x (f i)
  op_lift n x f := Copies.ext fun i => H.op_lift n x (f i)
  inner_op e x f g := by
    have hc (s : ℤˣ) : Continuous (signConj s) := by
      rcases Int.units_eq_one_or s with rfl | rfl
      · simpa [signConj] using continuous_id
      · simpa [signConj] using Complex.continuous_conj
    exact (Copies.hasSum_inner _ _).unique
      (((Copies.hasSum_inner f g).map (signConj _) (hc _)).congr_fun fun i => H.inner_op e x _ _)
  grading := ⟨H.chainGrading, H.continuous_chainGrading⟩
  isSelfAdjoint_grading x := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g =>
    (Copies.hasSum_inner _ _).unique ((Copies.hasSum_inner f (H.chainGrading x g)).congr_fun
      fun i => by
        have h := (H.isSelfAdjoint_grading x).isSymmetric (f i) (g i)
        simp only [ContinuousMap.coe_mk, ContinuousLinearMap.coe_coe, chainGrading_apply] at h ⊢
        cases i.2 <;> simp [h])
  grading_grading x f := Copies.ext fun i => by
    simp only [ContinuousMap.coe_mk, chainGrading_apply]
    cases i.2 <;> simp [H.grading_grading]
  op_grading e x f := Copies.ext fun i => by
    show H.op e x (H.chainGrading x f i) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
      H.chainGrading _ (Copies.map (H.op e x) f) i
    simp only [chainGrading_apply, Copies.map_apply]
    cases i.2 <;> simp [H.op_grading]

/-- A decomposition of a bundle decomposes its chain. -/
def Splitting.chain {H H₁ H₂ : TwistedHilbertBundle τ} (S : H.Splitting H₁ H₂) :
    H.chain.Splitting H₁.chain H₂.chain where
  fst := ⟨fun x => Copies.mapC (S.fst x), Copies.continuous_mapC.comp S.fst.continuous⟩
  snd := ⟨fun x => Copies.mapC (S.snd x), Copies.continuous_mapC.comp S.snd.continuous⟩
  norm_sq := fun x (f : Copies Site H.fiber) =>
    (((Copies.hasSum_norm_sq (Copies.mapC (S.fst x) f)).add
      (Copies.hasSum_norm_sq (Copies.mapC (S.snd x) f))).congr_fun
      fun i => (S.norm_sq x (f i)).symm).unique (Copies.hasSum_norm_sq f)
  surjective := fun x (f₁ : Copies Site H₁.fiber) (f₂ : Copies Site H₂.fiber) => by
    choose v hv₁ hv₂ using fun i => S.surjective x (f₁ i) (f₂ i)
    have hs : Summable fun i => ‖v i‖ ^ 2 :=
      ((Copies.hasSum_norm_sq f₁).summable.add (Copies.hasSum_norm_sq f₂).summable).congr
        fun i => by rw [← hv₁, ← hv₂, S.norm_sq]
    exact ⟨Copies.mk v hs, Copies.ext hv₁, Copies.ext hv₂⟩
  fst_op := fun e x (f : Copies Site H.fiber) => Copies.ext fun i => S.fst_op e x (f i)
  snd_op := fun e x (f : Copies Site H.fiber) => Copies.ext fun i => S.snd_op e x (f i)
  fst_grading := fun x (f : Copies Site H.fiber) => Copies.ext fun i => by
    show S.fst x (H.chainGrading x f i) = H₁.chainGrading x (Copies.mapC (S.fst x) f) i
    simp only [chainGrading_apply, Copies.mapC_apply]
    cases i.2 <;> simp [S.fst_grading]
  snd_grading := fun x (f : Copies Site H.fiber) => Copies.ext fun i => by
    show S.snd x (H.chainGrading x f i) = H₂.chainGrading x (Copies.mapC (S.snd x) f) i
    simp only [chainGrading_apply, Copies.mapC_apply]
    cases i.2 <;> simp [S.snd_grading]

/-- A family of self-adjoint operators of the parity `c`. -/
structure IsField (H : TwistedHilbertBundle τ) (A : C(τ.space, H.fiber →L[ℂ] H.fiber)) : Prop where
  /-- The operators are self-adjoint. -/
  isSelfAdjoint : ∀ x, IsSelfAdjoint (A x)
  /-- They have the parity `c`. -/
  op_apply : ∀ e x v, H.op e x (A x v) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
    A (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v)

/-- The coefficients of a chain: an odd operator for every site, and two that commute with the
gradation, for the hoppings within the cells and between them.  They anticommute with the first,
their product is zero, and the squares of all three add up to one. -/
structure Hopping (H : TwistedHilbertBundle τ) where
  /-- The operator at each site. -/
  onsite : C(τ.space, H.fiber →L[ℂ] H.fiber)
  /-- The hopping within a cell. -/
  intra : C(τ.space, H.fiber →L[ℂ] H.fiber)
  /-- The hopping between neighbouring cells. -/
  inter : C(τ.space, H.fiber →L[ℂ] H.fiber)
  onsite_isField : H.IsField onsite
  intra_isField : H.IsField intra
  inter_isField : H.IsField inter
  onsite_grading : ∀ x v, onsite x (H.grading x v) = -H.grading x (onsite x v)
  intra_grading : ∀ x v, intra x (H.grading x v) = H.grading x (intra x v)
  inter_grading : ∀ x v, inter x (H.grading x v) = H.grading x (inter x v)
  onsite_intra : ∀ x v, onsite x (intra x v) = -intra x (onsite x v)
  onsite_inter : ∀ x v, onsite x (inter x v) = -inter x (onsite x v)
  intra_inter : ∀ x v, intra x (inter x v) = 0
  inter_intra : ∀ x v, inter x (intra x v) = 0
  sum_sq : ∀ x v, onsite x (onsite x v) + intra x (intra x v) + inter x (inter x v) = v
  isCompactOperator : ∀ x, IsCompactOperator (inter x)

namespace Hopping

variable {H : TwistedHilbertBundle τ} (D : H.Hopping)

/-- The operator of a chain. -/
def chainOperator (x : τ.space) : Copies Site H.fiber →L[ℂ] Copies Site H.fiber :=
  Copies.mapC (D.onsite x) + (Copies.mapC (D.intra x)).comp (Copies.swap Site.involutive_mate) +
    (Copies.mapC (D.inter x)).comp (Copies.swap Site.involutive_link)

lemma chainOperator_apply (x : τ.space) (f : Copies Site H.fiber) (i : Site) :
    D.chainOperator x f i = D.onsite x (f i) + D.intra x (f i.mate) +
      D.inter x (if i.link = i then 0 else f i.link) := by
  show D.onsite x (f i) + D.intra x (Copies.swap Site.involutive_mate f i) +
      D.inter x (Copies.swap Site.involutive_link f i) = _
  have : i.mate ≠ i := fun h => by simpa [Site.mate] using congrArg Prod.snd h
  rw [Copies.swap_apply, Copies.swap_apply, if_neg this]

lemma continuous_chainOperator : Continuous D.chainOperator :=
  ((Copies.continuous_mapC.comp D.onsite.continuous).add
    ((Copies.continuous_mapC.comp D.intra.continuous).clm_comp continuous_const)).add
    ((Copies.continuous_mapC.comp D.inter.continuous).clm_comp continuous_const)

/-- The square of the operator of a chain is one up to the first site. -/
lemma chainOperator_sq (x : τ.space) : D.chainOperator x * D.chainOperator x - 1 =
    -(Copies.single (0, false)).comp ((D.inter x).comp ((D.inter x).comp
      (Copies.eval (0, false)))) := by
  ext f i
  have h := D.sum_sq x (f i)
  show D.chainOperator x (D.chainOperator x f) i - f i =
    -Copies.single (0, false) (D.inter x (D.inter x (f (0, false)))) i
  rw [Copies.single_apply]
  obtain ⟨_ | n, _ | _⟩ := i <;>
  simp [chainOperator_apply, Site.mate, Site.link, D.onsite_intra, D.onsite_inter, D.intra_inter,
    D.inter_intra] at h ⊢ <;>
  linear_combination (norm := module) h

/-- The operator of a chain is odd. -/
lemma chainOperator_chainGrading (x : τ.space) (f : Copies Site H.fiber) :
    D.chainOperator x (H.chainGrading x f) = -H.chainGrading x (D.chainOperator x f) := by
  ext i
  obtain ⟨_ | n, _ | _⟩ := i <;>
  simp [chainOperator_apply, chainGrading_apply, Site.mate, Site.link, D.onsite_grading,
      D.intra_grading, D.inter_grading]
  all_goals abel

/-- The operators of a chain have the parity `c`. -/
lemma map_chainOperator (e : τ.extension.carrier) (x : τ.space) (f : Copies Site H.fiber) :
    Copies.map (H.op e x) (D.chainOperator x f) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
        D.chainOperator (τ.act (τ.extension.ext.rightHom e) x) (Copies.map (H.op e x) f) := by
  ext i
  obtain ⟨_ | n, _ | _⟩ := i <;>
  simp [chainOperator_apply, Site.mate, Site.link, D.onsite_isField.op_apply,
      D.intra_isField.op_apply, D.inter_isField.op_apply]

/-- The Fredholm family of a chain. -/
def operator : H.chain.OddFredholm where
  toFun := ⟨D.chainOperator, D.continuous_chainOperator⟩
  isSelfAdjoint x := ((Copies.isSelfAdjoint_mapC (D.onsite_isField.isSelfAdjoint x)).add
    (Copies.isSelfAdjoint_mapC_comp_swap _ (D.intra_isField.isSelfAdjoint x))).add
    (Copies.isSelfAdjoint_mapC_comp_swap _ (D.inter_isField.isSelfAdjoint x))
  odd := D.chainOperator_chainGrading
  isCompactOperator x := by
    have h : IsCompactOperator (D.chainOperator x * D.chainOperator x - 1 :
        Copies Site H.fiber →L[ℂ] Copies Site H.fiber) := by
      rw [D.chainOperator_sq]
      exact (((D.isCompactOperator x).comp_clm
        ((D.inter x).comp (Copies.eval (0, false)))).clm_comp (Copies.single (0, false))).neg
    exact h
  op_toFun := D.map_chainOperator

/-- The class of a chain. -/
def cls : FredholmK τ := FredholmK.mk ⟨H.chain, D.operator⟩

/-- The class is constant along paths of coefficients. -/
lemma cls_eq_of_path (D : unitInterval → H.Hopping)
    (h₁ : Continuous fun p : unitInterval × τ.space => (D p.1).onsite p.2)
    (h₂ : Continuous fun p : unitInterval × τ.space => (D p.1).intra p.2)
    (h₃ : Continuous fun p : unitInterval × τ.space => (D p.1).inter p.2) :
    (D 0).cls = (D 1).cls :=
  FredholmK.mk_eq_of_homotopic ⟨H.chain, fun t => (D t).operator,
    ((Copies.continuous_mapC.comp h₁).add
      ((Copies.continuous_mapC.comp h₂).clm_comp continuous_const)).add
      ((Copies.continuous_mapC.comp h₃).clm_comp continuous_const), rfl, rfl⟩

/-- Without hopping between the cells the class is zero. -/
lemma cls_eq_zero (h : ∀ x, D.inter x = 0) : D.cls = 0 :=
  FredholmK.mk_eq_zero fun x => by
    have e : D.chainOperator x * D.chainOperator x = 1 := by
      rw [← sub_eq_zero, D.chainOperator_sq, h, ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.comp_zero, neg_zero]
    exact e

/-- A family of maps carries the coefficients of a chain to those of another. -/
structure Carries {H' : TwistedHilbertBundle τ} (p : C(τ.space, H.fiber →L[ℂ] H'.fiber))
    (D' : H'.Hopping) : Prop where
  onsite : ∀ x v, p x (D.onsite x v) = D'.onsite x (p x v)
  intra : ∀ x v, p x (D.intra x v) = D'.intra x (p x v)
  inter : ∀ x v, p x (D.inter x v) = D'.inter x (p x v)

variable {D} in
lemma Carries.mapC {H' : TwistedHilbertBundle τ} {p : C(τ.space, H.fiber →L[ℂ] H'.fiber)}
    {D' : H'.Hopping} (h : D.Carries p D') (x : τ.space) (f : Copies Site H.fiber) :
    Copies.mapC (p x) (D.chainOperator x f) = D'.chainOperator x (Copies.mapC (p x) f) := by
  ext i
  simp only [Copies.mapC_apply, chainOperator_apply, map_add, h.onsite, h.intra, h.inter]
  split_ifs <;> simp

variable {D} in
/-- The class of a sum. -/
lemma cls_eq_add {H₁ H₂ : TwistedHilbertBundle τ} (S : H.Splitting H₁ H₂) {D₁ : H₁.Hopping}
    {D₂ : H₂.Hopping} (h₁ : D.Carries S.fst D₁) (h₂ : D.Carries S.snd D₂) :
    D.cls = D₁.cls + D₂.cls :=
  FredholmK.mk_eq_add (S.chain.isDirectSum (P := ⟨H.chain, D.operator⟩)
    (Q := ⟨H₁.chain, D₁.operator⟩) (R := ⟨H₂.chain, D₂.operator⟩) h₁.mapC h₂.mapC)

end Hopping

lemma _root_.FurtherNotions.Site.injective_shift : Function.Injective Site.shift :=
  Function.LeftInverse.injective Site.unshift_shift

/-- A chain is its first site and the rest, which is a chain again. -/
def firstSite (H : TwistedHilbertBundle τ) : H.chain.Splitting H H.chain where
  fst := ContinuousMap.const _ (Copies.eval (0, false))
  snd := ContinuousMap.const _ (Copies.pull Site.shift Site.injective_shift)
  norm_sq _ := Copies.norm_sq_add_norm_pull_sq Site.injective_shift Site.shift_ne
    fun i hi => ⟨i.unshift, Site.shift_unshift hi⟩
  surjective _ := Copies.exists_eq_of_pull Site.injective_shift Site.shift_ne
  fst_op _ _ _ := rfl
  snd_op _ _ _ := rfl
  fst_grading x f := H.chainGrading_apply x f _
  snd_grading := fun x (f : Copies Site H.fiber) => Copies.ext fun i => by
    show H.chainGrading x f i.shift =
      H.chainGrading x (Copies.pull Site.shift Site.injective_shift f) i
    rcases i with ⟨n, _ | _⟩ <;> simp [chainGrading_apply, Site.shift]

namespace Hopping

variable {H : TwistedHilbertBundle τ} (D : H.Hopping)

/-- Without hopping within the cells the first site of a chain splits off. -/
lemma cls_eq_mk (h : ∀ x, D.intra x = 0) (F : H.OddFredholm) (hF : ∀ x, F.toFun x = D.onsite x) :
    D.cls = FredholmK.mk ⟨H, F⟩ := by
  let D' : H.Hopping :=
    { onsite := D.onsite
      intra := D.inter
      inter := 0
      onsite_isField := D.onsite_isField
      intra_isField := D.inter_isField
      inter_isField := ⟨fun _ => .zero _, fun _ _ _ => by simp⟩
      onsite_grading := D.onsite_grading
      intra_grading := D.inter_grading
      inter_grading := fun _ _ => by simp
      onsite_intra := D.onsite_inter
      onsite_inter := fun _ _ => by simp
      intra_inter := fun _ _ => by simp
      inter_intra := fun _ _ => by simp
      sum_sq := fun x v => by simpa [h] using D.sum_sq x v
      isCompactOperator := fun _ => isCompactOperator_zero }
  have e := FredholmK.mk_eq_add (H.firstSite.isDirectSum (P := ⟨H.chain, D.operator⟩)
    (Q := ⟨H, F⟩) (R := ⟨H.chain, D'.operator⟩) (fun x (f : Copies Site H.fiber) => by
      show D.chainOperator x f (0, false) = F.toFun x (f (0, false))
      simp [chainOperator_apply, h, hF, Site.link]) fun x (f : Copies Site H.fiber) =>
    Copies.ext fun i => by
      show D.chainOperator x f i.shift =
        D'.chainOperator x (Copies.pull Site.shift Site.injective_shift f) i
      rcases i with ⟨n, _ | _⟩ <;>
      simp [chainOperator_apply, h, Site.shift, Site.link, Site.mate, D'])
  exact e.trans ((congrArg _ (D'.cls_eq_zero fun _ => rfl)).trans (add_zero _))

end Hopping

end TwistedHilbertBundle

end FurtherNotions

end
