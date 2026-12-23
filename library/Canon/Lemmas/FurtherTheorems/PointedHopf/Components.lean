import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.PositiveParts
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Regular
import Canon.Lemmas.FurtherTheorems.PointedHopf.Letters

/-!
# The positive parts of the components of a datum

A datum whose components are braidings of finite Cartan type, each at its own root of unity, has a
linking with the Serre relations of the components.  The algebra of a component is the positive
part of its braiding, so the monomials in the root vectors of each component are a basis of it
whose products have leading terms.

## Main definitions

* `FurtherTheorems.PointedHopf.PositiveComponents`: the components with their positive parts.
* `PositiveComponents.linking`: the linking of given scalars.
* `PositiveComponents.componentEquiv`: the algebra of a component.
* `PositiveComponents.Position`, `rootVec`: the positive roots and their root vectors.
* `PositiveComponents.leadingBases`: the bases of the components.
-/

noncomputable section

open FreeAlgebra Submodule GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

/-- The components of a datum with the positive parts of their braidings. -/
structure PositiveComponents {k ι Γ : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CommGroup Γ]
    (D : Datum k Γ ι) where
  /-- The component of an index. -/
  comp : ι → ℕ
  /-- The positive part of a component. -/
  part : ∀ n, PositiveDatum k {i // comp i = n}
  /-- Its braiding is that of the datum. -/
  q_eq : ∀ n a b, (part n).q a b = D.braiding a b
  /-- Different components commute up to inverse scalars. -/
  edge : ∀ a b, comp a ≠ comp b → D.braiding a b * D.braiding b a = 1

namespace PositiveComponents

variable {k ι Γ : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CommGroup Γ] {D : Datum k Γ ι}
  (C : PositiveComponents D)

/-- The exponent of a Serre element and its equation. -/
theorem serre_equation {n : ℕ} {a b : {i // C.comp i = n}} (hab : a ≠ b) :
    (C.part n).C.serreExp a b = (-(C.part n).C.cartan a b).toNat + 1 ∧
      D.braiding a a ^ (-(C.part n).C.cartan a b).toNat *
        (D.braiding a b * D.braiding b a) = 1 := by
  have h := (C.part n).C.cartan_nonpos a b hab
  refine ⟨by rw [QuantumGroup.CartanDatum.serreExp]; omega, ?_⟩
  have h1 := (C.part n).edge a b
  have h0 := (C.part n).q_ne_zero a a
  simp only [C.q_eq] at h1 h0
  rw [h1, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ h0, neg_add_cancel,
    zpow_zero]

/-- The Serre elements inside the components. -/
def serreRelations : Set (FreeAlgebra k ι) :=
  {u | ∃ n, ∃ a b : {i // C.comp i = n}, a ≠ b ∧
    u = adString D.braiding (a : ι) b ((C.part n).C.serreExp a b)}

/-- The linking with given scalars. -/
def linking (lam : ι → ι → k) (hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1) : Linking D where
  comp := C.comp
  lam := lam
  rel := C.serreRelations
  edge := C.edge
  linked := hlam
  rel_comp := by
    rintro u ⟨n, a, b, -, rfl⟩
    exact ⟨n, by simp [scaleHom_adString, a.2, b.2]⟩
  rel_scale := by
    rintro u ⟨n, a, b, -, rfl⟩ c
    exact ⟨_, scaleHom_adString _ _ c _ _⟩
  rel_zero := by
    rintro u ⟨n, a, b, -, rfl⟩
    simp [scaleHom_adString]
  rel_leftD := by
    rintro u ⟨n, a, b, hab, rfl⟩ l
    obtain ⟨e, h⟩ := C.serre_equation hab
    rw [e, leftD_adString_succ_eq_zero D.braiding (Subtype.coe_injective.ne hab) h]
  rel_rightD := by
    rintro u ⟨n, a, b, hab, rfl⟩ l
    obtain ⟨e, h⟩ := C.serre_equation hab
    rw [e, rightD_adString_succ_eq_zero D.braiding (Subtype.coe_injective.ne hab) h]

section Component

variable (lam : ι → ι → k) (hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1) (n : ℕ)

/-- The positive part of a component maps to its algebra. -/
def toComponent : SerreQuotient (C.part n).q (C.part n).C.serreExp →ₐ[k]
    (C.linking lam hlam).ComponentAlgebra n :=
  RingQuot.liftAlgHom k ⟨((C.linking lam hlam).componentMk n).comp incl, fun x y hxy => by
    obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
    rw [map_zero, AlgHom.comp_apply, incl_adString (C.q_eq n)]
    exact Linking.componentMk_rel _ _ ⟨n, a, b, hab, rfl⟩⟩

/-- The map to the algebra of a component on the class of a word. -/
theorem toComponent_proj (u : FreeAlgebra k {i // C.comp i = n}) :
    C.toComponent lam hlam n ((C.part n).proj u) =
      (C.linking lam hlam).componentMk n (incl u) :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ u

/-- The algebra of a component maps to its positive part. -/
def ofComponent : (C.linking lam hlam).ComponentAlgebra n →ₐ[k]
    SerreQuotient (C.part n).q (C.part n).C.serreExp :=
  Linking.componentLift ((C.part n).proj.comp restr)
    (fun u hu => by
      obtain ⟨m, a, b, hab, rfl⟩ := hu
      rw [AlgHom.comp_apply]
      by_cases hm : m = n
      · subst hm
        rw [← incl_adString (C.q_eq m), restr_incl]
        exact serreMk_adString _ _ hab
      · rw [← restr_incl (restr _), incl_restr, scaleHom_adString,
          if_neg (b.2.trans_ne hm), mul_zero, zero_smul, map_zero, map_zero])
    fun j hj => by simp [show C.comp j ≠ n from hj]

/-- The map to the positive part on a class. -/
theorem ofComponent_mk (u : FreeAlgebra k ι) :
    C.ofComponent lam hlam n ((C.linking lam hlam).componentMk n u) =
      (C.part n).proj (restr u) :=
  Linking.componentLift_mk _ _ _ u

/-- **The algebra of a component is the positive part of its braiding.** -/
def componentEquiv : SerreQuotient (C.part n).q (C.part n).C.serreExp ≃ₐ[k]
    (C.linking lam hlam).ComponentAlgebra n :=
  AlgEquiv.ofAlgHom (C.toComponent lam hlam n) (C.ofComponent lam hlam n)
    (AlgHom.ext fun x => by
      obtain ⟨u, rfl⟩ := (C.linking lam hlam).componentMk_surjective n x
      rw [AlgHom.comp_apply, ofComponent_mk, toComponent_proj, incl_restr]
      exact (C.linking lam hlam).componentMk_scaleHom_indicator n u)
    (AlgHom.ext fun x => by
      obtain ⟨u, rfl⟩ := serreMk_surjective (C.part n).q (C.part n).C.serreExp x
      rw [AlgHom.comp_apply]
      exact (congrArg _ (C.toComponent_proj lam hlam n u)).trans
        ((C.ofComponent_mk lam hlam n _).trans (congrArg _ (restr_incl u))))

/-- The identification on the class of a word. -/
theorem componentEquiv_proj (u : FreeAlgebra k {i // C.comp i = n}) :
    C.componentEquiv lam hlam n ((C.part n).proj u) =
      (C.linking lam hlam).componentMk n (incl u) :=
  C.toComponent_proj lam hlam n u

end Component

/-- A bound for the numbers of the components. -/
def bound : ℕ :=
  Finset.univ.sup C.comp + 1

/-- The bound exceeds the numbers of the components. -/
theorem comp_lt_bound (i : ι) : C.comp i < C.bound :=
  Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))

/-- The positive roots, as positions in the longest words of the components. -/
abbrev Position : Type :=
  Σ n : Fin C.bound, Fin (C.part n).w.length

/-- The root vector of a positive root. -/
def rootVec (r : C.Position) : FreeAlgebra k ι :=
  incl ((C.part r.1).rootVector r.2)

/-- The degree of a positive root. -/
def rootDeg (r : C.Position) (i : ι) : ℕ :=
  if h : C.comp i = r.1 then (C.part r.1).rootDegree r.2 ⟨i, h⟩ else 0

/-- The ordered monomial in the root vectors. -/
def monomial (α : C.Position → ℕ) : FreeAlgebra k ι :=
  (List.ofFn fun n : Fin C.bound => incl ((C.part n).monomial fun r => α ⟨n, r⟩)).prod

/-- The degree of a positive root lies in its component. -/
theorem comp_eq_of_rootDeg_ne_zero {r : C.Position} {i : ι} (h : C.rootDeg r i ≠ 0) :
    C.comp i = r.1 :=
  of_not_not fun hi => h (dif_neg hi)

/-- The degree of a positive root is not zero. -/
theorem rootDeg_ne_zero (r : C.Position) : C.rootDeg r ≠ 0 := fun h =>
  (C.part r.1).rootDegree_ne_zero r.2 (funext fun i => by
    have := congrFun h i
    rwa [rootDeg, dif_pos i.2] at this)

/-- A product over the indices of one component. -/
theorem prod_pow_dite {n : ℕ} (c : ι → k) (v : {i // C.comp i = n} → ℕ) :
    (∏ i, c i ^ if h : C.comp i = n then v ⟨i, h⟩ else 0) =
      ∏ i : {i // C.comp i = n}, c i ^ v i := by
  have h1 : ∏ i : {i // C.comp i = n}, (c i ^ if h : C.comp i = n then v ⟨i, h⟩ else 0) =
      ∏ i : {i // C.comp i = n}, c i ^ v i :=
    Finset.prod_congr rfl fun i _ => by rw [dif_pos i.2]
  have h2 : ∏ i : {i // ¬C.comp i = n}, (c i ^ if h : C.comp i = n then v ⟨i, h⟩ else 0) = 1 :=
    Finset.prod_eq_one fun i _ => by rw [dif_neg i.2, pow_zero]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => C.comp i = n), h1, h2, mul_one]

/-- A scaling on an element of one component of given degree. -/
theorem scaleHom_incl_of_mem {n : ℕ} (c : ι → k) {v : {i // C.comp i = n} → ℕ}
    {u : FreeAlgebra k {i // C.comp i = n}} (hu : u ∈ freePiece k fun i => (v i : ℤ)) :
    scaleHom c (incl u) =
      (∏ i, c i ^ if h : C.comp i = n then v ⟨i, h⟩ else 0) • incl u := by
  rw [scaleHom_incl, scaleHom_of_mem _ hu, map_smul, prod_pow_dite]
  simp only [zpow_natCast]

/-- A scaling on the monomial of one component. -/
theorem scaleHom_incl_monomial (c : ι → k) (α : C.Position → ℕ) (n : Fin C.bound) :
    scaleHom c (incl ((C.part n).monomial fun r => α ⟨n, r⟩)) =
      (∏ i, c i ^ ∑ r, α ⟨n, r⟩ * C.rootDeg ⟨n, r⟩ i) •
        incl ((C.part n).monomial fun r => α ⟨n, r⟩) := by
  rw [C.scaleHom_incl_of_mem c ((C.part n).monomial_mem _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => congrArg (c i ^ ·) ?_
  by_cases h : C.comp i = n <;> simp [rootDeg, h]

/-- **A scaling multiplies a monomial by a scalar.** -/
theorem scaleHom_monomial (c : ι → k) (α : C.Position → ℕ) :
    scaleHom c (C.monomial α) = (∏ i, c i ^ ∑ r, α r * C.rootDeg r i) • C.monomial α := by
  have h : ∀ {m : ℕ} (u : Fin m → FreeAlgebra k ι) (t : Fin m → k),
      (∀ n, scaleHom c (u n) = t n • u n) →
        scaleHom c (List.ofFn u).prod = (∏ n, t n) • (List.ofFn u).prod := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro u t hu
      rw [List.ofFn_succ, List.prod_cons, map_mul, hu, ih _ _ fun n => hu n.succ,
        smul_mul_smul_comm, Fin.prod_univ_succ]
  rw [monomial, h _ _ (C.scaleHom_incl_monomial c α), Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_sigma]

/-- The exponents of one component. -/
abbrev ExpOf (n : ℕ) := {α : C.Position → ℕ // ∀ r, (r.1 : ℕ) ≠ n → α r = 0}

/-- The exponents of one component as exponents of its positive part. -/
def expHom (n : ℕ) : (C.Position → ℕ) →+ (Fin (C.part n).w.length → ℕ) where
  toFun α r := if h : n < C.bound then α ⟨⟨n, h⟩, r⟩ else 0
  map_zero' := funext fun r => by simp
  map_add' α β := funext fun r => by by_cases h : n < C.bound <;> simp [h]

/-- The longest word of an empty component is empty. -/
theorem length_eq_zero {n : ℕ} (h : ¬n < C.bound) : (C.part n).w.length = 0 := by
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  exact fun i _ => h (i.2 ▸ C.comp_lt_bound i)

/-- An exponent of one component is determined by the one of its positive part. -/
theorem expHom_injective {n : ℕ} {α β : C.ExpOf n} (h : C.expHom n α = C.expHom n β) : α = β := by
  refine Subtype.ext (funext fun r => ?_)
  by_cases hr : (r.1 : ℕ) = n
  · subst hr
    have := congrFun h r.2
    simpa [expHom, r.1.2] using this
  · rw [α.2 r hr, β.2 r hr]

/-- Every exponent of the positive part comes from one of the component. -/
theorem expHom_surjective (n : ℕ) (e : Fin (C.part n).w.length → ℕ) :
    ∃ α : C.ExpOf n, C.expHom n α = e := by
  refine ⟨⟨fun r => if h : (r.1 : ℕ) = n then e (h ▸ r.2) else 0, fun r hr => dif_neg hr⟩,
    funext fun r => ?_⟩
  by_cases h : n < C.bound
  · simp [expHom, h]
  · exact (Fin.cast (C.length_eq_zero h) r).elim0

/-- A monomial of one component. -/
theorem monomial_eq_incl {n : ℕ} (α : C.ExpOf n) :
    C.monomial α = incl ((C.part n).monomial (C.expHom n α)) := by
  by_cases hn : n < C.bound
  · rw [monomial, QuantumGroup.OrderedMonomial.prod_ofFn_eq_of_ne _ ⟨n, hn⟩ fun m hm => ?_]
    · simp [expHom, hn]
    · have h0 : (fun r => (α : C.Position → ℕ) ⟨m, r⟩) = 0 :=
        funext fun r => α.2 _ fun e => hm (Fin.ext e)
      rw [h0]
      simp [PositiveDatum.monomial]
  · have h0 : (α : C.Position → ℕ) = 0 := funext fun r => α.2 r fun e => hn (e ▸ r.1.2)
    rw [h0, map_zero]
    have h1 : ∀ m, (C.part m).monomial 0 = 1 := fun m => by simp [PositiveDatum.monomial]
    rw [h1, map_one, monomial]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hx
    exact (congrArg incl (h1 m)).trans (map_one _)

variable (lam : ι → ι → k) (hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1)

/-- A monomial of one component is a member of the basis of its positive part. -/
theorem componentMk_monomial {n : ℕ} (α : C.ExpOf n) :
    (C.linking lam hlam).componentMk n (C.monomial α) =
      C.componentEquiv lam hlam n ((C.part n).basis (C.expHom n α)) := by
  rw [C.monomial_eq_incl, PositiveDatum.basis_apply, componentEquiv_proj]

/-- **The bases of the components.** -/
def componentBases : (C.linking lam hlam).ComponentBases C.Position where
  part r := r.1
  deg := C.rootDeg
  comp_eq _ _ h := C.comp_eq_of_rootDeg_ne_zero h
  deg_ne_zero := C.rootDeg_ne_zero
  mono := C.monomial
  mono_zero := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hx
    simp [PositiveDatum.monomial]
  scale_mono := C.scaleHom_monomial
  linearIndependent n := by
    have h := ((C.part n).basis.map
      (C.componentEquiv lam hlam n).toLinearEquiv).linearIndependent.comp
        (fun α : C.ExpOf n => C.expHom n α) fun _ _ => C.expHom_injective
    exact (funext fun α => C.componentMk_monomial lam hlam α :
      (fun α : C.ExpOf n => (C.linking lam hlam).componentMk n (C.monomial α)) = _) ▸ h
  span_eq_top n := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy := ((C.part n).basis.map (C.componentEquiv lam hlam n).toLinearEquiv).mem_span y
    refine span_mono ?_ hy
    rintro _ ⟨e, rfl⟩
    obtain ⟨α, rfl⟩ := C.expHom_surjective n e
    exact ⟨α, C.componentMk_monomial lam hlam α⟩

/-- **The leading bases of the components.** -/
def leadingBases : (C.linking lam hlam).LeadingBases C.Position
    (fun n => ℤ ×ₗ Lex (Fin (C.part n).w.length → ℤ)) where
  toComponentBases := C.componentBases lam hlam
  ord n := (C.part n).order.comp (C.expHom n)
  ord_injective n _ _ h := C.expHom_injective ((C.part n).order_injective h)
  mono_mul n α β := by
    obtain ⟨c, hc, h⟩ := (C.part n).monomial_mul_sub_mem (C.expHom n α) (C.expHom n β)
    refine ⟨c, hc, ?_⟩
    let γ : C.ExpOf n := ⟨α.1 + β.1, fun r hr => by rw [Pi.add_apply, α.2 r hr, β.2 r hr]⟩
    have h1 := mem_map_of_mem (f := (C.componentEquiv lam hlam n).toLinearMap) h
    rw [map_span, ← map_add (C.expHom n)] at h1
    have e1 : (C.componentEquiv lam hlam n).toLinearMap
        ((C.part n).proj ((C.part n).monomial (C.expHom n α) *
          (C.part n).monomial (C.expHom n β)) - c • (C.part n).basis (C.expHom n (α.1 + β.1))) =
        (C.linking lam hlam).componentMk n (C.monomial α * C.monomial β) -
          c • (C.linking lam hlam).componentMk n (C.monomial (α.1 + β.1)) := by
      rw [map_sub, map_smul, C.monomial_eq_incl α, C.monomial_eq_incl β, ← map_mul]
      exact congrArg₂ _ (C.componentEquiv_proj lam hlam n _)
        (congrArg _ (C.componentMk_monomial lam hlam γ).symm)
    rw [e1] at h1
    refine span_mono ?_ h1
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    obtain ⟨δ, rfl⟩ := C.expHom_surjective n e
    exact ⟨δ, he, C.componentMk_monomial lam hlam δ⟩

/-- The power of a root vector that is normal. -/
def rootPower (r : C.Position) : FreeAlgebra k ι :=
  C.rootVec r ^ (C.part r.1).l

/-- The power in the positive part of its component. -/
theorem rootPower_eq_incl (r : C.Position) : C.rootPower r = incl ((C.part r.1).z r.2) :=
  (map_pow _ _ _).symm

/-- A power of a root vector is a monomial. -/
theorem monomial_single (r : C.Position) (m : ℕ) :
    C.monomial (Pi.single r m) = C.rootVec r ^ m := by
  obtain ⟨n, r⟩ := r
  let α : C.ExpOf n := ⟨Pi.single ⟨n, r⟩ m, fun s hs => Pi.single_eq_of_ne
    (fun e => hs (by rw [e])) _⟩
  have h : C.expHom n α = Pi.single r m := funext fun s => by
    by_cases hs : s = r
    · subst hs
      simp [expHom, α]
    · have hne : (⟨n, s⟩ : C.Position) ≠ ⟨n, r⟩ := fun e => hs (by simpa using e)
      simp [expHom, α, Pi.single_eq_of_ne hs, Pi.single_eq_of_ne hne]
  refine (C.monomial_eq_incl α).trans ?_
  rw [h, rootVec, ← map_pow, PositiveDatum.monomial,
    QuantumGroup.OrderedMonomial.prod_ofFn_eq_of_ne _ r fun s hs => by
      rw [Pi.single_eq_of_ne hs, pow_zero], Pi.single_eq_same]

/-- **The powers of the root vectors.** -/
def rootPowers : Linking.RootPowers (C.leadingBases lam hlam) where
  l r := (C.part r.1).l
  l_pos r := Nat.zero_lt_of_lt (C.part r.1).one_lt
  Z := C.rootPower
  isEigen r c := by
    rw [rootPower, ← monomial_single, scaleHom_monomial]
    rfl
  lead r := ⟨1, one_ne_zero, by
    have e : (C.leadingBases lam hlam).mono (Pi.single r (C.part r.1).l) = C.rootPower r :=
      C.monomial_single r _
    rw [one_smul, e, sub_self]
    exact zero_mem _⟩
  mul_ι r i hi := by
    obtain ⟨n, r⟩ := r
    replace hi : C.comp i = n := hi
    have h := congrArg (C.componentEquiv lam hlam n) ((C.part n).z_mul r (FreeAlgebra.ι k ⟨i, hi⟩))
    have e1 : incl ((C.part n).z r * FreeAlgebra.ι k ⟨i, hi⟩) =
        C.rootPower ⟨n, r⟩ * FreeAlgebra.ι k i := by rw [map_mul, incl_ι, rootPower_eq_incl]
    have e2 : incl (FreeAlgebra.ι k ⟨i, hi⟩ * (C.part n).z r) =
        FreeAlgebra.ι k i * C.rootPower ⟨n, r⟩ := by rw [map_mul, incl_ι, rootPower_eq_incl]
    rw [componentEquiv_proj, componentEquiv_proj, scaleHom_ι, smul_mul_assoc, map_smul, map_smul,
      e1, e2] at h
    refine h.trans (congrArg (· • _) ?_)
    rw [PositiveDatum.zChar, Finset.prod_congr rfl fun a _ => by rw [C.q_eq], ← C.prod_pow_dite
      (fun a => D.braiding a i) fun a => (C.part n).l * (C.part n).rootDegree r a]
    refine Finset.prod_congr rfl fun a _ => congrArg _ ?_
    rw [Linking.ComponentBases.weight_apply, Finset.sum_eq_single (⟨n, r⟩ : C.Position)
      (fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_mul]) (by simp), Pi.single_eq_same]
    change _ = (C.part n).l * C.rootDeg ⟨n, r⟩ a
    by_cases ha : C.comp a = n <;> simp [rootDeg, ha]
  leftD_eq_zero r a := by
    change (C.linking lam hlam).componentMk r.1 _ = 0
    rw [C.rootPower_eq_incl]
    by_cases ha : C.comp a = r.1
    · have h := leftD_incl (C.q_eq r.1) ⟨a, ha⟩ ((C.part r.1).z r.2)
      rw [h, ← componentEquiv_proj, PositiveDatum.leftD_z, map_zero]
    · rw [leftD_incl_eq_zero (p := fun i => C.comp i = r.1) ha, map_zero]
  rightD_eq_zero r a := by
    change (C.linking lam hlam).componentMk r.1 _ = 0
    rw [C.rootPower_eq_incl]
    by_cases ha : C.comp a = r.1
    · have h := rightD_incl (C.q_eq r.1) ⟨a, ha⟩ ((C.part r.1).z r.2)
      rw [h, ← componentEquiv_proj, PositiveDatum.rightD_z, map_zero]
    · rw [rightD_incl_eq_zero (p := fun i => C.comp i = r.1) ha, map_zero]

end PositiveComponents

end FurtherTheorems.PointedHopf
