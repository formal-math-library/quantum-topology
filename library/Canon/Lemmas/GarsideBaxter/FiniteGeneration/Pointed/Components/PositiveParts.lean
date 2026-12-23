/-
The positive parts of the components of a braiding of finite Cartan type.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.Linking
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Leading
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Basis

/-!
# The positive parts of the components

To each component belongs a datum for the positive part: the braiding near the component, the
braiding of `U_ζ` away from it.  Killing the other letters turns its basis into a leading basis of
the algebra of the component, and the powers of its root vectors are normal there and killed by
the derivations.

## Main definitions

* `CartanTypeDatum.componentDatum`, `CartanTypeDatum.positiveDatum`: the datum of a component.
* `CartanTypeDatum.rootVec`, `CartanTypeDatum.rootDeg`: root vectors and their degrees.
* `CartanTypeDatum.componentBases`, `CartanTypeDatum.leadingBases`: the bases of the components.
* `CartanTypeDatum.rootPower`, `CartanTypeDatum.powerScale`: the normal powers and their scalars.

## Main statements

* `CartanTypeDatum.componentMk_rootPower_mul`: the powers are normal.
* `CartanTypeDatum.componentMk_leftD_rootPower`, `componentMk_rightD_rootPower`: the derivations
  kill them.
-/

noncomputable section

open FreeAlgebra QuantumGroup Submodule

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k]

/-- A string only sees two entries of the braiding. -/
theorem adString_congr {q q' : ι → ι → k} {i j : ι} (hi : q i i = q' i i) (hj : q i j = q' i j)
    (n : ℕ) : adString q i j n = adString q' i j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [adString, adString, adL_apply, adL_apply, scaleHom_adString, scaleHom_adString, ih, hi, hj]

/-- A left derivation only sees its column of the braiding. -/
theorem leftD_congr [DecidableEq ι] {q q' : ι → ι → k} {l : ι} (h : ∀ j, q j l = q' j l) :
    leftD q l = leftD q' l := by
  simp only [leftD, leftHom, h]

/-- A right derivation only sees its row of the braiding. -/
theorem rightD_congr [DecidableEq ι] {q q' : ι → ι → k} {l : ι} (h : ∀ j, q l j = q' l j) :
    rightD q l = rightD q' l := by
  simp only [rightD, rightHom, h]

section

variable {Γ : Type*} [CommGroup Γ] [DecidableEq ι] {D : Datum k Γ ι} (S : Linking D)

/-- The algebra of a component only sees the scalars of its indices. -/
theorem Linking.componentMk_scaleHom_congr {n : ℕ} {c c' : ι → k}
    (h : ∀ j, S.comp j = n → c j = c' j) (u : FreeAlgebra k ι) :
    S.componentMk n (scaleHom c u) = S.componentMk n (scaleHom c' u) := by
  refine AlgHom.congr_fun (?_ : (S.componentMk n).comp (scaleHom c) =
    (S.componentMk n).comp (scaleHom c')) u
  refine FreeAlgebra.hom_ext (funext fun j => ?_)
  by_cases hj : S.comp j = n
  · simp [h j hj]
  · simp [S.componentMk_ι n hj]

/-- The letters outside a component may be killed first. -/
theorem Linking.componentMk_scaleHom_indicator (n : ℕ) (u : FreeAlgebra k ι) :
    S.componentMk n (scaleHom (fun j => if S.comp j = n then 1 else 0) u) = S.componentMk n u :=
  (S.componentMk_scaleHom_congr (c' := (1 : ι → k)) (fun _ hj => if_pos hj) u).trans
    (congrArg _ (scaleHom_one u))

/-- The constant term on the algebra of a component. -/
def Linking.componentAug (n : ℕ) : S.ComponentAlgebra n →ₐ[k] k :=
  Linking.componentLift (algebraMapInv : FreeAlgebra k ι →ₐ[k] k)
    (fun u hu => by
      have h : (algebraMapInv : FreeAlgebra k ι →ₐ[k] k).comp (scaleHom (0 : ι → k)) =
          algebraMapInv := FreeAlgebra.hom_ext (funext fun j => by simp [algebraMapInv])
      rw [← h, AlgHom.comp_apply, S.rel_zero u hu, map_zero])
    fun i _ => by simp [algebraMapInv]

end

variable [Fintype ι] [DecidableEq ι]

namespace CartanTypeDatum

variable {q : ι → ι → k} (T : CartanTypeDatum q)

/-- The braiding near a component, completed by that of `U_ζ`. -/
def blockBraiding (n : ℕ) (z : kˣ) (a b : ι) : k :=
  if component T.C a = n ∨ component T.C b = n then q a b else baseBraiding T.C z a b

/-- The datum of the positive part of a component. -/
@[reducible] def componentDatum (n : ℕ) (z : kˣ) (h : ∃ i, component T.C i = n ∧ T.ζ i = z) :
    PositiveDatum k ι where
  C := T.C
  finite := T.finite
  l := orderOf (z : k)
  one_lt := by
    obtain ⟨i, -, rfl⟩ := h
    rw [T.orderOf_ζ]
    have := T.eleven_le_orderOf i
    omega
  odd := by
    obtain ⟨i, -, rfl⟩ := h
    rw [T.orderOf_ζ]
    exact T.odd i
  coprime a := by
    obtain ⟨i, -, rfl⟩ := h
    rw [T.orderOf_ζ]
    exact T.coprime i a
  ζ := z
  primitive := IsPrimitiveRoot.orderOf _
  isolated h3 := by
    obtain ⟨i, -, rfl⟩ := h
    rw [T.orderOf_ζ] at h3
    have := T.eleven_le_orderOf i
    omega
  w := T.w
  longest := T.longest
  q := T.blockBraiding n z
  diag a := by
    obtain ⟨i, hi, rfl⟩ := h
    by_cases ha : component T.C a = n
    · rw [blockBraiding, if_pos (Or.inl ha), T.diag, T.ζ_eq_of_component_eq (ha.trans hi.symm)]
    · rw [blockBraiding, if_neg (by tauto), baseBraiding_self]
  edge a b := by
    obtain ⟨i, hi, rfl⟩ := h
    by_cases ha : component T.C a = n
    · simp only [blockBraiding, ha, true_or, or_true, if_true]
      exact T.isCartan.edge a b
    · by_cases hb : component T.C b = n
      · have hne : component T.C a ≠ component T.C b := fun e => ha (e.trans hb)
        simp only [blockBraiding, hb, true_or, or_true, if_true]
        rw [T.edge_of_component_ne hne, cartan_eq_zero_of_component_ne hne, zpow_zero]
      · simp only [blockBraiding, ha, hb, or_self, if_false]
        rw [baseBraiding_comm (C := T.C) (ζ := T.ζ i) b a, baseBraiding_self, baseBraiding,
          ← Units.val_mul, ← zpow_add, ← Units.val_pow_eq_pow_val, ← Units.val_zpow_eq_zpow_val,
          ← zpow_natCast, ← zpow_mul]
        congr 2
        push_cast
        ring

/-- The datum of the component of an index. -/
@[reducible] def positiveDatum (i : ι) : PositiveDatum k ι :=
  T.componentDatum (component T.C i) (T.ζ i) ⟨i, rfl, rfl⟩

/-- The order of the root of unity of a component is that of the diagonal entry. -/
theorem positiveDatum_l (i : ι) : (T.positiveDatum i).l = orderOf (q i i) :=
  T.orderOf_ζ i

/-- The root vector of a position, in the component of its letter. -/
def rootVec (r : Fin T.w.length) : FreeAlgebra k ι :=
  (T.positiveDatum (T.w.get r)).rootVector r

/-- The degree of the root of a position. -/
def rootDeg (r : Fin T.w.length) (a : ι) : ℕ :=
  (T.C.wordRoot T.w r a).toNat

/-- The support of a root lies in the component of its letter. -/
theorem component_eq_of_rootDeg_ne_zero {r : Fin T.w.length} {a : ι} (h : T.rootDeg r a ≠ 0) :
    component T.C a = component T.C (T.w.get r) :=
  component_of_wordRoot_ne_zero fun h' => h (by rw [rootDeg, h']; rfl)

/-- The root vectors are those of the datum of any index of their component. -/
theorem rootVector_eq {i : ι} {r : Fin T.w.length}
    (h : component T.C (T.w.get r) = component T.C i) :
    (T.positiveDatum i).rootVector r = T.rootVec r := by
  have key : ∀ (n n' : ℕ) (z z' : kˣ) (H : ∃ a, component T.C a = n ∧ T.ζ a = z)
      (H' : ∃ a, component T.C a = n' ∧ T.ζ a = z'), n = n' → z = z' →
      (T.componentDatum n z H).rootVector r = (T.componentDatum n' z' H').rootVector r := by
    rintro _ _ _ _ _ _ rfl rfl
    rfl
  exact key _ _ _ _ _ _ h.symm (T.ζ_eq_of_component_eq h.symm)

/-- A root vector is homogeneous of the degree of its root. -/
theorem rootVec_mem (r : Fin T.w.length) :
    T.rootVec r ∈ freePiece k (fun a => (T.rootDeg r a : ℤ)) :=
  (T.positiveDatum (T.w.get r)).rootVector_mem r

/-- The ordered monomial in the root vectors. -/
def rootMonomial (α : Fin T.w.length → ℕ) : FreeAlgebra k ι :=
  (List.ofFn fun r => T.rootVec r ^ α r).prod

/-- Scalings multiply a monomial by a scalar. -/
theorem scaleHom_rootMonomial (c : ι → k) (α : Fin T.w.length → ℕ) :
    scaleHom c (T.rootMonomial α) =
      (∏ a, c a ^ ∑ r, α r * T.rootDeg r a) • T.rootMonomial α := by
  have h := prod_ofFn_mem_freePiece fun r => pow_mem_freePiece (T.rootVec_mem r) (α r)
  have h0 : (∑ r, α r • fun a => (T.rootDeg r a : ℤ)) =
      fun a => ((∑ r, α r * T.rootDeg r a : ℕ) : ℤ) := by
    funext a
    simp
  rw [rootMonomial, scaleHom_of_mem c (h0 ▸ h)]
  simp only [zpow_natCast]

/-- A monomial of one component is one of the datum of the component. -/
theorem rootMonomial_eq {i : ι} {α : Fin T.w.length → ℕ}
    (h : ∀ r, component T.C (T.w.get r) ≠ component T.C i → α r = 0) :
    T.rootMonomial α = (T.positiveDatum i).monomial α := by
  refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
  by_cases hr : component T.C (T.w.get r) = component T.C i
  · rw [T.rootVector_eq hr]
  · rw [h r hr, pow_zero, pow_zero]

/-- The power of a root vector that is normal. -/
def rootPower (r : Fin T.w.length) : FreeAlgebra k ι :=
  T.rootVec r ^ T.rootOrder r

/-- The scalar by which a power passes a generator. -/
def powerScale (r : Fin T.w.length) (j : ι) : k :=
  ∏ a, q a j ^ (T.rootOrder r * T.rootDeg r a)

/-- A power of a root vector is the normal power in the datum of its component. -/
theorem rootPower_eq_z (r : Fin T.w.length) :
    T.rootPower r = (T.positiveDatum (T.w.get r)).z r := by
  rw [rootPower, rootOrder, ← T.positiveDatum_l]
  rfl

/-- Scalings multiply a power of a root vector by a scalar. -/
theorem scaleHom_rootPower (c : ι → k) (r : Fin T.w.length) :
    scaleHom c (T.rootPower r) =
      (∏ a, c a ^ (T.rootOrder r * T.rootDeg r a)) • T.rootPower r := by
  rw [rootPower, scaleHom_of_mem c (pow_mem_freePiece (T.rootVec_mem r) _)]
  simp only [Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, zpow_natCast]

/-- A power of a root vector is the monomial of its position. -/
theorem rootMonomial_single (r : Fin T.w.length) (n : ℕ) :
    T.rootMonomial (Pi.single r n) = T.rootVec r ^ n := by
  rw [rootMonomial, OrderedMonomial.prod_ofFn_eq_of_ne _ r fun s hs => by
    rw [Pi.single_eq_of_ne hs, pow_zero], Pi.single_eq_same]

variable {Γ : Type*} [CommGroup Γ] {D : Datum k Γ ι}

section

variable (T : CartanTypeDatum D.braiding) (lam : ι → ι → k)
  (hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1) (i : ι)

/-- The positive part of a component maps onto its algebra. -/
def toComponent : SerreQuotient (T.positiveDatum i).q (T.positiveDatum i).C.serreExp →ₐ[k]
    (T.linking lam hlam).ComponentAlgebra (component T.C i) :=
  RingQuot.liftAlgHom k ⟨(T.linking lam hlam).componentMk (component T.C i), fun x y hxy => by
    obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
    rw [map_zero]
    by_cases h : component T.C a = component T.C i ∧ component T.C b = component T.C i
    · refine Linking.componentMk_rel _ _ ⟨a, b, hab, h.1.trans h.2.symm, ?_⟩
      exact adString_congr (if_pos (Or.inl h.1)) (if_pos (Or.inl h.1)) _
    · rw [← Linking.componentMk_scaleHom_indicator, scaleHom_adString, map_smul,
        show T.C.serreExp a b = (-T.C.cartan a b).toNat + 1 from (T.serre_equation hab).1]
      refine (congrArg (· • _) (?_ : _ = (0 : k))).trans (zero_smul k _)
      by_cases ha : component T.C a = component T.C i
      · have hb : component T.C b ≠ component T.C i := fun hb => h ⟨ha, hb⟩
        simp [linking, hb]
      · simp [linking, ha]⟩

/-- The map to the component on the class of a word. -/
theorem toComponent_proj (u : FreeAlgebra k ι) :
    T.toComponent lam hlam i ((T.positiveDatum i).proj u) =
      (T.linking lam hlam).componentMk (component T.C i) u :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ u

/-- The algebra of a component maps into its positive part. -/
def ofComponent : (T.linking lam hlam).ComponentAlgebra (component T.C i) →ₐ[k]
    SerreQuotient (T.positiveDatum i).q (T.positiveDatum i).C.serreExp :=
  Linking.componentLift ((T.positiveDatum i).proj.comp
      (scaleHom fun j => if component T.C j = component T.C i then 1 else 0))
    (fun u hu => by
      obtain ⟨a, b, hab, hc, rfl⟩ := hu
      rw [AlgHom.comp_apply, scaleHom_adString, map_smul]
      by_cases hb : component T.C b = component T.C i
      · have e : adString D.braiding a b (T.C.serreExp a b) =
            adString (T.positiveDatum i).q a b (T.C.serreExp a b) :=
          adString_congr (if_pos (Or.inl (hc.trans hb))).symm
            (if_pos (Or.inl (hc.trans hb))).symm _
        rw [e]
        exact (congrArg _ (serreMk_adString _ _ hab)).trans (smul_zero _)
      · simp [hb])
    fun j hj => by simp [show component T.C j ≠ component T.C i from hj]

/-- The map back kills the letters of the other components. -/
theorem ofComponent_mk (u : FreeAlgebra k ι) :
    T.ofComponent lam hlam i ((T.linking lam hlam).componentMk (component T.C i) u) =
      (T.positiveDatum i).proj
        (scaleHom (fun j => if component T.C j = component T.C i then 1 else 0) u) :=
  Linking.componentLift_mk _ _ _ u

/-- A monomial of the positive part in the algebra of the component. -/
theorem componentMk_monomial (α : Fin T.w.length → ℕ) :
    (T.linking lam hlam).componentMk (component T.C i) ((T.positiveDatum i).monomial α) =
        (T.linking lam hlam).componentMk (component T.C i) (T.rootMonomial α) ∧
      ((∃ r, component T.C (T.w.get r) ≠ component T.C i ∧ α r ≠ 0) →
        (T.linking lam hlam).componentMk (component T.C i) (T.rootMonomial α) = 0) := by
  by_cases hp : ∀ r, component T.C (T.w.get r) ≠ component T.C i → α r = 0
  · exact ⟨by rw [T.rootMonomial_eq hp], fun ⟨r, hr, hr'⟩ => absurd (hp r hr) hr'⟩
  obtain ⟨r, hr⟩ := not_forall.1 hp
  obtain ⟨hr, hr'⟩ := Classical.not_imp.1 hr
  obtain ⟨a, ha⟩ := Function.ne_iff.1 ((T.positiveDatum i).rootDegree_ne_zero r)
  have ha' : component T.C a ≠ component T.C i := fun e =>
    hr ((T.component_eq_of_rootDeg_ne_zero ha).symm.trans e)
  have hexp : 0 < ∑ s, α s * T.rootDeg s a :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hr') (Nat.pos_of_ne_zero ha))
      (Finset.single_le_sum (f := fun s => α s * T.rootDeg s a) (fun s _ => Nat.zero_le _)
        (Finset.mem_univ r))
  have h1 : (∏ b, (if component T.C b = component T.C i then (1 : k) else 0) ^
      ∑ s, α s * T.rootDeg s b) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (by rw [if_neg ha', zero_pow hexp.ne'])
  have h2 : (T.linking lam hlam).componentMk (component T.C i) (T.rootMonomial α) = 0 := by
    rw [← Linking.componentMk_scaleHom_indicator]
    change (T.linking lam hlam).componentMk _ (scaleHom
      (fun j => if component T.C j = component T.C i then 1 else 0) (T.rootMonomial α)) = 0
    rw [scaleHom_rootMonomial, h1, zero_smul, map_zero]
  refine ⟨?_, fun _ => h2⟩
  rw [h2, ← Linking.componentMk_scaleHom_indicator]
  change (T.linking lam hlam).componentMk _ (scaleHom
    (fun j => if component T.C j = component T.C i then 1 else 0)
      ((T.positiveDatum i).monomial α)) = 0
  rw [PositiveDatum.scaleHom_monomial]
  refine (map_smul _ _ _).trans ?_
  convert zero_smul k _
  exact h1

end

variable (T : CartanTypeDatum D.braiding) (lam : ι → ι → k)
  (hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1)

/-- The exponents of one component. -/
abbrev ExpOf (n : ℕ) := {α : Fin T.w.length → ℕ // ∀ r, component T.C (T.w.get r) ≠ n → α r = 0}

/-- The only exponent of an empty component is zero. -/
theorem expOf_eq_zero {n : ℕ} (h : ¬∃ i, component T.C i = n) (α : T.ExpOf n) : α.1 = 0 :=
  funext fun r => α.2 r fun e => h ⟨_, e⟩

/-- **The monomials of a component are a basis of its algebra.** -/
theorem isBasis_rootMonomial (n : ℕ) :
    LinearIndependent k
        (fun α : T.ExpOf n => (T.linking lam hlam).componentMk n (T.rootMonomial α)) ∧
      span k (Set.range
        fun α : T.ExpOf n => (T.linking lam hlam).componentMk n (T.rootMonomial α)) = ⊤ := by
  by_cases hn : ∃ i, component T.C i = n
  · obtain ⟨i, rfl⟩ := hn
    refine ⟨LinearIndependent.of_comp (T.ofComponent lam hlam i).toLinearMap ?_, ?_⟩
    · have h : (T.ofComponent lam hlam i).toLinearMap ∘ (fun α : T.ExpOf (component T.C i) =>
          (T.linking lam hlam).componentMk _ (T.rootMonomial α)) =
          (T.positiveDatum i).basis ∘ fun α : T.ExpOf (component T.C i) => α.1 := by
        funext α
        simp only [Function.comp_apply, AlgHom.toLinearMap_apply]
        refine (T.ofComponent_mk lam hlam i _).trans ?_
        rw [scaleHom_rootMonomial, Finset.prod_eq_one fun a _ => ?_, one_smul,
          T.rootMonomial_eq α.2, PositiveDatum.basis_apply]
        by_cases ha : component T.C a = component T.C i
        · rw [if_pos ha, one_pow]
        · rw [Finset.sum_eq_zero fun r _ => ?_, pow_zero]
          by_cases hd : T.rootDeg r a = 0
          · rw [hd, mul_zero]
          · rw [α.2 r fun e => ha ((T.component_eq_of_rootDeg_ne_zero hd).trans e), zero_mul]
      exact h ▸ (T.positiveDatum i).basis.linearIndependent.comp _ Subtype.val_injective
    · refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨u, rfl⟩ := (T.linking lam hlam).componentMk_surjective _ y
      rw [← T.toComponent_proj lam hlam i]
      refine (?_ : span k (Set.range (T.positiveDatum i).basis) ≤
        (span k (Set.range fun α : T.ExpOf (component T.C i) =>
          (T.linking lam hlam).componentMk _ (T.rootMonomial α))).comap
            (T.toComponent lam hlam i).toLinearMap)
        ((T.positiveDatum i).basis.mem_span _)
      rw [span_le]
      rintro _ ⟨α, rfl⟩
      obtain ⟨h1, h2⟩ := T.componentMk_monomial lam hlam i α
      rw [SetLike.mem_coe, mem_comap, AlgHom.toLinearMap_apply, PositiveDatum.basis_apply,
        toComponent_proj, h1]
      by_cases hp : ∀ r, component T.C (T.w.get r) ≠ component T.C i → α r = 0
      · exact subset_span ⟨⟨α, hp⟩, rfl⟩
      · obtain ⟨r, hr⟩ := not_forall.1 hp
        rw [h2 ⟨r, Classical.not_imp.1 hr⟩]
        exact zero_mem _
  · have : Subsingleton (T.ExpOf n) :=
      ⟨fun α β => Subtype.ext ((T.expOf_eq_zero hn α).trans (T.expOf_eq_zero hn β).symm)⟩
    have hone : T.rootMonomial 0 = 1 := by simp [rootMonomial]
    refine ⟨linearIndependent_subsingleton_index_iff _ |>.2 fun α h => ?_, ?_⟩
    · rw [T.expOf_eq_zero hn α, hone, map_one] at h
      have := congrArg ((T.linking lam hlam).componentAug n) h
      rw [map_one, map_zero] at this
      exact one_ne_zero this
    · refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨u, rfl⟩ := (T.linking lam hlam).componentMk_surjective _ y
      have h : (T.linking lam hlam).componentMk n =
          (Algebra.ofId k _).comp (algebraMapInv : FreeAlgebra k ι →ₐ[k] k) :=
        FreeAlgebra.hom_ext (funext fun j => by
          simp [Linking.componentMk_ι _ _ (show (T.linking lam hlam).comp j ≠ n from
            fun e => hn ⟨j, e⟩), algebraMapInv])
      rw [h, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, ← map_one
        ((T.linking lam hlam).componentMk n), ← hone]
      exact smul_mem _ _ (subset_span ⟨⟨0, fun _ _ => rfl⟩, by rw [← h]⟩)

/-- **The bases of the components.** -/
def componentBases : (T.linking lam hlam).ComponentBases (Fin T.w.length) where
  part r := component T.C (T.w.get r)
  deg := T.rootDeg
  comp_eq r a h := T.component_eq_of_rootDeg_ne_zero h
  deg_ne_zero r := (T.positiveDatum (T.w.get r)).rootDegree_ne_zero r
  mono := T.rootMonomial
  mono_zero := by simp [rootMonomial]
  scale_mono c α := T.scaleHom_rootMonomial c α
  linearIndependent n := (T.isBasis_rootMonomial lam hlam n).1
  span_eq_top n := (T.isBasis_rootMonomial lam hlam n).2

open scoped Classical in
/-- The order on the exponents of a component. -/
def componentOrder (n : ℕ) :
    (Fin T.w.length → ℕ) →+ ℤ ×ₗ Lex (Fin T.w.length → ℤ) :=
  if h : ∃ i, component T.C i = n then (T.positiveDatum h.choose).order else 0

/-- The leading term of a product in a component. -/
theorem componentMk_rootMonomial_mul {i : ι} {n : ℕ} (hi : component T.C i = n)
    (α β : T.ExpOf n) : ∃ c : k, c ≠ 0 ∧
      (T.linking lam hlam).componentMk n (T.rootMonomial α * T.rootMonomial β) -
          c • (T.linking lam hlam).componentMk n (T.rootMonomial (α.1 + β.1)) ∈
        span k ((fun γ : T.ExpOf n => (T.linking lam hlam).componentMk n (T.rootMonomial γ)) ''
          {γ | (T.positiveDatum i).order γ < (T.positiveDatum i).order (α.1 + β.1)}) := by
  subst hi
  obtain ⟨c, hc, hmem⟩ := (T.positiveDatum i).monomial_mul_sub_mem α.1 β.1
  refine ⟨c, hc, ?_⟩
  have hsum : ∀ r, component T.C (T.w.get r) ≠ component T.C i → (α.1 + β.1) r = 0 :=
    fun r hr => by rw [Pi.add_apply, α.2 r hr, β.2 r hr]
  rw [T.rootMonomial_eq α.2, T.rootMonomial_eq β.2, T.rootMonomial_eq hsum,
    ← T.toComponent_proj lam hlam i, ← T.toComponent_proj lam hlam i, ← map_smul, ← map_sub,
    ← PositiveDatum.basis_apply]
  refine (?_ : span k ((T.positiveDatum i).basis ''
      {f | (T.positiveDatum i).order f < (T.positiveDatum i).order (α.1 + β.1)}) ≤
    (span k _).comap (T.toComponent lam hlam i).toLinearMap) hmem
  rw [span_le]
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨h1, h2⟩ := T.componentMk_monomial lam hlam i f
  rw [SetLike.mem_coe, mem_comap, AlgHom.toLinearMap_apply, PositiveDatum.basis_apply,
    toComponent_proj, h1]
  by_cases hp : ∀ r, component T.C (T.w.get r) ≠ component T.C i → f r = 0
  · exact subset_span ⟨⟨f, hp⟩, hf, rfl⟩
  · obtain ⟨r, hr⟩ := not_forall.1 hp
    rw [h2 ⟨r, Classical.not_imp.1 hr⟩]
    exact zero_mem _

/-- **The leading bases of the components.** -/
def leadingBases : (T.linking lam hlam).LeadingBases (Fin T.w.length)
    (fun _ => ℤ ×ₗ Lex (Fin T.w.length → ℤ)) where
  toComponentBases := T.componentBases lam hlam
  ord := T.componentOrder
  ord_injective n α β h := by
    by_cases hn : ∃ i, component T.C i = n
    · rw [componentOrder, dif_pos hn] at h
      exact Subtype.ext ((T.positiveDatum hn.choose).order_injective h)
    · exact Subtype.ext ((T.expOf_eq_zero hn α).trans (T.expOf_eq_zero hn β).symm)
  mono_mul n α β := by
    by_cases hn : ∃ i, component T.C i = n
    · obtain ⟨c, hc, h⟩ := T.componentMk_rootMonomial_mul lam hlam hn.choose_spec α β
      refine ⟨c, hc, ?_⟩
      rw [componentOrder, dif_pos hn]
      exact h
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [T.expOf_eq_zero hn α, T.expOf_eq_zero hn β, add_zero]
      simp [componentBases, rootMonomial]

/-- **The powers are normal in the algebra of their component.** -/
theorem componentMk_rootPower_mul (r : Fin T.w.length) (u : FreeAlgebra k ι) :
    (T.linking lam hlam).componentMk (component T.C (T.w.get r)) (T.rootPower r * u) =
      (T.linking lam hlam).componentMk (component T.C (T.w.get r))
        (scaleHom (T.powerScale r) u * T.rootPower r) := by
  set i := T.w.get r
  have h := congrArg (T.toComponent lam hlam i) ((T.positiveDatum i).z_mul r u)
  rw [toComponent_proj, toComponent_proj, ← T.rootPower_eq_z] at h
  rw [h, map_mul _ (scaleHom _ u), map_mul _ (scaleHom _ u)]
  congr 1
  refine (T.linking lam hlam).componentMk_scaleHom_congr (fun j hj => ?_) u
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [T.positiveDatum_l]
  exact congrArg (fun t => t ^ _) (if_pos (Or.inr hj))

/-- **The left derivations kill the powers.** -/
theorem componentMk_leftD_rootPower (r : Fin T.w.length) (l : ι) :
    (T.linking lam hlam).componentMk (component T.C (T.w.get r))
      (leftD D.braiding l (T.rootPower r)) = 0 := by
  set i := T.w.get r with hi
  by_cases hl : component T.C l = component T.C i
  · have h := congrArg (T.toComponent lam hlam i) ((T.positiveDatum i).leftD_z r l)
    rw [toComponent_proj, map_zero, ← T.rootPower_eq_z] at h
    rwa [leftD_congr (q' := (T.positiveDatum i).q) fun j => (if_pos (Or.inr hl)).symm]
  · have h := leftD_scaleHom D.braiding l
      (fun j => if component T.C j = component T.C i then 1 else 0) (T.rootPower r)
    rw [scaleHom_rootPower, if_neg hl, zero_smul, Finset.prod_eq_one fun a _ => ?_, one_smul] at h
    · rw [h, map_zero]
    · by_cases ha : component T.C a = component T.C i
      · rw [if_pos ha, one_pow]
      · rw [show T.rootDeg r a = 0 from of_not_not fun hd =>
          ha (T.component_eq_of_rootDeg_ne_zero hd), mul_zero, pow_zero]

/-- **The right derivations kill the powers.** -/
theorem componentMk_rightD_rootPower (r : Fin T.w.length) (l : ι) :
    (T.linking lam hlam).componentMk (component T.C (T.w.get r))
      (rightD D.braiding l (T.rootPower r)) = 0 := by
  set i := T.w.get r with hi
  by_cases hl : component T.C l = component T.C i
  · have h := congrArg (T.toComponent lam hlam i) ((T.positiveDatum i).rightD_z r l)
    rw [toComponent_proj, map_zero, ← T.rootPower_eq_z] at h
    rwa [rightD_congr (q' := (T.positiveDatum i).q) fun j => (if_pos (Or.inl hl)).symm]
  · have h := rightD_scaleHom D.braiding l
      (fun j => if component T.C j = component T.C i then 1 else 0) (T.rootPower r)
    rw [scaleHom_rootPower, if_neg hl, zero_smul, Finset.prod_eq_one fun a _ => ?_, one_smul] at h
    · rw [h, map_zero]
    · by_cases ha : component T.C a = component T.C i
      · rw [if_pos ha, one_pow]
      · rw [show T.rootDeg r a = 0 from of_not_not fun hd =>
          ha (T.component_eq_of_rootDeg_ne_zero hd), mul_zero, pow_zero]

end CartanTypeDatum

end GarsideBaxter.FiniteGeneration.Pointed
