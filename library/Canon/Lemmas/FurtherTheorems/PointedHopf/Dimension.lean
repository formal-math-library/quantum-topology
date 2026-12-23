import Canon.Lemmas.FurtherTheorems.PointedHopf.MonomialBasis
import Canon.Lemmas.FurtherTheorems.PointedHopf.Quotient

/-!
# The dimension of `u(D, λ, μ)`

The monomials in the root vectors with exponents below the orders `N_β`, times the elements of the
group, are a basis of `u(D, λ, μ)`.  So its dimension is the order of the group times the product
of the `N_β`.

## Main statements

* `FurtherTheorems.PointedHopf.PointedHopfAlgebra.exists_basis`: the basis.
* `FurtherTheorems.PointedHopf.PointedHopfAlgebra.finrank_eq`: the dimension.
-/

noncomputable section

open FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

namespace PowerFamily

variable {k U Γ ι : Type*} [Field k] [Ring U] [HopfAlgebra k U] [CommGroup Γ] {m : ℕ}
  (F : PowerFamily k U Γ m) {X : ι → U} {b : Module.Basis (ι × (Fin m → ℕ) × Γ) k U}
  (hb : ∀ p, b p = X p.1 * skewMonomial F.K F.z p.2) {φ : F.subalgebra →ₐ[k] MonoidAlgebra k Γ}
  (hφ : ∀ a, φ (F.subK a) = MonoidAlgebra.of k Γ a)

/-- The elements of the subalgebra are combinations of monomials. -/
theorem mem_span_skewMonomial (ζ : F.subalgebra) :
    ζ ∈ Submodule.span k (Set.range (skewMonomial F.subK F.subz)) := by
  have h := F.isSkewCommuting.adjoin_le_span ζ.2
  have e : skewMonomial F.K F.z = F.subalgebra.val.toLinearMap ∘ skewMonomial F.subK F.subz :=
    funext fun p => (F.coe_skewMonomial p).symm
  rw [e, Set.range_comp, ← Submodule.map_span] at h
  obtain ⟨ζ', h, e⟩ := h
  rwa [← Subtype.ext e]

include hb in
/-- A map from the subalgebra to the group algebra extends to the algebra, as a map of right
modules. -/
theorem exists_linearMap (φ : F.subalgebra →ₐ[k] MonoidAlgebra k Γ) :
    ∃ Φ : U →ₗ[k] ι →₀ MonoidAlgebra k Γ,
      ∀ i (ζ : F.subalgebra), Φ (X i * ζ) = Finsupp.single i (φ ζ) := by
  refine ⟨b.constr k fun p => Finsupp.single p.1 (φ (skewMonomial F.subK F.subz p.2)),
    fun i ζ => ?_⟩
  induction F.mem_span_skewMonomial ζ using Submodule.span_induction with
  | mem ζ h =>
    obtain ⟨p, rfl⟩ := h
    rw [F.coe_skewMonomial]
    exact (congrArg _ (hb (i, p)).symm).trans (b.constr_basis k _ (i, p))
  | zero => simp
  | add ζ ζ' _ _ h h' =>
    rw [map_add, Finsupp.single_add, ← h, ← h', ← map_add, ← mul_add]
    rfl
  | smul c ζ _ h =>
    rw [map_smul, ← Finsupp.smul_single, ← h, ← map_smul, ← mul_smul_comm]
    rfl

include hφ in
/-- The map to the group algebra is the identity on it. -/
theorem exists_coe_eq_groupHom (v : MonoidAlgebra k Γ) :
    ∃ ζ : F.subalgebra, (ζ : U) = F.groupHom v ∧ φ ζ = v := by
  have h1 : F.subalgebra.val.comp (MonoidAlgebra.lift k F.subalgebra Γ F.subK) =
      (F.groupHom : MonoidAlgebra k Γ →ₐ[k] U) :=
    MonoidAlgebra.algHom_ext (fun a => by simpa [subK] using (F.groupHom_of a).symm)
      (Subsingleton.elim _ _)
  have h2 : φ.comp (MonoidAlgebra.lift k F.subalgebra Γ F.subK) = AlgHom.id k _ :=
    MonoidAlgebra.algHom_ext (fun a => by simpa using hφ a) (Subsingleton.elim _ _)
  exact ⟨_, DFunLike.congr_fun h1 v, DFunLike.congr_fun h2 v⟩

include hb hφ in
/-- **The basis of the quotient** in which the elements take their values in the group algebra. -/
theorem exists_basis {H : Type*} [Ring H] [Algebra k H] {π : U →ₐ[k] H}
    (hπ : Function.Surjective π) (hker : ∀ y, π y = 0 ↔
      y ∈ Ideal.span (Set.range fun r => F.z r - F.groupHom (φ (F.subz r)))) :
    ∃ b' : Module.Basis (ι × Γ) k H, ∀ p, b' p = π (X p.1 * F.K p.2) := by
  obtain ⟨Φ, hΦ⟩ := F.exists_linearMap hb φ
  have h0 : ∀ y ∈ Ideal.span (Set.range fun r => F.z r - F.groupHom (φ (F.subz r))),
      ∀ u, Φ (u * y) = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, rfl⟩ := hy
      obtain ⟨v, hv, hφv⟩ := F.exists_coe_eq_groupHom hφ (φ (F.subz r))
      intro u
      induction b.mem_span u using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨p, rfl⟩ := hu
        have h := hΦ p.1 (skewMonomial F.subK F.subz p.2 * (F.subz r - v))
        rw [map_mul φ, map_sub φ, hφv, sub_self, mul_zero, Finsupp.single_zero] at h
        rw [hb, ← F.coe_skewMonomial, mul_assoc]
        simp only [← hv]
        exact h
      | zero => simp
      | add u u' _ _ h h' => rw [add_mul, map_add, h, h', add_zero]
      | smul c u _ h => rw [smul_mul_assoc, map_smul, h, smul_zero]
    | zero => simp
    | add y y' _ _ h h' => exact fun u => by rw [mul_add, map_add, h, h', add_zero]
    | smul c y _ h => exact fun u => by rw [smul_eq_mul, ← mul_assoc, h]
  have hli : LinearIndependent k fun p : ι × Γ => π (X p.1 * F.K p.2) := by
    have h1 := ((Finsupp.basis fun _ : ι => MonoidAlgebra.basis Γ k).linearIndependent).comp
      (fun p : ι × Γ => (⟨p.1, p.2⟩ : (_ : ι) × Γ)) fun p q h => by
        obtain ⟨h, h'⟩ := Sigma.mk.inj h
        exact Prod.ext h (eq_of_heq h')
    refine linearIndependent_iff.2 fun l hl => linearIndependent_iff.1 h1 l ?_
    have h2 := h0 _ ((hker (Finsupp.linearCombination k (fun p : ι × Γ => X p.1 * F.K p.2) l)).1
      (by rw [← hl, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        map_finsuppSum]; simp only [map_smul])) 1
    rw [one_mul, Finsupp.linearCombination_apply, map_finsuppSum] at h2
    rw [Finsupp.linearCombination_apply, ← h2]
    refine Finsupp.sum_congr fun p _ => ?_
    rw [map_smul]
    refine congrArg (l p • ·) ?_
    have h3 := hΦ p.1 (F.subK p.2)
    rw [hφ] at h3
    refine Eq.trans ?_ h3.symm
    simp
  have hval : π.comp F.subalgebra.val = (π.comp (F.groupHom : MonoidAlgebra k Γ →ₐ[k] U)).comp φ :=
    F.algHom_ext (fun a => congrArg π ((F.groupHom_of a).symm.trans
      (congrArg F.groupHom (hφ a).symm))) fun r => sub_eq_zero.1 ((map_sub π _ _).symm.trans
        ((hker _).2 (Ideal.subset_span ⟨r, rfl⟩)))
  have hspan : ∀ i v, π (X i * F.groupHom v) ∈
      Submodule.span k (Set.range fun p : ι × Γ => π (X p.1 * F.K p.2)) := fun i v => by
    induction (MonoidAlgebra.basis Γ k).mem_span v using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, rfl⟩ := hv
      refine Submodule.subset_span ⟨(i, a), ?_⟩
      simp only [← F.groupHom_of, MonoidAlgebra.basis_apply, MonoidAlgebra.of_apply]
    | zero => simp
    | add v v' _ _ h h' => simpa only [map_add, mul_add] using add_mem h h'
    | smul c v _ h => simpa only [map_smul, mul_smul_comm] using Submodule.smul_mem _ c h
  refine ⟨Module.Basis.mk hli fun y _ => ?_, fun p => Module.Basis.mk_apply hli _ p⟩
  obtain ⟨u, rfl⟩ := hπ y
  clear * - hspan hval hb
  induction b.mem_span u using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p, rfl⟩ := hu
    have h := DFunLike.congr_fun hval (skewMonomial F.subK F.subz p.2)
    have e : π (b p) = π (X p.1 * F.groupHom (φ (skewMonomial F.subK F.subz p.2))) := by
      rw [hb, ← F.coe_skewMonomial, map_mul, map_mul]
      exact congrArg _ h
    rw [e]
    exact hspan _ _
  | zero => simp
  | add u u' _ _ h h' => simpa only [map_add] using add_mem h h'
  | smul c u _ h => simpa only [map_smul] using Submodule.smul_mem _ c h

include hφ in
/-- An element with a value other than zero commutes with the group. -/
theorem χ_eq_one {r : Fin m} (h : φ (F.subz r) ≠ 0) : F.χ r = 1 := by
  refine MonoidHom.ext fun a => Units.ext (of_not_not fun hne => h ?_)
  have h1 : F.subK a * F.subz r = (F.χ r a : k) • (F.subz r * F.subK a) :=
    Subtype.ext (F.isSkewCommuting.group_mul a r)
  have h2 := congrArg φ h1
  rw [map_smul, map_mul, map_mul, hφ, mul_comm, ← sub_eq_zero, ← one_smul k (_ * _), smul_smul,
    mul_one, ← sub_smul] at h2
  have h3 := congrArg (· * MonoidAlgebra.of k Γ a⁻¹)
    ((smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hne)))
  simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, zero_mul] at h3
  exact h3

end PowerFamily

namespace PointedHopfAlgebra

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] [IsAlgClosed k] [CharZero k]
  {D : FiniteCartanDatum θ Γ k} [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  (lam : D.LinkingParameters) {w : List (Fin θ)} (hw : D.IsLongestWord w)

/-- Combinations of group elements on which all characters are one are central. -/
theorem commute_groupHom {v : MonoidAlgebra k Γ} (hv : v ∈ centralAlgebra D.toDatum)
    (y : LinkedHopfAlgebra lam) : (rootPowerFamily h3 lam hw).groupHom v * y =
      y * (rootPowerFamily h3 lam hw).groupHom v := by
  have hK : ∀ a ∈ centralPart D.toDatum, LinkedHopfAlgebra.group lam a * y =
      y * LinkedHopfAlgebra.group lam a := fun a ha => by
    induction y using LinkedHopfAlgebra.induction_on with
    | scalar r => exact (Algebra.commutes r _).symm
    | x i =>
      rw [(LinkedHopfAlgebra.isRealisation (D.isCartanType h3) hw lam).K_mul]
      exact (congrArg (· • _) (congrArg Units.val (mem_centralPart_iff.1 ha i))).trans
        (one_smul k _)
    | group g => rw [← map_mul, ← map_mul, mul_comm]
    | add y y' h h' => rw [mul_add, add_mul, h, h']
    | mul y y' h h' => rw [← mul_assoc, h, mul_assoc, h', mul_assoc]
  have e : (rootPowerFamily h3 lam hw).groupHom v =
      v.coeff.sum fun a c => c • LinkedHopfAlgebra.group lam a := MonoidAlgebra.lift_apply ..
  rw [e, Finsupp.sum_mul, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun a ha => by rw [smul_mul_assoc, mul_smul_comm, hK a (hv a ha)]

/-- The relations between the powers of the root vectors and their values generate a two-sided
ideal as a left ideal. -/
theorem isTwoSided_span {u : Fin w.length → MonoidAlgebra k Γ}
    (hu : ∀ r, u r ∈ centralAlgebra D.toDatum)
    (hu' : ∀ r, u r ≠ 0 → D.characterAt (D.wordRoot w r) ^ D.rootOrder w r = 1) :
    (Ideal.span (Set.range fun r => (rootPowerFamily h3 lam hw).z r -
      (rootPowerFamily h3 lam hw).groupHom (u r))).IsTwoSided := by
  set J := Ideal.span (Set.range fun r => (rootPowerFamily h3 lam hw).z r -
    (rootPowerFamily h3 lam hw).groupHom (u r)) with hJ
  have hgen : ∀ {y : LinkedHopfAlgebra lam}, (∀ r, ∃ c : k, (u r = 0 ∨ c = 1) ∧
      rootPower h3 lam hw r * y = c • (y * rootPower h3 lam hw r)) → ∀ j ∈ J, j * y ∈ J := by
    intro y hy j hj
    induction hj using Submodule.span_induction with
    | mem j hj =>
      obtain ⟨r, rfl⟩ := hj
      obtain ⟨c, hc, h⟩ := hy r
      have e : ((rootPowerFamily h3 lam hw).z r - (rootPowerFamily h3 lam hw).groupHom (u r)) * y =
          (c • y) *
            ((rootPowerFamily h3 lam hw).z r - (rootPowerFamily h3 lam hw).groupHom (u r)) := by
        rw [sub_mul, mul_sub, commute_groupHom h3 lam hw (hu r)]
        refine congrArg₂ _ (h.trans (smul_mul_assoc _ _ _).symm) ?_
        rcases hc with hc | rfl
        · rw [hc, map_zero, mul_zero, mul_zero]
        · rw [one_smul]
      exact (congrArg (· ∈ J) e).mpr (J.mul_mem_left _ (Ideal.subset_span ⟨r, rfl⟩))
    | zero => rw [zero_mul]; exact zero_mem J
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul a b _ hb => rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left a hb
  refine ⟨fun {j} y hj => ?_⟩
  induction y using LinkedHopfAlgebra.induction_on generalizing j with
  | scalar r => rw [← Algebra.commutes]; exact J.mul_mem_left _ hj
  | x i =>
    refine hgen (fun r => ⟨D.χ i (D.powerGroup w r), ?_, ?_⟩) j hj
    · exact or_iff_not_imp_left.2 fun h => congrArg Units.val
        (mem_centralPart_iff.1 (powerGroup_mem_centralPart (hu' r h)) i)
    · have h := rootPower_mul_lift h3 lam hw r (FreeAlgebra.ι k i)
      rwa [scaleHom_ι, map_smul, lift_ι_apply, smul_mul_assoc] at h
  | group g =>
    refine hgen (fun r => ⟨(((D.characterAt (D.wordRoot w r) ^ D.rootOrder w r) g)⁻¹ : kˣ), ?_,
      ?_⟩) j hj
    · exact or_iff_not_imp_left.2 fun h => by rw [hu' r h]; simp
    · rw [(isSkewCommuting_rootPower h3 lam hw).group_mul, smul_smul, Units.inv_mul, one_smul]
  | add y y' h h' => rw [mul_add]; exact add_mem (h hj) (h' hj)
  | mul y y' h h' => rw [← mul_assoc]; exact h' (h hj)

variable {hw} (μ : D.RootParameters hw)

/-- **The basis of `u(D, λ, μ)`.**  In a suitable order of the positive roots the ordered monomials
in the root vectors with exponents below the orders `N_β`, times the elements of the group, are a
basis. -/
theorem exists_basis : ∃ L : List (Fin w.length), L.Nodup ∧ (∀ r, r ∈ L) ∧
    ∃ b : Module.Basis (((r : Fin w.length) → Fin (D.rootOrder w r)) × Γ) k
      (PointedHopfAlgebra h3 lam μ), ∀ p, b p =
        (L.map fun r => mk h3 lam μ (rootVector h3 lam hw r) ^ (p.1 r : ℕ)).prod *
          group h3 lam μ p.2 := by
  obtain ⟨L, hL, hmem, b, hb⟩ := exists_splitBasis h3 lam hw
  have hμ : ∀ r, μ.scalar r ≠ 0 → (rootPowerFamily h3 lam hw).χ r = 1 := fun r h =>
    (μ.of_ne_zero r h).2
  have hu := (existsUnique_isRootValue h3 lam hw fun r h => (μ.of_ne_zero r h).2).choose_spec
  obtain ⟨φ, hφK, hφz⟩ := (rootPowerFamily h3 lam hw).exists_bialgHom hμ
  have hφu : ∀ r, φ ((rootPowerFamily h3 lam hw).subz r) = rootValue h3 lam μ r :=
    congrFun (hu.2 _ ((isRootValue_iff h3 lam hw).2 hφz))
  have hJ := isTwoSided_span h3 lam hw (u := rootValue h3 lam μ)
    (fun r => hu.1.mem_centralAlgebra (fun r h => (μ.of_ne_zero r h).2) r)
    fun r h => (rootPowerFamily h3 lam hw).χ_eq_one (φ := φ) hφK (r := r)
      (by rw [← hφu] at h; exact h)
  have hker : ∀ y, mk h3 lam μ y = 0 ↔ y ∈ Ideal.span (Set.range fun r =>
      (rootPowerFamily h3 lam hw).z r -
        (rootPowerFamily h3 lam hw).groupHom (rootValue h3 lam μ r)) := by
    intro y
    refine Ideal.Quotient.eq_zero_iff_mem.trans ⟨fun hy => ?_, fun hy => ?_⟩
    · refine Ideal.mem_toTwoSided.1 (TwoSidedIdeal.span_le.2 ?_ (TwoSidedIdeal.mem_asIdeal.1 hy))
      rintro _ ⟨r, rfl⟩
      exact Ideal.mem_toTwoSided.2 (Ideal.subset_span ⟨r, rfl⟩)
    · refine Ideal.span_le.2 ?_ hy
      rintro _ ⟨r, rfl⟩
      exact TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨r, rfl⟩)
  simp only [← hφu] at hker
  obtain ⟨b', hb'⟩ := (rootPowerFamily h3 lam hw).exists_basis (X := fun a :
      (r : Fin w.length) → Fin (D.rootOrder w r) => (L.map fun r => rootVector h3 lam hw r ^
        (a r : ℕ)).prod) (b := b) hb (φ := φ) hφK
    (π := (mk h3 lam μ : LinkedHopfAlgebra lam →ₐ[k] PointedHopfAlgebra h3 lam μ))
    Ideal.Quotient.mk_surjective hker
  refine ⟨L, hL, hmem, b', fun p => (hb' p).trans ?_⟩
  rw [map_mul, map_list_prod, List.map_map]
  refine congrArg₂ (· * ·) (congrArg (fun y => (L.map y).prod) (funext fun r => ?_)) rfl
  exact map_pow (mk h3 lam μ) _ _

/-- **The dimension of `u(D, λ, μ)`** is the order of the group times the product of the orders
`N_β` for the positive roots. -/
theorem finrank_eq : Module.finrank k (PointedHopfAlgebra h3 lam μ) =
    Nat.card Γ * ∏ r, D.rootOrder w r := by
  obtain ⟨-, -, -, b, -⟩ := exists_basis h3 lam μ
  rw [Module.finrank_eq_nat_card_basis b, Nat.card_prod, Nat.card_pi, mul_comm]
  simp

end PointedHopfAlgebra

end FurtherTheorems.PointedHopf
