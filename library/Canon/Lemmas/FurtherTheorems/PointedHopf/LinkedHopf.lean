import Canon.Lemmas.FurtherTheorems.PointedHopf.LongestWord
import Canon.FurtherTheorems.PointedHopf.Linked

/-!
# The Hopf algebras `U(D, λ)` as realisations of linkings

The relations of `U(D, λ)` link the generators in the order of their indices.  After sorting the
components of the Dynkin diagram they are those of the linking with the same scalars, up to the
braiding.  So `U(D, λ)` is the universal realisation of this linking.

## Main statements

* `FurtherTheorems.PointedHopf.LinkedHopfAlgebra.isRealisation`: the realisation.
* `FurtherTheorems.PointedHopf.LinkedHopfAlgebra.toHom_bijective`: it is universal.
-/

noncomputable section

open GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] {D : FiniteCartanDatum θ Γ k}

/-- A linking relation with the factors exchanged. -/
theorem sub_smul_eq_of_mul_eq_one {M : Type*} [AddCommGroup M] [Module k M] {a b c : M} {q q' s : k}
    (hq : q * q' = 1) (e : a - q • b = s • c) : b - q' • a = (-(q' * s)) • c := by
  rw [neg_smul, mul_smul, ← e, smul_sub, smul_smul, mul_comm q', hq, one_smul, neg_sub]

/-- Elements that commute up to a scalar, as a conjugation. -/
theorem conj_eq_smul {A : Type*} [Ring A] [Algebra k A] (K : Γ →* A) {g : Γ} {y : A} {c : k}
    (h : K g * y = c • (y * K g)) : K g * y * K g⁻¹ = c • y := by
  rw [h, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

namespace FiniteCartanDatum

/-- The group elements and the characters of a datum of finite Cartan type. -/
def toDatum (D : FiniteCartanDatum θ Γ k) : Datum k Γ (Fin θ) := ⟨D.g, D.χ⟩

/-- A braided commutator of generators. -/
theorem ad_eq {A : Type*} [Ring A] [Algebra k A] {K : Γ →* A} {y : Fin θ → A}
    (action : ∀ g i, K g * y i = (D.χ i g : k) • (y i * K g)) (i j : Fin θ) :
    D.ad y K i (y j) = y i * y j - D.toDatum.braiding i j • (y j * y i) := by
  rw [ad, conj_eq_smul K (action _ _), smul_mul_assoc]
  rfl

/-- The scalars of the linking relations for the sorted components. -/
def LinkingParameters.sorted (lam : D.LinkingParameters) (i j : Fin θ) : k :=
  if i < j then lam.scalar i j else -(D.toDatum.braiding i j * lam.scalar j i)

/-- Linked generators have inverse characters. -/
theorem LinkingParameters.sorted_linked (lam : D.LinkingParameters) (i j : Fin θ)
    (h : lam.sorted i j ≠ 0) : D.χ i * D.χ j = 1 := by
  by_cases hij : i < j
  · exact (lam.of_ne_zero i j (by rwa [sorted, if_pos hij] at h)).2.2.2
  · rw [sorted, if_neg hij, neg_ne_zero] at h
    exact MonoidHom.ext fun a => (mul_comm _ _).trans
      (DFunLike.congr_fun (lam.of_ne_zero j i (right_ne_zero_of_mul h)).2.2.2 a)

end FiniteCartanDatum

variable [IsAlgClosed k] [CharZero k] (h : IsCartanType D.toCartanDatum fun i => D.χ i (D.g i))
  {w : List (Fin θ)} (hw : D.IsLongestWord w) (lam : D.LinkingParameters)

/-- The positive components of a datum of finite Cartan type. -/
abbrev componentsOf : PositiveComponents D.toDatum :=
  PositiveComponents.ofWord (D := D.toDatum) h D.cartan_condition hw

/-- The linking of `U(D, λ)`. -/
abbrev linkingOf : Linking D.toDatum :=
  (componentsOf h hw).linking lam.sorted lam.sorted_linked

/-- **The relations of `U(D, λ)` are those of the linking.** -/
theorem isRealisation_linkingOf_iff {A : Type*} [Ring A] [Algebra k A] {K : Γ →* A}
    {y : Fin θ → A} : (linkingOf h hw lam).IsRealisation (componentsOf h hw).bound K y ↔
      (∀ g i, K g * y i = (D.χ i g : k) • (y i * K g)) ∧
      (∀ i j, i ≠ j → D.component i = D.component j → (D.ad y K i)^[D.serreExp i j] (y j) = 0) ∧
      ∀ i j, i < j → D.component i ≠ D.component j →
        D.ad y K i (y j) = lam.scalar i j • (1 - K (D.g i * D.g j)) := by
  have hq : ∀ i j, D.component i ≠ D.component j →
      D.toDatum.braiding i j * D.toDatum.braiding j i = 1 := fun i j hij =>
    congrArg Units.val (FiniteCartanDatum.mul_eq_one hij)
  have hn := (componentsOf h hw).comp_lt_bound
  have hne : ∀ i j, component D.toCartanDatum i ≠ component D.toCartanDatum j ↔
      D.component i ≠ D.component j := fun i j => component_eq_component_iff.not
  constructor
  · intro H
    refine ⟨H.K_mul, fun i j hij hc => ?_, fun i j hij hc => ?_⟩
    · refine (iterate_eq_lift (D := D.toDatum) H.K_mul i j _).trans (H.rel _ ?_)
      exact ⟨component D.toCartanDatum j, ⟨i, component_eq_component_iff.2 hc⟩, ⟨j, rfl⟩,
        fun e => hij (congrArg Subtype.val e), rfl⟩
    · rw [D.ad_eq H.K_mul]
      obtain hlt | hlt := lt_or_gt_of_ne ((hne i j).2 hc)
      · rw [H.link i j hlt (hn j)]
        exact congrArg (· • _) (if_pos hij)
      · have e := sub_smul_eq_of_mul_eq_one (hq j i hc.symm) (H.link j i hlt (hn i))
        rw [e, mul_comm (D.toDatum.g j)]
        refine congrArg (· • _) ?_
        change -(_ * if j < i then _ else _) = _
        rw [if_neg hij.not_gt, mul_neg, neg_neg, ← mul_assoc, hq i j hc, one_mul]
  · rintro ⟨action, serre, link⟩
    refine ⟨action, ?_, fun i j hij _ => ?_, fun i hi => absurd (hn i) hi.not_gt⟩
    · rintro _ ⟨n, a, b, hab, rfl⟩
      refine (iterate_eq_lift (D := D.toDatum) action _ _ _).symm.trans (serre a b
        (Subtype.coe_injective.ne hab) (component_eq_component_iff.1 (a.2.trans b.2.symm)))
    · have hc := (hne i j).1 hij.ne
      obtain hlt | hlt := lt_or_gt_of_ne fun e : i = j => hc (congrArg _ e)
      · rw [← D.ad_eq action, link i j hlt hc]
        exact congrArg (· • _) (if_pos hlt).symm
      · have e := link j i hlt hc.symm
        rw [D.ad_eq action] at e
        rw [sub_smul_eq_of_mul_eq_one (hq j i hc.symm) e, mul_comm (D.g j)]
        exact congrArg (· • _) (if_neg hlt.not_gt).symm

namespace LinkedHopfAlgebra

/-- **The algebra `U(D, λ)` is a realisation of its linking.** -/
theorem isRealisation :
    (linkingOf h hw lam).IsRealisation (componentsOf h hw).bound (group lam) (x lam) :=
  (isRealisation_linkingOf_iff h hw lam).2
    ⟨group_mul_of_action group_mul_x_mul_group, fun _ _ => iterate_ad_eq_zero, fun _ _ => ad_x⟩

/-- **It is the universal realisation.** -/
theorem toHom_bijective : Function.Bijective (isRealisation h hw lam).toHom := by
  obtain ⟨action, serre, link⟩ := (isRealisation_linkingOf_iff h hw lam).1
    ((linkingOf h hw lam).isRealisation _)
  let f := lift _ _ (fun g i => conj_eq_smul _ (action g i)) serre link
  refine Function.bijective_iff_has_inverse.2 ⟨f, fun a => ?_, fun a => ?_⟩
  · induction a using Linking.induction_on with
    | halg r => simp only [AlgHom.commutes]
    | hgroup μ => rw [Linking.IsRealisation.toHom_group, lift_group]
    | hgen i => rw [Linking.IsRealisation.toHom_gen, lift_x]
    | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  · induction a using induction_on with
    | scalar r => simp only [AlgHom.commutes]
    | x i => rw [lift_x, Linking.IsRealisation.toHom_gen]
    | group g => rw [lift_group, Linking.IsRealisation.toHom_group]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

end LinkedHopfAlgebra

end FurtherTheorems.PointedHopf
