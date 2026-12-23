/-
Linkings of data of finite Cartan type against families of linking parameters.
-/
import Canon.Lemmas.Links3.Proofs.Hopf.CartanTypeDatum
import Canon.Published3.Hopf.LinkingParameters

/-!
# Linking parameters

The proofs on pointed Hopf algebras number the components of the Dynkin diagram and take a scalar
for each ordered pair of vertices.  A relation between two generators determines the relation with
the generators exchanged, so one scalar for each pair `i < j` is enough, and these scalars are a
family `Published3.CartanTypeDatum.LinkingParameters`.

## Main results

* `Published3.Links.LinkingParameters.isRealisation_linking_iff`: the linking relations of a family
  of linking parameters.
* `Published3.Links.LinkingParameters.exists_isRealisation_iff`: all linkings of the proofs come
  from families of linking parameters.
-/

noncomputable section

namespace Published3.Links.LinkingParameters

open GarsideBaxter.FiniteGeneration Published3.Links.CartanTypeDatum

variable {k Γ I : Type*} [Field k] [CommGroup Γ] [Fintype I] [LinearOrder I]
  {D : Pointed.Datum k Γ I} (T : Pointed.CartanTypeDatum D.braiding)

/-- The linking of the proofs with given linking parameters. -/
def linking (P : (ofPointed T).LinkingParameters) : Pointed.Linking D :=
  T.linking (fun i j => P.scalar i j - D.braiding i j * P.scalar j i) fun i j h => by
    by_contra hχ
    exact h (by
      rw [P.eq_zero_of_χ_mul_ne_one i j hχ, P.eq_zero_of_χ_mul_ne_one j i (mul_comm (D.χ i) _ ▸ hχ),
        mul_zero, sub_zero])

/-- A relation with the two generators exchanged. -/
theorem sub_smul_comm {A : Type*} [AddCommGroup A] [Module k A] {a b e : A} {q r c : k}
    (hqr : r * q = 1) (h : a - q • b = c • e) : b - r • a = (-(r * c)) • e := by
  rw [neg_smul, mul_smul, ← h, smul_sub, smul_smul, hqr, one_smul, neg_sub]

/-- **The linking relations**: there is one for each pair `i < j` of vertices from different
components, and it has the linking parameter of this pair. -/
theorem isRealisation_linking_iff (P : (ofPointed T).LinkingParameters) {A : Type*} [Ring A]
    [Algebra k A] {K : Γ →* A} {x : I → A} :
    (linking T P).IsRealisation (Nat.card I) K x ↔
      (∀ μ i, K μ * x i = (D.χ i μ : k) • (x i * K μ)) ∧
        (∀ u ∈ (ofPointed T).serreRelations, FreeAlgebra.lift k x u = 0) ∧
          ∀ i j, i < j → T.C.component i ≠ T.C.component j →
            x i * x j - D.braiding i j • (x j * x i) =
              P.scalar i j • (1 - K (D.g i * D.g j)) := by
  have hlt : ∀ i j, i < j → (linking T P).lam i j = P.scalar i j := fun i j h => by
    simp [linking, Pointed.CartanTypeDatum.linking, P.eq_zero_of_le j i h.le]
  have hgt : ∀ i j, i < j → (linking T P).lam j i = -(D.braiding j i * P.scalar i j) :=
    fun i j h => by
      simp [linking, Pointed.CartanTypeDatum.linking, P.eq_zero_of_le j i h.le]
  rw [← serreRelations_eq]
  constructor
  · intro h
    refine ⟨h.K_mul, h.rel, fun i j hij hc => ?_⟩
    obtain hc | hc := lt_or_gt_of_ne (mt component_eq_iff.1 hc)
    · rw [h.link i j hc (Pointed.component_lt _ _), hlt i j hij]
    · have hq := T.edge_of_component_ne hc.ne'
      rw [sub_smul_comm hq (h.link j i hc (Pointed.component_lt _ _)), hgt i j hij, mul_neg,
        neg_neg, ← mul_assoc, hq, one_mul, mul_comm (D.g i)]
  · rintro ⟨hK, hr, hl⟩
    refine ⟨hK, hr, fun i j hc _ => ?_, fun i hi => absurd (Pointed.component_lt T.C i) hi.not_gt⟩
    have hc' : T.C.component i ≠ T.C.component j := mt component_eq_iff.2 hc.ne
    obtain hij | rfl | hij := lt_trichotomy i j
    · rw [hl i j hij hc', hlt i j hij]
    · exact absurd rfl hc'
    · rw [sub_smul_comm (T.edge_of_component_ne hc.ne) (hl j i hij hc'.symm), hgt j i hij,
        mul_comm (D.g j)]

omit [Fintype I] in
/-- Linkings with the same components, relations and scalars have the same realisations. -/
theorem isRealisation_of_eq {S S' : Pointed.Linking D} (hc : S.comp = S'.comp)
    (hr : S.rel = S'.rel)
    (hl : ∀ i j, S.comp i < S.comp j → D.g i * D.g j ≠ 1 → S.lam i j = S'.lam i j) {n : ℕ}
    {A : Type*} [Ring A] [Algebra k A] {K : Γ →* A} {x : I → A} (h : S.IsRealisation n K x) :
    S'.IsRealisation n K x where
  K_mul := h.K_mul
  rel := hr ▸ h.rel
  link i j hij hj := by
    rw [← hc] at hij hj
    rw [h.link i j hij hj]
    by_cases hg : D.g i * D.g j = 1
    · rw [hg, map_one, sub_self, smul_zero, smul_zero]
    · rw [hl i j hij hg]
  eq_zero := hc ▸ h.eq_zero

/-- **All linkings come from linking parameters**, if their components and their relations inside
the components are those of the datum. -/
theorem exists_isRealisation_iff (S : Pointed.Linking D) (hc : S.comp = Pointed.component T.C)
    (hr : S.rel = T.serreRelations) :
    ∃ P : (ofPointed T).LinkingParameters, ∀ {A : Type*} [Ring A] [Algebra k A] {K : Γ →* A}
      {x : I → A}, S.IsRealisation (Nat.card I) K x ↔
        (linking T P).IsRealisation (Nat.card I) K x := by
  classical
  have h0 : ∀ i j, D.χ i * D.χ j ≠ 1 → S.lam i j = 0 := fun i j => not_imp_comm.1 (S.linked i j)
  let P : (ofPointed T).LinkingParameters := {
    scalar := fun i j => if i < j ∧ S.comp i ≠ S.comp j ∧ D.g i * D.g j ≠ 1 then
      if S.comp i < S.comp j then S.lam i j else -(D.braiding i j * S.lam j i) else 0
    eq_zero_of_le := fun i j h => if_neg fun h' => h.not_gt h'.1
    eq_zero_of_component_eq := fun i j h => if_neg fun h' =>
      h'.2.1 (hc ▸ component_eq_iff.2 h)
    eq_zero_of_g_mul_eq_one := fun i j h => if_neg fun h' => h'.2.2 h
    eq_zero_of_χ_mul_ne_one := fun i j (h : D.χ i * D.χ j ≠ 1) => by
      simp [h0 i j h, h0 j i (mul_comm (D.χ i) _ ▸ h)] }
  have hl : ∀ i j, S.comp i < S.comp j → D.g i * D.g j ≠ 1 →
      S.lam i j = P.scalar i j - D.braiding i j * P.scalar j i := fun i j hij hg => by
    obtain h | rfl | h := lt_trichotomy i j
    · rw [P.eq_zero_of_le j i h.le]
      simp [P, h, hij, hij.ne, hg]
    · exact absurd hij (lt_irrefl _)
    · rw [P.eq_zero_of_le i j h.le]
      simp [P, h, hij.ne', hij.not_gt, mul_comm (D.g j), hg, ← mul_assoc, S.edge i j hij.ne]
  exact ⟨P, isRealisation_of_eq hc hr hl, isRealisation_of_eq hc.symm hr.symm fun i j hij hg =>
    (hl i j (hc ▸ hij) hg).symm⟩

end Published3.Links.LinkingParameters
