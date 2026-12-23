/-
The inversion relations of Rouquier's 2-category as equalities of operators.
-/
import Canon.Lemmas.KacMoody.CalcCore

/-!
# The inversion relations of the 2-Kac–Moody algebra as equalities of operators

For a 2-category presented with the generators of Rouquier's 2-Kac–Moody algebra
(`KacMoody.InvGen`) whose relations contain `KacMoody.invRel` (`KacMoody.HasInvRel`), this file
names the operators of the further generators between two words, `KacMoody.Zpsi`,
`KacMoody.Zphi`, `KacMoody.Zchi` (the last two are zero when their index is out of range), and
of the sideways crossing, `KacMoody.Zsigma`, and states the inversion relations between them
with arbitrary words on both sides (`KacMoody.Zsigma_Zpsi_of_ne` to `KacMoody.Zunit_Zdot_Zchi`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

section Sigma

variable {Ex : Type*} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The operator of the sideways crossing `σ_ij` from `E_i F_j` to `F_j E_i` between the words
`ur.reverse` and `v`: a unit of `j` on the left, the crossing `τ_ji`, and a counit of `j` on
the right. -/
noncomputable def Zsigma (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :=
  Zunit a ur j ((1, i) :: (-1, j) :: v) * Zcross a ((-1, j) :: ur) j i ((-1, j) :: v) *
    Zcounit a ((1, i) :: (-1, j) :: ur) j v

/-- The operator of the sideways crossing, applied to a family. -/
theorem Zsigma_apply (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur i j v f =
      Zunit a ur j ((1, i) :: (-1, j) :: v) (Zcross a ((-1, j) :: ur) j i ((-1, j) :: v)
        (Zcounit a ((1, i) :: (-1, j) :: ur) j v f)) :=
  rfl

variable (k α) in
/-- The operator of the sideways crossing over the weight `v · a` with the words `u` and `v`
written around it. -/
theorem rep_whisk_sigma (a lam : X) (u v : List (Letter I)) (i j : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a
        (whisk k u v (sigma k α lam i j)) = Zsigma a u.reverse i j v := by
  rw [sigma, map_mul, map_mul, map_mul, map_mul, rep_whisk_gen k α a lam u v _ _ _ hlam,
    rep_whisk_gen k α a lam u v _ _ _ hlam, rep_whisk_gen k α a lam u v _ _ _ hlam]
  rfl

/-- The operator of the sideways crossing is concentrated in the entries at the word where it
starts. -/
theorem P_Zsigma (a : X) (ur ur' : List (Letter I)) (i j : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, i) :: (-1, j) :: v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur' w' (Zsigma a ur i j v f) = Zsigma a ur i j v f := by
  rw [Zsigma_apply, P_Zunit a ur ur' j _ w' hw]

/-- The operator of the sideways crossing only sees the entries at the word where it ends. -/
theorem Zsigma_P (a : X) (ur ur' : List (Letter I)) (i j : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (-1, j) :: (1, i) :: v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur i j v (P a ur' w' f) = Zsigma a ur i j v f := by
  rw [Zsigma_apply, Zsigma_apply, Zcounit_P a _ ur' j _ w' (by simpa using hw)]

end Sigma

variable {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- The family of the generators `ψ_ij`, one over each weight. -/
def psiFam (h : I → X →+ ℤ) (i j : I) : X → Option (Gen I X (InvGen h)) := fun μ =>
  some (Gen.extra (Sum.inl (i, j, μ)))

/-- The family of the generators `φ_{i,μ,n}`: there is one over the weights `μ` with
`n < ⟨h_i, μ⟩`. -/
def phiFam (h : I → X →+ ℤ) (i : I) (n : ℕ) : X → Option (Gen I X (InvGen h)) := fun μ =>
  if hn : n < (h i μ).toNat then some (Gen.extra (Sum.inr (Sum.inl ⟨(i, μ), ⟨n, hn⟩⟩))) else none

/-- The family of the generators `χ_{i,μ,n}`: there is one over the weights `μ` with
`n < -⟨h_i, μ⟩`. -/
def chiFam (h : I → X →+ ℤ) (i : I) (n : ℕ) : X → Option (Gen I X (InvGen h)) := fun μ =>
  if hn : n < (-h i μ).toNat then some (Gen.extra (Sum.inr (Sum.inr ⟨(i, μ), ⟨n, hn⟩⟩))) else none

/-- The generators `ψ_ij` form a family of generators from `F_j E_i` to `E_i F_j`. -/
theorem isGenFam_psi (i j : I) :
    IsGenFam α (invReg h) (invDom h) (invCod h) (psiFam h i j) [(-1, j), (1, i)]
      [(1, i), (-1, j)] :=
  ⟨fun μ g hg => by cases hg; rfl, fun μ g hg => by cases hg; rfl,
    fun μ g hg => by cases hg; rfl, fun μ => by simp [wordAct, sub_add_eq_add_sub]⟩

/-- The generators `φ_{i,μ,n}` form a family of generators from the empty word to
`E_i F_i`. -/
theorem isGenFam_phi (i : I) (n : ℕ) :
    IsGenFam α (invReg h) (invDom h) (invCod h) (phiFam h i n) [] [(1, i), (-1, i)] := by
  refine ⟨fun μ g hg => ?_, fun μ g hg => ?_, fun μ g hg => ?_, fun μ => by simp [wordAct]⟩ <;>
  · rw [phiFam] at hg
    split_ifs at hg
    cases hg
    rfl

/-- The generators `χ_{i,μ,n}` form a family of generators from `F_i E_i` to the empty
word. -/
theorem isGenFam_chi (i : I) (n : ℕ) :
    IsGenFam α (invReg h) (invDom h) (invCod h) (chiFam h i n) [(-1, i), (1, i)] [] := by
  refine ⟨fun μ g hg => ?_, fun μ g hg => ?_, fun μ g hg => ?_, fun μ => by simp [wordAct]⟩ <;>
  · rw [chiFam] at hg
    split_ifs at hg
    cases hg
    rfl

/-- The operator of the generator `ψ_ij` from `F_j E_i` to `E_i F_j` between the words
`ur.reverse` and `v`. -/
noncomputable def Zpsi (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a) :=
  Zgen a ur (psiFam h i j) v

/-- The operator of the generator `φ_{i,μ,n}` from the empty word to `E_i F_i` between the
words `ur.reverse` and `v`, where `μ = v · a`; it is zero unless `n < ⟨h_i, μ⟩`. -/
noncomputable def Zphi (a : X) (ur : List (Letter I)) (i : I) (n : ℕ) (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a) :=
  Zgen a ur (phiFam h i n) v

/-- The operator of the generator `χ_{i,μ,n}` from `F_i E_i` to the empty word between the
words `ur.reverse` and `v`, where `μ = v · a`; it is zero unless `n < -⟨h_i, μ⟩`. -/
noncomputable def Zchi (a : X) (ur : List (Letter I)) (i : I) (n : ℕ) (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a) :=
  Zgen a ur (chiFam h i n) v

/-- The operator `Zphi` vanishes when its index is out of range. -/
theorem Zphi_eq_zero (a : X) (ur : List (Letter I)) (i : I) {n : ℕ} (v : List (Letter I))
    (hn : ¬n < (h i (wordAct (act α) v a)).toNat) :
    (Zphi a ur i n v : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a)) = 0 := by
  rw [Zphi, Zgen, phiFam, dif_neg hn]
  rfl

/-- The operator `Zchi` vanishes when its index is out of range. -/
theorem Zchi_eq_zero (a : X) (ur : List (Letter I)) (i : I) {n : ℕ} (v : List (Letter I))
    (hn : ¬n < (-h i (wordAct (act α) v a)).toNat) :
    (Zchi a ur i n v : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a)) = 0 := by
  rw [Zchi, Zgen, chiFam, dif_neg hn]
  rfl

variable (k α) in
/-- The operator of the generator `ψ_ij` over the weight `v · a` with the words `u` and `v`
written around it. -/
theorem rep_whisk_psi (a lam : X) (u v : List (Letter I)) (i j : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (psi k h lam i j)) = Zpsi a u.reverse i j v := by
  subst hlam
  rw [psi, whisk_ι, rep_ι, Zpsi, Zgen, psiFam]
  simp

variable (k α) in
/-- The operator of the generator `φ_{i,λ,n}` over the weight `λ = v · a` with the words `u`
and `v` written around it. -/
theorem rep_whisk_phi (a lam : X) (u v : List (Letter I)) (i : I) (n : Fin (h i lam).toNat)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (phi k h lam i n)) = Zphi a u.reverse i n v := by
  subst hlam
  rw [phi, whisk_ι, rep_ι, Zphi, Zgen, phiFam, dif_pos n.2]
  simp

variable (k α) in
/-- The operator of the generator `χ_{i,λ,n}` over the weight `λ = v · a` with the words `u`
and `v` written around it. -/
theorem rep_whisk_chi (a lam : X) (u v : List (Letter I)) (i : I) (n : Fin (-h i lam).toNat)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (chi k h lam i n)) = Zchi a u.reverse i n v := by
  subst hlam
  rw [chi, whisk_ι, rep_ι, Zchi, Zgen, chiFam, dif_pos n.2]
  simp

/-- The operator of the generator `ψ_ij` is concentrated in the entries at the
    word where it starts. -/
theorem P_Zpsi (a : X) (ur ur' : List (Letter I)) (i j : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (-1, j) :: (1, i) :: v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    P a ur' w' (Zpsi a ur i j v f) = Zpsi a ur i j v f :=
  P_Zgen (isGenFam_psi i j) a ur ur' v w' (by simpa using hw) f

/-- The operator of the generator `ψ_ij` only sees the entries at the word where it ends. -/
theorem Zpsi_P (a : X) (ur ur' : List (Letter I)) (i j : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, i) :: (-1, j) :: v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zpsi a ur i j v (P a ur' w' f) = Zpsi a ur i j v f :=
  Zgen_P (isGenFam_psi i j) a ur ur' v w' (by simpa using hw) f

/-- The operator of a generator `φ` is concentrated in the entries at the word where it starts. -/
theorem P_Zphi (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    P a ur' w' (Zphi a ur i n v f) = Zphi a ur i n v f :=
  P_Zgen (isGenFam_phi i n) a ur ur' v w' (by simpa using hw) f

/-- The operator of a generator `φ` only sees the entries at the word where it ends. -/
theorem Zphi_P (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, i) :: (-1, i) :: v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i n v (P a ur' w' f) = Zphi a ur i n v f :=
  Zgen_P (isGenFam_phi i n) a ur ur' v w' (by simpa using hw) f

/-- The operator of a generator `χ` is concentrated in the entries at the word where it starts. -/
theorem P_Zchi (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (-1, i) :: (1, i) :: v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    P a ur' w' (Zchi a ur i n v f) = Zchi a ur i n v f :=
  P_Zgen (isGenFam_chi i n) a ur ur' v w' (by simpa using hw) f

/-- The operator of a generator `χ` only sees the entries at the word where it ends. -/
theorem Zchi_P (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zchi a ur i n v (P a ur' w' f) = Zchi a ur i n v f :=
  Zgen_P (isGenFam_chi i n) a ur ur' v w' (by simpa using hw) f

/-- The relations `R` contain the inversion relations of Rouquier's 2-category. -/
class HasInvRel (α : I → X) (h : I → X →+ ℤ)
    (R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))) :
    Prop where
  /-- Every inversion relation is a relation of `R`. -/
  sub : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y

/-- An inversion relation between the words `x` and `y` over the weight `v · a`, with the
words `ur.reverse` and `v` written around it, acts by zero on the entries at its first word. -/
theorem P_rep_whisk_invRel [HasInvRel α h R] (a : X) (ur v x y : List (Letter I))
    {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hρ : ρ ∈ invRel k α h (wordAct (act α) v a) x y)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    P a ur (x ++ v) (rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a (whisk k ur.reverse v ρ) f) = 0 := by
  have h1 := wordProj_rep_whisk_eq_zero ur.reverse v rfl
    (mem_ideal_of_mem (HasInvRel.sub _ _ _ hρ) (invRel_subset_cells h _ _ _ hρ)) f
  rw [P]
  simpa only [List.append_assoc] using h1

/-- For `i ≠ j`, the sideways crossing `σ_ij` followed by `ψ_ij` is the identity of
`E_i F_j`. -/
theorem Zsigma_Zpsi_of_ne [HasInvRel α h R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i j v (Zpsi a ur i j v f) = P a ur ((1, i) :: (-1, j) :: v) f := by
  have h1 := P_rep_whisk_invRel a ur v [(1, i), (-1, j)] [(1, i), (-1, j)]
    (ρ := sigma k α (wordAct (act α) v a) i j * psi k h (wordAct (act α) v a) i j - 1)
    (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩) f
  simp only [map_sub, map_mul, map_one, rep_whisk_sigma k α a _ ur.reverse v _ _ rfl,
    rep_whisk_psi k α a _ ur.reverse v _ _ rfl, List.reverse_reverse, List.cons_append,
    List.nil_append, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
    sub_eq_zero] at h1
  rw [← h1, P_Zsigma a _ _ _ _ _ _ (by simp)]

/-- On `E_i F_i` over a weight `μ`: `σ ; ψ + ∑_{n < ⟨h_i, μ⟩} x^n ; ε ; φ_n = 1`. -/
theorem Zsigma_Zpsi [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i i v (Zpsi a ur i i v f) +
        ∑ n ∈ Finset.range (h i (wordAct (act α) v a)).toNat,
          (Zdot a ur i ((-1, i) :: v) ^ n) (Zcounit a ur i v (Zphi a ur i n v f)) =
      P a ur ((1, i) :: (-1, i) :: v) f := by
  have h1 := P_rep_whisk_invRel a ur v [(1, i), (-1, i)] [(1, i), (-1, i)]
    (ρ := sigma k α (wordAct (act α) v a) i i * psi k h (wordAct (act α) v a) i i +
      ∑ n : Fin (h i (wordAct (act α) v a)).toNat,
        gen k α (wordAct (act α) v a) [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
          gen k α (wordAct (act α) v a) [] (Gen.counit i) [] *
          phi k h (wordAct (act α) v a) i n - 1)
    (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))) f
  simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow,
    rep_whisk_sigma k α a _ ur.reverse v _ _ rfl,
    rep_whisk_psi k α a _ ur.reverse v _ _ rfl, rep_whisk_phi k α a _ ur.reverse v _ _ rfl,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_counit,
    List.reverse_reverse, List.reverse_nil, List.cons_append,
    List.nil_append, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, Module.End.one_apply, sub_eq_zero] at h1
  have e : ∀ n : ℕ, P a ur ((1, i) :: (-1, i) :: v) ((Zdot a ur i ((-1, i) :: v) ^ n)
      (Zcounit a ur i v (Zphi a ur i n v f))) =
      (Zdot a ur i ((-1, i) :: v) ^ n) (Zcounit a ur i v (Zphi a ur i n v f)) := fun n => by
    rw [P_Zdot_pow a _ _ _ _ _ (by simp), P_Zcounit a _ _ _ _ _ (by simp)]
  simp only [e] at h1
  rw [← h1, P_Zsigma a _ _ _ _ _ _ (by simp),
    Fin.sum_univ_eq_sum_range (fun n => (Zdot a ur i ((-1, i) :: v) ^ n)
      (Zcounit a ur i v (Zphi a ur i n v f)))]

/-- On `F_i E_i` over a weight `μ`: `ψ ; σ + ∑_{n < -⟨h_i, μ⟩} χ_n ; η ; x^n = 1`. -/
theorem Zpsi_Zsigma [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zpsi a ur i i v (Zsigma a ur i i v f) +
        ∑ n ∈ Finset.range (-h i (wordAct (act α) v a)).toNat,
          Zchi a ur i n v (Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ n) f)) =
      P a ur ((-1, i) :: (1, i) :: v) f := by
  have h1 := P_rep_whisk_invRel a ur v [(-1, i), (1, i)] [(-1, i), (1, i)]
    (ρ := psi k h (wordAct (act α) v a) i i * sigma k α (wordAct (act α) v a) i i +
      ∑ n : Fin (-h i (wordAct (act α) v a)).toNat,
        chi k h (wordAct (act α) v a) i n *
          gen k α (wordAct (act α) v a) [] (Gen.unit i) [] *
          gen k α (wordAct (act α) v a) [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))) f
  simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow,
    rep_whisk_sigma k α a _ ur.reverse v _ _ rfl,
    rep_whisk_psi k α a _ ur.reverse v _ _ rfl, rep_whisk_chi k α a _ ur.reverse v _ _ rfl,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_unit,
    List.reverse_reverse, List.reverse_nil, List.reverse_cons, List.cons_append,
    List.nil_append, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, Module.End.one_apply, sub_eq_zero] at h1
  have e : ∀ n : ℕ, P a ur ((-1, i) :: (1, i) :: v) (Zchi a ur i n v (Zunit a ur i v
      ((Zdot a ((-1, i) :: ur) i v ^ n) f))) =
      Zchi a ur i n v (Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ n) f)) := fun n => by
    rw [P_Zchi a _ _ _ _ _ _ (by simp)]
  simp only [e] at h1
  rw [← h1, P_Zpsi a _ _ _ _ _ _ (by simp),
    Fin.sum_univ_eq_sum_range (fun n => Zchi a ur i n v (Zunit a ur i v
      ((Zdot a ((-1, i) :: ur) i v ^ n) f)))]

/-- `ψ ; x^n ; ε = 0` for `n < ⟨h_i, μ⟩`. -/
theorem Zpsi_Zdot_Zcounit [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {n : ℕ} (hn : n < (h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zpsi a ur i i v ((Zdot a ur i ((-1, i) :: v) ^ n) (Zcounit a ur i v f)) = 0 := by
  have h1 := P_rep_whisk_invRel a ur v [(-1, i), (1, i)] []
    (ρ := psi k h (wordAct (act α) v a) i i *
      gen k α (wordAct (act α) v a) [] (Gen.dot i) [(-1, i)] ^ ((⟨n, hn⟩ : Fin _) : ℕ) *
      gen k α (wordAct (act α) v a) [] (Gen.counit i) [])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ⟨n, hn⟩, rfl, rfl, rfl⟩))))) f
  simp only [map_mul, map_pow, rep_whisk_psi k α a _ ur.reverse v _ _ rfl,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_counit,
    List.reverse_reverse, List.reverse_nil, List.cons_append,
    List.nil_append, Module.End.mul_apply] at h1
  rw [← h1, P_Zpsi a _ _ _ _ _ _ (by simp)]

/-- `φ_n ; σ = 0`. -/
theorem Zphi_Zsigma [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I) (n : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i n v (Zsigma a ur i i v f) = 0 := by
  by_cases hn : n < (h i (wordAct (act α) v a)).toNat
  · have h1 := P_rep_whisk_invRel a ur v [] [(-1, i), (1, i)]
      (ρ := phi k h (wordAct (act α) v a) i ⟨n, hn⟩ * sigma k α (wordAct (act α) v a) i i)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ⟨n, hn⟩, rfl, rfl, rfl⟩)))))) f
    simp only [map_mul, rep_whisk_phi k α a _ ur.reverse v _ _ rfl,
      rep_whisk_sigma k α a _ ur.reverse v _ _ rfl, List.reverse_reverse,
      List.nil_append, Module.End.mul_apply] at h1
    rw [← h1, P_Zphi a _ _ _ _ _ _ (by simp)]
  · rw [Zphi_eq_zero a ur i v hn]
    rfl

/-- `φ_n ; x^m ; ε = 0` for `m ≠ n` and `m < ⟨h_i, μ⟩`. -/
theorem Zphi_Zdot_Zcounit_of_ne [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m n : ℕ} (hm : m < (h i (wordAct (act α) v a)).toNat) (hmn : m ≠ n)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i n v ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v f)) = 0 := by
  by_cases hn : n < (h i (wordAct (act α) v a)).toNat
  · have h1 := P_rep_whisk_invRel a ur v [] []
      (ρ := phi k h (wordAct (act α) v a) i ⟨n, hn⟩ *
        gen k α (wordAct (act α) v a) [] (Gen.dot i) [(-1, i)] ^ ((⟨m, hm⟩ : Fin _) : ℕ) *
        gen k α (wordAct (act α) v a) [] (Gen.counit i) [])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ⟨m, hm⟩, ⟨n, hn⟩,
        fun e => hmn (congrArg Fin.val e), rfl, rfl, rfl⟩))))))) f
    simp only [map_mul, map_pow, rep_whisk_phi k α a _ ur.reverse v _ _ rfl,
      rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_counit,
      List.reverse_reverse, List.reverse_nil, List.cons_append,
      List.nil_append, Module.End.mul_apply] at h1
    rw [← h1, P_Zphi a _ _ _ _ _ _ (by simp)]
  · rw [Zphi_eq_zero a ur i v hn]
    rfl

/-- `φ_n ; x^n ; ε = 1` for `n < ⟨h_i, μ⟩`. -/
theorem Zphi_Zdot_Zcounit [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {n : ℕ} (hn : n < (h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i n v ((Zdot a ur i ((-1, i) :: v) ^ n) (Zcounit a ur i v f)) = P a ur v f := by
  have h1 := P_rep_whisk_invRel a ur v [] []
    (ρ := phi k h (wordAct (act α) v a) i ⟨n, hn⟩ *
      gen k α (wordAct (act α) v a) [] (Gen.dot i) [(-1, i)] ^ ((⟨n, hn⟩ : Fin _) : ℕ) *
      gen k α (wordAct (act α) v a) [] (Gen.counit i) [] - 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, ⟨n, hn⟩, rfl, rfl, rfl⟩)))))))) f
  simp only [map_sub, map_mul, map_pow, map_one, rep_whisk_phi k α a _ ur.reverse v _ _ rfl,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_counit,
    List.reverse_reverse, List.reverse_nil, List.cons_append,
    List.nil_append, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
    sub_eq_zero] at h1
  rw [← h1, P_Zphi a _ _ _ _ _ _ (by simp)]

/-- `σ ; χ_n = 0`. -/
theorem Zsigma_Zchi [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I) (n : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i i v (Zchi a ur i n v f) = 0 := by
  by_cases hn : n < (-h i (wordAct (act α) v a)).toNat
  · have h1 := P_rep_whisk_invRel a ur v [(1, i), (-1, i)] []
      (ρ := sigma k α (wordAct (act α) v a) i i * chi k h (wordAct (act α) v a) i ⟨n, hn⟩)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, ⟨n, hn⟩, rfl, rfl, rfl⟩))))))))) f
    simp only [map_mul, rep_whisk_chi k α a _ ur.reverse v _ _ rfl,
      rep_whisk_sigma k α a _ ur.reverse v _ _ rfl, List.reverse_reverse, List.cons_append,
      List.nil_append, Module.End.mul_apply] at h1
    rw [← h1, P_Zsigma a _ _ _ _ _ _ (by simp)]
  · rw [Zchi_eq_zero a ur i v hn]
    simp

/-- `η ; x^n ; ψ = 0` for `n < -⟨h_i, μ⟩`. -/
theorem Zunit_Zdot_Zpsi [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {n : ℕ} (hn : n < (-h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ n) (Zpsi a ur i i v f)) = 0 := by
  have h1 := P_rep_whisk_invRel a ur v [] [(1, i), (-1, i)]
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.unit i) [] *
      gen k α (wordAct (act α) v a) [(-1, i)] (Gen.dot i) [] ^ ((⟨n, hn⟩ : Fin _) : ℕ) *
      psi k h (wordAct (act α) v a) i i)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, ⟨n, hn⟩, rfl, rfl, rfl⟩)))))))))) f
  simp only [map_mul, map_pow, rep_whisk_psi k α a _ ur.reverse v _ _ rfl,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_unit,
    List.reverse_reverse, List.reverse_nil, List.reverse_cons, List.cons_append,
    List.nil_append, Module.End.mul_apply] at h1
  rw [← h1, P_Zunit a _ _ _ _ _ (by simp)]

/-- `η ; x^m ; χ_n = 0` for `m ≠ n` and `m < -⟨h_i, μ⟩`. -/
theorem Zunit_Zdot_Zchi_of_ne [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m n : ℕ} (hm : m < (-h i (wordAct (act α) v a)).toNat) (hmn : m ≠ n)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (Zchi a ur i n v f)) = 0 := by
  by_cases hn : n < (-h i (wordAct (act α) v a)).toNat
  · have h1 := P_rep_whisk_invRel a ur v [] []
      (ρ := gen k α (wordAct (act α) v a) [] (Gen.unit i) [] *
        gen k α (wordAct (act α) v a) [(-1, i)] (Gen.dot i) [] ^ ((⟨m, hm⟩ : Fin _) : ℕ) *
        chi k h (wordAct (act α) v a) i ⟨n, hn⟩)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, ⟨m, hm⟩, ⟨n, hn⟩, fun e => hmn (congrArg Fin.val e), rfl, rfl, rfl⟩))))))))))) f
    simp only [map_mul, map_pow, rep_whisk_chi k α a _ ur.reverse v _ _ rfl,
      rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_unit,
      List.reverse_reverse, List.reverse_nil, List.reverse_cons, List.cons_append,
      List.nil_append, Module.End.mul_apply] at h1
    rw [← h1, P_Zunit a _ _ _ _ _ (by simp)]
  · rw [Zchi_eq_zero a ur i v hn]
    simp

/-- `η ; x^n ; χ_n = 1` for `n < -⟨h_i, μ⟩`. -/
theorem Zunit_Zdot_Zchi [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {n : ℕ} (hn : n < (-h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ n) (Zchi a ur i n v f)) = P a ur v f := by
  have h1 := P_rep_whisk_invRel a ur v [] []
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.unit i) [] *
      gen k α (wordAct (act α) v a) [(-1, i)] (Gen.dot i) [] ^ ((⟨n, hn⟩ : Fin _) : ℕ) *
      chi k h (wordAct (act α) v a) i ⟨n, hn⟩ - 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, ⟨n, hn⟩, rfl, rfl, rfl⟩))))))))))) f
  simp only [map_sub, map_mul, map_pow, map_one, rep_whisk_chi k α a _ ur.reverse v _ _ rfl,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_unit,
    List.reverse_reverse, List.reverse_nil, List.reverse_cons, List.cons_append,
    List.nil_append, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
    sub_eq_zero] at h1
  rw [← h1, P_Zunit a _ _ _ _ _ (by simp)]

end KacMoody
