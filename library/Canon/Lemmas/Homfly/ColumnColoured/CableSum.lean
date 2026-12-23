/-
The antisymmetrised cable as a value of bundles with columns.
-/
import Canon.Lemmas.Homfly.ColumnColoured.BlockPerm
import Canon.Lemmas.Homfly.ColumnColoured.Symmetriser
import Canon.Lemmas.LMOV.Cable.Evaluation
import Canon.Lemmas.QuantumInvariant.TypeACabling.CableTrace

/-!
# Cables closed with the sum over the permutations inside them

The traces of a cabled word times the positive braids of the permutations that keep every strand in
its cable, weighted by `(-s⁻¹) ^ ℓ`, add up to the value of the bundles decorated with the columns,
times the generating functions of the inversions in the cables.  In the Hecke algebra the weighted
sum is the product of the sign idempotents in the cables, and a trace keeps one of them for each
cycle of the word.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.ColumnColoured.prod_crossClass_permComb`: the sum as a product over the cables.
* `Homfly.ColumnColoured.sum_skeinTrace_cable_eq_value`: the value.
-/

noncomputable section

namespace Homfly.ColumnColoured

open HeckeAlgebraB HeckeAlgebraB.ContentRep Garside.Perm Braid LMOV LMOV.Configuration
  LMOV.Congruence

/-- A product of combinations of monomials is the combination of the products. -/
theorem prod_ofFn_sum_single {R G : Type*} [CommSemiring R] [Monoid G] :
    ∀ {k : ℕ} {ι : Fin k → Type*} [∀ a, Fintype (ι a)] (g : ∀ a, ι a → G) (r : ∀ a, ι a → R),
      (List.ofFn fun a => ∑ i, MonoidAlgebra.single (g a i) (r a i)).prod =
        ∑ F : ∀ a, ι a,
          MonoidAlgebra.single (List.ofFn fun a => g a (F a)).prod (∏ a, r a (F a))
  | 0, ι, _, g, r => by simp [MonoidAlgebra.one_def]
  | k + 1, ι, _, g, r => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum_single, Finset.sum_mul_sum,
      ← Equiv.sum_comp (Fin.consEquiv ι), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun F _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ, Fin.prod_univ_succ, MonoidAlgebra.single_mul_single]

/-- The product over all places is the product along the list. -/
theorem noncommProd_univ {A : Type*} [Monoid A] {k : ℕ} (X : Fin k → A)
    (hc : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise (Function.onFun Commute X)) :
    Finset.univ.noncommProd X hc = (List.ofFn X).prod := by
  have key : ∀ (L : List (Fin k)) (hL : L.Nodup) (S : Finset (Fin k)) (_ : L.toFinset = S)
      (h : (S : Set (Fin k)).Pairwise (Function.onFun Commute X)),
      S.noncommProd X h = (L.map X).prod := by
    rintro L hL _ rfl h
    exact Finset.noncommProd_toFinset L X h hL
  rw [key _ (List.nodup_finRange k) _ (by ext; simp), List.ofFn_eq_map]

/-- The product over the values of an injection is the product along the list. -/
theorem noncommProd_image {A : Type*} [Monoid A] {ι : Type*} [DecidableEq ι] {p : ℕ}
    {f : Fin p → ι} (hf : Function.Injective f) (X : ι → A)
    (hc : ((Finset.univ.image f : Finset ι) : Set ι).Pairwise (Function.onFun Commute X)) :
    (Finset.univ.image f).noncommProd X hc = (List.ofFn fun c => X (f c)).prod := by
  have key : ∀ (L : List ι) (hL : L.Nodup) (S : Finset ι) (_ : L.toFinset = S)
      (h : (S : Set ι).Pairwise (Function.onFun Commute X)),
      S.noncommProd X h = (L.map X).prod := by
    rintro L hL _ rfl h
    exact Finset.noncommProd_toFinset L X h hL
  rw [key _ (List.nodup_ofFn.2 hf) _ (by ext; simp), List.map_ofFn]
  rfl

/-- Scalars come out of a product. -/
theorem prod_ofFn_smul {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] :
    ∀ {k : ℕ} (r : Fin k → K) (X : Fin k → A),
      (List.ofFn fun a => r a • X a).prod = (∏ a, r a) • (List.ofFn X).prod
  | 0, r, X => by simp
  | k + 1, r, X => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_smul, List.ofFn_succ, List.prod_cons,
      smul_mul_smul_comm, Fin.prod_univ_succ]

variable {K : Type*} [Field K] {s : Kˣ}

/-- The class of a moved combination is in the slot. -/
theorem crossClass_shift {l M o : ℕ} (h : o + l ≤ M) (a : MonoidAlgebra K (BraidGroup l)) :
    crossClass s M (MonoidAlgebra.mapDomainAlgHom K K (BraidGroup.shiftHom o h) a) =
      slot _ _ M o (crossClass s l a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp only [slot_of_le _ _ h, map_zero]
  | add a b ha hb => simp only [slot_of_le _ _ h, map_add] at ha hb ⊢; rw [ha, hb]
  | single β r =>
    rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, crossClass_single,
      crossClass_single, slot_of_le _ _ h, map_smul, map_smul, ← slot_of_le _ _ h,
      ← LMOV.Cable.skeinBraidHom_one_eq_crossHom,
      ← skeinToHecke_ofBraid, ← SkeinAlgebra.shiftAlg_ofBraid _ _ o h β, skeinToHecke_shiftAlg,
      skeinToHecke_ofBraid, LMOV.Cable.skeinBraidHom_one_eq_crossHom]

variable {k : ℕ} {sz : Fin k → ℕ} {M : ℕ}

/-- **The sum over the permutations inside the cables is the product over the cables.** -/
theorem prod_crossClass_permComb (hM : ∑ a, sz a = M) (c : K) :
    (List.ofFn fun a => slot _ _ M (cableOffset sz (Equiv.refl _) a)
        (crossClass s (sz a) (permComb c (sz a)))).prod =
      ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
          ((cableSlot sz hM (Equiv.refl _)).symm (x y)).1 =
            ((cableSlot sz hM (Equiv.refl _)).symm y).1),
        c ^ invCount x • (crossHom s M (Hecke.positivePermBraid x) : Hk s M) := by
  have h := congrArg (crossClass s M) (prod_ofFn_sum_single
    (ι := fun a => Equiv.Perm (Fin (sz a)))
    (fun a π => BraidGroup.shiftHom (cableOffset sz (Equiv.refl _) a)
      (cableOffset_add_le hM _ _) (Hecke.positivePermBraid π))
    (fun _ π => c ^ invCount π))
  rw [map_list_prod, List.map_ofFn, map_sum] at h
  rw [sum_blockPerm hM]
  refine Eq.trans (congrArg List.prod (congrArg List.ofFn (funext fun a => ?_))) (h.trans ?_)
  · rw [← crossClass_shift (cableOffset_add_le hM _ _), Function.comp_apply, permComb, map_sum]
    simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [crossClass_single, ← positivePermBraid_blockPerm hM, invCount_blockPerm,
      Finset.prod_pow_eq_pow_sum]

/-- **The antisymmetrised cable is the value of the bundles with columns.** -/
theorem sum_skeinTrace_cable_eq_value (v : Kˣ) (ht : Admissible (s ^ 2)) {B : Bundled}
    (hB : B.IsValid) {w : List (Fin (B.k - 1) × Bool)}
    (hw : B.word = w.map fun x => (x.1.val, x.2))
    (hlab : ∀ a : Fin B.k, B.lab (strandPerm w a) = B.lab a) {p : ℕ} (f : Fin p → Fin B.k)
    (hf : ∀ a : Fin B.k, ∃! c, B.lab (f c) = B.lab a)
    (hcyc : ∀ a, ∃ c, (strandPerm w).SameCycle (f c) a)
    (D : ∀ c, Hk s (B.size c))
    (hD : ∀ c, D (B.lab (f c)) = signIdem ht (B.size (B.lab (f c))))
    {M : ℕ} (hM : ∑ a : Fin B.k, B.size (B.lab a) = M) :
    ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
        ((cableSlot (fun a : Fin B.k => B.size (B.lab a)) hM (Equiv.refl _)).symm (x y)).1 =
          ((cableSlot (fun a : Fin B.k => B.size (B.lab a)) hM (Equiv.refl _)).symm y).1),
        (-((s⁻¹ : Kˣ) : K)) ^ invCount x * skeinTrace 1 v s M (SkeinAlgebra.ofBraid _ _
          (cableBraid (fun a : Fin B.k => B.size (B.lab a)) hM w (Equiv.refl _) *
            Hecke.positivePermBraid x)) =
      (∏ a : Fin B.k, columnFactor s (B.size (B.lab a))) *
        B.value s (circleValue v s) (heckeParam v s) M D B.classes := by
  classical
  set sz : Fin B.k → ℕ := fun a => B.size (B.lab a) with hsz
  set T : Hk s M := (crossHom s M (cableBraid sz hM w (Equiv.refl _)) : Hk s M) with hT
  set X : Fin B.k → Hk s M := fun a =>
    slot _ _ M (cableOffset sz (Equiv.refl _) a) (signIdem ht (B.size (B.lab a))) with hX
  set φ : Hk s M → K := fun u => Induced.family (heckeParam v s) M u with hφ
  -- the idempotents in the skein algebra
  set y : ∀ ℓ : ℕ, SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((s : K) - (s : K)⁻¹) (B.size ℓ) := fun ℓ =>
    (columnFactor s (B.size ℓ))⁻¹ •
      braidSkeinClass _ _ _ (permComb (-((s⁻¹ : Kˣ) : K)) (B.size ℓ)) with hy
  have hy' : ∀ ℓ, skeinToHecke 1 s _ (y ℓ) = signIdem ht (B.size ℓ) := fun ℓ => by
    rw [hy, map_smul, LMOV.Cable.skeinToHecke_one_braidSkeinClass, crossClass_permComb ht,
      inv_smul_smul₀ (columnFactor_ne_zero ht _)]
  have hXy : ∀ a, X a = skeinToHecke 1 s M
      (QuantumInvariant.cableElt (1 : Kˣ) s (fun a : Fin B.k => B.lab a) hM y a) := fun a => by
    rw [QuantumInvariant.cableElt, skeinToHecke_shiftAlg, hy']
  have hcomm : Pairwise fun a b => Commute (X a) (X b) := fun a b hab => by
    simp only [hXy]
    exact (QuantumInvariant.pairwise_commute_cableElt hM y hab).map _
  have hidem : ∀ a, X a * X a = X a := fun a => by
    show slot _ _ M _ _ * slot _ _ M _ _ = slot _ _ M _ _
    rw [slot_of_le _ _ (cableOffset_add_le hM _ a), ← map_mul, ← map_mul,
      (isIdempotentElem_signIdem ht _).eq]
  have hrel : ∀ a, X a * T = T * X (strandPerm w a) := fun a => by
    have h := congrArg (skeinToHecke 1 s M)
      (QuantumInvariant.cableElt_mul_ofBraid (x := (1 : Kˣ)) (r := s)
        (κ := fun a : Fin B.k => B.lab a) hM y w hlab a)
    rw [map_mul, map_mul, skeinToHecke_ofBraid, LMOV.Cable.skeinBraidHom_one_eq_crossHom,
      ← hXy, ← hXy] at h
    exact h
  have hinj : Function.Injective f := fun c d h =>
    (hf (f c)).unique rfl (by rw [h])
  -- the sum
  have hsum : (List.ofFn fun a => slot _ _ M (cableOffset sz (Equiv.refl _) a)
        (crossClass s (sz a) (permComb (-((s⁻¹ : Kˣ) : K)) (sz a)))).prod =
      (∏ a, columnFactor s (sz a)) • (List.ofFn X).prod := by
    rw [← prod_ofFn_smul]
    refine congrArg List.prod (congrArg List.ofFn (funext fun a => ?_))
    rw [crossClass_permComb ht, slot_of_le _ _ (cableOffset_add_le hM _ a), map_smul, map_smul,
      ← slot_of_le _ _ (cableOffset_add_le hM _ a)]
  rw [prod_crossClass_permComb hM] at hsum
  have htr : φ ((List.ofFn X).prod * T) = φ ((List.ofFn fun c => X (f c)).prod * T) := by
    have h := QuantumInvariant.map_noncommProd_mul_eq φ
      (fun a b => Induced.family_comm _ M a b) T X hcomm hidem (strandPerm w) hrel
      (Finset.univ.image f) (fun a => by
        obtain ⟨c, hc⟩ := hcyc a
        exact ⟨f c, Finset.mem_image_of_mem _ (Finset.mem_univ c), hc⟩)
    rwa [noncommProd_univ, noncommProd_image hinj] at h
  rw [← Bundled.skeinTrace_eq_value v s hB hw f hf (fun c => y (B.lab (f c))) D
      (fun c => by rw [hy', hD]) hM fun c => cableOffset_add_le hM _ _,
    LMOV.Cable.skeinTrace_prod_shiftAlg_mul_ofBraid]
  simp only [hy']
  show _ = _ * (_ * φ ((List.ofFn fun c => X (f c)).prod * T))
  rw [← htr]
  calc _ = circleValue v s ^ M * φ ((∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
        ((cableSlot sz hM (Equiv.refl _)).symm (x y)).1 =
          ((cableSlot sz hM (Equiv.refl _)).symm y).1),
        (-((s⁻¹ : Kˣ) : K)) ^ invCount x •
          (crossHom s M (Hecke.positivePermBraid x) : Hk s M)) * T) := by
        simp only [hφ, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [skeinTrace_apply, skeinToHecke_ofBraid, LMOV.Cable.skeinBraidHom_one_eq_crossHom,
          map_mul, Units.val_mul, Induced.family_comm, ← hT]
        ring
    _ = _ := by
        rw [hsum, hφ]
        simp only [smul_mul_assoc, map_smul, smul_eq_mul]
        ring

end Homfly.ColumnColoured
