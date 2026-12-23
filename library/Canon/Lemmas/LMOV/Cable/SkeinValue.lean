/-
The values of cables in skein algebras as values of decorated bundles.
-/
import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.LMOV.Configuration.GeneralLemmas
import Canon.Lemmas.QuantumInvariant.TypeACabling.CableCommute

/-!
# Skein traces of cables as values of decorated bundles

Over a field the framed HOMFLY value at `x = 1` of a cabled word with elements of the braid
algebras in its cables is the Ocneanu trace of the word on bundles, its crossings being `s⁻¹ T`,
with the images of the elements in the slots of the bundles.

* `LMOV.Cable.skeinTrace_prod_shiftAlg_mul_ofBraid`: the value in the Hecke algebra of crossings.
* `LMOV.Cable.skeinTrace_cableBraid`: the value of a cabled word.
* `LMOV.Configuration.Bundled.skeinTrace_eq_value`: it is the value of decorated bundles.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace Homfly

open HeckeAlgebraB Braid

variable {K : Type*} [Field K] (x s : Kˣ)

/-- The map to the Hecke algebra takes a moved element to the element on the same strands. -/
theorem skeinToHecke_shiftAlg {l N o : ℕ} (h : o + l ≤ N)
    (u : SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) l) :
    skeinToHecke x s N (SkeinAlgebra.shiftAlg _ _ o h u) =
      slot _ _ N o (skeinToHecke x s l u) := by
  rw [slot_of_le _ _ h]
  have e : (skeinToHecke x s N).comp (SkeinAlgebra.shiftAlg _ _ o h) =
      ((HeckeAlgebraB.incl _ _ h).comp (HeckeAlgebraB.shift _ _ o)).comp (skeinToHecke x s l) :=
    SkeinAlgebra.algHom_ext _ _ fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, SkeinAlgebra.shiftAlg_ofBraid,
        BraidGroup.shiftHom_σ, skeinToHecke_ofBraid, skeinToHecke_ofBraid, skeinBraidHom_σ,
        skeinBraidHom_σ, map_smul, AlgHom.comp_apply, shift_T, incl_T]
      rfl
  exact DFunLike.congr_fun e u

end Homfly

namespace LMOV

open Homfly Braid HeckeAlgebraB Congruence

variable {K : Type*} [Field K] (v s : Kˣ)

namespace Cable

/-- At `x = 1` the map of braids to the Hecke algebra is that of the crossings `s⁻¹ T`. -/
theorem skeinBraidHom_one_eq_crossHom (M : ℕ) (β : BraidGroup M) :
    (skeinBraidHom 1 s M β : Hk s M) = crossHom s M β := by
  refine DFunLike.congr_fun (BraidGroup.monoidHom_ext
    (φ := (Units.coeHom _).comp (skeinBraidHom 1 s M))
    (ψ := (Units.coeHom _).comp (crossHom s M)) fun i => ?_) β
  show (skeinBraidHom 1 s M (BraidGroup.σ i) : Hk s M) = crossHom s M (BraidGroup.σ i)
  rw [skeinBraidHom_σ, one_mul, crossHom, BraidGroup.lift_σ]
  rfl

/-- **The skein trace in the Hecke algebra of crossings.** -/
theorem skeinTrace_prod_shiftAlg_mul_ofBraid {M p : ℕ} (o l : Fin p → ℕ)
    (ho : ∀ c, o c + l c ≤ M)
    (u : ∀ c, SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((s : K) - (s : K)⁻¹) (l c)) (β : BraidGroup M) :
    skeinTrace 1 v s M ((List.ofFn fun c => SkeinAlgebra.shiftAlg _ _ (o c) (ho c) (u c)).prod *
        SkeinAlgebra.ofBraid _ _ β) =
      circleValue v s ^ M * Induced.family (heckeParam v s) M
        ((List.ofFn fun c => slot _ _ M (o c) (skeinToHecke 1 s (l c) (u c))).prod *
          (crossHom s M β : Hk s M)) := by
  rw [skeinTrace_apply, map_mul, map_list_prod, List.map_ofFn, skeinToHecke_ofBraid,
    skeinBraidHom_one_eq_crossHom]
  simp only [Function.comp_def, skeinToHecke_shiftAlg]

/-- The first slot of a cable in the slots of the strands is the offset of the sizes. -/
theorem cableOffset_eq_offset {n : ℕ} (e : Fin n → ℕ) (sz : ℕ → ℕ) (hsz : ∀ a : Fin n, sz a = e a)
    (a : Fin n) : cableOffset e (Equiv.refl _) a = offset sz a := by
  rw [offset, ← Fin.sum_univ_eq_sum_range sz]
  exact Finset.sum_congr rfl fun k _ => (hsz _).symm

/-- The sum of the sizes of the strands is the offset after the last one. -/
theorem sum_eq_offset {n : ℕ} (e : Fin n → ℕ) (sz : ℕ → ℕ) (hsz : ∀ a : Fin n, sz a = e a) :
    ∑ a, e a = offset sz n := by
  rw [offset, ← Fin.sum_univ_eq_sum_range sz]
  exact Finset.sum_congr rfl fun k _ => (hsz _).symm

/-- **The skein trace of a cabled word.** -/
theorem skeinTrace_cableBraid {n M p : ℕ} (e : Fin n → ℕ) (hM : ∑ a, e a = M)
    (w : List (Fin (n - 1) × Bool)) (sz : ℕ → ℕ) (hsz : ∀ a : Fin n, sz a = e a)
    (f : Fin p → Fin n) (l : Fin p → ℕ)
    (ho : ∀ c, cableOffset e (Equiv.refl _) (f c) + l c ≤ M)
    (u : ∀ c, SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((s : K) - (s : K)⁻¹) (l c)) :
    skeinTrace 1 v s M
        ((List.ofFn fun c => SkeinAlgebra.shiftAlg _ _ (cableOffset e (Equiv.refl _) (f c)) (ho c)
            (u c)).prod *
          SkeinAlgebra.ofBraid _ _ (cableBraid e hM w (Equiv.refl _))) =
      circleValue v s ^ M * Induced.family (heckeParam v s) M
        ((List.ofFn fun c => slot _ _ M (offset sz (f c)) (skeinToHecke 1 s (l c) (u c))).prod *
          (crossHom s M (wordBraid M (w.map fun x => (x.1.val, x.2)) sz) : Hk s M)) := by
  rw [skeinTrace_prod_shiftAlg_mul_ofBraid v s _ l ho u,
    cableBraid_eq_wordBraid e hM w (Equiv.refl _) sz hsz]
  simp only [cableOffset_eq_offset e sz hsz]

end Cable

namespace Configuration.Bundled

open Cable

/-- A product in which the other factors are one is the product over the chosen places. -/
theorem prod_map_ite_one {α M : Type*} [Monoid M] (P : α → Prop) [DecidablePred P]
    (F : α → M) : ∀ L : List α,
      (L.map fun x => if P x then F x else 1).prod = ((L.filter (P ·)).map F).prod
  | [] => rfl
  | x :: L => by
    by_cases h : P x <;> simp [h, prod_map_ite_one P F L]

/-- **The skein trace of a cabled word with one decoration in a cable of every class is the value
of decorated bundles.** -/
theorem skeinTrace_eq_value {B : Bundled} (hB : B.IsValid) {w : List (Fin (B.k - 1) × Bool)}
    (hw : B.word = w.map fun x => (x.1.val, x.2)) {p : ℕ} (f : Fin p → Fin B.k)
    (hf : ∀ a : Fin B.k, ∃! c, B.lab (f c) = B.lab a)
    (u : ∀ c, SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((s : K) - (s : K)⁻¹) (B.size (B.lab (f c))))
    (D : ∀ c, Hk s (B.size c)) (hD : ∀ c, skeinToHecke 1 s _ (u c) = D (B.lab (f c)))
    {M : ℕ} (hM : ∑ a : Fin B.k, B.size (B.lab a) = M)
    (ho : ∀ c, cableOffset (fun a : Fin B.k => B.size (B.lab a)) (Equiv.refl _) (f c) +
      B.size (B.lab (f c)) ≤ M) :
    skeinTrace 1 v s M
        ((List.ofFn fun c => SkeinAlgebra.shiftAlg _ _
            (cableOffset (fun a : Fin B.k => B.size (B.lab a)) (Equiv.refl _) (f c)) (ho c)
              (u c)).prod *
          SkeinAlgebra.ofBraid _ _
            (cableBraid (fun a : Fin B.k => B.size (B.lab a)) hM w (Equiv.refl _))) =
      B.value s (circleValue v s) (heckeParam v s) M D B.classes := by
  classical
  set S := B.classes with hS
  have hmem : ∀ a : Fin B.k, B.lab a ∈ S := fun a =>
    Finset.mem_image_of_mem _ (Finset.mem_range.2 a.isLt)
  have hsz : ∀ a : Fin B.k, B.sizes S a = B.size (B.lab a) := fun a =>
    sizes_eq_size a.isLt (hmem a)
  have hstr : B.strands S = M := (sum_eq_offset _ _ hsz).symm.trans hM
  have hinj : Function.Injective fun c => B.lab (f c) := fun c d h => (hf (f c)).unique rfl h.symm
  let g : ℕ → ℕ := fun c => if h : ∃ d, B.lab (f d) = c then (f h.choose : ℕ) else 0
  have hgf : ∀ d, g (B.lab (f d)) = f d := fun d => by
    have h : ∃ d', B.lab (f d') = B.lab (f d) := ⟨d, rfl⟩
    show (if h : ∃ d', B.lab (f d') = B.lab (f d) then (f h.choose : ℕ) else 0) = _
    rw [dif_pos h]
    exact congrArg (fun c => (f c : ℕ)) (hinj h.choose_spec)
  have hg : ∀ c ∈ B.classes, c ∈ S → g c < B.k ∧ B.lab (g c) = c := fun c hc _ => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨d, hd, -⟩ := hf ⟨q, Finset.mem_range.1 hq⟩
    rw [← show B.lab (f d) = B.lab q from hd, hgf]
    exact ⟨(f d).isLt, rfl⟩
  rw [skeinTrace_cableBraid v s _ hM w (B.sizes S) hsz f _ ho u,
    ← valueAt_eq_value s _ _ hB hstr.le hg, valueAt, hstr, ← hw]
  congr 3
  set F : ℕ → Hk s M := fun q => slot _ _ M (offset (B.sizes S) q) (D (B.lab q)) with hF
  have hL : (List.ofFn fun c => slot _ _ M (offset (B.sizes S) (f c))
      (skeinToHecke 1 s _ (u c))) = (List.ofFn fun c => (f c : ℕ)).map F := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun c => by rw [hD c]; rfl)
  rw [hL, decoProdAt,
    prod_map_ite_one (fun q => B.lab q ∈ S ∧ g (B.lab q) = q) F (List.range B.k)]
  have hnd : (List.ofFn fun c => (f c : ℕ)).Nodup :=
    List.nodup_ofFn.2 fun c d h => hinj (congrArg B.lab h)
  refine List.Perm.prod_eq' (List.Perm.map _ ?_) ?_
  · refine (List.perm_ext_iff_of_nodup hnd (List.nodup_range.filter _)).2 fun q => ?_
    simp only [List.mem_ofFn, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨(f c).isLt, hmem (f c), hgf c⟩
    · rintro ⟨hq, -, hgq⟩
      obtain ⟨c, hc, -⟩ := hf ⟨q, hq⟩
      exact ⟨c, by rw [← hgq, ← show B.lab (f c) = B.lab q from hc, hgf]⟩
  · refine List.pairwise_map.2 (hnd.imp_of_mem fun {a b} ha hb hab => ?_)
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hb
    exact commute_slot_sizes s M hab (hsz (f c)) (hsz (f d)) _ _

end Configuration.Bundled

end LMOV
