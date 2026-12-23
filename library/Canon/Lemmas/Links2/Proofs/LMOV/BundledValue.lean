import Canon.Lemmas.Homfly.Annulus.MulClosure
import Canon.Lemmas.Homfly.Satellite.Assembly
import Canon.Lemmas.Homfly.Satellite.TubeUnique
import Canon.Lemmas.LMOV.Cable.Evaluation
import Canon.Lemmas.LMOV.Cable.LinkWord
import Canon.Lemmas.LMOV.Cable.SkeinValue
import Canon.Lemmas.LMOV.Configuration.Kink
import Canon.Lemmas.Links2.Proofs.Homfly.ClosureValue
import Canon.Lemmas.Links2.Proofs.Homfly.PlaneValue
import Canon.Published2.HomflySatellite

/-!
# Decorated bundles of strands as satellites

The proofs on the invariants of Labastida, Mariño, Ooguri and Vafa evaluate a labelled word whose
strands are replaced by bundles, decorated by elements of Hecke algebras.  If the labels are the
components of the closed braid of the word, the value is the official Homfly satellite invariant of
this closed braid, with the closures of the decorations as patterns.

## Main results

* `isValue_iff_eq_value`: the agreement.
-/

open HeckeAlgebraB Homfly Set LMOV LMOV.Cable LMOV.Configuration LMOV.Congruence
open Braid (BraidGroup strandPerm cableOffset)
open scoped Manifold

noncomputable section

namespace Published2.Links.LMOV

variable {K : Type*} [Field K] {v s : Kˣ} {B : Bundled} {p N : ℕ}
  {w : List (Fin (B.k - 1) × Bool)} {f : Fin p → Fin B.k}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) p}

/-- The same combination of braids, with the number of strands written differently. -/
private theorem exists_cast {z : K} {l m : ℕ} (h : m = l) (u : MonoidAlgebra K (BraidGroup l)) :
    ∃ u' : MonoidAlgebra K (BraidGroup m),
      Annulus.closureLin 1 v z m u' = Annulus.closureLin 1 v z l u ∧
      ∀ N o, slot _ _ N o (crossClass s m u') = slot _ _ N o (crossClass s l u) := by
  subst h
  exact ⟨u, rfl, fun _ _ => rfl⟩

/-- Positions with the same label lie on the same strand of the closed braid. -/
private theorem sameCycle_of_lab_eq (hB : B.IsValid) (hw : B.word = natWord w) {x y : Fin B.k}
    (h : B.lab x = B.lab y) : (strandPerm w).SameCycle x y := by
  have hpow : ∀ (i : ℤ) (x : Fin B.k),
      (wordPerm B.word ^ i) (x : ℕ) = ((strandPerm w ^ (-i)) x : Fin B.k) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro x
      obtain ⟨y, rfl⟩ := (strandPerm w).surjective x
      rw [zpow_add_one, Equiv.Perm.mul_apply, hw, wordPerm_natWord_strandPerm, ← hw, ih,
        neg_add, ← sub_eq_add_neg, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
        Equiv.symm_apply_apply]
    | pred i ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2
        (show (x : ℕ) = wordPerm B.word (strandPerm w x : Fin B.k) by
          rw [hw, wordPerm_natWord_strandPerm]), ih, neg_sub, sub_neg_eq_add, add_comm,
        zpow_add_one, Equiv.Perm.mul_apply, neg_neg]
  obtain ⟨i, hi⟩ := hB.sameCycle x x.2 y y.2 h
  exact ⟨-i, Fin.ext ((hpow i x).symm.trans hi)⟩

/-- Let the strands of the word `w` be labelled by the components of its closed braid `L`, and let
the component `i` start in the slot `f i`.  For a set `S` of labels, place the closure of the
combination of braids `a c` along the component with the label `c` if `c` is in `S`, and the empty
link along the other components.  The official satellite invariant of `L`, framed vertically, with
these patterns is the value of the bundles of the labels in `S` with the classes of the `a c` as
decorations; every element of the Hecke algebra is such a class.  The parameters are `x = 1`, `v`
and `s - s⁻¹` for units `v`, `s` of a field with `s² ≠ 1` and `v² ≠ 1`. -/
theorem isValue_iff_eq_value (hs : IsUnit ((s : K) - (s : K)⁻¹)) (hv : (v : K) ^ 2 ≠ 1)
    (hB : B.IsValid) (hw : B.word = natWord w) (hL : Braid.IsClosedBraidFrom w f L)
    (S : Finset ℕ) (hN : B.strands S ≤ N) (a : ∀ c, MonoidAlgebra K (BraidGroup (B.size c)))
    {y : K} :
    HomflySatellite.IsValue 1 v ((s : K) - (s : K)⁻¹)
      (Braid.upright L (Braid.IsClosedBraid.isBraided ⟨f, hL⟩))
      (fun i => if B.lab (f i) ∈ S then Annulus.closureLin 1 v _ _ (a (B.lab (f i)))
        else ClosedSkein.mk 1 v _ (ClosedLink.empty _)) y ↔
    y = B.value s (HomflyClosure.circleValue v s)
      (s * (v : K)⁻¹ / HomflyClosure.circleValue v s) N (fun c => crossClass s _ (a c)) S := by
  set Q : Fin p → ClosedSkein Annulus.region 1 v ((s : K) - (s : K)⁻¹) := fun i =>
    if B.lab (f i) ∈ S then Annulus.closureLin 1 v _ _ (a (B.lab (f i)))
      else ClosedSkein.mk 1 v _ (ClosedLink.empty _) with hQ
  obtain ⟨E, hE⟩ := exists_isTubularFamily
    (Braid.upright L (Braid.IsClosedBraid.isBraided ⟨f, hL⟩))
  have key : planeValue 1 v hs (ClosedSkein.pushMap hE.isEmbeddingFamily 1 v _ Q) =
      B.value s (HomflyClosure.circleValue v s) (s * (v : K)⁻¹ / HomflyClosure.circleValue v s) N
        (fun c => crossClass s _ (a c)) S := by
    classical
    have hlab : ∀ x : Fin B.k, B.lab (strandPerm w x) = B.lab x := fun x => by
      have h := hB.lab_perm (strandPerm w x) (strandPerm w x).2
      rw [hw, wordPerm_natWord_strandPerm] at h
      exact h.symm
    have hdec : ∀ i, ∃ u : MonoidAlgebra K (BraidGroup (B.sizes S (f i))),
        Q i = Annulus.closureLin 1 v _ _ u ∧ ∀ N o, slot _ _ N o (crossClass s _ u) =
          if B.lab (f i) ∈ S then slot _ _ N o (crossClass s _ (a (B.lab (f i)))) else 1 := by
      intro i
      by_cases h : B.lab (f i) ∈ S
      · obtain ⟨u, hu, hu'⟩ := exists_cast (v := v) (s := s) (z := (s : K) - (s : K)⁻¹)
          (Bundled.sizes_eq_size (f i).2 h) (a (B.lab (f i)))
        exact ⟨u, by rw [hQ, hu]; exact if_pos h, fun N o => by rw [hu', if_pos h]⟩
      · obtain ⟨u, hu, hu'⟩ := exists_cast (v := v) (s := s) (z := (s : K) - (s : K)⁻¹)
          (show B.sizes S (f i) = 0 from if_neg fun h' => h h'.2) (MonoidAlgebra.single 1 1)
        refine ⟨u, ?_, fun N o => ?_⟩
        · rw [hQ, hu, Annulus.closureLin_single, one_smul, Annulus.braidClosure_zero]
          exact if_neg h
        · rw [hu', crossClass_single, map_one, one_smul, Units.val_one, if_neg h,
            Bundled.slot_one_eq]
    choose u hu hu' using hdec
    have hM : ∑ x : Fin B.k, B.sizes S x = B.strands S := sum_eq_offset _ _ fun _ => rfl
    have hper : ∀ x : Fin B.k, B.sizes S (strandPerm w x) = B.sizes S x := fun x => by
      simp only [Bundled.sizes, hlab, Fin.is_lt, true_and]
    rw [show Q = fun i => Annulus.closureLin 1 v _ _ (u i) from funext hu,
      apply_satellite_eq_skeinTrace 1 v s hs rfl hv _ (planeValue_mk 1 v hs) hE hL (.refl _)
      (fun x => B.sizes S x) hper hM _ (fun _ => rfl) u fun i => Braid.cableOffset_add_le hM _ _,
      skeinTrace_cableBraid v s _ hM w (B.sizes S) (fun _ => rfl)]
    simp only [skeinToHecke_one_braidSkeinClass, hu']
    have hcyc : ∀ i x, (strandPerm w).SameCycle (f i) x → B.lab (f i) = B.lab x := by
      rintro i x h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hlab, ih]
    have hinj : Function.Injective fun i => B.lab (f i) := fun i j h =>
      (hL.1 (f j)).unique (sameCycle_of_lab_eq hB hw h) (.refl _ _)
    let g : ℕ → ℕ := fun c => if h : ∃ i, B.lab (f i) = c then (f h.choose : ℕ) else 0
    have hgf : ∀ i, g (B.lab (f i)) = f i := fun i => by
      have h : ∃ j, B.lab (f j) = B.lab (f i) := ⟨i, rfl⟩
      exact (dif_pos h).trans (congrArg (fun i => (f i : ℕ)) (hinj h.choose_spec))
    have hg : ∀ c ∈ B.classes, c ∈ S → g c < B.k ∧ B.lab (g c) = c := fun c hc _ => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨i, hi, -⟩ := hL.1 ⟨q, Finset.mem_range.1 hq⟩
      rw [← show B.lab (f i) = B.lab q from hcyc i _ hi, hgf]
      exact ⟨(f i).2, rfl⟩
    rw [← Homfly.heckeParam_eq, Bundled.value_eq_value_of_le _ _ hB.isWordOn hN S le_rfl,
      ← Bundled.valueAt_eq_value s _ _ hB le_rfl hg, Bundled.valueAt, hw]
    refine congrArg₂ (· * ·) rfl (congrArg _ (congrArg₂ (· * ·) ?_ rfl))
    set F : ℕ → Hk s (B.strands S) := fun q => if B.lab q ∈ S then
      slot _ _ _ (offset (B.sizes S) q) (crossClass s _ (a (B.lab q))) else 1 with hF
    have hR : B.decoProdAt s (B.strands S) S g (fun c => crossClass s _ (a c)) =
        (((List.range B.k).filter fun q => g (B.lab q) = q).map F).prod := by
      rw [← Bundled.prod_map_ite_one, Bundled.decoProdAt]
      refine congrArg _ (List.map_congr_left fun q _ => ?_)
      by_cases h : B.lab q ∈ S <;> simp [hF, h]
    have hnd : (List.ofFn fun i => (f i : ℕ)).Nodup :=
      List.nodup_ofFn.2 fun i j h => hinj (congrArg B.lab h)
    have hLF : (List.ofFn fun i => F (f i)) = (List.ofFn fun i => (f i : ℕ)).map F := by
      rw [List.map_ofFn]
      rfl
    rw [hR, hLF]
    refine List.Perm.prod_eq' (List.Perm.map _ ?_) ?_
    · refine (List.perm_ext_iff_of_nodup hnd (List.nodup_range.filter _)).2 fun q => ?_
      simp only [List.mem_ofFn, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(f i).2, hgf i⟩
      · rintro ⟨hq, hgq⟩
        obtain ⟨i, hi, -⟩ := hL.1 ⟨q, hq⟩
        exact ⟨i, by rw [← hgq, ← show B.lab (f i) = B.lab q from hcyc i _ hi, hgf]⟩
    · refine List.pairwise_map.2 (hnd.imp_of_mem fun {x y} hx hy hxy => ?_)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      by_cases hi : B.lab (f i) ∈ S
      · by_cases hj : B.lab (f j) ∈ S
        · simp only [hF, if_pos hi, if_pos hj]
          exact Bundled.commute_slot_sizes s _ hxy (Bundled.sizes_eq_size (f i).2 hi)
            (Bundled.sizes_eq_size (f j).2 hj) _ _
        · simp only [hF, if_neg hj]
          exact Commute.one_right _
      · simp only [hF, if_neg hi]
        exact Commute.one_left _
  constructor
  · rintro ⟨X, hX, E', hE', rfl⟩
    obtain rfl := (Homfly.isFramedHomflyPolynomial_iff 1 v hs).1 hX
    rw [hE'.pushMap_eq hE, key]
  · rintro rfl
    exact ⟨_, (Homfly.isFramedHomflyPolynomial_iff 1 v hs).2 rfl, E, hE, key⟩

end Published2.Links.LMOV
