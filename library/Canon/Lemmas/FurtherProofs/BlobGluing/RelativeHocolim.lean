/-
Homotopy colimits of diagrams of subcomplexes, relative to a smaller subcomplex.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.RelativeRows
import Canon.Lemmas.FieldTheoryResults.BlobGluing.Hocolim
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Homotopy colimits of diagrams of subcomplexes, relative to a smaller subcomplex

The map of a cocone out of the homotopy colimit is a quasi-isomorphism if its legs are injective
and the chains on increasing lists of points, with coefficients in the images at the first point,
are exact after restriction to a subcomplex `G` of the target into which relative cycles can be
moved.  They are exact if there are cone points, which may depend on the cycle.

## Main results

* `FurtherProofs.BlobGluing.exists_listDiff_eq_of_parts`: exactness from cone points.
* `FurtherProofs.BlobGluing.quasiIso_hocolimDesc_of_parts`: the criterion.
-/

open CategoryTheory Limits HomologicalComplex₂ ChainFactorization FieldTheoryResults.BlobGluing

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

open ListChains

section Lists

variable {R : Type*} [CommRing R] {P : Type} {B : Type w} [AddCommGroup B] [Module R B]

/-- Mapping the coefficients commutes with the differential. -/
theorem listDiff_mapRange {A : Type*} [AddCommGroup A] [Module R A] (φ : B →ₗ[R] A)
    (y : List P →₀ B) : listDiff (R := R) (Finsupp.mapRange.linearMap φ y) =
      Finsupp.mapRange.linearMap φ (listDiff (R := R) y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' h h' => simp only [map_add, h, h']
  | single l b =>
    induction l generalizing b with
    | nil => simp [diffOne]
    | cons a l ih =>
      have hc : ∀ y : List P →₀ B, Finsupp.mapRange.linearMap φ (consPoint (R := R) a y) =
          consPoint (R := R) a (Finsupp.mapRange.linearMap φ y) := fun y => by
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add y y' h h' => simp only [map_add, h, h']
        | single l b => simp
      simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        listDiff_single] at ih hc ⊢
      simp only [diffOne, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [Finsupp.mapRange_sub (map_sub φ), Finsupp.mapRange_single, hc, ← ih]

/-- Coefficients in a submodule stay there. -/
theorem listDiff_apply_mem {G : Submodule R B} {z : List P →₀ B} (hz : ∀ l, z l ∈ G)
    (l : List P) : listDiff (R := R) z l ∈ G := by
  have h := congr($(listDiff_mapRange (R := R) G.mkQ z) l)
  rw [show Finsupp.mapRange.linearMap G.mkQ z = 0 from Finsupp.ext fun l =>
    (Submodule.Quotient.mk_eq_zero G).2 (hz l), map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero G).1 h.symm

variable [Preorder P] (V : P → Submodule R B)

/-- Admissible chains with coefficients in a submodule. -/
theorem mem_admissible_inf {G : Submodule R B} {n : ℕ} {z : List P →₀ B} :
    z ∈ admissible (fun x => V x ⊓ G) (n + 1) ↔ z ∈ admissible V (n + 1) ∧ ∀ l, z l ∈ G := by
  simp only [mem_admissible, ← forall_and]
  refine forall_congr' fun l => ?_
  unfold allowed
  split_ifs with h
  · match l, h with
    | a :: l, _ => exact Iff.rfl
  · exact ⟨fun h => ⟨h, (Submodule.mem_bot R).1 h ▸ zero_mem G⟩, And.left⟩

/-- **Cone contraction.** If the coefficients of a cycle are finite sums of parts, each with a
monotone map below the identity and below a point such that the part is allowed at this point and
at the moved first points, then the cycle bounds an admissible chain. -/
theorem exists_listDiff_eq_of_parts {I : Type*} (π : I → B →ₗ[R] B) (s : I → P) (g : I → P → P)
    (hg : ∀ e, Monotone (g e)) (hgid : ∀ e x, g e x ≤ x) (hgs : ∀ e x, g e x ≤ s e) {n : ℕ}
    {z : List P →₀ B} (hz : z ∈ admissible V n) (hd : listDiff (R := R) z = 0)
    (hsum : ∀ l, ∃ E : Finset I, (∀ e ∉ E, π e (z l) = 0) ∧ ∑ e ∈ E, π e (z l) = z l)
    (htop : ∀ e l, π e (z l) ∈ V (s e)) (hV : ∀ e l, ∀ a ∈ l.head?, π e (z l) ∈ V (g e a)) :
    ∃ w ∈ admissible V (n + 1), listDiff (R := R) w = z := by
  classical
  choose E hE hEsum using hsum
  let T := z.support.biUnion E
  let part : I → (List P →₀ B) →ₗ[R] (List P →₀ B) := fun e => Finsupp.mapRange.linearMap (π e)
  have hpart : ∑ e ∈ T, part e z = z := by
    refine Finsupp.ext fun l => ?_
    simp only [Finsupp.finsetSum_apply, part, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_apply]
    by_cases hl : l ∈ z.support
    · rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem E hl) fun e _ he => hE l e he]
      exact hEsum l
    · simp [Finsupp.notMem_support_iff.1 hl]
  refine ⟨∑ e ∈ T, contract (R := R) (g e) (s e) (part e z), Submodule.sum_mem _ fun e _ => ?_, ?_⟩
  · rw [← Finsupp.sum_single (part e z), Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun l hl => ?_
    simp only [part, Finsupp.mapRange.linearMap_apply, Finsupp.mem_support_iff,
      Finsupp.mapRange_apply] at hl ⊢
    have hzl := (mem_admissible V).1 hz l
    unfold allowed at hzl
    split_ifs at hzl with hcond
    · exact contract_single_mem V (hg e) (hgid e) (hgs e) hcond.1 hcond.2 (hV e l) (htop e l)
    · exact absurd (by rw [(Submodule.mem_bot R).1 hzl, map_zero]) hl
  · conv_rhs => rw [← hpart]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := listDiff_contract (R := R) (g e) (s e) (part e z)
    rwa [listDiff_mapRange, hd, map_zero, map_zero, add_zero] at this

end Lists

variable {P : Type} [Preorder P] {K : Type w} [CommRing K]
  {F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (c : Cocone F)

/-- The internal differential goes to that of the coefficients. -/
theorem toListChains_d₁ {q q' m : ℕ} (z : sequenceTerm F m q) :
    toListChains c q' m (((sequenceBicomplex F).d q q').f m z) =
      Finsupp.mapRange.linearMap (c.pt.d q q').hom (toListChains c q m z) := by
  have e : (∐ fun σ : Fin (m + 1) →o P => F.obj (σ 0)).d q q' ≫ toListChains c q' m =
      toListChains c q m ≫ ModuleCat.ofHom (Finsupp.mapRange.linearMap (c.pt.d q q').hom) := by
    refine sequenceTerm_hom_ext q fun σ => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    have h1 : sequenceIncl F σ q ≫ (∐ fun σ : Fin (m + 1) →o P => F.obj (σ 0)).d q q' =
        (F.obj (σ 0)).d q q' ≫ sequenceIncl F σ q' := HomologicalComplex.Hom.comm _ q q'
    show toListChains c q' m ((sequenceIncl F σ q ≫
        (∐ fun σ : Fin (m + 1) →o P => F.obj (σ 0)).d q q') y) =
      Finsupp.mapRange.linearMap (c.pt.d q q').hom (toListChains c q m (sequenceIncl F σ q y))
    rw [h1, toListChains_incl]
    refine (toListChains_incl c q' σ _).trans ?_
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    exact congrArg _ congr($((c.ι.app (σ 0)).comm q q') y).symm
  exact congr($e z)

/-- `toListChains` as a map of linear maps on the bicomplex. -/
def rowChains (q m : ℕ) : ((sequenceBicomplex F).X q).X m →ₗ[K] (List P →₀ c.pt.X q) :=
  (toListChains c q m).hom

/-- **Diagrams of subcomplexes.** The map of a cocone out of the homotopy colimit is a
quasi-isomorphism if the legs are injective, relative cycles of the target and of the legs can be
moved into a subcomplex `G`, and admissible cycles of lists with coefficients in `G` bound. -/
theorem quasiIso_hocolimDesc_of_parts (hinj : ∀ x q, Function.Injective ((c.ι.app x).f q))
    (G : ∀ q, Submodule K (c.pt.X q)) (hG : ∀ q, ∀ b ∈ G (q + 1), c.pt.d (q + 1) q b ∈ G q)
    (hC : ∀ q (b : c.pt.X q), c.pt.d q (q - 1) b ∈ G (q - 1) →
      ∃ w, b - c.pt.d (q + 1) q w ∈ G q)
    (hF : ∀ x q, ∀ b ∈ legRange c q x, c.pt.d q (q - 1) b ∈ G (q - 1) →
      ∃ w ∈ legRange c (q + 1) x, b - c.pt.d (q + 1) q w ∈ G q)
    (hrow : ∀ q n, ∀ z ∈ admissible (fun x => legRange c q x ⊓ G q) n, (∀ l, z l ∈ G q) →
      listDiff (R := K) z = 0 →
        ∃ w ∈ admissible (fun x => legRange c q x ⊓ G q) (n + 1), listDiff (R := K) w = z) :
    QuasiIso (hocolimDesc c) := by
  let L := fun q m => rowChains c q m
  have hd₁ : ∀ q q' m z, L q' m (((sequenceBicomplex F).d q q').f m z) =
      Finsupp.mapRange.linearMap (c.pt.d q q').hom (L q m z) := fun q q' m z => toListChains_d₁ c z
  have hd₂ : ∀ q m z, L q m (((sequenceBicomplex F).X q).d (m + 1) m z) =
      listDiff (R := K) (L q (m + 1) z) := fun q m z => toListChains_d c q z
  have hmem : ∀ q m z, L q m z ∈ admissible (legRange c q) (m + 1) := fun q m z =>
    toListChains_mem c q z
  have hex : ∀ q m, ∀ w ∈ admissible (legRange c q) (m + 1), ∃ z, L q m z = w := fun q m w hw =>
    exists_toListChains_eq c q hw
  have hLinj : ∀ q m, Function.Injective (L q m) := fun q m =>
    toListChains_injective c q fun x => hinj x q
  have haug : ∀ q z, listDiff (R := K) (L q 0 z) =
      Finsupp.single [] (rowAugmentation (hocolimDesc c) q z) := fun q z =>
    (listDiff_toListChains_zero c q z).trans
      (congrArg (Finsupp.single []) congr($(ιTotal_zero_hocolimDesc c q) z).symm)
  let S : ∀ q m, Submodule K (((sequenceBicomplex F).X q).X m) := fun q m =>
    ⨅ l, (G q).comap (Finsupp.lapply l ∘ₗ L q m)
  have hS : ∀ q m z, z ∈ S q m ↔ ∀ l, L q m z l ∈ G q := fun q m z => by
    simp [S, Submodule.mem_iInf]
  refine quasiIso_of_exact_parts (S := S) (hocolimDesc c) (fun q m z hz => ?_)
    (fun q m z hz => ?_) (ιTotal_hocolimDesc c) (fun q m z hzG hz => ?_) (fun q z hzG hz => ?_) G
    (fun q m z hz => ?_) hC (fun q z hz => ?_) fun q b hb => ?_
  · exact (hS _ _ _).2 fun l => by rw [hd₁]; exact hG q _ ((hS _ _ _).1 hz l)
  · exact (hS _ _ _).2 fun l => by rw [hd₂]; exact listDiff_apply_mem ((hS _ _ _).1 hz) l
  · obtain ⟨w, hw, hwz⟩ := hrow q (m + 2) (L q (m + 1) z)
      ((mem_admissible_inf _).2 ⟨hmem q (m + 1) z, (hS _ _ _).1 hzG⟩) ((hS _ _ _).1 hzG)
      (by rw [← hd₂, hz, map_zero])
    obtain ⟨hw, hwG⟩ := (mem_admissible_inf _).1 hw
    obtain ⟨v, rfl⟩ := hex q (m + 2) w hw
    exact ⟨v, (hS _ _ _).2 hwG, hLinj q (m + 1) ((hd₂ q (m + 1) v).trans hwz)⟩
  · obtain ⟨w, hw, hwz⟩ := hrow q 1 (L q 0 z)
      ((mem_admissible_inf _).2 ⟨hmem q 0 z, (hS _ _ _).1 hzG⟩) ((hS _ _ _).1 hzG)
      (by rw [haug, hz, Finsupp.single_zero])
    obtain ⟨hw, hwG⟩ := (mem_admissible_inf _).1 hw
    obtain ⟨v, rfl⟩ := hex q 1 w hw
    exact ⟨v, (hS _ _ _).2 hwG, hLinj q 0 ((hd₂ q 0 v).trans hwz)⟩
  · have hW : ∀ l, ∃ w ∈ allowed (legRange c (q + 1)) (m + 1) l,
        L q m z l - c.pt.d (q + 1) q w ∈ G q ∧ (L q m z l = 0 → w = 0) := fun l => by
      by_cases h0 : L q m z l = 0
      · exact ⟨0, zero_mem _, by rw [h0, map_zero, sub_zero]; exact zero_mem _, fun _ => rfl⟩
      have hd := (hS _ _ _).1 hz l
      rw [hd₁] at hd
      have hl := (mem_admissible _).1 (hmem q m z) l
      unfold allowed at hl ⊢
      split_ifs at hl ⊢ with hcond
      · match l, hcond, hl with
        | a :: l, _, hl =>
          obtain ⟨w, hw, hwG⟩ := hF a q _ hl hd
          exact ⟨w, hw, hwG, fun h => absurd h h0⟩
      · exact absurd ((Submodule.mem_bot K).1 hl) h0
    choose W hWa hWG hW0 using hW
    obtain ⟨v, hv⟩ := hex (q + 1) m
      (Finsupp.onFinset (L q m z).support W fun l h => Finsupp.mem_support_iff.2 (mt (hW0 l) h))
      ((mem_admissible _).2 hWa)
    refine ⟨v, (hS _ _ _).2 fun l => ?_⟩
    rw [map_sub, hd₁, hv]
    exact hWG l
  · have h := listDiff_apply_mem ((hS _ _ _).1 hz) []
    rwa [haug, Finsupp.single_eq_same] at h
  · obtain ⟨w, hw, hwb⟩ := hrow q 0 (Finsupp.single [] b)
      (single_mem_admissible _ (by simp [allowed])) (fun l => by
        classical
        rw [Finsupp.single_apply]
        split_ifs
        · exact hb
        · exact zero_mem _) (by simp [diffOne])
    obtain ⟨hw, hwG⟩ := (mem_admissible_inf _).1 hw
    obtain ⟨v, rfl⟩ := hex q 0 w hw
    exact ⟨v, (hS _ _ _).2 hwG, Finsupp.single_injective [] ((haug q v).symm.trans hwb)⟩

end FurtherProofs.BlobGluing

end
