/-
Products of Floer classes that are not zero do not depend on the analytic data.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.Basic
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedData
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Families

/-!
# Products that are not zero, and the data

Whether three families of an admissible multi-diagram with one basepoint have a product that is not
zero can be decided with any analytic data, any regular paths at the vertices and any regular family
over the triangle: two families over the same paths have homotopic triangle maps, the path at a
vertex is changed by an isomorphism of complexes, and two data have regular paths in common.

## Main results

* `FurtherProofs.ContactClass.HasNonzeroProduct.isNonzeroProduct`: all data, paths and families.
* `FurtherProofs.ContactClass.hasNonzeroProduct_face_iff`: three families of a face.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold
open FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed PlusPath)
open scoped ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.ContactClass

/-- The inverse of an isomorphism of hat complexes keeps the chains on a set of generators that is
closed under classes of discs. -/
theorem support_subset_of_isHatIso {E : PointedDiagram} {J J' : PlusPath E}
    {Φ : (E.Generator →₀ ZMod 2) →ₗ[ZMod 2] (E.Generator →₀ ZMod 2)} (hΦ : IsHatIso E J J' Φ)
    {S : Set E.Generator} (hS : IsClassClosed E S) {x : E.Generator →₀ ZMod 2}
    (hx : ((Φ x).support : Set _) ⊆ S) : (x.support : Set _) ⊆ S := by
  classical
  have key : ∀ {U : Set E.Generator}, IsClassClosed E U → ∀ {v : E.Generator →₀ ZMod 2},
      v ∈ Finsupp.supported (ZMod 2) (ZMod 2) U → Φ v ∈ Finsupp.supported (ZMod 2) (ZMod 2) U := by
    intro U hU v hv
    rw [Finsupp.supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
    | mem _ hv =>
      obtain ⟨a, ha, rfl⟩ := hv
      refine (Finsupp.mem_supported _ _).2 fun b hb => ?_
      obtain ⟨φ, -⟩ := hΦ.degree a b (Finsupp.mem_support_iff.1 hb)
      exact (hU a b ⟨φ⟩).1 ha
  have hc : IsClassClosed E Sᶜ := fun a b h => not_congr (hS a b h)
  have hsum := Finsupp.filter_add_filter_not x (· ∈ S)
  have h₁ : x.filter (· ∈ S) ∈ Finsupp.supported (ZMod 2) (ZMod 2) S :=
    (Finsupp.mem_supported _ _).2 fun a ha => by
      simp only [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at ha
      exact ha.2
  have h₂ : x.filter (¬ · ∈ S) ∈ Finsupp.supported (ZMod 2) (ZMod 2) Sᶜ :=
    (Finsupp.mem_supported _ _).2 fun a ha => by
      simp only [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at ha
      exact ha.2
  have h0 : Φ (x.filter (¬ · ∈ S)) = 0 := by
    have h : Φ (x.filter (¬ · ∈ S)) = Φ x - Φ (x.filter (· ∈ S)) := by
      rw [eq_sub_iff_add_eq', ← map_add, hsum]
    refine Submodule.disjoint_def.1 (Finsupp.disjoint_supported_supported (disjoint_compl_right
      (a := S))) _ ?_ (key hc h₂)
    rw [h]
    exact sub_mem ((Finsupp.mem_supported _ _).2 hx) (key hS h₁)
  have h0' : x.filter (¬ · ∈ S) = 0 := hΦ.bijective.1 (h0.trans (map_zero Φ).symm)
  rw [← hsum, h0', add_zero]
  exact (Finsupp.mem_supported _ _).1 h₁

variable {N : ℕ} {D : MultiDiagram N} [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ Δ' : MultiAnalyticData D}
  {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {P Q R P' Q' R' : D.PathOn}
  {K K' : D.FamilyOn} {S : Set (D.Generator i j)}

/-- **Any two regular families** over the triangle decide whether there is a product that is not
zero. -/
theorem IsNonzeroProduct.of_isFamilyOver (hD : D.IsAdmissible) (hP : Δ.IsRegularPath 3 i j hij P)
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    (hK : IsFamilyOver Δ i j l P Q R K) (hK' : IsFamilyOver Δ i j l P Q R K')
    (h : IsNonzeroProduct hij hjl hil P Q R K S) : IsNonzeroProduct hij hjl hil P Q R K' S := by
  obtain ⟨x, z, hx, hx0, hz0, hxz⟩ := h
  refine ⟨x, z, hx, hx0, hz0, fun h => hxz ?_⟩
  have he := injective_vec₃ hij hjl hil
  have := triangleMap_sub_mem_range (Δ.face _ he (by norm_num)) (by norm_num : (2 : ℝ≥0∞) < 3)
    ENNReal.ofNat_ne_top (isAdmissible_face hD he (by norm_num))
    (isRegularPath_cornerPaths Δ hij hjl hil hP hQ hR) (i := 0) (j := 1) (l := 2) (by decide)
    (by decide) hK hK' hx0 hz0
  exact (Submodule.sub_mem_iff_left _ h).1 this

variable (hk : D.k = 1) (hD : D.IsAdmissible) (hS : IsClassClosed (D.pair i j hij) S)
include hk hD hS

/-- **Other paths** at the vertices. -/
theorem IsNonzeroProduct.exists_of_isRegularPath (hP : Δ.IsRegularPath 3 i j hij P)
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    (hP' : Δ.IsRegularPath 3 i j hij P') (hQ' : Δ.IsRegularPath 3 j l hjl Q')
    (hR' : Δ.IsRegularPath 3 i l hil R') (hK : IsFamilyOver Δ i j l P Q R K)
    (h : IsNonzeroProduct hij hjl hil P Q R K S) :
    ∃ K', IsFamilyOver Δ i j l P' Q' R' K' ∧ IsNonzeroProduct hij hjl hil P' Q' R' K' S := by
  obtain ⟨x, z, hx, hx0, hz0, hxz⟩ := h
  obtain ⟨K₁, Φ₁, hK₁, hΦ₁, e₁⟩ := exists_isFamilyOver_fst hk hD hij hjl hil hP hQ hR hK hP'
  obtain ⟨K₂, Φ₂, hK₂, hΦ₂, e₂⟩ := exists_isFamilyOver_snd hk hD hij hjl hil hP' hQ hR hK₁ hQ'
  obtain ⟨K₃, Φ₃, hK₃, hΦ₃, e₃⟩ := exists_isFamilyOver_top hk hD hij hjl hil hP' hQ' hR hK₂ hR'
  obtain ⟨x, rfl⟩ := hΦ₁.bijective.2 x
  obtain ⟨z, rfl⟩ := hΦ₂.bijective.2 z
  refine ⟨K₃, hK₃, x, z, support_subset_of_isHatIso hΦ₁ hS hx, hΦ₁.bijective.1 ?_,
    hΦ₂.bijective.1 ?_, ?_⟩
  · rw [hΦ₁.comm, hx0, map_zero]
  · rw [hΦ₂.comm, hz0, map_zero]
  · rintro ⟨v, hv⟩
    obtain ⟨v, rfl⟩ := hΦ₃.bijective.2 v
    rw [e₃, e₂, e₁, ← hΦ₃.comm] at hv
    exact hxz ⟨v, hΦ₃.bijective.1 hv⟩

/-- **Products that are not zero do not depend on the data**, the paths at the vertices and the
family over the triangle. -/
theorem HasNonzeroProduct.isNonzeroProduct (h : HasNonzeroProduct D i j l S)
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hR : Δ.IsRegularPath 3 i l hil R) (hK : IsFamilyOver Δ i j l P Q R K) :
    IsNonzeroProduct hij hjl hil P Q R K S := by
  obtain ⟨_, _, _, Δ₀, P₀, Q₀, R₀, K₀, hP₀, hQ₀, hR₀, hK₀, h₀⟩ := h
  obtain ⟨A, hA, hA'⟩ := exists_isRegularPath_common Δ₀ Δ hij
  obtain ⟨B, hB, hB'⟩ := exists_isRegularPath_common Δ₀ Δ hjl
  obtain ⟨C, hC, hC'⟩ := exists_isRegularPath_common Δ₀ Δ hil
  obtain ⟨K₁, hK₁, h₁⟩ := h₀.exists_of_isRegularPath hk hD hS hP₀ hQ₀ hR₀ hA hB hC hK₀
  obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ hij hjl hil hA' hB' hC'
  have h₂ := (iff_of_isFamilyOver (W := fun K => IsNonzeroProduct hij hjl hil A B C K S)
    (fun _ _ _ a b c d e f => f.of_isFamilyOver hD a b c d e) hA hB hC hA' hB' hC' hK₁ hK₂).1 h₁
  obtain ⟨K₃, hK₃, h₃⟩ := h₂.exists_of_isRegularPath hk hD hS hA' hB' hC' hP hQ hR hK₂
  exact h₃.of_isFamilyOver hD hP hQ hR hK₃ hK

omit hk hD hS in
/-- Three families of a face have a product that is not zero exactly when they have one in the
multi-diagram. -/
theorem hasNonzeroProduct_face_iff {n : ℕ} {e : Fin n → Fin N} (he : Injective e) (hn : 2 ≤ n)
    {a b c : Fin n} (hk : D.k = 1) (hD : D.IsAdmissible) (hab : a ≠ b)
    {S : Set (D.Generator (e a) (e b))}
    (hS : IsClassClosed (D.pair (e a) (e b) (he.ne hab)) S) :
    HasNonzeroProduct (D.face e he hn) a b c S ↔ HasNonzeroProduct D (e a) (e b) (e c) S := by
  obtain ⟨Δ⟩ := D.nonempty_multiAnalyticData
  constructor <;> intro h
  · obtain ⟨-, hbc, hac, -⟩ := id h
    obtain ⟨P, hP⟩ := exists_regularPath Δ (he.ne hab)
    obtain ⟨Q, hQ⟩ := exists_regularPath Δ (he.ne hbc)
    obtain ⟨R, hR⟩ := exists_regularPath Δ (he.ne hac)
    obtain ⟨K, hK⟩ := IsBlock.exists_isFamilyOver Δ (he.ne hab) (he.ne hbc) (he.ne hac) hP hQ hR
    exact ⟨_, _, _, Δ, P, Q, R, K, hP, hQ, hR, hK, h.isNonzeroProduct (Δ := Δ.face e he hn)
      (hij := hab) (hjl := hbc) (hil := hac) hk (isAdmissible_face hD he hn) hS
      ((isRegularPath_face he hn hab).2 hP) ((isRegularPath_face he hn hbc).2 hQ)
      ((isRegularPath_face he hn hac).2 hR) hK⟩
  · obtain ⟨-, hbc, hac, -⟩ := id h
    have hbc := ne_of_apply_ne e hbc
    have hac := ne_of_apply_ne e hac
    obtain ⟨P, hP⟩ := exists_regularPath Δ (he.ne hab)
    obtain ⟨Q, hQ⟩ := exists_regularPath Δ (he.ne hbc)
    obtain ⟨R, hR⟩ := exists_regularPath Δ (he.ne hac)
    obtain ⟨K, hK⟩ := IsBlock.exists_isFamilyOver Δ (he.ne hab) (he.ne hbc) (he.ne hac) hP hQ hR
    have := h.isNonzeroProduct hk hD hS hP hQ hR hK
    exact ⟨hab, hbc, hac, Δ.face e he hn, P, Q, R, K, (isRegularPath_face he hn hab).2 hP,
      (isRegularPath_face he hn hbc).2 hQ, (isRegularPath_face he hn hac).2 hR, hK, this⟩

end FurtherProofs.ContactClass

end
