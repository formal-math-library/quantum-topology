/-
Extending fields by gluing on a fixed field.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.GluedTerms
import Canon.Lemmas.FurtherProofs.BlobGluing.GluingMaps
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.ExtendedFields

/-!
# Gluing on a fixed field

Gluing on a fixed field is the map of blob complexes that extends all fields by it.

## Main results

* `FurtherProofs.BlobGluing.IsExtension.hom_eq_right`,
  `FurtherProofs.BlobGluing.IsExtension.hom_eq_left`.
-/

open Set PLBlob PLTopology SystemOfFields CategoryTheory MonoidalCategory Opposite SignedTuples
open FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

theorem mapSets_addTuple {R γ γ' L L' : Type*} [CommRing R] [LinearOrder γ] [LinearOrder γ']
    [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L'] (f : γ → γ') (s : L →ₗ[R] L')
    (z : Finset γ →₀ L) : ∀ {m : ℕ} (B : Fin m → γ), mapSets f s (addTuple R L B z) =
      addTuple R L' (fun i => f (B i)) (mapSets f s z)
  | 0, _ => rfl
  | _ + 1, B => by
    rw [addTuple_succ, addTuple_succ, mapSets_addPoint, mapSets_addTuple]

/-- A combination is moved by a map if its terms are moved and there are no others. -/
theorem eq_mapDomain {A B K : Type*} [AddCommMonoid K] {F : A →₀ K} {G : B →₀ K} {φ : A → B}
    {P : Set A} (hF : ∀ x, F x ≠ 0 → x ∈ P) (hφ : InjOn φ P) (h : ∀ x ∈ P, G (φ x) = F x)
    (h' : ∀ w, G w ≠ 0 → w ∈ φ '' P) : G = F.mapDomain φ := by
  classical
  ext w
  by_cases hw : w ∈ φ '' P
  · obtain ⟨x, hx, rfl⟩ := hw
    rw [h x hx,
      Finsupp.mapDomain_apply' P F (fun x hx => hF x (Finsupp.mem_support_iff.1 hx)) hφ hx]
  · rw [not_imp_comm.1 (h' w) hw, eq_comm]
    refine Finsupp.notMem_support_iff.1 fun h => hw ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
    exact ⟨x, hF x (Finsupp.mem_support_iff.1 hx), rfl⟩

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] {U : LocalRelations S K}
  {X X' W : Manifold (n + 1)}

theorem chainsToSets_gen {γ : Type*} [LinearOrder γ] (ν : γ ≃ Blob X) {C : Set (S.Field X.boundary)}
    {m : ℕ} (B : Fin m ↪ Blob X) {Q : Finset (Blob X)} (hB : entries B ⊆ Q)
    (y : (U.labels C).obj (op Q)) : chainsToSets U C ν m (gen (U.labels C) B hB y) =
      addTuple K _ (fun i => ν.symm (B i)) (Finsupp.single ∅ (toFields U C Q y)) :=
  toSets_gen ν.symm _ B hB y

theorem symm_push {i : X → W} (hi : IsPart i) (b : Blob X) :
    (names W).symm (b.push hi) = imageName hi ((names X).symm b) := by
  refine (imageName_eq hi (q := (names X).symm b) (q' := (names W).symm (b.push hi))
    (e := (b.pushHomeo hi).symm) (funext fun x => ?_)).symm
  refine (congrFun (Blob.map_comp_pushHomeo hi b) _).symm.trans ?_
  exact congrArg (b.push hi).map ((b.pushHomeo hi).apply_symm_apply x)

/-- Fields that are glued from the terms of a combination and a fixed field. -/
theorem eq_mapDomain_of_isExtension {i : X → W} {i' : X' → W} {b : S.Field X.boundary}
    {e : S.Field X'} {φ : S.Field X → S.Field W} (h : IsExtension S i b φ)
    (hφ : ∀ x, S.bd x = b → S.Restricts i' (φ x) e) (hW : ∀ w, w ∈ range i ∨ w ∈ range i')
    {F : S.Field X →₀ K} (hF : ∀ x, F x ≠ 0 → S.bd x = b) {G : S.Field W →₀ K}
    (hG : ∀ w x y, S.Restricts i w x → S.Restricts i' w y → G w = F x * Finsupp.single e 1 y)
    (hG' : ∀ w, G w ≠ 0 → ∃ x y, S.Restricts i w x ∧ S.Restricts i' w y) :
    G = F.mapDomain φ := by
  classical
  refine eq_mapDomain (P := {x | S.bd x = b}) hF (fun x hx y hy hxy => ?_) (fun x hx => ?_)
    fun w hw => ?_
  · exact S.restricts_unique (h.restricts x hx) (hxy ▸ h.restricts y hy)
  · rw [hG _ _ _ (h.restricts x hx) (hφ x hx), Finsupp.single_eq_same, mul_one]
  · obtain ⟨x, y, hx, hy⟩ := hG' w hw
    rw [hG w x y hx hy, mul_ne_zero_iff] at hw
    obtain rfl : e = y := by
      by_contra hne
      exact hw.2 (Finsupp.single_eq_of_ne' hne)
    exact ⟨x, hF x hw.1, eq_of_restricts₂ hW (h.restricts x (hF x hw.1)) (hφ x (hF x hw.1)) hx hy⟩

theorem toFields_diagram_ofIsEmpty {C' : Set (S.Field X'.boundary)} {e : S.Field X'}
    (he : S.bd e ∈ C') (B : Fin 0 ↪ Blob X') : toFields U C' (entries B)
      (U.diagram C' (entries B) e 0) = Finsupp.single e 1 := by
  have h := LocalRelations.isDiagram_of_bd_mem (U := U) B he 0
  have h0 : entries B = ∅ := by simp
  rw [h0] at h ⊢
  exact toFields_diagram_empty h

/-- **Gluing on a fixed field** at the right extends all fields by it. -/
theorem IsExtension.hom_eq_right {i : X → W} {i' : X' → W} {b : S.Field X.boundary}
    {C' : Set (S.Field X'.boundary)} {b'' : S.Field W.boundary}
    {m : U.blobComplex {b} ⊗ U.blobComplex C' ⟶ U.blobComplex {b''}} (hm : U.IsGluingMap i i' m)
    {e : S.Field X'} (he : S.bd e ∈ C') {φ : S.Field X → S.Field W} (h : IsExtension S i b φ)
    (hφ : ∀ x, S.bd x = b → S.Restricts i' (φ x) e) (hb : ∀ x, S.bd x = b → S.bd (φ x) = b'') :
    _ ◁ U.ofField C' e ≫ m = (ρ_ _).hom ≫ h.hom U hb := by
  refine (StatementNotions.ChainPairing.unit_right_iff _ _ _).2 fun {q} z => ?_
  obtain ⟨Z, u, u', hu, g, E, hE, hD, rfl, rfl, rfl⟩ := hm.exists_eq_comp
  suffices key : chainsToSets U {b''} (names W) q ∘ₗ
      (pairing (U.sum hu hE ≫ U.push g hD) (add_zero q)).flip (U.chain C' .ofIsEmpty e 0) =
        chainsToSets U {b''} (names W) q ∘ₗ ((h.hom U hb).f q).hom from
    chainsToSets_injective U {b''} (names W) q congr($key z)
  refine SignedTuples.hom_ext (V := U.labels {b}) (A := Finset (Names W) →₀ S.Field W →₀ K)
    fun B y => ?_
  refine ((congrArg (chainsToSets U _ _ q) ((congrArg ((U.push g hD).f q).hom (pairing_sum_gen hu hE
    (add_zero q) B subset_rfl y .ofIsEmpty subset_rfl _)).trans (push_gen g hD _ _ _))).trans
      (chainsToSets_gen _ _ _ _)).trans (Eq.trans ?_ ((h.chainsToSets_hom U hb q _).trans
        ((congrArg (mapSets _ _) (chainsToSets_gen _ _ _ _)).trans ((mapSets_addTuple _ _ _ _).trans
          (congrArg _ (mapSets_single_empty _ _ _))))).symm)
  congr 2
  · funext i
    rw [← symm_push]
    refine congrArg _ ?_
    have hi : i = places (add_zero q) (.inl i) := Fin.ext rfl
    rw [hi, Function.Embedding.trans_apply, append_places]
    exact Blob.push_push g.isPart_proj hu.isPart (B i)
  · refine eq_mapDomain_of_isExtension h hφ hm.mem_or_mem (fun x hx =>
      (bd_mem_of_toFields_ne_zero (U := U) (C := {b}) hx).1) (fun w x y hx hy => ?_) fun w hw => ?_
    · exact (toFields_glued hu hE g hD _ _ hx hy).trans
        (congrArg (_ * ·) congr($(toFields_diagram_ofIsEmpty he _) y))
    · obtain ⟨z, hz⟩ := exists_splits_of_toFields_ne_zero g hD hw
      obtain ⟨x, hx⟩ := S.exists_restricts_summand hu z
      obtain ⟨y, hy⟩ := S.exists_restricts_summand (IsSum.symm hu) z
      exact ⟨x, y, S.restricts_comp hz.restricts_proj hx, S.restricts_comp hz.restricts_proj hy⟩

/-- **Gluing on a fixed field** at the left extends all fields by it. -/
theorem IsExtension.hom_eq_left {i : X → W} {i' : X' → W} {b : S.Field X.boundary}
    {C' : Set (S.Field X'.boundary)} {b'' : S.Field W.boundary}
    {m : U.blobComplex C' ⊗ U.blobComplex {b} ⟶ U.blobComplex {b''}} (hm : U.IsGluingMap i' i m)
    {e : S.Field X'} (he : S.bd e ∈ C') {φ : S.Field X → S.Field W} (h : IsExtension S i b φ)
    (hφ : ∀ x, S.bd x = b → S.Restricts i' (φ x) e) (hb : ∀ x, S.bd x = b → S.bd (φ x) = b'') :
    U.ofField C' e ▷ _ ≫ m = (λ_ _).hom ≫ h.hom U hb := by
  refine (StatementNotions.ChainPairing.unit_left_iff _ _ _).2 fun {q} z => ?_
  obtain ⟨Z, u', u, hu, g, E, hE, hD, rfl, rfl, rfl⟩ := hm.exists_eq_comp
  suffices key : chainsToSets U {b''} (names W) q ∘ₗ
      pairing (U.sum hu hE ≫ U.push g hD) (zero_add q) (U.chain C' .ofIsEmpty e 0) =
        chainsToSets U {b''} (names W) q ∘ₗ ((h.hom U hb).f q).hom from
    chainsToSets_injective U {b''} (names W) q congr($key z)
  refine SignedTuples.hom_ext (V := U.labels {b}) (A := Finset (Names W) →₀ S.Field W →₀ K)
    fun B y => ?_
  refine ((congrArg (chainsToSets U _ _ q) ((congrArg ((U.push g hD).f q).hom (pairing_sum_gen hu hE
    (zero_add q) .ofIsEmpty subset_rfl _ B subset_rfl y)).trans (push_gen g hD _ _ _))).trans
      (chainsToSets_gen _ _ _ _)).trans (Eq.trans ?_ ((h.chainsToSets_hom U hb q _).trans
        ((congrArg (mapSets _ _) (chainsToSets_gen _ _ _ _)).trans ((mapSets_addTuple _ _ _ _).trans
          (congrArg _ (mapSets_single_empty _ _ _))))).symm)
  congr 2
  · funext i
    rw [← symm_push]
    refine congrArg _ ?_
    have hi : i = places (zero_add q) (.inr i) := Fin.ext (zero_add i.1).symm
    conv_lhs => rw [hi, Function.Embedding.trans_apply, append_places]
    exact Blob.push_push g.isPart_proj (IsSum.symm hu).isPart (B i)
  · refine eq_mapDomain_of_isExtension h hφ (fun w => (hm.mem_or_mem w).symm) (fun x hx =>
      (bd_mem_of_toFields_ne_zero (U := U) (C := {b}) hx).1) (fun w x y hx hy => ?_) fun w hw => ?_
    · exact (toFields_glued hu hE g hD _ _ hy hx).trans ((mul_comm _ _).trans
        (congrArg (_ * ·) congr($(toFields_diagram_ofIsEmpty he _) y)))
    · obtain ⟨z, hz⟩ := exists_splits_of_toFields_ne_zero g hD hw
      obtain ⟨y, hy⟩ := S.exists_restricts_summand hu z
      obtain ⟨x, hx⟩ := S.exists_restricts_summand (IsSum.symm hu) z
      exact ⟨x, y, S.restricts_comp hz.restricts_proj hx, S.restricts_comp hz.restricts_proj hy⟩

end FurtherProofs.BlobGluing
