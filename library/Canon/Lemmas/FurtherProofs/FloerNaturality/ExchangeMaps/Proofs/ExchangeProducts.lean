/-
Lemmas only: products of top generators, one of them of related families.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopTransfer
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TriangleDegrees
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.TorsionSides

/-!
# Products of top generators with one of related families

A change from one system of circles to another one that makes with it a connected sum of copies of
`S¹ × S²` has a top generator.  Its product with a top generator of related families is a top
generator: the product with the latter is a homotopy equivalence that keeps the degree.

## Main results

* `FurtherProofs.FloerNaturality.IsHalfSetting.hasTopProduct_upper`,
  `FurtherProofs.FloerNaturality.IsHalfSetting.hasTopProduct_lower`.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles rightProduct leftProduct
  triangles_of_neg)
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree)
open FloerAnalysis.FlavourLevels (restrictCoeff ofBlock RespectsBlock isSummable_of_finite)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Chains of a set of generators** go to chains of a set that contains all ends of the map. -/
theorem levelMap_ofBlock_of_mem {R G G' : Type*} [CommRing R] [Finite G'] {c : G → G' → ℤ → R}
    {S : Set G} {S' : Set G'} {L : Set ℤ} (h : ∀ x ∈ S, ∀ v n, c x v n ≠ 0 → v ∈ S')
    (hfin : ∀ x ∈ S, ∀ v ∈ S', {n | c x v n ≠ 0}.Finite) (u : S × L →₀ R) :
    levelMap c L (ofBlock S L u) = ofBlock S' L (levelMap (restrictCoeff c S S') L u) := by
  classical
  let f : G → G' → ℤ → R := fun x => if x ∈ S then c x else 0
  have hf : ∀ x ∈ S, f x = c x := fun x hx => if_pos hx
  have hx : ∀ {x v n}, f x v n ≠ 0 → x ∈ S := fun {x v n} hne => by
    by_contra hx
    exact hne (congrFun₂ (if_neg hx : f x = 0) v n)
  have hfb : RespectsBlock f S S' := fun x v n hne =>
    ⟨fun hx => h x hx v n (hf x hx ▸ hne), fun _ => hx hne⟩
  have hfs : FlavourLevels.IsSummable f L := isSummable_of_finite (fun x v => by
    by_cases hxv : x ∈ S ∧ v ∈ S'
    · exact hf x hxv.1 ▸ hfin x hxv.1 v hxv.2
    · exact finite_empty.subset fun n hne => hxv ⟨hx hne, (hfb x v n hne).1 (hx hne)⟩) _
  have e : restrictCoeff f S S' = restrictCoeff c S S' :=
    funext₂ fun x v => congrFun (hf x x.2) v
  rw [← e, ← FlavourLevels.levelMap_ofBlock hfb hfs]
  refine (levelMap_congr fun p hp => ?_).symm
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
  exact hf _ q.1.2

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {T : Set (Fin N)} {i j l : Fin N}

section Product

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} (h : IsSide D m T) (hk : D.k = 1)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {J : Fin N → Fin N → D.PathOn}
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K)
  (hil' : HasOneTorsionClass D m i l) {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t)
  (hu : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) u)
include h hk hij hjl hil hK hil' ht hu

/-- **A product with a top generator of related upper families** is a top generator when the
product with it is a homotopy equivalence. -/
theorem isTopGenerator_product_right (hj : j ∈ T) (hl : l ∈ T)
    (hQ : Δ.IsRegularPath 3 j l hjl (J j l))
    (hinv : ∀ φ : (torsionGenerators D m i j × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × Flavour.minus.levels →₀ ZMod 2),
        IsUpperMap Δ m .minus hjl (J i j) (J i l) φ →
          HasInverseAt (f := .minus) m (J i j) (J i l) φ) :
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) (J i l)
      (levelMap (rightProduct m K u) (Iic 0) t) := by
  have := (D.pair i l hil).finite_generator
  obtain ⟨δ, hδ, hδ'⟩ := exists_hasProductDegree
  have hdu := degree_of_isTopGenerator hδ h hk hjl hj hl hQ hu
  have key : ∀ x ∈ torsionGenerators D m i j, ∀ v n, rightProduct m K u x v n ≠ 0 → 0 ≤ n ∧
      v ∈ torsionGenerators D m i l ∧
        δ (D.pair i l hil) v = δ (D.pair i j hij) x + 0 + 2 * n := fun x hx v n hne => by
    obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hne' := right_ne_zero_of_mul hne
    obtain ⟨ψ, hμ, hn⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero hne'
    have hy' := mem_torsionGenerators_of_isTopGenerator hu y hy
    have e := degree_of_triangle_right hδ' hk m hij hjl hil ψ hμ hn (h.isBlock j hj l hl)
      hx hy'
    have e' := hdu (⟨y.1, hy'⟩, y.2) (by
      rw [Finsupp.mem_support_iff] at hy ⊢
      exact hy)
    have h0 := mem_Iic.1 y.2.2
    refine ⟨?_, (mem_torsionGenerators_iff hk m hij hjl hil h.isBlock hj hl hy' ψ).1 hx, ?_⟩
    · by_contra! hn
      exact hne' (triangles_of_neg hK m _ _ _ (by omega))
    · push_cast at e e' ⊢
      linarith
  have hfin : ∀ x ∈ torsionGenerators D m i j, ∀ v ∈ torsionGenerators D m i l,
      {n | rightProduct m K u x v n ≠ 0}.Finite := fun x hx v _ =>
    Set.Subsingleton.finite fun n hn n' hn' => by
      have e := (key x hx v n hn).2.2.symm.trans (key x hx v n' hn').2.2
      have : (n : ℚ) = n' := by linarith
      exact_mod_cast this
  rw [← ofBlock_torsionPart hij ht, levelMap_ofBlock_of_mem
    (fun x hx v n hne => (key x hx v n hne).2.1) hfin]
  exact isTopGenerator_of_hasHomotopyInverse hδ hk hij hil hil' (fun x v n hn => by
    by_contra hne
    exact hn.not_ge (key x.1 x.2 v.1 n hne).1) (fun x v n hne => (key x.1 x.2 v.1 n hne).2.2)
    (hinv _ (isUpperMap_rightProduct hij hjl hK hu hQ)) ht

/-- **A product with a top generator of related lower families** is a top generator when the
product with it is a homotopy equivalence. -/
theorem isTopGenerator_product_left (hi : i ∈ T) (hj : j ∈ T)
    (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (hinv : ∀ φ : (torsionGenerators D m j l × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × Flavour.minus.levels →₀ ZMod 2),
        IsLowerMap Δ m .minus hij (J j l) (J i l) φ →
          HasInverseAt (f := .minus) m (J j l) (J i l) φ) :
    IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) (J i l)
      (levelMap (rightProduct m K u) (Iic 0) t) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨δ, hδ, hδ'⟩ := exists_hasProductDegree
  have hswap : levelMap (leftProduct m K t) (Iic 0) u = levelMap (rightProduct m K u) (Iic 0) t :=
    levelMap_cornerSum_swap (c := triangles m K) t u fun x hx y hy v =>
      Set.Subsingleton.finite fun n hn n' hn' => by
        have hx' := mem_torsionGenerators_of_isTopGenerator ht x hx
        have hy' := mem_torsionGenerators_of_isTopGenerator hu y hy
        obtain ⟨ψ, hμ, h₁⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero hn
        obtain ⟨ψ', hμ', h₁'⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero hn'
        have hv := (mem_torsionGenerators_iff_lower hk m hij hjl hil h.isBlock hi hj hx' ψ).1 hy'
        have e := (degree_of_triangle_left hδ' hk m hij hjl hil ψ hμ h₁ hδ (h.isBlock i hi j hj) hx'
          hy' hv).symm.trans (degree_of_triangle_left hδ' hk m hij hjl hil ψ' hμ' h₁' hδ
            (h.isBlock i hi j hj) hx' hy' hv)
        have : (n : ℚ) = n' := by
          push_cast at e
          linarith
        exact_mod_cast this
  have hdt := degree_of_isTopGenerator hδ h hk hij hi hj hP ht
  have key : ∀ y ∈ torsionGenerators D m j l, ∀ v n, leftProduct m K t y v n ≠ 0 → 0 ≤ n ∧
      v ∈ torsionGenerators D m i l ∧
        δ (D.pair i l hil) v = δ (D.pair j l hjl) y + 0 + 2 * n := fun y hy v n hne => by
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hne' := right_ne_zero_of_mul hne
    obtain ⟨ψ, hμ, hn⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero hne'
    have hx' := mem_torsionGenerators_of_isTopGenerator ht x hx
    have hv := (mem_torsionGenerators_iff_lower hk m hij hjl hil h.isBlock hi hj hx' ψ).1 hy
    have e := degree_of_triangle_left hδ' hk m hij hjl hil ψ hμ hn hδ (h.isBlock i hi j hj) hx' hy
      hv
    have e' := hdt (⟨x.1, hx'⟩, x.2) (by
      rw [Finsupp.mem_support_iff] at hx ⊢
      exact hx)
    have h0 := mem_Iic.1 x.2.2
    refine ⟨?_, hv, ?_⟩
    · by_contra! hn
      exact hne' (triangles_of_neg hK m _ _ _ (by omega))
    · push_cast at e e' ⊢
      linarith
  have hfin : ∀ y ∈ torsionGenerators D m j l, ∀ v ∈ torsionGenerators D m i l,
      {n | leftProduct m K t y v n ≠ 0}.Finite := fun y hy v _ =>
    Set.Subsingleton.finite fun n hn n' hn' => by
      have e := (key y hy v n hn).2.2.symm.trans (key y hy v n' hn').2.2
      have : (n : ℚ) = n' := by linarith
      exact_mod_cast this
  rw [← hswap, ← ofBlock_torsionPart hjl hu, levelMap_ofBlock_of_mem
    (fun y hy v n hne => (key y hy v n hne).2.1) hfin]
  exact isTopGenerator_of_hasHomotopyInverse hδ hk hjl hil hil' (fun y v n hn => by
    by_contra hne
    exact hn.not_ge (key y.1 y.2 v.1 n hne).1) (fun y v n hne => (key y.1 y.2 v.1 n hne).2.2)
    (hinv _ (isLowerMap_leftProduct hij hjl hK ht hP)) hu

end Product

namespace IsHalfSetting

/-- Triangles with a torsion corner of related upper families keep torsion. -/
theorem matchesAlong (H : IsHalfSetting D m .minus i T (torsionGenerators D m i)) (hj : j ∈ T)
    (hl : l ∈ T) (hjl : j ≠ l) : ∀ y ∈ torsionGenerators D m j l,
      MatchesAlong y (torsionGenerators D m i j) (torsionGenerators D m i l) :=
  fun _ hy _ _ ⟨ψ⟩ => mem_torsionGenerators_iff H.one m (H.ne j hj) hjl (H.ne l hl) H.side.isBlock
    hj hl hy ψ

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D}

/-- **A change of the upper circles** takes top generators to top generators. -/
theorem hasTopProduct_upper (H : IsHalfSetting D m .minus i T (torsionGenerators D m i))
    (hj : j ∈ T) (hl : l ∈ T) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (h : HasOneTorsionClass D m i l) {P : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P t) :
    HasTopProduct Δ m hij hjl hil := by
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  obtain ⟨R, hR⟩ := exists_regularPath Δ hil
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨u, hu⟩ := H.side.exists_isTopGenerator H.one hjl hj hl hQ
  have e₁ := trianglePaths_fst (i := i) (l := l) P Q R hjl
  have e₂ := trianglePaths_snd (i := i) (l := l) P Q R hij
  have e₃ := trianglePaths_top (i := i) (l := l) P Q R
  refine ⟨P, Q, R, K, t, u, hP, hQ, hR, hK, ht, hu, ?_⟩
  have := isTopGenerator_product_right H.side H.one hij hjl hil hK h (e₁.symm ▸ ht) (e₂.symm ▸ hu)
    hj hl (e₂.symm ▸ hQ) fun φ hφ => by
      rw [e₁, e₃] at hφ ⊢
      exact H.hasInverseAt_upper hj hl (H.matchesAlong hj hl hjl) hP hR hφ
  rwa [e₃] at this

/-- **A change of the lower circles** takes top generators to top generators. -/
theorem hasTopProduct_lower
    (H : IsHalfSetting D m .minus l T fun b => swapSet (torsionGenerators D m b l))
    (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (h : HasOneTorsionClass D m i l) {Q : D.PathOn} (hQ : Δ.IsRegularPath 3 j l hjl Q)
    {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hu : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) Q u) :
    HasTopProduct Δ m hij hjl hil := by
  obtain ⟨P, hP⟩ := exists_regularPath Δ hij
  obtain ⟨R, hR⟩ := exists_regularPath Δ hil
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨t, ht⟩ := H.side.exists_isTopGenerator H.one hij hi hj hP
  have e₁ := trianglePaths_fst (i := i) (l := l) P Q R hjl
  have e₂ := trianglePaths_snd (i := i) (l := l) P Q R hij
  have e₃ := trianglePaths_top (i := i) (l := l) P Q R
  refine ⟨P, Q, R, K, t, u, hP, hQ, hR, hK, ht, hu, ?_⟩
  have := isTopGenerator_product_left H.side H.one hij hjl hil hK h (e₁.symm ▸ ht) (e₂.symm ▸ hu)
    hi hj (e₁.symm ▸ hP) fun φ hφ => by
      rw [e₂, e₃] at hφ ⊢
      exact H.hasInverseAt_lower hi hj (fun y hy x v ⟨ψ⟩ => (mem_torsionGenerators_iff_lower H.one m
        hij hjl hil H.side.isBlock hi hj hy (rotateClass (rotateClass ψ))).symm) hQ hR hφ
  rwa [e₃] at this

end IsHalfSetting

end FurtherProofs.FloerNaturality
