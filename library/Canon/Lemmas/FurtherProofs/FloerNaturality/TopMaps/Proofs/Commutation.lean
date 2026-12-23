/-
Changes of the lower and of the upper circles commute.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Composition

/-!
# Changes of the lower and of the upper circles commute

For two families of lower circles and two families of upper circles the triangle maps of a change of
the lower circles and of a change of the upper circles commute up to homotopy: both composites are
products with the two top generators, on different sides.

## Main results

* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_outer`: cycles in the outer corners.
* `FurtherProofs.FloerNaturality.IsSideSetting.comp_comm`: the square.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity
open FloerTheory.TriangleEdges (cornerSum cornerSum_of_neg)
open FloerAnalysis.FlavourLevels (restrictCoeff convolve RespectsBlock IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l o : Fin N} {m : Fin D.k}
  {f : Flavour}

section Outer

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
  {H : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ → ZMod 2}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hil : i ≠ l) (hjo : j ≠ o) (hio : i ≠ o)
  (hH : IsAssociator m J K₁ K₂ K₃ K₄ H) (hK₁ : Δ.IsRegularFamily p J i j l K₁)
  (hK₂ : Δ.IsRegularFamily p J i l o K₂) (hK₃ : Δ.IsRegularFamily p J j l o K₃)
  (hK₄ : Δ.IsRegularFamily p J i j o K₄) {S : Set (D.Generator j l)} {S' : Set (D.Generator i o)}

include hij hjl hlo hil hjo hio hH hK₁ hK₂ hK₃ hK₄

/-- **Cycles in the first and in the last corner** give maps that commute up to homotopy. -/
theorem areHomotopicCoefficients_outer (hS : RespectsBlock (discs m (J j l)) S S)
    (hS' : RespectsBlock (discs m (J i o)) S' S') (t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (ht : ∀ x' (k : ℤ), k ≤ 0 → t.sum (fun x r => r * discs m (J i j) x.1 x' ((x.2 : ℤ) - k)) = 0)
    (hu : ∀ z' (k : ℤ), k ≤ 0 → u.sum (fun z r => r * discs m (J l o) z.1 z' ((z.2 : ℤ) - k)) = 0)
    (hanti : ∀ y ∈ S, ∀ x ∈ t.support, ∀ z ∈ u.support, ∀ v ∈ S',
      HasRectangleAntichain x.1 y z.1 v)
    (hfin : (-1 : ℤ) ∈ f.levels → ∀ y ∈ S, ∀ x ∈ t.support, ∀ z ∈ u.support, ∀ v ∈ S',
      {n | H x.1 y z.1 v n ≠ 0}.Finite) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J j l)) S S)
      (restrictCoeff (discs m (J i o)) S' S')
      (restrictCoeff (convolve (leftProduct m K₁ t) (rightProduct m K₂ u)) S S')
      (restrictCoeff (convolve (rightProduct m K₃ u) (leftProduct m K₄ t)) S S') := by
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i o hio).finite_generator
  refine areHomotopicCoefficients_restrict (h := cornersSum t u fun y x z v => H x y z v) hS hS' ?_
    fun y hy v hv n => hH.convolve_outer hij hjl hlo hil hjo hio hK₁ hK₂ hK₃ hK₄ t u ht hu
      (fun x hx z hz => hanti y hy x hx z hz v hv) n
  refine HasFlavour.cornerSum (t := fun (y : S) x (v : S') => cornerSum
    (fun (y : S) z (v : S') => H x y z v) u y v) t (fun y x v n hn => cornerSum_of_neg
      (fun y z v n hn => hH.of_neg x y.1 z v.1 hn) u y v hn) fun hm y v x hx => ?_
  exact (HasFlavour.cornerSum (f := f) (t := fun (y : S) z (v : S') => H x.1 y z v) u
    (fun y z v n hn => hH.of_neg x.1 y.1 z v.1 hn)
    fun hm y v z hz => hfin hm y y.2 x hx z hz v v.2).finite hm y v

end Outer

section Face

variable {n : ℕ} {e : Fin n → Fin N} (he : Function.Injective e) (hn : 2 ≤ n)

/-- The periodic domains of some families of a face. -/
theorem mem_blockDomains_of_face {T : Set (Fin n)} {T' : Set (Fin N)} (h : ∀ a ∈ T, e a ∈ T')
    {P : D.Surface → ℤ} (hP : P ∈ blockDomains (D.face e he hn) T) : P ∈ blockDomains D T' :=
  AddSubgroup.closure_mono (by
    rintro P ⟨a, ha, b, hb, hab, hP⟩
    exact ⟨e a, h a ha, e b, h b hb, he.ne hab, hP⟩) hP

/-- **A guard** against sums of periodic domains is one of every face that contains the families. -/
theorem hasDomainGuard_face {W : Set D.Surface} {T T' : Set (Fin N)} {T₁ T₂ : Set (Fin n)}
    (h₁ : ∀ a ∈ T₁, e a ∈ T) (h₂ : ∀ a ∈ T₂, e a ∈ T') {i j : Fin n}
    {S : Set (D.Generator (e i) (e j))}
    (hS : HasDomainGuard D (blockDomains D T ⊔ blockDomains D T') W S) :
    HasDomainGuard (i := i) (j := j) (D.face e he hn)
      (blockDomains (D.face e he hn) T₁ ⊔ blockDomains (D.face e he hn) T₂) W S := by
  intro x hx φ m g P hP hμ hg hgW hle
  have hsub : ⋃ a, familySet (D.face e he hn).curve a ⊆ ⋃ a, familySet D.curve a :=
    iUnion_subset fun a => subset_iUnion (familySet D.curve) (e a)
  have hPD : P ∈ blockDomains D T ⊔ blockDomains D T' := by
    obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := AddSubgroup.mem_sup.1 hP
    exact add_mem (AddSubgroup.mem_sup_left (mem_blockDomains_of_face he hn h₁ hP₁))
      (AddSubgroup.mem_sup_right (mem_blockDomains_of_face he hn h₂ hP₂))
  exact forall_of_dense hg (sup_le (blockDomains_mono (subset_univ _))
    (blockDomains_mono (subset_univ _)) hP) (R := (· = m)) D.dense_compl_curves
    (hS x hx φ m g P hPD hμ hg hgW fun p hp => hle p fun h => hp (hsub h))

end Face

namespace IsSideSetting

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (D.Generator a b)}
  (H : IsSideSetting D m f T T' S) {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o} {hjl : j ≠ l}
  {hlo : l ≠ o} {hjo : j ≠ o} {P P' R V : D.PathOn}
include H

/-- **Changes of the lower and of the upper circles commute.** -/
theorem comp_comm (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (ho : o ∈ T')
    (hR : Δ.IsRegularPath 3 j l hjl R) (hP' : Δ.IsRegularPath 3 i l hil P')
    (hP : Δ.IsRegularPath 3 j o hjo P) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {φ' : (S j o × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i o × f.levels →₀ ZMod 2)}
    {ψ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S j o × f.levels →₀ ZMod 2)}
    {ψ' : (S i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i o × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij R P' φ) (hφ' : IsLowerMap Δ m f hij P V φ')
    (hψ : IsUpperMap Δ m f hlo R P ψ) (hψ' : IsUpperMap Δ m f hlo P' V ψ') :
    AreHomotopicAt m R V (ψ' ∘ₗ φ) (φ' ∘ₗ ψ) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair l o hlo).finite_generator
  have := (D.pair j o hjo).finite_generator
  have := (D.pair i o hio).finite_generator
  obtain ⟨Q₁, hQ₁⟩ := exists_regularPath Δ hij
  obtain ⟨Q₂, hQ₂⟩ := exists_regularPath Δ hlo
  obtain ⟨t, ht⟩ := H.lower.exists_isTopGenerator H.one hij hi hj hQ₁
  obtain ⟨u, hu⟩ := H.upper.exists_isTopGenerator H.one hlo hl ho hQ₂
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo Q₁ P' V R Q₂ P
  obtain ⟨K₁, hK₁⟩ := exists_regularFamily hQ₁ hR hP'
  obtain ⟨K₂, hK₂⟩ := exists_regularFamily hP' hQ₂ hV
  obtain ⟨K₃, hK₃⟩ := exists_regularFamily hR hQ₂ hP
  obtain ⟨K₄, hK₄⟩ := exists_regularFamily hQ₁ hP hV
  have H₁ := H.product_lower Δ hi hj hl hij
  have H₂ := H.product_upper Δ hi hl ho hlo
  have H₃ := H.product_upper Δ hj hl ho hlo
  have H₄ := H.product_lower Δ hi hj ho hij
  have e : AreHomotopicCoefficients f (restrictCoeff (discs m (J j l)) (S j l) (S j l))
      (restrictCoeff (discs m (J i o)) (S i o) (S i o))
      (restrictCoeff (convolve (leftProduct m K₁ t) (rightProduct m K₂ u)) (S j l) (S i o))
      (restrictCoeff (convolve (rightProduct m K₃ u) (leftProduct m K₄ t)) (S j l) (S i o)) := by
    have he := injective_vec hij hjl hlo hil hjo hio
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have h13 : (1 : Fin 4) ≠ 3 := by decide
    have h03 : (0 : Fin 4) ≠ 3 := by decide
    have hT₁ : ∀ a ∈ ({0, 1} : Set (Fin 4)), ![i, j, l, o] a ∈ T := by
      rintro a (rfl | rfl)
      exacts [hi, hj]
    have hT₂ : ∀ a ∈ ({2, 3} : Set (Fin 4)), ![i, j, l, o] a ∈ T' := by
      rintro a (rfl | rfl)
      exacts [hl, ho]
    obtain ⟨A, hA⟩ := exists_isAssociator_face H.one m hij hjl hlo hil hjo hio hQ₁ hP' hV hR hP hQ₂
      hK₁ hK₂ hK₃ hK₄
    have hloop : ∀ (y : D.Generator j l) (v : D.Generator i o), ∀ x ∈ t.support, ∀ z ∈ u.support,
        DifferByLoops (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3)
          (blockDomains (D.face _ he (by norm_num)) {0, 1} ⊔
            blockDomains (D.face _ he (by norm_num)) {2, 3}) x.1 y z.1 v := fun y v x hx z hz =>
      differByLoops_outer (D := D.face _ he (by norm_num)) H.one m h01 h12 h23 h03 h02 h13
        (IsBlock.face he (by norm_num) H.lower.isBlock (image_subset_iff.2 hT₁)) (by simp) (by simp)
        (IsBlock.face he (by norm_num) H.upper.isBlock (image_subset_iff.2 hT₂)) (by simp) (by simp)
        (mem_torsionGenerators_of_isTopGenerator ht x hx)
        (mem_torsionGenerators_of_isTopGenerator hu z hz)
    exact areHomotopicCoefficients_outer (D := D.face _ he (by norm_num))
      (Δ := Δ.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) h01 h12 h23 h02 h13 h03
      hA hK₁ hK₂ hK₃ hK₄ (respectsBlock_discs hjl H₁.snd.closed m (J j l))
      (respectsBlock_discs hio H₂.top.closed m (J i o)) t u
      (sum_discs_of_isTopGenerator H₁.fst H.one hQ₁ ht)
      (sum_discs_of_isTopGenerator H₂.snd H.one hQ₂ hu)
      (fun y _ x hx z hz v hv => HasDomainGuard.hasRectangleAntichain hv (hloop y v x hx z hz)
        (hasDomainGuard_face he (by norm_num) hT₁ hT₂ (i := 0) (j := 3) (H.guard i hi o ho)))
      fun hf y _ x hx z hz v hv => hA.finite_setOf_ne_zero (Δ.face _ he (by norm_num)) h01 h12 h23
        h03 fun R R' n n' hμ hμ' hn hn' hle => HasDomainGuard.rectangle_winding_eq
          (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) hv
          (hloop y v x hx z hz) hμ hμ' (hasDomainGuard_face he (by norm_num) hT₁ hT₂ (i := 0)
            (j := 3) (H.strong hf i hi o ho)) m hle hn hn'
  have hA := isLowerMap_leftProduct (S₂ := S j l) (S₃ := S i l) (f := f) hij hjl hK₁ ht hQ₁
  have hB := isUpperMap_rightProduct (S₁ := S i l) (S₃ := S i o) (f := f) hil hlo hK₂ hu hQ₂
  have hA' := isUpperMap_rightProduct (S₁ := S j l) (S₃ := S j o) (f := f) hjl hlo hK₃ hu hQ₂
  have hB' := isLowerMap_leftProduct (S₂ := S j o) (S₃ := S i o) (f := f) hij hjo hK₄ ht hQ₁
  have fA := hasFlavour_leftProduct hK₁ ht H₁
  have fB := hasFlavour_rightProduct hK₂ hu H₂
  have fA' := hasFlavour_rightProduct hK₃ hu H₃
  have fB' := hasFlavour_leftProduct hK₄ ht H₄
  have key : AreHomotopicAt m (J j l) (J i o)
      (levelMap (restrictCoeff (rightProduct m K₂ u) (S i l) (S i o)) f.levels ∘ₗ
        levelMap (restrictCoeff (leftProduct m K₁ t) (S j l) (S i l)) f.levels)
      (levelMap (restrictCoeff (leftProduct m K₄ t) (S j o) (S i o)) f.levels ∘ₗ
        levelMap (restrictCoeff (rightProduct m K₃ u) (S j l) (S j o)) f.levels) := by
    refine ⟨(hB.areHomotopicAt H₂ hP' hV hB).1.comp (hA.areHomotopicAt H₁ hR hP' hA).1,
      (hB'.areHomotopicAt H₄ hP hV hB').1.comp (hA'.areHomotopicAt H₃ hR hP hA').1, ?_⟩
    have r : RespectsBlock (leftProduct m K₁ t) (S j l) (S i l) :=
      respectsBlock_leftProduct (H.matches_lower hi hj hl hij) K₁
        (mem_torsionGenerators_of_isTopGenerator ht)
    have r' := respectsBlock_rightProduct (H.matches_upper hj hl ho hlo) K₃
      (mem_torsionGenerators_of_isTopGenerator hu)
    rw [fA.levelMap_comp fB, fA'.levelMap_comp fB', FlavourLevels.convolve_restrictCoeff r,
      FlavourLevels.convolve_restrictCoeff r']
    have fC := fA'.convolve fB'
    rw [FlavourLevels.convolve_restrictCoeff r'] at fC
    exact e.exists_sub_eq fC (H₁.snd.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H.one hR)
      (H₂.top.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H.one hV)
  exact ((hψ'.areHomotopicAt H₂ hP' hV hB).comp (hφ.areHomotopicAt H₁ hR hP' hA)).trans
    (key.trans ((hB'.areHomotopicAt H₄ hP hV hφ').comp (hA'.areHomotopicAt H₃ hR hP hψ)))

end IsSideSetting

end FurtherProofs.FloerNaturality
