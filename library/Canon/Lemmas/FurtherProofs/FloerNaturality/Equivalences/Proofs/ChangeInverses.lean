/-
Changes of the upper or lower circles are homotopy equivalences.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.AddedTranslate
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.LowerTranslates
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.SmallerData
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.TopProduct

/-!
# Changes of circles are homotopy equivalences

The triangle map of a change of circles, followed by that of a change to a small translate of the
first circles, is the map of the translate, which has an inverse.  So the map of every change has
inverses on both sides (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 9).

## Main definitions

* `FurtherProofs.FloerNaturality.forgetFamily`: data without the last family.
* `FurtherProofs.FloerNaturality.IsTranslatePair`: small translates with related generators.

## Main results

* `FurtherProofs.FloerNaturality.IsHalfSetting.hasInverseAt_upper`,
  `FurtherProofs.FloerNaturality.IsHalfSetting.hasInverseAt_lower`: one family and related ones.
* `FurtherProofs.FloerNaturality.IsSideSetting.hasInverseAt_upper`,
  `FurtherProofs.FloerNaturality.IsSideSetting.hasInverseAt_lower`: lower and upper families.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N n : ℕ}

section Data

variable {M : MultiDiagram N} {c : Fin M.d → Circle → M.Surface} {h : M.IsFurtherFamily c}

/-- The data of a multi-diagram with a further family, without that family. -/
def forgetFamily (Δ : MultiAnalyticData (M.addFamily h)) : MultiAnalyticData M where
  marked := Δ.marked
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric := Δ.exists_isNearlySymmetric.imp fun J hJ i j => by
    simpa using hJ i.castSucc j.castSucc
  meetsEveryRegion := by
    simpa using (Δ.face Fin.castSucc (Fin.castSucc_injective N) M.two_le).meetsEveryRegion
  w_mem := Δ.w_mem
  disjoint_closure i := by simpa using Δ.disjoint_closure i.castSucc

end Data

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Face

variable {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour}
  {e : Fin n → Fin N} (he : Injective e) (hn : 2 ≤ n) {a b c : Fin n} {hab : a ≠ b} {hbc : b ≠ c}
  {P Q R : D.PathOn}

include hab hbc in
/-- Regular families of triangles are regular for a face. -/
theorem isRegularFamily_face {K : D.FamilyOn}
    (h : Δ.IsRegularFamily 3 (trianglePaths (e a) (e c) P Q R) (e a) (e b) (e c) K) :
    (Δ.face e he hn).IsRegularFamily 3 (trianglePaths a c P Q R) a b c K := by
  rw [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ (he.ne hbc),
    trianglePaths_snd _ _ _ (he.ne hab), trianglePaths_top] at h
  rwa [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hbc, trianglePaths_snd _ _ _ hab,
    trianglePaths_top]

include hab hbc in
/-- Counts of triangles are such counts of a face. -/
theorem IsTriangleCount.face {S₁ : Set (D.Generator (e a) (e b))}
    {S₂ : Set (D.Generator (e b) (e c))} {S₃ : Set (D.Generator (e a) (e c))}
    {k : D.Generator (e a) (e b) → D.Generator (e b) (e c) → D.Generator (e a) (e c) → ℤ → ZMod 2}
    (hk : IsTriangleCount Δ 3 m (trianglePaths (e a) (e c) P Q R) S₁ S₂ S₃ k) :
    IsTriangleCount (D := D.face e he hn) (i := a) (j := b) (l := c) (Δ.face e he hn) 3 m
      (trianglePaths a c P Q R) S₁ S₂ S₃ k := fun t => (hk t).imp fun _ hK =>
  ⟨isRegularFamily_face (hab := hab) (hbc := hbc) he hn hK.1, hK.2⟩

include hab in
/-- Maps with a top generator at the second vertex are such maps of a face. -/
theorem IsUpperMap.face {S₁ : Set (D.Generator (e a) (e b))} {S₃ : Set (D.Generator (e a) (e c))}
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f (he.ne hbc) P R φ) :
    IsUpperMap (D := D.face e he hn) (i := a) (Δ.face e he hn) m f hbc (S₁ := S₁) (S₃ := S₃) P R
      φ := by
  obtain ⟨Q, θ, k, hQ, hθ, hk, rfl⟩ := hφ
  exact ⟨Q, θ, k, (isRegularPath_face he hn hbc).2 hQ, hθ, hk.face (hab := hab) (hbc := hbc) he hn,
    rfl⟩

include hbc in
/-- Maps with a top generator at the first vertex are such maps of a face. -/
theorem IsLowerMap.face {S₂ : Set (D.Generator (e b) (e c))} {S₃ : Set (D.Generator (e a) (e c))}
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f (he.ne hab) Q R φ) :
    IsLowerMap (D := D.face e he hn) (l := c) (Δ.face e he hn) m f hab (S₂ := S₂) (S₃ := S₃) Q R
      φ := by
  obtain ⟨P, θ, k, hP, hθ, hk, rfl⟩ := hφ
  exact ⟨P, θ, k, (isRegularPath_face he hn hab).2 hP, hθ, hk.face (hab := hab) (hbc := hbc) he hn,
    rfl⟩

end Face

/-- The families `j` and `l` are small translates of each other, and triangles through the top join
the two sets of generators. -/
def IsTranslatePair {D : MultiDiagram N} {i j l : Fin N} (S : Set (D.Generator i j))
    (S' : Set (D.Generator i l)) : Prop :=
  ∃ G v v', IsWaveTranslate D G v v' i j l ∧ ∃ θ : D.Generator j l,
    θ.1 = SymmetricProductSpace.mk (topPoint G v v') ∧ MatchesAlong θ S S'

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Small translates have top generators. -/
theorem exists_topPoint {D : MultiDiagram N} {i j l : Fin N} {G : Fin D.d → ℝ × ℝ → D.Surface}
    {v v' : ℝ × ℝ} (W : IsWaveTranslate D G v v' i j l) (hk : D.k = 1) (hjl : j ≠ l) :
    ∃ θ : D.Generator j l, θ.1 = SymmetricProductSpace.mk (topPoint G v v') := by
  obtain ⟨B, -, hwB, hG, -⟩ := W.marks
  obtain ⟨-, θ, hθ, -⟩ := exists_top_of_lower_upper (E := D.pair j l hjl) hk
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hwB hp')⟩
    W.lt_one W.lt_one' W.ne W.curve_eq W.curve_eq'
  exact ⟨θ, hθ⟩

namespace IsHalfSetting

section Translate

variable {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour}
  {T : Set (Fin N)} {i j l o : Fin N} {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o} {hjl : j ≠ l}
  {hlo : l ≠ o} {hjo : j ≠ o} {P R V : D.PathOn}

/-- A change of the upper circles that a further one makes a change to a translate. -/
theorem hasLeftInverse_upper {S : ∀ b : Fin N, Set (D.Generator i b)}
    (H : IsHalfSetting D m f i T S) (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T)
    (W : IsTranslatePair (S j) (S o)) (hunit : HasTopProduct Δ m hjl hlo hjo)
    (hS : ∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S j) (S l))
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S l × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) :
    HasLeftInverse (lowerLevel (ZMod 2) (S j) f.levels) (pathDifferential m f (S j) P)
      (lowerLevel (ZMod 2) (S l) f.levels) (pathDifferential m f (S l) R) φ := by
  obtain ⟨G, v, v', W, θ, hθ, hSS⟩ := W
  obtain ⟨V, hV⟩ := exists_regularPath Δ (H.ne o ho)
  obtain ⟨ξ, hξ⟩ := H.side.exists_isUpperMap H.one (f := f) (hjl := hlo) hl ho (S l) (S o) hR hV
  obtain ⟨e, he⟩ := H.side.exists_isUpperMap H.one (f := f) (hjl := hjo) hj ho (S j) (S o) hP hV
  exact .of_comp (hξ.areHomotopicAt (H.product_upper Δ hl ho hlo) hR hV hξ).1
    (hasInverseAt_upper_of_isWaveTranslate W hθ hSS (H.product_upper Δ hj ho hjo) hP hV he)
    (H.comp_upper hj hl ho (.inl hS) hunit hP hR hV hφ hξ he)

/-- A change of the upper circles that one before it makes a change to a translate. -/
theorem hasRightInverse_upper {S : ∀ b : Fin N, Set (D.Generator i b)}
    (H : IsHalfSetting D m f i T S) (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T)
    (W : IsTranslatePair (S j) (S o)) (hunit : HasTopProduct Δ m hjl hlo hjo)
    (hS : ∀ y ∈ torsionGenerators D m l o, MatchesAlong y (S l) (S o))
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S o × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hlo R V φ) :
    HasRightInverse (lowerLevel (ZMod 2) (S l) f.levels) (pathDifferential m f (S l) R)
      (lowerLevel (ZMod 2) (S o) f.levels) (pathDifferential m f (S o) V) φ := by
  obtain ⟨G, v, v', W, θ, hθ, hSS⟩ := W
  obtain ⟨P, hP⟩ := exists_regularPath Δ (H.ne j hj)
  obtain ⟨ω, hω⟩ := H.side.exists_isUpperMap H.one (f := f) (hjl := hjl) hj hl (S j) (S l) hP hR
  obtain ⟨e, he⟩ := H.side.exists_isUpperMap H.one (f := f) (hjl := hjo) hj ho (S j) (S o) hP hV
  exact .of_comp (hω.areHomotopicAt (H.product_upper Δ hj hl hjl) hP hR hω).1
    (hasInverseAt_upper_of_isWaveTranslate W hθ hSS (H.product_upper Δ hj ho hjo) hP hV he)
    (H.comp_upper hj hl ho (.inr hS) hunit hP hR hV hω hφ he)

/-- A change of the lower circles that a further one makes a change from a translate. -/
theorem hasLeftInverse_lower {S : ∀ b : Fin N, Set (D.Generator o b)}
    (H : IsHalfSetting D m f o T S) (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T)
    (W : IsTranslatePair (S i) (S l)) (hunit : HasTopProduct Δ m hij hjl hil)
    (hS : ∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S j) (S l))
    (hR : Δ.IsRegularPath 3 l o hlo R) (hP : Δ.IsRegularPath 3 j o hjo P)
    {φ : (swapSet (S l) × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (swapSet (S j) × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hjl R P φ) :
    HasLeftInverse (lowerLevel (ZMod 2) (swapSet (S l)) f.levels)
      (pathDifferential m f (swapSet (S l)) R) (lowerLevel (ZMod 2) (swapSet (S j)) f.levels)
      (pathDifferential m f (swapSet (S j)) P) φ := by
  obtain ⟨G, v, v', W, θ, hθ, hSS⟩ := W
  obtain ⟨V, hV⟩ := exists_regularPath Δ (H.ne i hi).symm
  obtain ⟨ξ, hξ⟩ := H.side.exists_isLowerMap H.one (f := f) (hij := hij) hi hj (swapSet (S j))
    (swapSet (S i)) hP hV
  obtain ⟨e, he⟩ := H.side.exists_isLowerMap H.one (f := f) (hij := hil) hi hl (swapSet (S l))
    (swapSet (S i)) hR hV
  exact .of_comp (hξ.areHomotopicAt (H.product_lower Δ hi hj hij) hP hV hξ).1
    (hasInverseAt_lower_of_isWaveTranslate (S₂ := swapSet (S l)) (S₃ := swapSet (S i)) W hθ hSS
      (H.product_lower Δ hi hl hil) hR hV he)
    (H.comp_lower hi hj hl (.inl hS) hunit hR hP hV hφ hξ he)

/-- A change of the lower circles that one before it makes a change from a translate. -/
theorem hasRightInverse_lower {S : ∀ b : Fin N, Set (D.Generator o b)}
    (H : IsHalfSetting D m f o T S) (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T)
    (W : IsTranslatePair (S i) (S l)) (hunit : HasTopProduct Δ m hij hjl hil)
    (hS : ∀ y ∈ torsionGenerators D m i j, MatchesAlong y (S i) (S j))
    (hP : Δ.IsRegularPath 3 j o hjo P) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (swapSet (S j) × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (swapSet (S i) × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij P V φ) :
    HasRightInverse (lowerLevel (ZMod 2) (swapSet (S j)) f.levels)
      (pathDifferential m f (swapSet (S j)) P) (lowerLevel (ZMod 2) (swapSet (S i)) f.levels)
      (pathDifferential m f (swapSet (S i)) V) φ := by
  obtain ⟨G, v, v', W, θ, hθ, hSS⟩ := W
  obtain ⟨R, hR⟩ := exists_regularPath Δ (H.ne l hl).symm
  obtain ⟨ω, hω⟩ := H.side.exists_isLowerMap H.one (f := f) (hij := hjl) hj hl (swapSet (S l))
    (swapSet (S j)) hR hP
  obtain ⟨e, he⟩ := H.side.exists_isLowerMap H.one (f := f) (hij := hil) hi hl (swapSet (S l))
    (swapSet (S i)) hR hV
  exact .of_comp (hω.areHomotopicAt (H.product_lower Δ hj hl hjl) hR hP hω).1
    (hasInverseAt_lower_of_isWaveTranslate (S₂ := swapSet (S l)) (S₃ := swapSet (S i)) W hθ hSS
      (H.product_lower Δ hi hl hil) hR hV he)
    (H.comp_lower hi hj hl (.inr hS) hunit hR hP hV hω hφ he)

end Translate

section Three

variable {M : MultiDiagram 3} {m : Fin M.k} {f : Flavour} {S : ∀ b : Fin 3, Set (M.Generator 0 b)}
  (Δ : MultiAnalyticData M) (H : IsHalfSetting M m f 0 {1, 2} S)
include H

/-- **One more translate**, with its data. -/
theorem exists_addTranslate :
    ∃ (c : _) (h : M.IsFurtherFamily c) (Δ' : MultiAnalyticData (M.addFamily h))
      (S' : Set ((M.addFamily h).Generator 0 3)), (forgetFamily Δ').metric = Δ.metric ∧
      (forgetFamily Δ').nearDiagonal ⊆ Δ.nearDiagonal ∧
      IsTranslatePair (addSet h S S' 1) (addSet h S S' 3) ∧
      IsTranslatePair (addSet h S S' 3) (addSet h S S' 1) ∧
      IsHalfSetting (M.addFamily h) m f 0 {1, 2, 3} (addSet h S S') := by
  obtain ⟨G, u, h, Δ', hM, hW, hg, hV⟩ := exists_isMarkedTranslate M 1 Δ
  have W : IsWaveTranslate (M.addFamily h) G 0 u 0 1 3 := hW 0 (by decide)
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  obtain ⟨θ, hθ⟩ := exists_topPoint W H.one h13
  obtain ⟨θ', hθ'⟩ := exists_topPoint W.swap H.one h13.symm
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ' h13
  have htop := isTopGenerator_single_of_isWaveTranslate Δ' h13 W H.one hQ hθ m
  obtain ⟨S', hSS, H'⟩ := H.addTranslate Δ hM h W hθ
    (mem_torsionGenerators_of_isTopGenerator htop (θ, ⟨0, mem_Iic.2 le_rfl⟩) (by simp))
  exact ⟨_, h, Δ', S', hg, hV, ⟨G, 0, u, W, θ, hθ, hSS⟩, ⟨G, u, 0, W.swap, θ', hθ',
    W.matchesAlong_swap h01 h13 h03 hθ hθ' (H'.closed 1 (by simp) h01) hSS⟩, H'⟩

variable {h01 : (0 : Fin 3) ≠ 1} {h02 : (0 : Fin 3) ≠ 2} {h12 : (1 : Fin 3) ≠ 2} {P R : M.PathOn}

/-- Changes of the upper circles of three families have inverses on the left. -/
theorem hasLeftInverse_upper_three
    (hS : ∀ y ∈ torsionGenerators M m 1 2, MatchesAlong y (S 1) (S 2))
    (hP : Δ.IsRegularPath 3 0 1 h01 P) (hR : Δ.IsRegularPath 3 0 2 h02 R)
    {φ : (S 1 × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S 2 × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f h12 P R φ) :
    HasLeftInverse (lowerLevel (ZMod 2) (S 1) f.levels) (pathDifferential m f (S 1) P)
      (lowerLevel (ZMod 2) (S 2) f.levels) (pathDifferential m f (S 2) R) φ := by
  obtain ⟨c, h, Δ', S', hg, hV, W, -, H'⟩ := H.exists_addTranslate Δ
  obtain ⟨Q, θ, k, hQ, hθ, hk, rfl⟩ := hφ.of_subset hg hV hP hR
  replace hP := isRegularPath_of_subset hg hV hP
  replace hR := isRegularPath_of_subset hg hV hR
  have h12' : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  exact H'.hasLeftInverse_upper (Δ := Δ') (j := 1) (l := 2) (o := 3) (hij := by decide)
    (hil := by decide) (by simp) (by simp) (by simp) W
    (H'.side.hasTopProduct H.one Δ' (by simp) (by simp) (by simp) h12' h23 h13) hS
    ⟨hP.path, hP.regular, hP.regular_reverse⟩ ⟨hR.path, hR.regular, hR.regular_reverse⟩
    ⟨Q, θ, k, ⟨hQ.path, hQ.regular, hQ.regular_reverse⟩, hθ, hk, rfl⟩

/-- Changes of the upper circles of three families have inverses on the right. -/
theorem hasRightInverse_upper_three
    (hS : ∀ y ∈ torsionGenerators M m 2 1, MatchesAlong y (S 2) (S 1))
    (hP : Δ.IsRegularPath 3 0 2 h02 P) (hR : Δ.IsRegularPath 3 0 1 h01 R)
    {φ : (S 2 × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S 1 × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f h12.symm P R φ) :
    HasRightInverse (lowerLevel (ZMod 2) (S 2) f.levels) (pathDifferential m f (S 2) P)
      (lowerLevel (ZMod 2) (S 1) f.levels) (pathDifferential m f (S 1) R) φ := by
  obtain ⟨c, h, Δ', S', hg, hV, -, W, H'⟩ := H.exists_addTranslate Δ
  obtain ⟨Q, θ, k, hQ, hθ, hk, rfl⟩ := hφ.of_subset hg hV hP hR
  replace hP := isRegularPath_of_subset hg hV hP
  replace hR := isRegularPath_of_subset hg hV hR
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  exact H'.hasRightInverse_upper (Δ := Δ') (j := 3) (l := 2) (o := 1) (hio := by decide)
    (hil := by decide) (by simp) (by simp) (by simp) W
    (H'.side.hasTopProduct H.one Δ' (by simp) (by simp) (by simp) h32 h21 h31) hS
    ⟨hP.path, hP.regular, hP.regular_reverse⟩ ⟨hR.path, hR.regular, hR.regular_reverse⟩
    ⟨Q, θ, k, ⟨hQ.path, hQ.regular, hQ.regular_reverse⟩, hθ, hk, rfl⟩

/-- Changes of the lower circles of three families have inverses on the left. -/
theorem hasLeftInverse_lower_three
    (hS : ∀ y ∈ torsionGenerators M m 2 1, MatchesAlong y (S 2) (S 1))
    (hP : Δ.IsRegularPath 3 1 0 h01.symm P) (hR : Δ.IsRegularPath 3 2 0 h02.symm R)
    {φ : (swapSet (S 1) × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (swapSet (S 2) × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f h12.symm P R φ) :
    HasLeftInverse (lowerLevel (ZMod 2) (swapSet (S 1)) f.levels)
      (pathDifferential m f (swapSet (S 1)) P) (lowerLevel (ZMod 2) (swapSet (S 2)) f.levels)
      (pathDifferential m f (swapSet (S 2)) R) φ := by
  obtain ⟨c, h, Δ', S', hg, hV, -, W, H'⟩ := H.exists_addTranslate Δ
  obtain ⟨Q, θ, k, hQ, hθ, hk, rfl⟩ := hφ.of_subset hg hV hP hR
  replace hP := isRegularPath_of_subset hg hV hP
  replace hR := isRegularPath_of_subset hg hV hR
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  exact H'.hasLeftInverse_lower (Δ := Δ') (i := 3) (j := 2) (l := 1) (hlo := by decide)
    (hjo := by decide) (by simp) (by simp) (by simp) W
    (H'.side.hasTopProduct H.one Δ' (by simp) (by simp) (by simp) h32 h21 h31) hS
    ⟨hP.path, hP.regular, hP.regular_reverse⟩ ⟨hR.path, hR.regular, hR.regular_reverse⟩
    ⟨Q, θ, k, ⟨hQ.path, hQ.regular, hQ.regular_reverse⟩, hθ, hk, rfl⟩

/-- Changes of the lower circles of three families have inverses on the right. -/
theorem hasRightInverse_lower_three
    (hS : ∀ y ∈ torsionGenerators M m 1 2, MatchesAlong y (S 1) (S 2))
    (hP : Δ.IsRegularPath 3 2 0 h02.symm P) (hR : Δ.IsRegularPath 3 1 0 h01.symm R)
    {φ : (swapSet (S 2) × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (swapSet (S 1) × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f h12 P R φ) :
    HasRightInverse (lowerLevel (ZMod 2) (swapSet (S 2)) f.levels)
      (pathDifferential m f (swapSet (S 2)) P) (lowerLevel (ZMod 2) (swapSet (S 1)) f.levels)
      (pathDifferential m f (swapSet (S 1)) R) φ := by
  obtain ⟨c, h, Δ', S', hg, hV, W, -, H'⟩ := H.exists_addTranslate Δ
  obtain ⟨Q, θ, k, hQ, hθ, hk, rfl⟩ := hφ.of_subset hg hV hP hR
  replace hP := isRegularPath_of_subset hg hV hP
  replace hR := isRegularPath_of_subset hg hV hR
  have h12' : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  exact H'.hasRightInverse_lower (Δ := Δ') (i := 1) (j := 2) (l := 3) (hjo := by decide)
    (hio := by decide) (by simp) (by simp) (by simp) W
    (H'.side.hasTopProduct H.one Δ' (by simp) (by simp) (by simp) h12' h23 h13) hS
    ⟨hP.path, hP.regular, hP.regular_reverse⟩ ⟨hR.path, hR.regular, hR.regular_reverse⟩
    ⟨Q, θ, k, ⟨hQ.path, hQ.regular, hQ.regular_reverse⟩, hθ, hk, rfl⟩

end Three

section General

variable {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour}
  {T : Set (Fin N)} {i j l o : Fin N} {hij : i ≠ j} {hil : i ≠ l} {hjl : j ≠ l} {hlo : l ≠ o}
  {hjo : j ≠ o} {P R : D.PathOn}

/-- **Changes of the upper circles** are homotopy equivalences. -/
theorem hasInverseAt_upper {S : ∀ b : Fin N, Set (D.Generator i b)}
    (H : IsHalfSetting D m f i T S) (hj : j ∈ T) (hl : l ∈ T)
    (hS : ∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S j) (S l))
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S l × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) : HasInverseAt m P R φ := by
  have hn : 2 ≤ 3 := by norm_num
  have he := injective_vec₃ hij hjl hil
  have he' := injective_vec₃ hil hjl.symm hij
  have hT : ∀ a ∈ ({1, 2} : Set (Fin 3)), ![i, j, l] a ∈ T := by
    rintro a (rfl | rfl)
    exacts [hj, hl]
  have hT' : ∀ a ∈ ({1, 2} : Set (Fin 3)), ![i, l, j] a ∈ T := by
    rintro a (rfl | rfl)
    exacts [hl, hj]
  exact .of_left_right (hφ.areHomotopicAt (H.product_upper Δ hj hl hjl) hP hR hφ).1
    ((IsHalfSetting.face he hn hT (a := 0) H).hasLeftInverse_upper_three (Δ.face _ he hn)
      (h01 := by decide) (h02 := by decide) (h12 := by decide) hS
      ((isRegularPath_face he hn _).2 hP) ((isRegularPath_face he hn _).2 hR)
      (IsUpperMap.face he hn (a := 0) (b := 1) (c := 2) (hab := by decide) hφ))
    ((IsHalfSetting.face he' hn hT' (a := 0) H).hasRightInverse_upper_three (Δ.face _ he' hn)
      (h01 := by decide) (h02 := by decide) (h12 := by decide) hS
      ((isRegularPath_face he' hn _).2 hP) ((isRegularPath_face he' hn _).2 hR)
      (IsUpperMap.face he' hn (a := 0) (b := 2) (c := 1) (hab := by decide) hφ))

/-- **Changes of the lower circles** are homotopy equivalences. -/
theorem hasInverseAt_lower {S : ∀ b : Fin N, Set (D.Generator o b)}
    (H : IsHalfSetting D m f o T S) (hj : j ∈ T) (hl : l ∈ T)
    (hS : ∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S j) (S l))
    (hP : Δ.IsRegularPath 3 l o hlo P) (hR : Δ.IsRegularPath 3 j o hjo R)
    {φ : (swapSet (S l) × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (swapSet (S j) × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hjl P R φ) : HasInverseAt m P R φ := by
  have hn : 2 ≤ 3 := by norm_num
  have he := injective_vec₃ hlo.symm hjl.symm hjo.symm
  have he' := injective_vec₃ hjo.symm hjl hlo.symm
  have hT : ∀ a ∈ ({1, 2} : Set (Fin 3)), ![o, l, j] a ∈ T := by
    rintro a (rfl | rfl)
    exacts [hl, hj]
  have hT' : ∀ a ∈ ({1, 2} : Set (Fin 3)), ![o, j, l] a ∈ T := by
    rintro a (rfl | rfl)
    exacts [hj, hl]
  exact .of_left_right (hφ.areHomotopicAt (H.product_lower Δ hj hl hjl) hP hR hφ).1
    ((IsHalfSetting.face he hn hT (a := 0) H).hasLeftInverse_lower_three (Δ.face _ he hn)
      (h01 := by decide) (h02 := by decide) (h12 := by decide) hS
      ((isRegularPath_face he hn _).2 hP) ((isRegularPath_face he hn _).2 hR)
      (IsLowerMap.face he hn (a := 2) (b := 1) (c := 0) (hbc := by decide) hφ))
    ((IsHalfSetting.face he' hn hT' (a := 0) H).hasRightInverse_lower_three (Δ.face _ he' hn)
      (h01 := by decide) (h02 := by decide) (h12 := by decide) hS
      ((isRegularPath_face he' hn _).2 hP) ((isRegularPath_face he' hn _).2 hR)
      (IsLowerMap.face he' hn (a := 1) (b := 2) (c := 0) (hbc := by decide) hφ))

end General

end IsHalfSetting

namespace IsSideSetting

variable {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour}
  {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (D.Generator a b)}
  (H : IsSideSetting D m f T T' S) {i j l : Fin N} {hij : i ≠ j} {hil : i ≠ l} {hjl : j ≠ l}
  {P R : D.PathOn}
include H

/-- **Changes of the upper circles** are homotopy equivalences. -/
theorem hasInverseAt_upper (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T')
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) : HasInverseAt m P R φ :=
  (H.halfUpper hi).hasInverseAt_upper hj hl (H.matches_upper hi hj hl hjl) hP hR hφ

/-- **Changes of the lower circles** are homotopy equivalences. -/
theorem hasInverseAt_lower (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T')
    (hP : Δ.IsRegularPath 3 j l hjl P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij P R φ) : HasInverseAt m P R φ :=
  (H.halfLower hl).hasInverseAt_lower hi hj (H.matches_lower hi hj hl hij) hP hR hφ

end IsSideSetting

end FurtherProofs.FloerNaturality
