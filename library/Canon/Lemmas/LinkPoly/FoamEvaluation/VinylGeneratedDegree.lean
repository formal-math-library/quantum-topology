/-
The degrees of the elementary maps of bimodules and of a map below a letter.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylElementary

/-!
# The degrees of the maps that generate

A thick edge that appears or disappears shifts the degree by one, two equal letters that split
or merge by minus one, a variable by two; the exchange of distant letters and the six-valent maps
keep it, and so does a letter in front.

* `GlFoam.Vinyl.unitMap_mem_thickPart` and its companions: the elementary maps.
* `GlFoam.Vinyl.consMap_mem_homogeneousPart`: a map below one more letter keeps its shift.
-/

open MvPolynomial Soergel.BimoduleComplex

namespace GlFoam

namespace Vinyl

variable {k m : ℕ}

section Local

variable {i j l : Fin k} {M : Bimodule k} {P : ℤ → Submodule ℚ M}
  (hP : ∀ (x : Fin k ⊕ Fin k) {d : ℤ} {u : M}, u ∈ P d → (X x : Sides k) • u ∈ P (d + 2))

include hP

/-- A thick edge that appears raises the degree by one. -/
theorem unitMap_mem_thickPart (hij : i ≠ j) {d : ℤ} {u : M} (hu : u ∈ P d) :
    unitMap i j M hij u ∈ thickPart i j P (d + 1) := by
  have e : d + 2 = d + 1 + 1 := by ring
  have e' : d = d + 1 - 1 := by ring
  exact mem_thickPart.2 ⟨e ▸ neg_mem (hP (.inl j) hu), e' ▸ hu⟩

/-- A thick edge that disappears raises the degree by one. -/
theorem counitMap_mem_of_mem_thickPart (hij : i ≠ j) {d : ℤ} {u : thick i j M}
    (hu : u ∈ thickPart i j P d) : counitMap i j M hij u ∈ P (d + 1) := by
  have e : d - 1 + 2 = d + 1 := by ring
  exact add_mem (mem_thickPart.1 hu).1 (e ▸ hP (.inl i) (mem_thickPart.1 hu).2)

/-- The six-valent map keeps the degree. -/
theorem braidMap_mem_thickPart (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {d : ℤ}
    {z : thick i j (thick j l (thick i j M))}
    (hz : z ∈ thickPart i j (thickPart j l (thickPart i j P)) d) :
    braidMap i j l M hij hjl hil z ∈ thickPart j l (thickPart i j (thickPart j l P)) d := by
  have mem : ∀ {a b : ℤ} {u : M}, a = b → u ∈ P a → u ∈ P b := fun h hu => h ▸ hu
  have smul : ∀ {a b : ℤ} {u : M} (x : Fin k ⊕ Fin k), a + 2 = b → u ∈ P a →
      (X x : Sides k) • u ∈ P b := fun x h hu => mem h (hP x hu)
  simp only [mem_thickPart] at hz ⊢
  simp only [braidMap, mk₃, ofVariables_apply, AddMonoidHom.mk'_apply, thick.fst_mk, thick.snd_mk]
  obtain ⟨⟨⟨z000, z001⟩, z010, z011⟩, ⟨z100, z101⟩, z110, z111⟩ := hz
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact add_mem (sub_mem z000 (smul _ (by ring) z001)) (smul _ (by ring) z010)
  · exact neg_mem (smul _ (by ring) z101)
  · exact add_mem (sub_mem (add_mem (add_mem (mem (by ring) z001) (mem (by ring) z100))
      (smul _ (by ring) z101)) (smul _ (by ring) z101)) (smul _ (by ring) z110)
  · exact mem (by ring) z101
  · exact mem (by ring) z001
  · exact neg_mem (smul _ (by ring) z111)
  · exact add_mem (add_mem (mem (by ring) z011) (mem (by ring) z101)) (smul _ (by ring) z111)
  · exact z111

end Local

variable {i j l : Fin k} {M : Bimodule k} {P : ℤ → Submodule ℚ M}

/-- A thick edge that splits lowers the degree by one. -/
theorem splitMap_mem_thickPart (hij : i ≠ j) {d : ℤ} {u : thick i j M}
    (hu : u ∈ thickPart i j P d) :
    splitMap i j M hij u ∈ thickPart i j (thickPart i j P) (d - 1) := by
  have e : d + 1 = d - 1 + 1 + 1 := by ring
  have e' : d - 1 = d - 1 - 1 + 1 := by ring
  simp only [mem_thickPart] at hu ⊢
  simp only [splitMap, ofVariables_apply, AddMonoidHom.comp_apply, AddMonoidHom.prod_apply,
    AddMonoidHom.inl_apply, thick.fst_mk, thick.snd_mk]
  exact ⟨⟨e ▸ hu.1, zero_mem _⟩, e' ▸ hu.2, zero_mem _⟩

/-- Two thick edges that merge lower the degree by one. -/
theorem mergeMap_mem_thickPart (hij : i ≠ j) {d : ℤ} {u : thick i j (thick i j M)}
    (hu : u ∈ thickPart i j (thickPart i j P) d) :
    mergeMap i j M hij u ∈ thickPart i j P (d - 1) := by
  obtain ⟨⟨-, h₀⟩, -, h₁⟩ := hu
  have e : d + 1 - 1 = d - 1 + 1 := by ring
  exact mem_thickPart.2 ⟨e ▸ h₀, h₁⟩

/-- The exchange of distant letters keeps the degree. -/
theorem thickCommEquiv_mem_thickPart {a b : Fin k} (hij : i ≠ j) (hab : a ≠ b) (hia : i ≠ a)
    (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) {d : ℤ} {u : thick i j (thick a b M)}
    (hu : u ∈ thickPart i j (thickPart a b P) d) :
    thickCommEquiv hij hab hia hib hja hjb M u ∈ thickPart a b (thickPart i j P) d := by
  obtain ⟨⟨h₀₀, h₀₁⟩, h₁₀, h₁₁⟩ := hu
  have e : d - 1 + 1 = d + 1 - 1 := by ring
  exact ⟨⟨h₀₀, e ▸ h₁₀⟩, e.symm ▸ h₀₁, h₁₁⟩

/-- The other six-valent map keeps the degree. -/
theorem braidMapBack_mem_thickPart (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {d : ℤ}
    {z : thick j l (thick i j (thick j l M))}
    (hz : z ∈ thickPart j l (thickPart i j (thickPart j l P)) d) :
    braidMapBack i j l M hij hjl hil z ∈ thickPart i j (thickPart j l (thickPart i j P)) d := by
  have mem : ∀ {a b : ℤ} {u : M}, a = b → u ∈ P a → u ∈ P b := fun h hu => h ▸ hu
  simp only [mem_thickPart] at hz ⊢
  simp only [braidMapBack, mk₃, ofVariables_apply, AddMonoidHom.mk'_apply, thick.fst_mk,
    thick.snd_mk]
  obtain ⟨⟨⟨z000, z001⟩, z010, z011⟩, ⟨z100, z101⟩, z110, z111⟩ := hz
  refine ⟨⟨⟨z000, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, z111⟩
  · exact mem (by ring) z100
  · exact mem (by ring) z100
  · exact sub_mem (add_mem (mem (by ring) z110) (mem (by ring) z101)) (mem (by ring) z011)
  · exact sub_mem (add_mem (mem (by ring) z010) (mem (by ring) z001)) (mem (by ring) z100)
  · exact mem (by ring) z011
  · exact mem (by ring) z011

/-- The grading of a word with two letters in front. -/
theorem mem_homogeneousPart_cons₂ {a b : ℕ} {w : List ℕ} (ha : a + 1 < k) (hb : b + 1 < k) {d : ℤ}
    {u : bottSamelson k (a :: b :: w)} :
    u ∈ homogeneousPart (a :: b :: w) d ↔ consEquiv₂ w ha hb u ∈
      thickPart _ _ (thickPart _ _ (homogeneousPart w)) d := by
  rw [mem_homogeneousPart_cons ha, mem_homogeneousPart_cons hb, mem_homogeneousPart_cons hb]
  exact Iff.rfl

/-- The grading of a word with three letters in front. -/
theorem mem_homogeneousPart_cons₃ {a b c : ℕ} {w : List ℕ} (ha : a + 1 < k) (hb : b + 1 < k)
    (hc : c + 1 < k) {d : ℤ} {u : bottSamelson k (a :: b :: c :: w)} :
    u ∈ homogeneousPart (a :: b :: c :: w) d ↔ consEquiv₃ w ha hb hc u ∈
      thickPart _ _ (thickPart _ _ (thickPart _ _ (homogeneousPart w))) d := by
  rw [mem_homogeneousPart_cons ha, mem_homogeneousPart_cons₂ hb hc,
    mem_homogeneousPart_cons₂ hb hc]
  exact Iff.rfl

/-- A map below one more letter keeps its shift of the degree. -/
theorem consMap_mem_homogeneousPart {a : ℕ} (h : a + 1 < k) {v v' : List ℕ}
    {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'} {c : ℤ}
    (hf : ∀ {d : ℤ} {u}, u ∈ homogeneousPart v d → f u ∈ homogeneousPart v' (d + c)) {d : ℤ}
    {u : bottSamelson k (a :: v)} (hu : u ∈ homogeneousPart (a :: v) d) :
    consMap h f u ∈ homogeneousPart (a :: v') (d + c) := by
  rw [mem_homogeneousPart_cons h] at hu ⊢
  rw [show consEquiv v' h (consMap h f u) = thickMap _ _ f (consEquiv v h u) from
    (consEquiv v' h).apply_symm_apply _]
  have e : d + 1 + c = d + c + 1 := by ring
  have e' : d - 1 + c = d + c - 1 := by ring
  exact ⟨e ▸ hf hu.1, e' ▸ hf hu.2⟩

end Vinyl

end GlFoam
