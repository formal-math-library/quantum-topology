/-
Data and triangle maps of a multi-diagram, carried to another one with the same circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.AgreeingPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.PulledData
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.ReorderedMulti

/-!
# Carried multi-diagrams

A diffeomorphism of surfaces that carries the circles of a multi-diagram to those of another one
makes the second surface a marked surface of the first.  The data of the second multi-diagram are
data of the first there, with the same regular paths and triangle maps.

## Main definitions

* `FurtherProofs.FloerNaturality.IsCarriedMulti`: the circles and the basepoint are carried.

## Main results

* `FurtherProofs.FloerNaturality.IsCarriedMulti.exists_data`: the data.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (rightProduct leftProduct)
open FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Classes

variable {N : ℕ} {M : MultiDiagram N} {Z : MarkedSurface M.Surface} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData (markedMulti M Z)} {i j l : Fin N} {m : Fin M.k} {J K}
  (hK : Δ.IsRegularFamily 3 J i j l K) {P : MarkedPath Z} {n : ℤ}
include hK

/-- A product with a top generator at the second vertex that is not zero has a triangle with a
torsion generator there. -/
theorem exists_triClass_of_rightProduct_ne_zero (hjl : j ≠ l)
    {θ : (markedMulti M Z).Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ (markedMulti M Z).curve j) (range ∘ (markedMulti M Z).curve l)
      ((markedMulti M Z).w m) P θ) {x : M.Generator i j} {v : M.Generator i l}
    (h : rightProduct (D := markedMulti M Z) m K θ (markedPoint M Z i j x) (markedPoint M Z i l v)
      n ≠ 0) : ∃ y ∈ torsionGenerators M m j l, Nonempty (M.TriClass x y v) := by
  obtain ⟨q, hq, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨-, T, -, hfam⟩ := hK
  obtain ⟨-, _, _, -, hθ, -⟩ := hθ
  have hq' : q.1 ∈ torsionGenerators (markedMulti M Z) m j l := (hθ q hq).1
  rw [← image_markedPoint_torsionGenerators m hjl Z] at hq'
  obtain ⟨y, hy, e⟩ := hq'
  obtain ⟨ψ, -⟩ := exists_class_of_triangles_ne_zero hfam (right_ne_zero_of_mul h)
  exact ⟨y, hy, nonempty_triangleClass_of_marked Z (e ▸ ψ)⟩

/-- The same at the first vertex. -/
theorem exists_triClass_of_leftProduct_ne_zero (hij : i ≠ j)
    {θ : (markedMulti M Z).Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ (markedMulti M Z).curve i) (range ∘ (markedMulti M Z).curve j)
      ((markedMulti M Z).w m) P θ) {y : M.Generator j l} {v : M.Generator i l}
    (h : leftProduct (D := markedMulti M Z) m K θ (markedPoint M Z j l y) (markedPoint M Z i l v)
      n ≠ 0) : ∃ x ∈ torsionGenerators M m i j, Nonempty (M.TriClass x y v) := by
  obtain ⟨q, hq, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨-, T, -, hfam⟩ := hK
  obtain ⟨-, _, _, -, hθ, -⟩ := hθ
  have hq' : q.1 ∈ torsionGenerators (markedMulti M Z) m i j := (hθ q hq).1
  rw [← image_markedPoint_torsionGenerators m hij Z] at hq'
  obtain ⟨x, hx, e⟩ := hq'
  obtain ⟨ψ, -⟩ := exists_class_of_triangles_ne_zero hfam (right_ne_zero_of_mul h)
  exact ⟨x, hx, nonempty_triangleClass_of_marked Z (e ▸ ψ)⟩

end Classes

variable {N N₁ : ℕ}

/-- The map `Φ` of surfaces carries the circles of the family `i` of `M` to those of the family
`ι i` of `M₁` and the only basepoint of `M` to that of `M₁`. -/
structure IsCarriedMulti (M : MultiDiagram N) (M₁ : MultiDiagram N₁) (ι : Fin N → Fin N₁)
    (Φ : M.Surface → M₁.Surface) : Prop where
  /-- All families of `M₁` occur. -/
  surjective : Surjective ι
  /-- The genus is the same. -/
  genus : M₁.genus = M.genus
  /-- There is one basepoint. -/
  one : M.k = 1
  /-- There is one basepoint. -/
  one' : M₁.k = 1
  /-- The circles. -/
  curve i : (range fun k => range (Φ ∘ M.curve i k)) = range (range ∘ M₁.curve (ι i))
  /-- The basepoint. -/
  w m m' : Φ (M.w m) = M₁.w m'

variable {M : MultiDiagram N} {M₁ : MultiDiagram N₁} {ι : Fin N → Fin N₁}

/-- There are as many circles. -/
theorem IsCarriedMulti.d_eq {Φ : M.Surface → M₁.Surface} (h : IsCarriedMulti M M₁ ι Φ) :
    M₁.d = M.d := by
  have h1 := M.d_add_one
  have h2 := M₁.d_add_one
  have := h.genus
  have := h.one
  have := h.one'
  omega

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Data, regular paths and triangle maps are carried.** -/
theorem IsCarriedMulti.exists_data {Φ : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M₁.Surface}
    (hΦ : IsOrientationPreservingOn Φ univ) (h : IsCarriedMulti M M₁ ι Φ)
    (Δ₁ : MultiAnalyticData M₁) :
    let Z : MarkedSurface M.Surface := ⟨M₁.Surface, Φ, hΦ⟩
    ∃ (Δ : MultiAnalyticData M) (e : ∀ i j, M.Generator i j ≃ M₁.Generator (ι i) (ι j)),
      (∀ i j x, Carries Φ x.1 (e i j x).1) ∧
      (∀ i j hij hij' P, Δ₁.IsRegularPath 3 (ι i) (ι j) hij' P →
        (markedMultiData Z Δ).IsRegularPath 3 i j hij (castPath (S := M₁.Surface) h.d_eq P)) ∧
      ∀ i j l (hij : i ≠ j) (hjl : j ≠ l) (m : Fin M.k) (m₁ : Fin M₁.k) f
        (S : ∀ a b : Fin N, Set (M.Generator a b)) J K, Δ₁.IsRegularFamily 3 J (ι i) (ι j) (ι l) K →
        (∀ hjl' θ, Δ₁.IsRegularPath 3 (ι j) (ι l) hjl' (J (ι j) (ι l)) →
          IsTopGenerator (range ∘ M₁.curve (ι j)) (range ∘ M₁.curve (ι l)) (M₁.w m₁)
            (J (ι j) (ι l)) θ →
          IsUpperRule hjl m f S Z Δ (castPath (S := M₁.Surface) h.d_eq (J (ι i) (ι j)))
            (castPath (S := M₁.Surface) h.d_eq (J (ι i) (ι l)))
            (levelMap (fun (x : S i j) (v : S i l) => rightProduct m₁ K θ (e i j x) (e i l v))
              f.levels) ∧
          ∀ x v n, rightProduct m₁ K θ (e i j x) (e i l v) n ≠ 0 →
            ∃ y ∈ torsionGenerators M m j l, Nonempty (M.TriClass x y v)) ∧
        ∀ hij' θ, Δ₁.IsRegularPath 3 (ι i) (ι j) hij' (J (ι i) (ι j)) →
          IsTopGenerator (range ∘ M₁.curve (ι i)) (range ∘ M₁.curve (ι j)) (M₁.w m₁)
            (J (ι i) (ι j)) θ →
          IsLowerRule hij m f S Z Δ (castPath (S := M₁.Surface) h.d_eq (J (ι j) (ι l)))
            (castPath (S := M₁.Surface) h.d_eq (J (ι i) (ι l)))
            (levelMap (fun (x : S j l) (v : S i l) => leftProduct m₁ K θ (e j l x) (e i l v))
              f.levels) ∧
          ∀ y v n, leftProduct m₁ K θ (e j l y) (e i l v) n ≠ 0 →
            ∃ x ∈ torsionGenerators M m i j, Nonempty (M.TriClass x y v) := by
  have hd := h.d_eq
  obtain ⟨two, g, k, d, hdk, hd', S₁, hS₁, curve, w, hemb, hdisj, htr, htri, hw, hw', hcomp⟩ := M₁
  obtain rfl : d = M.d := hd
  obtain rfl : g = M.genus := h.genus
  obtain rfl : k = M.k := h.one'.trans h.one.symm
  change M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₁ at Φ
  obtain rfl : w = Φ ∘ M.w := funext fun m => (h.w m m).symm
  intro Z
  let M₁ : MultiDiagram N₁ := ⟨two, M.genus, M.k, M.d, hdk, hd', S₁, hS₁, curve, Φ ∘ M.w, hemb,
    hdisj, htr, htri, hw, hw', hcomp⟩
  have hc : AreFamilies (M₁.pair _ _ (zero_ne_one_index M₁)) (markedMulti M Z).curve :=
    ⟨M.two_le, fun i => ⟨(markedMulti M Z).curve_isSmoothEmbedding i,
      (markedMulti M Z).curve_disjoint i, fun m => (markedMulti M Z).w_notMem m i,
      (markedMulti M Z).component i⟩, (markedMulti M Z).transverse,
      fun _ _ _ => circleSet_inter_eq_empty (markedMulti M Z)⟩
  have hperm : ∀ i, ∃ π : Equiv.Perm (Fin M.d), ∀ k,
      range ((markedMulti M Z).curve i k) = range (M₁.curve (ι i) (π k)) := fun i =>
    IsConjugateDiagram.exists_equiv_of_range_eq (M₁.curve_disjoint (ι i))
      ((markedMulti M Z).curve_disjoint i) (fun _ => range_nonempty _) (fun _ => range_nonempty _)
      (h.curve i)
  choose π hπ using hperm
  obtain ⟨Δ, hΔ⟩ := exists_markedMultiData_eq Z (hc.reorderedData h.surjective hπ Δ₁)
  refine ⟨Δ, fun i j => (markedPoint M Z i j).trans (hc.reorderedPoint hπ i j).symm, ?_, ?_, ?_⟩
  · intro i j x
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
    exact ⟨p, Equiv.refl _, hp, (symmetricMap_mk Φ p).symm.trans (congrArg _ hp)⟩
  · intro i j hij hij' P hP
    rw [hΔ]
    exact hc.isRegularPath_reorderedData h.surjective hπ hP
  · intro i j l hij hjl m m₁ f S J K hK
    have : Subsingleton (Fin M.k) := by rw [h.one]; infer_instance
    obtain rfl : m = m₁ := Subsingleton.elim _ _
    have hK' := hc.isRegularFamily_reorderedData h.surjective hπ hK
    refine ⟨fun hjl' θ hQ hθ => ?_, fun hij' θ hP hθ => ?_⟩
    · have key : ∀ x v n, rightProduct (D := hc.multi) m K
          (relabel (ZMod 2) _ (hc.reorderedPoint hπ j l) θ) (markedPoint M Z i j x)
            (markedPoint M Z i l v) n = rightProduct (D := M₁) m K θ ((markedPoint M Z i j).trans
              (hc.reorderedPoint hπ i j).symm x) ((markedPoint M Z i l).trans
                (hc.reorderedPoint hπ i l).symm v) n := fun x v n => by
        have := hc.rightProduct_reorderedPoint hπ m θ (K := K) ((hc.reorderedPoint hπ i j).symm
          (markedPoint M Z i j x)) ((hc.reorderedPoint hπ i l).symm (markedPoint M Z i l v)) n
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      refine ⟨⟨_, hΔ ▸ hc.isUpperMap_reorderedData h.surjective hπ hij hjl f hK hθ hQ
        (S₁ := markedPoint M Z i j '' S i j) (S₃ := markedPoint M Z i l '' S i l),
          isReadOn_levelMap fun x v n => key x v n⟩, fun x v n hne => ?_⟩
      exact exists_triClass_of_rightProduct_ne_zero hK' hjl (isTopGenerator_of_perm (hπ j) (hπ l)
        (hc.reorderedPoint hπ j l) (fun _ => rfl) hθ) (ne_of_eq_of_ne (key x v n) hne)
    · have key : ∀ x v n, leftProduct (D := hc.multi) m K
          (relabel (ZMod 2) _ (hc.reorderedPoint hπ i j) θ) (markedPoint M Z j l x)
            (markedPoint M Z i l v) n = leftProduct (D := M₁) m K θ ((markedPoint M Z j l).trans
              (hc.reorderedPoint hπ j l).symm x) ((markedPoint M Z i l).trans
                (hc.reorderedPoint hπ i l).symm v) n := fun x v n => by
        have := hc.leftProduct_reorderedPoint hπ m θ (K := K) ((hc.reorderedPoint hπ j l).symm
          (markedPoint M Z j l x)) ((hc.reorderedPoint hπ i l).symm (markedPoint M Z i l v)) n
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      refine ⟨⟨_, hΔ ▸ hc.isLowerMap_reorderedData h.surjective hπ hij hjl f hK hθ hP
        (S₂ := markedPoint M Z j l '' S j l) (S₃ := markedPoint M Z i l '' S i l),
          isReadOn_levelMap fun x v n => key x v n⟩, fun x v n hne => ?_⟩
      exact exists_triClass_of_leftProduct_ne_zero hK' hij (isTopGenerator_of_perm (hπ i) (hπ j)
        (hc.reorderedPoint hπ i j) (fun _ => rfl) hθ) (ne_of_eq_of_ne (key x v n) hne)

end FurtherProofs.FloerNaturality
