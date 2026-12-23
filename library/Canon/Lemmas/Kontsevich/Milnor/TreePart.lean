/-
The terms of the Kontsevich integral of a Morse string link and its Milnor map.
-/
import Canon.Lemmas.Kontsevich.Milnor.AlgebraMainDiagrams
import Canon.Lemmas.Kontsevich.Milnor.StringPictureExists
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZExists
import Canon.Lemmas.Kontsevich.Milnor.KontsevichSide
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.MarkedValue
import Canon.Lemmas.Kontsevich.Milnor.LongitudeExponent
import Canon.Lemmas.Kontsevich.Milnor.WordPart
import Canon.Lemmas.Kontsevich.Milnor.MilnorSide
import Canon.Lemmas.Kontsevich.Milnor.HolonomyExists
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZConservation
import Canon.Lemmas.GroupTheory.LieClass
import Canon.GroupTheory.FreeGroup.MilnorMap
import Canon.Tangle.Morse

/-!
# The terms of the Kontsevich integral of a string link and its Milnor map

Let `T` be a Morse string link all of whose zero-framed longitudes are represented, modulo the
`(k + 1)`-st term of the lower central series of its group, by words `w j` in the `k`-th term of
the lower central series of the free group on the meridians of the top face. This file puts
together the parts of the comparison of the Kontsevich integral of `T` with these words:

* the Wirtinger–KZ system along the strings of a picture of `T` has a solution `Θ`, whose value
  at the bottom end of the `j`-th string is a series `t_j` of words
  (`StringPicture.exists_wirtingerKZ`);
* the Kontsevich side: the terms `Z'_d` of the integral without framing satisfy
  `Z'_d · τ_j ≡ ∑_{a + b = d + 1} top_a(t_j) · Z'_b` modulo the diagrams with a cycle or a
  component with two legs on the extra strand (`Kontsevich.Milnor.kontsevich_side_of_cutoff`,
  from the integrals with marks of the cut-off pictures);
* the Milnor side: `t_j = A_j + [A_j, ℓ_j] + ⋯` with `ℓ_j` the class of `w j` in the free Lie
  algebra, the omitted terms being of degree at least `k + 2`
  (`StringPicture.IsHolonomy.component_bottomValue`, for the holonomy of the flat connection of
  `Θ` on the complement of `T`, `Kontsevich.Milnor.exists_isHolonomy`);
* the algebra of diagrams then gives the vanishing of the terms of degree below `k` modulo
  cycles and the value `∑_j a_j ⊗ ℓ_j` of the tree map in degree `k`
  (`Kontsevich.Milnor.unframedTerm_mem_cyclePart_and_treeMap_eq`).

## Main results

* `Kontsevich.Milnor.exists_bottomValues`: the series at the bottom ends of the strings of a
  Morse string link, with the relation of the Kontsevich side.
* `Kontsevich.Milnor.unframedTerm_mem_cyclePart_and_treeMap_eq_milnorMap`: the terms of degree
  `0 < n < k` of the integral without framing are combinations of diagrams with a cycle, and
  the tree map sends the element that the symmetrization map carries to the term of degree `k`
  to the value of the Milnor map on the words.
-/

open TensorProduct Filter Topology

noncomputable section

namespace Kontsevich

namespace Milnor

open Jacobi Jacobi.Forest Jacobi.TangleSpace stringLinkIntegral

variable {m : ℕ}

/-- The part of degree zero of the series at the bottom end of a string vanishes. -/
theorem wordPart_bottomValue_zero {M : StringPicture m} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ}
    {h : ℝ} {q : Fin m → ℂ} (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h q) (j : Fin m) :
    wordPart (M.bottomValue Θ j) 0 = 0 :=
  wordPart_eq_zero fun u hu => by
    rw [List.length_eq_zero_iff.mp hu]
    exact hΘ.bottomValue_nil hM j

/-- The part of degree one of the series at the bottom end of a string is the variable of the
string. -/
theorem wordPart_bottomValue_one {M : StringPicture m} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ}
    {h : ℝ} {q : Fin m → ℂ} (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h q) (j : Fin m) :
    wordPart (M.bottomValue Θ j) 1 = FreeAlgebra.ι ℂ j :=
  wordPart_one fun i => hΘ.bottomValue_singleton hM j i

/-- **The series at the bottom ends, with the relation of the Kontsevich side.**  A Morse string
link has a picture, a solution of the Wirtinger–KZ system with a holonomy system, and the terms of
its integral without framing satisfy the relation of the Kontsevich side with the series at the
bottom ends. -/
theorem exists_bottomValues {p : Fin m → ℝ} {T : TangleB m 0} (hT : T.IsStringLink p)
    (hM : T.IsMorse) :
    ∃ (M : StringPicture m) (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (ι : Type)
      (c : Topology.LocalPrimitives ι ↥T.complement
        (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))ˣ),
      M.Presents T ∧ M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ)) ∧ M.IsWirtingerKZ Θ ∧
        M.IsHolonomy T p Θ c ∧ ∀ (d : ℕ) (j : Fin m),
          stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m (unframedTerm T d))
              (strutClass ℂ m j) -
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (d + 1),
              stack ℂ (starKinds m) (starKinds_free m) (top ℂ m (wordPart (M.bottomValue Θ j) q.1))
                (emb ℂ m (unframedTerm T q.2)) ∈ starPart ℂ (starKinds m) := by
  obtain ⟨M, hMT, hML⟩ := exists_stringPicture hT hM
  have hp : Function.Injective fun i => ((p i : ℝ) : ℂ) := fun i j hij =>
    hT.point_injective (Complex.ofReal_injective hij)
  obtain ⟨C, -, hC⟩ := hML.exists_hasFormBound hp
  obtain ⟨Θ, Θc, η₀, hη₀, hΘ, hΘc, hlim⟩ := StringPicture.exists_wirtingerKZ hML hC
  obtain ⟨ι, c, hc⟩ := exists_isHolonomy hMT hML hΘ
  refine ⟨M, Θ, ι, c, hMT, hML, hΘ, hc, fun d j => ?_⟩
  obtain ⟨e, he, rfl⟩ := hML.exists_not_isTip j
  have h := kontsevich_side_of_cutoff hT hMT hML hη₀ hΘc hlim
    (fun η hη0 hη Θ' hΘ' d e he => hML.kzRelation_trunc_mem_starPart hp hη0 hη hΘ' d he) e he d
  have ht : Θ e (M.lo e) = M.bottomValue Θ (M.strand e) :=
    funext fun u => (hML.bottomValue_strand he u).symm
  rwa [ht, kzRelation_eq_wordPart] at h

/-- **The terms of the Kontsevich integral of a string link and its Milnor map.**  Let `T` be a
Morse string link and `k ≥ 1`, and let `w j`, for every string `j`, be a word in the `k`-th term
of the lower central series of the free group on the meridians of the top face that represents
the zero-framed longitude of the string modulo the `(k + 1)`-st term of the lower central series
of the group of `T`. Then the terms of degree `0 < n < k` of the Kontsevich integral of `T`
without its framing are combinations of diagrams with a cycle, and the map from trees to
`H ⊗ L(H)` sends the element that the symmetrization map carries to the term of degree `k` to
the value `∑_j a_j ⊗ ℓ_j` of the Milnor map, `ℓ_j` being the class of `w j` in `L_k(H)`. -/
theorem unframedTerm_mem_cyclePart_and_treeMap_eq_milnorMap {k : ℕ} (hk : 1 ≤ k)
    {p : Fin m → ℝ} {T : TangleB m 0} (hT : T.IsStringLink p) (hM : T.IsMorse)
    (w : Fin m → FreeGroup (Fin m)) (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hwk : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1)) :
    (∀ n, 0 < n → n < k →
      unframedTerm T n ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval)) ∧
    ∃ β : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk),
      symmetrization ℂ (List.finRange m) (fun _ : Fin m => SiteKind.asterisk)
        (fun _ : Fin m => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) β = unframedTerm T k ∧
      treeMap ℂ m β = FreeGroup.milnorMap ℂ k w := by
  obtain ⟨M, Θ, ι, c, hMT, hML, hΘ, hc, hKON⟩ := exists_bottomValues hT hM
  have hmil := fun j => hc.component_bottomValue hk hT hMT hML hΘ w hw hwk j
  refine unframedTerm_mem_cyclePart_and_treeMap_eq hk T
    (a := fun j d => wordPart (M.bottomValue Θ j) d)
    (ℓ := fun j => FreeGroup.lieClass ℂ k (w j))
    (fun j => wordPart_bottomValue_zero hΘ hML j) (fun j => wordPart_bottomValue_one hΘ hML j)
    (fun j d hd hdk => ?_) (fun j => ?_) (fun j => (hw j).genCoeff_lieClass hk) hKON
  · rw [← component_ofSeriesCoeff]
    exact (hmil j).1 d hd hdk
  · rw [← component_ofSeriesCoeff]
    exact (hmil j).2

end Milnor

end Kontsevich

end
