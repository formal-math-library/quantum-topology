/-
Lemmas only: weighted signs of pairs and of configurations over one class add up to zero.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedSquare
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedTripleModel
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz

/-!
# Weighted signs over one class

At a regular path of a pointed diagram with one basepoint the signs of the composable pairs add
up to zero over each class that does not cover the surface once and over all that do.  So with a
weight that depends on the class alone they add up to zero over each fibre of a function of the
classes, when the classes that cover once share weight and value.  At regular paths and a regular
family the signs of the configurations of a triple add up to zero over each class with such a
weight (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorems 4.1 and 8.12, with signs).

## Main results

* `FloerTheory.SignedRectangles.finsum_composable_weighted_eq_zero`: the pairs.
* `FloerTheory.SignedRectangles.finsum_signOf_weighted_eq_zero`: the configurations.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FarFloer.ContactIndependence (TriangleOrientation)
open FloerTheory.TriangleLevels (signOf)

noncomputable section

namespace FloerTheory.SignedRectangles

section Pairs

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] (A : AnalyticData D) (hk : D.k = 1)
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : A.IsPath J) (hreg : D.IsMinusRegular 3 J)
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
  (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
include A hk hJ hreg h𝒥

/-- **Weighted pairs add up to zero** over each fibre of a function of the classes. -/
theorem finsum_composable_weighted_eq_zero {E : Type*} {x v : D.Generator}
    {key : Cls D.lower D.upper x v → E} (W : Cls D.lower D.upper x v → ℤ)
    (hfull : ∀ χ χ', IsFull D.lower D.upper χ → IsFull D.lower D.upper χ' →
      key χ = key χ' ∧ W χ = W χ') (e : E)
    [Finite {t : Composable D.lower D.upper J x v // key (glue t) = e}] :
    ∑ᶠ t : {t : Composable D.lower D.upper J x v // key (glue t) = e},
      W (glue t.1) * (o.diskSign (x := x) (y := t.1.1) J t.1.2.1.1.1 t.1.2.1.2.1 *
        o.diskSign (x := t.1.1) (y := v) J t.1.2.2.1.1 t.1.2.2.2.1) = 0 := by
  classical
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  refine FarFloer.Signs.Degeneration.finsum_eq_zero_of_fibres _
    (fun t : {t : Composable D.lower D.upper J x v // key (glue t) = e} =>
      if x = v ∧ IsFull D.lower D.upper (glue t.1) then none else some (glue t.1)) ?_
  rintro (_ | χ)
  · -- the pairs that cover once
    by_cases hex : x = v ∧ ∃ χ, IsFull D.lower D.upper χ ∧ key χ = e
    · obtain ⟨rfl, χ₀, hχ₀, hkey⟩ := hex
      refine (finsum_eq_of_bijective (g := fun t : {t : Composable D.lower D.upper J x x //
          IsFull D.lower D.upper (glue t)} => W χ₀ *
            (FarFloer.Signs.Degeneration.discSign o J t.1.2.1 *
              FarFloer.Signs.Degeneration.discSign o J t.1.2.2))
        (fun t => ⟨t.1.1, ?_⟩) ⟨?_, ?_⟩ fun t => ?_).trans ?_
      · by_contra hn
        exact absurd t.2 (by simp [hn])
      · exact fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
      · exact fun t => ⟨⟨⟨t.1, ((hfull _ _ t.2 hχ₀).1).trans hkey⟩, if_pos ⟨rfl, t.2⟩⟩, rfl⟩
      · have hf : IsFull D.lower D.upper (glue t.1.1) := by
          by_contra hn
          exact absurd t.2 (by simp [hn])
        simp only [(hfull _ _ hf hχ₀).2]
        rfl
      · have : Finite {t : Composable D.lower D.upper J x x // IsFull D.lower D.upper (glue t)} :=
          Finite.of_injective
            (fun t => (⟨t.1, ((hfull _ _ t.2 hχ₀).1).trans hkey⟩ :
              {t : Composable D.lower D.upper J x x // key (glue t) = e}))
            fun t t' h => Subtype.ext (congrArg Subtype.val h :)
        rw [← mul_finsum' _ _ (Set.toFinite _)]
        rw [FarFloer.Signs.Degeneration.finsum_full_eq_signedFull,
          FarFloer.Signs.Degeneration.signedFull_eq_zero hk A hJ hreg h𝒥 o x, mul_zero]
    · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨⟨t, ht⟩, hn⟩ => hex ?_⟩ _
      split_ifs at hn with hf
      exact ⟨hf.1, glue t, hf.2, ht⟩
  · -- one class
    by_cases hχ : ¬ (x = v ∧ IsFull D.lower D.upper χ) ∧ key χ = e ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2
    · obtain ⟨hnf, hkey, h2⟩ := hχ
      refine (finsum_eq_of_bijective (g := fun t : {t : Composable D.lower D.upper J x v //
          glue t = χ} => W χ * (FarFloer.Signs.Degeneration.discSign o J t.1.2.1 *
            FarFloer.Signs.Degeneration.discSign o J t.1.2.2))
        (fun t => ⟨t.1.1, ?_⟩) ⟨?_, ?_⟩ fun t => ?_).trans ?_
      · have ht := t.2
        split_ifs at ht
        exact Option.some_injective _ ht
      · exact fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
      · rintro ⟨t, rfl⟩
        exact ⟨⟨⟨t, hkey⟩, if_neg hnf⟩, rfl⟩
      · have ht := t.2
        split_ifs at ht
        simp only [← Option.some_injective _ ht]
        rfl
      · have : Finite {t : Composable D.lower D.upper J x v // glue t = χ} :=
          Finite.of_injective
            (fun t => (⟨t.1, (congrArg key t.2).trans hkey⟩ :
              {t : Composable D.lower D.upper J x v // key (glue t) = e}))
            fun t t' h => Subtype.ext (congrArg Subtype.val h :)
        rw [← mul_finsum' _ _ (Set.toFinite _)]
        rw [FarFloer.Signs.Degeneration.finsum_glue_eq,
          FarFloer.Signs.Degeneration.hasSignedPairs_of_isMinusRegular A hk hp hp' hJ hreg h𝒥 o
            x v χ h2 hnf, mul_zero]
    · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨⟨t, hk'⟩, ht⟩ => hχ ?_⟩ _
      split_ifs at ht with hf
      obtain rfl := Option.some_injective _ ht
      exact ⟨hf, hk', (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
        x.2 t.1.2 v.2 t.2.1.1.2 t.2.2.1.2 2).2 rfl⟩

end Pairs

section Triangles

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hk : D.k = 1) (m : Fin D.k)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)
include hij hjl hil hp hp' hJij hJjl hJil hK hk m hK𝒦

/-- **Weighted configurations add up to zero** over each class of triangles. -/
theorem finsum_signOf_weighted_eq_zero {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (W : ℤ) (ψ : D.TriClass x y v)
    [Finite {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = ψ}] :
    ∑ᶠ t : {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = ψ}, W * signOf o K t.1 = 0 := by
  classical
  rcases isEmpty_or_nonempty {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v t = ψ} with hemp | ⟨⟨t₀, ht₀⟩⟩
  · exact finsum_of_isEmpty _
  have hψ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 1 := by
    subst ht₀
    rcases t₀ with ((t | t) | t)
    · exact Polygon.isTriangleIndex_spliceFirst (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
        (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl)
        (D.transverse i l hil) t.2.1.1.2 t.2.2.1.2
    · exact Polygon.isTriangleIndex_spliceSecond (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
        (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl)
        (D.transverse i l hil) t.2.1.1.2 t.2.2.1.2
    · exact Polygon.isTriangleIndex_spliceThird (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
        (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl)
        (D.transverse i l hil) t.2.1.1.2 t.2.2.1.2
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨C, hC⟩ := Δ.exists_energy_bound_class hij hjl hil hJij.path hJjl.path hJil.path hfam g ψ
  obtain ⟨n, hn, huniq⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) ψ
  have hzero := TriangleLevels.finsum_signOf_eq_zero Δ hij hjl hil hp hp' hJij hJjl hJil hK he o hK𝒦
    hψ fun w hw => Δ.hasBoundedCharts_of_isRegularFamily m hij hjl hil hp hp' hJij hJjl hJil hindex
      hK g he le_rfl x y v (fun _ => ψ) w n.toNat C hw (fun _ => ⟨1, le_rfl, hψ⟩)
      (fun _ m' r hr => by
        obtain rfl := Subsingleton.elim m' m
        exact (huniq r hr).trans_le (Int.self_le_toNat n))
      fun a => hC (w a) (hw a)
  rw [← mul_finsum' _ _ (Set.toFinite _)]
  exact mul_eq_zero_of_right _ hzero

end Triangles

end FloerTheory.SignedRectangles

end
