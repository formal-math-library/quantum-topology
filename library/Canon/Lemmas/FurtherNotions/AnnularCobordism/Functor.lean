/-
The functor from the dotted Temperley-Lieb category to the Bar-Natan category of the annulus.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedTLLift
import Canon.Lemmas.FurtherNotions.AnnularCobordism.CircleValue
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Degree
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Faithful
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Full
import Canon.Lemmas.FurtherNotions.AnnularCobordism.NeckRelation

/-!
# From diagrams to dotted surfaces

The surfaces of revolution of the dot, the cup and the cap satisfy the relations of the dotted
Temperley–Lieb category.  Hence a morphism of this category has a linear combination of dotted
surfaces between concentric circles.

## Main definitions

* `FurtherNotions.AnnularCobordism.surfaceValues`: the surfaces of the generators.
* `FurtherNotions.AnnularCobordism.genHom`: the linear combination of a morphism.

## Main results

* `FurtherNotions.AnnularCobordism.genHom_id`, `FurtherNotions.AnnularCobordism.genHom_comp`,
  `FurtherNotions.AnnularCobordism.genHom_gen`: the identity, composition and the generators.
* `FurtherNotions.AnnularCobordism.genHom_bijective`: over a field of characteristic zero, a linear
  combination of dotted surfaces comes from exactly one morphism, and
  `FurtherNotions.AnnularCobordism.genHom_mem_degreePart_iff`: of the same degree.
-/

open Set TopologicalSpace Function FoamCat PresentedBicategory
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open CategoryTheory FoamCat.DottedTL

variable (k : Type) [Field k]

/-- The surfaces of the generators satisfy the relations of the dotted Temperley–Lieb category. -/
def surfaceValues : DottedTLValues k (BarNatan k annulus) where
  obj _ n := ⟨roundCurve n⟩
  gen g _ _ a b _ _ hn hm _ := genMor k g a b hn hm
  interchange g g' p q r _ _ _ _ _ _ _ _ hn hm hn' hm' hm₂ hl hm₃ hl' _ _ _ _ :=
    genMor_comm g g' p q r hn hm hn' hm' hm₂ hl hm₃ hl'
  zigzag _ a b _ _ h₁ h₂ h₃ h₄ := genMor_zigzag a b h₁ h₂ h₃ h₄
  zigzag' _ a b _ _ h₁ h₂ h₃ h₄ := genMor_zigzag' a b h₁ h₂ h₃ h₄
  dotCap _ _ a b _ _ h₁ h₁' h₂ h₂' h₃ h₄ _ := genMor_dotCap a b h₁ h₁' h₂ h₂' h₃ h₄
  dotCup _ _ a b _ _ h₁ h₁' h₂ h₂' h₃ h₄ _ := genMor_dotCup a b h₁ h₁' h₂ h₂' h₃ h₄
  circle _ a b _ _ h₁ h₂ h₃ h₄ := genMor_circle a b h₁ h₂ h₃ h₄
  dotSq _ _ _ a b _ h₁ h₂ _ _ := genMor_dotSq a b h₁ h₂
  neck _ _ a b _ _ h₁ h₁' h₂ h₂' h₃ h₄ h₅ h₆ _ := genMor_neck a b h₁ h₁' h₂ h₂' h₃ h₄ h₅ h₆

variable {k}

/-- The value of a list of layers depends only on the difference of the shifts. -/
theorem evalList_shift {s s' t t' : ℤ} (h : t - s = t' - s') (m n : ℕ)
    (d : List (Layer Unit DottedTLGen)) :
    (surfaceValues k).evalList s m t n d = (surfaceValues k).evalList s' m t' n d := by
  induction d generalizing t t' n with
  | nil =>
    by_cases h1 : t = s ∧ n = m
    · obtain ⟨rfl, rfl⟩ := h1
      obtain rfl : t' = s' := by omega
      rw [DottedTLValues.evalList_nil, DottedTLValues.evalList_nil]
      rfl
    · rw [DottedTLValues.evalList, DottedTLValues.evalList, dif_neg h1,
        dif_neg fun h2 => h1 ⟨by omega, h2.2⟩]
      rfl
  | cons l d ih =>
    rw [DottedTLValues.evalList, DottedTLValues.evalList]
    split_ifs with hb
    · exact congrArg _ (ih (by omega) _)
    · rfl

variable (k)

/-- The dotted surfaces of a list of layers, zero unless the numbers of strands fit and the degree
is `t`. -/
def layersValue (n m : ℕ) (t : ℤ) (d : List (Layer Unit DottedTLGen)) :
    Mor k (roundCurve n) (roundCurve m) :=
  (surfaceValues k).evalList 0 m t n d

/-- The linear combination of dotted surfaces of a combination of diagrams. -/
def value (n m : ℕ) : PreCell k Unit DottedTLGen →ₗ[k] Mor k (roundCurve n) (roundCurve m) :=
  Finsupp.linearCombination k (fun p : FreeMonoid (Layer Unit DottedTLGen) =>
      layersValue k n m (layersDeg DottedTLGen.degree (FreeMonoid.toList p))
        (FreeMonoid.toList p)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k)
        (X := Layer Unit DottedTLGen)).toLinearMap

variable {k}

/-- The value of a combination is the sum of the values of all degrees. -/
theorem exists_value_eq_sum (n m : ℕ) (x : PreCell k Unit DottedTLGen) : ∃ T : Finset ℤ,
    value k n m x = ∑ t ∈ T, ((surfaceValues k).eval 0 m t n x :
      Mor k (roundCurve n) (roundCurve m)) := by
  classical
  let c : FreeMonoid (Layer Unit DottedTLGen) →₀ k := MonoidAlgebra.coeffLinearEquiv k
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Layer Unit DottedTLGen) x)
  refine ⟨c.support.image fun p => layersDeg DottedTLGen.degree (FreeMonoid.toList p), ?_⟩
  let f (p : FreeMonoid (Layer Unit DottedTLGen)) (t : ℤ) : Mor k (roundCurve n) (roundCurve m) :=
    c p • layersValue k n m t (FreeMonoid.toList p)
  refine Eq.trans (b := ∑ p ∈ c.support, f p (layersDeg DottedTLGen.degree (FreeMonoid.toList p)))
    rfl (Eq.trans ?_ (Finset.sum_comm (f := f)))
  refine Finset.sum_congr rfl fun p hp => ?_
  refine (Finset.sum_eq_single (layersDeg DottedTLGen.degree (FreeMonoid.toList p))
    (fun t _ ht => ?_) fun h => ?_).symm
  · have h0 : layersValue k n m t (FreeMonoid.toList p) = 0 :=
      (surfaceValues k).evalList_eq_zero 0 m (by rwa [sub_zero])
    exact (congrArg (c p • ·) h0).trans (smul_zero _)
  · exact absurd (Finset.mem_image_of_mem _ hp) h

/-- The relations have the value zero. -/
theorem value_ideal {n m : ℕ} {x : PreCell k Unit DottedTLGen}
    (hx : x ∈ ideal k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
      DottedTL.target (DottedTL.relations k) () (word n) (word m)) : value k n m x = 0 := by
  obtain ⟨T, h⟩ := exists_value_eq_sum n m x
  rw [h]
  refine Finset.sum_eq_zero fun t _ => ?_
  have h1 := (surfaceValues k).eval_ideal hx t 0
  rwa [word, word, List.length_replicate, List.length_replicate] at h1

/-- The value of a product of layers. -/
theorem value_prod (n m : ℕ) (d : List (Layer Unit DottedTLGen)) :
    value k n m (d.map (FreeAlgebra.ι k)).prod =
      layersValue k n m (layersDeg DottedTLGen.degree d) d := by
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Layer Unit DottedTLGen)
      (d.map (FreeAlgebra.ι k)).prod = MonoidAlgebra.single (FreeMonoid.ofList d) 1 := by
    induction d with
    | nil => simp [MonoidAlgebra.one_def]
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih]
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.single_mul_single]
  simp [value, h]

/-- The value of stacked lists. -/
theorem layersValue_append {n m l : ℕ} {e : List (Layer Unit DottedTLGen)}
    (he : IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
      DottedTL.target () (word m) (word l) e) (d : List (Layer Unit DottedTLGen)) :
    layersValue k n l (layersDeg DottedTLGen.degree (d ++ e)) (d ++ e) =
      comp _ _ _ (layersValue k n m (layersDeg DottedTLGen.degree d) d)
        (layersValue k m l (layersDeg DottedTLGen.degree e) e) := by
  rw [layersDeg_append, layersValue, layersValue, (surfaceValues k).evalList_append
    (u := layersDeg DottedTLGen.degree e) he List.length_replicate List.length_replicate d
    (by omega), evalList_shift (s' := 0) (t' := layersDeg DottedTLGen.degree d) (by omega)]
  rfl

/-- Values multiply. -/
theorem value_mul {n m l : ℕ} {p q : PreCell k Unit DottedTLGen}
    (hp : p ∈ cells k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
      DottedTL.target () (word n) (word m))
    (hq : q ∈ cells k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
      DottedTL.target () (word m) (word l)) :
    value k n l (p * q) = comp _ _ _ (value k n m p) (value k m l q) := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [add_mul, ha, hb]
  | smul c a _ ha => simp [ha]
  | mem a ha =>
    obtain ⟨d, hd, rfl⟩ := ha
    induction hq using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp [mul_add, ha, hb]
    | smul c a _ ha => simp [ha]
    | mem b hb =>
      obtain ⟨e, he, rfl⟩ := hb
      rw [← List.prod_append, ← List.map_append, value_prod, value_prod, value_prod,
        layersValue_append he]

variable (k)

/-- **The linear combination of dotted surfaces of a morphism** of the dotted Temperley–Lieb
category. -/
def genHom (n m : ℕ) : (obj k n ⟶ obj k m) →ₗ[k] Mor k (roundCurve n) (roundCurve m) :=
  Submodule.liftQ _ ((value k n m).comp (Submodule.subtype _)) fun x hx =>
    value_ideal (x := x.1) hx

/-- Parallel strands. -/
theorem genHom_id (n : ℕ) : genHom k n n (𝟙 _) = cls k (DottedSurface.cylinder (roundCurve n)) :=
  (value_prod n n []).trans ((surfaceValues k).evalList_nil _ _)

variable {k}

/-- Composition. -/
theorem genHom_comp {n m l : ℕ} (f : obj k n ⟶ obj k m) (g : obj k m ⟶ obj k l) :
    genHom k n l (f ≫ g) = comp _ _ _ (genHom k n m f) (genHom k m l g) := by
  obtain ⟨p, hp, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨q, hq, rfl⟩ := Hom₂.exists_mk g
  exact value_mul hp hq

/-- The generators. -/
theorem genHom_gen {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) : genHom k n m (gen g a b hn hm) = genMor k g a b hn hm :=
  (value_prod n m [layer a g b]).trans ((surfaceValues k).evalList_one _ List.length_replicate
    List.length_replicate hn hm (by simp [layer]))

/-- **Every linear combination of dotted surfaces between concentric circles comes from exactly one
morphism**, over a field of characteristic zero. -/
theorem genHom_bijective [CharZero k] (n m : ℕ) : Bijective (genHom k n m) :=
  ⟨injective_of_genMor (genHom k) (genHom_id k) genHom_comp genHom_gen n m,
    surjective_of_genMor (genHom k) (genHom_id k) genHom_comp genHom_gen n m⟩

/-! ### Degrees -/

/-- The surface of a generator has the degree of the generator. -/
theorem degree_genSurface (g : DottedTLGen) (a b : ℕ) {n m : ℕ} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) : (genSurface g a b hn hm).degree = g.degree := by
  have h : ∀ p ∈ (genPicture g a b hn hm).carrier, 0 < p.re := fun p hp => by
    obtain ⟨c, d, hc, hcd⟩ := (genPicture g a b hn hm).exists_bound
    exact hc.trans_le (hcd p hp).1
  rw [DottedSurface.degree_of_revolve h _ (carrier_genSurface g a b hn hm)]
  rcases g with _ | _ | _
  · show 2 * ((insert _ ∅ : Set (ℂ × ℝ)).ncard : ℤ) = 2
    simp
  · show 2 * ((∅ : Set (ℂ × ℝ)).ncard : ℤ) = 0
    simp
  · show 2 * ((∅ : Set (ℂ × ℝ)).ncard : ℤ) = 0
    simp

/-- The value of a list of layers is homogeneous. -/
theorem layersValue_mem_degreePart (n m : ℕ) (t : ℤ) (d : List (Layer Unit DottedTLGen)) :
    layersValue k n m t d ∈ degreePart k (roundCurve n) (roundCurve m) t := by
  induction d generalizing t n with
  | nil =>
    by_cases h : t = 0 ∧ n = m
    · obtain ⟨rfl, rfl⟩ := h
      have h1 : layersValue k n n 0 [] = cls k (DottedSurface.cylinder (roundCurve n)) :=
        (surfaceValues k).evalList_nil _ _
      rw [h1, ← DottedSurface.degree_cylinder (roundCurve n)]
      exact cls_mem_degreePart _
    · have h1 : layersValue k n m t [] = 0 := dif_neg h
      rw [h1]
      exact zero_mem _
  | cons l d ih =>
    by_cases h : DottedTLValues.below l = n
    · have h1 : layersValue k n m t (l :: d) = comp _ _ _
          (genMor k l.2.1 l.1.length l.2.2.length h rfl)
          (layersValue k (DottedTLValues.above l) m (t - l.2.1.degree) d) := dif_pos h
      rw [h1]
      have h2 := comp_mem_degreePart (cls_mem_degreePart (k := k)
        (genSurface l.2.1 l.1.length l.2.2.length h rfl)) (ih (DottedTLValues.above l)
          (t - l.2.1.degree))
      rwa [degree_genSurface, add_sub_cancel] at h2
    · have h1 : layersValue k n m t (l :: d) = 0 := dif_neg h
      rw [h1]
      exact zero_mem _

/-- The value of a homogeneous combination is homogeneous. -/
theorem value_mem_degreePart (n m : ℕ) {t : ℤ} {x : PreCell k Unit DottedTLGen}
    (hx : x ∈ PreCell.homogeneousPart k DottedTLGen.degree t) :
    value k n m x ∈ degreePart k (roundCurve n) (roundCurve m) t := by
  have h : PreCell.homogeneousPart k DottedTLGen.degree t ≤
      (degreePart k (roundCurve n) (roundCurve m) t).comap (value k n m) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, value_prod]
    exact layersValue_mem_degreePart _ _ _ _
  exact h hx

/-- Morphisms of a degree have surfaces of this degree. -/
theorem genHom_mem_degreePart {n m : ℕ} {t : ℤ} {f : obj k n ⟶ obj k m}
    (hf : f ∈ Bicategory.Grading.deg (obj k n) (obj k m) t) :
    genHom k n m f ∈ degreePart k (roundCurve n) (roundCurve m) t := by
  obtain ⟨x, hx, hxt, rfl⟩ := (PresentedBicategory.mem_grading_deg_iff DottedTLGen.degree
    fun _ _ _ _ hρ _ => DottedTL.relation_homogeneous k hρ).1 hf
  exact value_mem_degreePart n m hxt

/-- The degree of a morphism is that of its surfaces. -/
theorem genHom_mem_degreePart_iff [CharZero k] {n m : ℕ} {t : ℤ} {f : obj k n ⟶ obj k m} :
    genHom k n m f ∈ degreePart k (roundCurve n) (roundCurve m) t ↔
      f ∈ Bicategory.Grading.deg (obj k n) (obj k m) t := by
  refine ⟨fun h => ?_, genHom_mem_degreePart⟩
  obtain ⟨v, rfl⟩ := (Bicategory.Grading.isInternal (obj k n) (obj k m)).2 f
  have key : degreeComponent k _ _ t (genHom k n m (DirectSum.coeAddMonoidHom
      (Bicategory.Grading.deg (obj k n) (obj k m)) v)) = genHom k n m (v t).1 := by
    clear h
    induction v using DirectSum.induction_on with
    | zero => simp
    | add v w hv hw => simp [hv, hw]
    | of i x =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hit : i = t
      · subst hit
        rw [DirectSum.of_eq_same, degreeComponent_eq_self (genHom_mem_degreePart x.2)]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hit)]
        exact (degreeComponent_eq_zero hit (genHom_mem_degreePart x.2)).trans (map_zero _).symm
  rw [degreeComponent_eq_self h] at key
  rw [(genHom_bijective n m).1 key]
  exact (v t).2

end FurtherNotions.AnnularCobordism
